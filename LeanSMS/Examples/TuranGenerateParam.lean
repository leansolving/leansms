/-
  Parametric Turán Proof Generation

  This file generates CNF, symmetry-breaking clauses, and LRAT proof
  for arbitrary Ck-free graphs with minimum edge requirements.

  Run with: lake exe turan-generate <n> <k> <m>

  Parameters:
  - n: number of vertices
  - k: cycle size to forbid (k >= 3)
  - m: minimum edges (violation threshold)

  Example: lake exe turan-generate 7 3 13
  (Triangle-free graph on 7 vertices with >= 13 edges)

  Outputs to: examples/turan_n{n}_c{k}_m{m}/
  - turan.cnf - Base CNF (Ck-free + >= m edges)
  - symmetry.json - Symmetry-breaking clauses from SMS
  - turan_extended.cnf - Base + symmetry clauses
  - proof_sms.lrat - LRAT proof for extended CNF
-/

import LeanSMS
import LeanSMS.Parse.SymBreakJSON
import LeanSMS.Encode.GirthConstraints

open LeanSMS

/-- Path to the SMS binary -/
def smsPath : String := "smsg"

/-- Configuration for proof generation -/
structure GenConfig where
  vertices : Nat       -- n
  cycleSize : Nat      -- k (forbidden cycle length)
  minEdges : Nat       -- m (minimum edges to violate)
  deriving Repr

/-- Output directory based on config -/
def outDir (cfg : GenConfig) : String :=
  s!"examples/turan_n{cfg.vertices}_c{cfg.cycleSize}_m{cfg.minEdges}"

/-- All edge variables for n vertices -/
def allEdgeVars (n : Nat) : List (PropVar n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (i.val < ·.val)).filterMap fun j =>
      if h : i.val < j.val then some (PropVar.edge i j h) else none

/-- Ck-free encoding -/
def ckFreeEncoding (n k : Nat) : CNF (PropVar n) :=
  Encode.encodeCkFree n k

/-- At-least-m-edges encoding using sequential counter -/
def atLeastMEncoding (n m : Nat) : CNF (PropVar n) :=
  (Encode.encodeAtLeastK n (allEdgeVars n) m 0).1

/-- Combined base encoding -/
def baseEncoding (cfg : GenConfig) : CNF (PropVar cfg.vertices) :=
  ckFreeEncoding cfg.vertices cfg.cycleSize ++ atLeastMEncoding cfg.vertices cfg.minEdges

/-- Convert to Nat-indexed CNF for DIMACS output -/
def baseCNFNat (cfg : GenConfig) : CNF Nat :=
  propCNFToNatCNF cfg.vertices (baseEncoding cfg)

/-- Generate the base CNF file -/
def generateBaseCNF (cfg : GenConfig) : IO Unit := do
  let ckFree := ckFreeEncoding cfg.vertices cfg.cycleSize
  let atLeastM := atLeastMEncoding cfg.vertices cfg.minEdges
  let combined := baseCNFNat cfg
  let dimacs := DIMACS.toDimacs combined
  let dir := outDir cfg
  let outPath := s!"{dir}/turan.cnf"
  IO.FS.writeFile outPath dimacs
  IO.println s!"Generated base CNF: {outPath}"
  IO.println s!"  C{cfg.cycleSize}-free clauses: {ckFree.length}"
  IO.println s!"  At-least-{cfg.minEdges} clauses: {atLeastM.length}"
  IO.println s!"  Total clauses: {combined.length}"

/-- Run SMS to collect symmetry-breaking clauses -/
def collectSymBreakClauses (cfg : GenConfig) : IO Bool := do
  IO.println "Running SMS to collect symmetry-breaking clauses..."
  let dir := outDir cfg
  let cnfFile := s!"{dir}/turan.cnf"
  let symFile := s!"{dir}/symmetry.json"

  let output ← IO.Process.output {
    cmd := smsPath
    args := #[
      "--vertices", toString cfg.vertices,
      "--dimacs", cnfFile,
      "--sym-break-clauses", symFile,
      "--cadical-config", "no-binary",
      "--hide-graphs"
    ]
  }

  let isUnsat := output.exitCode == 20
  IO.println s!"Exit code: {output.exitCode} ({if isUnsat then "UNSAT" else if output.exitCode == 10 then "SAT" else "other"})"

  if output.stderr.length > 0 then
    IO.println s!"stderr: {output.stderr.take 500}"

  return isUnsat

/-- Parse and verify symmetry-breaking clauses -/
def verifySymBreakClauses (cfg : GenConfig) : IO (List (SymBreakClause cfg.vertices)) := do
  let dir := outDir cfg
  let symFile := s!"{dir}/symmetry.json"
  let jsonStr ← IO.FS.readFile symFile
  let parsedClauses := Parse.parseSymBreakJSON cfg.vertices jsonStr

  match parsedClauses with
  | .error e =>
    IO.println s!"Failed to parse symmetry clauses: {e}"
    return []
  | .ok clauses =>
    IO.println s!"Parsed {clauses.length} symmetry-breaking clauses"

    let mut verified : List (SymBreakClause cfg.vertices) := []
    for clause in clauses do
      let isValid := clause.verifyDominationFull
      if isValid then
        verified := verified ++ [clause]
        IO.println s!"  Clause: verified ({clause.literals.length} literals)"
      else
        IO.println s!"  Clause: skipped (not verified)"

    IO.println s!"Verified {verified.length} of {clauses.length} clauses"
    return verified

/-- Generate extended CNF (base + symmetry clauses) -/
def generateExtendedCNF (cfg : GenConfig) (symClauses : List (SymBreakClause cfg.vertices)) : IO Unit := do
  let dir := outDir cfg
  -- Read base CNF
  let baseCnfPath := s!"{dir}/turan.cnf"
  let baseContent ← IO.FS.readFile baseCnfPath

  -- Parse header
  let lines := baseContent.splitOn "\n" |>.filter (· != "")
  let header := lines.head?.getD ""
  let headerParts := header.splitOn " " |>.filter (· != "")
  let numVars := headerParts[2]?.getD "0"
  let baseClauseCount := (headerParts[3]?.getD "0").toNat!

  -- Convert symmetry clauses to DIMACS format
  let symClauseStrs := symClauses.map fun clause =>
    let lits := clause.literals.map fun se =>
      let varNum := (PropVar.toNat (PropVar.edge se.u se.v se.h)) + 1  -- 1-indexed
      if se.polarity then toString varNum else s!"-{varNum}"
    String.intercalate " " lits ++ " 0"

  let totalClauses := baseClauseCount + symClauseStrs.length
  let newHeader := s!"p cnf {numVars} {totalClauses}"

  let baseClauses := lines.tail
  let allClauses := baseClauses ++ symClauseStrs
  let newContent := newHeader ++ "\n" ++ String.intercalate "\n" allClauses ++ "\n"

  let extPath := s!"{dir}/turan_extended.cnf"
  IO.FS.writeFile extPath newContent
  IO.println s!"Generated extended CNF: {extPath}"
  IO.println s!"  Base clauses: {baseClauseCount}"
  IO.println s!"  Symmetry clauses: {symClauseStrs.length}"
  IO.println s!"  Total clauses: {totalClauses}"

/-- Generate LRAT proof using CaDiCaL (via SMS --no-SMS mode) -/
def generateLRATProof (cfg : GenConfig) : IO Bool := do
  IO.println "Generating LRAT proof..."
  let dir := outDir cfg
  let extCnfFile := s!"{dir}/turan_extended.cnf"
  let lratFile := s!"{dir}/proof_sms.lrat"

  let output ← IO.Process.output {
    cmd := smsPath
    args := #[
      "--no-SMS",
      "--dimacs", extCnfFile,
      "--lrat-output", lratFile,
      "--cadical-config", "no-binary"
    ]
  }

  let isUnsat := output.exitCode == 20
  IO.println s!"Exit code: {output.exitCode} ({if isUnsat then "UNSAT" else if output.exitCode == 10 then "SAT" else "other"})"

  if isUnsat then
    let proofContent ← IO.FS.readFile lratFile
    let proofLines := proofContent.splitOn "\n" |>.filter (· != "") |>.length
    IO.println s!"Generated LRAT proof: {lratFile}"
    IO.println s!"  Proof steps: {proofLines}"

  return isUnsat

/-- Verify LRAT proof against the combined CNF -/
def checkLRATProof (cfg : GenConfig) (verifiedClauses : List (SymBreakClause cfg.vertices)) : IO Bool := do
  let dir := outDir cfg
  let lratFile := s!"{dir}/proof_sms.lrat"
  IO.println "Checking LRAT proof..."
  let combinedCNF := baseCNFNat cfg ++ SymBreakClause.toCNF verifiedClauses
  let proof ← LRAT.loadProof lratFile
  let ok := LRAT.checkProof proof combinedCNF
  if ok then
    IO.println "LRAT check: VERIFIED"
  else
    IO.println "LRAT check: FAILED"
  return ok

/-- Run a timed step and print elapsed time in milliseconds -/
def timedStep (stepNum : Nat) (name : String) (action : IO α) : IO α := do
  IO.println s!"Step {stepNum}: {name}"
  IO.println "------------------------------------------------------------"
  let start ← IO.monoMsNow
  let result ← action
  let elapsed ← IO.monoMsNow
  IO.println s!"  Time: {elapsed - start} ms"
  IO.println ""
  return result

/-- Run the generation workflow -/
def runGeneration (cfg : GenConfig) : IO UInt32 := do
  IO.println "============================================================"
  IO.println s!"  Turan Proof Generation: C{cfg.cycleSize}-free, n={cfg.vertices}, m>={cfg.minEdges}"
  IO.println "============================================================"
  IO.println ""

  -- Validate config
  if cfg.cycleSize < 3 then
    IO.println "Error: Cycle size must be >= 3"
    return 1

  let dir := outDir cfg

  -- Ensure output directory exists
  IO.FS.createDirAll dir

  -- Step 1: Generate base CNF
  timedStep 1 "Generate base CNF" (generateBaseCNF cfg)

  -- Step 2: Run SMS to collect symmetry-breaking clauses
  let unsatSMS ← timedStep 2 "Collect symmetry-breaking clauses" (collectSymBreakClauses cfg)
  if !unsatSMS then
    IO.println "Warning: SMS did not report UNSAT (this might be expected during clause collection)"

  -- Step 3: Verify symmetry clauses
  let verifiedClauses ← timedStep 3 "Verify symmetry-breaking clauses" (verifySymBreakClauses cfg)

  -- Step 4: Generate extended CNF
  timedStep 4 "Generate extended CNF" (generateExtendedCNF cfg verifiedClauses)

  -- Step 5: Generate LRAT proof
  let unsatProof ← timedStep 5 "Generate LRAT proof" (generateLRATProof cfg)

  -- Step 6: Verify LRAT proof
  let lratOk ← timedStep 6 "Check LRAT proof" (if unsatProof then checkLRATProof cfg verifiedClauses else pure false)

  -- Summary
  IO.println "============================================================"
  if unsatProof && lratOk then
    IO.println s!"SUCCESS: All files generated in {dir}/"
    IO.println ""
    IO.println "To use in a theorem file:"
    IO.println s!"  def symBreakJSON := include_str \"../../{dir}/symmetry.json\""
    IO.println s!"  def lratProofString := include_str \"../../{dir}/proof_sms.lrat\""
    return 0
  else
    IO.println "INCOMPLETE: LRAT proof generation failed"
    return 1

/-- Parse command line args -/
def parseArgs (args : List String) : Option GenConfig :=
  match args with
  | [nStr, kStr, mStr] =>
    let n := nStr.toNat?
    let k := kStr.toNat?
    let m := mStr.toNat?
    match n, k, m with
    | some n, some k, some m => some { vertices := n, cycleSize := k, minEdges := m }
    | _, _, _ => none
  | _ => none

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | some cfg => runGeneration cfg
  | none =>
    IO.println "Usage: lake exe turan-generate <n> <k> <m>"
    IO.println ""
    IO.println "Parameters:"
    IO.println "  n - Number of vertices"
    IO.println "  k - Cycle size to forbid (>= 3, e.g., 3 for triangle-free)"
    IO.println "  m - Minimum edges threshold (violation proves impossibility)"
    IO.println ""
    IO.println "Examples:"
    IO.println "  # Triangle-free on 7 vertices with >= 13 edges"
    IO.println "  lake exe turan-generate 7 3 13"
    IO.println ""
    IO.println "  # C4-free on 8 vertices with >= 12 edges"
    IO.println "  lake exe turan-generate 8 4 12"
    IO.println ""
    IO.println "  # C5-free on 10 vertices with >= 26 edges"
    IO.println "  lake exe turan-generate 10 5 26"
    return 1
