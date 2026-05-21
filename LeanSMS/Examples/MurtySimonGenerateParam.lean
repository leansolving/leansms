/-
  Parametric Murty-Simon Proof Generation

  This file generates CNF, symmetry-breaking clauses, and LRAT proof
  for the Murty-Simon conjecture on n vertices.

  Run with: lake exe murty-simon-generate <n>

  Parameters:
  - n: number of vertices (n >= 3)

  The Murty-Simon conjecture states that every diameter-2-critical (D2C)
  non-bipartite graph on n vertices has at most ⌊n²/4⌋ edges.

  Example: lake exe murty-simon-generate 5
  (D2C non-bipartite graph on 5 vertices with >= 6 edges)

  Outputs to: examples/murty_simon_n{n}/
  - murty_simon.cnf - Base CNF (D2C + non-bipartite + >= ⌊n²/4⌋ edges)
  - symmetry.json - Symmetry-breaking clauses from SMS
  - murty_simon_extended.cnf - Base + symmetry clauses
  - proof_sms.lrat - LRAT proof for extended CNF
-/

import LeanSMS
import LeanSMS.Parse.SymBreakJSON
import LeanSMS.Encode.MurtySimon

open LeanSMS

/-- Path to the SMS binary -/
def smsPath : String := "smsg"

/-- Configuration for proof generation -/
structure GenConfig where
  vertices : Nat       -- n
  deriving Repr

/-- Output directory based on config -/
def outDir (cfg : GenConfig) : String :=
  s!"examples/murty_simon_n{cfg.vertices}"

/-- Edge threshold for Murty-Simon: ⌊n²/4⌋ -/
def edgeThreshold (n : Nat) : Nat := n * n / 4

/-- Get the base encoding from encodeMurtySimon -/
def baseEncoding (cfg : GenConfig) : CNF (PropVar cfg.vertices) :=
  (Encode.encodeMurtySimon cfg.vertices).1

/-- Convert to Nat-indexed CNF for DIMACS output -/
def baseCNFNat (cfg : GenConfig) : CNF Nat :=
  propCNFToNatCNF cfg.vertices (baseEncoding cfg)

/-- Generate the base CNF file -/
def generateBaseCNF (cfg : GenConfig) : IO Unit := do
  let cnfNat := baseCNFNat cfg
  let dimacs := DIMACS.toDimacs cnfNat
  let dir := outDir cfg
  let outPath := s!"{dir}/murty_simon.cnf"
  IO.FS.writeFile outPath dimacs
  let m := edgeThreshold cfg.vertices
  IO.println s!"Generated base CNF: {outPath}"
  IO.println s!"  Edge threshold: >= {m} edges"
  IO.println s!"  Total clauses: {cnfNat.length}"

/-- Run SMS to collect symmetry-breaking clauses -/
def collectSymBreakClauses (cfg : GenConfig) : IO Bool := do
  IO.println "Running SMS to collect symmetry-breaking clauses..."
  let dir := outDir cfg
  let cnfFile := s!"{dir}/murty_simon.cnf"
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
  let baseCnfPath := s!"{dir}/murty_simon.cnf"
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

  let extPath := s!"{dir}/murty_simon_extended.cnf"
  IO.FS.writeFile extPath newContent
  IO.println s!"Generated extended CNF: {extPath}"
  IO.println s!"  Base clauses: {baseClauseCount}"
  IO.println s!"  Symmetry clauses: {symClauseStrs.length}"
  IO.println s!"  Total clauses: {totalClauses}"

/-- Generate LRAT proof using CaDiCaL (via SMS --no-SMS mode) -/
def generateLRATProof (cfg : GenConfig) : IO Bool := do
  IO.println "Generating LRAT proof..."
  let dir := outDir cfg
  let extCnfFile := s!"{dir}/murty_simon_extended.cnf"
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
  let m := edgeThreshold cfg.vertices
  IO.println "============================================================"
  IO.println s!"  Murty-Simon Proof Generation: n={cfg.vertices}, edge threshold >= {m}"
  IO.println "============================================================"
  IO.println ""

  -- Validate config
  if cfg.vertices < 3 then
    IO.println "Error: Number of vertices must be >= 3"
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
  | [nStr] =>
    match nStr.toNat? with
    | some n => some { vertices := n }
    | none => none
  | _ => none

def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | some cfg => runGeneration cfg
  | none =>
    IO.println "Usage: lake exe murty-simon-generate <n>"
    IO.println ""
    IO.println "Parameters:"
    IO.println "  n - Number of vertices (>= 3)"
    IO.println ""
    IO.println "The Murty-Simon conjecture states that every diameter-2-critical"
    IO.println "non-bipartite graph on n vertices has at most floor(n^2/4) edges."
    IO.println ""
    IO.println "Examples:"
    IO.println "  # n=4: D2C non-bipartite with >= 4 edges"
    IO.println "  lake exe murty-simon-generate 4"
    IO.println ""
    IO.println "  # n=5: D2C non-bipartite with >= 6 edges"
    IO.println "  lake exe murty-simon-generate 5"
    IO.println ""
    IO.println "  # n=6: D2C non-bipartite with >= 9 edges"
    IO.println "  lake exe murty-simon-generate 6"
    return 1
