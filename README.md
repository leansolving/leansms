# LeanSMS

[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean-4.24.0--rc1-blue.svg)](lean-toolchain)

A Lean 4 frontend for [SAT Modulo Symmetries (SMS)](https://sat-modulo-symmetries.readthedocs.io/) that produces **verified impossibility proofs for graph properties**. LeanSMS compiles graph specifications to CNF with machine-checked correctness proofs, uses SMS for tractable UNSAT proofs via symmetry breaking, and verifies the complete proof chain in Lean using LRAT. The final Lean proofs are autonomous and require no trust in external solvers.

## Requirements

- [elan](https://github.com/leanprover/elan): manages the exact Lean and Mathlib versions pinned by the project; install it before anything else
- [SMS](https://sat-modulo-symmetries.readthedocs.io/en/latest/) with LRAT and symmetry output collection

## Build

```bash
lake exe cache get   # download prebuilt Mathlib (saves hours of compilation)
lake build           # build project

# Optional: examples (otherwise the first run of the generators will be slow/experiments python file won't work)
lake build murty-simon-generate
lake build turan-generate
lake build cages-generate
```

## Usage

### Generate proof artifacts

Each executable runs the full pipeline for a single instance: encode the graph property to CNF, run SMS to collect symmetry-breaking clauses, verify each clause in Lean, run CaDiCaL to produce an LRAT proof, and verify the LRAT proof.

```bash
lake exe murty-simon-generate <n>
lake exe turan-generate <n> <k> <m>
lake exe cages-generate <n> <k> <g>
```

Examples:

```bash
lake exe murty-simon-generate 9     # Murty-Simon for n=9
lake exe turan-generate 14 4 28     # ex(14, C₄) ≤ 27
lake exe cages-generate 8 3 5       # no 3-regular girth-5 graph on 8 vertices
```

### Reproduce the full experiment set

To run all instances across all problem categories (instead of one at a time), use the experiment runner:

```bash
python3 experiments/run.py                        # run all experiments
python3 experiments/run.py --test                  # one experiment per category (quick check)
python3 experiments/run.py --only murty_simon      # run only Murty-Simon experiments
python3 experiments/run.py --only turan
python3 experiments/run.py --only cages
```

Results are saved as CSV files in `experiments/results/`.

Once the experiments are run, non-existence theorems can be stated and proven for the new parameters analogously to the examples in the `Theorems/` folder.

## How it works

LeanSMS uses a two-phase approach to keep proofs tractable:

1. **Encode** — Compile graph property specifications to CNF with verified correctness proofs.
2. **Phase 1 (SMS)** — Run SMS to explore the search space and collect symmetry-breaking clauses. Each clause is verified in Lean via `verifyDominationFull`.
3. **Phase 2 (LRAT)** — Run CaDiCaL (without SMS) on the extended CNF (base + verified symmetry clauses) to produce an LRAT proof. Verify the LRAT proof in Lean.

## Project structure

```
LeanSMS/
├── Core/                  # Foundations: CNF, edge variables, constraints, permutations
├── Encode/                # CNF encodings with soundness + completeness proofs
│   ├── TriangleFree       # Triangle-free (C₃-free)
│   ├── CliqueFree         # Cₖ-free
│   ├── DegreeConstraints  # Min/max degree
│   ├── GirthConstraints   # Girth lower bounds
│   ├── MurtySimon         # Murty-Simon (D2C + non-bipartite + edge count)
│   ├── Cages              # Regularity + girth
│   └── SequentialCounter  # Cardinality encoding
├── Verify/
│   ├── TrustModel.lean    # General impossibility theorem
│   └── SymBreakSound.lean # Symmetry-breaking soundness
├── Parse/
│   └── SymBreakJSON.lean  # Parse SMS JSON output
├── Theorems/              # Verified impossibility theorems
│   ├── TuranGeneral.lean
│   ├── Turan7C4Free.lean
│   ├── MurtySimonGeneral.lean
│   ├── MurtySimon5.lean
│   ├── CagesGeneral.lean
│   └── Cages3_5_8.lean
└── Examples/              # Pipeline executables (generate-param scripts)
    ├── TuranGenerateParam.lean
    ├── MurtySimonGenerateParam.lean
    └── CagesGenerateParam.lean
```

## Examples: Verified theorems

We already include three instance examples that work out of the box:

| Problem | Instance | Theorem file |
|---------|----------|-------------|
| Turán | ex(7, C₄) ≤ 6 | `Theorems/Turan7C4Free.lean` |
| Murty-Simon | n=5 | `Theorems/MurtySimon5.lean` |
| Cages | No 3-regular girth-5 graph on 8 vertices | `Theorems/Cages3_5_8.lean` |

Each theorem follows a three-step pattern:
1. **General framework** (`*General.lean`): defines an `EncodingSpec` with the property, encoding, completeness proof, and isomorphism invariance. Uses the general `trustModel_impossibility` theorem to verify the pipeline.
2. **Generate artifacts**: run the corresponding executable to produce CNF, symmetry clauses, and LRAT proof files.
3. **Instance theorem**: loads generated files via `include_str`, verifies with `native_decide`, and instantiates the general theorem.

New instances can be added by running a generate executable and writing a short instance file that follows the same pattern.

## Citation

If you use LeanSMS in your work, please cite the [original paper](https://link.springer.com/chapter/10.1007/978-3-032-32589-1_8):

```bibtex
@InProceedings{leansms2026,
author="Kirchweger, Markus
and Manrique, Pablo
and Szeider, Stefan",
editor="Biere, Armin
and Lutz, Carsten
and Negri, Sara",
title="Formally Verified Graph Generation with SAT Modulo Symmetries and Lean",
booktitle="Automated Reasoning",
year="2026",
publisher="Springer Nature Switzerland",
address="Cham",
pages="117--135",
abstract="In this paper, we present the first proof-of-concept framework for end-to-end formally verified graph generation. Our approach integrates SAT modulo symmetries with the Lean proof assistant, providing a unified, machine-checked verification pipeline that spans high-level graph-theoretic specifications, propositional encodings, symmetry-breaking mechanisms, and solver-based search. By formalizing graph invariance and symmetry reasoning within Lean, we eliminate common trust assumptions and obtain fully certified non-existence results. We evaluate the framework on three benchmark classes of graph-generation problems, showing practical feasibility on nontrivial unsatisfiable instances.",
isbn="978-3-032-32589-1"
}
```

