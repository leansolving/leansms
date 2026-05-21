# LeanSMS Examples

This directory contains lightweight SAT proof artifacts for the verified theorem instances in `LeanSMS/Theorems/`.

## Included Examples

| Directory | Problem | Theorem File | Size |
|-----------|---------|--------------|------|
| `cages_k3_g5_n8/` | No 3-regular girth-5 graph on 8 vertices | `Cages3_5_8.lean` | 76K |
| `murty_simon_n5/` | Murty-Simon bound for n=5 | `MurtySimon5.lean` | 36K |
| `turan_n7_c4_m13/` | No C4-free graph on 7 vertices with 13 edges | `Turan7C4Free.lean` | 84K |

Each directory contains:
- `*.cnf` — base SAT encoding
- `*_extended.cnf` — encoding with symmetry-breaking clauses appended
- `proof_sms.lrat` — LRAT unsatisfiability proof (verified by the Lean theorem)
- `symmetry.json` — symmetry-breaking clauses from SMS

## Generating More Examples

Larger instances (not committed due to size) can be regenerated:

```bash
lake exe cagesGenerateParam <k> <g> <n>
lake exe turanGenerateParam <n> <k> <m>
lake exe murtySimonGenerateParam <n>
```
