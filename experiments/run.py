#!/usr/bin/env python3
"""Run LeanSMS experiments and collect timing results as CSV."""

import argparse
import csv
import re
import subprocess
import sys
import time
from pathlib import Path

PROJECT_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = PROJECT_ROOT / "experiments" / "results"
TIMEOUT_SECONDS = 45 * 60

MURTY_SIMON = [{"n": n} for n in range(9, 14)]

TURAN = [
    {"n": 14, "k": 4, "m": 28},
    {"n": 15, "k": 4, "m": 31},
    {"n": 16, "k": 4, "m": 34},
    {"n": 17, "k": 4, "m": 37},
    {"n": 18, "k": 4, "m": 40},
]

CAGES = []
for _k, _g, _max_n in [(3,7,23),(3,8,29),(4,5,18),(4,6,25),(5,5,29),(5,6,41),(6,5,39)]:
    for _n in range(max(_k + 1, _g + 1), _max_n + 1):
        CAGES.append({"n": _n, "k": _k, "g": _g})

CATEGORIES = {
    "murty_simon": {"experiments": MURTY_SIMON, "param_cols": ["n"]},
    "turan": {"experiments": TURAN, "param_cols": ["n", "k", "m"]},
    "cages": {"experiments": CAGES, "param_cols": ["n", "k", "g"]},
}


def build_command(category, params):
    if category == "murty_simon":
        return [".lake/build/bin/murty-simon-generate", str(params["n"])]
    elif category == "turan":
        return [".lake/build/bin/turan-generate", str(params["n"]), str(params["k"]), str(params["m"])]
    elif category == "cages":
        return [".lake/build/bin/cages-generate", str(params["n"]), str(params["k"]), str(params["g"])]
    raise ValueError(f"Unknown category: {category}")


STEP_RE = re.compile(r"^Step (\d+):")
TIME_RE = re.compile(r"^\s*Time:\s*(\d+)\s*ms")
CLAUSES_RE = re.compile(r"Total clauses:\s*(\d+)")
PROOF_RE = re.compile(r"Proof steps:\s*(\d+)")
VERIFIED_RE = re.compile(r"Verified\s+(\d+)\s+of\s+(\d+)\s+clauses")

STEP_TO_FIELD = {1: "cnf_encode", 2: "sms", 3: "sym_clauses_time", 5: "lrat", 6: "lrat_check"}

TIMING_COLS = [
    "total", "cnf_encode", "sms", "sym_clauses_time", "lrat", "lrat_check",
    "num_sym_clauses", "cnf_clauses", "lrat_steps", "success",
]


def run_experiment(category, params):
    cmd = build_command(category, params)
    result = {"category": category, **params,
              "total": None, "cnf_encode": None, "sms": None,
              "sym_clauses_time": None, "lrat": None, "lrat_check": None,
              "cnf_clauses": None, "lrat_steps": None,
              "num_sym_clauses": None, "success": False}

    wall_start = time.monotonic()
    try:
        proc = subprocess.run(
            cmd, capture_output=True, text=True,
            timeout=TIMEOUT_SECONDS, cwd=str(PROJECT_ROOT),
        )
        result["success"] = proc.returncode == 0
    except subprocess.TimeoutExpired:
        result["total"] = round(time.monotonic() - wall_start, 2)
        return result
    except Exception as e:
        print(f"  ERROR: {e}", file=sys.stderr)
        result["total"] = round(time.monotonic() - wall_start, 2)
        return result

    result["total"] = round(time.monotonic() - wall_start, 2)

    current_step = None
    for line in proc.stdout.splitlines():
        m = STEP_RE.match(line)
        if m:
            current_step = int(m.group(1))
        m = TIME_RE.match(line)
        if m and current_step in STEP_TO_FIELD:
            result[STEP_TO_FIELD[current_step]] = round(int(m.group(1)) / 1000.0, 2)
        m = CLAUSES_RE.search(line)
        if m and current_step == 1:
            result["cnf_clauses"] = int(m.group(1))
        m = PROOF_RE.search(line)
        if m:
            result["lrat_steps"] = int(m.group(1))
        m = VERIFIED_RE.search(line)
        if m:
            result["num_sym_clauses"] = int(m.group(1))

    return result


def save_results(results, only_category=None):
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)

    if only_category is None:
        all_param_cols = sorted({c for cfg in CATEGORIES.values() for c in cfg["param_cols"]})
        all_cols = ["category"] + all_param_cols + TIMING_COLS
        with open(RESULTS_DIR / "all_results.csv", "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=all_cols, extrasaction="ignore")
            w.writeheader()
            w.writerows(results)

    cats = [only_category] if only_category else CATEGORIES
    for cat in cats:
        cat_results = [r for r in results if r["category"] == cat]
        if not cat_results:
            continue
        cols = CATEGORIES[cat]["param_cols"] + TIMING_COLS
        with open(RESULTS_DIR / f"{cat}.csv", "w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
            w.writeheader()
            w.writerows(cat_results)


def main():
    parser = argparse.ArgumentParser(description="Run LeanSMS experiments")
    parser.add_argument("--test", action="store_true", help="One experiment per category")
    parser.add_argument("--only", choices=CATEGORIES, help="Run only this category")
    args = parser.parse_args()

    cats = [args.only] if args.only else list(CATEGORIES)
    results = []

    for cat in cats:
        exps = CATEGORIES[cat]["experiments"]
        if args.test:
            exps = exps[:1]
        for i, params in enumerate(exps, 1):
            label = " ".join(f"{k}={v}" for k, v in params.items())
            print(f"[{cat} {i}/{len(exps)}] {label}...", end="", flush=True)
            result = run_experiment(cat, params)
            status = "done" if result["success"] else "FAILED"
            print(f" {status} ({result['total']}s)")
            results.append(result)
            save_results(results, only_category=args.only)
    succeeded = sum(1 for r in results if r["success"])
    print(f"\n{succeeded}/{len(results)} succeeded — results in {RESULTS_DIR}/")


if __name__ == "__main__":
    main()
