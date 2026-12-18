"""Rebuild the ranking results in isolation and verify their axiom reports.

    python3 -B experiments/SmallMachineRankAudit.py
    python3 -B experiments/SmallMachineRankAudit.py --mathlib /path/to/mathlib4

The optional path is a built Mathlib checkout matching lean-toolchain.
The ordinal, waiting, basin, entropy and marker results use its Lake environment.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
MODULES = """
SmallMachineSlow SmallMachinePump SmallMachineToy SmallMachineToyMinimal
SmallMachineFive SmallMachineFiveArithmetic SmallMachineRegular SmallMachineU
SmallMachineUCell SmallMachineUFront SmallMachineUMersenne SmallMachineUEnvelopeLower
SmallMachineRankCore SmallMachineRankScan SmallMachineRankValues SmallMachineRankLower
SmallMachineRankStep SmallMachineRankCompare SmallMachineRankCheck
CollatzDescent CollatzRunDescent CollatzCutObstruction CollatzPowerPrefixes
SmallMachineRankShadow SmallMachineRankLift SmallMachineRankNear SmallMachineRankDelay
SmallMachineRankOnes SmallMachineRankRise SmallMachineRankBarrier
SmallMachineRankTrailing SmallMachineRankHigh SmallMachineRankSeparation
SmallMachineRankCut SmallMachineRankCutWords SmallMachineRankCutScan
SmallMachineRankCutEdge SmallMachineRankCutCollision SmallMachineRankBand SmallMachineRankWait
SmallMachineRankZeros SmallMachineRankMinusLift SmallMachineRankMinusRise
SmallMachineRankMinusBarrier SmallMachineRankMinusHigh SmallMachineRankMinus
SmallMachineRankMarker SmallMachineRankFlank SmallMachineRankExposure SmallMachineRankShift
SmallMachineRankHighFlank SmallMachineRankHighWait
SmallMachineRankRepeat SmallMachineRankGuard SmallMachineRankTail
SmallMachineRankNumeric SmallMachineRankNumericWait
""".split()
MATHLIB_MODULES = """
SmallMachineRankOrdinal SmallMachineRankHeight
SmallMachineRankPrefixes SmallMachineRankReciprocal SmallMachineRankExceptions
SmallMachineRankScales SmallMachineRankSpacing SmallMachineRankStretch SmallMachineRankPowerWait
SmallMachineRankWaiting
SmallMachineRankDense SmallMachineRankDensity SmallMachineRankRoot SmallMachineRankLead
SmallMachineRankMerge SmallMachineRankBasin SmallMachineRankOffset
SmallMachineRankWrapDensity SmallMachineRankBasinGuard
SmallMachineRankParity SmallMachineRankBallot SmallMachineRankChoose
SmallMachineRankGain SmallMachineRankShiftCount SmallMachineRankRight
SmallMachineRankWindows SmallMachineRankBins SmallMachineRankCoverage
SmallMachineRankGeometric SmallMachineRankAssemble SmallMachineRankPolynomial
SmallMachineRankUpper SmallMachineRankStateBudget SmallMachineRankEntropy
SmallMachineRankAdvice SmallMachineRankWeights SmallMachineRankLogWeight
SmallMachineRankRates SmallMachineRankOptimal SmallMachineRankDistance
SmallMachineRankCycleFloor SmallMachineRankCycleMaximum SmallMachineRankCrossing
SmallMachineRankMarkerTest
SmallMachineRankHighPower SmallMachineRankLookahead SmallMachineRankLookaheadStrict
SmallMachineRankLookaheadSupport SmallMachineRankLookaheadCount SmallMachineRankLookaheadDensity
SmallMachineRankLookaheadWindow SmallMachineRankSublinear SmallMachineRankWindowLimit
SmallMachineRankStopping SmallMachineRankScanRate
SmallMachineRankSurvivorFibers SmallMachineRankTargets
SmallMachineRankEntropyRate SmallMachineRankEntropySlope SmallMachineRankBudgetEntropy
SmallMachineRankSurvivalCurve SmallMachineRankBallotBlocks SmallMachineRankBoundedOrbits
SmallMachineRankPacked SmallMachineRankConfinedRate SmallMachineRankRescale
SmallMachineRankScanCurve SmallMachineRankTargetCurve SmallMachineRankTickTransfer
SmallMachineRankCollision SmallMachineRankCollisionPairs SmallMachineRankCollisionRate
""".split()
THEOREMS = [
    "u_lower", "collatz_lower", "u_ranking", "u_from_rank",
    "shadow_growth", "near_power", "eventual_rise", "rise_successor",
    "no_regular_above", "no_collatz_ranking", "no_high_delayed",
    "no_high_u_delayed", "failed_window", "separation", "alignment",
    "Cut.splice_rule", "Cut.same_comparison", "Cut.shorten",
    "corollary9", "six_state_bound", "finite_test_cost", "square_window", "loglog_wait",
    "pump_zeros", "Minus.unit", "Minus.lift", "Minus.near_power_above",
    "Minus.eventual_rise", "Minus.overshoot", "Minus.rise_successor",
    "Minus.no_regular_above", "Minus.pump_trailing_zeros", "Minus.no_high_delayed",
    "Minus.failed_window", "Minus.return_bound", "Minus.failed_away_from_cycles",
    "Low.flanks", "Low.seed_width", "Low.exposure", "Low.many_odds", "Low.shift",
    "High.flank_bound", "High.linear_wait",
    "lift_shadow", "shadow_eventual", "shadow_time", "pump_middle", "High.Growth.impossible",
    "expandable_ones", "Low.period_pos", "Low.repeat_table",
    "Low.Guard.exclusion", "Low.Guard.exclusion_of_link", "Low.Guard.bounded_exclusion",
    "Low.Guard.universal_guard", "Low.Guard.minimal_ideal", "Low.Guard.guarded_flanks", "Low.Guard.window",
    "Low.tail_affine", "Low.tail_error_sharp", "Low.tail_error_bounds",
    "Low.tail_after_one", "Low.tail_bins",
    "Low.Numeric.accepts", "Low.Numeric.regular", "Low.Numeric.trans", "Low.Numeric.wf",
    "Low.Numeric.guard_full", "Low.Numeric.wrap_link", "Low.Numeric.wraps", "Low.Numeric.no_lower",
    "Low.Numeric.shifted_wait", "Low.Numeric.wait_4096", "Low.Numeric.wait_131072",
]
MATHLIB_THEOREMS = [
    "u_minimum", "collatz_minimum_bound", "u_seed_bound", "collatz_seed_bound",
    "Low.prefixes", "Low.reciprocal_step", "Low.reciprocal_identity", "Low.reciprocal_sum", "Low.small_counts",
    "Low.exceptions", "Low.scales", "Low.spacing", "Low.stretch",
    "Low.power_wait", "Low.regular_power_wait",
    "arithmetic_step", "linear_wait_high", "power_wait",
    "Basin.avoid_count", "Basin.dense_live", "Basin.dense_prefix", "Basin.dense_of_upper",
    "Basin.power_unit", "Basin.period_large", "Basin.lead", "Basin.common",
    "Basin.accepted_block", "Basin.regular_meets_one", "Basin.offset_regular",
    "Basin.offset_count", "Basin.offset_density", "Basin.offset_meets_one",
    "Basin.bounded_offsets", "Basin.guarded_family",
    "Entropy.parity_iff", "Entropy.realize_word", "Entropy.realize",
    "Entropy.ballot_rotate", "Entropy.ballot", "Entropy.threshold_iff",
    "Entropy.choose_bound", "Entropy.tail_bound", "Entropy.critical_ballot",
    "Entropy.gain", "Entropy.shift_count", "Entropy.minimal_right",
    "Entropy.right_guard", "Entropy.right_family", "Entropy.bin_count",
    "Entropy.half_groups", "Entropy.cover", "Entropy.budget",
    "Entropy.assemble", "Entropy.polynomial_loss_explicit", "Entropy.polynomial_loss",
    "Entropy.numeric_weight", "Entropy.numeric_failures", "Entropy.uniform_readers",
    "Entropy.supported_budget", "Entropy.exceeds_budget", "Entropy.lower",
    "Entropy.memory", "Entropy.linear_wait", "Entropy.Advice.regular",
    "Entropy.Advice.trans", "Entropy.Advice.wf", "Entropy.Advice.no_failures",
    "Entropy.Advice.incompatible", "Entropy.near_mode", "Entropy.threshold_log",
    "Entropy.log_weight", "Entropy.lower_rate", "Entropy.upper_rate",
    "Entropy.choose_log", "Entropy.lower_exponent", "Entropy.upper_exponent",
    "Entropy.optimal", "Entropy.distance_trans", "Entropy.distance_wf",
    "Entropy.distance_next", "Entropy.distance_failure_iff", "Entropy.distance_failure_bound",
    "Entropy.distance_failures_zero", "Entropy.noDrop_hits", "Entropy.distance_reproduces",
    "Entropy.cycle_floor_band", "Entropy.cycle_floor", "Entropy.cycle_floor_interval",
    "Entropy.bounded_hits_cycle_by", "Entropy.CycleMax.bounded", "Entropy.cycle_max_floor",
    "Entropy.crossing_card", "Entropy.crossing_bounded", "Entropy.crossing_hits_by",
    "Entropy.crossing_hits", "Entropy.crossing_distance", "Entropy.crossing_failures",
    "Entropy.cycleMaxTest_correct", "Entropy.crossingTest_correct", "Entropy.markerTest_correct",
    "Entropy.testedDistance_correct", "Entropy.orderTest_correct", "Entropy.example_358",
    "Entropy.high_power", "Entropy.high_power_mod", "Entropy.high_power_window",
    "Entropy.Lookahead.trans", "Entropy.Lookahead.wf", "Entropy.Lookahead.rank_spec",
    "Entropy.Lookahead.minimum_drop", "Entropy.Lookahead.rank_on_failure",
    "Entropy.Lookahead.two_widths", "Entropy.Lookahead.no_halving", "Entropy.Lookahead.failure_count",
    "Entropy.Lookahead.rank_shifted", "Entropy.Lookahead.compares_lengths", "Entropy.Lookahead.not_regular",
    "Entropy.Lookahead.immediate", "Entropy.Lookahead.unsupported",
    "Entropy.Lookahead.oneStep_upper", "Entropy.Lookahead.oneStep_lower", "Entropy.Lookahead.oneStep_count",
    "Entropy.Lookahead.missed_density", "Entropy.Lookahead.oneStep_density",
    "Entropy.Lookahead.window_spec", "Entropy.Lookahead.order_trans", "Entropy.Lookahead.order_wf",
    "Entropy.Lookahead.window_safe_at", "Entropy.Lookahead.window_safe", "Entropy.Lookahead.window_cover",
    "Entropy.Lookahead.window_miss", "Entropy.Lookahead.window_iff", "Entropy.Lookahead.failure_iff",
    "Entropy.mem_survivors", "Entropy.survivor_ballot", "Entropy.survivor_count",
    "Entropy.survivor_log", "Entropy.survivor_lower", "Entropy.log_count_mono", "Entropy.survivor_upper",
    "Entropy.Lookahead.windowMax_sublinear", "Entropy.Lookahead.survivors_miss",
    "Entropy.Lookahead.miss_survives", "Entropy.Lookahead.sublinear_exact",
    "Entropy.Lookahead.sublinear_minimal", "Entropy.Lookahead.linear_band", "Entropy.Lookahead.linear_floor",
    "Entropy.Stopping.entropy_eq", "Entropy.Stopping.step_eq", "Entropy.Stopping.interval_count",
    "Entropy.Stopping.long_upper", "Entropy.Stopping.fraction", "Entropy.Stopping.double_fraction",
    "Entropy.Stopping.scan_upper", "Entropy.Stopping.band_gap", "Entropy.Stopping.separation",
    "Entropy.Stopping.full_scan",
    "Entropy.survivor_affine", "Entropy.survivor_odds_eq", "Entropy.survivor_hits_bound",
    "Entropy.target_witness", "Entropy.target_count", "Entropy.target_cost",
    "Entropy.many_targets", "Entropy.many_costly",
    "Entropy.Lookahead.adaptive_cert", "Entropy.Lookahead.adaptive_cost",
    "Entropy.rate_zero", "Entropy.rate_deriv", "Entropy.rate_continuous",
    "Entropy.rate_strict", "Entropy.rate_deriv_zero", "Entropy.rate_loss_limit",
    "Entropy.rate_scan_limit", "Entropy.lossSlope_bounds", "Entropy.small_saving",
    "Entropy.horizon_bounds", "Entropy.horizon_weight", "Entropy.horizon_room",
    "Entropy.horizon_log", "Entropy.survival_curve_log", "Entropy.survival_curve_eventually",
    "Entropy.survival_curve_liminf", "Entropy.ballot_blocks", "Entropy.mem_confined",
    "Entropy.confined_count", "Entropy.confined_miss", "Entropy.packed",
    "Entropy.confined_rate", "Entropy.budget_rescale", "Entropy.Lookahead.scan_floor",
    "Entropy.Lookahead.small_saving_floor", "Entropy.Lookahead.scan_curve",
    "Entropy.Lookahead.tenth_rate", "Entropy.Lookahead.tenth_scan",
    "Entropy.target_cover", "Entropy.target_log", "Entropy.target_curve",
    "Entropy.Lookahead.adaptive_curve",
    "Entropy.prefix_affine", "Entropy.survivor_collision_gap", "Entropy.collision_transfer",
    "Entropy.affine_data", "Entropy.paid_ticks", "Entropy.collision_lift", "Entropy.coll_width",
    "Entropy.mem_pairStarts", "Entropy.pair_disjoint", "Entropy.pair_count",
    "Entropy.pair_exists", "Entropy.survivor_not_injective", "Entropy.pair_log", "Entropy.pair_rate",
]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def mathlib_path(checkout):
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    paths = subprocess.check_output(
        ["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, env=env, text=True
    ).strip()
    return [str((checkout / p).resolve()) for p in paths.split(os.pathsep) if p]


def check_report(report, theorems):
    print(report, end="")
    lines = report.splitlines()
    if len(lines) != len(theorems):
        raise SystemExit("Unexpected Lean diagnostics or missing audit lines")
    for name, line in zip(theorems, lines):
        decl = f"'SmallMachineRank.{name}'"
        if line == decl + " does not depend on any axioms":
            continue
        prefix = decl + " depends on axioms: ["
        if not line.startswith(prefix) or not line.endswith("]"):
            raise SystemExit("Unexpected axiom report for " + decl)
        if set(line[len(prefix):-1].split(", ")) - ALLOWED:
            raise SystemExit("Unexpected axiom in " + decl)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="built Mathlib checkout for Lean 4.29.0")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="machine-rank-") as tmp:
        out = Path(tmp)
        shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
        paths = [tmp]

        def lean(*argv):
            run = subprocess.run(["lean", *argv], cwd=out, text=True,
                                 env=dict(os.environ, LEAN_PATH=os.pathsep.join(paths)),
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise SystemExit(run.stdout or f"Lean failed with {argv}")
            return run.stdout

        def build(source_dir, modules, imports, theorems):
            for name in modules:
                source = name + ".lean"
                shutil.copyfile(source_dir / source, out / source)
                messages = lean("-o", name + ".olean", source)
                if messages.strip():
                    raise SystemExit(messages)
            (out / "Audit.lean").write_text(
                "".join(f"import {name}\n" for name in imports) +
                "".join(f"#print axioms SmallMachineRank.{name}\n" for name in theorems))
            check_report(lean("Audit.lean"), theorems)

        build(LEAN, MODULES, ["SmallMachineRankWait", "SmallMachineRankMinus",
                              "SmallMachineRankFlank", "SmallMachineRankExposure",
                              "SmallMachineRankHighWait", "SmallMachineRankRepeat",
                              "SmallMachineRankGuard", "SmallMachineRankTail",
                              "SmallMachineRankNumericWait"], THEOREMS)
        modules, declarations = len(MODULES), len(THEOREMS)
        if args.mathlib is not None:
            paths.extend(mathlib_path(args.mathlib))
            build(ROOT / "mathlib", MATHLIB_MODULES,
                  ["SmallMachineRankHeight", "SmallMachineRankWaiting",
                   "SmallMachineRankBasinGuard", "SmallMachineRankOptimal",
                   "SmallMachineRankAdvice", "SmallMachineRankMarkerTest",
                   "SmallMachineRankHighPower", "SmallMachineRankLookaheadStrict",
                   "SmallMachineRankLookaheadDensity", "SmallMachineRankWindowLimit",
                   "SmallMachineRankScanRate", "SmallMachineRankTargets",
                   "SmallMachineRankSurvivalCurve", "SmallMachineRankScanCurve",
                   "SmallMachineRankTargetCurve", "SmallMachineRankTickTransfer",
                   "SmallMachineRankCollisionRate"], MATHLIB_THEOREMS)
            modules += len(MATHLIB_MODULES)
            declarations += len(MATHLIB_THEOREMS)
        print(f"Verified {modules} modules and {declarations} declarations.")


if __name__ == "__main__":
    main()
