#!/bin/bash
# Compile every Lean module in README dependency order; record status per module.
LEAN=/home/coder/lean-toolchain-dl/lean-4.29.0-linux/bin/lean
REPO=/home/coder/numlogic
OUT=/home/coder/review-work/olean
LOGS=/home/coder/review-work/logs
export LEAN_PATH="$OUT"
cd "$REPO/lean" || exit 1
: > "$LOGS/summary.txt"
for module in \
    CollatzDescent CollatzRunDescent CollatzBucketBounds CollatzCoalescence \
    CollatzCoefficient CollatzDigitEnvelope CollatzOddMersenneBasics \
    CollatzMersenneGapTwo CollatzMersenneObstacle CollatzMersenneRigidity \
    CollatzMersenneClockGap CollatzMersenneOddBudget CollatzSecondBlock \
    CollatzBalancedRecord CollatzCutObstruction CollatzUniversalReturn CollatzPowerPrefixes \
    CollatzReachableCut \
    CollatzMersenneAfterShadowRigidity CollatzMersenneMerges CollatzMersenneHard \
    CollatzMersenneHardLift CollatzMersenneHardRealization CollatzMersenneAncestors \
    CollatzTiltedCarry CollatzTiltedWidth CollatzTiltedRecord CollatzTiltedFamily \
    CollatzTiltedDensity CollatzTiltedChecks CollatzTiltedSparse CollatzTiltedDelay \
    CollatzAdaptiveProbe CollatzAdaptiveSeparation CollatzAdaptiveBranch CollatzAdaptiveMemory \
    CollatzParityWords CollatzRewriteBarrier CollatzMersenneShadow \
    CollatzMersenneShadowExitEntry CollatzMersenneShadowExit \
    CollatzMersenneRationalShadow CollatzMersenneSecondary CollatzMersenneShells \
    CollatzShadowTailTest CollatzWidthGrowth CollatzZeroTail CollatzTailControl \
    CollatzRosser CollatzUnitGuard CollatzDyadicGuard CollatzRegisterTable \
    CollatzSparseMachine CollatzIndependence CollatzTwoUnit CollatzReturnDensity \
    CollatzShortConjugacy CollatzPairedCollision CollatzTernaryHistory \
    CollatzHankelBox CollatzHankelGrowth CollatzRankExample \
    CollatzOrderJump CollatzRepeatOrder CollatzOrderDichotomy \
    CollatzSpanBound CollatzQuadratic CollatzLinearContinuation \
    CollatzBitRealize CollatzIntegerRigidity CollatzOrderBounds CollatzOrderExamples \
    CollatzSparseEvens CollatzBalancedPairs \
    CollatzPairDigits CollatzPairWindows CollatzPairCarry CollatzPairPascal \
    CollatzPairGap CollatzPairCertificate CollatzPairOrder CollatzPairTests \
    CollatzGapLanguage CollatzGapCorrection CollatzSeedBound CollatzGapWeight \
    CollatzGapOccupancy CollatzBalancedGaps CollatzMinimumSeed \
    CollatzParityBudget CollatzNaturalApprox CollatzThreeExit CollatzBoundedError
do
  start=$(date +%s)
  "$LEAN" -o "$OUT/$module.olean" "$module.lean" > "$LOGS/$module.log" 2>&1
  rc=$?
  end=$(date +%s)
  echo "$module rc=$rc secs=$((end-start)) loglines=$(wc -l < "$LOGS/$module.log")" >> "$LOGS/summary.txt"
done
echo DONE >> "$LOGS/summary.txt"
