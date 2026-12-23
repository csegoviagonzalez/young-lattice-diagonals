import Bridge
import Lean

/-!
# Axiom audit of the three mathematical modules
Fail the build for any additional axiom, even in a private result.
-/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for m in #[`YoungLattice, `YoungAnalysis, `Bridge] do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[idx.toNat]!
    let mut n : Nat := 0
    let mut used : NameSet := {}
    for c in data.constants do
      if c.isTheorem then n := n + 1
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "Unexpected axiom {ax} in {c.name}"
        used := used.insert ax
    if n == 0 then throwError "Empty theorem list in {m}"
    logInfo m!"{m} | declarations {data.constants.size} | theorem entries {n} | {used.toArray}"

#print axioms YoungLattice.assembly
#print axioms YoungAnalytic.uniform_asymptotic
#print axioms YoungAnalytic.moment_limit
#print axioms YoungAnalytic.weighted_limit_Eweighted
#print axioms YoungAnalytic.global_weighted_asymptotic
#print axioms YoungAnalytic.weighted_mass_l1
#print axioms YoungAnalytic.double_decomposition
#print axioms YoungAnalytic.Cdepth_harmonic_limit
#print axioms YoungAnalytic.MZV_depth
#print axioms YoungAnalytic.partition_MZV
#print axioms YoungAnalytic.exp_gamma_MZV
#print axioms YoungAnalytic.Crd_newton
#print axioms YoungAnalytic.Q_harmonic
#print axioms YoungAnalytic.square_summable_expansion
#print axioms YoungAnalytic.finite_total_mass
#print axioms YoungAnalytic.alphabet_proportions
#print axioms YoungAnalytic.prime_diagonals
#print axioms YoungAnalytic.depthCoeff_partitions
#print axioms YoungAnalytic.Crd_mem_zetaRing
#print axioms YoungAnalytic.C_third
#print axioms YoungAnalytic.D_proportions_l1
#print axioms YoungAnalytic.rationalPrefix_Cdepth_limit
#print axioms YoungAnalytic.CnuA
#print axioms YoungAnalytic.CrA_depth_sum
#print axioms YoungAnalytic.meisselMertens_iff_product
#print axioms YoungAnalytic.Q44
