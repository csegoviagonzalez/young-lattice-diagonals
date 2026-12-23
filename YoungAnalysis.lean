import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Young-lattice diagonals with symmetric polynomials
## Analytic part

Lean 4.37.1 and Mathlib v4.37.1. This file imports only Mathlib.
The finite rational formalization is connected in the separate module Bridge.

Indices start at 0. The excess k is r - 1 in the paper, and harm j is 1/(j+1).
C A k denotes C_{k+1}(A), Crd A k d denotes C_{k+1,d}(A).
The empty partition is included. The depth variable is v.
The coefficient operator uses complex Taylor coefficients at zero.
-/

/-! ## 1. Analytic products and locally uniform convergence -/

section Part1
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

/- The index j starts at zero for sequences, and k always means the excess r−1. -/
def phi (a : ℝ) (t : ℂ) := (a : ℂ) * dslope Complex.exp 0 ((a : ℂ)*t)
def Z (a : ℝ) (t : ℂ) := (phi a t - a) / (1 + (a : ℂ))

theorem phi_zero (a : ℝ) : phi a 0 = a := by
  simp [phi, dslope_same, (Complex.hasDerivAt_exp 0).deriv]

theorem phi_mul (a : ℝ) (t : ℂ) :
    t * phi a t = Complex.exp ((a : ℂ)*t) - 1 := by
  unfold phi
  by_cases h : (a : ℂ)*t = 0
  · rw [← mul_assoc, mul_comm t, h, Complex.exp_zero]; ring
  rw [dslope_of_ne _ h, slope_def_field, sub_zero, Complex.exp_zero,
      ← mul_assoc, mul_comm t, mul_div_cancel₀ _ h]

theorem Z_formula (a : ℝ) (t : ℂ) (ht : t ≠ 0) :
    Z a t = (Complex.exp ((a : ℂ)*t) - 1 - a*t)/(t*(1+a)) := by
  rw [← phi_mul, mul_comm (a : ℂ) t, ← mul_sub, mul_div_mul_left _ _ ht]
  rfl

@[simp] theorem Z_zero (a : ℝ) : Z a 0 = 0 := by simp [Z, phi_zero]

theorem phi_entire (a : ℝ) : Differentiable ℂ (phi a) := by
  have hd : Differentiable ℂ (dslope Complex.exp 0) :=
    fun z => ((Complex.differentiable_exp.analyticAt z).dslope 0).differentiableAt
  exact (hd.comp ((differentiable_const (a : ℂ)).mul differentiable_id)).const_mul _

theorem Z_entire (a : ℝ) : Differentiable ℂ (Z a) :=
  ((phi_entire a).sub_const _).div_const _

theorem norm_phi_sub {a : ℝ} {t : ℂ} (h : ‖(a : ℂ)*t‖ ≤ 1) :
    ‖phi a t - a‖ ≤ ‖t‖ * a^2 := by
  by_cases ht : t = 0
  · simp [ht, phi_zero]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr ht)
  rw [← norm_mul, mul_sub, phi_mul, mul_comm t (a : ℂ)]
  refine (Complex.norm_exp_sub_one_sub_id_le h).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact le_of_eq (by ring)

theorem norm_Z {a : ℝ} {t : ℂ} (ha : 0 ≤ a) (h : ‖(a : ℂ)*t‖ ≤ 1) :
    ‖Z a t‖ ≤ ‖t‖ * a^2 := by
  have hb : 1 ≤ ‖1+(a : ℂ)‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_of_nonneg (by linarith)]
    linarith
  rw [Z, norm_div]
  exact (div_le_self (norm_nonneg _) hb).trans (norm_phi_sub h)

def finiteProduct (A : ℕ → ℝ) (n : ℕ) (t : ℂ) :=
  ∏ j ∈ range n, (1 + Z (A j) t)
def limitProduct (A : ℕ → ℝ) (t : ℂ) :=
  ∏' j, (1 + Z (A j) t)

theorem partial_entire (A : ℕ → ℝ) (n : ℕ) : Differentiable ℂ (finiteProduct A n) :=
  Differentiable.fun_finsetProd (f := fun j t => 1 + Z (A j) t)
    (fun _ _ => (differentiable_const _).add (Z_entire _))

theorem small_on_compact {A : ℕ → ℝ} (hs : Summable (fun j => A j ^ 2)) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ t : ℂ, ‖t‖ ≤ R → ‖(A j : ℂ)*t‖ ≤ 1 := by
  have hh : Tendsto (fun j => A j ^ 2 * R^2) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.mul_const (R^2)
  filter_upwards [hh.eventually_le_const zero_lt_one] with j hj t ht
  have : ‖(A j : ℂ)*t‖^2 ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    refine le_trans ?_ hj
    gcongr
  nlinarith

theorem Z_compact {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {K : Set ℂ} (hK : IsCompact K) :
    HasProdUniformlyOn (fun j t => 1 + Z (A j) t) (limitProduct A) K := by
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  apply Summable.hasProdUniformlyOn_nat_one_add (f := fun j t => Z (A j) t) hK (hs.mul_left R)
  · filter_upwards [small_on_compact hs R] with j hj t ht
    exact (norm_Z (ha j) (hj t (hR t ht))).trans
      (mul_le_mul_of_nonneg_right (hR t ht) (sq_nonneg _))
  · intro j
    exact (Z_entire _).continuous.continuousOn

theorem locally_uniform_product {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) :
    TendstoLocallyUniformlyOn (finiteProduct A) (limitProduct A) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  exact fun _ _ hK => (Z_compact ha hs hK).tendstoUniformlyOn_finsetRange

theorem limit_entire {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) : Differentiable ℂ (limitProduct A) :=
  differentiableOn_univ.mp ((locally_uniform_product ha hs).differentiableOn
    (Eventually.of_forall fun n => (partial_entire A n).differentiableOn) isOpen_univ)

theorem deriv_limit {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F f atTop Set.univ) (hd : ∀ n, Differentiable ℂ (F n))
    (k : ℕ) : TendstoLocallyUniformlyOn (fun n => iteratedDeriv k (F n))
      (iteratedDeriv k f) atTop Set.univ := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    apply ih.deriv _ isOpen_univ
    apply Eventually.of_forall
    intro n
    clear ih
    induction k with
    | zero => simpa using (hd n).differentiableOn (s := Set.univ)
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv isOpen_univ

def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0
def Cn (A : ℕ → ℝ) (n k : ℕ) : ℝ := (coeff (finiteProduct A n) k).re
def C (A : ℕ → ℝ) (k : ℕ) : ℝ := (coeff (limitProduct A) k).re

theorem coeff_limit {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (k : ℕ) :
    Tendsto (fun n => coeff (finiteProduct A n) k) atTop (𝓝 (coeff (limitProduct A) k)) :=
  ((deriv_limit (locally_uniform_product ha hs) (partial_entire A) k).tendsto_at
    (Set.mem_univ (0 : ℂ))).const_mul _

theorem diagonal_limit {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (k : ℕ) :
    Tendsto (fun n => Cn A n k) atTop (𝓝 (C A k)) :=
  (Complex.continuous_re.tendsto _).comp (coeff_limit ha hs k)

theorem taylor_entire {f : ℂ → ℂ} (hf : Differentiable ℂ f) (t : ℂ) :
    HasSum (fun k => coeff f k * t^k) (f t) := by
  refine (Complex.hasSum_taylorSeries_of_entire hf 0 t).congr_fun ?_
  intro k
  simp [coeff, smul_eq_mul]
  ring

end YoungAnalytic
end
end Part1

/-! ## 2. Taylor coefficients and positivity -/

section Part2
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

@[simp] theorem coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]
theorem coeff_const (c : ℂ) (k : ℕ) :
    coeff (fun _ => c) k = if k = 0 then c else 0 := by
  cases k <;> simp [coeff, iteratedDeriv_const]

theorem coeff_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (k : ℕ) :
    coeff (fun t => f t * g t) k = ∑ i ∈ range (k+1), coeff f i * coeff g (k-i) := by
  simp only [coeff, iteratedDeriv_fun_mul hf.contDiff.contDiffAt hg.contDiff.contDiffAt,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_choose ℂ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h : (k.factorial : ℂ) ≠ 0 := by positivity
  rw [div_eq_mul_inv, mul_inv]
  field_simp

theorem coeff_sub {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (k : ℕ) :
    coeff (fun t => f t - g t) k = coeff f k - coeff g k := by
  simp only [coeff, iteratedDeriv_fun_sub hf.contDiff.contDiffAt hg.contDiff.contDiffAt, mul_sub]

theorem coeff_add {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (k : ℕ) :
    coeff (fun t => f t + g t) k = coeff f k + coeff g k := by
  simp only [coeff, iteratedDeriv_fun_add hf.contDiff.contDiffAt hg.contDiff.contDiffAt, mul_add]

theorem coeff_const_mul (c : ℂ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    coeff (fun t => c * f t) k = c * coeff f k := by
  simp only [coeff, iteratedDeriv_const_mul c hf.contDiff.contDiffAt]
  ring

theorem coeff_shift {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) :
    coeff (fun t => t * f t) (k+1) = coeff f k := by
  rw [coeff_mul (f := fun t => t) differentiable_id hf,
    sum_eq_single_of_mem 1 (by simp)]
  · simp [coeff, iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [coeff, iteratedDeriv_fun_id_zero, hi]

theorem coeff_phi (a : ℝ) (k : ℕ) :
    coeff (phi a) k = (a:ℂ)^(k+1) / (↑(k+1).factorial : ℂ) := by
  rw [← coeff_shift (phi_entire a), funext (phi_mul a)]
  have h : Differentiable ℂ (fun t => Complex.exp ((a:ℂ)*t)) := by fun_prop
  rw [coeff_sub h (differentiable_const _), coeff_const]
  simp only [coeff, iteratedDeriv_cexp_const_mul]; simp [div_eq_mul_inv, mul_comm]

theorem coeff_Z_succ (a : ℝ) (k : ℕ) :
    coeff (Z a) (k+1) = (a:ℂ)^(k+2) / ((k+2).factorial : ℂ) / (1+(a:ℂ)) := by
  have h : coeff (Z a) (k+1) = coeff (fun t => phi a t - (a:ℂ)) (k+1) / (1+a) := by
    unfold coeff Z
    rw [iteratedDeriv_div_const, mul_div_assoc]
  rw [h, coeff_sub (phi_entire _) (differentiable_const _), coeff_const, coeff_phi]
  simp

def b (a : ℝ) (k : ℕ) : ℝ := if k = 0 then 1 else
    a^(k+1) / ((k+1).factorial : ℝ) / (1+a)

theorem coeff_factor (a : ℝ) (k : ℕ) :
    coeff (fun t => 1 + Z a t) k = (b a k : ℂ) := by
  cases k with
  | zero => simp [b]
  | succ k =>
    rw [coeff_add (differentiable_const _) (Z_entire _), coeff_const, coeff_Z_succ]
    simp [b]

theorem b_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ b a k := by
  unfold b
  split <;> positivity

/-- Nonnegative real coefficient recurrence, indexed by excess. -/
def massCoeff (A : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k => ∑ i ∈ range (k+1), b (A n) i * massCoeff A n (k-i)

theorem finite_coeff (A : ℕ → ℝ) (n k : ℕ) :
    coeff (finiteProduct A n) k = (massCoeff A n k : ℂ) := by
  induction n generalizing k with
  | zero =>
    have he : finiteProduct A 0 = fun _ => 1 := by ext; simp [finiteProduct]
    rw [he, coeff_const]; cases k <;> simp [massCoeff]
  | succ n ih =>
    have he : finiteProduct A (n+1) = fun t => (1 + Z (A n) t) * finiteProduct A n t := by
      funext t; simp [finiteProduct, prod_range_succ, mul_comm]
    rw [he, coeff_mul (f := fun t => 1 + Z (A n) t) ((differentiable_const _).add (Z_entire _)) (partial_entire A n)]
    simp only [coeff_factor, ih, massCoeff, Complex.ofReal_sum, Complex.ofReal_mul]

theorem Cn_eq (A : ℕ → ℝ) (n k : ℕ) : Cn A n k = massCoeff A n k := by
  rw [Cn, finite_coeff, Complex.ofReal_re]

theorem massCoeff_nonneg {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (n k : ℕ) :
    0 ≤ massCoeff A n k := by
  induction n generalizing k with
  | zero => simp [massCoeff]; split <;> simp
  | succ n ih =>
    rw [massCoeff]
    exact sum_nonneg fun i _ => mul_nonneg (b_nonneg (ha n) i) (ih _)

theorem massCoeff_mono {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (k : ℕ) :
    Monotone (fun n => massCoeff A n k) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [massCoeff]
  have h := single_le_sum (f := fun i => b (A n) i * massCoeff A n (k-i))
    (fun i _ => mul_nonneg (b_nonneg (ha n) i) (massCoeff_nonneg ha n _))
    (show 0 ∈ range (k+1) by simp)
  simpa only [b, ite_true, one_mul, Nat.sub_zero] using h

theorem C_nonneg {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (k : ℕ) : 0 ≤ C A k :=
  ge_of_tendsto (diagonal_limit ha hs k)
    (Eventually.of_forall fun n => by rw [Cn_eq]; exact massCoeff_nonneg ha n k)

theorem C_pos {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (ha0 : 0 < A 0) (k : ℕ) : 0 < C A k := by
  have h : massCoeff A 1 k ≤ C A k := by
    apply ge_of_tendsto (diagonal_limit ha hs k)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Cn_eq]
    exact massCoeff_mono ha k hn
  refine lt_of_lt_of_le ?_ h
  change 0 < massCoeff A (0+1) k
  rw [massCoeff]
  apply sum_pos' (fun i _ => mul_nonneg (b_nonneg (ha 0) i) (massCoeff_nonneg ha 0 _))
  refine ⟨k, by simp, ?_⟩
  simp [massCoeff, b]
  split <;> positivity

theorem limit_coeff_real {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (k : ℕ) :
    coeff (limitProduct A) k = (C A k : ℂ) := by
  apply tendsto_nhds_unique (coeff_limit ha hs k)
  simpa only [Function.comp_def, Cn_eq, finite_coeff] using
    (Complex.continuous_ofReal.tendsto _).comp (diagonal_limit ha hs k)

theorem square_summable_expansion {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (t : ℂ) :
    HasSum (fun k => (C A k : ℂ) * t^k) (∏' j, (1 + Z (A j) t)) := by
  simpa only [limit_coeff_real ha hs, limitProduct] using taylor_entire (limit_entire ha hs) t

end YoungAnalytic
end
end Part2

/-! ## 3. The total mass and the square-summability criterion -/

section Part3
/-!
# Total mass of an arbitrary nonnegative alphabet
The terms are indexed starting at zero. The harmonic alphabet starts at 1.
Both directions of the finiteness criterion use positive factors. We use
Cauchy's mean value theorem to bound the logarithmic summands globally.
-/

open Filter Finset
open scoped Topology

noncomputable section

namespace YoungAnalytic

/-- The logarithm of the local normalized mass. -/
def logDefect (x : ℝ) := x - Real.log (1 + x)

theorem logDefect_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logDefect x := by
  unfold logDefect
  linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)]

theorem exp_logDefect {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (logDefect x) = Real.exp x / (1 + x) := by
  rw [logDefect, Real.exp_sub, Real.exp_log (by linarith)]

theorem logDefect_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt logDefect (x / (1+x)) x := by
  have hn : 1 + x ≠ 0 := by linarith
  have h := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log hn)
  rw [show x / (1+x) = 1 - 1/(1+x) by field_simp; ring]
  exact h

/-- Cauchy's mean value theorem, applied to the defect and the square. -/
theorem logDefect_bounds {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ 2 * (1+x) * logDefect x ∧ logDefect x ≤ x ^ 2 / 2 := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simp [logDefect]
  have hd : ContinuousOn logDefect (Set.Icc 0 x) :=
    fun _ hy => (logDefect_deriv hy.1).continuousAt.continuousWithinAt
  obtain ⟨c, ⟨hc, hcx⟩, hEq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    logDefect (fun y => y / (1+y)) h hd (fun _ hy => logDefect_deriv hy.1.le)
    (fun y => y ^ 2) (fun y => 2*y) (by fun_prop)
    (fun y _ => by simpa [Pi.pow_def] using (hasDerivAt_id' y).pow 2)
  have hz : logDefect 0 = 0 := by simp [logDefect]
  simp only [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hEq
  have e : x^2 = 2*(1+c)*logDefect x := by
    apply mul_right_cancel₀ hc.ne'
    rw [← mul_div_assoc] at hEq
    have hm := (div_eq_iff (by linarith : 1 + c ≠ 0)).mp hEq
    rw [hm]
    ring
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hcx.le) (logDefect_nonneg hx)]
  · nlinarith [mul_nonneg hc.le (logDefect_nonneg hx)]

variable {a : ℕ → ℝ}

theorem summable_logDefect (ha : ∀ i, 0 ≤ a i) (h : Summable (fun i => a i ^ 2)) :
    Summable (fun i => logDefect (a i)) := by
  exact (h.div_const 2).of_nonneg_of_le (fun i => logDefect_nonneg (ha i))
    (fun i => (logDefect_bounds (ha i)).2)

theorem summable_sq_of_logDefect (ha : ∀ i, 0 ≤ a i)
    (h : Summable (fun i => logDefect (a i))) : Summable (fun i => a i ^ 2) := by
  apply (h.mul_left 4).of_norm_bounded_eventually
  filter_upwards [h.tendsto_cofinite_zero.eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/4)] with i hi
  have hl := (logDefect_bounds (ha i)).1
  have hs : a i ≤ 1 := by
    by_contra! hi'
    nlinarith [mul_nonneg (ha i) (sub_nonneg.mpr hi.le), sq_nonneg (a i - 1)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (logDefect_nonneg (ha i)))

theorem mass_hasProd (ha : ∀ i, 0 ≤ a i) (h : Summable (fun i => a i ^ 2)) :
    HasProd (fun i => Real.exp (a i) / (1 + a i)) (Real.exp (∑' i, logDefect (a i))) := by
  exact (summable_logDefect ha h).hasSum.rexp.congr_fun (fun i => (exp_logDefect (ha i)).symm)

theorem logDefect_finite_product (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∏ i ∈ range n, Real.exp (a i) / (1 + a i) =
      Real.exp (∑ i ∈ range n, logDefect (a i)) := by
  rw [Real.exp_sum]
  exact prod_congr rfl (fun i _ => (exp_logDefect (ha i)).symm)

theorem logDefect_hasSum_of_tendsto (ha : ∀ i, 0 ≤ a i) {L : ℝ}
    (h : Tendsto (fun n : ℕ => ∏ i ∈ range n, Real.exp (a i) / (1 + a i))
      atTop (𝓝 L)) : HasSum (fun i => logDefect (a i)) (Real.log L) := by
  have h₁ : 1 ≤ L := by
    apply ge_of_tendsto h
    filter_upwards with n
    rw [logDefect_finite_product ha]
    exact Real.one_le_exp_iff.mpr (sum_nonneg (fun i _ => logDefect_nonneg (ha i)))
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => logDefect_nonneg (ha i))]
  apply (h.log (by linarith : L ≠ 0)).congr'
  filter_upwards with n
  rw [logDefect_finite_product ha, Real.log_exp]

/-- The convergence criterion for T(A), including the converse. -/
theorem finite_total_mass (ha : ∀ i, 0 ≤ a i) :
    Multipliable (fun i => Real.exp (a i) / (1 + a i)) ↔ Summable (fun i => a i ^ 2) := by
  constructor
  · intro h
    apply summable_sq_of_logDefect ha
    exact (logDefect_hasSum_of_tendsto ha h.hasProd.tendsto_prod_nat).summable
  · exact fun h => (mass_hasProd ha h).multipliable

theorem total_mass_bounds (ha : ∀ i, 0 ≤ a i) (h : Summable (fun i => a i ^ 2)) :
    1 ≤ (∏' i, Real.exp (a i) / (1 + a i)) ∧
    (∏' i, Real.exp (a i) / (1 + a i)) ≤ Real.exp ((∑' i, a i ^ 2) / 2) := by
  rw [(mass_hasProd ha h).tprod_eq]
  constructor
  · exact Real.one_le_exp_iff.mpr (tsum_nonneg fun i => logDefect_nonneg (ha i))
  · apply Real.exp_le_exp.mpr
    rw [← tsum_div_const]
    exact (summable_logDefect ha h).tsum_le_tsum
      (fun i => (logDefect_bounds (ha i)).2) (h.div_const 2)

/-- The partial harmonic product telescopes. -/
theorem harmonic_logDefect_sum (n : ℕ) :
    ∑ i ∈ range n, logDefect (((i : ℝ) + 1)⁻¹) =
      (harmonic n : ℝ) - Real.log (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, harmonic_succ, logDefect]
    push_cast
    have hr : 1 + ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1 + 1) / (n+1) := by
      field_simp
    rw [hr, Real.log_div (by positivity) (by positivity)]
    ring

theorem harmonic_logDefect_hasSum :
    HasSum (fun i : ℕ => logDefect (((i : ℝ) + 1)⁻¹)) Real.eulerMascheroniConstant := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => logDefect_nonneg (by positivity))]
  simp_rw [harmonic_logDefect_sum]
  exact Real.tendsto_harmonic_sub_log_add_one

theorem harmonic_total_mass :
    HasProd (fun i : ℕ => Real.exp (((i : ℝ) + 1)⁻¹) / (1 + ((i : ℝ) + 1)⁻¹))
      (Real.exp Real.eulerMascheroniConstant) := by
  exact harmonic_logDefect_hasSum.rexp.congr_fun
    (fun i => (exp_logDefect (x := ((i : ℝ) + 1)⁻¹) (by positivity)).symm)

theorem harmonic_square_summable :
    Summable (fun i : ℕ => (((i : ℝ) + 1)⁻¹) ^ 2) :=
  summable_sq_of_logDefect (a := fun i => ((i : ℝ) + 1)⁻¹)
    (fun _ => by positivity) harmonic_logDefect_hasSum.summable

end YoungAnalytic

end
end Part3

/-! ## 4. The regularized master product on the complex plane -/

section Part4
/-!
# Uniform convergence of the renormalized two-variable master function

For the reciprocal alphabet, removing the linear exponential from each
factor makes its difference from one locally summable, uniformly in both
complex variables. The remaining exponential is controlled by Euler's
constant. This proof works on the whole plane in each variable.
-/

noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

def harm (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹

theorem harm_nonneg (j : ℕ) : 0 ≤ harm j := by unfold harm; positivity

theorem harm_sq : Summable (fun j => harm j ^ 2) := harmonic_square_summable

def master (n : ℕ) (z t : ℂ) : ℂ :=
  ∏ j ∈ range n, (1 + z * phi (harm j) t)

theorem master_entire (n : ℕ) (z : ℂ) : Differentiable ℂ (master n z) :=
  Differentiable.fun_finsetProd (f := fun j t => 1 + z * phi (harm j) t)
    (fun j _ => (differentiable_const _).add ((phi_entire (harm j)).const_mul z))

def regularized (a : ℝ) (z t : ℂ) :=
  (1 + z * phi a t) * Complex.exp (-((a : ℂ) * z)) - 1

theorem regularized_continuous (a : ℝ) :
    Continuous (fun p : ℂ × ℂ => regularized a p.1 p.2) := by
  have h := (phi_entire a).continuous
  unfold regularized
  fun_prop

theorem norm_regularized {a : ℝ} {z t : ℂ} {R S : ℝ}
    (hz : ‖z‖ ≤ R) (ht : ‖t‖ ≤ S)
    (h : ‖(a : ℂ) * z‖ ≤ 1) (h' : ‖(a : ℂ) * t‖ ≤ 1) :
    ‖regularized a z t‖ ≤ ((R*S + R^2) * Real.exp 1) * a^2 := by
  have he : Complex.exp ((a : ℂ) * z) * Complex.exp (-((a : ℂ) * z)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hid : regularized a z t =
      (z * (phi a t - a) - (Complex.exp ((a : ℂ) * z) - 1 - a*z)) *
        Complex.exp (-((a : ℂ) * z)) := by
    unfold regularized
    linear_combination he
  have hr : ‖Complex.exp (-((a : ℂ) * z))‖ ≤ Real.exp 1 :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by rwa [norm_neg]))
  have hb₁ : ‖z * (phi a t - a)‖ ≤ R*S*a^2 := by
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hz ((norm_phi_sub h').trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)))
      (norm_nonneg _) ((norm_nonneg _).trans hz)
  have hb₂ : ‖Complex.exp ((a : ℂ)*z) - 1 - a*z‖ ≤ R^2*a^2 := by
    refine (Complex.norm_exp_sub_one_sub_id_le h).trans ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
    gcongr
  rw [hid, norm_mul]
  have hb := (norm_sub_le _ _).trans (add_le_add hb₁ hb₂)
  refine (mul_le_mul hb hr (norm_nonneg _) ((norm_nonneg _).trans hb)).trans_eq ?_
  ring

def regularizedLimit (p : ℂ × ℂ) :=
  ∏' j, (1 + regularized (harm j) p.1 p.2)

def masterLimit (z t : ℂ) :=
  Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z) * regularizedLimit (z,t)

theorem regularized_locally_uniform :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) => ∏ j ∈ range n, (1 + regularized (harm j) p.1 p.2))
      regularizedLimit atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨S,hS⟩ := hK.exists_bound_of_continuousOn continuous_snd.continuousOn
  apply HasProdUniformlyOn.tendstoUniformlyOn_finsetRange
    (f := fun j (p : ℂ × ℂ) => 1 + regularized (harm j) p.1 p.2)
  apply Summable.hasProdUniformlyOn_nat_one_add
    (f := fun j (p : ℂ × ℂ) => regularized (harm j) p.1 p.2) hK
    (harm_sq.mul_left ((R*S + R^2) * Real.exp 1))
  · filter_upwards [small_on_compact harm_sq R, small_on_compact harm_sq S]
      with j hj hj' p hp
    exact norm_regularized (hR p hp) (hS p hp) (hj _ (hR p hp)) (hj' _ (hS p hp))
  · exact fun j => (regularized_continuous (harm j)).continuousOn

theorem master_prefactor_limit :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) =>
        Complex.exp ((((harmonic n : ℝ) - Real.log n : ℝ) : ℂ) * p.1))
      (fun p => Complex.exp ((Real.eulerMascheroniConstant : ℂ) * p.1))
      atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  have hc : Tendsto (fun n : ℕ => (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ)) atTop
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
  have hu : TendstoUniformlyOn
      (fun n : ℕ => fun p : ℂ × ℂ => (((harmonic n : ℝ) - Real.log n : ℝ) : ℂ) * p.1)
      (fun p => (Real.eulerMascheroniConstant : ℂ) * p.1) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hh := ((hc.const_sub (Real.eulerMascheroniConstant : ℂ)).norm.mul_const R)
    rw [sub_self, norm_zero, zero_mul] at hh
    filter_upwards [hh.eventually_lt_const hε] with n hn p hp
    rw [dist_eq_norm, ← sub_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hR p hp) (norm_nonneg _)) hn
  exact hu.comp_cexp (hK.bddAbove_image (by fun_prop))

theorem harmonic_sum (n : ℕ) :
    ∑ j ∈ range n, (harm j : ℂ) = ((harmonic n : ℝ) : ℂ) := by
  simp [harmonic, harm]

theorem renormalize_master (n : ℕ) (z t : ℂ) :
    Complex.exp ((((harmonic n : ℝ) - Real.log n : ℝ) : ℂ) * z) *
      (∏ j ∈ range n, (1 + regularized (harm j) z t)) =
    Complex.exp (-(Real.log n : ℂ) * z) * master n z t := by
  simp only [regularized, show ∀ x : ℂ, 1 + (x - 1) = x by intro x; ring]
  rw [prod_mul_distrib, ← Complex.exp_sum, sum_neg_distrib, ← sum_mul, harmonic_sum]
  unfold master
  rw [mul_left_comm, ← Complex.exp_add, Complex.ofReal_sub]
  have h : ((((harmonic n : ℝ) : ℂ) - (Real.log n : ℂ)) * z) +
      -(((harmonic n : ℝ) : ℂ) * z) = -(Real.log n : ℂ) * z := by ring
  rw [h, mul_comm]

theorem master_locally_uniform :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) (p : ℂ × ℂ) =>
        Complex.exp (-(Real.log n : ℂ) * p.1) * master n p.1 p.2)
      (fun p => masterLimit p.1 p.2) atTop Set.univ := by
  have hreg : ContinuousOn regularizedLimit Set.univ := by
    apply regularized_locally_uniform.continuousOn
    apply Eventually.frequently
    filter_upwards with n
    exact (continuous_finsetProd (f := fun j (p : ℂ × ℂ) => 1 + regularized (harm j) p.1 p.2) (range n) (fun j _ =>
      continuous_const.add (regularized_continuous (harm j)))).continuousOn
  apply (master_prefactor_limit.fun_mul₀ regularized_locally_uniform (by fun_prop) hreg).congr
  exact fun n p _ => renormalize_master n p.1 p.2

end YoungAnalytic
end
end Part4

/-! ## 5. Logarithmic moments and convergence of discrete masses -/

section Part5
/-! # §4. Logarithmic weights

For a fixed r, w n i represents E_{i,i+r-1}(n).
Two real evaluations of the length generating polynomial, one on
each side of 1, suffice for the logarithmic moment. This proof avoids
differentiating a logarithm of a complex generating function.
-/

noncomputable section
namespace YoungAnalytic

open Filter Finset Real
open scoped Topology

/-- The polynomial D_r(n;z), for real z. -/
def lengthPGF (w : ℕ → ℕ → ℝ) (n : ℕ) (z : ℝ) :=
  ∑ i ∈ range (n+1), w n i * z^i

/-- The logarithmically weighted diagonal A_r(n). -/
def logMass (w : ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ i ∈ range (n+1), w n i * log ((i : ℝ) + r)

/-- Finite expectation with length probabilities w n i / D_r(n;1). -/
def logMoment (w : ℕ → ℕ → ℝ) (r n : ℕ) :=
  ∑ i ∈ range (n+1), (w n i / lengthPGF w n 1) * log ((i : ℝ) + r)

theorem logMoment_div (w : ℕ → ℕ → ℝ) (r n : ℕ) :
    logMoment w r n = logMass w r n / lengthPGF w n 1 := by
  unfold logMoment logMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem logMass_eq_expectation (w : ℕ → ℕ → ℝ) (r n : ℕ)
    (h : lengthPGF w n 1 ≠ 0) :
    logMass w r n = lengthPGF w n 1 * logMoment w r n := by
  rw [logMoment_div, mul_div_cancel₀ _ h]

private theorem log_comparison {x y b : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hb : 0 < b) :
    log x ≤ log y + exp (b*(x-y))/b := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rcases le_total x y with h|h
  · exact (log_le_log hx' h).trans (le_add_of_nonneg_right (by positivity))
  have ht := log_le_sub_one_of_pos (div_pos hx' hy')
  rw [log_div hx'.ne' hy'.ne'] at ht
  have ha : x / y - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy']
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy)]
  have he : x-y ≤ exp (b*(x-y))/b := by
    rw [le_div_iff₀ hb]
    linarith [add_one_le_exp (b*(x-y))]
  linarith

private theorem pgf_exponent (i : ℕ) {x z : ℝ} (hx : 0 < x)
    (hz : 0 < z) (hl : log z ≠ 0) :
    exp (log z * (i - (z-1)/log z * log x)) = z^i * x / x^z := by
  rw [show log z * (i - (z-1)/log z * log x) =
      i * log z + log x - log x * z by field_simp; ring,
     exp_sub, exp_add, exp_natCast_mul, exp_log hz, exp_log hx, rpow_def_of_pos hx]

theorem log_upper {r n i : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hr : 1 ≤ r) (hz : 1 < z) :
    log ((i : ℝ)+r) ≤ log (log n) + log ((z-1)/log z + r) +
      z^i * n / (n : ℝ)^z / log z := by
  have hb := log_pos hz
  have ha := div_pos (sub_pos.mpr hz) hb
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hi : (1 : ℝ) ≤ (i : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hy : (1 : ℝ) ≤ (z-1)/log z * log n + r := by nlinarith
  have he := log_comparison hi hy hb
  rw [show (i : ℝ) + r - ((z-1)/log z * log n + r) =
      i - (z-1)/log z * log n by ring,
    pgf_exponent i hn (by linarith) hb.ne'] at he
  refine he.trans (add_le_add_left ?_ _)
  rw [← log_mul (by linarith : log n ≠ 0) (by positivity)]
  exact log_le_log (by linarith) (by nlinarith)

theorem log_lower {r n i : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hr : 1 ≤ r) (hz : 0 < z) (hz' : z < 1) :
    log (log n) + log ((z-1)/log z) - z^i * n / (n : ℝ)^z / (-log z) ≤
        log ((i : ℝ)+r) := by
  have hb := log_neg hz hz'
  have ha := div_pos_of_neg_of_neg (sub_neg.mpr hz') hb
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hi : (1 : ℝ) ≤ (i : ℝ) + r := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hy : (1 : ℝ) ≤ (z-1)/log z * log n + r := by nlinarith
  have he := log_comparison hy hi (neg_pos.mpr hb)
  rw [show -log z * ((z-1)/log z * log n + r - (i+r)) =
      log z * (i - (z-1)/log z * log n) by ring,
    pgf_exponent i hn hz hb.ne] at he
  rw [sub_le_iff_le_add, ← log_mul (by linarith : log n ≠ 0) ha.ne']
  exact (log_le_log (mul_pos (show 0 < log n by linarith) ha)
    (show log n * ((z-1)/log z) ≤ (z-1)/log z * log n + r by nlinarith)).trans he

/-- Discrete convergence in ℓ¹ from pointwise convergence and convergence
of the total masses, as used in §§4 and 7. -/
theorem mass_l1 {p : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hp : ∀ n i, 0 ≤ p n i) (hc : ∀ i, 0 ≤ c i)
    (hps : ∀ n, Summable (p n)) (hcs : Summable c)
    (hpoint : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (c i)))
    (hmass : Tendsto (fun n => ∑' i, p n i) atTop (𝓝 (∑' i, c i))) :
    Tendsto (fun n => ∑' i, |p n i - c i|) atTop (𝓝 0) := by
  let q (n i : ℕ) := min (p n i) (c i)
  have hq : ∀ n i, 0 ≤ q n i := fun n i => le_min (hp n i) (hc i)
  have hqs : ∀ n, Summable (q n) := fun n =>
    Summable.of_nonneg_of_le (hq n) (fun _ => min_le_right _ _) hcs
  have hqL : Tendsto (fun n => ∑' i, q n i) atTop (𝓝 (∑' i, c i)) := by
    refine tendsto_tsum_of_dominated_convergence (f := q) hcs ?_ ?_
    · intro i
      simpa only [min_self] using (hpoint i).min (tendsto_const_nhds (x := c i))
    · exact Eventually.of_forall fun n i => by
        rw [Real.norm_of_nonneg (hq n i)]
        exact min_le_right _ _
  have hEq (n : ℕ) : ∑' i, |p n i - c i| =
      ((∑' i, p n i) + (∑' i, c i)) - ((∑' i, q n i) + (∑' i, q n i)) := by
    rw [← (hps n).tsum_add hcs, ← (hqs n).tsum_add (hqs n),
      ← ((hps n).add hcs).tsum_sub ((hqs n).add (hqs n))]
    apply tsum_congr
    intro i
    simp only [q]
    rcases le_total (p n i) (c i) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp_rw [hEq]
  simpa only [sub_self] using
    (hmass.add (tendsto_const_nhds (x := ∑' i, c i))).sub (hqL.add hqL)

/-- Pointwise convergence survives normalization by the total masses. -/
theorem normalized_mass_pointwise {p : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hpoint : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (c i)))
    (hmass : Tendsto (fun n => ∑' i, p n i) atTop (𝓝 (∑' i, c i)))
    (hpos : 0 < ∑' i, c i) (i : ℕ) :
    Tendsto (fun n => p n i / (∑' j, p n j)) atTop (𝓝 (c i / (∑' j, c j))) :=
  (hpoint i).div hmass hpos.ne'

/-- Simultaneous convergence of normalized proportions in ℓ¹. -/
theorem normalized_mass_l1 {p : ℕ → ℕ → ℝ} {c : ℕ → ℝ}
    (hp : ∀ n i, 0 ≤ p n i) (hc : ∀ i, 0 ≤ c i)
    (hps : ∀ n, Summable (p n)) (hcs : Summable c)
    (hpoint : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (c i)))
    (hmass : Tendsto (fun n => ∑' i, p n i) atTop (𝓝 (∑' i, c i)))
    (hpos : 0 < ∑' i, c i) :
    Tendsto (fun n => ∑' i, |p n i / (∑' j, p n j) - c i / (∑' j, c j)|)
      atTop (𝓝 0) := by
  refine mass_l1 (p := fun n i => p n i / (∑' j, p n j))
    (c := fun i => c i / (∑' j, c j)) (fun n i =>
      div_nonneg (hp n i) (tsum_nonneg (hp n))) (fun i => div_nonneg (hc i) hpos.le)
    (fun n => (hps n).div_const _) (hcs.div_const _)
    (normalized_mass_pointwise hpoint hmass hpos) ?_
  simp_rw [tsum_div_const]
  exact hmass.div hmass hpos.ne'

/-- Finite upper estimate for each fixed real tilt z > 1. -/
theorem logMass_upper {w : ℕ → ℕ → ℝ} {n r : ℕ} {z : ℝ}
    (hw : ∀ i ∈ range (n+1), 0 ≤ w n i) (hn : 0 < (n : ℝ)) (ht : 1 < log n)
    (hr : 1 ≤ r) (hz : 1 < z) :
    logMass w r n ≤ lengthPGF w n 1 * (log (log n) + log ((z-1)/log z + r)) +
      lengthPGF w n z * n / (n : ℝ)^z / log z := by
  unfold logMass lengthPGF
  simp only [one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (log_upper (i := i) hn ht hr hz) (hw i hi)
  exact h.trans_eq (by simp only [div_eq_mul_inv]; ring)

/-- Finite lower estimate for each fixed real tilt 0 < z < 1. -/
theorem logMass_lower {w : ℕ → ℕ → ℝ} {n r : ℕ} {z : ℝ}
    (hw : ∀ i ∈ range (n+1), 0 ≤ w n i) (hn : 0 < (n : ℝ)) (ht : 1 < log n)
    (hr : 1 ≤ r) (hz : 0 < z) (hz' : z < 1) :
    lengthPGF w n 1 * (log (log n) + log ((z-1)/log z)) -
      lengthPGF w n z * n / (n : ℝ)^z / (-log z) ≤ logMass w r n := by
  unfold logMass lengthPGF
  simp only [one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left (log_lower (i := i) hn ht hr hz hz') (hw i hi)
  exact le_trans (le_of_eq (by simp only [div_eq_mul_inv]; ring : _ = _)) h

theorem logarithmic_sandwich_limit (D : ℕ → ℝ → ℝ)
    (z b t C K : ℝ)
    (h : Tendsto (fun n => D n 1 / n) atTop (𝓝 C))
    (hz : Tendsto (fun n => D n z / (n : ℝ)^z) atTop (𝓝 K)) :
    Tendsto (fun n =>
      (D n 1 * (log (log n) + b) + D n z * n / (n : ℝ)^z / t) /
      ((n : ℝ) * log (log n))) atTop (𝓝 C) := by
  have hL : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => 1 + b / log (log n)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hL.const_div_atTop b).const_add 1
  have h2 := (hz.div_const t).div_atTop hL
  have hs := (h.mul h1).add h2
  rw [mul_one, add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0] with n hlog hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [div_eq_mul_inv, mul_inv_rev]
  have hc := mul_inv_cancel₀ hn'.ne'
  have hd := mul_inv_cancel₀ hlog.ne'
  grind

/-- The fixed-diagonal logarithmic asymptotic (T6) follows from just three
real evaluations of P5. No derivatives or complex nonvanishing are needed. -/
theorem weighted_diagonal_asymptotic {w : ℕ → ℕ → ℝ} {r : ℕ} {C a b A B : ℝ}
    (hw : ∀ n i, i ∈ range (n+1) → 0 ≤ w n i) (hr : 1 ≤ r)
    (ha : 0 < a) (ha' : a < 1) (hb : 1 < b)
    (h : Tendsto (fun n => lengthPGF w n 1 / n) atTop (𝓝 C))
    (hl : Tendsto (fun n => lengthPGF w n a / (n : ℝ)^a) atTop (𝓝 A))
    (hu : Tendsto (fun n => lengthPGF w n b / (n : ℝ)^b) atTop (𝓝 B)) :
    Tendsto (fun n => logMass w r n / ((n : ℝ) * log (log n))) atTop (𝓝 C) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (logarithmic_sandwich_limit (lengthPGF w) a (log ((a-1)/log a)) (log a) C A h hl)
    (logarithmic_sandwich_limit (lengthPGF w) b (log ((b-1)/log b + r)) (log b) C B h hu)
  · filter_upwards [hL.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with n ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg hn'.le (log_pos ht).le)
    simpa only [div_neg, sub_neg_eq_add] using logMass_lower (hw n) hn' ht hr ha ha'
  · filter_upwards [hL.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with n ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (logMass_upper (hw n) hn' ht hr hb)
      (mul_nonneg hn'.le (log_pos ht).le)

/-- The expected logarithm divided by log log n tends to one. -/
theorem logarithmic_moment_asymptotic {w : ℕ → ℕ → ℝ} {r : ℕ} {C a b A B : ℝ}
    (hw : ∀ n i, i ∈ range (n+1) → 0 ≤ w n i) (hr : 1 ≤ r)
    (ha : 0 < a) (ha' : a < 1) (hb : 1 < b) (hC : 0 < C)
    (h : Tendsto (fun n => lengthPGF w n 1 / n) atTop (𝓝 C))
    (hl : Tendsto (fun n => lengthPGF w n a / (n : ℝ)^a) atTop (𝓝 A))
    (hu : Tendsto (fun n => lengthPGF w n b / (n : ℝ)^b) atTop (𝓝 B)) :
    Tendsto (fun n => logMoment w r n / log (log n)) atTop (𝓝 1) := by
  have ht := (weighted_diagonal_asymptotic hw hr ha ha' hb h hl hu).div h hC.ne'
  rw [div_self hC.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Pi.div_apply, logMoment_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hc := mul_inv_cancel₀ hn'.ne'
  grind

end YoungAnalytic
end
end Part5

/-! ## 6. Lengths and the finite harmonic generating function -/

section Part6
/-! # Length refinement of the finite harmonic master product -/

open Filter Finset
noncomputable section
namespace YoungAnalytic

/-- Coefficient of `t^j` in the harmonic letter at index n+1. -/
def letterWeight (n j : ℕ) : ℝ := (harm n)^(j+1) / (j+1).factorial

/-- E_{i,i+k}(n) by the disjoint alternatives of omitting the last
variable or including it with exponent j+1. Here k = r-1. -/
def lengthWeight (k : ℕ) : ℕ → ℕ → ℝ
  | 0, i => if k = 0 ∧ i = 0 then 1 else 0
  | n+1, i => lengthWeight k n i + (if i = 0 then 0 else
      ∑ j ∈ range (k+1), letterWeight n j * lengthWeight (k-j) n (i-1))
termination_by n _ => n

theorem lengthWeight_nonneg (k n i : ℕ) : 0 ≤ lengthWeight k n i := by
  induction n generalizing k i with
  | zero => simp only [lengthWeight]; split <;> simp
  | succ n ih =>
    rw [lengthWeight]
    apply add_nonneg (ih _ _)
    split
    · exact le_rfl
    · apply sum_nonneg
      intro j _
      exact mul_nonneg (by unfold letterWeight harm; positivity) (ih _ _)

theorem lengthWeight_vanish {k n i : ℕ} (hi : n < i) : lengthWeight k n i = 0 := by
  induction n generalizing k i with
  | zero => simp [lengthWeight, hi.ne']
  | succ n ih =>
    rw [lengthWeight, ih (by omega), zero_add]
    split
    · rfl
    · apply sum_eq_zero
      intro j _
      rw [ih (by omega), mul_zero]

theorem coeff_by_support (k n : ℕ) (z : ℂ) :
    (∑ i ∈ range (n+1+1), (lengthWeight k (n+1) i : ℂ) * z^i) =
    (∑ i ∈ range (n+1), (lengthWeight k n i : ℂ) * z^i) +
    z * ∑ j ∈ range (k+1), (letterWeight n j : ℂ) *
      ∑ i ∈ range (n+1), (lengthWeight (k-j) n i : ℂ) * z^i := by
  let g (i : ℕ) : ℝ := if i = 0 then 0 else
    ∑ j ∈ range (k+1), letterWeight n j * lengthWeight (k-j) n (i-1)
  have splitWeight (i : ℕ) : lengthWeight k (n+1) i = lengthWeight k n i + g i := by
    rw [lengthWeight]
  simp only [splitWeight, Complex.ofReal_add, add_mul, sum_add_distrib]
  rw [sum_range_succ (fun i => (lengthWeight k n i : ℂ)*z^i),
    lengthWeight_vanish (Nat.lt_succ_self n), Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  rw [sum_range_succ', show g 0 = 0 by simp [g], Complex.ofReal_zero, zero_mul, add_zero]
  simp only [g, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Complex.ofReal_sum,
    Complex.ofReal_mul, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

theorem master_length_complex (n k : ℕ) (z : ℂ) :
    coeff (master n z) k = ∑ i ∈ range (n+1), (lengthWeight k n i : ℂ) * z^i := by
  induction n generalizing k with
  | zero =>
    have hm : master 0 z = fun _ => 1 := by funext t; simp [master]
    rw [hm]
    cases k <;> simp [coeff, iteratedDeriv_const, lengthWeight]
  | succ n ih =>
    let f : ℂ → ℂ := fun t => phi (harm n) t * master n z t
    have hf : Differentiable ℂ f := (phi_entire _).mul (master_entire n z)
    have hm : master (n+1) z = master n z + (fun t => z*f t) := by
      funext t
      simp only [master, prod_range_succ, Pi.add_apply, f]
      ring
    have hc : coeff (master (n+1) z) k =
        coeff (master n z) k + z * coeff f k := by
      rw [hm]
      unfold coeff
      rw [iteratedDeriv_add (master_entire n z).contDiff.contDiffAt
        (hf.const_mul z).contDiff.contDiffAt, iteratedDeriv_const_mul_field]
      ring
    rw [hc, coeff_by_support, ih, show coeff f k = _
      from coeff_mul (phi_entire (harm n)) (master_entire n z) k]
    congr 2
    apply sum_congr rfl
    intro j _
    rw [coeff_phi, ih]
    simp only [letterWeight, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]

theorem master_length (n k : ℕ) (z : ℝ) :
    coeff (master n z) k = (lengthPGF (lengthWeight k) n z : ℂ) := by
  rw [master_length_complex]
  simp only [lengthPGF, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]

theorem master_coeff_entire (n k : ℕ) :
    Differentiable ℂ (fun z => coeff (master n z) k) := by
  simp_rw [master_length_complex]
  fun_prop

end YoungAnalytic
end
end Part6

/-! ## 7. Diagonal limits, holomorphy and the fixed-excess asymptotic -/

section Part7
/-! # Normalized coefficients, limiting masses and logarithmic diagonals
Index k is r−1. In particular k=0 includes the empty partition.
-/
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

theorem factor_at_one (a : ℝ) (ha : 0 ≤ a) :
    1 + Z a 1 = ((Real.exp a / (1+a) : ℝ) : ℂ) := by
  have h : 1 + (a : ℂ) ≠ 0 := by exact_mod_cast (show 1+a ≠ 0 by positivity)
  rw [Z_formula _ _ one_ne_zero]
  push_cast
  field_simp
  ring

theorem finite_mass {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (n : ℕ) :
    HasSum (Cn A n) (∏ j ∈ range n, Real.exp (A j) / (1 + A j)) := by
  have h := (taylor_entire (partial_entire A n) 1)
  have he : finiteProduct A n 1 = ((∏ j ∈ range n, Real.exp (A j) / (1 + A j) : ℝ) : ℂ) := by
    rw [finiteProduct, Complex.ofReal_prod]
    exact prod_congr rfl fun j _ => factor_at_one (A j) (ha j)
  rw [he] at h
  unfold Cn
  simpa only [one_pow, mul_one, Complex.ofReal_re] using Complex.hasSum_re h

def T (A : ℕ → ℝ) := ∏' j, Real.exp (A j) / (1+A j)

theorem infinite_mass {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) : HasSum (C A) (T A) := by
  have h := (locally_uniform_product ha hs).tendsto_at (Set.mem_univ (1 : ℂ))
  have hreal := (Complex.continuous_re.tendsto _).comp h
  have he : (limitProduct A 1).re = T A := by
    apply tendsto_nhds_unique hreal
    have ht := ((finite_total_mass ha).mpr hs).hasProd.tendsto_prod_nat
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, finiteProduct, fun j => factor_at_one _ (ha j),
      ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [← he]
  unfold C
  simpa only [one_pow, mul_one] using Complex.hasSum_re (taylor_entire (limit_entire ha hs) 1)

theorem mass_tendsto {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) :
    Tendsto (fun n => ∑' k, Cn A n k) atTop (𝓝 (∑' k, C A k)) := by
  simp_rw [(infinite_mass ha hs).tsum_eq, fun n => (finite_mass ha n).tsum_eq]
  exact ((finite_total_mass ha).mpr hs).hasProd.tendsto_prod_nat

theorem alphabet_proportions {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) :
    Tendsto (fun n => ∑' k, |Cn A n k / (∑' i, Cn A n i) - C A k / T A|)
      atTop (𝓝 0) := by
  have hp : 0 < T A := lt_of_lt_of_le zero_lt_one (total_mass_bounds ha hs).1
  rw [← (infinite_mass ha hs).tsum_eq] at hp ⊢
  exact normalized_mass_l1 (p := Cn A) (c := C A)
    (fun n k => by rw [Cn_eq]; exact massCoeff_nonneg ha n k) (C_nonneg ha hs)
    (fun n => (finite_mass ha n).summable) (infinite_mass ha hs).summable
    (diagonal_limit ha hs) (mass_tendsto ha hs) hp

theorem harmonic_mass : HasSum (C harm) (Real.exp Real.eulerMascheroniConstant) := by
  have h : T harm = Real.exp Real.eulerMascheroniConstant := harmonic_total_mass.tprod_eq
  rw [← h]; exact infinite_mass harm_nonneg harm_sq

theorem harmonic_positive (k : ℕ) : 0 < C harm k :=
  C_pos harm_nonneg harm_sq (by simp [harm]) k

theorem first_diagonal_product (n : ℕ) :
    ∏ j ∈ range n, (1 + (harm j : ℂ)) = (n:ℂ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih]
    unfold harm
    push_cast
    have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (show (n:ℝ)+1 ≠ 0 by positivity)
    field_simp

theorem master_normalization (n : ℕ) :
    master n 1 = fun t => ((n:ℂ)+1) * finiteProduct harm n t := by
  funext t
  rw [← first_diagonal_product, finiteProduct, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h : 1 + (harm j:ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + harm j ≠ 0 from (add_pos_of_pos_of_nonneg zero_lt_one (harm_nonneg j)).ne')
  rw [Z, mul_add, mul_div_cancel₀ _ h]
  ring

theorem length_normalization (k n : ℕ) :
    lengthPGF (lengthWeight k) n 1 = ((n : ℝ)+1) * Cn harm n k := by
  have h := master_length n k 1
  rw [Complex.ofReal_one, master_normalization, coeff_const_mul _ (partial_entire _ _),
    finite_coeff] at h
  apply Complex.ofReal_injective
  rw [← h, Cn_eq]
  push_cast
  rfl

theorem diagonal_linear (k : ℕ) :
    Tendsto (fun n => lengthPGF (lengthWeight k) n 1 / n) atTop (𝓝 (C harm k)) := by
  have hl : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  have h := hl.mul (diagonal_limit harm_nonneg harm_sq k)
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [length_normalization]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

/-- Uniform coefficient extraction on the unit circle in the auxiliary variable. -/
theorem coeff_uniform {F : ℕ → ℂ → ℂ → ℂ} {f : ℂ → ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) => F n p.1 p.2)
      (fun p => f p.1 p.2) atTop Set.univ)
    (hd : ∀ n z, Differentiable ℂ (F n z)) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n z => coeff (F n z) k) (fun z => coeff (f z) k)
      atTop Set.univ := by
  have hf (z : ℂ) : Differentiable ℂ (f z) := by
    have h' := h.comp (fun t : ℂ => (z,t)) (t := Set.univ)
      (fun _ _ => Set.mem_univ _) (by fun_prop)
    exact differentiableOn_univ.mp (h'.differentiableOn
      (Eventually.of_forall fun n => (hd n z).differentiableOn) isOpen_univ)
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at h ⊢
  intro S _ hS
  have ht := h _ (Set.subset_univ _) (hS.prod (isCompact_sphere (0:ℂ) 1))
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  intro ε hε
  filter_upwards [ht (ε/2) (by positivity)] with n hn z hz
  have hdif : Differentiable ℂ (fun t => f z t - F n z t) := (hf z).sub (hd n z)
  have hb := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0)
    (C := ε/2) k zero_lt_one hdif.diffContOnCl (fun t h₁ => by
       simpa only [dist_eq_norm] using (hn (z,t) ⟨hz,h₁⟩).le)
  rw [dist_eq_norm, ← coeff_sub (hf z) (hd n z), coeff, norm_mul, norm_inv, Complex.norm_natCast]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [one_pow, div_one, inv_mul_cancel_left₀ (by positivity : (k.factorial:ℝ) ≠ 0)]
  linarith

def K (k : ℕ) (z : ℂ) := coeff (masterLimit z) k

theorem uniform_asymptotic (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun (n : ℕ) z => Complex.exp (-(Real.log n : ℂ)*z) * coeff (master n z) k)
      (K k) atTop Set.univ := by
  have h := coeff_uniform
    (F := fun n z t => Complex.exp (-(Real.log n : ℂ)*z) * master n z t)
    (f := masterLimit) master_locally_uniform
    (fun n z => (master_entire n z).const_mul _) k
  apply h.congr
  intro n z _
  exact coeff_const_mul _ (master_entire n z) k

theorem K_entire (k : ℕ) : Differentiable ℂ (K k) := by
  refine differentiableOn_univ.mp ((uniform_asymptotic k).differentiableOn ?_ isOpen_univ)
  apply Eventually.of_forall
  intro n
  exact (Differentiable.mul (by fun_prop) (master_coeff_entire n k)).differentiableOn

theorem pgf_limit (k : ℕ) (z : ℝ) :
    Tendsto (fun n => lengthPGF (lengthWeight k) n z / (n:ℝ)^z)
      atTop (𝓝 (K k z).re) := by
  have h := (uniform_asymptotic k).tendsto_at (Set.mem_univ (z:ℂ))
  apply ((Complex.continuous_re.tendsto _).comp h).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, master_length, Real.rpow_def_of_pos (by positivity : (0:ℝ) < n)]
  rw [neg_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.exp_neg, div_eq_mul_inv, mul_comm]

theorem K_one (k : ℕ) : K k 1 = (C harm k : ℂ) := by
  apply tendsto_nhds_unique ((uniform_asymptotic k).tendsto_at (Set.mem_univ 1))
  apply ((Complex.continuous_ofReal.tendsto _).comp (diagonal_linear k)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Complex.ofReal_div, ← master_length, Complex.ofReal_one, mul_one,
     Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log (by positivity), div_eq_mul_inv, mul_comm]

theorem weighted_limit (k : ℕ) :
    Tendsto (fun n => logMass (lengthWeight k) (k+1) n /
      ((n:ℝ)*Real.log (Real.log n))) atTop (𝓝 (C harm k)) :=
  weighted_diagonal_asymptotic (fun n i _ => lengthWeight_nonneg k n i)
    (Nat.succ_pos k) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : (1:ℝ) < 2) (diagonal_linear k) (pgf_limit k _) (pgf_limit k _)

theorem moment_limit (k : ℕ) :
    Tendsto (fun n => logMoment (lengthWeight k) (k+1) n / Real.log (Real.log n))
      atTop (𝓝 1) :=
  logarithmic_moment_asymptotic (fun n i _ => lengthWeight_nonneg k n i)
    (Nat.succ_pos k) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (by norm_num : (1:ℝ) < 2) (harmonic_positive k)
    (diagonal_linear k) (pgf_limit k _) (pgf_limit k _)

end YoungAnalytic
end
end Part7

/-! ## 8. The sum over all logarithmic diagonals -/

section Part8
/-! # Global logarithmically weighted mass (§4)

The size of a diagram of excess k and length i is i+k. Its exponential
tilts are obtained by evaluating both variables of the master function
at the same positive real number. This gives a direct proof of the
global asymptotic, without exchanging two unbounded sums.
-/
open Filter Finset Real
open scoped Topology

noncomputable section
namespace YoungAnalytic

/-- The contribution of the diagonal of excess k to the size generating function. -/
def sizeTilt (n : ℕ) (z : ℝ) (k : ℕ) : ℝ := lengthPGF (lengthWeight k) n z * z^k

/-- The Poisson generating function before normalization. -/
def sizePGF (n : ℕ) (z : ℝ) : ℝ := exp ((harmonic n : ℝ) * z)

def weightedRow (n k : ℕ) : ℝ := logMass (lengthWeight k) (k+1) n

theorem master_size (n : ℕ) (z : ℝ) : master n z z = (sizePGF n z : ℂ) := by
  unfold master sizePGF
  rw [Complex.ofReal_exp, Complex.ofReal_mul, ← harmonic_sum, Finset.sum_mul,
      Complex.exp_sum]
  apply prod_congr rfl
  intro j _
  rw [phi_mul]
  ring

/-- Summing the diagonal tilts recovers exp(z*H_n). -/
theorem sizeTilt_hasSum (n : ℕ) (z : ℝ) : HasSum (sizeTilt n z) (sizePGF n z) := by
  rw [← Complex.hasSum_ofReal, ← master_size]
  have h := taylor_entire (master_entire n z) (z : ℂ)
  simpa only [master_length, sizeTilt, Complex.ofReal_mul, Complex.ofReal_pow] using h

theorem sizeTilt_sum (n : ℕ) (z : ℝ) (k : ℕ) :
    sizeTilt n z k = ∑ i ∈ range (n+1), lengthWeight k n i * z^(i+k) := by
  simp [sizeTilt, lengthPGF, Finset.sum_mul, pow_add, mul_assoc]

theorem weightedRow_sum (n k : ℕ) :
    weightedRow n k = ∑ i ∈ range (n+1), lengthWeight k n i * log (((i+k : ℕ) : ℝ) + 1) := by
  simp [weightedRow, logMass, add_assoc]

theorem weightedRow_nonneg (n k : ℕ) : 0 ≤ weightedRow n k := by
  rw [weightedRow_sum]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (lengthWeight_nonneg _ _ _) (log_nonneg (by simp; positivity))

theorem weightedRow_summable (n : ℕ) : Summable (weightedRow n) := by
  refine Summable.of_nonneg_of_le (weightedRow_nonneg n) ?_ (sizeTilt_hasSum n 2).summable
  intro k
  rw [weightedRow_sum, sizeTilt_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (lengthWeight_nonneg _ _ _)
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [add_sub_cancel_right]
  have h : ∀ j : ℕ, (j : ℝ) + 1 ≤ (2 : ℝ)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) j]
  linarith [h (i+k)]

theorem sizePGF_limit (z : ℝ) :
    Tendsto (fun n => sizePGF n z / (n : ℝ)^z) atTop
      (𝓝 (exp (eulerMascheroniConstant * z))) := by
  refine (tendsto_harmonic_sub_log.mul_const z).rexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [sizePGF, sub_mul, exp_sub, rpow_def_of_pos hh]

theorem sizePGF_limit_one :
    Tendsto (fun n => sizePGF n 1 / n) atTop (𝓝 (exp eulerMascheroniConstant)) := by
  simpa only [rpow_one, mul_one] using sizePGF_limit 1

theorem weightedRow_upper {n : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hz : 1 < z) (k : ℕ) :
    weightedRow n k ≤ sizeTilt n 1 k * (log (log n) + log ((z-1)/log z + 1)) +
      sizeTilt n z k * n / (n : ℝ)^z / log z := by
  rw [weightedRow_sum, sizeTilt_sum, sizeTilt_sum]
  simp only [one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := log_upper (i := i+k) hn ht (r := 1) le_rfl hz
  rw [Nat.cast_one] at h
  exact (mul_le_mul_of_nonneg_left h (lengthWeight_nonneg k n i)).trans_eq
    (by simp only [div_eq_mul_inv]; ring)

theorem weightedRow_lower {n : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hz : 0 < z) (hz' : z < 1) (k : ℕ) :
    sizeTilt n 1 k * (log (log n) + log ((z-1)/log z)) -
      sizeTilt n z k * n / (n : ℝ)^z / (-log z) ≤ weightedRow n k := by
  rw [weightedRow_sum, sizeTilt_sum, sizeTilt_sum]
  simp only [one_pow, mul_one, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := log_lower (i := i+k) hn ht (r := 1) le_rfl hz hz'
  rw [Nat.cast_one] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (lengthWeight_nonneg k n i))
  exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

theorem global_upper {n : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hz : 1 < z) :
    (∑' k, weightedRow n k) ≤ sizePGF n 1 * (log (log n) + log ((z-1)/log z + 1)) +
      sizePGF n z * n / (n : ℝ)^z / log z := by
  have hs := ((sizeTilt_hasSum n 1).mul_right (log (log n) + log ((z-1)/log z + 1))).add
    ((((sizeTilt_hasSum n z).mul_right (n : ℝ)).div_const ((n : ℝ)^z)).div_const (log z))
  rw [← hs.tsum_eq]
  exact (weightedRow_summable n).tsum_le_tsum (weightedRow_upper hn ht hz) hs.summable

theorem global_lower {n : ℕ} {z : ℝ}
    (hn : 0 < (n : ℝ)) (ht : 1 < log n) (hz : 0 < z) (hz' : z < 1) :
    sizePGF n 1 * (log (log n) + log ((z-1)/log z)) -
      sizePGF n z * n / (n : ℝ)^z / (-log z) ≤ ∑' k, weightedRow n k := by
  have hs := ((sizeTilt_hasSum n 1).mul_right (log (log n) + log ((z-1)/log z))).sub
    ((((sizeTilt_hasSum n z).mul_right (n : ℝ)).div_const ((n : ℝ)^z)).div_const (-log z))
  rw [← hs.tsum_eq]
  exact hs.summable.tsum_le_tsum (weightedRow_lower hn ht hz hz') (weightedRow_summable n)

/-- Equation eq:total-asymp directly for the sum of the weighted diagonals. -/
theorem global_weighted_asymptotic :
    Tendsto (fun n => (∑' k, weightedRow n k) / ((n : ℝ) * log (log n))) atTop
      (𝓝 (exp eulerMascheroniConstant)) := by
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let a : ℝ := 1/2
  let b : ℝ := 2
  have ha : 0 < a := by unfold a; norm_num
  have ha' : a < 1 := by unfold a; norm_num
  have hb : 1 < b := by unfold b; norm_num
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (logarithmic_sandwich_limit sizePGF a (log ((a-1)/log a)) (log a) _ _
      sizePGF_limit_one (sizePGF_limit a))
    (logarithmic_sandwich_limit sizePGF b (log ((b-1)/log b + 1)) (log b) _ _
      sizePGF_limit_one (sizePGF_limit b))
  · filter_upwards [hL.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with n ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg hn'.le (log_pos ht).le)
    simpa only [div_neg, sub_neg_eq_add] using global_lower hn' ht ha ha'
  · filter_upwards [hL.eventually (eventually_gt_atTop 1),
      eventually_gt_atTop 0] with n ht hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact div_le_div_of_nonneg_right (global_upper hn' ht hb) (mul_nonneg hn'.le (log_pos ht).le)

end YoungAnalytic
end
end Part8

/-! ## 9. Weighted and unweighted proportions -/

section Part9
/-! # ℓ¹ convergence for the harmonic alphabet (§4)
The finite denominator n log log n is replaced by its absolute value
in one auxiliary sequence in order to have nonnegativity even at n = 2.
The two denominators agree eventually.
-/
open Filter Finset Real
open scoped Topology
noncomputable section
namespace YoungAnalytic

private theorem scale_eventually_pos :
    ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * log (log n) := by
  have h : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 0] with n ht hn
  exact mul_pos (by positivity) (log_pos ht)

private def scaledWeight (n k : ℕ) : ℝ :=
  weightedRow n k / |(n : ℝ) * log (log n)|

private theorem scaledWeight_nonneg (n k : ℕ) : 0 ≤ scaledWeight n k :=
  div_nonneg (weightedRow_nonneg n k) (abs_nonneg _)

private theorem scaledWeight_summable (n : ℕ) : Summable (scaledWeight n) :=
  (weightedRow_summable n).div_const _

private theorem scaledWeight_pointwise (k : ℕ) :
    Tendsto (fun n => scaledWeight n k) atTop (𝓝 (C harm k)) := by
  refine (weighted_limit k).congr' ?_
  filter_upwards [scale_eventually_pos] with n hn
  rw [scaledWeight, abs_of_pos hn, weightedRow]

private theorem scaledWeight_total :
    Tendsto (fun n => ∑' k, scaledWeight n k) atTop (𝓝 (∑' k, C harm k)) := by
  rw [harmonic_mass.tsum_eq]
  refine global_weighted_asymptotic.congr' ?_
  filter_upwards [scale_eventually_pos] with n hn
  simp only [scaledWeight, tsum_div_const, abs_of_pos hn]

/-- Proposition 7 for the weights in the analytic length expansion. -/
theorem weighted_mass_l1 :
    Tendsto (fun n => ∑' k, |weightedRow n k / ((n : ℝ) * log (log n)) - C harm k|)
      atTop (𝓝 0) := by
  refine (mass_l1 scaledWeight_nonneg (fun k => (harmonic_positive k).le)
    scaledWeight_summable harmonic_mass.summable scaledWeight_pointwise
    scaledWeight_total).congr' ?_
  filter_upwards [scale_eventually_pos] with n hn
  simp only [scaledWeight, abs_of_pos hn]

/-- Corollary 2, convergence of individual weighted proportions. -/
theorem weighted_proportion (k : ℕ) :
    Tendsto (fun n => weightedRow n k / (∑' i, weightedRow n i)) atTop
      (𝓝 (exp (-eulerMascheroniConstant) * C harm k)) := by
  rw [exp_neg, ← div_eq_inv_mul]
  refine ((weighted_limit k).div global_weighted_asymptotic (exp_pos _).ne').congr' ?_
  filter_upwards [scale_eventually_pos] with n hn
  rw [Pi.div_apply, div_div_div_cancel_right₀ hn.ne', weightedRow]

/-- Corollary 2, simultaneous convergence of weighted proportions. -/
theorem weighted_proportions_l1 :
    Tendsto (fun n => ∑' k, |weightedRow n k / (∑' i, weightedRow n i) -
      exp (-eulerMascheroniConstant) * C harm k|) atTop (𝓝 0) := by
  have hp : 0 < ∑' k, C harm k := harmonic_mass.tsum_eq.symm ▸ exp_pos _
  refine (normalized_mass_l1 scaledWeight_nonneg (fun k => (harmonic_positive k).le)
    scaledWeight_summable harmonic_mass.summable scaledWeight_pointwise
    scaledWeight_total hp).congr' ?_
  filter_upwards [scale_eventually_pos] with n hn
  apply tsum_congr
  intro k
  simp only [scaledWeight, tsum_div_const, abs_of_pos hn, div_div_div_cancel_right₀ hn.ne',
    harmonic_mass.tsum_eq]
  rw [exp_neg, ← div_eq_inv_mul]

/-- Corollary 2, convergence of individual unweighted proportions. -/
theorem unweighted_proportion (k : ℕ) :
    Tendsto (fun n => lengthPGF (lengthWeight k) n 1 / exp (harmonic n : ℝ)) atTop
      (𝓝 (exp (-eulerMascheroniConstant) * C harm k)) := by
  rw [exp_neg, ← div_eq_inv_mul]
  refine ((diagonal_linear k).div sizePGF_limit_one (exp_pos _).ne').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Pi.div_apply, div_div_div_cancel_right₀ hn', sizePGF, mul_one]

/-- Corollary 2, simultaneous convergence of unweighted proportions. -/
theorem unweighted_proportions_l1 :
    Tendsto (fun n => ∑' k, |lengthPGF (lengthWeight k) n 1 / exp (harmonic n : ℝ) -
      exp (-eulerMascheroniConstant) * C harm k|) atTop (𝓝 0) := by
  have hc : HasSum (fun k => exp (-eulerMascheroniConstant) * C harm k) 1 := by
    simpa only [exp_neg, inv_mul_cancel₀ (exp_pos _).ne'] using
      harmonic_mass.mul_left (exp (-eulerMascheroniConstant))
  have hp (n : ℕ) : HasSum (fun k => lengthPGF (lengthWeight k) n 1 /
      exp (harmonic n : ℝ)) 1 := by
    simpa only [sizePGF, sizeTilt, one_pow, mul_one, div_self (exp_pos _).ne'] using
      (sizeTilt_hasSum n 1).div_const (exp (harmonic n : ℝ))
  refine mass_l1 (p := fun n k => lengthPGF (lengthWeight k) n 1 / exp (harmonic n : ℝ))
    (c := fun k => exp (-eulerMascheroniConstant) * C harm k)
    ?_ (fun k => (mul_pos (exp_pos _) (harmonic_positive k)).le)
    (fun n => (hp n).summable) hc.summable unweighted_proportion ?_
  · intro n k
    refine div_nonneg ?_ (exp_pos _).le
    unfold lengthPGF
    exact sum_nonneg fun i _ => mul_nonneg (lengthWeight_nonneg k n i) (by positivity)
  · simp_rw [fun n => (hp n).tsum_eq, hc.tsum_eq]
    exact tendsto_const_nhds

end YoungAnalytic
end
end Part9

/-! ## 10. Newton identities for elementary symmetric functions -/

section Part10
/-!
# Newton's identities for the finite depth product

The coefficient of v^d in the product of the factors 1 + v x_j
is the elementary symmetric function e_d. Each new factor contributes
a geometric convolution whose terms cancel in pairs.
-/

open Finset
noncomputable section
namespace YoungAnalytic

def efn (x : ℕ → ℂ) (n d : ℕ) : ℂ :=
  coeff (fun v => ∏ j ∈ range n, (1 + v * x j)) d

theorem efn_zero (x : ℕ → ℂ) (n : ℕ) : efn x n 0 = 1 := by
  simp [efn]

theorem efn_succ (x : ℕ → ℂ) (n d : ℕ) :
    efn x (n+1) (d+1) = efn x n (d+1) + x n * efn x n d := by
  let f : ℂ → ℂ := fun v => ∏ j ∈ range n, (1 + v * x j)
  have hf : Differentiable ℂ f :=
    Differentiable.fun_finsetProd (f := fun j v => 1 + v * x j) (fun _ _ => by fun_prop)
  have hp : (fun v => ∏ j ∈ range (n+1), (1 + v * x j)) =
      fun v => f v + x n * (v * f v) := by
    funext v
    simp only [prod_range_succ, f]
    ring
  have hs : Differentiable ℂ (fun v => v * f v) := differentiable_id.mul hf
  rw [efn, hp, coeff_add hf (hs.const_mul _), coeff_const_mul _ hs, coeff_shift hf]
  rfl

theorem efn_conv_succ (x p : ℕ → ℂ) (n d : ℕ) :
    (∑ i ∈ range (d+1+1), p i * efn x (n+1) (d+1-i)) =
      (∑ i ∈ range (d+1+1), p i * efn x n (d+1-i)) +
        x n * ∑ i ∈ range (d+1), p i * efn x n (d-i) := by
  rw [sum_range_succ, sum_range_succ (fun i => p i * efn x n (d+1-i)),
    Nat.sub_self, efn_zero, efn_zero, add_right_comm, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [show d+1-i = d-i+1 by omega, efn_succ]
  ring

theorem efn_conv_last (x : ℕ → ℂ) (n d : ℕ) :
    (∑ i ∈ range (d+1), (-1:ℂ)^i * x n ^ (i+1) * efn x (n+1) (d-i)) =
      x n * efn x n d := by
  induction d with
  | zero => simp [efn_zero]
  | succ d ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_zero, one_mul, zero_add, pow_one]
    have he : (∑ i ∈ range (d+1), (-1:ℂ)^(i+1) * x n ^ (i+1+1) * efn x (n+1) (d-i)) =
        -x n * (∑ i ∈ range (d+1), (-1:ℂ)^i * x n ^ (i+1) * efn x (n+1) (d-i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [pow_succ, pow_succ (x n)]
      ring
    rw [he, ih, efn_succ]
    ring

theorem efn_newton (x : ℕ → ℂ) (n d : ℕ) :
    ((d+1 : ℕ) : ℂ) * efn x n (d+1) =
      ∑ i ∈ range (d+1), (-1:ℂ)^i * (∑ j ∈ range n, (x j)^(i+1)) * efn x n (d-i) := by
  induction n generalizing d with
  | zero =>
    have he : efn x 0 (d+1) = 0 := by
      unfold efn
      simp only [range_zero, prod_empty, coeff_const, Nat.succ_ne_zero, ite_false]
    simp [he]
  | succ n ih =>
    simp only [sum_range_succ (n := n), mul_add, add_mul, sum_add_distrib]
    rw [efn_conv_last, efn_succ]
    cases d with
    | zero =>
      have h := ih 0
      simp [efn_zero] at h
      simp [efn_zero, h]
    | succ d =>
      rw [efn_conv_succ x (fun i => (-1:ℂ)^i * (∑ j ∈ range n, (x j)^(i+1))),
        ← ih (d+1), ← ih d]
      push_cast
      ring

end YoungAnalytic
end
end Part10

/-! ## 11. Power sums and coefficient extraction -/

section Part11
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

theorem diff_fsum (s : Finset ℕ) {f : ℕ → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp only [sum_insert ha]; exact (hf a).add ih

theorem coeff_sum (s : Finset ℕ) {f : ℕ → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (k : ℕ) :
    coeff (fun t => ∑ i ∈ s, f i t) k = ∑ i ∈ s, coeff (f i) k := by
  induction s using Finset.induction_on with
  | empty => simp [coeff_const]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    rw [coeff_add (hf a) (diff_fsum s hf), ih]

def power (A : ℕ → ℝ) (k : ℕ) (t : ℂ) := ∑' j, Z (A j) t ^ k
def Q (A : ℕ → ℝ) (k h : ℕ) := coeff (power A k) h

theorem Z_pow_bound {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) (R : ℝ) :
    ∀ᶠ j in atTop, ∀ t : ℂ, ‖t‖ ≤ R → ‖Z (A j) t ^ k‖ ≤ R * A j ^ 2 := by
  filter_upwards [small_on_compact hs R,
    (hs.mul_left R).tendsto_atTop_zero.eventually_le_const zero_lt_one] with j hj h1 t ht
  have hb := (norm_Z (ha j) (hj t ht)).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hb.trans h1) hk.ne').trans hb

theorem powers_uniform {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) :
    TendstoLocallyUniformlyOn (fun n t => ∑ j ∈ range n, Z (A j) t ^ k)
      (power A k) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S _ hS
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (f := id) continuousOn_id
  apply tendstoUniformlyOn_tsum_nat_eventually (f := fun j t => Z (A j) t ^ k) (hs.mul_left R)
  filter_upwards [Z_pow_bound ha hs hk R] with j hj t ht
  exact hj t (hR t ht)

theorem power_entire {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) : Differentiable ℂ (power A k) :=
  differentiableOn_univ.mp ((powers_uniform ha hs hk).differentiableOn
    (Eventually.of_forall fun n => (diff_fsum (range n)
      (fun j => (Z_entire (A j)).pow k)).differentiableOn) isOpen_univ)

theorem Q_hasSum {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) (h : ℕ) :
    HasSum (fun j => coeff (fun t => Z (A j) t ^ k) h) (Q A k h) := by
  have hd (j : ℕ) : Differentiable ℂ (fun t => Z (A j) t ^ k) := (Z_entire _).pow _
  have hb : Summable (fun j => coeff (fun t => Z (A j) t ^ k) h) := by
    apply Summable.of_norm_bounded_eventually hs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Z_pow_bound ha hs hk 1] with j hj
    have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0)
      (C := 1 * A j ^ 2) h zero_lt_one (hd j).diffContOnCl (fun t ht =>
        hj t (le_of_eq (by simpa [Metric.mem_sphere] using ht)))
    rw [coeff, norm_mul, norm_inv, Complex.norm_natCast]
    refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
    rw [one_pow, div_one, inv_mul_cancel_left₀ (by positivity : (h.factorial:ℝ) ≠ 0), one_mul]
  rw [hb.hasSum_iff_tendsto_nat]
  have ht := ((deriv_limit (powers_uniform ha hs hk) (fun n => diff_fsum (range n) hd)
    h).tendsto_at (Set.mem_univ (0:ℂ))).const_mul (h.factorial : ℂ)⁻¹
  exact ht.congr' (Eventually.of_forall fun n => coeff_sum (range n) hd h)

theorem Q_tsum {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) (h : ℕ) :
    Q A k h = ∑' j, coeff (fun t => Z (A j) t ^ k) h :=
  (Q_hasSum ha hs hk h).tsum_eq.symm

end YoungAnalytic
end
end Part11

/-! ## 12. The product marked by depth -/

section Part12
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

def marked (A : ℕ → ℝ) (n : ℕ) (t v : ℂ) :=
  ∏ j ∈ range n, (1 + v * Z (A j) t)

def markedLimit (A : ℕ → ℝ) (t v : ℂ) :=
  ∏' j, (1 + v * Z (A j) t)

def En (A : ℕ → ℝ) (n d : ℕ) (t : ℂ) := coeff (marked A n t) d
def E (A : ℕ → ℝ) (d : ℕ) (t : ℂ) := coeff (markedLimit A t) d
def Crd (A : ℕ → ℝ) (k d : ℕ) := coeff (E A d) k

theorem marked_uniform {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2)) :
    TendstoLocallyUniformlyOn (fun n (p : ℂ × ℂ) => marked A n p.1 p.2)
      (fun p => markedLimit A p.1 p.2) atTop Set.univ := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro S _ hS
  obtain ⟨R,hR⟩ := hS.exists_bound_of_continuousOn (f := Prod.fst) continuous_fst.continuousOn
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (f := Prod.snd) continuous_snd.continuousOn
  apply HasProdUniformlyOn.tendstoUniformlyOn_finsetRange
    (f := fun j (p : ℂ × ℂ) => 1 + p.2 * Z (A j) p.1)
  apply Summable.hasProdUniformlyOn_nat_one_add
    (f := fun j (p : ℂ × ℂ) => p.2 * Z (A j) p.1) hS ((hs.mul_left R).mul_left M)
  · filter_upwards [small_on_compact hs R] with j hj p hp
    rw [norm_mul]
    have hb := (norm_Z (ha j) (hj _ (hR p hp))).trans
      (mul_le_mul_of_nonneg_right (hR p hp) (sq_nonneg _))
    exact mul_le_mul (hM p hp) hb (norm_nonneg _) ((norm_nonneg _).trans (hM p hp))
  · intro j
    exact (continuous_snd.mul ((Z_entire _).continuous.comp continuous_fst)).continuousOn

theorem marked_entire (A : ℕ → ℝ) (n : ℕ) (t : ℂ) :
    Differentiable ℂ (marked A n t) :=
  Differentiable.fun_finsetProd (f := fun j v => 1 + v * Z (A j) t) (fun _ _ => by fun_prop)

theorem En_uniform {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (d : ℕ) : TendstoLocallyUniformlyOn (fun n => En A n d) (E A d) atTop Set.univ :=
  coeff_uniform (F := marked A) (f := markedLimit A) (marked_uniform ha hs) (marked_entire A) d

theorem En_zero (A : ℕ → ℝ) (n : ℕ) : En A n 0 = fun _ => 1 :=
  funext fun t => efn_zero (fun j => Z (A j) t) n

theorem En_empty (A : ℕ → ℝ) (d : ℕ) : En A 0 (d+1) = fun _ => 0 := by
  funext t
  have hh : marked A 0 t = fun _ => 1 := by funext v; simp [marked]
  simp [En, hh, coeff_const]

theorem En_succ (A : ℕ → ℝ) (n d : ℕ) :
    En A (n+1) (d+1) = fun t => En A n (d+1) t + Z (A n) t * En A n d t :=
  funext fun t => efn_succ (fun j => Z (A j) t) n d

theorem En_entire (A : ℕ → ℝ) (n d : ℕ) : Differentiable ℂ (En A n d) := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => rw [En_zero]; fun_prop
    | succ d => rw [En_empty]; fun_prop
  | succ n ih =>
    cases d with
    | zero => rw [En_zero]; fun_prop
    | succ d => rw [En_succ]; exact (ih _).add ((Z_entire _).mul (ih _))

theorem E_entire {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (d : ℕ) : Differentiable ℂ (E A d) :=
  differentiableOn_univ.mp ((En_uniform ha hs d).differentiableOn
    (Eventually.of_forall fun n => (En_entire A n d).differentiableOn) isOpen_univ)

theorem En_limit {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (d k : ℕ) : Tendsto (fun n => coeff (En A n d) k) atTop (𝓝 (Crd A k d)) :=
  ((deriv_limit (En_uniform ha hs d) (fun n => En_entire A n d) k).tendsto_at
    (Set.mem_univ (0 : ℂ))).const_mul _

theorem Crd_initial (A : ℕ → ℝ) (k : ℕ) :
    Crd A k 0 = if k = 0 then 1 else 0 := by
  have he : E A 0 = fun _ => 1 := by funext t; simp [E, markedLimit]
  rw [Crd, he, coeff_const]

theorem En_vanish (A : ℕ → ℝ) (n : ℕ) {k d : ℕ} (hk : k < d) :
    coeff (En A n d) k = 0 := by
  induction n generalizing k d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => simp [En_empty, coeff_const]
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [En_succ, coeff_add (g := fun t => Z (A n) t * En A n d t) (En_entire _ _ _) ((Z_entire _).mul (En_entire _ _ _)),
        ih hk, zero_add, coeff_mul (Z_entire _) (En_entire _ _ _)]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      cases i with
      | zero => simp
      | succ i => rw [ih (show k-(i+1) < d by omega), mul_zero]

theorem Crd_vanish {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k d : ℕ} (hk : k < d) : Crd A k d = 0 :=
  tendsto_nhds_unique (En_limit ha hs d k)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (En_vanish A n hk).symm))

end YoungAnalytic
end
end Part12

/-! ## 13. Multiple zeta values, Abel limits and the two gradings -/

section Part13
/-!
# §6.3. The harmonic partition block and its Abel limit

The tuple of natural numbers j encodes the positive indices j i + 1.
Coordinates are strictly increasing, as in the manuscript. A tuple a records
positive parts of the reduced partition. The geometric series are expanded
only on the open side of the endpoint. The proof at the endpoint uses
dominated convergence for the unexpanded denominators.
-/
open Filter
open scoped Topology BigOperators
noncomputable section
namespace YoungAnalytic

variable {d : ℕ}

private theorem pair_hasSum {α β : Type} {f : α → ℝ} {g : β → ℝ} {x y : ℝ}
    (hf : HasSum f x) (hg : HasSum g y) :
    HasSum (fun p : α × β => f p.1 * g p.2) (x*y) := by
  exact hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g)
    hf.summable.norm hg.summable.norm)

theorem vector_hasSum (f : Fin d → ℕ → ℝ) (u : Fin d → ℝ)
    (h : ∀ i, HasSum (f i) (u i)) :
    HasSum (fun m : Fin d → ℕ => ∏ i, f i (m i)) (∏ i, u i) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have ht := ih (fun i => f i.succ) (fun i => u i.succ) (fun i => h i.succ)
    have hw := pair_hasSum (h 0) ht
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff]
    simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ] using hw

/-- Increasing positive indices, encoded starting at zero. -/
abbrev Ascending (d : ℕ) := {j : Fin d → ℕ // StrictMono j}

def zetaTerm (b : Fin d → ℕ) (j : Ascending d) : ℝ :=
  ∏ i, 1 / ((j.val i : ℝ) + 1) ^ b i

/-- Ascending-index multiple zeta value. -/
def multiZeta (b : Fin d → ℕ) : ℝ := ∑' j, zetaTerm b j

private theorem asc_majorant (d : ℕ) :
    Summable (zetaTerm (fun _ : Fin d => 2)) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective Nat.succ_injective
  have hh := (vector_hasSum (fun _ : Fin d => fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2)
    (fun _ => ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) (fun _ => h.hasSum)).summable
  exact hh.subtype (fun j => StrictMono j)

private theorem zetaTerm_nonneg (b : Fin d → ℕ) (j : Ascending d) : 0 ≤ zetaTerm b j :=
  Finset.prod_nonneg (fun _ _ => by positivity)

private theorem zetaTerm_le (b : Fin d → ℕ) (hb : ∀ i, 2 ≤ b i) (j : Ascending d) :
    zetaTerm b j ≤ zetaTerm (fun _ => 2) j := by
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by simp) (hb i))

/-- Absolute convergence for every depth with all exponents at least two. -/
theorem multiZeta_summable (b : Fin d → ℕ) (hb : ∀ i, 2 ≤ b i) :
    Summable (zetaTerm b) :=
  (asc_majorant d).of_nonneg_of_le (zetaTerm_nonneg b) (zetaTerm_le b hb)

/-- Harmonic contribution of the ordered excess tuple a at a fixed index tuple. -/
def harmonicBlockTerm (a : Fin d → ℕ) (s : ℝ) (j : Ascending d) : ℝ :=
  ∏ i, 1 / (((j.val i : ℝ)+1)^a i * ((j.val i : ℝ)+1+s))

def harmonicBlock (a : Fin d → ℕ) (s : ℝ) : ℝ := ∑' j, harmonicBlockTerm a s j

private theorem harmonicBlock_bound (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i)
    {s : ℝ} (hs : 0 ≤ s) (j : Ascending d) :
    ‖harmonicBlockTerm a s j‖ ≤ zetaTerm (fun _ => 2) j := by
  have hp : 0 ≤ harmonicBlockTerm a s j := Finset.prod_nonneg (fun _ _ => by positivity)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro i _
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ ((j.val i : ℝ)+1)^(a i+1) := pow_le_pow_right₀ (by simp) (Nat.succ_le_succ (ha i))
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) (by positivity)

theorem harmonicBlock_summable (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i)
    {s : ℝ} (hs : 0 ≤ s) : Summable (harmonicBlockTerm a s) :=
  (asc_majorant d).of_norm_bounded (harmonicBlock_bound a ha hs)

/-- The order of the Abel limit and the unexpanded harmonic sum can be exchanged. -/
theorem harmonicBlock_abel (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Tendsto (harmonicBlock a) (𝓝[<] 1) (𝓝 (harmonicBlock a 1)) := by
  unfold harmonicBlock
  refine tendsto_tsum_of_dominated_convergence (f := harmonicBlockTerm a)
    (asc_majorant d) ?_ ?_
  · intro j
    unfold harmonicBlockTerm
    apply tendsto_finsetProd
    intro i _
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul
      (tendsto_const_nhds.add nhdsWithin_le_nhds)) (by positivity)
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact harmonicBlock_bound a ha hs.1.le

private theorem geometric_entry (j s : ℝ) (hj : 1 ≤ j) (hs : 0 ≤ s) (hs' : s < 1)
    (a : ℕ) :
    HasSum (fun m : ℕ => (-s)^m * (1 / j^(a+1+m))) (1 / (j^a * (j+s))) := by
  have hj0 : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have hb : |(-s)/j| < 1 := by
    rw [abs_div, abs_neg, abs_of_nonneg hs, abs_of_pos hj0]
    exact (div_lt_one hj0).mpr (hs'.trans_le hj)
  have h := (hasSum_geometric_of_abs_lt_one hb).mul_left (1 / j^(a+1))
  have he : (1 / j^(a+1)) * (1 - -s/j)⁻¹ = 1 / (j^a * (j+s)) := by
    have hp : j+s ≠ 0 := by positivity
    rw [pow_succ]
    rw [show 1 - -s/j = (j+s)/j by field_simp; ring, inv_div]
    field_simp
  rw [he] at h
  exact h.congr_fun (fun m => by rw [div_pow, pow_add j (a+1) m]; ring)

/-- Multivariate geometric expansion before summation over increasing indices. -/
theorem geometric_tuple (a : Fin d → ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (j : Ascending d) :
    HasSum (fun m : Fin d → ℕ =>
      (-s)^(∑ i, m i) * zetaTerm (fun i => a i+1+m i) j)
      (harmonicBlockTerm a s j) := by
  have h := vector_hasSum _ _ (fun i : Fin d =>
    geometric_entry ((j.val i : ℝ)+1) s (by simp) hs hs' (a i))
  simpa only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, zetaTerm,
    harmonicBlockTerm] using h

def mzvSummand (a : Fin d → ℕ) (s : ℝ) (m : Fin d → ℕ) : ℝ :=
  (-s)^(∑ i, m i) * multiZeta (fun i => a i+1+m i)

/-- Absolute convergence on the product of the exponent and index tuple spaces. -/
theorem geometric_joint_summable (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    Summable (fun p : (Fin d → ℕ) × Ascending d =>
      (-s)^(∑ i, p.1 i) * zetaTerm (fun i => a i+1+p.1 i) p.2) := by
  have hv : Summable (fun m : Fin d → ℕ => s^(∑ i, m i)) := by
    simpa only [Finset.prod_pow_eq_pow_sum] using
      (vector_hasSum _ _ (fun _ : Fin d => hasSum_geometric_of_lt_one hs hs')).summable
  have hm := hv.mul_of_nonneg (asc_majorant d) (fun _ => by positivity)
    (zetaTerm_nonneg _)
  apply hm.of_norm_bounded
  intro p
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hs,
    abs_of_nonneg (zetaTerm_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left
    (zetaTerm_le _ (fun i => by have := ha i; omega) _) (by positivity)

/-- In the open interval the MZV expansion has the unexpanded harmonic sum as its sum. -/
theorem mzvSummand_hasSum (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1) :
    HasSum (mzvSummand a s) (harmonicBlock a s) := by
  have ht := geometric_joint_summable a ha hs hs'
  have he : (fun m : Fin d → ℕ =>
      ∑' j : Ascending d, (-s)^(∑ i, m i) * zetaTerm (fun i => a i+1+m i) j) =
      mzvSummand a s := by
    funext m
    rw [tsum_mul_left]
    rfl
  rw [← he]
  have hg : harmonicBlock a s = ∑' (m : Fin d → ℕ) (j : Ascending d),
      (-s)^(∑ i, m i) * zetaTerm (fun i => a i+1+m i) j := by
    rw [← Summable.tsum_comm (f := fun (m : Fin d → ℕ) (j : Ascending d) =>
      (-s)^(∑ i, m i) * zetaTerm (fun i => a i+1+m i) j) ht]
    exact tsum_congr (fun j => (geometric_tuple a s hs hs' j).tsum_eq.symm)
  rw [hg]
  exact ht.prod.hasSum

theorem mzvSummand_abel (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Tendsto (fun s => ∑' m, mzvSummand a s m) (𝓝[<] 1) (𝓝 (harmonicBlock a 1)) := by
  apply (harmonicBlock_abel a ha).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact (mzvSummand_hasSum a ha hs.1.le hs.2).tsum_eq.symm

/-- Image of the permutation group. The use of a finite set removes repetitions. -/
def blockOrbit (nu : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  Finset.univ.image (fun p : Equiv.Perm (Fin d) => nu ∘ p)

def blockFactor (nu : Fin d → ℕ) : ℝ :=
  (∏ i, (Nat.factorial (nu i+1) : ℝ))⁻¹

/-- Right side of the explicit harmonic formula for C_nu. -/
def harmonicFamily (nu : Fin d → ℕ) : ℝ :=
  blockFactor nu * ∑ a ∈ blockOrbit nu, harmonicBlock a 1

/-- Theorem thm:partition_MZV with C_nu given by eq:Cnu_harmonic.
The result holds in every depth and also for any ordering of the input tuple. -/
theorem partition_MZV (nu : Fin d → ℕ) (hnu : ∀ i, 1 ≤ nu i) :
    Tendsto (fun s => blockFactor nu *
      ∑ a ∈ blockOrbit nu, ∑' m, mzvSummand a s m)
      (𝓝[<] 1) (𝓝 (harmonicFamily nu)) := by
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  exact mzvSummand_abel _ (fun i => hnu (p i))


/-- Harmonic indices restricted to 1 ≤ j₁ < … < j_d ≤ n. -/
def harmonicBlockCut (a : Fin d → ℕ) (n : ℕ) : ℝ :=
  ∑' j : Ascending d, if ∀ i, j.val i < n then harmonicBlockTerm a 1 j else 0

theorem harmonicBlockCut_limit (a : Fin d → ℕ) (ha : ∀ i, 1 ≤ a i) :
    Tendsto (harmonicBlockCut a) atTop (𝓝 (harmonicBlock a 1)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n (j : Ascending d) => if ∀ i, j.val i < n then harmonicBlockTerm a 1 j else 0)
    (asc_majorant d) ?_ ?_
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr (fun i => eventually_gt_atTop (j.val i))] with n hn
    exact (ite_eq_left hn).symm
  · filter_upwards with n j
    split
    · exact harmonicBlock_bound a ha zero_le_one j
    · rw [norm_zero]; exact zetaTerm_nonneg _ _

def harmonicFamilyCut (nu : Fin d → ℕ) (n : ℕ) : ℝ :=
  blockFactor nu * ∑ a ∈ blockOrbit nu, harmonicBlockCut a n

theorem harmonicFamily_limit (nu : Fin d → ℕ) (hnu : ∀ i, 1 ≤ nu i) :
    Tendsto (harmonicFamilyCut nu) atTop (𝓝 (harmonicFamily nu)) := by
  apply tendsto_const_nhds.mul
  apply tendsto_finsetSum
  intro a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  exact harmonicBlockCut_limit _ (fun i => hnu (p i))

/-! ## The regulated generating function at arbitrary depth -/

private theorem complex_pair_hasSum {α β : Type} {f : α → ℂ} {g : β → ℂ} {x y : ℂ}
    (hf : HasSum f x) (hg : HasSum g y) (hf' : Summable fun i => ‖f i‖)
    (hg' : Summable fun j => ‖g j‖) :
    HasSum (fun p : α × β => f p.1 * g p.2) (x*y) :=
  hf.mul hg (summable_mul_of_summable_norm (f := f) (g := g) hf' hg')

theorem complex_vector_hasSum (f : Fin d → ℕ → ℂ) (u : Fin d → ℂ)
    (h : ∀ i, HasSum (f i) (u i)) :
    HasSum (fun m : Fin d → ℕ => ∏ i, f i (m i)) (∏ i, u i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := ih (fun i => f i.succ) (fun i => u i.succ) (fun i => h i.succ)
    have hw := complex_pair_hasSum (h 0) ht (h 0).summable.norm ht.summable.norm
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ℕ)).hasSum_iff]
    simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero,
      Fin.cons_succ] using hw

/-- The Abel-regulated entry with the removable value at t=0. -/
def regulatedEntry (s : ℝ) (t : ℂ) (j : ℕ) : ℂ :=
  let x := ((j : ℝ)+1)⁻¹
  (phi x t - x) / (1 + (s : ℂ)*x)

theorem regulatedEntry_one (t : ℂ) (j : ℕ) :
    regulatedEntry 1 t j = Z (((j : ℝ)+1)⁻¹) t := by simp [regulatedEntry, Z]

def factorialWeight (t : ℂ) (n : ℕ) : ℂ := t^(n+1) / (Nat.factorial (n+2) : ℂ)

def seriesWeight (t : ℂ) (a : Fin d → ℕ) : ℂ := ∏ i, factorialWeight t (a i)

private theorem exp_tail (z : ℂ) :
    HasSum (fun n : ℕ => z^(n+2)/(Nat.factorial (n+2) : ℂ)) (Complex.exp z - 1 - z) := by
  have h : HasSum (fun n : ℕ => z^n/(Nat.factorial n : ℂ)) (Complex.exp z) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable z).hasSum
  rw [hasSum_nat_add_iff (f := fun n => z^n/(Nat.factorial n : ℂ)) 2]
  convert h using 1
  norm_num [Finset.sum_range_succ]

private theorem phi_tail (x : ℝ) (t : ℂ) :
    HasSum (fun n : ℕ => factorialWeight t n * (x : ℂ)^(n+2)) (phi x t - x) := by
  by_cases ht : t = 0
  · simp [ht, factorialWeight, phi_zero]
  rw [← hasSum_mul_left_iff ht]
  rw [mul_sub, phi_mul, mul_comm t (x : ℂ)]
  apply (exp_tail ((x : ℂ)*t)).congr_fun
  intro n
  rw [factorialWeight, mul_pow, show n+2 = n+1+1 by rfl, pow_succ t (n+1)]
  ring

theorem regulatedEntry_hasSum (s : ℝ) (hs : 0 ≤ s) (t : ℂ) (j : ℕ) :
    HasSum (fun n : ℕ => factorialWeight t n *
      ((1 / (((j : ℝ)+1)^(n+1) * ((j : ℝ)+1+s)) : ℝ) : ℂ))
      (regulatedEntry s t j) := by
  have h := (phi_tail (((j : ℝ)+1)⁻¹) t).div_const
    (1 + (s : ℂ)*(((((j : ℝ)+1)⁻¹) : ℝ) : ℂ))
  apply h.congr_fun
  intro n
  rw [mul_div_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_div]
  congr 2
  have hj : 0 < (j : ℝ) + 1 := by positivity
  rw [inv_pow, pow_succ _ (n+1)]
  field_simp

theorem seriesWeight_summable (R : ℝ) (hR : 1 ≤ R) (d : ℕ) :
    Summable (fun a : Fin d → ℕ => ∏ i, R^(a i+1) / (Nat.factorial (a i+2) : ℝ)) := by
  have h : Summable (fun n : ℕ => R^(n+1) / (Nat.factorial (n+2) : ℝ)) := by
    apply ((summable_nat_add_iff 2).mpr (Real.summable_pow_div_factorial R)).of_nonneg_of_le
    · intro n; have : 0 ≤ R := zero_le_one.trans hR; positivity
    · intro n; exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) (by positivity)
  exact (vector_hasSum _ _ (fun _ : Fin d => h.hasSum)).summable

theorem seriesWeight_bound (a : Fin d → ℕ) (t : ℂ) (R : ℝ) (ht : ‖t‖ ≤ R) :
    ‖seriesWeight t a‖ ≤ ∏ i, R^(a i+1) / (Nat.factorial (a i+2) : ℝ) := by
  rw [seriesWeight, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [factorialWeight, norm_div, norm_pow, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity)

def depthSeries (d : ℕ) (s : ℝ) (t : ℂ) : ℂ :=
  ∑' j : Ascending d, ∏ i, regulatedEntry s t (j.val i)

/-- Coefficients indexed by a_i+2 ≥ 2 and m_i ≥ 0 in Proposition 11. -/
def depthMZVTerm (s : ℝ) (p : (Fin d → ℕ) × (Fin d → ℕ)) (t : ℂ) : ℂ :=
  seriesWeight t p.1 * (mzvSummand (fun i => p.1 i + 1) s p.2 : ℂ)

private theorem zetaNorm_bound (b : Fin d → ℕ) (hb : ∀ i, 2 ≤ b i) :
    ‖multiZeta b‖ ≤ multiZeta (fun _ : Fin d => 2) := by
  unfold multiZeta
  rw [Real.norm_of_nonneg (tsum_nonneg (zetaTerm_nonneg _))]
  exact (multiZeta_summable b hb).tsum_le_tsum (zetaTerm_le b hb) (asc_majorant _)

private theorem depthMZV_majorant (d : ℕ) (s R : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (hR : 1 ≤ R) :
    ∃ B : ((Fin d → ℕ) × (Fin d → ℕ)) → ℝ, Summable B ∧
      ∀ p t, ‖t‖ ≤ R → ‖depthMZVTerm s p t‖ ≤ B p := by
  have hv : Summable (fun m : Fin d → ℕ => s^(∑ i, m i)) := by
    simpa only [Finset.prod_pow_eq_pow_sum] using
      (vector_hasSum _ _ (fun _ : Fin d => hasSum_geometric_of_lt_one hs hs')).summable
  have hR' : 0 ≤ R := zero_le_one.trans hR
  let L := multiZeta (fun _ : Fin d => 2)
  have hL : 0 ≤ L := tsum_nonneg (zetaTerm_nonneg _)
  have hh := (seriesWeight_summable R hR d).mul_of_nonneg (hv.mul_right L)
    (fun _ => Finset.prod_nonneg (fun _ _ => by positivity))
    (fun _ => by positivity)
  refine ⟨_,hh,?_⟩
  intro p t ht
  rw [depthMZVTerm, norm_mul, Complex.norm_real, mzvSummand, norm_mul, norm_pow, norm_neg,
    Real.norm_of_nonneg hs]
  have hz := zetaNorm_bound (fun i => p.1 i+1+1+p.2 i) (fun i => by omega)
  exact mul_le_mul (seriesWeight_bound p.1 t R ht)
    (mul_le_mul_of_nonneg_left hz (by positivity)) (by positivity)
      (Finset.prod_nonneg (fun _ _ => by positivity))

theorem depthMZV_absolute (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (t : ℂ) :
    Summable (fun p : (Fin d → ℕ) × (Fin d → ℕ) => ‖depthMZVTerm s p t‖) := by
  obtain ⟨B,hB,he⟩ := depthMZV_majorant d s (max 1 ‖t‖) hs hs' (le_max_left _ _)
  exact hB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => he p t (le_max_right _ _))

theorem depthMZV_locallyUniform (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    SummableLocallyUniformlyOn (fun p : (Fin d → ℕ) × (Fin d → ℕ) =>
      depthMZVTerm s p) Set.univ := by
  apply SummableLocallyUniformlyOn_of_locally_bounded isOpen_univ
  intro K _ hK
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨B,hB,he⟩ := depthMZV_majorant d s (max 1 R) hs hs' (le_max_left _ _)
  exact ⟨B, hB, fun p t ht => he p t ((hR t ht).trans (le_max_right _ _))⟩

private theorem entry_product_sum (s : ℝ) (hs : 0 ≤ s) (t : ℂ) (j : Ascending d) :
    HasSum (fun a : Fin d → ℕ => seriesWeight t a *
      (harmonicBlockTerm (fun i => a i+1) s j : ℂ)) (∏ i, regulatedEntry s t (j.val i)) := by
  have hh := complex_vector_hasSum _ _
    (fun i : Fin d => regulatedEntry_hasSum s hs t (j.val i))
  simpa only [seriesWeight, harmonicBlockTerm, Finset.prod_mul_distrib, Complex.ofReal_prod]
    using hh

private theorem entry_product_summable (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : ℂ) :
    Summable (fun p : (Fin d → ℕ) × Ascending d =>
      seriesWeight t p.1 * (harmonicBlockTerm (fun i => p.1 i+1) s p.2 : ℂ)) := by
  let R := max 1 ‖t‖
  have hR : 0 ≤ R := zero_le_one.trans (le_max_left _ _)
  have hh := (seriesWeight_summable R (le_max_left _ _) d).mul_of_nonneg (asc_majorant d)
    (fun _ => Finset.prod_nonneg (fun _ _ => by positivity)) (zetaTerm_nonneg _)
  apply hh.of_norm_bounded
  intro p
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (seriesWeight_bound p.1 t R (le_max_right _ _))
    (harmonicBlock_bound _ (fun _ => Nat.succ_pos _) hs p.2) (norm_nonneg _)
      (Finset.prod_nonneg (fun _ _ => by positivity))

theorem depthSeries_harmonic (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (t : ℂ) :
    HasSum (fun a : Fin d → ℕ => seriesWeight t a *
      (harmonicBlock (fun i => a i+1) s : ℂ)) (depthSeries d s t) := by
  have hj := entry_product_summable d s hs t
  let F (a : Fin d → ℕ) (j : Ascending d) :=
    seriesWeight t a * (harmonicBlockTerm (fun i => a i+1) s j : ℂ)
  have he : depthSeries d s t = ∑' a, ∑' j, F a j := by
    rw [← Summable.tsum_comm (f := F) hj]
    exact tsum_congr (fun j => (entry_product_sum s hs t j).tsum_eq.symm)
  rw [he]
  apply hj.prod.hasSum.congr_fun
  intro a
  simp only [harmonicBlock, Complex.ofReal_tsum, tsum_mul_left]

/-- Proposition 11, complex t, every finite depth, indexed by all a,m tuples simultaneously. -/
theorem MZV_depth (d : ℕ) (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (t : ℂ) :
    HasSum (fun p : (Fin d → ℕ) × (Fin d → ℕ) => depthMZVTerm s p t)
      (depthSeries d s t) := by
  have hj := (depthMZV_absolute d s hs hs' t).of_norm
  rw [hj.hasSum_iff, hj.tsum_prod]
  refine Eq.trans ?_ (depthSeries_harmonic d s hs t).tsum_eq
  apply tsum_congr
  intro a
  exact ((Complex.hasSum_ofReal.mpr (mzvSummand_hasSum (fun i => a i+1)
    (fun _ => Nat.succ_pos _) hs hs')).mul_left (seriesWeight t a)).tsum_eq

/-! ## From strictly increasing tuples to the depth expansion of the product -/

private def tupleSet (p : Σ d : ℕ, Ascending d) : Finset ℕ :=
  Finset.univ.image p.2.val

private theorem card_tupleSet (p : Σ d : ℕ, Ascending d) : (tupleSet p).card = p.1 := by
  rw [tupleSet, Finset.card_image_of_injective _ p.2.property.injective]
  simp

private def ascendingEquiv : (Σ d : ℕ, Ascending d) ≃ Finset ℕ :=
  Equiv.ofBijective tupleSet (by
    constructor
    · rintro ⟨d,j⟩ ⟨e,k⟩ h
      have de : d = e :=
        (card_tupleSet ⟨d,j⟩).symm.trans ((congrArg Finset.card h).trans (card_tupleSet ⟨e,k⟩))
      subst e
      apply congrArg (Sigma.mk d)
      apply Subtype.ext
      have hc : (tupleSet ⟨d,j⟩).card = d := card_tupleSet ⟨d,j⟩
      refine (Finset.orderEmbOfFin_unique hc ?_ j.property).trans
        (Finset.orderEmbOfFin_unique hc ?_ k.property).symm
      · exact fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · rw [h]
        exact fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro s
      exact ⟨⟨s.card, ⟨s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono⟩⟩,
        s.image_orderEmbOfFin_univ rfl⟩)

/-- Grouping the absolutely convergent expansion of a product by cardinality. -/
theorem depthExpansion {f : ℕ → ℂ} (h : Summable (fun i => ‖f i‖)) :
    HasSum (fun d => ∑' j : Ascending d, ∏ i, f (j.val i)) (∏' i, (1 + f i)) := by
  have hs := summable_finsetProd_of_summable_norm h
  have hS : HasSum (fun p : Σ d, Ascending d => ∏ i, f (p.2.val i)) (∏' i, (1 + f i)) := by
    rw [tprod_one_add hs]
    apply (ascendingEquiv.hasSum_iff.mpr hs.hasSum).congr_fun
    intro p
    exact (Finset.prod_image p.2.property.injective.injOn).symm
  exact hS.sigma (fun d => (hS.summable.sigma_factor d).hasSum)

private theorem norm_regulated_one {s : ℝ} (hs : 0 ≤ s) (j : ℕ) :
    ‖regulatedEntry s 1 j‖ ≤ (((j : ℝ)+1)⁻¹)^2 := by
  let x := ((j : ℝ)+1)⁻¹
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  have hd : 1 ≤ ‖1+(s:ℂ)*x‖ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_of_nonneg (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  change ‖(phi x 1 - x) / (1 + (s:ℂ)*x)‖ ≤ x^2
  rw [norm_div]
  refine (div_le_self (norm_nonneg _) hd).trans ?_
  simpa using norm_phi_sub (a:=x) (t:=1) (by rw [mul_one, Complex.norm_of_nonneg hx]; exact hx1)

theorem depthSeries_hasSum {s : ℝ} (hs : 0 ≤ s) :
    HasSum (fun d => depthSeries d s 1) (∏' j, (1 + regulatedEntry s 1 j)) :=
  depthExpansion (f := regulatedEntry s 1)
    (harmonic_square_summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_regulated_one hs))

theorem harmonicProductOne :
    HasProd (fun j => 1 + regulatedEntry 1 1 j) (Real.exp Real.eulerMascheroniConstant : ℂ) := by
  apply (harmonic_total_mass.map Complex.ofRealHom Complex.continuous_ofReal).congr_fun
  intro j
  let x := ((j : ℝ)+1)⁻¹
  have hx : 1 + (x:ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold x; positivity)
  change 1 + regulatedEntry 1 1 j = ((Real.exp x/(1+x) : ℝ) : ℂ)
  rw [regulatedEntry_one, Z_formula x _ one_ne_zero, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_add, Complex.ofReal_one, mul_one, one_mul]
  field_simp
  ring

/-- Theorem 10, sum over depths with the empty tuple contributing one. -/
theorem byDepth_exp_gamma :
    HasSum (fun d => depthSeries d 1 1) (Real.exp Real.eulerMascheroniConstant : ℂ) :=
  harmonicProductOne.tprod_eq ▸ depthSeries_hasSum zero_le_one

private theorem regulatedEntry_cont (j : ℕ) :
    Tendsto (fun s => regulatedEntry s 1 j) (𝓝[<] 1) (𝓝 (regulatedEntry 1 1 j)) := by
  let x := ((j:ℝ) + 1)⁻¹
  have h : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ha : Tendsto (fun s : ℝ => 1 + (s:ℂ)*x) (𝓝[<] 1) (𝓝 (1 + ((1:ℝ):ℂ)*x)) :=
    tendsto_const_nhds.add (h.ofReal.mul tendsto_const_nhds)
  have hb : 1 + ((1:ℝ):ℂ)*x ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold x; positivity)
  exact (tendsto_const_nhds (x := phi x 1 - (x : ℂ))).div ha hb

/-- Abel summation of the multiple zeta expansion over all depths, including depth zero. -/
theorem exp_gamma_MZV :
    Tendsto (fun s => ∑' d : ℕ, ∑' p : (Fin d → ℕ) × (Fin d → ℕ), depthMZVTerm s p 1)
      (𝓝[<] 1) (𝓝 (Real.exp Real.eulerMascheroniConstant : ℂ)) := by
  have hp := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝[<] (1:ℝ))
    (g := regulatedEntry 1 1) (f := fun s => regulatedEntry s 1) harmonic_square_summable
    regulatedEntry_cont
    (by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
      exact norm_regulated_one hs.1.le)
  rw [harmonicProductOne.tprod_eq] at hp
  apply hp.congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with s hs
  rw [← (depthSeries_hasSum hs.1.le).tsum_eq]
  exact tsum_congr fun d => (MZV_depth d s hs.1.le hs.2 1).tsum_eq.symm

/-! ## Coefficients of the expansion in depth and excess -/

theorem coeff_of_powerExpansion {f : ℂ → ℂ} {a : ℕ → ℂ}
    (h : ∀ z : ℂ, HasSum (fun n => a n * z^n) (f z)) (k : ℕ) :
    coeff f k = a k := by
  have hp : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    exact Eventually.of_forall fun z => by simpa [mul_comm] using h z
  have he := hp.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  have hc := (FormalMultilinearSeries.ofScalars_series_eq_iff ℂ _ _).mp he
  simpa only [coeff, div_eq_mul_inv, mul_comm] using congrFun hc k

theorem summable_Z_harm {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (t : ℂ) : Summable (fun j => Z (A j) t) := by
  apply (hs.mul_left ‖t‖).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [small_on_compact hs ‖t‖] with j hj
  exact norm_Z (ha j) (hj t le_rfl)

theorem markedDepthExpansion {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (t v : ℂ) :
    HasSum (fun d => (∑' j : Ascending d, ∏ i, Z (A (j.val i)) t) * v^d)
      (∏' j, (1 + v * Z (A j) t)) := by
  apply (depthExpansion ((summable_Z_harm ha hs t).mul_left v).norm).congr_fun
  intro d
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    tsum_mul_left, mul_comm]

theorem coeff_depthProduct {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j)
    (hs : Summable (fun j => A j ^ 2)) (d : ℕ) (t : ℂ) :
    coeff (fun v => ∏' j, (1 + v * Z (A j) t)) d =
      ∑' j : Ascending d, ∏ i, Z (A (j.val i)) t :=
  coeff_of_powerExpansion (markedDepthExpansion ha hs t) d

/-- A tuple a encodes the positive exponents a i + 1 and factorial indices a i + 2. -/
def tupleExcess (a : Fin d → ℕ) : ℕ := ∑ i, (a i + 1)

def depthTerm (a : Fin d → ℕ) : ℝ :=
  harmonicBlock (fun i => a i+1) 1 / ∏ i, (Nat.factorial (a i+2) : ℝ)

/-- The array indexed by excess k = r-1 and depth d. -/
def depthCoeff (k d : ℕ) : ℝ :=
  ∑' a : {a : Fin d → ℕ // tupleExcess a = k}, depthTerm a.val

theorem depthCoeff_nonneg (k d : ℕ) : 0 ≤ depthCoeff k d := by
  apply tsum_nonneg
  intro a
  unfold depthTerm
  apply div_nonneg _ (by positivity)
  exact tsum_nonneg (fun j => Finset.prod_nonneg (fun _ _ => by positivity))

theorem depthCoeff_zero_above {k d : ℕ} (h : k < d) : depthCoeff k d = 0 := by
  unfold depthCoeff
  have : IsEmpty {a : Fin d → ℕ // tupleExcess a = k} := by
    constructor
    rintro ⟨a,rfl⟩
    have hle : d ≤ tupleExcess a := by
      simpa [tupleExcess] using Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : Fin d => 1) (g := fun i => a i + 1) (fun i _ => Nat.succ_pos (a i))
    exact not_le.mpr h hle
  exact tsum_empty

theorem depthCoeff_hasSum (d : ℕ) (t : ℂ) :
    HasSum (fun k => (depthCoeff k d : ℂ) * t^k) (depthSeries d 1 t) := by
  apply ((depthSeries_harmonic d 1 zero_le_one t).tsum_fiberwise tupleExcess).congr_fun
  intro k
  rw [depthCoeff, Complex.ofReal_tsum, ← tsum_mul_right]
  apply tsum_congr
  intro a
  change (depthTerm a.val : ℂ) * t^k = seriesWeight t a.val *
    (harmonicBlock (fun i => a.val i+1) 1 : ℂ)
  conv_lhs => rhs; rw [← a.property]
  simp only [depthTerm, seriesWeight, factorialWeight, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, tupleExcess, Complex.ofReal_div, Complex.ofReal_prod,
    Complex.ofReal_natCast]
  ring

theorem coeff_depthSeries (d k : ℕ) : coeff (depthSeries d 1) k = (depthCoeff k d : ℂ) :=
  coeff_of_powerExpansion (depthCoeff_hasSum d) k

theorem depthColumn (d : ℕ) :
    HasSum (fun k => (depthCoeff k d : ℂ)) (depthSeries d 1 1) := by
  simpa only [one_pow, mul_one] using depthCoeff_hasSum d 1

theorem depthColumn_real (d : ℕ) : HasSum (fun k => depthCoeff k d) (depthSeries d 1 1).re :=
  (depthColumn d).map Complex.reCLM Complex.continuous_re

theorem byDepth_array :
    HasSum (fun d => ∑' k, depthCoeff k d) (Real.exp Real.eulerMascheroniConstant) :=
  (byDepth_exp_gamma.map Complex.reCLM Complex.continuous_re).congr_fun
    (fun d => (depthColumn_real d).tsum_eq)

theorem depthArray_summable : Summable (fun p : ℕ × ℕ => depthCoeff p.2 p.1) :=
  (summable_prod_of_nonneg (fun p => depthCoeff_nonneg p.2 p.1)).mpr
    ⟨fun d => (depthColumn_real d).summable, byDepth_array.summable⟩

/-- Both summations in Theorem 10, including the origin of the array. -/
theorem double_decomposition :
    HasSum (fun k => ∑ d ∈ Finset.range (k+1), depthCoeff k d) (Real.exp Real.eulerMascheroniConstant) ∧
    HasSum (fun d => ∑' k, depthCoeff k d) (Real.exp Real.eulerMascheroniConstant) := by
  refine ⟨?_, byDepth_array⟩
  have hp : HasSum (fun p : ℕ × ℕ => depthCoeff p.2 p.1) (Real.exp Real.eulerMascheroniConstant) :=
    depthArray_summable.hasSum_iff.mpr (depthArray_summable.tsum_prod.trans byDepth_array.tsum_eq)
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hp).prod_fiberwise
  intro k
  apply (depthArray_summable.prod_symm.prod_factor k).hasSum_iff.mpr
  apply tsum_eq_sum
  intro d hd
  exact depthCoeff_zero_above (Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hd)))

private theorem finite_excess (d k : ℕ) :
    Finite {a : Fin d → ℕ // tupleExcess a = k} := by
  let F : {a : Fin d → ℕ // tupleExcess a = k} → Fin d → Fin k :=
    fun a i => ⟨a.val i, by
      have h := Finset.single_le_sum (f := fun j => a.val j + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans a.property.le⟩
  exact Finite.of_injective F (fun _ _ h => Subtype.ext (funext fun i =>
    congrArg Fin.val (congrFun h i)))

/-- Equation Crd_MZV, with the constraint on factorial indices imposed before the Abel limit. -/
theorem depthCoeff_MZV (k d : ℕ) :
    Tendsto (fun s => ∑' a : {a : Fin d → ℕ // tupleExcess a = k},
      (∑' m, mzvSummand (fun i => a.val i + 1) s m) /
        ∏ i, (Nat.factorial (a.val i + 2) : ℝ))
      (𝓝[<] 1) (𝓝 (depthCoeff k d)) := by
  let := finite_excess d k
  let := Fintype.ofFinite {a : Fin d → ℕ // tupleExcess a = k}
  simp only [depthCoeff, depthTerm, tsum_fintype]
  apply tendsto_finsetSum
  intro a _
  exact (mzvSummand_abel (fun i => a.val i + 1) (fun _ => Nat.succ_pos _)).div_const _

private theorem depthSeries_joint_limit {β : Type} {l : Filter β} (d : ℕ)
    (u : β → ℝ) (v : β → ℂ) (t : ℂ) (hu : ∀ᶠ b in l, 0 ≤ u b) (hv : Tendsto v l (𝓝 t))
    (hh : ∀ a : Fin d → ℕ,
      Tendsto (fun b => harmonicBlock (fun i => a i+1) (u b)) l
        (𝓝 (harmonicBlock (fun i => a i+1) 1))) :
    Tendsto (fun b => depthSeries d (u b) (v b)) l (𝓝 (depthSeries d 1 t)) := by
  let R := ‖t‖ + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hR' : 0 ≤ R := zero_le_one.trans hR
  let F (s : ℝ) (z : ℂ) (a : Fin d → ℕ) :=
    seriesWeight z a * (harmonicBlock (fun i => a i+1) s : ℂ)
  have h : Tendsto (fun b => ∑' a, F (u b) (v b) a) l (𝓝 (∑' a, F 1 t a)) := by
    apply tendsto_tsum_of_dominated_convergence
      ((seriesWeight_summable R hR d).mul_right (multiZeta (fun _ : Fin d => 2)))
    · intro a
      apply Tendsto.mul _ (hh a).ofReal
      apply tendsto_finsetProd
      intro i _
      exact (hv.pow _).div_const _
    · filter_upwards [hu, hv.norm.eventually_le_const (show ‖t‖ < R by unfold R; linarith)]
        with b hb hb' a
      have hz := tsum_of_norm_bounded (asc_majorant d).hasSum
        (harmonicBlock_bound (fun i => a i+1) (fun _ => Nat.succ_pos _) hb)
      unfold F
      rw [norm_mul, Complex.norm_real]
      exact mul_le_mul (seriesWeight_bound a _ R hb') hz (norm_nonneg _)
        (Finset.prod_nonneg (fun _ _ => by positivity))
  have he : (∑' a, F 1 t a) = depthSeries d 1 t :=
    (depthSeries_harmonic d 1 zero_le_one t).tsum_eq
  rw [he] at h
  apply h.congr'
  filter_upwards [hu] with b hb
  exact (depthSeries_harmonic d _ hb _).tsum_eq

/-- Local uniform convergence in complex t as the regulator approaches one. -/
theorem depthSeries_abel_uniform (d : ℕ) :
    TendstoLocallyUniformly (depthSeries d) (depthSeries d 1) (𝓝[<] 1) := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let l := (𝓝[<] (1:ℝ)) ×ˢ (𝓝 t)
  have hpos : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 ≤ s := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs using hs.1.le
  have hx := depthSeries_joint_limit (l := l) d (fun _ => 1) Prod.snd t
    (Eventually.of_forall (fun _ => zero_le_one)) tendsto_snd (fun _ => tendsto_const_nhds)
  have hy := depthSeries_joint_limit (l := l) d Prod.fst Prod.snd t
    (tendsto_fst.eventually hpos) tendsto_snd (fun a =>
      (harmonicBlock_abel (fun i => a i+1) (fun _ => Nat.succ_pos _)).comp tendsto_fst)
  exact (hx.prodMk_nhds hy).mono_right (nhds_le_uniformity _)

/-- Equation Sd_MZV, valid at any complex t, in particular t = 1. -/
theorem depthMZV_abel (d : ℕ) (t : ℂ) :
    Tendsto (fun s => ∑' p : (Fin d → ℕ) × (Fin d → ℕ), depthMZVTerm s p t)
      (𝓝[<] 1) (𝓝 (depthSeries d 1 t)) := by
  have hpos : ∀ᶠ s : ℝ in 𝓝[<] 1, 0 ≤ s := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs using hs.1.le
  apply (depthSeries_joint_limit d id (fun _ => t) t hpos tendsto_const_nhds
    (fun a => harmonicBlock_abel (fun i => a i+1) (fun _ => Nat.succ_pos _))).congr'
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with s hs
  exact (MZV_depth d s hs.1.le hs.2 t).tsum_eq.symm

end YoungAnalytic
end
end Part13

/-! ## 14. The row sums and their identification with the analytic coefficients -/

section Part14
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

theorem En_degree (A : ℕ → ℝ) {n d : ℕ} (h : n < d) : En A n d = fun _ => 0 := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero => omega
    | succ d => exact En_empty A d
  | succ n ih =>
    cases d with
    | zero => omega
    | succ d =>
      rw [En_succ, ih (show n < d+1 by omega), ih (show n < d by omega)]
      simp

theorem depth_finite_product (A : ℕ → ℝ) (n : ℕ) :
    finiteProduct A n = fun t => ∑ d ∈ range (n+1), En A n d t := by
  funext t
  have h : HasSum (fun d => En A n d t) (finiteProduct A n t) := by
    have he : marked A n t 1 = finiteProduct A n t := by simp [marked, finiteProduct]
    simpa only [one_pow, mul_one, he, En] using taylor_entire (marked_entire A n t) 1
  rw [← h.tsum_eq]
  apply tsum_eq_sum
  intro d hd
  rw [En_degree A (show n < d by simp at hd; omega)]

theorem depth_row {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (k : ℕ) : (C A k : ℂ) = ∑ d ∈ range (k+1), Crd A k d := by
  rw [← limit_coeff_real ha hs]
  apply tendsto_nhds_unique (coeff_limit ha hs k)
  have h := tendsto_finsetSum (range (k+1)) (fun d _ => En_limit ha hs d k)
  apply h.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [depth_finite_product, coeff_sum (range (n+1)) (En_entire A n)]
  apply sum_subset (range_mono (Nat.succ_le_succ hn))
  intro d _ hd
  exact En_vanish A n (by simp at hd; omega)

theorem E_harmonic (d : ℕ) : E harm d = depthSeries d 1 := by
  funext t
  unfold E markedLimit
  rw [coeff_depthProduct harm_nonneg harm_sq, depthSeries]
  simp only [regulatedEntry_one, harm]

theorem Crd_harmonic (k d : ℕ) : Crd harm k d = (depthCoeff k d : ℂ) := by
  rw [Crd, E_harmonic, coeff_depthSeries]

theorem harmonic_row (k : ℕ) : C harm k = ∑ d ∈ range (k+1), depthCoeff k d := by
  apply Complex.ofReal_injective
  rw [depth_row harm_nonneg harm_sq, Complex.ofReal_sum]
  exact sum_congr rfl fun d _ => Crd_harmonic k d

end YoungAnalytic
end
end Part14

/-! ## 15. An explicit formula for the Newton coefficients -/

section Part15
/-!
# Coefficients of the power sums

The tuple b records the positive excesses, so the corresponding exponents
in the exponential series are bᵢ + 1. The entry with index j has denominator
j + 1 for the harmonic alphabet.
-/
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

theorem coeff_pow_tuple {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k h : ℕ) :
    coeff (fun t => f t ^ k) h = ∑ v ∈ finAntidiagonal k h, ∏ i, coeff f (v i) := by
  induction k generalizing h with
  | zero =>
    cases h <;> simp [finAntidiagonal, finAntidiagonal.aux, coeff_const]
  | succ k ih =>
    simp only [pow_succ']
    rw [coeff_mul (g := fun t => f t ^ k) hf (hf.pow k)]
    unfold finAntidiagonal
    rw [finAntidiagonal.aux, sum_disjiUnion, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro i _
    rw [ih, mul_sum, sum_map]
    apply sum_congr rfl
    intro v _
    simp [Fin.prod_univ_succ]

/-- The finite rational factor in the single-sum formula. -/
def tupleFactor (k h : ℕ) : ℚ :=
  ∑ v ∈ (finAntidiagonal k h).filter (fun v => ∀ i, 0 < v i),
    ∏ i, ((v i + 1).factorial : ℚ)⁻¹

theorem tupleFactor_vanish {k h : ℕ} (hh : h < k) : tupleFactor k h = 0 := by
  unfold tupleFactor
  apply sum_eq_zero
  intro v hv
  obtain ⟨hv, hp⟩ := mem_filter.mp hv
  have hl : ∑ _ : Fin k, 1 ≤ ∑ i, v i := sum_le_sum (fun i _ => hp i)
  rw [mem_finAntidiagonal.mp hv] at hl
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hl
  exact (not_le_of_gt hh hl).elim

theorem coeff_Z_pow (a : ℝ) (k h : ℕ) :
    coeff (fun t => Z a t ^ k) h =
      (tupleFactor k h : ℂ) * ((a : ℂ)^(h+k) / (1+(a : ℂ))^k) := by
  rw [coeff_pow_tuple (Z_entire a), tupleFactor, Rat.cast_sum, sum_mul]
  rw [sum_filter]
  apply sum_congr rfl
  intro v hv
  split
  case isFalse hp =>
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    apply prod_eq_zero_iff.mpr
    exact ⟨i, mem_univ i, by simp [Nat.eq_zero_of_le_zero hi]⟩
  rename_i hp
  have hi (i : Fin k) :
      coeff (Z a) (v i) = (((v i + 1).factorial : ℂ)⁻¹ *
        ((a : ℂ)^(v i+1) / (1+(a : ℂ)))) := by
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (hp i).ne'
    rw [hb, coeff_Z_succ, show b.succ + 1 = b + 2 by rfl]
    ring
  simp only [hi, prod_mul_distrib, prod_div_distrib, prod_pow_eq_pow_sum, sum_add_distrib,
    mem_finAntidiagonal.mp hv, sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, Rat.cast_prod, Rat.cast_inv, Rat.cast_natCast]

/-- Single sums for the general alphabet, with h the excess and k the power. -/
theorem Q_explicit {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) (h : ℕ) :
    Q A k h = (tupleFactor k h : ℂ) *
      ↑(∑' j, A j ^ (h+k) / (1+A j)^k) := by
  rw [Q_tsum ha hs hk, Complex.ofReal_tsum, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [coeff_Z_pow]
  push_cast
  rfl

theorem Q_vanish {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) {h : ℕ} (hh : h < k) : Q A k h = 0 := by
  simp [Q_explicit ha hs hk, tupleFactor_vanish hh]

def shiftedTerm (h k j : ℕ) : ℝ := 1 / (((j:ℝ)+1)^h * ((j:ℝ)+2)^k)

theorem harm_term (k h j : ℕ) :
    harm j ^ (h+k) / (1 + harm j)^k = shiftedTerm h k j := by
  unfold harm shiftedTerm
  rw [show 1 + ((j:ℝ)+1)⁻¹ = ((j:ℝ)+2) / (j+1) by field_simp; ring,
    div_pow, inv_pow, pow_add]
  field_simp

/-- The harmonic specialization of the single-sum formula. -/
theorem Q_harmonic {k : ℕ} (hk : 0 < k) (h : ℕ) :
    Q harm k h = (tupleFactor k h : ℂ) * ↑(∑' j, shiftedTerm h k j) := by
  simp only [Q_explicit harm_nonneg harm_sq hk, harm_term]

theorem Q_summable {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k h : ℕ} (hk : 0 < k) (hh : k ≤ h) :
    Summable (fun j => A j ^ (h+k) / (1+A j)^k) := by
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hs.tendsto_atTop_zero.eventually_le_const zero_lt_one] with j hj
  have h0 := ha j
  have h1 : A j ≤ 1 := by nlinarith
  rw [Real.norm_of_nonneg (by positivity)]
  exact (div_le_self (by positivity) (one_le_pow₀ (by linarith))).trans
    (pow_le_pow_of_le_one h0 h1 (by omega))

end YoungAnalytic
end
end Part15

/-! ## 16. Newton recurrence for the limiting array -/

section Part16
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

theorem infinite_newton {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (d : ℕ) (t : ℂ) :
    ((d+1 : ℕ) : ℂ) * E A (d+1) t =
      ∑ i ∈ range (d+1), (-1:ℂ)^i * (power A (i+1) t * E A (d-i) t) := by
  have hE (a : ℕ) := (En_uniform ha hs a).tendsto_at (Set.mem_univ t)
  have hp (i : ℕ) := (powers_uniform ha hs (Nat.succ_pos i)).tendsto_at (Set.mem_univ t)
  apply tendsto_nhds_unique ((hE (d+1)).const_mul ((d+1 : ℕ) : ℂ))
  have h := tendsto_finsetSum (range (d+1)) (fun i _ =>
    ((hp i).mul (hE (d-i))).const_mul ((-1:ℂ)^i))
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have he := efn_newton (fun j => Z (A j) t) n d
  simp only [mul_assoc] at he
  exact he.symm

/-- Newton recurrence for all nonnegative square-summable alphabets.
The index k represents r - 1. Terms of power degree i+1 start at h = i+1. -/
theorem Crd_newton {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (k d : ℕ) : ((d+1 : ℕ) : ℂ) * Crd A k (d+1) =
      ∑ i ∈ range (d+1), (-1:ℂ)^i * ∑ h ∈ Ico (i+1) (k+1), Q A (i+1) h * Crd A (k-h) (d-i) := by
  have hd (i : ℕ) : Differentiable ℂ (fun t => power A (i+1) t * E A (d-i) t) :=
    (power_entire ha hs (Nat.succ_pos i)).mul (E_entire ha hs _)
  have hd' (i : ℕ) : Differentiable ℂ (fun t => (-1:ℂ)^i * (power A (i+1) t * E A (d-i) t)) :=
    (hd i).const_mul _
  rw [Crd, ← coeff_const_mul _ (E_entire ha hs _), funext (infinite_newton ha hs d),
    coeff_sum _ hd']
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_const_mul _ (hd i), coeff_mul (power_entire ha hs (Nat.succ_pos i)) (E_entire ha hs _)]
  congr 1
  symm
  apply sum_subset
  · exact fun _ hh => mem_range.mpr (mem_Ico.mp hh).2
  · intro h hh h'
    have hlt : h < i+1 := lt_of_not_ge (fun he => h' (mem_Ico.mpr ⟨he, mem_range.mp hh⟩))
    exact mul_eq_zero_of_left (Q_vanish ha hs (Nat.succ_pos i) hlt) _

end YoungAnalytic
end
end Part16

/-! ## 17. Scaled harmonic, even and odd alphabets -/

section Part17
/-!
# Arithmetic alphabets
Euler's limit for Gamma evaluates the normalized total mass of the
scaled harmonic alphabet. The two parity classes follow by splitting
the infinite product into disjoint subsequences.
-/

open Filter Finset
open scoped Topology

noncomputable section
namespace YoungAnalytic

theorem scaled_harmonic_summable (c : ℝ) :
    Summable (fun j : ℕ => (c / (j + (1 : ℝ))) ^ 2) := by
  simpa only [div_eq_mul_inv, mul_pow] using harmonic_square_summable.mul_left (c^2)

theorem scaled_harmonic_finite (c : ℝ) (n : ℕ) :
    (∏ i ∈ range n, Real.exp (c / (i + (1 : ℝ))) / (1 + c / (i + (1 : ℝ)))) =
      Real.exp (c * harmonic n) * ((n.factorial : ℝ) /
        (∏ i ∈ range n, (c + ((i : ℝ)+1)))) := by
  have hnum : ∏ i ∈ range n, Real.exp (c / (i + (1 : ℝ))) = Real.exp (c * harmonic n) := by
    rw [← Real.exp_sum, harmonic]
    push_cast
    simp_rw [mul_sum, div_eq_mul_inv]
  have hden : ∏ i ∈ range n, (1 + c / (i + (1 : ℝ))) =
      (∏ i ∈ range n, (c + ((i : ℝ)+1))) / (n.factorial : ℝ) := by
    rw [← prod_range_add_one_eq_factorial, Nat.cast_prod, ← prod_div_distrib]
    apply prod_congr rfl
    intro i _
    push_cast
    field_simp
    ring
  rw [prod_div_distrib, hnum, hden, div_div_eq_mul_div, mul_div_assoc]

theorem scaled_harmonic_gammaSeq {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 0 < n) :
    Real.exp (c * ((harmonic n : ℝ) - Real.log n)) * (c * Real.GammaSeq c n) =
    ∏ i ∈ range n, Real.exp (c / (i + (1 : ℝ))) / (1 + c / (i + (1 : ℝ))) := by
  rw [scaled_harmonic_finite, Real.GammaSeq, prod_range_succ', Real.rpow_def_of_pos (by positivity),
    mul_sub, Real.exp_sub, mul_comm c (Real.log _)]
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hp : 0 < ∏ i ∈ range n, (c + ((i : ℝ)+1)) := prod_pos (fun _ _ => by positivity)
  field_simp

/-- The mass for the alphabet c, c/2, c/3, …, including c = 0. -/
theorem scaled_harmonic_mass {c : ℝ} (hc : 0 ≤ c) :
    HasProd (fun i : ℕ => Real.exp (c / (i + (1 : ℝ))) / (1 + c / (i + (1 : ℝ))))
      (Real.exp (c * Real.eulerMascheroniConstant) * Real.Gamma (1+c)) := by
  rcases hc.eq_or_lt with h|h
  · subst c
    simp [Real.Gamma_one, hasProd_one]
  have hm := (finite_total_mass (a := fun i => c / (i + (1 : ℝ)))
    (fun _ => by positivity)).mpr (scaled_harmonic_summable c)
  rw [hm.hasProd_iff_tendsto_nat, add_comm 1 c, Real.Gamma_add_one h.ne']
  apply ((Real.tendsto_harmonic_sub_log.const_mul c).rexp.mul
    ((Real.GammaSeq_tendsto_Gamma c).const_mul c)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact scaled_harmonic_gammaSeq h hn

def harmonicFactor (i : ℕ) : ℝ :=
  Real.exp (((i : ℝ) + 1)⁻¹) / (1 + ((i : ℝ) + 1)⁻¹)

/-- Index 2i+1 in the zero-based representation has denominator 2i+2. -/
theorem even_harmonic_mass :
    HasProd (fun i : ℕ => harmonicFactor (2*i+1))
      (Real.sqrt Real.pi / 2 * Real.exp (Real.eulerMascheroniConstant / 2)) := by
  have h := scaled_harmonic_mass (c := 1/2) (by norm_num)
  rw [add_comm (1:ℝ) (1/2), Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),
    Real.Gamma_one_half_eq] at h
  rw [show Real.sqrt Real.pi / 2 * Real.exp (Real.eulerMascheroniConstant / 2) =
      Real.exp (1/2*Real.eulerMascheroniConstant) * (1/2 * Real.sqrt Real.pi) by
        rw [show 1/2*Real.eulerMascheroniConstant = Real.eulerMascheroniConstant / 2 by ring]
        ring]
  apply h.congr_fun
  intro i
  have he : (((↑(2*i+1) : ℝ)) + 1)⁻¹ = (1/2) / (i + (1:ℝ)) := by
    push_cast
    field_simp
    ring
  simp only [harmonicFactor, he]

/-- Index 2i in the zero-based representation has denominator 2i+1. -/
theorem odd_harmonic_mass :
    HasProd (fun i : ℕ => harmonicFactor (2*i))
      (2 / Real.sqrt Real.pi * Real.exp (Real.eulerMascheroniConstant / 2)) := by
  have hs : Summable (fun i : ℕ => (((↑(2*i) : ℝ) + 1)⁻¹) ^ 2) :=
    harmonic_square_summable.comp_injective (i := fun i => 2*i) (by
      intro i j hij
      dsimp at hij
      omega)
  have hodd : Multipliable (fun i : ℕ => harmonicFactor (2*i)) :=
    (finite_total_mass (a := fun i => ((↑(2*i) : ℝ) + 1)⁻¹) (fun _ => by positivity)).mpr hs
  have ho := hodd.hasProd
  have he := (HasProd.even_mul_odd (f := harmonicFactor) ho even_harmonic_mass).unique
    harmonic_total_mass
  have hpos : Real.sqrt Real.pi / 2 * Real.exp (Real.eulerMascheroniConstant / 2) ≠ 0 := by
    positivity
  have heq : (∏' i : ℕ, harmonicFactor (2*i)) =
      2 / Real.sqrt Real.pi * Real.exp (Real.eulerMascheroniConstant / 2) := by
    apply mul_right_cancel₀ hpos
    rw [he]
    have hx : Real.exp Real.eulerMascheroniConstant =
        Real.exp (Real.eulerMascheroniConstant / 2) * Real.exp (Real.eulerMascheroniConstant / 2) := by
      rw [← Real.exp_add, add_halves]
    rw [hx]
    field_simp
  exact heq ▸ ho

end YoungAnalytic
end
end Part17

/-! ## 18. Prime alphabets -/

section Part18
/-!
# Diagonal masses for the arithmetic alphabets of §7

The prime formulas use the convergent series definition of the
Meissel–Mertens constant in the paper. The enumeration of the primes
is arbitrary. In the Dirichlet series for ζ(2), the natural index 0
contributes zero because the inverse of 0 in Lean is 0.
-/

noncomputable section
namespace YoungAnalytic

theorem scaled_harmonic_diagonals {c : ℝ} (hc : 0 ≤ c) :
    HasSum (C (fun i => c / (i + (1:ℝ))))
      (Real.exp (c * Real.eulerMascheroniConstant) * Real.Gamma (1+c)) := by
  rw [← (scaled_harmonic_mass hc).tprod_eq]
  exact infinite_mass (fun _ => by positivity) (scaled_harmonic_summable c)

theorem even_harmonic_diagonals :
    HasSum (C (fun i => harm (2*i+1)))
      (Real.sqrt Real.pi / 2 * Real.exp (Real.eulerMascheroniConstant / 2)) := by
  rw [← even_harmonic_mass.tprod_eq]
  exact infinite_mass (A := fun i => harm (2*i+1)) (fun _ => harm_nonneg _)
    (harm_sq.comp_injective (i := fun i => 2*i+1) (by intro i j h; dsimp at h; omega))

theorem odd_harmonic_diagonals :
    HasSum (C (fun i => harm (2*i)))
      (2 / Real.sqrt Real.pi * Real.exp (Real.eulerMascheroniConstant / 2)) := by
  rw [← odd_harmonic_mass.tprod_eq]
  exact infinite_mass (A := fun i => harm (2*i)) (fun _ => harm_nonneg _)
    (harm_sq.comp_injective (i := fun i => 2*i) (by intro i j h; dsimp at h; omega))

def primeRecip (p : Nat.Primes) : ℝ := ((p.val : ℝ))⁻¹

theorem primeRecip_bounds (p : Nat.Primes) : 0 ≤ primeRecip p ∧ primeRecip p ≤ 1/2 := by
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  unfold primeRecip
  constructor
  · positivity
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp

def zetaTwo : ℝ := ∑' n : ℕ, ((n : ℝ)⁻¹)^2

theorem zetaTwo_summable : Summable (fun n : ℕ => ((n : ℝ)⁻¹)^2) := by
  simpa only [inv_pow] using (Real.summable_nat_pow_inv (p := 2)).mpr (by decide)

theorem primeRecip_summable : Summable (fun p : Nat.Primes => (primeRecip p)^2) :=
  zetaTwo_summable.comp_injective (i := fun p : Nat.Primes => p.val) Subtype.val_injective

theorem zetaTwo_euler : HasProd (fun p : Nat.Primes => (1 - primeRecip p ^ 2)⁻¹) zetaTwo := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n : ℝ)⁻¹)^2
      map_one' := by simp
      map_zero' := by simp
      map_mul' := by intro m n; simp [mul_pow, mul_comm] }
  exact EulerProduct.eulerProduct_completely_multiplicative_hasProd
    (f := f) zetaTwo_summable.norm

theorem log_prime_bound {x : ℝ} (hb : x ≤ 1/2) :
    ‖x + Real.log (1-x)‖ ≤ 2 * x^2 := by
  have hp : 0 < 1-x := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have h : (1-x)⁻¹ ≤ 1+x+2*x^2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hb)]
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [Real.log_le_sub_one_of_pos hp])]
  linarith

def mertensTerm (p : Nat.Primes) := primeRecip p + Real.log (1-primeRecip p)

theorem mertensTerm_summable : Summable mertensTerm :=
  (primeRecip_summable.mul_left 2).of_norm_bounded
    (fun p => log_prime_bound (primeRecip_bounds p).2)

def meisselMertens := Real.eulerMascheroniConstant + ∑' p, mertensTerm p

theorem prime_total_mass :
    HasProd (fun p : Nat.Primes => Real.exp (primeRecip p) / (1 + primeRecip p))
      (Real.exp (meisselMertens - Real.eulerMascheroniConstant) * zetaTwo) := by
  rw [meisselMertens, add_sub_cancel_left]
  apply (mertensTerm_summable.hasSum.rexp.mul zetaTwo_euler).congr_fun
  intro p
  obtain ⟨hp, hp'⟩ := primeRecip_bounds p
  have h : 0 < 1-primeRecip p := by linarith
  change _ = Real.exp (mertensTerm p) * (1 - primeRecip p ^ 2)⁻¹
  rw [mertensTerm, Real.exp_add, Real.exp_log h,
    show 1 - primeRecip p ^ 2 = (1+primeRecip p)*(1-primeRecip p) by ring]
  field_simp

def primeAlphabet (e : ℕ ≃ Nat.Primes) (i : ℕ) := primeRecip (e i)

theorem prime_diagonals (e : ℕ ≃ Nat.Primes) :
    HasSum (C (primeAlphabet e))
      (Real.exp (meisselMertens - Real.eulerMascheroniConstant) * zetaTwo) := by
  rw [← (e.hasProd_iff.mpr prime_total_mass).tprod_eq]
  exact infinite_mass (A := primeAlphabet e) (fun i => (primeRecip_bounds (e i)).1)
    (primeRecip_summable.comp_injective e.injective)

def augmentedPrimes (e : ℕ ≃ Nat.Primes) : ℕ → ℝ
  | 0 => 1
  | n+1 => primeAlphabet e n

theorem augmented_prime_diagonals (e : ℕ ≃ Nat.Primes) :
    HasSum (C (augmentedPrimes e))
      (Real.exp 1 / 2 * zetaTwo * Real.exp (meisselMertens - Real.eulerMascheroniConstant)) := by
  have ha : ∀ i, 0 ≤ augmentedPrimes e i := by
    intro i
    cases i with
    | zero => exact zero_le_one
    | succ n => exact (primeRecip_bounds (e n)).1
  have hp := HasProd.zero_mul
    (f := fun i => Real.exp (augmentedPrimes e i) / (1 + augmentedPrimes e i))
    (e.hasProd_iff.mpr prime_total_mass)
  have hs := infinite_mass ha ((finite_total_mass ha).mp hp.multipliable)
  rw [T, hp.tprod_eq, augmentedPrimes] at hs
  convert hs using 1
  ring

end YoungAnalytic
end
end Part18

/-! ## 19. Normalization and proportions for general alphabets -/

section Part19
/-!
# The diagonal probabilities of a nonnegative square-summable alphabet

We index by k = r − 1. The finite mass D is obtained directly from
the unnormalized master product at u = 1, including the empty shape.
-/

open Filter Finset Topology
noncomputable section
namespace YoungAnalytic

def D (A : ℕ → ℝ) (n k : ℕ) :=
  (coeff (fun t => ∏ j ∈ range n, (1 + phi (A j) t)) k).re

def firstDiagonal (A : ℕ → ℝ) (n : ℕ) := ∏ j ∈ range n, (1 + A j)

def proportion (A : ℕ → ℝ) (k : ℕ) := C A k / T A

variable {A : ℕ → ℝ}

theorem firstDiagonal_pos (ha : ∀ j, 0 ≤ A j) (n : ℕ) : 0 < firstDiagonal A n :=
  prod_pos (fun j _ => add_pos_of_pos_of_nonneg zero_lt_one (ha j))

theorem D_product (ha : ∀ j, 0 ≤ A j) (n : ℕ) :
    (fun t => ∏ j ∈ range n, (1 + phi (A j) t)) =
      fun t => (firstDiagonal A n : ℂ) * finiteProduct A n t := by
  funext t
  rw [firstDiagonal, Complex.ofReal_prod, finiteProduct, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  have h : 1 + (A j:ℂ) ≠ 0 := by
    exact_mod_cast (show 1 + A j ≠ 0 from (add_pos_of_pos_of_nonneg zero_lt_one (ha j)).ne')
  rw [Complex.ofReal_add, Complex.ofReal_one, Z, mul_add, mul_div_cancel₀ _ h]
  ring

theorem D_normalization (ha : ∀ j, 0 ≤ A j) (n k : ℕ) :
    D A n k = firstDiagonal A n * Cn A n k := by
  rw [D, D_product ha, coeff_const_mul _ (partial_entire _ _), Complex.re_ofReal_mul, Cn]

theorem D_nonneg (ha : ∀ j, 0 ≤ A j) (n k : ℕ) : 0 ≤ D A n k := by
  rw [D_normalization ha, Cn_eq]
  exact mul_nonneg (firstDiagonal_pos ha n).le (massCoeff_nonneg ha n k)

theorem D_total (ha : ∀ j, 0 ≤ A j) (n : ℕ) :
    HasSum (D A n) (Real.exp (∑ j ∈ range n, A j)) := by
  have he : firstDiagonal A n * (∏ j ∈ range n, Real.exp (A j) / (1 + A j)) =
      Real.exp (∑ j ∈ range n, A j) := by
    rw [Real.exp_sum, firstDiagonal, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    exact mul_div_cancel₀ _ (add_pos_of_pos_of_nonneg zero_lt_one (ha j)).ne'
  rw [← he]
  exact ((finite_mass ha n).mul_left (firstDiagonal A n)).congr_fun (D_normalization ha n)

theorem D_ratio (ha : ∀ j, 0 ≤ A j) (n k : ℕ) :
    D A n k / (∑' i, D A n i) = Cn A n k / (∑' i, Cn A n i) := by
  simp only [D_normalization ha, tsum_mul_left]
  exact mul_div_mul_left _ _ (firstDiagonal_pos ha n).ne'

theorem D_probability (ha : ∀ j, 0 ≤ A j) (n : ℕ) :
    HasSum (fun k => D A n k / (∑' i, D A n i)) 1 := by
  rw [(D_total ha n).tsum_eq]
  simpa only [div_self (Real.exp_pos _).ne'] using (D_total ha n).div_const
    (Real.exp (∑ j ∈ range n, A j))

theorem proportion_nonneg (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2)) (k : ℕ) :
    0 ≤ proportion A k :=
  div_nonneg (C_nonneg ha hs k) (zero_le_one.trans (total_mass_bounds ha hs).1)

theorem proportion_sum (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2)) :
    HasSum (proportion A) 1 := by
  have h : 0 < T A := zero_lt_one.trans_le (total_mass_bounds ha hs).1
  unfold proportion
  simpa only [div_self h.ne'] using (infinite_mass ha hs).div_const (T A)

/-- Proposition 16, pointwise convergence. -/
theorem D_proportion_limit (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2)) (k : ℕ) :
    Tendsto (fun n => D A n k / (∑' i, D A n i)) atTop (𝓝 (proportion A k)) := by
  have h : 0 < T A := zero_lt_one.trans_le (total_mass_bounds ha hs).1
  have ht := mass_tendsto ha hs
  rw [(infinite_mass ha hs).tsum_eq] at ht
  simp_rw [D_ratio ha]
  exact (diagonal_limit ha hs k).div ht h.ne'

/-- Proposition 16, simultaneous convergence over all diagonals. -/
theorem D_proportions_l1 (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2)) :
    Tendsto (fun n => ∑' k, |D A n k / (∑' i, D A n i) - proportion A k|)
      atTop (𝓝 0) := by
  simp_rw [D_ratio ha]
  exact alphabet_proportions ha hs

/-! The disjoint union of two alphabets is reindexed by any bijection
with the disjoint union of their index sets. Equal entries are retained. -/

theorem T_perm (A : ℕ → ℝ) (e : Equiv.Perm ℕ) : T (A ∘ e) = T A :=
  e.tprod_eq (fun j => Real.exp (A j) / (1+A j))

theorem markedLimit_perm (A : ℕ → ℝ) (e : Equiv.Perm ℕ) (t v : ℂ) :
    markedLimit (A ∘ e) t v = markedLimit A t v :=
  e.tprod_eq (fun j => 1 + v * Z (A j) t)

def joined (A B : ℕ → ℝ) (e : ℕ ≃ ℕ ⊕ ℕ) (j : ℕ) := Sum.elim A B (e j)

theorem T_joined {B : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (hb : ∀ j, 0 ≤ B j) (hs' : Summable (fun j => B j ^ 2)) (e : ℕ ≃ ℕ ⊕ ℕ) :
    T (joined A B e) = T A * T B := by
  let f := fun j : ℕ ⊕ ℕ => Real.exp (Sum.elim A B j) / (1 + Sum.elim A B j)
  exact (e.tprod_eq f).trans (Multipliable.tprod_sum (f := f)
    ((finite_total_mass ha).mpr hs) ((finite_total_mass hb).mpr hs'))

theorem marked_multipliable (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (t v : ℂ) : Multipliable (fun j => 1 + v * Z (A j) t) := by
  have hz : Summable (fun j => Z (A j) t) := by
    apply (hs.mul_left ‖t‖).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [small_on_compact hs ‖t‖] with j hj
    exact norm_Z (ha j) (hj t le_rfl)
  exact multipliable_one_add_of_summable (hz.mul_left v).norm

theorem markedLimit_joined {B : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (hb : ∀ j, 0 ≤ B j) (hs' : Summable (fun j => B j ^ 2)) (e : ℕ ≃ ℕ ⊕ ℕ) (t v : ℂ) :
    markedLimit (joined A B e) t v = markedLimit A t v * markedLimit B t v := by
  let f := fun j : ℕ ⊕ ℕ => 1 + v * Z (Sum.elim A B j) t
  exact (e.tprod_eq f).trans (Multipliable.tprod_sum (f := f)
    (marked_multipliable ha hs t v) (marked_multipliable hb hs' t v))

end YoungAnalytic
end
end Part19

/-! ## 20. Grouping the tuple expansion by reduced partition -/

section Part20
/-!
# Grouping the analytic coefficients into partitions

Each composition of excess k and depth d has one weakly decreasing
rearrangement. Its orbit is a finite set, so repeated parts introduce
no extra multiplicity. The empty composition is included.
-/
noncomputable section
namespace YoungAnalytic

variable {d k : ℕ}

def excessCompositions (k d : ℕ) : Finset (Fin d → ℕ) :=
  ((Finset.univ : Finset (Fin d → Fin (k+1))).image (fun a i => (a i).val)).filter
    (fun a => (∀ i, 1 ≤ a i) ∧ ∑ i, a i = k)

theorem mem_excessCompositions {a : Fin d → ℕ} :
    a ∈ excessCompositions k d ↔ (∀ i, 1 ≤ a i) ∧ ∑ i, a i = k := by
  rw [excessCompositions, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Finset.mem_image.mpr
  have ha (i : Fin d) : a i ≤ k :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.2.le
  exact ⟨fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩, Finset.mem_univ _, rfl⟩

def tupleComposition (k d : ℕ) :
    {a : Fin d → ℕ // tupleExcess a = k} ≃ ↥(excessCompositions k d) where
  toFun a := ⟨fun i => a.val i + 1, mem_excessCompositions.mpr
    ⟨fun _ => Nat.succ_pos _, a.property⟩⟩
  invFun b := ⟨fun i => b.val i - 1, by
    obtain ⟨hp,hk⟩ := mem_excessCompositions.mp b.property
    exact (Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hp i))).trans hk⟩
  left_inv _ := by ext; simp
  right_inv b := by
    exact Subtype.ext (funext fun i => Nat.sub_add_cancel
      ((mem_excessCompositions.mp b.property).1 i))

theorem depthCoeff_compositions (k d : ℕ) :
    depthCoeff k d = ∑ a ∈ excessCompositions k d, blockFactor a * harmonicBlock a 1 := by
  rw [depthCoeff, ← Finset.sum_coe_sort,
    ← tsum_fintype (L := SummationFilter.unconditional ↥(excessCompositions k d)),
    ← (tupleComposition k d).tsum_eq]
  apply tsum_congr
  intro a
  change depthTerm a.val = blockFactor (fun i => a.val i + 1) * harmonicBlock (fun i => a.val i + 1) 1
  rw [depthTerm, blockFactor, div_eq_mul_inv, mul_comm]

/-- Partitions of k of exactly d positive parts, in weakly decreasing order. -/
def excessPartitions (k d : ℕ) : Finset (Fin d → ℕ) := by
  classical
  exact (excessCompositions k d).filter Antitone

theorem mem_excessPartitions {a : Fin d → ℕ} :
    a ∈ excessPartitions k d ↔ ((∀ i, 1 ≤ a i) ∧ ∑ i, a i = k) ∧ Antitone a := by
  rw [excessPartitions, Finset.mem_filter, mem_excessCompositions]

private theorem perm_composition {a : Fin d → ℕ} (ha : a ∈ excessCompositions k d)
    (p : Equiv.Perm (Fin d)) : a ∘ p ∈ excessCompositions k d := by
  obtain ⟨hp,hk⟩ := mem_excessCompositions.mp ha
  exact mem_excessCompositions.mpr ⟨fun i => hp (p i), (Equiv.sum_comp p a).trans hk⟩

def excessShape (a : Fin d → ℕ) : Fin d → ℕ := a ∘ Tuple.sortDesc a

theorem excessShape_mem (a : Fin d → ℕ) (ha : a ∈ excessCompositions k d) :
    excessShape a ∈ excessPartitions k d :=
  mem_excessPartitions.mpr ⟨mem_excessCompositions.mp
    (perm_composition ha (Tuple.sortDesc a)), Tuple.antitone_sortDesc a⟩

theorem shape_fiber {nu : Fin d → ℕ} (hnu : nu ∈ excessPartitions k d) :
    (excessCompositions k d).filter (fun a => excessShape a = nu) = blockOrbit nu := by
  ext a
  rw [Finset.mem_filter, blockOrbit, Finset.mem_image]
  obtain ⟨hu,hv⟩ := mem_excessPartitions.mp hnu
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨(Tuple.sortDesc a).symm, Finset.mem_univ _, by
      ext i
      simp [excessShape]⟩
  · rintro ⟨p, _, rfl⟩
    refine ⟨perm_composition (mem_excessCompositions.mpr hu) p, ?_⟩
    exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc.trans
      (Tuple.unique_antitone (τ := Equiv.refl _) (Tuple.antitone_sortDesc nu) hv)

theorem depthCoeff_partitions (k d : ℕ) :
    depthCoeff k d = ∑ nu ∈ excessPartitions k d, harmonicFamily nu := by
  rw [depthCoeff_compositions, ← Finset.sum_fiberwise_of_maps_to
    (excessShape_mem (d := d) (k := k))]
  apply Finset.sum_congr rfl
  intro nu hnu
  rw [shape_fiber hnu, harmonicFamily, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp ha
  have h : blockFactor (nu ∘ p) = blockFactor nu :=
    congrArg Inv.inv (Equiv.prod_comp p (fun i => (Nat.factorial (nu i + 1) : ℝ)))
  rw [h]

open Filter
open scoped Topology

theorem depthCoeff_partition_limit (k d : ℕ) :
    Tendsto (fun n => ∑ nu ∈ excessPartitions k d, harmonicFamilyCut nu n)
      atTop (𝓝 (depthCoeff k d)) := by
  rw [depthCoeff_partitions]
  apply tendsto_finsetSum
  intro nu hnu
  exact harmonicFamily_limit nu (mem_excessPartitions.mp hnu).1.1

private def ascendingOne : ℕ ≃ Ascending 1 where
  toFun n := ⟨fun _ => n, by
    intro i j hij
    exact (hij.ne (Subsingleton.elim i j)).elim⟩
  invFun j := j.val 0
  left_inv _ := rfl
  right_inv j := Subtype.ext (funext fun i => congrArg j.val (Subsingleton.elim 0 i))

theorem hook_constants (k : ℕ) :
    depthCoeff (k+1) 1 = (Nat.factorial (k+2) : ℝ)⁻¹ *
      ∑' j : ℕ, 1 / (((j : ℝ)+1)^(k+1) * ((j:ℝ)+1+1)) := by
  have he : excessCompositions (k+1) 1 = {fun _ => k+1} := by
    ext a
    rw [mem_excessCompositions, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h
      exact funext fun i => (congrArg a (Subsingleton.elim i 0)).trans h.2
    · rintro rfl
      exact ⟨fun _ => Nat.succ_pos _, rfl⟩
  rw [depthCoeff_compositions, he, Finset.sum_singleton, blockFactor, Fin.prod_univ_one,
    harmonicBlock, ← ascendingOne.tsum_eq]
  simp only [harmonicBlockTerm, Fin.prod_univ_one, ascendingOne, Equiv.coe_fn_mk]

/-- The harmonic monomial quasisymmetric function approaches the multiple zeta value. -/
theorem harmonic_quasisymmetric_limit (a : Fin d → ℕ) (ha : ∀ i, 2 ≤ a i) :
    Tendsto (fun n => ∑' j : Ascending d,
      if ∀ i, j.val i < n then zetaTerm a j else 0) atTop (𝓝 (multiZeta a)) := by
  refine tendsto_tsum_of_dominated_convergence
    (f := fun n (j : Ascending d) => if ∀ i, j.val i < n then zetaTerm a j else 0)
    (multiZeta_summable a ha) ?_ ?_
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr (fun i => eventually_gt_atTop (j.val i))] with n hn
    exact (ite_eq_left hn).symm
  · filter_upwards with n j
    have hz : 0 ≤ zetaTerm a j := Finset.prod_nonneg (fun _ _ => by positivity)
    split
    · exact (Real.norm_of_nonneg hz).le
    · rw [norm_zero]; exact hz

end YoungAnalytic
end
end Part20

/-! ## 21. Reduction to ordinary zeta values -/

section Part21
/-!
# Reduction to ordinary zeta values

For h+k ≥ 2, S(h,k) is the sum over positive integers j of
1 / (j^h (j+1)^k). Subtraction of adjacent lower-degree terms reduces
the denominator, with a telescoping base case avoiding the divergent ζ(1).
-/
noncomputable section
open Filter Topology Finset
namespace YoungAnalytic

/-- The Dirichlet series for ζ(h), used only at integral h ≥ 2. -/
def zetaOrd (h : ℕ) : ℝ := ∑' j : ℕ, 1 / ((j:ℝ)+1)^h

def zetaRing : Subalgebra ℚ ℂ :=
  Algebra.adjoin ℚ (Set.range (fun j : ℕ => (zetaOrd (j+2) : ℂ)))

theorem zetaOrd_mem {h : ℕ} (hh : 2 ≤ h) : (zetaOrd h : ℂ) ∈ zetaRing :=
  Algebra.subset_adjoin ⟨h-2, by dsimp; rw [Nat.sub_add_cancel hh]⟩

theorem zetaOrd_hasSum {h : ℕ} (hh : 2 ≤ h) :
    HasSum (fun j : ℕ => 1 / ((j:ℝ)+1)^h) (zetaOrd h) := by
  apply Summable.hasSum
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2
    (Real.summable_one_div_nat_pow.mpr hh)

theorem shifted_summable {h k : ℕ} (hh : 2 ≤ h+k) :
    Summable (shiftedTerm h k) := by
  apply Summable.of_nonneg_of_le _ _ (zetaOrd_hasSum hh).summable
  · intro j
    unfold shiftedTerm
    positivity
  intro j
  unfold shiftedTerm
  rw [pow_add]
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
      (by positivity))

def shiftedSum (h k : ℕ) : ℝ := ∑' j, shiftedTerm h k j

theorem shiftedSum_right (h : ℕ) : shiftedSum h 0 = zetaOrd h := by
  simp [shiftedSum, shiftedTerm, zetaOrd]

theorem shiftedSum_left {k : ℕ} (hk : 2 ≤ k) : shiftedSum 0 k = zetaOrd k - 1 := by
  have ht := (hasSum_nat_add_iff' 1).2 (zetaOrd_hasSum hk)
  simp only [sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at ht
  rw [shiftedSum, ← ht.tsum_eq]
  apply tsum_congr
  intro j
  simp only [shiftedTerm, pow_zero, one_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem shiftedSum_one : shiftedSum 1 1 = 1 := by
  have he (j : ℕ) : shiftedTerm 1 1 j = 1 / ((j:ℝ)+1) - 1 / ((↑(j+1):ℝ)+1) := by
    unfold shiftedTerm
    push_cast
    ring_nf
    field_simp
    ring
  unfold shiftedSum
  apply HasSum.tsum_eq
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by unfold shiftedTerm; positivity)]
  simp_rw [he, sum_range_sub' (fun i => 1 / ((i:ℝ)+1))]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

theorem shiftedSum_step {h k : ℕ} (hh : 1 ≤ h+k) :
    shiftedSum (h+1) (k+1) = shiftedSum (h+1) k - shiftedSum h (k+1) := by
  have hs := (shifted_summable (h := h+1) (k := k) (by omega)).hasSum.sub
    (shifted_summable (h := h) (k := k+1) (by omega)).hasSum
  apply HasSum.tsum_eq
  apply hs.congr_fun
  intro j
  unfold shiftedTerm
  rw [pow_succ, pow_succ]
  field_simp
  ring

theorem shiftedSum_mem {h k : ℕ} (hh : 2 ≤ h+k) :
    (shiftedSum h k : ℂ) ∈ zetaRing := by
  induction h using Nat.strong_induction_on generalizing k with
  | ind h ih =>
    induction k using Nat.strong_induction_on with
    | ind k ik =>
      cases h with
      | zero =>
        rw [shiftedSum_left (by omega), Complex.ofReal_sub, Complex.ofReal_one]
        exact zetaRing.sub_mem (zetaOrd_mem (by omega)) zetaRing.one_mem
      | succ h =>
        cases k with
        | zero =>
          rw [shiftedSum_right]
          exact zetaOrd_mem (by omega)
        | succ k =>
          by_cases h0 : h+k = 0
          · obtain rfl : h = 0 := by omega
            obtain rfl : k = 0 := by omega
            rw [shiftedSum_one, Complex.ofReal_one]
            exact zetaRing.one_mem
          rw [shiftedSum_step (by omega), Complex.ofReal_sub]
          exact zetaRing.sub_mem (ik k (by omega) (by omega)) (ih h (by omega) (by omega))

theorem Q_mem_zetaRing {k : ℕ} (hk : 0 < k) (h : ℕ) : Q harm k h ∈ zetaRing := by
  by_cases hh : h < k
  · rw [Q_vanish harm_nonneg harm_sq hk hh]
    exact zetaRing.zero_mem
  rw [Q_harmonic hk]
  exact zetaRing.mul_mem (zetaRing.algebraMap_mem (tupleFactor k h))
    (shiftedSum_mem (h := h) (k := k) (by omega))

theorem tupleFactor_one {h : ℕ} (hh : 0 < h) :
    tupleFactor 1 h = ((h + 1).factorial : ℚ)⁻¹ := by
  have he : (finAntidiagonal 1 h).filter (fun v => ∀ i, 0 < v i) =
      {fun _ => h} := by
    ext v
    simp only [mem_filter, mem_finAntidiagonal, Fin.sum_univ_one, mem_singleton]
    constructor
    · intro hv
      funext i
      rw [Fin.eq_zero i]
      exact hv.1
    · rintro rfl
      exact ⟨rfl, fun _ => hh⟩
  rw [tupleFactor, he]
  simp

theorem tupleFactor_two_two : tupleFactor 2 2 = 1/4 := by
  have he : (finAntidiagonal 2 (2 : ℕ)).filter (fun v => ∀ i, 0 < v i) =
      {fun _ => 1} := by
    ext v
    simp only [mem_filter, mem_finAntidiagonal, Fin.sum_univ_two, mem_singleton,
      Fin.forall_fin_two, funext_iff]
    omega
  rw [tupleFactor, he]
  norm_num [Fin.prod_univ_two, Nat.factorial]

theorem Q11 : Q harm 1 1 = 1 / 2 := by
  have hb : tupleFactor 1 1 = 1/2 := by
    rw [tupleFactor_one (by decide)]
    norm_num [Nat.factorial]
  rw [Q_harmonic (by decide : 0 < 1), hb]
  change ((1/2:ℚ):ℂ) * (shiftedSum 1 1 : ℂ) = _
  rw [shiftedSum_one]
  norm_num

theorem Q12 : Q harm 1 2 = ((zetaOrd 2 : ℂ) - 1) / 6 := by
  have hb : tupleFactor 1 2 = 1/6 := by
    rw [tupleFactor_one (by decide)]
    norm_num [Nat.factorial]
  rw [Q_harmonic (by decide : 0 < 1), hb]
  change ((1/6:ℚ):ℂ) * (shiftedSum (1+1) (0+1) : ℂ) = _
  rw [shiftedSum_step (by decide), shiftedSum_right, shiftedSum_one]
  push_cast
  ring

theorem Q22 : Q harm 2 2 = (2 * (zetaOrd 2 : ℂ) - 3) / 4 := by
  have hb := tupleFactor_two_two
  rw [Q_harmonic (by decide : 0 < 2), hb]
  change ((1/4:ℚ):ℂ) * (shiftedSum (1+1) (1+1) : ℂ) = _
  rw [shiftedSum_step (by decide),
    shiftedSum_step (h := 1) (k := 0) (by decide),
    shiftedSum_step (h := 0) (k := 1) (by decide),
    shiftedSum_right, shiftedSum_left (by decide), shiftedSum_one]
  push_cast
  ring

end YoungAnalytic
end
end Part21

/-! ## 22. Explicit constants and the algebra generated by ordinary zeta values -/

section Part22
/-!
# The algebra generated by ordinary zeta values and the first three rows

Here Crd A k d denotes the constant with row number r = k + 1 and depth d.
-/
noncomputable section
open Finset
namespace YoungAnalytic

theorem Crd_mem_zetaRing (k d : ℕ) : Crd harm k d ∈ zetaRing := by
  induction d using Nat.strong_induction_on generalizing k with
  | ind d ih =>
    cases d with
    | zero =>
      rw [Crd_initial]
      split
      · exact zetaRing.one_mem
      · exact zetaRing.zero_mem
    | succ d =>
      have hr : (((d+1 : ℕ) : ℂ))⁻¹ ∈ zetaRing := by
        have ht := zetaRing.algebraMap_mem (((d+1 : ℕ) : ℚ)⁻¹)
        simpa using ht
      rw [← inv_mul_cancel_left₀ (show ((d+1 : ℕ) : ℂ) ≠ 0 by positivity)
        (Crd harm k (d+1)), Crd_newton harm_nonneg harm_sq]
      apply zetaRing.mul_mem hr
      apply zetaRing.sum_mem
      intro i _
      apply zetaRing.mul_mem (zetaRing.pow_mem (zetaRing.neg_mem zetaRing.one_mem) i)
      apply zetaRing.sum_mem
      intro h _
      exact zetaRing.mul_mem (Q_mem_zetaRing (Nat.succ_pos i) h) (ih (d-i) (by omega) (k-h))

theorem C_mem_zetaRing (k : ℕ) : (C harm k : ℂ) ∈ zetaRing := by
  rw [depth_row harm_nonneg harm_sq]
  exact zetaRing.sum_mem fun d _ => Crd_mem_zetaRing k d

section General
variable {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
include ha hs

theorem C_first : C A 0 = 1 := by
  apply Complex.ofReal_injective
  rw [depth_row ha hs]
  simp [Crd_initial]

theorem Crd_depth_one (k : ℕ) : Crd A k 1 = Q A 1 k := by
  have he := funext (infinite_newton ha hs 0)
  have hz : E A 0 = fun _ => 1 := by funext t; simp [E, markedLimit]
  simp only [zero_add, Nat.cast_one, one_mul, sum_range_one, pow_zero,
    Nat.sub_zero, hz, mul_one] at he
  change E A 1 = power A 1 at he
  rw [Crd, he, Q]

theorem Crd_depth_two : Crd A 2 2 = (Q A 1 1 ^ 2 - Q A 2 2) / 2 := by
  have he := Crd_newton ha hs 2 1
  have h1 : Ico 1 3 = ({1,2} : Finset ℕ) := by ext; simp; omega
  have h2 : Ico 2 3 = ({2} : Finset ℕ) := by ext; simp
  have hz := Crd_vanish ha hs (show 0 < 1 by decide)
  norm_num [sum_range_succ, h1, h2, hz, Crd_depth_one ha hs, Crd_initial,
    Q_vanish ha hs (show 0 < 1 by decide) (show 0 < 1 by decide)] at he
  linear_combination he / 2

theorem C_second_Q : (C A 1 : ℂ) = Q A 1 1 := by
  rw [depth_row ha hs]
  simp [sum_range_succ, Crd_initial, Crd_depth_one ha hs]

theorem C_third_Q : (C A 2 : ℂ) = Q A 1 2 + (Q A 1 1 ^ 2 - Q A 2 2) / 2 := by
  rw [depth_row ha hs]
  simp [sum_range_succ, Crd_initial, Crd_depth_one ha hs, Crd_depth_two ha hs]

theorem C_second_general :
    C A 1 = 1/2 * (∑' j, A j ^ 2 / (1 + A j)) := by
  apply Complex.ofReal_injective
  rw [C_second_Q ha hs, Q_explicit ha hs (show 0 < 1 by decide),
    tupleFactor_one (by decide)]
  norm_num [Nat.factorial, one_div]

theorem C31_general :
    Crd A 2 1 = ((1/6 * (∑' j, A j ^ 3 / (1 + A j)) : ℝ) : ℂ) := by
  rw [Crd_depth_one ha hs, Q_explicit ha hs (show 0 < 1 by decide),
    tupleFactor_one (by decide)]
  norm_num [Nat.factorial]

theorem C32_general :
    Crd A 2 2 = ((1/8 * ((∑' j, A j ^ 2 / (1 + A j)) ^ 2 -
      ∑' j, A j ^ 4 / (1 + A j) ^ 2) : ℝ) : ℂ) := by
  rw [Crd_depth_two ha hs, ← C_second_Q ha hs, C_second_general ha hs,
    Q_explicit ha hs (show 0 < 2 by decide), tupleFactor_two_two]
  push_cast
  ring

theorem C_third_general :
    C A 2 = 1/6 * (∑' j, A j ^ 3 / (1 + A j)) +
      1/8 * ((∑' j, A j ^ 2 / (1 + A j)) ^ 2 - ∑' j, A j ^ 4 / (1 + A j) ^ 2) := by
  apply Complex.ofReal_injective
  rw [depth_row ha hs]
  simp [sum_range_succ, Crd_initial, C31_general ha hs, C32_general ha hs]

end General

theorem C_second : C harm 1 = 1 / 2 := by
  apply Complex.ofReal_injective
  rw [C_second_Q harm_nonneg harm_sq, Q11]
  norm_num

theorem C31 : Crd harm 2 1 = ((zetaOrd 2 : ℂ)-1)/6 :=
  (Crd_depth_one harm_nonneg harm_sq 2).trans Q12

theorem C32 : Crd harm 2 2 = 1 / 2 - (zetaOrd 2 : ℂ) / 4 := by
  rw [Crd_depth_two harm_nonneg harm_sq, Q11, Q22]
  ring

theorem C_third : C harm 2 = 1 / 3 - zetaOrd 2 / 12 := by
  apply Complex.ofReal_injective
  rw [C_third_Q harm_nonneg harm_sq, Q11, Q12, Q22]
  push_cast
  ring

/-- The hook contribution at excess k = r − 1. -/
theorem Crd_hook {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    {k : ℕ} (hk : 0 < k) :
    Crd A k 1 = ↑(1 / ((k+1).factorial : ℝ) * ∑' j, A j ^ (k+1) / (1 + A j)) := by
  rw [Crd_depth_one ha hs, Q_explicit ha hs (show 0 < 1 by decide), tupleFactor_one hk]
  simp only [pow_one, one_div, Rat.cast_inv, Rat.cast_natCast, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem Crd_hook_harmonic {k : ℕ} (hk : 0 < k) :
    Crd harm k 1 = ↑(1 / ((k+1).factorial : ℝ) *
      ∑' j : ℕ, 1 / (((j:ℝ)+1)^k * ((j:ℝ)+2))) := by
  rw [Crd_depth_one harm_nonneg harm_sq, Q_harmonic (show 0 < 1 by decide), tupleFactor_one hk]
  simp only [shiftedTerm, pow_one, one_div, Rat.cast_inv, Rat.cast_natCast, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

open scoped ComplexOrder

theorem coeff_Z_nonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : 0 ≤ coeff (Z a) k := by
  cases k with
  | zero => simp
  | succ k =>
    have he : coeff (Z a) (k+1) = (b a (k+1) : ℂ) := by simp [coeff_Z_succ, b]
    rw [he, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, b_nonneg ha (k+1), and_self]

theorem coeff_En_nonneg {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (n k d : ℕ) :
    0 ≤ coeff (En A n d) k := by
  induction n generalizing k d with
  | zero =>
    cases d with
    | zero => rw [En_zero, coeff_const]; split <;> simp
    | succ d => simp [En_empty, coeff_const]
  | succ n ih =>
    cases d with
    | zero => rw [En_zero, coeff_const]; split <;> simp
    | succ d =>
      rw [En_succ, coeff_add (g := fun t => Z (A n) t * En A n d t)
        (En_entire _ _ _) ((Z_entire _).mul (En_entire _ _ _)),
        coeff_mul (Z_entire _) (En_entire _ _ _)]
      exact add_nonneg (ih _ _) (sum_nonneg fun i _ =>
        mul_nonneg (coeff_Z_nonneg (ha _) _) (ih _ _))

/-- Each doubly graded coefficient is real and nonnegative. -/
theorem Crd_nonneg {A : ℕ → ℝ} (ha : ∀ j, 0 ≤ A j) (hs : Summable (fun j => A j ^ 2))
    (k d : ℕ) : 0 ≤ Crd A k d :=
  ge_of_tendsto (En_limit ha hs d k) (Filter.Eventually.of_forall fun n =>
    coeff_En_nonneg ha n k d)
end YoungAnalytic
end
end Part22

/-! ## 23. The reduced partition of a general square-summable alphabet -/

section Part23
/-!
# §7. Partition families for arbitrary nonnegative square-summable alphabets

All factorials are included in the local coefficient b. We first show
absolute convergence of the joint expansion in indices and exponents
by evaluating at the positive radius ‖t‖. This permits coefficient
extraction and grouping without assuming the existence of a family limit.
-/

noncomputable section
namespace YoungAnalytic
open Filter
open scoped Topology

variable {d k : ℕ} {A : ℕ → ℝ}

/-- Positive parts a and increasing indices j determine one contribution. -/
def alphabetTerm (A : ℕ → ℝ) (a : Fin d → ℕ) (j : Ascending d) : ℝ :=
  ∏ i, b (A (j.val i)) (a i)

def alphabetBlock (A : ℕ → ℝ) (a : Fin d → ℕ) : ℝ :=
  ∑' j, alphabetTerm A a j

def alphabetFamily (A : ℕ → ℝ) (nu : Fin d → ℕ) : ℝ :=
  ∑ a ∈ blockOrbit nu, alphabetBlock A a

theorem alphabetTerm_nonneg (ha : ∀ i, 0 ≤ A i) (a : Fin d → ℕ) (j : Ascending d) :
    0 ≤ alphabetTerm A a j :=
  Finset.prod_nonneg fun _ _ => b_nonneg (ha _) _

theorem alphabetFamily_nonneg (ha : ∀ i, 0 ≤ A i) (nu : Fin d → ℕ) :
    0 ≤ alphabetFamily A nu :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg (alphabetTerm_nonneg ha _)

private theorem alphabet_entry_sum (x : ℝ) (t : ℂ) :
    HasSum (fun n : ℕ => (b x (n+1) : ℂ) * t^(n+1)) (Z x t) := by
  have h := (hasSum_nat_add_iff' 1).mpr (taylor_entire (Z_entire x) t)
  simpa [coeff_Z_succ, b] using h

private theorem alphabet_product_sum (A : ℕ → ℝ) (j : Ascending d) (t : ℂ) :
    HasSum (fun a : Fin d → ℕ => (alphabetTerm A (fun i => a i+1) j : ℂ) * t^(tupleExcess a))
      (∏ i, Z (A (j.val i)) t) := by
  have h := complex_vector_hasSum _ _ (fun i => alphabet_entry_sum (A (j.val i)) t)
  simpa only [alphabetTerm, Complex.ofReal_prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, tupleExcess] using h

theorem alphabet_joint_summable (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (d : ℕ) (t : ℂ) :
    Summable (fun p : Ascending d × (Fin d → ℕ) =>
      (alphabetTerm A (fun i => p.2 i+1) p.1 : ℂ) * t^(tupleExcess p.2)) := by
  apply Summable.of_norm
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun j => (alphabet_product_sum A j t).summable.norm, ?_⟩
  apply Complex.summable_ofReal.mp
  have h := complex_vector_hasSum _ _ (fun _ : Fin d => (summable_Z_harm ha hs (‖t‖:ℂ)).hasSum)
  apply (h.summable.subtype StrictMono).congr
  intro j
  change (∏ i, Z (A (j.val i)) (‖t‖:ℂ)) = _
  rw [← (alphabet_product_sum A j (‖t‖:ℂ)).tsum_eq, Complex.ofReal_tsum]
  apply tsum_congr
  intro a
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (alphabetTerm_nonneg ha _ _),
    Complex.ofReal_mul, Complex.ofReal_pow]

private theorem alphabet_depth_series (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (d : ℕ) (t : ℂ) :
    HasSum (fun a : Fin d → ℕ => (alphabetBlock A (fun i => a i+1) : ℂ) * t^(tupleExcess a))
      (E A d t) := by
  have h := alphabet_joint_summable ha hs d t
  let F (j : Ascending d) (a : Fin d → ℕ) :=
    (alphabetTerm A (fun i => a i+1) j : ℂ) * t^(tupleExcess a)
  have he : E A d t = ∑' a, ∑' j, F j a := by
    unfold E markedLimit
    rw [coeff_depthProduct ha hs, Summable.tsum_comm (f := F) h]
    exact tsum_congr (fun j => (alphabet_product_sum A j t).tsum_eq.symm)
  rw [he]
  apply h.prod_symm.prod.hasSum.congr_fun
  intro a
  rw [alphabetBlock, Complex.ofReal_tsum, ← tsum_mul_right]
  rfl

theorem Crd_compositions (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (k d : ℕ) :
    Crd A k d = ((∑ a ∈ excessCompositions k d, alphabetBlock A a : ℝ) : ℂ) := by
  apply coeff_of_powerExpansion (a := fun n =>
    ((∑ a ∈ excessCompositions n d, alphabetBlock A a : ℝ) : ℂ)) _ k
  intro t
  apply ((alphabet_depth_series ha hs d t).tsum_fiberwise tupleExcess).congr_fun
  intro n
  rw [← Finset.sum_coe_sort, ← tsum_fintype (L := SummationFilter.unconditional
    ↥(excessCompositions n d)), ← (tupleComposition n d).tsum_eq, Complex.ofReal_tsum,
    ← tsum_mul_right]
  apply tsum_congr
  intro a
  conv_lhs => rhs; rw [← a.property]
  rfl

theorem Crd_partitions (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (k d : ℕ) :
    Crd A k d = ((∑ nu ∈ excessPartitions k d, alphabetFamily A nu : ℝ) : ℂ) := by
  rw [Crd_compositions ha hs, ← Finset.sum_fiberwise_of_maps_to
    (excessShape_mem (d := d) (k := k))]
  apply congrArg Complex.ofReal
  apply Finset.sum_congr rfl
  intro nu hnu
  rw [shape_fiber hnu, alphabetFamily]

/-- Equation CrA_depth_sum. Each partition appears with its own length. -/
theorem CrA_depth_sum (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (k : ℕ) :
    C A k = ∑ d ∈ Finset.range (k+1), ∑ nu ∈ excessPartitions k d, alphabetFamily A nu := by
  apply Complex.ofReal_injective
  rw [depth_row ha hs, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun d _ => Crd_partitions ha hs k d

/-- The first n entries, extended by zeros on the infinite index set. -/
def alphabetPrefix (A : ℕ → ℝ) (n j : ℕ) : ℝ := if j < n then A j else 0

theorem alphabetPrefix_nonneg (ha : ∀ j, 0 ≤ A j) (n j : ℕ) : 0 ≤ alphabetPrefix A n j := by
  unfold alphabetPrefix
  split
  · exact ha j
  · exact le_rfl

theorem alphabetPrefix_sq (A : ℕ → ℝ) (n : ℕ) :
    Summable (fun j => alphabetPrefix A n j ^ 2) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro j hj
  simp [alphabetPrefix, Finset.mem_range.mpr.mt hj]

theorem alphabetPrefix_E (A : ℕ → ℝ) (n d : ℕ) : E (alphabetPrefix A n) d = En A n d := by
  funext t
  have h : markedLimit (alphabetPrefix A n) t = marked A n t := by
    funext v
    rw [markedLimit, marked, tprod_eq_prod (s := Finset.range n)]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [alphabetPrefix, ite_eq_left (Finset.mem_range.mp hj)]
    · intro j hj
      simp [alphabetPrefix, Finset.mem_range.mpr.mt hj, Z, phi]
  rw [E, En, h]

theorem prefix_Crd_partitions (ha : ∀ i, 0 ≤ A i) (n k d : ℕ) :
    coeff (En A n d) k = ((∑ nu ∈ excessPartitions k d,
      alphabetFamily (alphabetPrefix A n) nu : ℝ) : ℂ) := by
  rw [← alphabetPrefix_E]
  exact Crd_partitions (alphabetPrefix_nonneg ha n) (alphabetPrefix_sq A n) k d

theorem alphabetTerm_summable (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (a : Fin d → ℕ) (hp : ∀ i, 1 ≤ a i) : Summable (alphabetTerm A a) := by
  apply Complex.summable_ofReal.mp
  apply ((alphabet_joint_summable ha hs d 1).prod_symm.prod_factor (fun i => a i - 1)).congr
  intro j
  simp only [Prod.swap, Nat.sub_add_cancel (hp _), one_pow, mul_one]

private theorem alphabetTerm_prefix_le (ha : ∀ i, 0 ≤ A i) (a : Fin d → ℕ)
    (hp : ∀ i, 1 ≤ a i) (j : Ascending d) {n m : ℕ} (h : n ≤ m) :
    alphabetTerm (alphabetPrefix A n) a j ≤ alphabetTerm (alphabetPrefix A m) a j := by
  apply Finset.prod_le_prod₀ (fun _ _ => b_nonneg (alphabetPrefix_nonneg ha n _) _)
  intro i _
  by_cases hj : j.val i < n
  · rw [alphabetPrefix, ite_eq_left hj, alphabetPrefix, ite_eq_left (hj.trans_le h)]
  rw [alphabetPrefix, ite_eq_right hj]
  have hz : b 0 (a i) = 0 := by simp [b, show a i ≠ 0 from Nat.ne_of_gt (hp i)]
  rw [hz]
  exact b_nonneg (alphabetPrefix_nonneg ha m _) _

theorem alphabetFamily_mono (ha : ∀ i, 0 ≤ A i) (nu : Fin d → ℕ) (hp : ∀ i, 1 ≤ nu i) :
    Monotone (fun n => alphabetFamily (alphabetPrefix A n) nu) := by
  intro n m h
  apply Finset.sum_le_sum
  intro a hmem
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
  have he : ∀ i, 1 ≤ (nu ∘ p) i := fun i => hp (p i)
  have hh (l : ℕ) := alphabetTerm_summable (alphabetPrefix_nonneg ha l)
    (alphabetPrefix_sq A l) (nu ∘ p) he
  exact (hh n).tsum_le_tsum (fun j => alphabetTerm_prefix_le ha _ he j h) (hh m)

theorem alphabetBlock_limit (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (a : Fin d → ℕ) (hp : ∀ i, 1 ≤ a i) :
    Tendsto (fun n => alphabetBlock (alphabetPrefix A n) a) atTop (𝓝 (alphabetBlock A a)) := by
  have he (j : Ascending d) (n : ℕ) (h : ∀ i, j.val i < n) :
      alphabetTerm (alphabetPrefix A n) a j = alphabetTerm A a j := by
    apply Finset.prod_congr rfl
    intro i _
    rw [alphabetPrefix, ite_eq_left (h i)]
  apply tendsto_tsum_of_dominated_convergence
    (f := fun n => alphabetTerm (alphabetPrefix A n) a) (alphabetTerm_summable ha hs a hp)
  · intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_all.mpr (fun i => eventually_gt_atTop (j.val i))] with n hn
    exact (he j n hn).symm
  · filter_upwards with n j
    rw [Real.norm_of_nonneg (alphabetTerm_nonneg (alphabetPrefix_nonneg ha n) _ _)]
    obtain ⟨m, hnm, hm⟩ := ((eventually_ge_atTop n).and
      (eventually_all.mpr (fun i => eventually_gt_atTop (j.val i)))).exists
    exact (alphabetTerm_prefix_le ha a hp j hnm).trans (he j m hm).le

/-- Equation CnuA, including the empty partition and arbitrary repetitions. -/
theorem CnuA (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    (nu : Fin d → ℕ) (hp : ∀ i, 1 ≤ nu i) :
    Tendsto (fun n => alphabetFamily (alphabetPrefix A n) nu) atTop
      (𝓝 (alphabetFamily A nu)) := by
  apply tendsto_finsetSum
  intro a hmem
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
  exact alphabetBlock_limit ha hs _ (fun i => hp (p i))

theorem alphabetFamily_le_C (ha : ∀ i, 0 ≤ A i) (hs : Summable (fun i => A i ^ 2))
    {nu : Fin d → ℕ} (hnu : nu ∈ excessPartitions k d) :
    alphabetFamily A nu ≤ C A k := by
  obtain ⟨⟨hp,hk⟩,_⟩ := mem_excessPartitions.mp hnu
  have hd : d ≤ k := by
    simpa [hk] using Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin d => 1) (g := nu) (fun i _ => hp i)
  rw [CrA_depth_sum ha hs]
  refine (Finset.single_le_sum (f := alphabetFamily A)
    (fun _ _ => alphabetFamily_nonneg ha _) hnu).trans ?_
  exact Finset.single_le_sum (f := fun l =>
    ∑ a ∈ excessPartitions k l, alphabetFamily A a)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => alphabetFamily_nonneg ha _))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))

theorem alphabetPrefix_C (A : ℕ → ℝ) (n k : ℕ) : C (alphabetPrefix A n) k = Cn A n k := by
  have h : limitProduct (alphabetPrefix A n) = finiteProduct A n := by
    funext t
    rw [limitProduct, finiteProduct, tprod_eq_prod (s := Finset.range n)]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [alphabetPrefix, ite_eq_left (Finset.mem_range.mp hj)]
    · intro j hj
      simp [alphabetPrefix, Finset.mem_range.mpr.mt hj, Z, phi]
  rw [C, Cn, h]

theorem CnuA_bounds (ha : ∀ i, 0 ≤ A i) {nu : Fin d → ℕ}
    (hnu : nu ∈ excessPartitions k d) (n : ℕ) :
    0 ≤ alphabetFamily (alphabetPrefix A n) nu ∧
    alphabetFamily (alphabetPrefix A n) nu ≤ alphabetFamily (alphabetPrefix A (n+1)) nu ∧
    alphabetFamily (alphabetPrefix A (n+1)) nu ≤ Cn A (n+1) k := by
  rw [← alphabetPrefix_C]
  exact ⟨alphabetFamily_nonneg (alphabetPrefix_nonneg ha n) _,
    alphabetFamily_mono ha nu (mem_excessPartitions.mp hnu).1.1 (Nat.le_succ _),
    alphabetFamily_le_C (alphabetPrefix_nonneg ha _) (alphabetPrefix_sq A _) hnu⟩

private theorem b_harmonic_entry (j m : ℕ) (hm : 1 ≤ m) :
    b (harm j) m = (Nat.factorial (m+1) : ℝ)⁻¹ *
      (1 / (((j : ℝ)+1)^m * ((j:ℝ)+1+1))) := by
  rw [b, ite_eq_right (Nat.ne_of_gt hm), harm, inv_pow, pow_succ]
  field_simp

theorem alphabetBlock_harmonic (a : Fin d → ℕ) (hp : ∀ i, 1 ≤ a i) :
    alphabetBlock harm a = blockFactor a * harmonicBlock a 1 := by
  rw [alphabetBlock, harmonicBlock, ← tsum_mul_left]
  apply tsum_congr
  intro j
  rw [alphabetTerm, blockFactor, harmonicBlockTerm, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => b_harmonic_entry _ _ (hp i))

/-- The general partition family specializes to the one used in the Abel expansion. -/
theorem alphabetFamily_harmonic (nu : Fin d → ℕ) (hp : ∀ i, 1 ≤ nu i) :
    alphabetFamily harm nu = harmonicFamily nu := by
  rw [alphabetFamily, harmonicFamily, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a hmem
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hmem
  have h : blockFactor (nu ∘ p) = blockFactor nu :=
    congrArg Inv.inv (Equiv.prod_comp p (fun i => (Nat.factorial (nu i + 1) : ℝ)))
  rw [alphabetBlock_harmonic (nu ∘ p) (fun i => hp (p i)), h]

end YoungAnalytic
end
end Part23

/-! ## 24. The two classical normalizations for the prime alphabet -/

section Part24
/-!
# Two equivalent classical Mertens limits

The prime diagonal masses in PrimeMass are unconditional. Here the
absolutely convergent series for B₁ is compared with the conventional
limit of the prime reciprocal sum. We prove equivalence with Mertens'
product asymptotic, without assuming either assertion elsewhere.
-/

open Filter Finset Topology Asymptotics
noncomputable section
namespace YoungAnalytic

/-- The primes p ≤ x, with a real cutoff x. -/
def primesThrough (x : ℝ) : Finset Nat.Primes :=
  (range (⌊x⌋₊ + 1)).preimage (fun p : Nat.Primes => p.val) (by
    intro a _ b _ h
    exact Subtype.ext h)

theorem mem_primesThrough {x : ℝ} (hx : 0 ≤ x) (p : Nat.Primes) :
    p ∈ primesThrough x ↔ (p.val : ℝ) ≤ x := by
  erw [primesThrough, mem_preimage, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hx]

theorem tendsto_primesThrough : Tendsto primesThrough atTop atTop := by
  rw [tendsto_atTop]
  intro s
  change ∀ᶠ x : ℝ in atTop, ∀ p ∈ s, p ∈ primesThrough x
  rw [eventually_all_finset]
  intro p _
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (p.val : ℝ)] with x hx hp
  exact (mem_primesThrough hx p).mpr hp

theorem mertens_series_limit :
    Tendsto (fun x => ∑ p ∈ primesThrough x, mertensTerm p)
      atTop (𝓝 (meisselMertens - Real.eulerMascheroniConstant)) := by
  rw [meisselMertens, add_sub_cancel_left]
  exact mertensTerm_summable.hasSum.comp tendsto_primesThrough

def mertensProduct (x : ℝ) := ∏ p ∈ primesThrough x, (1 - primeRecip p)
def primeHarmonic (x : ℝ) := ∑ p ∈ primesThrough x, primeRecip p

theorem mertens_factor_pos (p : Nat.Primes) : 0 < 1 - primeRecip p := by
  linarith [(primeRecip_bounds p).2]

theorem mertens_product_pos (x : ℝ) : 0 < mertensProduct x :=
  prod_pos (fun p _ => mertens_factor_pos p)

theorem mertens_log_identity {x : ℝ} (hx : 1 < x) :
    Real.log (Real.log x * mertensProduct x) =
      (∑ p ∈ primesThrough x, mertensTerm p) - (primeHarmonic x - Real.log (Real.log x)) := by
  rw [Real.log_mul (Real.log_pos hx).ne' (mertens_product_pos x).ne', mertensProduct,
    Real.log_prod (fun p _ => (mertens_factor_pos p).ne'), primeHarmonic]
  simp only [mertensTerm, sum_add_distrib]
  ring

theorem mertens_limit_iff :
    Tendsto (fun x => primeHarmonic x - Real.log (Real.log x)) atTop (𝓝 meisselMertens) ↔
    Tendsto (fun x => Real.log x * mertensProduct x) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  constructor
  · intro h
    have ht := (mertens_series_limit.sub h).rexp
    rw [show meisselMertens - Real.eulerMascheroniConstant - meisselMertens =
      -Real.eulerMascheroniConstant by ring] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [← mertens_log_identity hx, Real.exp_log (mul_pos (Real.log_pos hx) (mertens_product_pos x))]
  · intro h
    have ht := mertens_series_limit.sub (h.log (Real.exp_pos _).ne')
    rw [Real.log_exp, sub_neg_eq_add, sub_add_cancel] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 1] with x hx
    rw [mertens_log_identity hx, sub_sub_cancel]

/-- The precise equivalence between the sum and product asymptotics. -/
theorem meisselMertens_iff_product :
    Tendsto (fun x => (∑ p ∈ primesThrough x, primeRecip p) - Real.log (Real.log x))
      atTop (𝓝 meisselMertens) ↔
    (fun x => ∏ p ∈ primesThrough x, (1 - primeRecip p)) ~[atTop]
      (fun x => Real.exp (-Real.eulerMascheroniConstant) / Real.log x) := by
  have hne : ∀ᶠ x : ℝ in atTop, Real.exp (-Real.eulerMascheroniConstant) / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (Real.exp_pos _).ne' (Real.log_pos hx).ne'
  change Tendsto (fun x => primeHarmonic x - Real.log (Real.log x)) atTop _ ↔
    mertensProduct ~[atTop] _
  rw [mertens_limit_iff, isEquivalent_iff_tendsto_one hne]
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  constructor
  · intro h
    have ht := h.div_const c
    rw [div_self hc] at ht
    apply ht.congr'
    filter_upwards with x
    rw [Pi.div_apply, div_div_eq_mul_div, mul_comm]
  · intro h
    have ht := h.mul_const c
    rw [one_mul] at ht
    apply ht.congr'
    filter_upwards with x
    rw [Pi.div_apply, div_div_eq_mul_div, div_mul_cancel₀ _ hc, mul_comm]

end YoungAnalytic
end
end Part24

/-! ## 25. Power sums through excess four -/

section Part25
/-! # Power sums for the fourth and fifth diagonals -/
noncomputable section
open Finset
namespace YoungAnalytic

/-- Convolution of the rational factors, obtained by specializing the letter to 1. -/
theorem tupleFactor_step (k h : ℕ) :
    tupleFactor (k+1) h = ∑ i ∈ range (h+1), tupleFactor 1 i * tupleFactor k (h-i) := by
  have hh := coeff_mul (f := fun t => Z 1 t ^ 1) (g := fun t => Z 1 t ^ k)
    ((Z_entire _).pow 1) ((Z_entire _).pow k) h
  simp only [← pow_add, add_comm 1 k, coeff_Z_pow, Complex.ofReal_one, one_pow] at hh
  apply Rat.cast_injective (α := ℂ)
  apply mul_right_cancel₀ (show (1:ℂ) / (1+1)^(k+1) ≠ 0 by positivity)
  rw [hh, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Rat.cast_mul, pow_one, pow_succ]
  ring

private theorem Q_singleSum {k : ℕ} (hk : 0 < k) (h : ℕ) :
    Q harm k h = (tupleFactor k h : ℂ) * (shiftedSum h k : ℂ) := Q_harmonic hk h

private theorem tf_one_zero : tupleFactor 1 0 = 0 := tupleFactor_vanish (by decide)

private theorem tf_two_three : tupleFactor 2 3 = 1/6 := by
  rw [tupleFactor_step 1 3]
  norm_num [sum_range_succ, tf_one_zero, tupleFactor_one, Nat.factorial]

private theorem tf_three_three : tupleFactor 3 3 = 1/8 := by
  rw [tupleFactor_step 2 3]
  norm_num [sum_range_succ, tf_one_zero, tupleFactor_one, tupleFactor_vanish,
    tupleFactor_two_two, Nat.factorial]

private theorem tf_two_four : tupleFactor 2 4 = 5/72 := by
  rw [tupleFactor_step 1 4]
  norm_num [sum_range_succ, tf_one_zero, tupleFactor_one, Nat.factorial]

private theorem tf_three_four : tupleFactor 3 4 = 1/8 := by
  rw [tupleFactor_step 2 4]
  norm_num [sum_range_succ, tf_one_zero, tupleFactor_one, tupleFactor_vanish,
    tupleFactor_two_two, tf_two_three, Nat.factorial]

private theorem tf_four_four : tupleFactor 4 4 = 1/16 := by
  rw [tupleFactor_step 3 4]
  norm_num [sum_range_succ, tf_one_zero, tupleFactor_one, tupleFactor_vanish,
    tf_three_three, Nat.factorial]

theorem Q13 : Q harm 1 3 = (1 - (zetaOrd 2 : ℂ) + zetaOrd 3) / 24 := by
  rw [Q_singleSum (by decide : 0 < 1), tupleFactor_one (by decide)]
  norm_num [Nat.factorial, shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q23 : Q harm 2 3 = (4 - 3 * (zetaOrd 2 : ℂ) + zetaOrd 3) / 6 := by
  rw [Q_singleSum (by decide : 0 < 2), tf_two_three]
  norm_num [shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q33 : Q harm 3 3 = (10 - 6 * (zetaOrd 2 : ℂ)) / 8 := by
  rw [Q_singleSum (by decide : 0 < 3), tf_three_three]
  norm_num [shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q14 : Q harm 1 4 =
    (-1 + (zetaOrd 2 : ℂ) - zetaOrd 3 + zetaOrd 4) / 120 := by
  rw [Q_singleSum (by decide : 0 < 1), tupleFactor_one (by decide)]
  norm_num [Nat.factorial, shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q24 : Q harm 2 4 =
    5 * (-5 + 4 * (zetaOrd 2 : ℂ) - 2 * zetaOrd 3 + zetaOrd 4) / 72 := by
  rw [Q_singleSum (by decide : 0 < 2), tf_two_four]
  norm_num [shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q34 : Q harm 3 4 =
    (-15 + 10 * (zetaOrd 2 : ℂ) - 2 * zetaOrd 3 + zetaOrd 4) / 8 := by
  rw [Q_singleSum (by decide : 0 < 3), tf_three_four]
  norm_num [shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

theorem Q44 : Q harm 4 4 =
    (-35 + 20 * (zetaOrd 2 : ℂ) + 2 * zetaOrd 4) / 16 := by
  rw [Q_singleSum (by decide : 0 < 4), tf_four_four]
  norm_num [shiftedSum_step, shiftedSum_right, shiftedSum_left, shiftedSum_one]
  ring

end YoungAnalytic
end
end Part25
