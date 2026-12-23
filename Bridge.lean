import YoungAnalysis
import YoungLattice

section Correspondence0
/-!
# Compatibility with the finite rational formalization

A local exponent of either zero or one contributes zero excess.
This accounts for the two terms at index zero of the convolution.
-/

open Filter Finset YoungLattice
open scoped Topology
noncomputable section
namespace YoungAnalytic

theorem headConv_sum (w f : ℕ → ℚ) (k : ℕ) :
    headConv w f k = ∑ i ∈ range (k+1), w (i+1) * f (k-i) := by
  induction k generalizing w with
  | zero => simp [headConv]
  | succ k ih => rw [headConv, ih, sum_range_succ' (fun i => w (i+1) * f (k+1-i))]
                 simp [add_comm]

def localCoeff (w : ℕ → ℚ) (i : ℕ) : ℚ :=
  if i = 0 then w 0 + w 1 else w (i+1)

theorem coeffProduct_sum (w : ℕ → ℚ) (W : List (ℕ → ℚ)) (k : ℕ) :
    coeffProduct (w :: W) k =
      ∑ i ∈ range (k+1), localCoeff w i * coeffProduct W (k-i) := by
  rw [coeffProduct, headConv_sum, sum_range_succ', sum_range_succ' (fun i =>
    localCoeff w i * coeffProduct W (k-i))]
  simp only [localCoeff, Nat.succ_ne_zero, ite_false, ite_true, Nat.sub_zero]
  ring

theorem factorial_cast (n : ℕ) : (YoungLattice.factorial n : ℂ) = ↑n.factorial := by
  induction n with
  | zero => simp [YoungLattice.factorial]
  | succ n ih => simp [YoungLattice.factorial, Nat.factorial_succ, ih]

def rationalProduct (F : ℝ → ℂ → ℂ) (X : List ℚ) (t : ℂ) : ℂ :=
  (X.map (fun x => F x t)).prod

theorem rationalProduct_cons (F : ℝ → ℂ → ℂ) (x : ℚ) (X : List ℚ) :
    rationalProduct F (x :: X) = fun t => F x t * rationalProduct F X t := by
  funext t
  simp [rationalProduct]

theorem rationalProduct_entire {F : ℝ → ℂ → ℂ} (hF : ∀ x, Differentiable ℂ (F x))
    (X : List ℚ) : Differentiable ℂ (rationalProduct F X) := by
  induction X with
  | nil =>
    rw [show rationalProduct F [] = fun _ => 1 by funext t; simp [rationalProduct]]
    exact differentiable_const _
  | cons x X ih =>
    rw [rationalProduct_cons]
    exact (hF _).mul ih

theorem coeff_rationalProduct {F : ℝ → ℂ → ℂ} (hF : ∀ x, Differentiable ℂ (F x))
    (w : ℚ → ℕ → ℚ) (hw : ∀ (x : ℚ) i, coeff (F x) i = (localCoeff (w x) i : ℂ))
    (X : List ℚ) (k : ℕ) :
    coeff (rationalProduct F X) k = (coeffProduct (X.map w) k : ℂ) := by
  induction X generalizing k with
  | nil =>
    rw [show rationalProduct F [] = fun _ => 1 by funext t; simp [rationalProduct], coeff_const]
    cases k <;> simp [coeffProduct]
  | cons x X ih =>
    rw [rationalProduct_cons, coeff_mul (hF _) (rationalProduct_entire hF X),
      List.map_cons, coeffProduct_sum]
    simp only [hw, ih, Rat.cast_sum, Rat.cast_mul]

theorem rationalProduct_segment (F : ℝ → ℂ → ℂ) (s n : ℕ) (t : ℂ) :
    rationalProduct F (YoungLattice.segment s n) t = ∏ j ∈ range n, F (((s+j : ℕ) : ℝ)⁻¹) t := by
  induction n generalizing s with
  | zero => simp [YoungLattice.segment, rationalProduct]
  | succ n ih =>
    rw [YoungLattice.segment, rationalProduct_cons]
    dsimp only
    rw [ih, prod_range_succ', mul_comm]
    simp [one_div, add_left_comm, add_comm]

theorem rationalProduct_harmonic (F : ℝ → ℂ → ℂ) (n : ℕ) :
    rationalProduct F (harmonicAlphabet n) = fun t => ∏ j ∈ range n, F (harm j) t := by
  funext t
  simp [harmonicAlphabet, rationalProduct_segment, harm, add_comm]

theorem normalized_coeff (X : List ℚ) (k : ℕ) :
    coeff (rationalProduct (fun x t => 1 + Z x t) X) k = (normalizedProduct X 1 k : ℂ) := by
  apply coeff_rationalProduct (fun x => (differentiable_const _).add (Z_entire x))
    (fun x => normalizedWeight x 1)
  intro x i
  change coeff (fun t => 1 + Z (x:ℝ) t) i = _
  rw [coeff_factor]
  cases i <;> simp [b, localCoeff, normalizedWeight, factorial_cast]

theorem normalized_harmonic (n k : ℕ) :
    (normalizedProduct (harmonicAlphabet n) 1 k : ℝ) = Cn harm n k := by
  have h := normalized_coeff (harmonicAlphabet n) k
  rw [rationalProduct_harmonic] at h
  unfold Cn finiteProduct
  rw [h]
  simp

theorem Cfinite_harmonic_limit (k : ℕ) :
    Tendsto (fun n => (Cfinite (harmonicAlphabet n) k : ℝ)) atTop (𝓝 (C harm k)) := by
  simp_rw [harmonic_Cfinite, normalized_harmonic]
  exact diagonal_limit harm_nonneg harm_sq k

theorem master_diagonal (n k : ℕ) (u : ℚ) :
    coeff (master n (u : ℂ)) k = (Dweighted (harmonicAlphabet n) u k : ℂ) := by
  let F : ℝ → ℂ → ℂ := fun x t => 1 + (u : ℂ) * phi x t
  have hF : ∀ x, Differentiable ℂ (F x) :=
    fun x => (differentiable_const _).add ((phi_entire x).const_mul _)
  have he : master n (u : ℂ) = rationalProduct F (harmonicAlphabet n) :=
    (rationalProduct_harmonic F n).symm
  rw [he, ← weightedProduct_diagonal]
  apply coeff_rationalProduct hF (fun x => localWeight x u 1)
  intro x i
  rw [show F x = fun t => 1 + (u : ℂ) * phi x t by rfl,
    coeff_add (differentiable_const _) ((phi_entire _).const_mul _), coeff_const,
    coeff_const_mul _ (phi_entire _), coeff_phi]
  cases i <;> simp [localCoeff, localWeight, factorial_cast, YoungLattice.factorial, Nat.factorial_succ]

theorem harmonic_diagonal_sum (n k : ℕ) (u : ℚ) :
    (Dweighted (harmonicAlphabet n) u k : ℂ) =
      ∑ i ∈ range (n+1), (Eweighted (harmonicAlphabet n) i (i+k) : ℂ) * (u : ℂ)^i := by
  rw [Dweighted, total, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    show (harmonicAlphabet n).length = n from segment_length 1 n]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, mul_comm]

theorem Eweighted_vanish (X : List ℚ) (k i : ℕ) (hi : X.length < i) :
    Eweighted X i (i+k) = 0 := by
  have he : (profiles X.length k).filter (fun v => decide ((shape v).length = i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have h := shape_length v
    rw [((mem_profiles _ _ _).mp hv).1] at h
    simp [ne_of_lt (lt_of_le_of_lt h hi)]
  rw [weightedCoeff, he, total_nil]

/-- The recurrence by length agrees term by term with the original sum
over partitions and monomial symmetric functions. -/
theorem lengthWeight_eq_Eweighted (k n i : ℕ) :
    lengthWeight k n i = (Eweighted (harmonicAlphabet n) i (i+k) : ℝ) := by
  by_cases hi : n < i
  · rw [lengthWeight_vanish hi, Eweighted_vanish _ _ _ (by
      rw [harmonicAlphabet, segment_length]; exact hi), Rat.cast_zero]
  let P : (ℕ → ℂ) → Polynomial ℂ := fun f =>
    ∑ j ∈ range (n+1), Polynomial.monomial j (f j)
  have hp : P (fun j => (lengthWeight k n j : ℂ)) =
      P (fun j => (Eweighted (harmonicAlphabet n) j (j+k) : ℂ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono
    rintro _ ⟨u, rfl⟩
    simp only [Set.mem_ofPred_eq, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← master_length_complex, master_diagonal, harmonic_diagonal_sum]
  have h := congrArg (fun p : Polynomial ℂ => p.coeff i) hp
  have him : i ∈ range (n+1) := mem_range.mpr (by omega)
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, sum_ite_eq,
    him, ite_true] at h
  apply Complex.ofReal_injective
  simpa using h

/-- The logarithmically weighted asymptotic, stated directly for the
rational partition sums from the finite formalization. -/
theorem weighted_limit_Eweighted (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ range (n+1), (Eweighted (harmonicAlphabet n) i (i+r-1) : ℝ) *
        Real.log ((i:ℝ)+r)) / ((n:ℝ) * Real.log (Real.log n)))
      atTop (𝓝 (C harm (r-1))) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
  simpa only [logMass, lengthWeight_eq_Eweighted, Nat.add_sub_cancel,
    ← Nat.add_assoc] using weighted_limit k

end YoungAnalytic
end
end Correspondence0

section Correspondence1
noncomputable section
open Filter Finset YoungLattice Topology
namespace YoungAnalytic

theorem normalized_coeff_marked (X : List ℚ) (z : ℚ) (k : ℕ) :
    coeff (rationalProduct (fun x t => 1 + (z : ℂ) * Z x t) X) k =
      (normalizedProduct X z k : ℂ) := by
  apply coeff_rationalProduct (fun x => (differentiable_const _).add ((Z_entire x).const_mul _))
    (fun x => normalizedWeight x z)
  intro x i
  change coeff (fun t => 1 + (z:ℂ) * Z (x:ℝ) t) i = _
  rw [coeff_add (differentiable_const _) ((Z_entire _).const_mul _), coeff_const,
    coeff_const_mul _ (Z_entire _)]
  cases i <;> simp [localCoeff, normalizedWeight, coeff_Z_succ, factorial_cast]

theorem marked_depth_expansion (A : ℕ → ℝ) (n : ℕ) (v : ℂ) :
    (fun t => marked A n t v) = fun t => ∑ d ∈ range (n+1), v^d * En A n d t := by
  funext t
  have h := taylor_entire (marked_entire A n t) v
  rw [← h.tsum_eq]
  rw [tsum_eq_sum (s := range (n+1)) (by
    intro d hd
    change En A n d t * v^d = 0
    rw [En_degree A (show n < d by simp at hd; omega), zero_mul])]
  exact sum_congr rfl fun d _ => mul_comm _ _

theorem coeff_marked_depth_expansion (A : ℕ → ℝ) (n k : ℕ) (v : ℂ) :
    coeff (fun t => marked A n t v) k =
      ∑ d ∈ range (k+1), coeff (En A n d) k * v^d := by
  have hd (d : ℕ) : Differentiable ℂ (fun t => v^d * En A n d t) :=
    (En_entire _ _ _).const_mul _
  rw [marked_depth_expansion, coeff_sum _ hd]
  have h (d : ℕ) : coeff (fun t => v^d * En A n d t) k = coeff (En A n d) k * v^d := by
    rw [coeff_const_mul _ (En_entire _ _ _), mul_comm]
  simp_rw [h]
  rcases le_total n k with hnk | hkn
  · apply sum_subset (range_mono (Nat.succ_le_succ hnk))
    intro d _ hd
    rw [En_degree A (show n < d by simp at hd; omega)]
    simp [coeff_const]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ hkn))
    intro d _ hd
    rw [En_vanish A n (show k < d by simp at hd; omega), zero_mul]

theorem Cdepth_harmonic_eq (n k d : ℕ) :
    coeff (En harm n d) k = (Cdepth (harmonicAlphabet n) k d : ℂ) := by
  by_cases hd : k < d
  · rw [Cdepth_above_excess _ _ _ hd, En_vanish harm n hd, Rat.cast_zero]
  let P : (ℕ → ℂ) → Polynomial ℂ := fun f =>
    ∑ i ∈ range (k+1), Polynomial.monomial i (f i)
  have hp : P (fun i => coeff (En harm n i) k) =
      P (fun i => (Cdepth (harmonicAlphabet n) k i : ℂ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono
    rintro _ ⟨z,rfl⟩
    simp only [Set.mem_ofPred_eq, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← coeff_marked_depth_expansion]
    have he := normalized_coeff_marked (harmonicAlphabet n) z k
    rw [rationalProduct_harmonic, normalizedProduct_depths _ _ _ (harmonic_factors_nonzero n)
      (by rw [harmonic_elementaryValue]; positivity), total,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at he
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] at he
    exact he.trans (sum_congr rfl fun i _ => mul_comm _ _)
  have h := congrArg (fun p : Polynomial ℂ => p.coeff d) hp
  have hdm : d ∈ range (k+1) := mem_range.mpr (by omega)
  simpa only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    sum_ite_eq, hdm, ite_true] using h

/-- The original finite sums over partitions have the computed multiple-zeta limit. -/
theorem Cdepth_harmonic_limit (k d : ℕ) :
    Tendsto (fun n => (Cdepth (harmonicAlphabet n) k d : ℝ)) atTop (𝓝 (depthCoeff k d)) := by
  have h := En_limit harm_nonneg harm_sq d k
  simp_rw [Cdepth_harmonic_eq, Crd_harmonic] at h
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.ratCast_re] using
    (Complex.continuous_re.tendsto _).comp h

end YoungAnalytic
end
end Correspondence1

section Correspondence2
/-!
# From rational partition sums to the limits for general alphabets

Every finite prefix of a rational alphabet can be evaluated by
YoungLattice. The following identities transfer the analytic limits
to the rational definitions, preserving multiplicities.
-/

open Filter Finset Topology YoungLattice
noncomputable section
namespace YoungAnalytic

def rationalPrefix (a : ℕ → ℚ) (n : ℕ) : List ℚ := (List.range n).map a

def realAlphabet (a : ℕ → ℚ) (j : ℕ) : ℝ := a j

theorem realAlphabet_nonneg {a : ℕ → ℚ} (ha : ∀ j, 0 ≤ a j) (j : ℕ) :
    0 ≤ realAlphabet a j := Rat.cast_nonneg.mpr (ha j)

theorem rationalPrefix_elementary (a : ℕ → ℚ) (n : ℕ) :
    (elementaryValue (rationalPrefix a n) : ℝ) = firstDiagonal (realAlphabet a) n := by
  rw [elementaryValue, rationalPrefix, List.map_map,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  simp [firstDiagonal, realAlphabet]

theorem rationalProduct_prefix (F : ℝ → ℂ → ℂ) (a : ℕ → ℚ) (n : ℕ) :
    rationalProduct F (rationalPrefix a n) =
      fun t => ∏ j ∈ range n, F (realAlphabet a j) t := by
  funext t
  have hl (X : List ℚ) : rationalProduct F X t = (X.map (fun x : ℚ => F x t)).prod := by
    induction X with
    | nil => simp [rationalProduct]
    | cons x X ih => simp only [rationalProduct_cons, ih, List.map_cons, List.prod_cons]
  rw [hl, rationalPrefix, List.map_map,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  rfl

theorem rationalPrefix_product (a : ℕ → ℚ) (n : ℕ) :
    rationalProduct (fun x t => 1 + Z x t) (rationalPrefix a n) =
      finiteProduct (realAlphabet a) n :=
  rationalProduct_prefix _ a n

theorem rationalPrefix_normalized (a : ℕ → ℚ) (n k : ℕ) :
    (normalizedProduct (rationalPrefix a n) 1 k : ℝ) = Cn (realAlphabet a) n k := by
  rw [Cn, ← rationalPrefix_product, normalized_coeff]
  simp

variable {a : ℕ → ℚ}

theorem rationalPrefix_factors (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    ∀ x ∈ rationalPrefix a n, 1 + x ≠ 0 := by
  intro x hx
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
  exact (add_pos_of_pos_of_nonneg zero_lt_one (ha j)).ne'

theorem rationalPrefix_D (ha : ∀ j, 0 ≤ a j) (n k : ℕ) :
    (Dweighted (rationalPrefix a n) 1 k : ℝ) = D (realAlphabet a) n k := by
  rw [← weightedProduct_diagonal, normalized_depth_product _ _ _ (rationalPrefix_factors ha n),
    Rat.cast_mul, rationalPrefix_elementary, rationalPrefix_normalized,
    D_normalization (realAlphabet_nonneg ha)]

theorem rationalPrefix_C (ha : ∀ j, 0 ≤ a j) (n k : ℕ) :
    (Cfinite (rationalPrefix a n) k : ℝ) = Cn (realAlphabet a) n k := by
  rw [Cfinite, Rat.cast_div, rationalPrefix_D ha, rationalPrefix_elementary,
    D_normalization (realAlphabet_nonneg ha)]
  exact mul_div_cancel_left₀ _ (firstDiagonal_pos (realAlphabet_nonneg ha) n).ne'

theorem rationalPrefix_C_limit (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => realAlphabet a j ^ 2)) (k : ℕ) :
    Tendsto (fun n => (Cfinite (rationalPrefix a n) k : ℝ)) atTop (𝓝 (C (realAlphabet a) k)) := by
  simp_rw [rationalPrefix_C ha]
  exact diagonal_limit (realAlphabet_nonneg ha) hs k

theorem rationalPrefix_D_total (ha : ∀ j, 0 ≤ a j) (n : ℕ) :
    HasSum (fun k => (Dweighted (rationalPrefix a n) 1 k : ℝ))
      (Real.exp (∑ j ∈ range n, (a j : ℝ))) := by
  simp_rw [rationalPrefix_D ha]
  exact D_total (realAlphabet_nonneg ha) n

theorem rationalPrefix_D_limit (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => realAlphabet a j ^ 2)) (k : ℕ) :
    Tendsto (fun n => (Dweighted (rationalPrefix a n) 1 k : ℝ) /
      (∑' i, (Dweighted (rationalPrefix a n) 1 i : ℝ)))
      atTop (𝓝 (proportion (realAlphabet a) k)) := by
  simp_rw [rationalPrefix_D ha]
  exact D_proportion_limit (realAlphabet_nonneg ha) hs k

theorem rationalPrefix_D_l1 (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => realAlphabet a j ^ 2)) :
    Tendsto (fun n => ∑' k, |(Dweighted (rationalPrefix a n) 1 k : ℝ) /
      (∑' i, (Dweighted (rationalPrefix a n) 1 i : ℝ)) - proportion (realAlphabet a) k|)
      atTop (𝓝 0) := by
  simp_rw [rationalPrefix_D ha]
  exact D_proportions_l1 (realAlphabet_nonneg ha) hs

theorem rationalPrefix_Cdepth (ha : ∀ j, 0 ≤ a j) (n k d : ℕ) :
    coeff (En (realAlphabet a) n d) k = (Cdepth (rationalPrefix a n) k d : ℂ) := by
  by_cases hd : k < d
  · rw [Cdepth_above_excess _ _ _ hd, En_vanish _ n hd, Rat.cast_zero]
  have hne : elementaryValue (rationalPrefix a n) ≠ 0 := by
    intro hz
    have h := firstDiagonal_pos (realAlphabet_nonneg ha) n
    rw [← rationalPrefix_elementary, hz, Rat.cast_zero] at h
    exact lt_irrefl _ h
  let P : (ℕ → ℂ) → Polynomial ℂ := fun f =>
    ∑ i ∈ range (k+1), Polynomial.monomial i (f i)
  have hp : P (fun i => coeff (En (realAlphabet a) n i) k) =
      P (fun i => (Cdepth (rationalPrefix a n) k i : ℂ)) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Rat.cast_injective (α := ℂ))).mono
    rintro _ ⟨z,rfl⟩
    simp only [Set.mem_ofPred_eq, P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    rw [← coeff_marked_depth_expansion]
    have he := normalized_coeff_marked (rationalPrefix a n) z k
    rw [rationalProduct_prefix, normalizedProduct_depths _ _ _ (rationalPrefix_factors ha n) hne,
      total, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at he
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] at he
    exact he.trans (sum_congr rfl fun i _ => mul_comm _ _)
  have h := congrArg (fun p : Polynomial ℂ => p.coeff d) hp
  have hdm : d ∈ range (k+1) := mem_range.mpr (by omega)
  simpa only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    sum_ite_eq, hdm, ite_true] using h

theorem rationalPrefix_Cdepth_limit (ha : ∀ j, 0 ≤ a j)
    (hs : Summable (fun j => realAlphabet a j ^ 2)) (k d : ℕ) :
    Tendsto (fun n => (Cdepth (rationalPrefix a n) k d : ℂ)) atTop
      (𝓝 (Crd (realAlphabet a) k d)) := by
  simp_rw [← rationalPrefix_Cdepth ha]
  exact En_limit (realAlphabet_nonneg ha) hs d k

end YoungAnalytic
end
end Correspondence2
