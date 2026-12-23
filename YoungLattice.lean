import Std

/-!
# Young-lattice diagonals with symmetric polynomials — §5

Ricardo Gómez-Aíza and Carlos Segovia, manuscript (December 2026).
Formalization of Espinosa's assembly theorem and the segment formula.
Tested with Lean 4.37.1. No Mathlib, Lake project or network access required.

Conventions:
* An alphabet is a list of rational numbers, in its original order.
* A partition is a decreasing (weakly), positive list of natural numbers.
* A profile is an exponent for every variable, including zero exponents.
* k denotes excess; the paper's diagonal number is r = k + 1.

The proof works coefficientwise, clearing the denominator of the formal
series quotient. See assemblyProduct, segmentTelescopes and sigma_succ.
The public statements 'assemblySegment' and 'assembly' use the partition
sum 'Ehat', NOT a recursively prescribed value for the diagonal.
-/

namespace YoungLattice

/-! ## 1. Profiles of a given excess (the unweighted part of B1–B3) -/

/-- A zero exponent contributes no part. A positive a contributes a - 1. -/
def excess : List Nat → Nat
  | [] => 0
  | a :: as => (a - 1) + excess as

def bump : List Nat → List Nat
  | [] => []
  | a :: as => (a+1) :: as

/-- Enumerate profiles whose first coordinate is positive.
At excess k+1 the first coordinate is either 1, or obtained by adding
one to a positive coordinate of a profile of excess k. -/
def front (tail : Nat → List (List Nat)) : Nat → List (List Nat)
  | 0 => (tail 0).map (1 :: ·)
  | k+1 => (tail (k+1)).map (1 :: ·) ++ (front tail k).map bump

/-- All n-tuples of nonnegative exponents with excess k. -/
def profiles : Nat → Nat → List (List Nat)
  | 0, k => if k = 0 then [[]] else []
  | n+1, k => (profiles n k).map (0 :: ·) ++ front (profiles n) k

theorem front_pos (tail : Nat → List (List Nat)) (k : Nat) {v : List Nat}
    (hv : v ∈ front tail k) : ∃ a as, v = (a+1) :: as := by
  induction k generalizing v with
  | zero =>
    obtain ⟨as, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨0, as, rfl⟩
  | succ k ih =>
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨as, _, rfl⟩ := List.mem_map.mp h
      exact ⟨0, as, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, as, rfl⟩ := ih hw
      exact ⟨a+1, as, rfl⟩

theorem mem_front (tail : Nat → List (List Nat)) (k a : Nat) (as : List Nat) :
    (a+1) :: as ∈ front tail k ↔ a ≤ k ∧ as ∈ tail (k-a) := by
  induction k generalizing a with
  | zero => cases a <;> simp [front]
  | succ k ih =>
    rw [front, List.mem_append]
    have plus : (a + 1) :: as ∈ (front tail k).map bump ↔ a :: as ∈ front tail k := by
      constructor
      · rintro h
        obtain ⟨w, hw, he⟩ := List.mem_map.mp h
        cases w with
        | nil => contradiction
        | cons b bs =>
          simp [bump] at he
          rcases he with ⟨rfl, rfl⟩
          exact hw
      · intro h
        exact List.mem_map.mpr ⟨a :: as, h, rfl⟩
    rw [plus]
    cases a with
    | zero =>
      have hn : 0 :: as ∉ front tail k := by
        intro h
        obtain ⟨b,bs,he⟩ := front_pos tail k h
        simp at he
      simp [hn]
    | succ a => simp [ih]

/-- Completeness: no bound on the exponents is assumed. -/
theorem mem_profiles (n k : Nat) (v : List Nat) :
    v ∈ profiles n k ↔ v.length = n ∧ excess v = k := by
  induction n generalizing k v with
  | zero => cases v <;> cases k <;> simp [profiles, excess]
  | succ n ih =>
    rw [profiles, List.mem_append]
    cases v with
    | nil =>
      have h : [] ∉ front (profiles n) k := by
        intro he
        obtain ⟨a,as,hh⟩ := front_pos _ _ he
        contradiction
      simp [h]
    | cons a as =>
      cases a with
      | zero =>
        have h : 0 :: as ∉ front (profiles n) k := by
          intro he
          obtain ⟨b,bs,hh⟩ := front_pos _ _ he
          simp at hh
        simp [h, ih, excess]
      | succ a =>
        simp [mem_front, ih, excess]
        omega

private theorem nodup_map_inj {α β : Type} (f : α → β)
    (inj : ∀ a b, f a = f b → a = b) {l : List α} (h : l.Nodup) :
    (l.map f).Nodup := by
  unfold List.Nodup
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun {a b} ne e => ne (inj a b e)) h

theorem front_nodup (tail : Nat → List (List Nat)) (ht : ∀ k, (tail k).Nodup)
    (k : Nat) : (front tail k).Nodup := by
  have one : ∀ j, ((tail j).map (1 :: ·)).Nodup :=
    fun j => nodup_map_inj _ (by simp) (ht j)
  induction k with
  | zero => exact one 0
  | succ k ih =>
    rw [front, List.nodup_append]
    refine ⟨one _, nodup_map_inj bump ?_ ih, ?_⟩
    · intro a b
      cases a <;> cases b <;> simp [bump]
    · intro v hv w hw
      obtain ⟨as, _, rfl⟩ := List.mem_map.mp hv
      obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp hw
      obtain ⟨a, cs, rfl⟩ := front_pos _ _ hb
      simp [bump]

/-- No profile is counted twice, even for equal parts or equal variables. -/
theorem profiles_nodup (n k : Nat) : (profiles n k).Nodup := by
  induction n generalizing k with
  | zero => cases k <;> simp [profiles]
  | succ n ih =>
    rw [profiles, List.nodup_append]
    refine ⟨nodup_map_inj _ (by simp) (ih k), front_nodup _ ih k, ?_⟩
    intro v hv w hw
    obtain ⟨as, _, rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, bs, rfl⟩ := front_pos _ _ hw
    simp

/-! ## 2. The shape of a profile and the actual monomial orbit -/

def positive (v : List Nat) : List Nat := v.filter (fun a => decide (0 < a))

def shape (v : List Nat) : List Nat :=
  (positive v).mergeSort (fun a b => decide (a ≥ b))

def IsShape (p : List Nat) : Prop :=
  (∀ a ∈ p, 0 < a) ∧ p.Pairwise (· ≥ ·)

theorem shape_perm (v : List Nat) : (shape v).Perm (positive v) :=
  List.mergeSort_perm _ _

theorem shape_valid (v : List Nat) : IsShape (shape v) := by
  constructor
  · intro a ha
    have := (shape_perm v).mem_iff.mp ha
    exact of_decide_eq_true (List.mem_filter.mp this).2
  · have h := List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≥ b))
        (by simp; omega) (by simp; omega) (positive v)
    simpa [shape] using h

theorem positive_self {p : List Nat} (hp : IsShape p) : positive p = p :=
  List.filter_eq_self.mpr fun a h => decide_eq_true (hp.1 a h)

theorem shape_self {p : List Nat} (hp : IsShape p) : shape p = p := by
  rw [shape, positive_self hp]
  apply List.mergeSort_of_pairwise
  simpa using hp.2

theorem shape_length (v : List Nat) : (shape v).length ≤ v.length := by
  rw [(shape_perm v).length_eq]
  exact List.length_filter_le _ _

private theorem sum_perm {v w : List Nat} (h : v.Perm w) : v.sum = w.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem size_shape (v : List Nat) :
    (shape v).sum = (shape v).length + excess v := by
  rw [sum_perm (shape_perm v), (shape_perm v).length_eq]
  induction v with
  | nil => rfl
  | cons a as ih =>
    cases a <;> simp [excess, positive] at * <;> omega

theorem shape_excess {p : List Nat} (hp : IsShape p) :
    excess p = p.sum - p.length := by
  have h := size_shape p
  rw [shape_self hp] at h
  omega

private theorem pad_positive (v : List Nat) :
    v.Perm (positive v ++ List.replicate (v.length - (positive v).length) 0) := by
  induction v with
  | nil => exact List.Perm.nil
  | cons a as ih =>
    cases a with
    | zero =>
      have h := List.length_filter_le (fun a : Nat => decide (0 < a)) as
      change (positive as).length ≤ as.length at h
      have he : positive (0 :: as) = positive as := by simp [positive]
      rw [he, List.length_cons, show as.length+1-(positive as).length =
        (as.length - (positive as).length)+1 by omega, List.replicate_succ]
      exact (ih.cons 0).trans List.perm_middle.symm
    | succ a =>
      have he : positive ((a+1) :: as) = (a+1) :: positive as := by simp [positive]
      rw [he, List.length_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih.cons _

/-- A shape fiber consists precisely of the permutations of its zero padding. -/
theorem shape_iff_perm {v p : List Nat} (hp : IsShape p) :
    shape v = p ↔ v.Perm (p ++ List.replicate (v.length - p.length) 0) := by
  constructor
  · intro e
    subst p
    rw [(shape_perm v).length_eq]
    exact (pad_positive v).trans ((shape_perm v).symm.append_right _)
  · intro h
    have h' : (positive v).Perm p := by
      have hf := h.filter (fun a => decide (0 < a))
      rw [List.filter_append, List.filter_replicate] at hf
      simpa [positive, show p.filter (fun a => decide (0 < a)) = p from positive_self hp] using hf
    exact List.Perm.eq_of_pairwise (fun a b _ _ hab hba => Nat.le_antisymm hba hab)
      (shape_valid v).2 hp.2 ((shape_perm v).trans h')

/-- The exponent assigned to every coordinate is used once. All calls
in a monomial sum have equal list lengths, by mem_profiles. -/
def mon : List Rat → List Nat → Rat
  | [], [] => 1
  | x :: xs, a :: as => x ^ a * mon xs as
  | _, _ => 0


/-- Weighted finite sum, keeping the multiplicities of the underlying list. -/
def total {α : Type} (xs : List α) (f : α → Rat) : Rat :=
  (xs.map f).sum

@[simp] theorem total_nil {α : Type} (f : α → Rat) : total [] f = 0 := rfl

@[simp] theorem total_cons {α : Type} (x : α) (xs : List α) (f : α → Rat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_congr {α : Type} (xs : List α) (f g : α → Rat)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total_cons, total_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

/-- Deduplicate keys, retaining each last occurrence. -/
def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] theorem mem_unique {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    simp only [unique, List.mem_cons]
    split
    · rename_i hy
      rw [ih]
      exact ⟨Or.inr, fun h => h.elim (fun he => he.symm ▸ hy) id⟩
    · simp [ih]

theorem unique_nodup {α : Type} [DecidableEq α] (xs : List α) :
    (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    simp only [unique]
    split
    · exact ih
    · rename_i hx
      simp [hx, ih]

private theorem total_add_one_key {β : Type} [DecidableEq β] (ys : List β)
    (a : β) (q : Rat) (F : β → Rat) (hnd : ys.Nodup) (ha : a ∈ ys) :
    total ys (fun b => if a = b then q + F b else F b) = q + total ys F := by
  induction ys with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hnd
    rw [total_cons, total_cons]
    by_cases he : a = b
    · subst a
      rw [ite_eq_left rfl, Rat.add_assoc]
      have hf : total bs (fun y => if b = y then q + F y else F y) = total bs F := by
        apply total_congr
        intro y hy
        exact ite_eq_right (fun (he : b = y) => hb (he.symm ▸ hy))
      rw [hf]
    · rw [ite_eq_right he, ih hbs ((List.mem_cons.mp ha).resolve_left he), Rat.add_left_comm]

/-- Regroup a finite sum along the fibers of any map with a covering list of
pairwise distinct keys. The keys may include some empty fibers. -/
theorem total_fibers {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (g : α → β) (f : α → Rat) (hnd : ys.Nodup) (h : ∀ x ∈ xs, g x ∈ ys) :
    total ys (fun b => total (xs.filter (fun x => decide (g x = b))) f) = total xs f := by
  induction xs with
  | nil =>
    clear h hnd
    induction ys with
    | nil => rfl
    | cons b bs ih =>
      rw [total_cons, ih]
      exact Rat.zero_add _
  | cons x xs ih =>
    let F (b : β) := total (xs.filter (fun y => decide (g y = b))) f
    have hxs : total ys F = total xs f := ih (fun y hy => h y (by simp [hy]))
    calc
      _ = total ys (fun b => if g x = b then f x + F b else F b) := by
        apply total_congr
        intro b _
        by_cases he : g x = b <;> simp [he, F]
      _ = f x + total ys F := total_add_one_key ys (g x) (f x) F hnd (h x (by simp))
      _ = _ := by rw [hxs, total_cons]

/-! ## 3. Partitions, m_λ, and the unweighted Espinosa sums -/

/-- All partitions of j of length i, independent of the alphabet.
The characterization below proves this finite enumeration is exact. -/
def partitions (i j : Nat) : List (List Nat) :=
  if i ≤ j then
    unique (((profiles i (j-i)).map shape).filter (fun p => decide (p.length = i)))
  else []

theorem partitions_nodup (i j : Nat) : (partitions i j).Nodup := by
  unfold partitions
  split
  · exact unique_nodup _
  · simp

theorem mem_partitions (p : List Nat) (i j : Nat) :
    p ∈ partitions i j ↔ IsShape p ∧ p.length = i ∧ p.sum = j := by
  constructor
  · intro h
    unfold partitions at h
    split at h
    · rename_i hij
      obtain ⟨hmem,hl⟩ := List.mem_filter.mp (mem_unique.mp h)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hmem
      have hlen := of_decide_eq_true hl
      have he := ((mem_profiles _ _ _).mp hv).2
      have hs := size_shape v
      exact ⟨shape_valid _, hlen, by omega⟩
    · contradiction
  · rintro ⟨hp,hl,hj⟩
    have hs := size_shape p
    rw [shape_self hp] at hs
    rw [partitions, ite_eq_left (show i ≤ j by omega), mem_unique, List.mem_filter]
    refine ⟨List.mem_map.mpr ⟨p, ?_, shape_self hp⟩, decide_eq_true hl⟩
    exact (mem_profiles _ _ _).mpr ⟨hl, by omega⟩

/-- Distinct exponent profiles contributing to m_p. -/
def orbit (n : Nat) (p : List Nat) : List (List Nat) :=
  (profiles n (p.sum - p.length)).filter (fun v => decide (shape v = p))

theorem orbit_nodup (n : Nat) (p : List Nat) : (orbit n p).Nodup :=
  (profiles_nodup _ _).filter _

theorem mem_orbit {n : Nat} {p v : List Nat} (hp : IsShape p) :
    v ∈ orbit n p ↔ v.length = n ∧ v.Perm (p ++ List.replicate (n-p.length) 0) := by
  simp only [orbit, List.mem_filter, mem_profiles, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hl, _⟩, hs⟩
    exact ⟨hl, by rw [← hl]; exact (shape_iff_perm hp).mp hs⟩
  · rintro ⟨hl, h⟩
    rw [← hl] at h
    have hs := (shape_iff_perm hp).mpr h
    have he := size_shape v
    rw [hs] at he
    exact ⟨⟨hl, by omega⟩, hs⟩

def monomialSymm (X : List Rat) (p : List Nat) : Rat :=
  total (orbit X.length p) (mon X)

/-- Section 5: sum of m_p(X) over partitions of j of length i. -/
def Ehat (X : List Rat) (i j : Nat) : Rat :=
  total (partitions i j) (monomialSymm X)

/-- Group by shape inside the length-i fiber. This proves the bridge
between the paper's definition and the coefficient calculation. -/
theorem unweightedCoeff (X : List Rat) (i k : Nat) :
    Ehat X i (i+k) =
      total ((profiles X.length k).filter (fun v => decide ((shape v).length = i))) (mon X) := by
  let vs := (profiles X.length k).filter (fun v => decide ((shape v).length = i))
  have cover : ∀ v ∈ vs, shape v ∈ partitions i (i+k) := by
    intro v hv
    obtain ⟨h,he⟩ := List.mem_filter.mp hv
    have hl := of_decide_eq_true he
    have hk := ((mem_profiles _ _ _).mp h).2
    exact (mem_partitions _ _ _).mpr ⟨shape_valid _, hl, by rw [size_shape, hl, hk]⟩
  refine Eq.trans ?_ (total_fibers vs _ shape (mon X) (partitions_nodup i (i+k)) cover)
  unfold Ehat
  apply total_congr
  intro p hp
  obtain ⟨_,hl,hj⟩ := (mem_partitions _ _ _).mp hp
  unfold monomialSymm orbit vs
  rw [hj, hl, Nat.add_sub_cancel_left, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro v _
  by_cases hh : shape v = p <;> simp [hh, hl]

/-- The full coefficient includes the empty shape at k = 0. -/
def mass (X : List Rat) (k : Nat) : Rat :=
  total (profiles X.length k) (mon X)

theorem byLength (X : List Rat) (k : Nat) :
    total (List.range (X.length+1)) (fun i => Ehat X i (i+k)) = mass X k := by
  simp only [unweightedCoeff]
  apply total_fibers _ _ (fun v => (shape v).length) _ List.nodup_range
  intro v hv
  have h := ((mem_profiles _ _ _).mp hv).1
  rw [List.mem_range, ← h]
  exact Nat.lt_succ_of_le (shape_length v)

private theorem singleton_of_iff {α : Type} {l : List α} (a : α) (hd : l.Nodup)
    (h : ∀ v, v ∈ l ↔ v = a) : l = [a] := by
  cases l with
  | nil => exact False.elim (List.not_mem_nil ((h a).mpr rfl))
  | cons b bs =>
    have hb := (h b).mp (by simp)
    subst b
    have he : bs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro c hc
      have eq := (h c).mp (List.mem_cons_of_mem a hc)
      exact (List.nodup_cons.mp hd).1 (eq ▸ hc)
    rw [he]

theorem orbit_empty (n : Nat) : orbit n [] = [List.replicate n 0] := by
  apply singleton_of_iff _ (orbit_nodup _ _)
  intro v
  rw [mem_orbit (by simp [IsShape] : IsShape [])]
  simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.perm_replicate]
  exact ⟨And.right, fun h => ⟨by rw [h, List.length_replicate], h⟩⟩

theorem mon_zero (X : List Rat) : mon X (List.replicate X.length 0) = 1 := by
  induction X with
  | nil => rfl
  | cons x xs ih => simp [List.replicate_succ, mon, ih, Rat.pow_zero]

theorem Ehat_empty (X : List Rat) (k : Nat) :
    Ehat X 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    have hp : partitions 0 0 = [[]] := by
      apply singleton_of_iff _ (partitions_nodup _ _)
      intro p
      rw [mem_partitions]
      constructor
      · exact fun h => List.eq_nil_of_length_eq_zero h.2.1
      · rintro rfl
        simp [IsShape]
    simp [Ehat, hp, monomialSymm, orbit_empty, mon_zero, Rat.add_zero]
  | succ k =>
    have hp : partitions 0 (k+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p h
      obtain ⟨_, hl, hs⟩ := (mem_partitions _ _ _).mp h
      rw [List.eq_nil_of_length_eq_zero hl] at hs
      simp at hs
    simp [Ehat, hp]

/-- The list [1,...,n], with n terms. -/
def indices (n : Nat) : List Nat := (List.range n).map Nat.succ

theorem mem_indices (i n : Nat) : i ∈ indices n ↔ 1 ≤ i ∧ i ≤ n := by
  cases i <;> simp [indices] <;> omega

theorem indices_nodup (n : Nat) : (indices n).Nodup :=
  nodup_map_inj _ (by simp) List.nodup_range

/-- Remove only the empty partition, not the rest of the first diagonal. -/
theorem mass_eq_empty_add (X : List Rat) (k : Nat) :
    mass X k = (if k = 0 then 1 else 0) +
      total (indices X.length) (fun i => Ehat X i (i+k)) := by
  rw [← byLength, List.range_succ_eq_map, total_cons, Nat.zero_add, Ehat_empty]
  rfl

/-! ## 4. A finite coefficient recurrence for an arbitrary alphabet -/

private theorem total_append {α : Type} (l r : List α) (f : α → Rat) :
    total (l ++ r) f = total l f + total r f := by
  induction l with
  | nil => simp [Rat.zero_add]
  | cons a l ih => simp [ih, Rat.add_assoc]

private theorem total_map_scale {α β : Type}
    (vs : List α) (g : α → β) (f : β → Rat) (c : Rat) (w : α → Rat)
    (h : ∀ v ∈ vs, f (g v) = c * w v) : total (vs.map g) f = c * total vs w := by
  induction vs with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, total_cons, total_cons, Rat.mul_add, h a (by simp),
      ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

/-- Mark positive exponents by u, keeping the factor x^a for a > 0. -/
def marked (u : Rat) (X : List Rat) (v : List Nat) : Rat :=
  u ^ (positive v).length * mon X v

def generating (X : List Rat) (u : Rat) (k : Nat) : Rat :=
  total (profiles X.length k) (marked u X)

/-- A1. The coefficient of excess k with length marked by u.
A positive exponent a at x contributes u * x^a * t^(a-1), i.e. the
nonconstant choice in 1 + u * x/(1-t*x). -/
theorem generating_by_length (X : List Rat) (u : Rat) (k : Nat) :
    generating X u k =
      total (List.range (X.length+1)) (fun i => u^i * Ehat X i (i+k)) := by
  have h : ∀ v ∈ profiles X.length k, (shape v).length ∈ List.range (X.length+1) := by
    intro v hv
    rw [List.mem_range, ← ((mem_profiles _ _ _).mp hv).1]
    exact Nat.lt_succ_of_le (shape_length v)
  unfold generating
  rw [← total_fibers _ _ (fun v => (shape v).length) _ List.nodup_range h]
  apply total_congr
  intro i _
  rw [unweightedCoeff]
  let vs := (profiles X.length k).filter (fun v => decide ((shape v).length = i))
  have he := total_map_scale vs id (marked u X) (u^i) (mon X) (by
    intro v hv
    have hlen := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [(shape_perm v).length_eq] at hlen
    simp only [id, marked, hlen])
  rw [List.map_id] at he
  exact he

theorem generating_one (X : List Rat) : generating X 1 = mass X := by
  have pow : ∀ k : Nat, (1 : Rat)^k = 1 := by
    intro k
    induction k with
    | zero => exact Rat.pow_zero _
    | succ k ih => rw [Rat.pow_succ, ih, Rat.one_mul]
  funext k
  apply total_congr
  intro v _
  simp only [marked, pow, Rat.one_mul]

theorem mass_nil (k : Nat) : mass [] k = if k = 0 then 1 else 0 := by
  cases k <;> simp [mass, profiles, mon, Rat.add_zero]

theorem generating_nil (u : Rat) : generating [] u = mass [] := by
  funext k
  cases k <;> simp [generating, profiles, mass_nil, marked, positive, mon, Rat.add_zero]

private theorem zero_weight (u x : Rat) (X : List Rat) (vs : List (List Nat)) :
    total (vs.map (0 :: ·)) (marked u (x :: X)) = total vs (marked u X) := by
  have h := total_map_scale vs (0 :: ·) (marked u (x :: X)) 1 (marked u X)
    (by intro v _; simp [marked, mon, positive])
  simpa only [Rat.one_mul] using h

private theorem one_weight (u x : Rat) (X : List Rat) (vs : List (List Nat)) :
    total (vs.map (1 :: ·)) (marked u (x :: X)) = u*x * total vs (marked u X) := by
  apply total_map_scale
  intro v _
  simp [marked, mon, positive, Rat.pow_succ]
  grind

private theorem bump_weight (X : List Rat) (u x : Rat) (k : Nat) :
    total ((front (profiles X.length) k).map bump) (marked u (x :: X)) =
      x * total (front (profiles X.length) k) (marked u (x :: X)) := by
  apply total_map_scale
  intro v hv
  obtain ⟨a, l, rfl⟩ := front_pos _ _ hv
  simp [bump, marked, positive, mon, Rat.pow_succ x (a+1)]
  grind

theorem generating_split (u x : Rat) (xs : List Rat) (k : Nat) :
    generating (x :: xs) u k = generating xs u k +
      total (front (profiles xs.length) k) (marked u (x :: xs)) := by
  unfold generating
  rw [List.length_cons, profiles, total_append, zero_weight]

theorem generating_cons_zero (u x : Rat) (xs : List Rat) :
    generating (x :: xs) u 0 = (1 + u*x) * generating xs u 0 := by
  rw [generating_split, front, one_weight, Rat.add_mul, Rat.one_mul]
  rfl

/-- Split the first exponent into 0, 1 or at least 2. -/
theorem generating_cons_succ (u x : Rat) (xs : List Rat) (k : Nat) :
    generating (x :: xs) u (k+1) = (1+u*x) * generating xs u (k+1) +
      x * (generating (x :: xs) u k - generating xs u k) := by
  rw [generating_split u x xs (k+1), front, total_append, one_weight,
    bump_weight, generating_split u x xs k]
  change generating xs u (k+1) + (u*x * generating xs u (k+1) + _) = _
  grind

/-! ## 5. The product identity and telescoping, coefficient by coefficient

Represent a formal power series by its coefficient sequence f : Nat → Rat.
Only multiplication by linear polynomials is needed. No analytic limits
or division by a formal variable are involved.
-/

/-- Coefficients of (c - d*t) f(t). -/
def linear (c d : Rat) (f : Nat → Rat) : Nat → Rat
  | 0 => c * f 0
  | k+1 => c * f (k+1) - d * f k

theorem linear_comm (a b c d : Rat) (f : Nat → Rat) :
    linear a b (linear c d f) = linear c d (linear a b f) := by
  funext k
  cases k with
  | zero => simp only [linear]; grind
  | succ k => cases k <;> simp only [linear] <;> grind

/-- Coefficients of E_X(u - t) f(t), with E_X(w) = ∏ (1 + w*x). -/
def elementaryProduct : List Rat → Rat → (Nat → Rat) → Nat → Rat
  | [], _, f => f
  | x :: X, u, f => linear (1 + u*x) x (elementaryProduct X u f)

theorem product_linear (X : List Rat) (u c d : Rat) (f : Nat → Rat) :
    elementaryProduct X u (linear c d f) = linear c d (elementaryProduct X u f) := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [elementaryProduct, elementaryProduct, ih, linear_comm]

/-- A single factor with arbitrary rational length marker u. -/
theorem localFactor (u x : Rat) (X : List Rat) :
    linear 1 x (generating (x :: X) u) = linear (1+u*x) x (generating X u) := by
  funext k
  cases k with
  | zero => simp only [linear, generating_cons_zero, Rat.one_mul]
  | succ k => simp only [linear, generating_cons_succ]; grind

/-- A2. This is E_X(-t) E_{V(t)}(u) = E_X(u-t).
The sequence mass [] represents the constant power series 1. -/
theorem assemblyProduct (X : List Rat) (u : Rat) :
    elementaryProduct X 0 (generating X u) = elementaryProduct X u (mass []) := by
  induction X with
  | nil => exact generating_nil _
  | cons x X ih =>
    rw [elementaryProduct, elementaryProduct, Rat.zero_mul, Rat.add_zero,
      ← product_linear, localFactor, product_linear, ih]

/-- The single-entry specialization of A2 at u=1 after clearing denominators. -/
theorem harmonicFactor (s : Rat) (X : List Rat) (hs : s ≠ 0) :
    linear s 1 (mass (1/s :: X)) = linear (s+1) 1 (mass X) := by
  have hi := Rat.mul_inv_cancel s hs
  have h := localFactor 1 (1/s) X
  rw [generating_one, generating_one, Rat.one_mul] at h
  funext k
  have he := congrFun h k
  cases k <;> simp only [linear, Rat.div_def] at he ⊢ <;> grind

def segment (s : Nat) : Nat → List Rat
  | 0 => []
  | m+1 => (1 / (s : Rat)) :: segment (s+1) m

theorem segment_length (s m : Nat) : (segment s m).length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [segment, ih]

/-- With zero-based positions, entry j is the reciprocal of s+j. -/
theorem segment_entry (s m j : Nat) (hj : j < m) :
    (segment s m)[j]? = some (1 / ((s+j : Nat) : Rat)) := by
  induction m generalizing s j with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => simp [segment]
    | succ j =>
      rw [segment, List.getElem?_cons_succ, ih (s+1) j (by omega)]
      rw [show s+1+j = s+j.succ by omega]

/-- A3. (s - t) M_(s,m)(t) = s+m - t. -/
theorem segmentTelescopes (s m : Nat) (hs : 0 < s) :
    linear (s : Rat) 1 (mass (segment s m)) =
      linear ((s : Rat) + (m : Rat)) 1 (mass []) := by
  induction m generalizing s with
  | zero => simp [segment, Rat.add_zero]
  | succ m ih =>
    have hn : (s : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hs
    rw [segment, harmonicFactor _ _ hn]
    have step := ih (s+1) (by omega)
    simp only [Rat.natCast_add, Rat.natCast_ofNat] at step ⊢
    rw [step, show (s : Rat)+1+(m : Rat) = s + ((m : Rat)+1) by grind]

/-- The series without the empty shape, now indexed by excess. -/
def sigma (s m k : Nat) : Rat :=
  total (indices m) (fun i => Ehat (segment s m) i (i+k))

theorem segment_split (s m k : Nat) :
    mass (segment s m) k = mass [] k + sigma s m k := by
  rw [mass_eq_empty_add (segment s m), segment_length, mass_nil]
  rfl

/-- After removing the empty shape the constant coefficient is m. -/
theorem sigma_zero (s m : Nat) (hs : 0 < s) :
    (s : Rat) * sigma s m 0 = (m : Rat) := by
  have h := congrFun (segmentTelescopes s m hs) 0
  simp only [linear, segment_split s m, mass_nil] at h
  grind

/-- The remaining coefficients of (s-t) Σ vanish. -/
theorem sigma_succ (s m k : Nat) (hs : 0 < s) :
    (s : Rat) * sigma s m (k+1) = sigma s m k := by
  have h := congrFun (segmentTelescopes s m hs) (k+1)
  simp only [linear, segment_split s m, mass_nil, Nat.succ_ne_zero, ↓reduceIte] at h
  grind

private theorem solve_step (x a b : Rat) (hx : x ≠ 0) (h : x * a = b) :
    a = b / x := by
  rw [Rat.div_def, ← h, Rat.mul_comm x a, Rat.mul_assoc, Rat.mul_inv_cancel _ hx, Rat.mul_one]

/-- A4. Solve the coefficient recurrence by induction in the excess. -/
theorem assembly_by_length (s m k : Nat) (hs : 0 < s) :
    total (indices m) (fun i => Ehat (segment s m) i (i+k)) =
    (m : Rat) / (s : Rat)^(k+1) := by
  change sigma s m k = _
  have hn : (s : Rat) ≠ 0 := by simpa using Nat.ne_of_gt hs
  induction k with
  | zero =>
    rw [Rat.pow_one]
    exact solve_step _ _ _ hn (sigma_zero s m hs)
  | succ k ih =>
    rw [solve_step _ _ _ hn (sigma_succ s m k hs), ih, Rat.pow_succ (s : Rat) (k+1)]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    grind

/-! ## 6. Public statements of Section 5 -/

/-- Harmonic alphabet (1/s, 1/(s+1), ..., 1/n) for 1 ≤ s ≤ n. -/
def harmonicSegment (s n : Nat) : List Rat := segment s (n-s+1)

/-- The generalized assembly theorem, including r = 1. -/
theorem assemblySegment (s n r : Nat) (hs : 1 ≤ s) (_hsn : s ≤ n) (hr : 1 ≤ r) :
    total (indices (n-s+1)) (fun i => Ehat (harmonicSegment s n) i (i+r-1)) =
      ((n-s+1 : Nat) : Rat) / (s : Rat)^r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  exact assembly_by_length s (n-s+1) k hs

/-- X_n^* = (1, 1/2, ..., 1/n). -/
def harmonicAlphabet (n : Nat) : List Rat := segment 1 n

/-- Espinosa's assembly theorem for all n ≥ 1 and r ≥ 1. -/
theorem assembly (n r : Nat) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    total (indices n) (fun i => Ehat (harmonicAlphabet n) i (i+r-1)) = (n : Rat) := by
  have h := assemblySegment 1 n r (by decide) hn hr
  have e : n - 1 + 1 = n := by omega
  unfold harmonicSegment at h
  rw [e] at h
  have po : (1 : Rat)^r = 1 := by
    clear hr h
    induction r with
    | zero => exact Rat.pow_zero _
    | succ r ih => rw [Rat.pow_succ, ih, Rat.one_mul]
  have inv : (1 : Rat)⁻¹ = 1 := by
    simpa only [Rat.one_mul] using Rat.mul_inv_cancel (1 : Rat) (by decide)
  simpa [harmonicAlphabet, po, Rat.div_def, inv, Rat.mul_one] using h

/-! ## 7. Small independent checks and dependency audit -/

-- Executable regression tests. These commands are not used in the proofs.
#guard monomialSymm [1, 2, 3] [2, 2] == 49
#guard Ehat [1, 1/2, 1/3] 0 0 == 1
#guard total (indices 2) (fun i => Ehat (harmonicSegment 2 3) i (i+2-1)) == 1/2
#guard total (indices 3) (fun i => Ehat (harmonicAlphabet 3) i (i+3-1)) == 3

#check YoungLattice.assemblySegment
#check YoungLattice.assembly
#print axioms YoungLattice.mem_partitions
#print axioms YoungLattice.mem_orbit
#print axioms YoungLattice.orbit_nodup
#print axioms YoungLattice.generating_by_length
#print axioms YoungLattice.assemblyProduct
#print axioms YoungLattice.segmentTelescopes
#print axioms YoungLattice.assemblySegment
#print axioms YoungLattice.assembly

end YoungLattice

namespace YoungLattice

/-! # Continuation: finite weighted identities (§§2–4, 6–7).
All series below are represented by their rational coefficients.
No assertion of analytic convergence is made in this file. -/

def factorial : Nat → Rat
  | 0 => 1
  | n+1 => (n+1 : Nat) * factorial n

def factorialParts : List Nat → Rat
  | [] => 1
  | a :: as => factorial a * factorialParts as

theorem factorial_positive (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [factorial]
    exact Rat.mul_pos (by grind) ih

theorem factorialParts_perm {a b : List Nat} (h : a.Perm b) :
    factorialParts a = factorialParts b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [factorialParts, ih]
  | swap => simp only [factorialParts]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem factorialParts_positive_filter (v : List Nat) :
    factorialParts (positive v) = factorialParts v := by
  induction v with
  | nil => rfl
  | cons a as ih =>
    simp only [positive] at ih
    cases a <;> simp [positive, factorialParts, factorial, ih]

theorem factorialParts_shape (v : List Nat) :
    factorialParts (shape v) = factorialParts v :=
  (factorialParts_perm (shape_perm v)).trans (factorialParts_positive_filter v)

def weightedMon (X : List Rat) (v : List Nat) : Rat :=
  mon X v / factorialParts v

/-- The Espinosa sums of §3, with the factorial denominator. -/
def Eweighted (X : List Rat) (i j : Nat) : Rat :=
  total (partitions i j) (fun p => monomialSymm X p / factorialParts p)

theorem total_scale (vs : List α) (f : α → Rat) (c : Rat) :
    total vs (fun v => c * f v) = c * total vs f := by
  induction vs with
  | nil => simp
  | cons a vs ih => simp [ih, Rat.mul_add]

theorem total_div (vs : List α) (f : α → Rat) (c : Rat) :
    total vs (fun v => f v / c) = total vs f / c := by
  simp only [Rat.div_def, Rat.mul_comm _ c⁻¹]
  exact total_scale vs f c⁻¹

/-- Weighted orbit regrouping, Proposition expi (the partition side). -/
theorem weightedCoeff (X : List Rat) (i k : Nat) :
    Eweighted X i (i+k) =
      total ((profiles X.length k).filter (fun v => decide ((shape v).length = i)))
        (weightedMon X) := by
  let vs := (profiles X.length k).filter (fun v => decide ((shape v).length = i))
  have cover : ∀ v ∈ vs, shape v ∈ partitions i (i+k) := by
    intro v hv
    obtain ⟨h,he⟩ := List.mem_filter.mp hv
    have hl := of_decide_eq_true he
    have hk := ((mem_profiles _ _ _).mp h).2
    exact (mem_partitions _ _ _).mpr ⟨shape_valid _, hl, by rw [size_shape, hl, hk]⟩
  refine Eq.trans ?_ (total_fibers vs _ shape (weightedMon X)
    (partitions_nodup i (i+k)) cover)
  unfold Eweighted
  apply total_congr
  intro p hp
  obtain ⟨_,hl,hj⟩ := (mem_partitions _ _ _).mp hp
  have eq : vs.filter (fun v => decide (shape v = p)) = orbit X.length p := by
    unfold orbit vs
    rw [hj, hl, Nat.add_sub_cancel_left, List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases hh : shape v = p <;> simp [hh, hl]
  rw [eq]
  unfold monomialSymm
  rw [← total_div]
  apply total_congr
  intro v hv
  have h := of_decide_eq_true (List.mem_filter.mp hv).2
  unfold weightedMon
  rw [← factorialParts_shape v, h]

/-- D_(k+1)(X;u); k is excess. -/
def Dweighted (X : List Rat) (u : Rat) (k : Nat) : Rat :=
  total (List.range (X.length+1)) (fun i => u^i * Eweighted X i (i+k))

def depth (v : List Nat) : Nat :=
  (v.filter (fun a => decide (2 ≤ a))).length

theorem depth_shape (v : List Nat) : depth (shape v) = depth v := by
  unfold depth
  rw [((shape_perm v).filter _).length_eq]
  unfold positive
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h : 2 ≤ a <;> simp [h] <;> omega

theorem depth_le_excess (v : List Nat) : depth v ≤ excess v := by
  induction v with
  | nil => decide
  | cons a as ih =>
    unfold depth at *
    simp only [excess, List.filter_cons]
    split <;> simp_all <;> omega

/-- Independent local coefficient multiplication, for arbitrary local weights.
The first exponent is either zero or positive, of cost a-1. -/
def evalProfile (W : List (Nat → Rat)) : List Nat → Rat :=
  match W with
  | [] => fun v => if v = [] then 1 else 0
  | w :: ws => fun v => match v with
    | [] => 0
    | a :: as => w a * evalProfile ws as

def headConv (w : Nat → Rat) (f : Nat → Rat) : Nat → Rat
  | 0 => w 1 * f 0
  | k+1 => w 1 * f (k+1) + headConv (fun a => w (a+1)) f k

def coeffProduct : List (Nat → Rat) → Nat → Rat
  | [], k => if k = 0 then 1 else 0
  | w :: ws, k => w 0 * coeffProduct ws k + headConv w (coeffProduct ws) k

theorem eval_front (tail : Nat → List (List Nat)) (w : Nat → Rat)
    (W : List (Nat → Rat)) (k : Nat) :
    total (front tail k) (evalProfile (w :: W)) =
      headConv w (fun j => total (tail j) (evalProfile W)) k := by
  induction k generalizing w with
  | zero =>
    rw [front, headConv]
    exact total_map_scale _ _ _ _ _ (by intro v _; rfl)
  | succ k ih =>
    rw [front, total_append, headConv]
    have h := total_map_scale (tail (k+1)) (1 :: ·) (evalProfile (w :: W))
      (w 1) (evalProfile W) (by intro v _; rfl)
    rw [h, ← ih (fun a => w (a+1))]
    apply congrArg (fun z => w 1 * total (tail (k+1)) (evalProfile W) + z)
    have hh := total_map_scale (front tail k) bump (evalProfile (w :: W))
      1 (evalProfile ((fun a => w (a+1)) :: W)) (by
        intro v hv
        obtain ⟨a,as,rfl⟩ := front_pos _ _ hv
        simp [evalProfile, bump])
    simpa using hh

theorem coeffProduct_profiles (W : List (Nat → Rat)) (k : Nat) :
    coeffProduct W k = total (profiles W.length k) (evalProfile W) := by
  induction W generalizing k with
  | nil => cases k <;> simp [coeffProduct, profiles, evalProfile, Rat.add_zero]
  | cons w W ih =>
    rw [coeffProduct, List.length_cons, profiles, total_append, eval_front]
    have h := total_map_scale (profiles W.length k) (0 :: ·)
      (evalProfile (w :: W)) (w 0) (evalProfile W) (by intro v _; rfl)
    rw [h]
    have eq : coeffProduct W = fun j => total (profiles W.length j) (evalProfile W) :=
      funext ih
    simp only [eq]

def localWeight (x u z : Rat) (a : Nat) : Rat :=
  if a = 0 then 1 else
    u * (if 2 ≤ a then z else 1) * (x^a / factorial a)

def weightedProduct (X : List Rat) (u z : Rat) (k : Nat) : Rat :=
  coeffProduct (X.map (fun x => localWeight x u z)) k

theorem weightedMon_cons (x : Rat) (X : List Rat) (a : Nat) (v : List Nat) :
    weightedMon (x :: X) (a :: v) = (x^a / factorial a) * weightedMon X v := by
  simp only [weightedMon, mon, factorialParts, Rat.div_def, Rat.inv_mul_rev]
  grind

theorem eval_weighted (X : List Rat) (v : List Nat) (u z : Rat) :
    evalProfile (X.map (fun x => localWeight x u z)) v =
      u^(positive v).length * z^(depth v) * weightedMon X v := by
  induction X generalizing v with
  | nil =>
    cases v <;> simp [evalProfile, weightedMon, mon, positive, depth, factorialParts, Rat.div_def]
    grind
  | cons x X ih =>
    cases v with
    | nil => simp [evalProfile, weightedMon, mon, positive, depth, factorialParts, Rat.div_def]
    | cons a v =>
      change localWeight x u z a * evalProfile (X.map (fun x => localWeight x u z)) v = _
      rw [ih, weightedMon_cons]
      cases a with
      | zero =>
        simp [localWeight, positive, depth, factorial]
        grind
      | succ a =>
        cases a with
        | zero =>
          simp [localWeight, positive, depth, Rat.pow_succ]
          grind
        | succ a =>
          simp [localWeight, positive, depth, Rat.pow_succ]
          grind

/-- The coefficient of t^k in the finite product, with length and depth marked. -/
theorem weightedProduct_profiles (X : List Rat) (u z : Rat) (k : Nat) :
    weightedProduct X u z k =
      total (profiles X.length k)
        (fun v => u^(positive v).length * z^(depth v) * weightedMon X v) := by
  rw [weightedProduct, coeffProduct_profiles, List.length_map]
  exact total_congr _ _ _ (fun v _ => eval_weighted X v u z)

theorem weightedProduct_diagonal (X : List Rat) (u : Rat) (k : Nat) :
    weightedProduct X u 1 k = Dweighted X u k := by
  rw [weightedProduct_profiles]
  have h : ∀ v ∈ profiles X.length k, (shape v).length ∈ List.range (X.length+1) := by
    intro v hv
    rw [List.mem_range, ← ((mem_profiles _ _ _).mp hv).1]
    exact Nat.lt_succ_of_le (shape_length v)
  rw [← total_fibers _ _ (fun v => (shape v).length) _ List.nodup_range h]
  unfold Dweighted
  apply total_congr
  intro i _
  rw [weightedCoeff, ← total_scale]
  apply total_congr
  intro v hv
  have hl := of_decide_eq_true (List.mem_filter.mp hv).2
  rw [(shape_perm v).length_eq] at hl
  have onepow : ∀ n : Nat, (1 : Rat)^n = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]
  simp [hl, onepow]

/-- Finite expected-value identity; arbitrary rational weights replace log. -/
def lengthProbability (X : List Rat) (k i : Nat) : Rat :=
  Eweighted X i (i+k) / Dweighted X 1 k

theorem expectation_identity (X : List Rat) (k : Nat) (f : Nat → Rat)
    (h : Dweighted X 1 k ≠ 0) :
    Dweighted X 1 k * total (List.range (X.length+1))
      (fun i => f i * lengthProbability X k i) =
    total (List.range (X.length+1)) (fun i => f i * Eweighted X i (i+k)) := by
  rw [← total_scale]
  apply total_congr
  intro i _
  unfold lengthProbability
  rw [Rat.mul_comm (Dweighted X 1 k), Rat.mul_assoc, Rat.div_mul_cancel h]

end YoungLattice

namespace YoungLattice

/-- Removing the first column, keeping only positive parts. -/
def reducePartition (p : List Nat) : List Nat :=
  positive (p.map (fun a => a-1))

def restorePartition (i : Nat) (nu : List Nat) : List Nat :=
  nu.map (fun a => a+1) ++ List.replicate (i-nu.length) 1

theorem reduced_valid (p : List Nat) (hp : IsShape p) : IsShape (reducePartition p) := by
  constructor
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact hp.2.imp (fun h => by omega)

theorem reduced_size (p : List Nat) : (reducePartition p).sum = excess p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [reducePartition, List.map_cons, positive, List.filter_cons, excess] at *
    split <;> simp_all <;> omega

theorem reduced_depth (p : List Nat) : (reducePartition p).length = depth p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [reducePartition, List.map_cons, positive, List.filter_cons, depth] at *
    split <;> split <;> simp_all <;> omega

theorem restore_valid (i : Nat) (nu : List Nat) (h : IsShape nu) :
    IsShape (restorePartition i nu) := by
  constructor
  · intro a ha
    simp only [restorePartition, List.mem_append, List.mem_map, List.mem_replicate] at ha
    rcases ha with ⟨a,_,rfl⟩ | ⟨_,rfl⟩ <;> omega
  · unfold restorePartition
    rw [List.pairwise_append, List.pairwise_map]
    refine ⟨h.2.imp (fun h => by omega), ?_, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr (by omega))
    · intro a ha b hb
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,rfl⟩ := List.mem_replicate.mp hb
      omega

theorem restore_length (i : Nat) (nu : List Nat) (h : nu.length ≤ i) :
    (restorePartition i nu).length = i := by
  simp [restorePartition]; omega

theorem reduce_restore (i : Nat) (nu : List Nat) (h : IsShape nu) :
    reducePartition (restorePartition i nu) = nu := by
  unfold reducePartition restorePartition positive
  simp only [List.map_append, List.map_map, List.filter_append, List.map_replicate]
  have he : (fun a : Nat => a+1-1) = id := by funext a; simp
  change ((nu.map (fun a => a+1-1)).filter (fun a => decide (0 < a))) ++ _ = _
  rw [he, List.map_id, ← positive]
  simp [positive_self h]

theorem restore_reduce (p : List Nat) (hp : IsShape p) :
    restorePartition p.length (reducePartition p) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have ht : IsShape p := ⟨fun b hb => hp.1 b (by simp [hb]), (List.pairwise_cons.mp hp.2).2⟩
    have ha := hp.1 a (by simp)
    by_cases hh : a = 1
    · subst a
      have hall : ∀ b ∈ p, b = 1 := by
        intro b hb
        have hle := (List.pairwise_cons.mp hp.2).1 b hb
        have hb0 := ht.1 b hb
        omega
      have hrep : p = List.replicate p.length 1 := by
        exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
      rw [hrep]
      simp [reducePartition, restorePartition, positive, List.replicate_succ]
    · have ha2 : 0 < a-1 := by omega
      have he : reducePartition (a :: p) = (a-1) :: reducePartition p := by
        simp [reducePartition, positive, ha2]
      rw [he]
      simp only [restorePartition, List.length_cons, List.map_cons, List.cons_append]
      rw [Nat.succ_sub_succ_eq_sub, show a-1+1=a by omega]
      exact congrArg (a :: ·) (ih ht)

theorem reduced_partition_bijection (p : List Nat) (i k : Nat)
    (hp : p ∈ partitions i (i+k)) :
    IsShape (reducePartition p) ∧ (reducePartition p).sum = k ∧
    (reducePartition p).length ≤ i ∧ restorePartition i (reducePartition p) = p := by
  obtain ⟨hs,hl,hj⟩ := (mem_partitions _ _ _).mp hp
  have hsize := shape_excess hs
  refine ⟨reduced_valid p hs, by rw [reduced_size, hsize, hl, hj]; omega, ?_, ?_⟩
  · rw [← hl]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  · rw [← hl]; exact restore_reduce p hs

/-- E_X(1), over a finite alphabet. -/
def elementaryValue (X : List Rat) : Rat :=
  (X.map (fun x => 1+x)).prod

theorem headConv_scale (c : Rat) (w f : Nat → Rat) (k : Nat) :
    headConv (fun a => c*w a) f k = c * headConv w f k := by
  induction k generalizing w with
  | zero => simp [headConv, Rat.mul_assoc]
  | succ k ih =>
    rw [headConv, headConv, Rat.mul_add]
    rw [show (fun a => c * w (a+1)) = (fun a => c * (fun b => w (b+1)) a) by rfl, ih]
    grind

theorem headConv_scale_tail (c : Rat) (w f : Nat → Rat) (k : Nat) :
    headConv w (fun a => c*f a) k = c * headConv w f k := by
  induction k generalizing w with
  | zero => simp [headConv]; grind
  | succ k ih =>
    rw [headConv, headConv, ih, Rat.mul_add]
    grind

def mergeWeight (w : Nat → Rat) (a : Nat) : Rat :=
  if a = 0 then w 0 + w 1 else if a = 1 then 0 else w a

theorem mergeWeight_product (w : Nat → Rat) (W : List (Nat → Rat)) (k : Nat) :
    coeffProduct (mergeWeight w :: W) k = coeffProduct (w :: W) k := by
  cases k with
  | zero => simp [coeffProduct, headConv, mergeWeight]; grind
  | succ k =>
    simp only [coeffProduct, headConv]
    -- headConv never uses index zero, so the shifted functions agree at positive indices
    have aux : ∀ (j : Nat) (f g : Nat → Rat), (∀ a, 0 < a → f a = g a) →
        headConv f (coeffProduct W) j = headConv g (coeffProduct W) j := by
      intro j
      induction j with
      | zero => intro f g h; simp [headConv, h 1 (by decide)]
      | succ j ih =>
        intro f g h
        rw [headConv, headConv, h 1 (by decide)]
        congr 1
        exact ih _ _ (fun a _ => h (a+1) (by omega))
    rw [aux k (fun a => mergeWeight w (a+1)) (fun a => w (a+1)) (by
      intro a ha
      cases a with
      | zero => omega
      | succ a => simp [mergeWeight])]
    simp [mergeWeight]; grind

def normalizedWeight (x z : Rat) (a : Nat) : Rat :=
  if a = 0 then 1 else if a = 1 then 0 else
    z * (x^a / factorial a / (1+x))

def normalizedProduct (X : List Rat) (z : Rat) (k : Nat) : Rat :=
  coeffProduct (X.map (fun x => normalizedWeight x z)) k

theorem merge_local (x z : Rat) (hx : 1+x ≠ 0) :
    mergeWeight (localWeight x 1 z) = fun a => (1+x)*normalizedWeight x z a := by
  funext a
  cases a with
  | zero => simp [mergeWeight, localWeight, normalizedWeight, factorial, Rat.div_def]; grind
  | succ a =>
    cases a with
    | zero => simp [mergeWeight, normalizedWeight]
    | succ a =>
      simp [mergeWeight, localWeight, normalizedWeight]
      have h := Rat.div_mul_cancel (a := x^(a+1+1) / factorial (a+1+1)) hx
      grind

/-- Finite normalized depth product, §6.2 and finite precursor of §7.1.
Cost-zero factor is 1; positive cost k has coefficient z*x^(k+1)/((k+1)!*(1+x)). -/
theorem normalized_depth_product (X : List Rat) (z : Rat) (k : Nat)
    (h : ∀ x ∈ X, 1+x ≠ 0) :
    weightedProduct X 1 z k = elementaryValue X * normalizedProduct X z k := by
  induction X generalizing k with
  | nil => simp [weightedProduct, elementaryValue, normalizedProduct]
  | cons x X ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ X, 1+y ≠ 0 := fun y hy => h y (by simp [hy])
    unfold weightedProduct normalizedProduct elementaryValue
    simp only [List.map_cons, List.prod_cons]
    rw [← mergeWeight_product, merge_local x z hx, coeffProduct, coeffProduct]
    have he : coeffProduct (X.map (fun x => localWeight x 1 z)) =
      fun j => ((X.map (fun x => 1+x)).prod) * coeffProduct (X.map (fun x => normalizedWeight x z)) j :=
      funext (fun j => ih j ht)
    rw [he, headConv_scale, headConv_scale_tail]
    grind

end YoungLattice

namespace YoungLattice

theorem one_pow_rat (n : Nat) : (1 : Rat)^n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Rat.pow_succ, ih, Rat.one_mul]

/-- Regroup the weighted coefficient with any function of the exponent partition. -/
theorem weightedCoeff_marked (X : List Rat) (i k : Nat) (mark : List Nat → Rat) :
    total (partitions i (i+k))
      (fun p => mark p * (monomialSymm X p / factorialParts p)) =
    total ((profiles X.length k).filter (fun v => decide ((shape v).length = i)))
      (fun v => mark (shape v) * weightedMon X v) := by
  let vs := (profiles X.length k).filter (fun v => decide ((shape v).length = i))
  have cover : ∀ v ∈ vs, shape v ∈ partitions i (i+k) := by
    intro v hv
    obtain ⟨h,he⟩ := List.mem_filter.mp hv
    have hl := of_decide_eq_true he
    have hk := ((mem_profiles _ _ _).mp h).2
    exact (mem_partitions _ _ _).mpr ⟨shape_valid _, hl, by rw [size_shape, hl, hk]⟩
  refine Eq.trans ?_ (total_fibers vs _ shape _ (partitions_nodup i (i+k)) cover)
  apply total_congr
  intro p hp
  obtain ⟨_,hl,hj⟩ := (mem_partitions _ _ _).mp hp
  have eq : vs.filter (fun v => decide (shape v = p)) = orbit X.length p := by
    unfold orbit vs
    rw [hj, hl, Nat.add_sub_cancel_left, List.filter_filter]
    apply List.filter_congr
    intro v _
    by_cases hh : shape v = p <;> simp [hh, hl]
  rw [eq]
  unfold monomialSymm
  rw [← total_div, ← total_scale]
  apply total_congr
  intro v hv
  have h := of_decide_eq_true (List.mem_filter.mp hv).2
  unfold weightedMon
  rw [← factorialParts_shape v, h]

/-- The partition side of the doubly-graded generating function §6.2,
also marking length by u. -/
def partitionDepthSum (X : List Rat) (u z : Rat) (k : Nat) : Rat :=
  total (List.range (X.length+1)) (fun i =>
    total (partitions i (i+k)) (fun p =>
      (u^p.length * z^depth p) * (monomialSymm X p / factorialParts p)))

theorem weightedProduct_partitionDepth (X : List Rat) (u z : Rat) (k : Nat) :
    weightedProduct X u z k = partitionDepthSum X u z k := by
  rw [weightedProduct_profiles]
  have h : ∀ v ∈ profiles X.length k, (shape v).length ∈ List.range (X.length+1) := by
    intro v hv
    rw [List.mem_range, ← ((mem_profiles _ _ _).mp hv).1]
    exact Nat.lt_succ_of_le (shape_length v)
  rw [← total_fibers _ _ (fun v => (shape v).length) _ List.nodup_range h]
  unfold partitionDepthSum
  apply total_congr
  intro i _
  rw [weightedCoeff_marked]
  apply total_congr
  intro v _
  rw [(shape_perm v).length_eq, depth_shape]

/-- Proposition prop:partition_depth, all finite rational alphabets with
nonzero factors 1+x. Equality of coefficients of t^k for every z. -/
theorem partition_depth (X : List Rat) (z : Rat) (k : Nat)
    (h : ∀ x ∈ X, 1+x ≠ 0) :
    elementaryValue X * normalizedProduct X z k = partitionDepthSum X 1 z k :=
  (normalized_depth_product X z k h).symm.trans (weightedProduct_partitionDepth X 1 z k)

theorem elementaryValue_mass (X : List Rat) : elementaryValue X = mass X 0 := by
  induction X with
  | nil => simp [elementaryValue, mass_nil]
  | cons x X ih =>
    rw [← generating_one, generating_cons_zero, generating_one]
    simp [elementaryValue] at ih ⊢
    rw [ih]

theorem harmonic_elementaryValue (n : Nat) :
    elementaryValue (harmonicAlphabet n) = (n : Rat)+1 := by
  rw [elementaryValue_mass, harmonicAlphabet, segment_split, mass_nil]
  have h := sigma_zero 1 n (by decide)
  simp at h
  rw [h]
  grind

/-- Normalization by n+1 of the finite harmonic diagonal. -/
theorem harmonic_normalization (n k : Nat) (h : ∀ x ∈ harmonicAlphabet n, 1+x ≠ 0) :
    Dweighted (harmonicAlphabet n) 1 k =
      ((n : Rat)+1) * normalizedProduct (harmonicAlphabet n) 1 k := by
  rw [← weightedProduct_diagonal, normalized_depth_product _ _ _ h, harmonic_elementaryValue]

/-- Ordered monomial quasisymmetric sum (ascending indices). -/
def quasiMonomial : List Rat → List Nat → Rat
  | _, [] => 1
  | [], _ :: _ => 0
  | x :: xs, a :: as => quasiMonomial xs (a :: as) + x^a * quasiMonomial xs as

def elementary (X : List Rat) (k : Nat) : Rat :=
  quasiMonomial X (List.replicate k 1)

def powerSum (X : List Rat) (k : Nat) : Rat :=
  total X (fun x => x^k)

/-- Finite multiple harmonic sum in the ascending-index convention. -/
def finiteMZV (n : Nat) (b : List Nat) : Rat :=
  quasiMonomial (harmonicAlphabet n) b

theorem quasi_singleton (X : List Rat) (k : Nat) :
    quasiMonomial X [k] = powerSum X k := by
  induction X with
  | nil => rfl
  | cons x xs ih => simp [quasiMonomial, powerSum] at ih ⊢; grind

theorem elementary_zero (X : List Rat) : elementary X 0 = 1 := by
  cases X <;> rfl

theorem elementary_cons_succ (x : Rat) (X : List Rat) (k : Nat) :
    elementary (x :: X) (k+1) = elementary X (k+1) + x * elementary X k := by
  simp [elementary, List.replicate_succ, quasiMonomial, Rat.pow_one]

theorem Dweighted_zero (X : List Rat) (u : Rat) :
    Dweighted X u 0 = (X.map (fun x => 1+u*x)).prod := by
  rw [← weightedProduct_diagonal]
  induction X with
  | nil => rfl
  | cons x X ih =>
    unfold weightedProduct at ih ⊢
    simp only [List.map_cons, coeffProduct, headConv, List.prod_cons, localWeight]
    simp [factorial, Rat.pow_one, Rat.div_def] at *
    grind

/-- Normalization of the finite length weights, §4. -/
theorem lengthProbability_total (X : List Rat) (k : Nat)
    (h : Dweighted X 1 k ≠ 0) :
    total (List.range (X.length+1)) (lengthProbability X k) = 1 := by
  unfold lengthProbability
  rw [total_div]
  have he : total (List.range (X.length+1)) (fun i => Eweighted X i (i+k)) =
      Dweighted X 1 k := by simp [Dweighted, one_pow_rat]
  rw [he, Rat.div_def, Rat.mul_inv_cancel _ h]

-- Exact finite computation, not a numerical approximation of a theorem.
#guard Eweighted [1, 2, 3] 2 4 == 383/12
#guard reducePartition [4, 2, 1, 1] == [3, 1]
#guard restorePartition 4 [2, 2] == [3, 3, 1, 1]
#guard weightedProduct [1, 1/2, 1/3] 1 1 2 == Dweighted [1, 1/2, 1/3] 1 2
#guard normalizedProduct [1, 1/2] 1 1 == 1/3
#guard finiteMZV 2 [2, 2] == 1/4

#print axioms weightedCoeff
#print axioms weightedProduct_diagonal
#print axioms reduced_partition_bijection
#print axioms restore_reduce
#print axioms reduce_restore
#print axioms partition_depth
#print axioms harmonic_normalization
#print axioms expectation_identity
#print axioms lengthProbability_total
#print axioms Dweighted_zero

end YoungLattice

namespace YoungLattice

theorem restore_partition (nu : List Nat) (i k : Nat)
    (hs : IsShape nu) (hk : nu.sum = k) (hi : nu.length ≤ i) :
    restorePartition i nu ∈ partitions i (i+k) := by
  have hvalid := restore_valid i nu hs
  have hl := restore_length i nu hi
  have hr := reduce_restore i nu hs
  have he := reduced_size (restorePartition i nu)
  rw [hr, hk, shape_excess hvalid, hl] at he
  have bound : i ≤ (restorePartition i nu).sum := by
    have h := size_shape (restorePartition i nu)
    rw [shape_self hvalid, hl] at h
    omega
  exact (mem_partitions _ _ _).mpr ⟨hvalid, hl, by omega⟩

def allReduced (k : Nat) : List (List Nat) :=
  unique ((List.range (k+1)).flatMap (fun d => partitions d k))

theorem mem_allReduced (k : Nat) (nu : List Nat) :
    nu ∈ allReduced k ↔ IsShape nu ∧ nu.sum = k := by
  simp only [allReduced, mem_unique, List.mem_flatMap, List.mem_range, mem_partitions]
  constructor
  · rintro ⟨d,_,hs,_,hk⟩
    exact ⟨hs,hk⟩
  · rintro ⟨hs,hk⟩
    have h := size_shape nu
    rw [shape_self hs, hk] at h
    exact ⟨nu.length, by omega, hs, rfl, hk⟩

def Cfinite (X : List Rat) (k : Nat) : Rat :=
  Dweighted X 1 k / elementaryValue X

def Cfamily (X : List Rat) (k : Nat) (nu : List Nat) : Rat :=
  total ((profiles X.length k).filter (fun v => decide (reducePartition (shape v) = nu)))
    (weightedMon X) / elementaryValue X

def Cdepth (X : List Rat) (k d : Nat) : Rat :=
  total ((profiles X.length k).filter (fun v => decide (depth v = d)))
    (weightedMon X) / elementaryValue X

theorem Dweighted_mass (X : List Rat) (k : Nat) :
    Dweighted X 1 k = total (profiles X.length k) (weightedMon X) := by
  rw [← weightedProduct_diagonal, weightedProduct_profiles]
  simp [one_pow_rat]

/-- C_r = sum of contributions of the reduced partitions, finite version. -/
theorem Cfinite_families (X : List Rat) (k : Nat) :
    Cfinite X k = total (allReduced k) (Cfamily X k) := by
  unfold Cfinite Cfamily
  rw [Dweighted_mass, total_div]
  congr 1
  symm
  apply total_fibers _ _ (fun v => reducePartition (shape v)) _ (unique_nodup _) 
  intro v hv
  change reducePartition (shape v) ∈ allReduced k
  rw [mem_allReduced]
  refine ⟨reduced_valid _ (shape_valid v), ?_⟩
  rw [reduced_size, shape_excess (shape_valid v), size_shape]
  have hk := ((mem_profiles _ _ _).mp hv).2
  omega

/-- C_r = sum over all depths d≤r-1, finite version. -/
theorem Cfinite_depths (X : List Rat) (k : Nat) :
    Cfinite X k = total (List.range (k+1)) (Cdepth X k) := by
  unfold Cfinite Cdepth
  rw [Dweighted_mass, total_div]
  congr 1
  symm
  apply total_fibers _ _ depth _ List.nodup_range
  intro v hv
  rw [List.mem_range]
  have h := depth_le_excess v
  have hk := ((mem_profiles _ _ _).mp hv).2
  omega

theorem Cdepth_above_excess (X : List Rat) (k d : Nat) (h : k < d) :
    Cdepth X k d = 0 := by
  have e : (profiles X.length k).filter (fun v => decide (depth v = d)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    obtain ⟨h1,h2⟩ := List.mem_filter.mp hv
    have hk := ((mem_profiles _ _ _).mp h1).2
    have hd := depth_le_excess v
    have he := of_decide_eq_true h2
    omega
  simp [Cdepth, e, Rat.div_def]

theorem normalized_diagonal (X : List Rat) (k : Nat)
    (h : ∀ x ∈ X, 1+x ≠ 0) (he : elementaryValue X ≠ 0) :
    Cfinite X k = normalizedProduct X 1 k := by
  unfold Cfinite
  rw [← weightedProduct_diagonal, normalized_depth_product _ _ _ h, Rat.mul_comm,
    Rat.mul_div_cancel he]

/-! ## Newton identities for finite rational alphabets (§2).
altConv p e m denotes sum_{1 <= k <= m} (-1)^(k-1) p(k) e(m-k). -/
def altConv (p e : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m+1 => p 1 * e m - altConv (fun k => p (k+1)) e m

theorem altConv_add (p q e : Nat → Rat) (m : Nat) :
    altConv (fun k => p k + q k) e m = altConv p e m + altConv q e m := by
  induction m generalizing p q with
  | zero => simp [altConv, Rat.add_zero]
  | succ m ih =>
    rw [altConv, altConv, altConv]
    rw [ih (fun k => p (k+1)) (fun k => q (k+1))]
    grind

theorem altConv_scale (c : Rat) (p e : Nat → Rat) (m : Nat) :
    altConv (fun k => c*p k) e m = c * altConv p e m := by
  induction m generalizing p with
  | zero => simp [altConv]
  | succ m ih =>
    rw [altConv, altConv, ih (fun k => p (k+1))]
    grind

theorem altConv_elementary_cons (p : Nat → Rat) (x : Rat) (X : List Rat) (m : Nat) :
    altConv p (elementary (x :: X)) (m+1) =
      altConv p (elementary X) (m+1) + x * altConv p (elementary X) m := by
  induction m generalizing p with
  | zero => simp [altConv, elementary_zero]; grind
  | succ m ih =>
    change p 1 * elementary (x :: X) (m+1) - altConv (fun k => p (k+1)) (elementary (x :: X)) (m+1) =
      (p 1 * elementary X (m+1) - altConv (fun k => p (k+1)) (elementary X) (m+1)) +
      x * (p 1 * elementary X m - altConv (fun k => p (k+1)) (elementary X) m)
    rw [elementary_cons_succ, ih (fun k => p (k+1))]
    grind

theorem altConv_single_entry (x : Rat) (X : List Rat) (m : Nat) :
    altConv (fun k => x^k) (elementary (x :: X)) (m+1) =
      x * elementary X m := by
  induction m with
  | zero => simp [altConv, elementary_zero, Rat.pow_one]; grind
  | succ m ih =>
    rw [altConv, Rat.pow_one, elementary_cons_succ]
    have he : (fun k : Nat => x^(k+1)) = (fun k => x*x^k) := by
      funext k
      rw [Rat.pow_succ, Rat.mul_comm]
    rw [he, altConv_scale, ih]
    grind

theorem powerSum_cons (x : Rat) (X : List Rat) (k : Nat) :
    powerSum (x :: X) k = x^k + powerSum X k := rfl

/-- Newton's identities, equation eq:newton, for all finite rational alphabets. -/
theorem newton_identity (X : List Rat) (m : Nat) :
    (m : Rat) * elementary X m = altConv (powerSum X) (elementary X) m := by
  induction X generalizing m with
  | nil =>
    have h : ∀ p : Nat → Rat, (∀ k, p k = 0) →
        ∀ j, altConv p (elementary []) j = 0 := by
      intro p hp j
      induction j generalizing p with
      | zero => rfl
      | succ j ih => rw [altConv, hp, Rat.zero_mul, ih _ (fun k => hp (k+1)), Rat.sub_self]
    rw [h _ (by intro k; rfl)]
    cases m <;> simp [elementary, List.replicate_succ, quasiMonomial]
  | cons x X ih =>
    cases m with
    | zero => simp [altConv]
    | succ m =>
      have he : powerSum (x :: X) = fun k => x^k + powerSum X k := funext (powerSum_cons x X)
      rw [he, altConv_add, altConv_single_entry, altConv_elementary_cons,
        ← ih (m+1), ← ih m, elementary_cons_succ]
      simp only [Rat.natCast_add, Rat.natCast_ofNat]
      grind

#print axioms Cfinite_families
#print axioms Cfinite_depths
#print axioms restore_partition
#print axioms newton_identity

end YoungLattice

namespace YoungLattice

theorem total_filter_indicator (xs : List α) (pred : α → Bool) (f : α → Rat) :
    total (xs.filter pred) f = total xs (fun v => if pred v then f v else 0) := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    cases h : pred v <;> simp [h, ih, Rat.zero_add]

/-- Family mass equals the sum over precisely the partitions whose first-column
deletion equals nu, not a recursively prescribed constant. -/
theorem Cfamily_partition_sum (X : List Rat) (k : Nat) (nu : List Nat) :
    Cfamily X k nu =
      total (List.range (X.length+1)) (fun i =>
        total ((partitions i (i+k)).filter (fun p => decide (reducePartition p = nu)))
          (fun p => monomialSymm X p / factorialParts p)) / elementaryValue X := by
  unfold Cfamily
  rw [total_filter_indicator]
  congr 1
  have h : ∀ v ∈ profiles X.length k, (shape v).length ∈ List.range (X.length+1) := by
    intro v hv
    rw [List.mem_range, ← ((mem_profiles _ _ _).mp hv).1]
    exact Nat.lt_succ_of_le (shape_length v)
  rw [← total_fibers _ _ (fun v => (shape v).length) _ List.nodup_range h]
  apply total_congr
  intro i _
  let mark (p : List Nat) : Rat := if reducePartition p = nu then 1 else 0
  calc
    _ = total ((profiles X.length k).filter (fun v => decide ((shape v).length = i)))
          (fun v => mark (shape v) * weightedMon X v) := by
      apply total_congr
      intro v _
      by_cases h : reducePartition (shape v) = nu <;> simp [mark, h]
    _ = total (partitions i (i+k))
          (fun p => mark p * (monomialSymm X p / factorialParts p)) :=
      (weightedCoeff_marked X i k mark).symm
    _ = _ := by
      rw [total_filter_indicator]
      apply total_congr
      intro p _
      by_cases h : reducePartition p = nu <;> simp [mark, h]

/-- Exact depth-refinement identity as a polynomial evaluation in z. -/
theorem weightedProduct_depths (X : List Rat) (z : Rat) (k : Nat) :
    weightedProduct X 1 z k =
      total (List.range (k+1)) (fun d =>
        z^d * total ((profiles X.length k).filter (fun v => decide (depth v = d))) (weightedMon X)) := by
  rw [weightedProduct_profiles]
  have h : ∀ v ∈ profiles X.length k, depth v ∈ List.range (k+1) := by
    intro v hv
    rw [List.mem_range]
    have hd := depth_le_excess v
    have hk := ((mem_profiles _ _ _).mp hv).2
    omega
  rw [← total_fibers _ _ depth _ List.nodup_range h]
  apply total_congr
  intro d _
  rw [← total_scale]
  apply total_congr
  intro v hv
  have he := of_decide_eq_true (List.mem_filter.mp hv).2
  simp [one_pow_rat, he]

theorem normalizedProduct_depths (X : List Rat) (z : Rat) (k : Nat)
    (h : ∀ x ∈ X, 1+x ≠ 0) (he : elementaryValue X ≠ 0) :
    normalizedProduct X z k = total (List.range (k+1)) (fun d => z^d * Cdepth X k d) := by
  have hp := normalized_depth_product X z k h
  rw [weightedProduct_depths] at hp
  unfold Cdepth
  have ht : total (List.range (k+1)) (fun d =>
      z^d * (total ((profiles X.length k).filter (fun v => decide (depth v = d))) (weightedMon X) / elementaryValue X)) =
      (total (List.range (k+1)) (fun d =>
        z^d * total ((profiles X.length k).filter (fun v => decide (depth v = d))) (weightedMon X))) / elementaryValue X := by
    rw [← total_div]
    apply total_congr
    intro d _
    simp only [Rat.div_def, Rat.mul_assoc]
  rw [ht, hp, Rat.mul_comm, Rat.mul_div_cancel he]

/-- Finite geometric truncation used in the regulated alphabet of §6.3.
The displayed identity has an exact remainder; it asserts no convergence. -/
def geometricSum (q : Rat) : Nat → Rat
  | 0 => 1
  | m+1 => 1 + q * geometricSum q m

theorem geometric_remainder (q : Rat) (m : Nat) :
    (1-q) * geometricSum q m = 1-q^(m+1) := by
  induction m with
  | zero => simp [geometricSum, Rat.pow_one]
  | succ m ih =>
    rw [geometricSum, Rat.pow_succ]
    grind

def regulatedCoeff (x s : Rat) (a : Nat) : Rat :=
  x^a / factorial a / (1+s*x)

theorem regulatedCoeff_truncation (x s : Rat) (a m : Nat)
    (h : 1+s*x ≠ 0) :
    regulatedCoeff x s a * (1-(- (s*x))^(m+1)) =
      (x^a / factorial a) * geometricSum (-(s*x)) m := by
  rw [← geometric_remainder]
  unfold regulatedCoeff
  have he : 1 - (-(s*x)) = 1+s*x := by grind
  rw [he, ← Rat.mul_assoc, Rat.div_mul_cancel h]

#print axioms normalizedProduct_depths
#print axioms geometric_remainder
#print axioms regulatedCoeff_truncation

end YoungLattice

namespace YoungLattice

/- The finite depth decomposition applied to the two distinct depth-two
families at excess four. -/
#guard Cdepth [1, 1/2, 1/3] 4 2 ==
  Cfamily [1, 1/2, 1/3] 4 [3,1] + Cfamily [1, 1/2, 1/3] 4 [2,2]
#guard Cfinite [1, 1/2, 1/3] 4 ==
  total (allReduced 4) (Cfamily [1, 1/2, 1/3] 4)
#guard (3 : Rat) * elementary [1,2,3] 3 == altConv (powerSum [1,2,3]) (elementary [1,2,3]) 3

#print axioms Cfamily_partition_sum
#print axioms Cdepth_above_excess
#print axioms normalized_diagonal

end YoungLattice

namespace YoungLattice

theorem segment_positive (s m : Nat) (hs : 0 < s) :
    ∀ x ∈ segment s m, 0 < x := by
  induction m generalizing s with
  | zero => simp [segment]
  | succ m ih =>
    intro x hx
    simp only [segment, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [Rat.div_def, Rat.one_mul, Rat.inv_pos]
      exact Rat.natCast_pos.mpr hs
    · exact ih (s+1) (by omega) x hx

theorem harmonic_factors_nonzero (n : Nat) :
    ∀ x ∈ harmonicAlphabet n, 1+x ≠ 0 := by
  intro x hx
  have hp := segment_positive 1 n (by decide) x hx
  grind

theorem harmonic_Cfinite (n k : Nat) :
    Cfinite (harmonicAlphabet n) k = normalizedProduct (harmonicAlphabet n) 1 k := by
  apply normalized_diagonal _ _ (harmonic_factors_nonzero n)
  rw [harmonic_elementaryValue]
  grind

#print axioms harmonic_Cfinite

end YoungLattice
