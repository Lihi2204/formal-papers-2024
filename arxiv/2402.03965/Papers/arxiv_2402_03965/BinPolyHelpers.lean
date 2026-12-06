module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Cyclic and BCH Codes whose Minimum Distance Equals their
   Maximum BCH bound", arXiv:2402.03965, https://arxiv.org/abs/2402.03965. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03965.MinDistanceBCH

/-!
# Binary Polynomial Helpers for Concrete Cyclic and BCH Examples

Helper definitions and lemmas for computing with sparse binary polynomials `binPoly S` over
`ZMod 2`, modular arithmetic via `binRem`, discrete Fourier transforms, and subcode distance
monotonicity used in `CyclicConstructions` and `BCHApplications`.
-/

public section

open TauCeti Finset Polynomial

namespace Papers.arxiv_2402_03965

section BinPolyHelpers

/-- Binary polynomial $\sum_{i \in S} X^i \in \mathbb{F}_2[X]$ associated to `S : Finset ℕ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def binPoly (S : Finset ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ S, (X : (ZMod 2)[X]) ^ i

/-- Defining equation for `binPoly`. -/
theorem binPoly_def (S : Finset ℕ) :
    binPoly S = ∑ i ∈ S, (X : (ZMod 2)[X]) ^ i := rfl

/-- Coefficient of `binPoly S` at degree `k`. -/
theorem coeff_binPoly (S : Finset ℕ) (k : ℕ) :
    (binPoly S).coeff k = if k ∈ S then 1 else 0 := by
  classical
  rw [binPoly_def]
  change (Polynomial.lcoeff (ZMod 2) k) (∑ i ∈ S, (X : (ZMod 2)[X]) ^ i) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_X_pow]
  by_cases hk : k ∈ S
  · simp [hk]
  · simp [hk]

/-- `binPoly S` has `natDegree < n` whenever every element of `S` is `< n` and `0 < n`. -/
theorem natDegree_binPoly_lt {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : ∀ i ∈ S, i < n) :
    (binPoly S).natDegree < n := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [binPoly_def] using hn
  | @insert a s ha ih =>
    rw [binPoly_def, Finset.sum_insert ha, ← binPoly_def]
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
      ((Polynomial.natDegree_X_pow_le a).trans_lt (hS a (Finset.mem_insert_self a s)))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)))

/-- For nonempty `S : Finset ℕ`, `(binPoly S).natDegree = S.sup id`. -/
theorem natDegree_binPoly_eq_sup {S : Finset ℕ} (hS : S.Nonempty) :
    (binPoly S).natDegree = S.sup id := by
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_mem_eq_sup S hS id
  refine le_antisymm ?_ ?_
  · exact Nat.lt_succ_iff.mp (natDegree_binPoly_lt (Nat.succ_pos (S.sup id)) fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_binPoly]
    simp only [hm_max, id_eq, hm, ↓reduceIte]
    decide

/-- `polyWeight (binPoly S) = S.card`. -/
theorem polyWeight_binPoly (S : Finset ℕ) : polyWeight (binPoly S) = S.card := by
  rw [polyWeight_def]
  congr 1
  ext k
  rw [Polynomial.mem_support_iff, coeff_binPoly]
  by_cases hk : k ∈ S <;> simp [hk]

/-- `polySupportZMod n (binPoly S)` when all exponents in `S` are `< n`. -/
theorem polySupportZMod_binPoly {n : ℕ} [NeZero n] {S : Finset ℕ} (hS : ∀ i ∈ S, i < n) :
    polySupportZMod n (binPoly S) = S.image (fun i : ℕ ↦ (i : ZMod n)) := by
  ext z
  rw [mem_polySupportZMod, coeff_binPoly, Finset.mem_image]
  constructor
  · intro hz
    have hmem : z.val ∈ S := by
      by_contra hnot
      simp [hnot] at hz
    exact ⟨z.val, hmem, ZMod.natCast_zmod_val z⟩
  · rintro ⟨i, hi, rfl⟩
    simp only [ZMod.val_natCast_of_lt (hS i hi), hi, ↓reduceIte]
    decide

/-- Decidable criterion for `binPoly S₁ * binPoly S₂ = binPoly S₃` in `(ZMod 2)[X]`. -/
theorem binPoly_mul_eq_binPoly_iff (S₁ S₂ S₃ : Finset ℕ) :
    binPoly S₁ * binPoly S₂ = binPoly S₃ ↔
      ∀ k ∈ Finset.range (S₁.sup id + S₂.sup id + S₃.sup id + 1),
        (((S₁ ×ˢ S₂).filter fun p ↦ p.1 + p.2 = k).card : ZMod 2) =
          if k ∈ S₃ then 1 else 0 := by
  have hmul_coeff : ∀ k : ℕ, (binPoly S₁ * binPoly S₂).coeff k =
      (((S₁ ×ˢ S₂).filter fun p ↦ p.1 + p.2 = k).card : ZMod 2) := fun k ↦ by
    have hprod : binPoly S₁ * binPoly S₂ =
        ∑ p ∈ S₁ ×ˢ S₂, (X : (ZMod 2)[X]) ^ (p.1 + p.2) := by
      rw [binPoly_def, binPoly_def, Finset.sum_mul]
      simp_rw [Finset.mul_sum, ← pow_add]
      rw [← Finset.sum_product']
    rw [hprod]
    change (Polynomial.lcoeff (ZMod 2) k) (∑ p ∈ S₁ ×ˢ S₂, (X : (ZMod 2)[X]) ^ (p.1 + p.2)) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_X_pow]
    simp_rw [eq_comm (a := k)]
    rw [Finset.sum_boole]
  constructor
  · intro h k _
    rw [← hmul_coeff k, ← coeff_binPoly S₃ k, h]
  · intro h
    ext k
    by_cases hk : k < S₁.sup id + S₂.sup id + S₃.sup id + 1
    · rw [hmul_coeff k, coeff_binPoly S₃ k]
      exact h k (Finset.mem_range.mpr hk)
    · have hk1 : ((S₁ ×ˢ S₂).filter fun p ↦ p.1 + p.2 = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        rintro ⟨i, j⟩ hij heq
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
        have hi' : i ≤ S₁.sup id := Finset.le_sup (f := id) hi
        have hj' : j ≤ S₂.sup id := Finset.le_sup (f := id) hj
        omega
      have hk3 : k ∉ S₃ := fun hmem ↦ by
        have hle : k ≤ S₃.sup id := Finset.le_sup (f := id) hmem
        omega
      rw [hmul_coeff k, hk1, Finset.card_empty, Nat.cast_zero, coeff_binPoly]
      simp only [hk3, ↓reduceIte]

/-- In `(ZMod 2)[X]`, `X ^ n - 1 = binPoly {n, 0}` for `0 < n`. -/
theorem X_pow_sub_one_eq_binPoly {n : ℕ} (hn : 0 < n) :
    (X ^ n - 1 : (ZMod 2)[X]) = binPoly {n, 0} := by
  ext k
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [sub_eq_add_neg, coeff_add, coeff_X_pow, coeff_neg, coeff_one, coeff_binPoly]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs with hkn hk0 hkmem <;> simp_all

/-- Shift modulo `X ^ n - 1` of `binPoly S` (with exponents `< n`). -/
theorem polyModXn_X_pow_mul_binPoly {n : ℕ} [NeZero n] (k : ℕ) {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < n) :
    polyModXn n (X ^ k * binPoly S) = binPoly (S.image fun i ↦ (i + k) % n) := by
  have hdeg1 : (polyModXn n (X ^ k * binPoly S)).natDegree < n := natDegree_polyModXn_lt _
  have hdeg2 : (binPoly (S.image fun i ↦ (i + k) % n)).natDegree < n :=
    natDegree_binPoly_lt (NeZero.pos n) fun r hr ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact Nat.mod_lt _ (NeZero.pos n)
  ext m
  by_cases hmn : m < n
  · let w : ZMod n := (m : ZMod n)
    have hw : w.val = m := ZMod.val_natCast_of_lt hmn
    rw [← hw, coeff_polyModXn_X_pow_mul k (natDegree_binPoly_lt (NeZero.pos n) hS) w,
      coeff_binPoly, coeff_binPoly, hw]
    congr 1
    refine propext ⟨fun hmem ↦ ?_, fun himg ↦ ?_⟩
    · refine Finset.mem_image.mpr ⟨(w - (k : ZMod n)).val, hmem, ?_⟩
      have hmod : ((w - (k : ZMod n)).val + k) % n = w.val := by
        rw [← ZMod.val_natCast]
        congr 1
        push_cast
        simp
      rwa [hw] at hmod
    · obtain ⟨i, hi, him⟩ := Finset.mem_image.mp himg
      have hcast : ((w - (k : ZMod n)).val : ZMod n) = (i : ZMod n) := by
        rw [ZMod.natCast_zmod_val]
        have him' : (((i + k) % n : ℕ) : ZMod n) = (m : ZMod n) := by rw [him]
        have h1 : (i : ZMod n) + (k : ZMod n) = w := by
          simpa [ZMod.natCast_val, w] using him'
        linear_combination -h1
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (hS i hi), ZMod.natCast_zmod_val] at hval
      simpa [hval] using hi
  · have hm1 : (polyModXn n (X ^ k * binPoly S)).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (hdeg1.trans_le (Nat.not_lt.mp hmn))
    have hm2 : (binPoly (S.image fun i ↦ (i + k) % n)).coeff m = 0 :=
      coeff_eq_zero_of_natDegree_lt (hdeg2.trans_le (Nat.not_lt.mp hmn))
    rw [hm1, hm2]

/-- Single reduction step for binary polynomials over `Finset ℕ`. -/
@[expose, nolint defsWithUnderscore]
def binStep (d : ℕ) (M A : Finset ℕ) : Finset ℕ :=
  if A = ∅ then ∅
  else
    let k := A.sup id
    if k < d then A
    else symmDiff A (M.image (· + (k - d)))

/-- Bounded-fuel Euclidean remainder on `Finset ℕ`. -/
@[expose, nolint defsWithUnderscore]
def binRemFuel (fuel d : ℕ) (M A : Finset ℕ) : Finset ℕ :=
  match fuel with
  | 0 => A
  | fuel + 1 => binRemFuel fuel d M (binStep d M A)

/-- Computable binary polynomial remainder of `binPoly A` modulo `binPoly M`. -/
@[expose, nolint defsWithUnderscore]
def binRem (M A : Finset ℕ) : Finset ℕ :=
  binRemFuel (A.sup id + 1) (M.sup id) M A

/-- Reduction of evaluating `(binPoly S).eval (α ^ j) - b` modulo `α ^ n = 1`. -/
@[expose, nolint defsWithUnderscore]
def binPowEvalSet (n : ℕ) (S : Finset ℕ) (j : ℕ) (b : ZMod 2) : Finset ℕ :=
  (Finset.range n).filter fun r ↦
    (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2) + (if r = 0 then b else 0)) = 1

theorem binPoly_symmDiff (A B : Finset ℕ) :
    binPoly (symmDiff A B) = binPoly A + binPoly B := by
  ext k
  simp only [coeff_add, coeff_binPoly, Finset.mem_symmDiff]
  by_cases ha : k ∈ A <;> by_cases hb : k ∈ B
  · simp only [ha, hb, ↓reduceIte, not_true_eq_false, and_false, or_self]
    decide
  · simp only [ha, hb, ↓reduceIte, not_false_eq_true, not_true_eq_false, and_true, false_and,
      or_false, add_zero]
  · simp only [ha, hb, ↓reduceIte, not_false_eq_true, not_true_eq_false, false_and, and_true,
      false_or, zero_add]
  · simp only [ha, hb, ↓reduceIte, not_false_eq_true, false_and, or_self, add_zero]

theorem binPoly_image_add (M : Finset ℕ) (s : ℕ) :
    binPoly (M.image (· + s)) = X ^ s * binPoly M := by
  rw [binPoly_def, binPoly_def, Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← pow_add, add_comm]

private lemma eval_binStep_eq {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {α : L} {M : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0) (d : ℕ) (A : Finset ℕ) :
    ((binPoly (binStep d M A)).map (algebraMap (ZMod 2) L)).eval α =
      ((binPoly A).map (algebraMap (ZMod 2) L)).eval α := by
  by_cases h0 : A = ∅
  · simp [binStep, h0, binPoly_def]
  · simp only [binStep, h0, ↓reduceIte]
    split_ifs with hk
    · rfl
    · rw [binPoly_symmDiff, binPoly_image_add, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, eval_add, eval_mul, hM, mul_zero, add_zero]

private lemma eval_binRemFuel_eq {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {α : L} {M : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (fuel d : ℕ) (A : Finset ℕ) :
    ((binPoly (binRemFuel fuel d M A)).map (algebraMap (ZMod 2) L)).eval α =
      ((binPoly A).map (algebraMap (ZMod 2) L)).eval α := by
  induction fuel generalizing A with
  | zero => rfl
  | succ fuel ih => rw [binRemFuel, ih, eval_binStep_eq hM]

/-- If `binRem M A = ∅` and `((binPoly M).map _).eval α = 0`,
then `((binPoly A).map _).eval α = 0`. -/
theorem eval_binPoly_eq_zero_of_binRem {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {α : L} {M A : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (hrem : binRem M A = ∅) :
    ((binPoly A).map (algebraMap (ZMod 2) L)).eval α = 0 := by
  have h := eval_binRemFuel_eq hM (A.sup id + 1) (M.sup id) A
  change ((binPoly (binRem M A)).map (algebraMap (ZMod 2) L)).eval α = _ at h
  rw [hrem, binPoly_def, Finset.sum_empty, Polynomial.map_zero, eval_zero] at h
  exact h.symm

/-- Evaluation of a finite sum of polynomials distributes over `Finset.sum`. -/
theorem poly_eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma eval_binPoly_pow_eq_of_evalSet_zero {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) {S : Finset ℕ}
    (j : ℕ) (b : ZMod 2)
    (h0 : ((binPoly (binPowEvalSet n S j b)).map (algebraMap (ZMod 2) L)).eval α = 0) :
    ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) = algebraMap (ZMod 2) L b := by
  have hchar2 : ∀ x : L, x + x = 0 := fun x ↦ by
    have h2 : algebraMap (ZMod 2) L (1 + 1) = 0 := by
      have : (1 + 1 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    rw [map_add, map_one] at h2
    calc x + x = (1 + 1 : L) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have heval_S : ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) =
      ∑ r ∈ Finset.range n,
        algebraMap (ZMod 2) L (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2)) *
          α ^ r := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X, ← pow_mul]
    have hmod_pow : ∀ i : ℕ, α ^ (j * i) = α ^ ((j * i) % n) := fun i ↦ by
      conv_lhs => rw [show j * i = (j * i) % n + n * ((j * i) / n)
        from (Nat.mod_add_div _ _).symm, pow_add, pow_mul, hα, one_pow, mul_one]
    simp_rw [hmod_pow]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range n)
      (g := fun i ↦ (j * i) % n) (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n)))
      (fun i ↦ α ^ ((j * i) % n))
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcongr : ∑ x ∈ S.filter (fun i ↦ (j * i) % n = r), α ^ ((j * x) % n) =
        ∑ _x ∈ S.filter (fun i ↦ (j * i) % n = r), α ^ r :=
      Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← map_natCast (algebraMap (ZMod 2) L)]
  have hsum_R : ((binPoly (binPowEvalSet n S j b)).map (algebraMap (ZMod 2) L)).eval α =
      ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) + algebraMap (ZMod 2) L b := by
    rw [heval_S, binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    have h0_mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (NeZero.pos n)
    have hsplit : ∑ r ∈ Finset.range n,
        algebraMap (ZMod 2) L (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2)) * α ^ r +
          algebraMap (ZMod 2) L b =
        ∑ r ∈ Finset.range n,
          algebraMap (ZMod 2) L (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2) +
            if r = 0 then b else 0) * α ^ r := by
      have hb_sum : ∑ r ∈ Finset.range n,
          algebraMap (ZMod 2) L (if r = 0 then b else 0) * α ^ r = algebraMap (ZMod 2) L b := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro r _ hr0; simp [hr0]
        · intro habs; exact absurd h0_mem habs
      rw [← hb_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_add, add_mul]
    rw [hsplit, binPowEvalSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2) +
        if r = 0 then b else 0) = 1
    · simp only [h1, ↓reduceIte, map_one, one_mul]
    · simp only [h1, ↓reduceIte]
      have hz2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      rw [hz2 _ h1, map_zero, zero_mul]
  rw [h0] at hsum_R
  calc ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j)
      = (((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) + algebraMap (ZMod 2) L b) +
          algebraMap (ZMod 2) L b := by
        rw [add_assoc, hchar2, add_zero]
    _ = algebraMap (ZMod 2) L b := by rw [← hsum_R, zero_add]

/-- If `binRem M (binPowEvalSet n S j b) = ∅`, then `(binPoly S).eval (α ^ j) = b` in `L`. -/
theorem eval_binPoly_pow_eq_of_binRem {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) {M S : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (j : ℕ) (b : ZMod 2) (hrem : binRem M (binPowEvalSet n S j b) = ∅) :
    ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) = algebraMap (ZMod 2) L b :=
  eval_binPoly_pow_eq_of_evalSet_zero hα j b (eval_binPoly_eq_zero_of_binRem hM hrem)

/-- If `binPowEvalSet n S j b = R` and `binPoly M * binPoly Q = binPoly R`, then
`(binPoly S).eval (α ^ j) = b` in `L`. -/
theorem eval_binPoly_pow_eq_of_factor {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) {M S Q R : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (j : ℕ) (b : ZMod 2) (hR : binPowEvalSet n S j b = R)
    (hmul : binPoly M * binPoly Q = binPoly R) :
    ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) = algebraMap (ZMod 2) L b := by
  refine eval_binPoly_pow_eq_of_evalSet_zero hα j b ?_
  rw [hR, ← hmul, Polynomial.map_mul, eval_mul, hM, zero_mul]

/-- Verification of `((binPoly S).map _).eval (α ^ j) = α ^ t` via `binRem`. -/
theorem eval_binPoly_pow_eq_pow_of_binRem {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) {M S : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (j t : ℕ) (hrem : binRem M (symmDiff (binPowEvalSet n S j 0) {t}) = ∅) :
    ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) = α ^ t := by
  have hchar2 : ∀ x : L, x + x = 0 := fun x ↦ by
    have h2 : algebraMap (ZMod 2) L (1 + 1) = 0 := by
      have : (1 + 1 : ZMod 2) = 0 := by decide
      rw [this, map_zero]
    rw [map_add, map_one] at h2
    calc x + x = (1 + 1 : L) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have h0 : ((binPoly (symmDiff (binPowEvalSet n S j 0) {t})).map
      (algebraMap (ZMod 2) L)).eval α = 0 := eval_binPoly_eq_zero_of_binRem hM hrem
  rw [binPoly_symmDiff, Polynomial.map_add, eval_add] at h0
  have heval_S : ((binPoly (binPowEvalSet n S j 0)).map (algebraMap (ZMod 2) L)).eval α =
      ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) := by
    rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
    simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X]
    have heval_orig : ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) =
        ∑ r ∈ Finset.range n,
          algebraMap (ZMod 2) L (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2)) *
            α ^ r := by
      rw [binPoly_def, Polynomial.map_sum, poly_eval_finset_sum]
      simp only [Polynomial.map_pow, Polynomial.map_X, eval_pow, eval_X, ← pow_mul]
      have hmod_pow : ∀ i : ℕ, α ^ (j * i) = α ^ ((j * i) % n) := fun i ↦ by
        conv_lhs => rw [show j * i = (j * i) % n + n * ((j * i) / n)
          from (Nat.mod_add_div _ _).symm, pow_add, pow_mul, hα, one_pow, mul_one]
      simp_rw [hmod_pow]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range n)
        (g := fun i ↦ (j * i) % n) (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n)))
        (fun i ↦ α ^ ((j * i) % n))
      rw [← hfib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcongr : ∑ x ∈ S.filter (fun i ↦ (j * i) % n = r), α ^ ((j * x) % n) =
          ∑ _x ∈ S.filter (fun i ↦ (j * i) % n = r), α ^ r :=
        Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, ← map_natCast (algebraMap (ZMod 2) L)]
    rw [heval_orig, binPowEvalSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases h1 : (((S.filter fun i ↦ (j * i) % n = r).card : ZMod 2) +
        if r = 0 then (0 : ZMod 2) else 0) = 1
    · simp only [h1, ↓reduceIte]
      simp only [ite_self, add_zero] at h1
      rw [h1, map_one, one_mul]
    · simp only [h1, ↓reduceIte]
      simp only [ite_self, add_zero] at h1
      have hz2 : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
      rw [hz2 _ h1, map_zero, zero_mul]
  have ht_eval : ((binPoly ({t} : Finset ℕ)).map (algebraMap (ZMod 2) L)).eval α = α ^ t := by
    simp [binPoly_def]
  rw [heval_S, ht_eval] at h0
  calc ((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j)
      = (((binPoly S).map (algebraMap (ZMod 2) L)).eval (α ^ j) + α ^ t) + α ^ t := by
        rw [add_assoc, hchar2, add_zero]
    _ = α ^ t := by rw [h0, zero_add]

/-- Verification of `dftPoly n α ((binPoly T).map _) = (binPoly S).map _` via `binRem`. -/
theorem dftPoly_binPoly_eq_of_binRem {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : α ^ n = 1) {M T S : Finset ℕ}
    (hM : ((binPoly M).map (algebraMap (ZMod 2) L)).eval α = 0)
    (hS : ∀ i ∈ S, i < n)
    (hrem : ∀ j ∈ Finset.range n,
      binRem M (binPowEvalSet n T j (if j ∈ S then 1 else 0)) = ∅) :
    dftPoly n α ((binPoly T).map (algebraMap (ZMod 2) L)) =
      (binPoly S).map (algebraMap (ZMod 2) L) := by
  ext j
  rw [coeff_dftPoly, Polynomial.coeff_map, coeff_binPoly]
  split_ifs with hjn hjS hjS
  · exact eval_binPoly_pow_eq_of_binRem hα hM j 1 (by
      simpa [hjS] using hrem j (Finset.mem_range.mpr hjn))
  · exact eval_binPoly_pow_eq_of_binRem hα hM j 0 (by
      simpa [hjS] using hrem j (Finset.mem_range.mpr hjn))
  · exact absurd (hS j hjS) hjn
  · simp

/-- Exact defining set `polyDefiningSet n α (g.map _)` from a verified subset of matching size. -/
theorem polyDefiningSet_map_eq_of_subset_of_card {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] {α : L} (hα : IsPrimitiveRoot α n) {g : (ZMod 2)[X]}
    (hg : g ∣ X ^ n - 1) {D : Finset (ZMod n)}
    (hsub : D ⊆ polyDefiningSet n α (g.map (algebraMap (ZMod 2) L)))
    (hcard : D.card = g.natDegree) :
    polyDefiningSet n α (g.map (algebraMap (ZMod 2) L)) = D := by
  have hgL : g.map (algebraMap (ZMod 2) L) ∣ (X ^ n - 1 : L[X]) := by
    simpa using Polynomial.map_dvd (algebraMap (ZMod 2) L) hg
  have hcard_def : (polyDefiningSet n α (g.map (algebraMap (ZMod 2) L))).card = g.natDegree := by
    rw [← natDegree_eq_card_polyDefiningSet_of_dvd_X_pow_sub_one hα hgL,
      Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) L).injective]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_def])).symm

/-- Membership of `idftPoly n α (polyModXn n (X ^ k * (binPoly S).map _))` in `(ZMod 2)[X]`
from cyclotomic-coset closure of the shifted support. -/
theorem idftPoly_polyModXn_X_pow_mul_binPoly_mem_range {L : Type*} [Field L] [Algebra (ZMod 2) L]
    {n : ℕ} [NeZero n] (hn : ((n : ℕ) : ZMod 2) ≠ 0) {α : L} (hα : IsPrimitiveRoot α n)
    {S : Finset ℕ} (hS : ∀ i ∈ S, i < n) (k : ℕ)
    (hcos : IsUnionOfCyclotomicCosets 2
      ((S.image fun i ↦ (i + k) % n).image fun i : ℕ ↦ (i : ZMod n))) :
    idftPoly n α (polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))) ∈
      Set.range (Polynomial.map (algebraMap (ZMod 2) L)) := by
  have hmon : (X ^ n - 1 : (ZMod 2)[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)
  have hf_bin : polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L)) =
      (binPoly (S.image fun i ↦ (i + k) % n)).map (algebraMap (ZMod 2) L) := by
    have hmap := Polynomial.map_modByMonic (algebraMap (ZMod 2) L) hmon (p := X ^ k * binPoly S)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sub, Polynomial.map_one] at hmap
    rw [← polyModXn_def, ← polyModXn_def] at hmap
    exact hmap.symm.trans (congrArg (Polynomial.map (algebraMap (ZMod 2) L))
      (polyModXn_X_pow_mul_binPoly k hS))
  have hS'_lt : ∀ i ∈ S.image (fun i ↦ (i + k) % n), i < n := fun i hi ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact Nat.mod_lt _ (NeZero.pos n)
  have hf_deg :
      (polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))).natDegree < n :=
    natDegree_polyModXn_lt _
  have hf_idem :
      hadamardMul n (polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L)))
        (polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))) =
      polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L)) := by
    rw [hf_bin]
    ext m
    rw [coeff_hadamardMul]
    by_cases hmn : m < n
    · simp only [hmn, ↓reduceIte, Polynomial.coeff_map, coeff_binPoly]
      split_ifs <;> simp
    · simp only [hmn, ↓reduceIte, Polynomial.coeff_map]
      rw [coeff_eq_zero_of_natDegree_lt
        ((natDegree_binPoly_lt (NeZero.pos n) hS'_lt).trans_le (Nat.not_lt.mp hmn)), map_zero]
  have hsupp :
      polySupportZMod n (polyModXn n (X ^ k * (binPoly S).map (algebraMap (ZMod 2) L))) =
        (S.image fun i ↦ (i + k) % n).image fun i : ℕ ↦ (i : ZMod n) := by
    rw [hf_bin]
    have h1 : polySupportZMod n ((binPoly (S.image fun i ↦ (i + k) % n)).map
        (algebraMap (ZMod 2) L)) =
        polySupportZMod n (binPoly (S.image fun i ↦ (i + k) % n)) := by
      ext z
      simp [mem_polySupportZMod, Polynomial.coeff_map]
    rw [h1, polySupportZMod_binPoly hS'_lt]
  refine idftPoly_mem_range_of_hadamardMul_self_of_isUnionOfCyclotomicCosets hn hα hf_deg hf_idem
    ?_
  rw [hsupp, ZMod.card 2]
  exact hcos

/-- Monotonicity of `hammingMinDist` under nontrivial subcode inclusion `C₀ ≤ C`. -/
theorem hammingMinDist_le_of_le {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {C₀ C : LinearCode F (Fin n)} (hbot : C₀ ≠ ⊥) (hle : C₀ ≤ C) :
    (C : Set (Fin n → F)).hammingMinDist ≤ (C₀ : Set (Fin n → F)).hammingMinDist := by
  have hnt : (C₀ : Set (Fin n → F)).Nontrivial := by
    rw [Set.nontrivial_iff_exists_ne C₀.zero_mem]
    exact (Submodule.ne_bot_iff _).mp hbot
  obtain ⟨x, hx, y, hy, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  let c := -x + y
  have hc₀ : c ∈ C₀ := C₀.add_mem (C₀.neg_mem hx) hy
  have hc_ne : c ≠ 0 := by
    intro h0; apply hxy; exact neg_add_eq_zero.mp h0
  rw [← hdist, hammingDist_eq_hammingNorm]
  exact Set.hammingMinDist_le_hammingNorm C.zero_mem (hle hc₀) hc_ne

/-- The indicator polynomial `indicatorPoly n S` over a commutative semiring is an idempotent for
`hadamardMul n`. -/
theorem hadamardMul_indicatorPoly_self {R : Type*} [CommSemiring R] {n : ℕ} [NeZero n]
    (S : Finset (ZMod n)) :
    hadamardMul n (indicatorPoly (R := R) n S) (indicatorPoly (R := R) n S) =
      indicatorPoly (R := R) n S := by
  ext k
  rw [coeff_hadamardMul]
  by_cases hkn : k < n
  · simp only [hkn, ↓reduceIte]
    let z : ZMod n := (k : ZMod n)
    have hz : z.val = k := ZMod.val_natCast_of_lt hkn
    rw [← hz, coeff_indicatorPoly_val]
    split_ifs <;> simp
  · simp only [hkn, ↓reduceIte]
    exact (coeff_eq_zero_of_natDegree_lt
      ((natDegree_indicatorPoly_lt S).trans_le (Nat.not_lt.mp hkn))).symm

end BinPolyHelpers

end Papers.arxiv_2402_03965
