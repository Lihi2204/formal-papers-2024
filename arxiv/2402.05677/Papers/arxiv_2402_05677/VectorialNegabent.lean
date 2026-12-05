module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BooleanBent4

import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Nyberg's Bound and Vectorial Bent-Negabent Functions

This module formalizes the vectorial bent, vectorial negabent, and vectorial bent-negabent
definitions, Nyberg's output-dimension bound, and the vectorial bent-negabent dimension bound and
Maiorana–McFarland affine-equivalence construction from Section 2 of Anbar, Kudin, Meidl, Pasalic,
and Polujan (`arXiv:2402.05677v1`).

## Main declarations

* `IsVectorialBent`, `IsVectorialNegabent`, `IsVectorialBentNegabent`: vectorial bent,
  negabent, and bent-negabent predicates, with `_def` and `@[simp, grind =]` `_iff` API lemmas.
* `nyberg_bound_of_isVectorialBent`: Nyberg's bound `r ≤ m` for any vectorial bent function
  `F : 𝔽₂^{2m} → 𝔽₂^r` (`1 ≤ m`).
* `vectorialBentNegabent_dim_le`: upper bound `k ≤ m - 1` for any vectorial bent-negabent
  function `F : 𝔽₂^{2m} → 𝔽₂^k` (`1 ≤ m`).
* `isMultivariateBent_maioranaMcFarland`, `isVectorialBentNegabent_comp_affine_of_s2Form_eq`,
  `exists_affineEquiv_isVectorialBentNegabent`, `exists_isVectorialBentNegabent_dim_sub_one`:
  Maiorana–McFarland bentness, universal affine-equivalence construction of vectorial
  bent-negabent functions attaining `k = m - 1`, existential corollary, and non-vacuity witness
  over `GaloisField 2 m` for every `m ≥ 2`.

## Source correspondence

* Section 2, `\label{kpppprop}` (lines 239–256): `IsVectorialBent`, `IsVectorialNegabent`,
  `IsVectorialBentNegabent`, `nyberg_bound_of_isVectorialBent`, `vectorialBentNegabent_dim_le`,
  `isMultivariateBent_maioranaMcFarland`, `isVectorialBentNegabent_comp_affine_of_s2Form_eq`,
  `exists_affineEquiv_isVectorialBentNegabent`, `exists_isVectorialBentNegabent_dim_sub_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

open Finset

private lemma zmod2_eq_zero_or_one_vec : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add_vec (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_vec a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_vec b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma real_neg_one_pow_zmod2_add_vec (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_vec a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_vec b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    (∑ k : Fin (2 * m), f k) =
      ∑ i : Fin m, (f ⟨i.val, by omega⟩ + f ⟨m + i.val, by omega⟩) := by
  have h1 : (∑ k : Fin (2 * m), f k) =
      ∑ k : Fin (2 * m), if hk : k.val < 2 * m then f ⟨k.val, hk⟩ else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  have h2 : (∑ i : Fin m, f ⟨i.val, by omega⟩) + (∑ i : Fin m, f ⟨m + i.val, by omega⟩) =
      (∑ i : Fin m, if hk : i.val < m then f ⟨i.val, by omega⟩ else 0) +
        (∑ i : Fin m, if hk : i.val < m then f ⟨m + i.val, by omega⟩ else 0) := by
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [h1, Fin.sum_univ_eq_sum_range (fun n ↦ if hk : n < 2 * m then f ⟨n, hk⟩ else 0)]
  conv_lhs => arg 1; rw [show 2 * m = m + m by omega]
  rw [Finset.sum_range_add, Finset.sum_add_distrib, h2,
    Fin.sum_univ_eq_sum_range (fun n ↦ if hk : n < m then f ⟨n, by omega⟩ else 0),
    Fin.sum_univ_eq_sum_range (fun n ↦ if hk : n < m then f ⟨m + n, by omega⟩ else 0)]
  congr 1 <;> refine Finset.sum_congr rfl fun n hn ↦ ?_
  · have hm : n < m := Finset.mem_range.mp hn
    have h2m : n < 2 * m := by omega
    simp [hm, h2m]
  · have hm : n < m := Finset.mem_range.mp hn
    have h2m : m + n < 2 * m := by omega
    simp [hm, h2m]

private lemma sum_neg_one_pow_dotProduct_eq_ite {n : ℕ} (v : Fin n → ZMod 2) :
    (∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val) =
      if v = 0 then (2 : ℝ) ^ n else 0 := by
  split_ifs with hv
  · subst hv
    simp [dotProduct]
  · have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hvi : v i = 1 := by
      rcases zmod2_eq_zero_or_one_vec (v i) with h0 | h1
      · exact absurd h0 hi
      · exact h1
    let e : Fin n → ZMod 2 := Pi.single i 1
    have hve : v ⬝ᵥ e = 1 := by simp [e, hvi]
    have hneg : (∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val) =
        -(∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val) := by
      calc (∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val)
          = ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ (x + e)).val :=
            (Equiv.sum_comp (Equiv.addRight e) _).symm
        _ = ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val * (-1 : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [dotProduct_add, hve, real_neg_one_pow_zmod2_add_vec, ZMod.val_one, pow_one]
        _ = -(∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (v ⬝ᵥ x).val) := by
            rw [← Finset.sum_mul, mul_neg_one]
    linarith

private lemma two_rpow_half_sq_vec (n : ℕ) : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma norm_eq_two_rpow_half_iff_sq_vec (z : ℂ) (n : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  refine ⟨fun h ↦ by rw [h, two_rpow_half_sq_vec], fun h ↦ ?_⟩
  have h1 : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := h.trans (two_rpow_half_sq_vec n).symm
  nlinarith [norm_nonneg z]

/-- A vectorial Boolean function `F : (Fin n → ZMod 2) → (Fin k → ZMod 2)` is *vectorial bent* if
every nonzero component `x ↦ a ⬝ᵥ F x` is bent. -/
def IsVectorialBent {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) : Prop :=
  ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateBent (fun x ↦ a ⬝ᵥ F x)

theorem isVectorialBent_def {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) :
    IsVectorialBent F =
      ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateBent (fun x ↦ a ⬝ᵥ F x) := rfl

@[simp, grind =]
theorem isVectorialBent_iff {n k : ℕ} {F : (Fin n → ZMod 2) → (Fin k → ZMod 2)} :
    IsVectorialBent F ↔
      ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateBent (fun x ↦ a ⬝ᵥ F x) := Iff.rfl

/-- A vectorial Boolean function `F : (Fin n → ZMod 2) → (Fin k → ZMod 2)` is *vectorial negabent*
if every nonzero component `x ↦ a ⬝ᵥ F x` is negabent. -/
def IsVectorialNegabent {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) : Prop :=
  ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateNegabent (fun x ↦ a ⬝ᵥ F x)

theorem isVectorialNegabent_def {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) :
    IsVectorialNegabent F =
      ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateNegabent (fun x ↦ a ⬝ᵥ F x) := rfl

@[simp, grind =]
theorem isVectorialNegabent_iff {n k : ℕ} {F : (Fin n → ZMod 2) → (Fin k → ZMod 2)} :
    IsVectorialNegabent F ↔
      ∀ a : Fin k → ZMod 2, a ≠ 0 → IsMultivariateNegabent (fun x ↦ a ⬝ᵥ F x) := Iff.rfl

/-- A vectorial Boolean function `F : (Fin n → ZMod 2) → (Fin k → ZMod 2)` is *vectorial
bent-negabent* if every nonzero component `x ↦ a ⬝ᵥ F x` is both bent and negabent. -/
def IsVectorialBentNegabent {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) : Prop :=
  IsVectorialBent F ∧ IsVectorialNegabent F

theorem isVectorialBentNegabent_def {n k : ℕ} (F : (Fin n → ZMod 2) → (Fin k → ZMod 2)) :
    IsVectorialBentNegabent F = (IsVectorialBent F ∧ IsVectorialNegabent F) := rfl

@[simp, grind =]
theorem isVectorialBentNegabent_iff {n k : ℕ} {F : (Fin n → ZMod 2) → (Fin k → ZMod 2)} :
    IsVectorialBentNegabent F ↔ IsVectorialBent F ∧ IsVectorialNegabent F := Iff.rfl

private lemma walshZero_int_eq_pm_two_pow {m : ℕ} {g : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hg : IsMultivariateBent g) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      (∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (g x).val) = ε * (2 : ℤ) ^ m := by
  have hb := hg 0
  rw [norm_eq_two_rpow_half_iff_sq_vec, ← ofReal_multivariateWalshReal, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hb
  have hcast : (multivariateWalshReal g 0 : ℝ) =
      ((∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (g x).val : ℤ) : ℝ) := by
    rw [multivariateWalshReal_def]
    simp [dotProduct]
  rw [hcast] at hb
  have hz : (∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (g x).val) ^ 2 = ((2 : ℤ) ^ m) ^ 2 := by
    have hb' : ((∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (g x).val : ℤ) : ℝ) ^ 2 =
        (((2 : ℤ) ^ m : ℤ) : ℝ) ^ 2 := by
      rw [hb]; push_cast; rw [← pow_mul, mul_comm m 2]
    exact_mod_cast hb'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hpos | hneg
  · exact ⟨1, Or.inl rfl, by simpa using hpos⟩
  · exact ⟨-1, Or.inr rfl, by simpa using hneg⟩

private lemma nyberg_bound_succ {m : ℕ} (hm : 1 ≤ m)
    (H : (Fin (2 * m) → ZMod 2) → (Fin (m + 1) → ZMod 2))
    (hH : IsVectorialBent H) : False := by
  let N₀ : ℤ := (#(Finset.univ.filter fun x : Fin (2 * m) → ZMod 2 ↦ H x = 0) : ℤ)
  have hchar : ∀ x : Fin (2 * m) → ZMod 2,
      (∑ u : Fin (m + 1) → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ H x).val) =
        if H x = 0 then (2 : ℤ) ^ (m + 1) else 0 := fun x ↦ by
    have hr := sum_neg_one_pow_dotProduct_eq_ite (H x)
    simp_rw [dotProduct_comm] at hr
    have hcast : ((∑ u : Fin (m + 1) → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ H x).val : ℤ) : ℝ) =
        ∑ u : Fin (m + 1) → ZMod 2, (-1 : ℝ) ^ (u ⬝ᵥ H x).val := by simp
    by_cases hx : H x = 0
    · simp only [hx, ↓reduceIte] at hr ⊢
      rw [hx] at hcast
      exact_mod_cast hcast.trans hr
    · simp only [hx, ↓reduceIte] at hr ⊢
      exact_mod_cast hcast.trans hr
  have hsum_N : (2 : ℤ) ^ (m + 1) * N₀ =
      ∑ u : Fin (m + 1) → ZMod 2, ∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ H x).val := by
    rw [Finset.sum_comm]
    simp_rw [hchar]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      mul_comm _ ((2 : ℤ) ^ (m + 1))]
  choose ε hε_pm hε_eq using fun u (hu : u ≠ (0 : Fin (m + 1) → ZMod 2)) ↦
    walshZero_int_eq_pm_two_pow (hH u hu)
  have h0_term : (∑ x : Fin (2 * m) → ZMod 2,
      (-1 : ℤ) ^ ((0 : Fin (m + 1) → ZMod 2) ⬝ᵥ H x).val) = (2 : ℤ) ^ (2 * m) := by
    simp [dotProduct, ZMod.card, Fintype.card_fin]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1) → ZMod 2)), h0_term] at hsum_N
  let S : ℤ := ∑ u ∈ Finset.univ.erase (0 : Fin (m + 1) → ZMod 2),
    if hu : u = 0 then 0 else ε u hu
  have htail : (∑ u ∈ Finset.univ.erase (0 : Fin (m + 1) → ZMod 2),
      ∑ x : Fin (2 * m) → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ H x).val) = S * (2 : ℤ) ^ m := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
    simp only [hu0, ↓reduceDIte]
    exact hε_eq u hu0
  rw [htail, pow_succ', show (2 : ℤ) ^ (2 * m) = (2 : ℤ) ^ m * (2 : ℤ) ^ m by
    rw [← pow_add, show m + m = 2 * m by omega]] at hsum_N
  have hpos2m : (0 : ℤ) < (2 : ℤ) ^ m := by positivity
  have hdiv : 2 * N₀ = (2 : ℤ) ^ m + S := by
    apply mul_left_cancel₀ hpos2m.ne'
    linarith
  have hS_odd : Odd S := by
    have hmod : ∀ u ∈ Finset.univ.erase (0 : Fin (m + 1) → ZMod 2),
        (if hu : u = 0 then (0 : ℤ) else ε u hu) % 2 = 1 := fun u hu ↦ by
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      simp only [hu0, ↓reduceDIte]
      rcases hε_pm u hu0 with h1 | hm1
      · rw [h1]; decide
      · rw [hm1]; decide
    have hcard_erase : #(Finset.univ.erase (0 : Fin (m + 1) → ZMod 2)) = 2 ^ (m + 1) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin]
    have hSmod : S % 2 = ((2 ^ (m + 1) - 1 : ℕ) : ℤ) % 2 := by
      dsimp only [S]
      rw [Finset.sum_int_mod, Finset.sum_congr rfl hmod, Finset.sum_const, hcard_erase,
        nsmul_eq_mul, mul_one]
    have hodd_nat : (2 ^ (m + 1) - 1) % 2 = 1 := by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have hge : 2 ≤ 2 ^ (m + 1) := by
        rw [hpow]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      omega
    rw [Int.odd_iff, hSmod]
    exact_mod_cast hodd_nat
  have h2m_even : Even ((2 : ℤ) ^ m) := by
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    rw [pow_succ']
    exact even_two_mul _
  have hodd_rhs : Odd ((2 : ℤ) ^ m + S) := h2m_even.add_odd hS_odd
  rw [← hdiv] at hodd_rhs
  exact Int.not_even_iff_odd.mpr hodd_rhs (even_two_mul N₀)

/-- **Nyberg's bound**: if `1 ≤ m` and `F : (Fin (2 * m) → ZMod 2) → (Fin r → ZMod 2)` is
vectorial bent, then `r ≤ m`. -/
theorem nyberg_bound_of_isVectorialBent {m r : ℕ} (hm : 1 ≤ m)
    {F : (Fin (2 * m) → ZMod 2) → (Fin r → ZMod 2)} (hF : IsVectorialBent F) :
    r ≤ m := by
  by_contra hr
  have hle : m + 1 ≤ r := by omega
  let H : (Fin (2 * m) → ZMod 2) → (Fin (m + 1) → ZMod 2) :=
    fun x i ↦ F x ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  refine nyberg_bound_succ hm H fun a ha ↦ ?_
  let a' : Fin r → ZMod 2 := fun j ↦ if hj : j.val < m + 1 then a ⟨j.val, hj⟩ else 0
  have ha' : a' ≠ 0 := by
    intro h0
    apply ha
    ext i
    have hi := congr_fun h0 ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
    simp only [a', i.isLt, ↓reduceDIte, Pi.zero_apply] at hi
    exact hi
  have hcomp : (fun x ↦ a ⬝ᵥ H x) = (fun x ↦ a' ⬝ᵥ F x) := by
    ext x
    simp only [dotProduct, H, a']
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image
      fun i : Fin (m + 1) ↦ (⟨i.val, lt_of_lt_of_le i.isLt hle⟩ : Fin r)))]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [i.isLt]
      · intro i _ j _ hij
        ext; exact Fin.mk.inj hij
    · intro j _ hj
      have hnot : ¬ j.val < m + 1 := fun hlt ↦
        hj (Finset.mem_image.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
  rw [hcomp]
  exact hF a' ha'

/-- If `1 ≤ m` and `F : (Fin (2 * m) → ZMod 2) → (Fin k → ZMod 2)` is vectorial bent-negabent,
then `k ≤ m - 1`. -/
theorem vectorialBentNegabent_dim_le {m k : ℕ} (hm : 1 ≤ m)
    {F : (Fin (2 * m) → ZMod 2) → (Fin k → ZMod 2)} (hF : IsVectorialBentNegabent F) :
    k ≤ m - 1 := by
  let s : (Fin (2 * m) → ZMod 2) → ZMod 2 := s2Form (fun _ ↦ 1)
  have hs_bent : IsMultivariateBent s := by
    obtain ⟨A, u, hA⟩ := exists_linearEquiv_s2Form_ones_eq_hyperbolicForm m
    have hhyp : IsMultivariateBent (hyperbolicForm (m := m)) := by
      rw [isMultivariateBent_iff]
      intro b
      let b₁ : Fin m → ZMod 2 := fun i ↦ b ⟨i.val, by omega⟩
      let b₂ : Fin m → ZMod 2 := fun i ↦ b ⟨m + i.val, by omega⟩
      have hsum : multivariateWalsh (hyperbolicForm (m := m)) b =
          ((2 : ℝ) ^ m : ℂ) * (-1 : ℂ) ^ (b₁ ⬝ᵥ b₂).val := by
        rw [multivariateWalsh_def, ← (splitTwoMulEquiv m).symm.toEquiv.sum_comp,
          Fintype.sum_prod_type]
        have hterm : ∀ u v : Fin m → ZMod 2,
            hyperbolicForm ((splitTwoMulEquiv m).symm (u, v)) +
              b ⬝ᵥ ((splitTwoMulEquiv m).symm (u, v)) =
            (u + b₂) ⬝ᵥ (v + b₁) + b₁ ⬝ᵥ b₂ := fun u v ↦ by
          have hhyp_uv : hyperbolicForm ((splitTwoMulEquiv m).symm (u, v)) = u ⬝ᵥ v := by
            rw [hyperbolicForm_def, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : (splitTwoMulEquiv m).symm (u, v) ⟨i.val, by omega⟩ = u i := by
              change (if hk : i.val < m then u ⟨i.val, hk⟩ else v _) = u i
              simp [i.isLt]
            have h2 : (splitTwoMulEquiv m).symm (u, v) ⟨m + i.val, by omega⟩ = v i := by
              change (if hk : m + i.val < m then u _ else v ⟨m + i.val - m, _⟩) = v i
              split_ifs with hk
              · omega
              · congr 1; ext; simp
            rw [h1, h2]
          have hdot_uv : b ⬝ᵥ ((splitTwoMulEquiv m).symm (u, v)) = b₁ ⬝ᵥ u + b₂ ⬝ᵥ v := by
            rw [dotProduct, dotProduct, dotProduct, sum_fin_two_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h1 : (splitTwoMulEquiv m).symm (u, v) ⟨i.val, by omega⟩ = u i := by
              change (if hk : i.val < m then u ⟨i.val, hk⟩ else v _) = u i
              simp [i.isLt]
            have h2 : (splitTwoMulEquiv m).symm (u, v) ⟨m + i.val, by omega⟩ = v i := by
              change (if hk : m + i.val < m then u _ else v ⟨m + i.val - m, _⟩) = v i
              split_ifs with hk
              · omega
              · congr 1; ext; simp
            simp only [h1, h2, b₁, b₂]
          have hz2 : ∀ z : ZMod 2, z * 2 = 0 := by decide
          rw [hhyp_uv, hdot_uv, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_comm u b₁, dotProduct_comm b₂ b₁]
          ring_nf
          rw [hz2, add_zero]
        simp_rw [LinearEquiv.coe_toEquiv, hterm, neg_one_pow_zmod2_add_vec, ← Finset.sum_mul]
        have hinner : ∀ u : Fin m → ZMod 2,
            (∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ ((u + b₂) ⬝ᵥ (v + b₁)).val) =
              if u + b₂ = 0 then (2 : ℂ) ^ m else 0 := fun u ↦ by
          have hshift :
              (∑ v : Fin m → ZMod 2, (-1 : ℂ) ^ ((u + b₂) ⬝ᵥ (v + b₁)).val) =
                ∑ y : Fin m → ZMod 2, (-1 : ℂ) ^ ((u + b₂) ⬝ᵥ y).val :=
            Equiv.sum_comp (Equiv.addRight b₁)
              (fun y : Fin m → ZMod 2 ↦ (-1 : ℂ) ^ ((u + b₂) ⬝ᵥ y).val)
          rw [hshift]
          have hr := sum_neg_one_pow_dotProduct_eq_ite (u + b₂)
          have hcast : ((∑ y : Fin m → ZMod 2, (-1 : ℝ) ^ ((u + b₂) ⬝ᵥ y).val : ℝ) : ℂ) =
              ∑ y : Fin m → ZMod 2, (-1 : ℂ) ^ ((u + b₂) ⬝ᵥ y).val := by simp
          rw [← hcast, hr]
          split_ifs <;> simp
        simp_rw [hinner]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
        have hcard1 : #(Finset.univ.filter fun u : Fin m → ZMod 2 ↦ u + b₂ = 0) = 1 := by
          rw [Finset.card_eq_one]
          refine ⟨b₂, ?_⟩
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hu ↦ funext fun i ↦ CharTwo.add_eq_zero.mp (congr_fun hu i),
            fun hu ↦ funext fun i ↦ ?_⟩
          rw [hu, Pi.add_apply, Pi.zero_apply]
          exact CharTwo.add_self_eq_zero (b₂ i)
        rw [hcard1]; simp
      rw [hsum, norm_mul]
      simp only [norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_real,
        Real.norm_ofNat]
      have hexp : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hfun : s = fun x ↦ hyperbolicForm (A x + 0) + u ⬝ᵥ x + 0 := by
      ext x; simp [s, hA x]
    rw [hfun]
    exact hhyp.comp_affine A 0 u 0
  let Ftilde : (Fin (2 * m) → ZMod 2) → (Fin (k + 1) → ZMod 2) :=
    fun x ↦ Fin.snoc (F x) (s x)
  have hFtilde : IsVectorialBent Ftilde := by
    intro a ha
    let a₀ : Fin k → ZMod 2 := a ∘ Fin.castSucc
    let c : ZMod 2 := a (Fin.last k)
    have hcomp : (fun x ↦ a ⬝ᵥ Ftilde x) = (fun x ↦ a₀ ⬝ᵥ F x + c * s x) := by
      ext x
      simp [Ftilde, dotProduct, Fin.sum_univ_castSucc, a₀, c, mul_comm]
    rw [hcomp]
    rcases zmod2_eq_zero_or_one_vec c with hc0 | hc1
    · have ha₀ : a₀ ≠ 0 := by
        intro h0
        apply ha
        ext i
        refine Fin.lastCases hc0 (fun j ↦ congr_fun h0 j) i
      simpa [hc0] using hF.1 a₀ ha₀
    · by_cases ha₀ : a₀ = 0
      · simpa [hc1, ha₀] using hs_bent
      · have hneg := hF.2 a₀ ha₀
        rw [isMultivariateNegabent_iff,
          isMultivariateBent4_iff_isMultivariateBent_add_s2Form (even_two_mul m)] at hneg
        simpa [hc1, s] using hneg
  have hbound := nyberg_bound_of_isVectorialBent hm hFtilde
  omega

/-- Every Maiorana–McFarland function `(x, y) ↦ Tr(x * π(y)) + ρ(y)` with `π : E → E` bijective
and `ρ : E → ZMod 2` arbitrary is bent when transferred via `traceDualPairEquiv hm`. -/
theorem isMultivariateBent_maioranaMcFarland
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    {π : E → E} (hπ : Function.Bijective π) (ρ : E → ZMod 2) :
    IsMultivariateBent
      (fun z : Fin (2 * m) → ZMod 2 ↦
        let p := traceDualPairEquiv hm z
        Algebra.trace (ZMod 2) E (p.1 * π p.2) + ρ p.2) := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  rw [isMultivariateBent_iff]
  intro b
  let bas := Module.finBasisOfFinrankEq (ZMod 2) E hm
  let bas' := (Algebra.traceForm (ZMod 2) E).dualBasis
    (_root_.traceForm_nondegenerate (ZMod 2) E) bas
  let u₁ : E := ∑ i : Fin m, b ⟨i.val, by omega⟩ • bas' i
  let u₂ : E := ∑ i : Fin m, b ⟨m + i.val, by omega⟩ • bas i
  have hsum :
      multivariateWalsh
        (fun z : Fin (2 * m) → ZMod 2 ↦
          let p := traceDualPairEquiv hm z
          Algebra.trace (ZMod 2) E (p.1 * π p.2) + ρ p.2) b =
        (2 : ℂ) ^ m * (-1 : ℂ) ^ (ρ ((Equiv.ofBijective π hπ).symm u₁) +
          Algebra.trace (ZMod 2) E (u₂ * (Equiv.ofBijective π hπ).symm u₁)).val := by
    rw [multivariateWalsh_def, ← (traceDualPairEquiv hm).symm.toEquiv.sum_comp,
      Fintype.sum_prod_type]
    have hdot : ∀ p : E × E, b ⬝ᵥ (traceDualPairEquiv hm).symm p =
        Algebra.trace (ZMod 2) E (u₁ * p.1 + u₂ * p.2) := fun p ↦ by
      set z := (traceDualPairEquiv hm).symm p
      have hp : traceDualPairEquiv hm z = p := (traceDualPairEquiv hm).apply_symm_apply p
      rw [← hp, traceDualPairEquiv_def]
      dsimp only [u₁, u₂]
      have htr1 : Algebra.trace (ZMod 2) E
          ((∑ i : Fin m, b ⟨i.val, by omega⟩ • bas' i) *
            (∑ j : Fin m, z ⟨j.val, by omega⟩ • bas j)) =
          ∑ i : Fin m, b ⟨i.val, by omega⟩ * z ⟨i.val, by omega⟩ := by
        rw [Finset.sum_mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        have hpair (j : Fin m) :
            Algebra.trace (ZMod 2) E
                ((b ⟨i.val, by omega⟩ • bas' i) * (z ⟨j.val, by omega⟩ • bas j)) =
              if i = j then b ⟨i.val, by omega⟩ * z ⟨i.val, by omega⟩ else 0 := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul,
            smul_eq_mul, smul_eq_mul, mul_comm (bas' i) (bas j),
            ← Algebra.traceForm_apply (ZMod 2),
            LinearMap.BilinForm.apply_dualBasis_right (_root_.traceForm_nondegenerate (ZMod 2) E)
              (Algebra.traceForm_isSymm (ZMod 2)) bas j i]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        simp_rw [hpair]
        simp
      have htr2 : Algebra.trace (ZMod 2) E
          ((∑ i : Fin m, b ⟨m + i.val, by omega⟩ • bas i) *
            (∑ j : Fin m, z ⟨m + j.val, by omega⟩ • bas' j)) =
          ∑ i : Fin m, b ⟨m + i.val, by omega⟩ * z ⟨m + i.val, by omega⟩ := by
        rw [Finset.sum_mul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_sum]
        have hpair (j : Fin m) :
            Algebra.trace (ZMod 2) E
                ((b ⟨m + i.val, by omega⟩ • bas i) * (z ⟨m + j.val, by omega⟩ • bas' j)) =
              if i = j then b ⟨m + i.val, by omega⟩ * z ⟨m + i.val, by omega⟩ else 0 := by
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul,
            smul_eq_mul, smul_eq_mul, ← Algebra.traceForm_apply (ZMod 2),
            LinearMap.BilinForm.apply_dualBasis_right (_root_.traceForm_nondegenerate (ZMod 2) E)
              (Algebra.traceForm_isSymm (ZMod 2)) bas i j]
          split_ifs with h1
          · subst h1; ring
          · ring
        simp_rw [hpair]
        simp
      rw [map_add, htr1, htr2, dotProduct, sum_fin_two_mul m fun k ↦ b k * z k,
        Finset.sum_add_distrib]
    simp only [LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply, hdot]
    have hinner : ∀ y : E,
        (∑ x : E,
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (x * π y) + ρ y +
            Algebra.trace (ZMod 2) E (u₁ * x + u₂ * y)).val) =
          if π y = u₁ then
            (2 : ℂ) ^ m * (-1 : ℂ) ^ (ρ y + Algebra.trace (ZMod 2) E (u₂ * y)).val
          else 0 := fun y ↦ by
      have hpt : ∀ x : E,
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (x * π y) + ρ y +
            Algebra.trace (ZMod 2) E (u₁ * x + u₂ * y)).val =
            (-1 : ℂ) ^ (ρ y + Algebra.trace (ZMod 2) E (u₂ * y)).val *
              (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (x * (π y + u₁))).val := fun x ↦ by
        rw [← neg_one_pow_zmod2_add_vec]
        congr 2
        have hlin : Algebra.trace (ZMod 2) E (x * π y) +
            Algebra.trace (ZMod 2) E (u₁ * x + u₂ * y) =
            Algebra.trace (ZMod 2) E (u₂ * y) + Algebra.trace (ZMod 2) E (x * (π y + u₁)) := by
          rw [← map_add, ← map_add]
          congr 1; ring
        linear_combination hlin
      simp_rw [hpt, ← Finset.mul_sum]
      by_cases hy : π y = u₁
      · simp only [hy, ↓reduceIte, CharTwo.add_self_eq_zero, mul_zero, map_zero, ZMod.val_zero,
          pow_zero, Finset.sum_const, Finset.card_univ, card_eq_two_pow_finrank, hm, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        ring
      · simp only [hy, ↓reduceIte]
        have hne : π y + u₁ ≠ 0 := fun h0 ↦ hy (CharTwo.add_eq_zero.mp h0)
        obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) 1
        let x₁ : E := a * (π y + u₁)⁻¹
        have hx₁ : Algebra.trace (ZMod 2) E (x₁ * (π y + u₁)) = 1 := by
          dsimp only [x₁]; rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, ha]
        set S : ℂ := ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (x * (π y + u₁))).val
        have hneg : S = -S := by
          calc S = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((x + x₁) * (π y + u₁))).val :=
                (Equiv.sum_comp (Equiv.addRight x₁) _).symm
            _ = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (x * (π y + u₁))).val * (-1 : ℂ) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [add_mul, map_add, neg_one_pow_zmod2_add_vec, hx₁, ZMod.val_one, pow_one]
            _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
        have hS0 : S = 0 :=
          (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * S = 0)).resolve_left two_ne_zero
        rw [hS0, mul_zero]
    rw [Finset.sum_comm]
    simp_rw [hinner]
    let eπ : E ≃ E := Equiv.ofBijective π hπ
    rw [Finset.sum_eq_single (eπ.symm u₁)]
    · have happ : π (eπ.symm u₁) = u₁ := eπ.apply_symm_apply u₁
      simp only [happ, ↓reduceIte, eπ]
    · intro y _ hy
      have hne : π y ≠ u₁ := fun h ↦ hy (eπ.injective (h.trans (eπ.apply_symm_apply u₁).symm))
      simp only [hne, ↓reduceIte]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hsum, norm_mul]
  simp only [norm_pow, norm_neg, norm_one, one_pow, mul_one, hnorm2]
  have hexp : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

/-- If `a₁, …, a_{m-1} ∈ E` are `𝔽₂`-linearly independent with `1 ∉ span_{𝔽₂}(a₁, …, a_{m-1})`,
and `A ∈ GL(2m, 𝔽₂)`, `b, u ∈ 𝔽₂^{2m}`, `e ∈ 𝔽₂` satisfy
`s₂^1(x) = μ(A x + b) + u · x + e` for all `x ∈ 𝔽₂^{2m}`, then the Maiorana–McFarland function
`F'(z)_i = Tr(p₁ (aᵢ p₂)) + ρᵢ(p₂)` (`p = traceDualPairEquiv hm z`) satisfies
`IsVectorialBentNegabent (fun z ↦ F' (A z + b))`. -/
theorem isVectorialBentNegabent_comp_affine_of_s2Form_eq
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    (a : Fin (m - 1) → E) (ha_ind : LinearIndependent (ZMod 2) a)
    (ha_one : (1 : E) ∉ Submodule.span (ZMod 2) (Set.range a))
    (ρ : Fin (m - 1) → E → ZMod 2)
    (A : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
    (b u : Fin (2 * m) → ZMod 2) (e : ZMod 2)
    (hA : ∀ x : Fin (2 * m) → ZMod 2,
      s2Form (fun _ ↦ 1) x = hyperbolicForm (A x + b) + u ⬝ᵥ x + e) :
    let F' : (Fin (2 * m) → ZMod 2) → (Fin (m - 1) → ZMod 2) := fun z i ↦
      let p := traceDualPairEquiv hm z
      Algebra.trace (ZMod 2) E (p.1 * (a i * p.2)) + ρ i p.2
    IsVectorialBentNegabent (fun z ↦ F' (A z + b)) := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  intro F'
  have hcomp_bent : ∀ (c : Fin (m - 1) → ZMod 2) (hc : c ≠ 0),
      IsMultivariateBent (fun z ↦ c ⬝ᵥ F' z) := fun c hc ↦ by
    let α : E := ∑ i : Fin (m - 1), c i • a i
    have hα_ne : α ≠ 0 := by
      intro h0
      apply hc
      ext i
      exact Fintype.linearIndependent_iff.mp ha_ind c h0 i
    let ρc : E → ZMod 2 := fun y ↦ ∑ i : Fin (m - 1), c i * ρ i y
    have heq : (fun z ↦ c ⬝ᵥ F' z) =
        fun z ↦ let p := traceDualPairEquiv hm z
          Algebra.trace (ZMod 2) E (p.1 * (α * p.2)) + ρc p.2 := by
      ext z
      simp only [dotProduct, F', α, ρc, Finset.sum_mul, Finset.mul_sum, map_sum,
        mul_add, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : (traceDualPairEquiv hm z).1 * (c i • a i * (traceDualPairEquiv hm z).2) =
          c i • ((traceDualPairEquiv hm z).1 * (a i * (traceDualPairEquiv hm z).2)) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [hmul, LinearMap.map_smul, smul_eq_mul]
    rw [heq]
    exact isMultivariateBent_maioranaMcFarland hm
      ((mul_right_injective₀ hα_ne).bijective_of_finite) ρc
  have hG_bent : IsVectorialBent (fun z ↦ F' (A z + b)) := fun c hc ↦ by
    have h1 := (hcomp_bent c hc).comp_affine A b 0 0
    have heq : (fun z ↦ c ⬝ᵥ F' (A z + b)) =
        (fun z ↦ (fun w ↦ c ⬝ᵥ F' w) (A z + b) + (0 : Fin (2 * m) → ZMod 2) ⬝ᵥ z + 0) := by
      ext z; simp
    rw [heq]
    exact h1
  have hG_negabent : IsVectorialNegabent (fun z ↦ F' (A z + b)) := fun c hc ↦ by
    rw [isMultivariateNegabent_iff,
      isMultivariateBent4_iff_isMultivariateBent_add_s2Form (even_two_mul m)]
    let α : E := ∑ i : Fin (m - 1), c i • a i
    have hα_mem : α ∈ Submodule.span (ZMod 2) (Set.range a) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hα1_ne : α + 1 ≠ 0 := by
      intro h0
      have hα1 : α = 1 := CharTwo.add_eq_zero.mp h0
      exact ha_one (hα1 ▸ hα_mem)
    let ρc : E → ZMod 2 := fun y ↦ ∑ i : Fin (m - 1), c i * ρ i y
    let base : (Fin (2 * m) → ZMod 2) → ZMod 2 := fun y ↦
      let p := traceDualPairEquiv hm y
      Algebra.trace (ZMod 2) E (p.1 * ((α + 1) * p.2)) + ρc p.2
    have hbase_bent : IsMultivariateBent base :=
      isMultivariateBent_maioranaMcFarland hm
        ((mul_right_injective₀ hα1_ne).bijective_of_finite) ρc
    have hfun : (fun z ↦ c ⬝ᵥ F' (A z + b) + s2Form (fun _ ↦ 1) z) =
        (fun z ↦ base (A z + b) + u ⬝ᵥ z + e) := by
      ext z
      rw [hA z]
      dsimp only [base]
      have hlin : c ⬝ᵥ F' (A z + b) =
          Algebra.trace (ZMod 2) E
            ((traceDualPairEquiv hm (A z + b)).1 * (α * (traceDualPairEquiv hm (A z + b)).2)) +
            ρc (traceDualPairEquiv hm (A z + b)).2 := by
        simp only [dotProduct, F', α, ρc, Finset.sum_mul, Finset.mul_sum, map_sum,
          mul_add, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul :
            (traceDualPairEquiv hm (A z + b)).1 *
                (c i • a i * (traceDualPairEquiv hm (A z + b)).2) =
              c i • ((traceDualPairEquiv hm (A z + b)).1 *
                (a i * (traceDualPairEquiv hm (A z + b)).2)) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [hmul, LinearMap.map_smul, smul_eq_mul]
      rw [hlin]
      have htr : Algebra.trace (ZMod 2) E
          ((traceDualPairEquiv hm (A z + b)).1 *
            ((α + 1) * (traceDualPairEquiv hm (A z + b)).2)) =
          Algebra.trace (ZMod 2) E
            ((traceDualPairEquiv hm (A z + b)).1 * (α * (traceDualPairEquiv hm (A z + b)).2)) +
          Algebra.trace (ZMod 2) E
            ((traceDualPairEquiv hm (A z + b)).1 * (traceDualPairEquiv hm (A z + b)).2) := by
        rw [← map_add]; congr 1; ring
      rw [htr, trace_traceDualPairEquiv]; ring
    rw [hfun]
    exact hbase_bent.comp_affine A b u e
  exact ⟨hG_bent, hG_negabent⟩

/-- If `a₁, …, a_{m-1} ∈ E` are `𝔽₂`-linearly independent with `1 ∉ span_{𝔽₂}(a₁, …, a_{m-1})`,
then the Maiorana–McFarland function
`F(x, y) = (Tr(x a₁ y) + ρ₁(y), …, Tr(x a_{m-1} y) + ρ_{m-1}(y))` represented on `𝔽₂^{2m}` is
affine-equivalent to a vectorial bent-negabent function `G(z) = F'(A z + b)`. -/
theorem exists_affineEquiv_isVectorialBentNegabent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    (a : Fin (m - 1) → E) (ha_ind : LinearIndependent (ZMod 2) a)
    (ha_one : (1 : E) ∉ Submodule.span (ZMod 2) (Set.range a))
    (ρ : Fin (m - 1) → E → ZMod 2) :
    ∃ (A : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
      (b : Fin (2 * m) → ZMod 2),
      let F' : (Fin (2 * m) → ZMod 2) → (Fin (m - 1) → ZMod 2) := fun z i ↦
        let p := traceDualPairEquiv hm z
        Algebra.trace (ZMod 2) E (p.1 * (a i * p.2)) + ρ i p.2
      IsVectorialBentNegabent (fun z ↦ F' (A z + b)) := by
  obtain ⟨A, u, hA⟩ := exists_linearEquiv_s2Form_ones_eq_hyperbolicForm m
  refine ⟨A, 0, ?_⟩
  exact isVectorialBentNegabent_comp_affine_of_s2Form_eq hm a ha_ind ha_one ρ A 0 u 0
    (fun x ↦ by simp [hA x])

/-- For every `m ≥ 2`, there exist `a : Fin (m - 1) → GaloisField 2 m` linearly independent over
`𝔽₂` with `1 ∉ span_{𝔽₂}(a)` and a vectorial bent-negabent function
`G : (Fin (2 * m) → ZMod 2) → (Fin (m - 1) → ZMod 2)` attaining the positive upper dimension bound
`m - 1 ≥ 1`. -/
theorem exists_isVectorialBentNegabent_dim_sub_one {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ m - 1 ∧
      (∃ a : Fin (m - 1) → GaloisField 2 m,
        LinearIndependent (ZMod 2) a ∧
        (1 : GaloisField 2 m) ∉ Submodule.span (ZMod 2) (Set.range a)) ∧
      ∃ G : (Fin (2 * m) → ZMod 2) → (Fin (m - 1) → ZMod 2), IsVectorialBentNegabent G := by
  have hm0 : m ≠ 0 := by omega
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 m) = m := GaloisField.finrank 2 hm0
  let U : Submodule (ZMod 2) (GaloisField 2 m) := Submodule.span (ZMod 2) {(1 : GaloisField 2 m)}
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hfinU : Module.finrank (ZMod 2) U = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 m) ≠ 0)
  have hfinW : Module.finrank (ZMod 2) W = m - 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hUW.sup_eq_top, hUW.inf_eq_bot, finrank_top, finrank_bot, add_zero, hfin, hfinU] at hsum
    omega
  let bW : Module.Basis (Fin (m - 1)) (ZMod 2) W :=
    Module.finBasisOfFinrankEq (ZMod 2) W hfinW
  let a : Fin (m - 1) → GaloisField 2 m := W.subtype ∘ bW
  have ha_ind : LinearIndependent (ZMod 2) a :=
    LinearIndependent.map' bW.linearIndependent W.subtype (Submodule.ker_subtype W)
  have ha_one : (1 : GaloisField 2 m) ∉ Submodule.span (ZMod 2) (Set.range a) := by
    intro hmem
    have hle : Submodule.span (ZMod 2) (Set.range a) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact (bW i).2
    have h1W : (1 : GaloisField 2 m) ∈ W := hle hmem
    have h1U : (1 : GaloisField 2 m) ∈ U := Submodule.mem_span_singleton_self 1
    have hbot : (1 : GaloisField 2 m) ∈ (⊥ : Submodule (ZMod 2) (GaloisField 2 m)) := by
      rw [← hUW.inf_eq_bot]
      exact ⟨h1U, h1W⟩
    exact one_ne_zero ((Submodule.mem_bot (ZMod 2)).mp hbot)
  obtain ⟨A, b, hG⟩ := exists_affineEquiv_isVectorialBentNegabent hfin a ha_ind ha_one 0
  exact ⟨by omega, ⟨a, ha_ind, ha_one⟩, ⟨_, hG⟩⟩

end Papers.arxiv_2402_05677
