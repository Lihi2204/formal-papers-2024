module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02428.PreserverGenerators

/-!
# Monomial Action Analysis for Fixed-Pattern Sign-Regularity Preservers

Structural action analysis for linear preservers of fixed-sign-pattern order-`r` sign-regular
matrices `IsSignRegularOfOrderWith r ε` (`m, n, r ≥ 2`):

* Corner combination restrictions (`pattern_srPreserver_corner_combos`): the diagonal corners
  `(0, 0), (m - 1, n - 1)` are either fixed or swapped, and independently the anti-diagonal
  corners `(0, n - 1), (m - 1, 0)` are either fixed or swapped.
* Row and column preservation (`pattern_srPreserver_rows_cols`): when all four corners are fixed,
  the first/last rows and columns are mapped onto themselves and every row/column is mapped
  entirely to some row/column, yielding a product-permutation factorization.
* Positive-diagonal factorization via `L` and `L⁻¹` (`exists_diagEquivLin_of_fixing_perm`): any
  fixed-pattern preserver fixing every matrix-unit position acts as a positive diagonal equivalence.
* Normal-form action classification for compositions in `srPatternPreserverGen m n`, distinguishing
  square (`m = n`) and rectangular (`m ≠ n`) generator actions.

## Main declarations

* `pattern_srPreserver_corner_combos`
* `pattern_srPreserver_not_transposed_corners`
* `pattern_srPreserver_rows_cols`
* `pattern_srPreserver_prod_perm`
* `exists_diagEquivLin_of_fixing_perm`
* `isCompOf_srPatternPreserverGen_single_action_square`
* `isCompOf_srPatternPreserverGen_single_action_ne`

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - `\label{SR_epsilon_S11Snn_S1nSn1_combo}` -> `pattern_srPreserver_corner_combos`
  - Section 3 rectangular anti-diagonal exclusion
    -> `pattern_srPreserver_not_transposed_corners`
  - `\label{SR_epsilon_FirstLast_Row_Col}` -> `pattern_srPreserver_rows_cols`,
    `pattern_srPreserver_prod_perm`
  - Section 3 `L(J)` / `L⁻¹(J)` rank-`1` factorization -> `exists_diagEquivLin_of_fixing_perm`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Sign-normalization, arithmetic perturbations, and symmetry conjugations -/

section Helpers

private lemma reduce_eps_one {m n r : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    ∃ ε' : ℕ → ℤˣ, ε' 1 = 1 ∧
      L '' {A | A.IsSignRegularOfOrderWith r ε'} = {A | A.IsSignRegularOfOrderWith r ε'} := by
  by_cases h1 : ε 1 = 1
  · exact ⟨ε, h1, hL⟩
  · have hm1 : ε 1 = -1 := (Int.units_eq_one_or (ε 1)).resolve_left h1
    refine ⟨fun k ↦ (-1) ^ k * ε k, by simp [hm1], ?_⟩
    exact (image_isSignRegularOfOrderWith_negSign_iff ε L).mpr hL

private lemma exists_pos_sign_sub_one_and_sub_mul_neg (ε₂ : ℤˣ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ 0 ≤ (ε₂ : ℝ) * (c - 1) ∧ (ε₂ : ℝ) * (a - c * b) < 0 := by
  rcases Int.units_eq_one_or ε₂ with rfl | rfl
  · refine ⟨max 1 (a / b) + 1, by positivity, ?_, ?_⟩
    · simp only [Units.val_one, Int.cast_one, one_mul]
      linarith [le_max_left (1 : ℝ) (a / b)]
    · simp only [Units.val_one, Int.cast_one, one_mul]
      have hgt : a / b < max 1 (a / b) + 1 := by linarith [le_max_right (1 : ℝ) (a / b)]
      have hmul : a < (max 1 (a / b) + 1) * b := (div_lt_iff₀ hb).mp hgt
      linarith
  · have hq : 0 < a / b := div_pos ha hb
    have hmin_pos : 0 < min 1 (a / b) := lt_min zero_lt_one hq
    refine ⟨min 1 (a / b) / 2, by positivity, ?_, ?_⟩
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      have hle : min 1 (a / b) ≤ 1 := min_le_left 1 (a / b)
      linarith
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      have hlt : min 1 (a / b) / 2 < a / b := by linarith [min_le_right (1 : ℝ) (a / b)]
      have hmul : min 1 (a / b) / 2 * b < a := (lt_div_iff₀ hb).mp hlt
      linarith

private lemma exists_pos_sign_one_sub_and_mul_sub_neg (ε₂ : ℤˣ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ 0 ≤ (ε₂ : ℝ) * (1 - c) ∧ (ε₂ : ℝ) * (c * a - b) < 0 := by
  obtain ⟨c, hc, h1, h2⟩ := exists_pos_sign_sub_one_and_sub_mul_neg (-ε₂) hb ha
  refine ⟨c, hc, ?_, ?_⟩
  · push_cast at h1; linarith
  · push_cast at h2; linarith

private lemma monomial_apply_scaleEntry_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin m) (j₀ : Fin n) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleEntry i₀ j₀ c (onesMatrix m n)) p q =
      if (p, q) = σ (i₀, j₀) then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact]
  simp only [scaleEntry_apply, onesMatrix_apply, mul_one]
  have hiff : ((σ.symm (p, q)).1 = i₀ ∧ (σ.symm (p, q)).2 = j₀) ↔ (p, q) = σ (i₀, j₀) := by
    rw [← σ.symm_apply_eq, Prod.ext_iff]
  simp only [hiff]
  split_ifs <;> ring

private lemma monomial_apply_scaleRow_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin m) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleRow i₀ c (onesMatrix m n)) p q =
      if (σ.symm (p, q)).1 = i₀ then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact]
  simp only [scaleRow_apply, onesMatrix_apply, mul_one]
  split_ifs <;> ring

private lemma bothExchangeLin_single {m n : ℕ} (i : Fin m) (j : Fin n) :
    bothExchangeLin m n (Matrix.single i j (1 : ℝ)) =
      Matrix.single (Fin.rev i) (Fin.rev j) 1 := by
  ext r s
  have hiff : (i = Fin.rev r ∧ j = Fin.rev s) ↔ (Fin.rev i = r ∧ Fin.rev j = s) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [h1, Fin.rev_rev], by rw [h2, Fin.rev_rev]⟩,
     fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, Fin.rev_rev], by rw [← h2, Fin.rev_rev]⟩⟩
  simp only [bothExchangeLin_apply, Matrix.single_apply, hiff]

private lemma bothExchangeLin_comp_bothExchangeLin (m n : ℕ) :
    (bothExchangeLin m n).comp (bothExchangeLin m n) = LinearMap.id := by
  ext A i j
  simp

private lemma conj_bothExchange_preserves {m n r : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    ((bothExchangeLin m n).comp (L.comp (bothExchangeLin m n))) ''
        {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  have hB := image_bothExchangeLin_isSignRegularOfOrderWith m n r ε
  rw [LinearMap.coe_comp, LinearMap.coe_comp, Set.image_comp, Set.image_comp, hB, hL, hB]

private lemma conj_transpose_preserves {m n r : ℕ} (ε : ℕ → ℤˣ)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε}) :
    ((Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap.comp
        (L.comp (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap)) ''
        {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε} := by
  have hT₁ : (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).symm.toLinearMap ''
      {A : Matrix (Fin n) (Fin m) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} := by
    ext A; constructor
    · rintro ⟨B, hB, rfl⟩; exact (isSignRegularOfOrderWith_transpose_iff r ε B).mpr hB
    · intro hA
      exact ⟨Aᵀ, (isSignRegularOfOrderWith_transpose_iff r ε A).mpr hA, by ext i j; rfl⟩
  have hT₂ : (Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ).toLinearMap ''
      {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegularOfOrderWith r ε} =
      {A : Matrix (Fin n) (Fin m) ℝ | A.IsSignRegularOfOrderWith r ε} := by
    ext A; constructor
    · rintro ⟨B, hB, rfl⟩; exact (isSignRegularOfOrderWith_transpose_iff r ε B).mpr hB
    · intro hA
      exact ⟨Aᵀ, (isSignRegularOfOrderWith_transpose_iff r ε A).mpr hA, by ext i j; rfl⟩
  rw [LinearMap.coe_comp, LinearMap.coe_comp, Set.image_comp, Set.image_comp, hT₁, hL, hT₂]

end Helpers

/-! ### 2. Corner combination proposition -/

section CornerCombinations

private lemma not_diagCorner_image_off_diagCorners {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hr : 2 ≤ r) {ε : ℕ → ℤˣ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    {i₀ : Fin m} {j₀ : Fin n}
    (hscale : ∀ c : ℝ, 0 < c → 0 ≤ (ε 2 : ℝ) * (c - 1) →
      (scaleEntry i₀ j₀ c (onesMatrix m n)).IsSignRegularOfOrderWith r ε) :
    σ (i₀, j₀) = (⟨0, by omega⟩, ⟨0, by omega⟩) ∨
      σ (i₀, j₀) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne00, hnemn⟩
  set p := (σ (i₀, j₀)).1
  set q := (σ (i₀, j₀)).2
  have hσeq : σ (i₀, j₀) = (p, q) := Prod.mk.eta.symm
  have hcases : (p.1 < m - 1 ∧ 0 < q.1) ∨ (0 < p.1 ∧ q.1 < n - 1) := by
    have hp : p.1 < m := p.2
    have hq : q.1 < n := q.2
    by_cases hp0 : p.1 = 0
    · have hq0 : q.1 ≠ 0 := fun h ↦ hne00 (by rw [hσeq]; exact Prod.ext (Fin.ext hp0) (Fin.ext h))
      exact Or.inl ⟨by omega, by omega⟩
    · by_cases hpm : p.1 = m - 1
      · have hqn : q.1 ≠ n - 1 := fun h ↦
          hnemn (by rw [hσeq]; exact Prod.ext (Fin.ext hpm) (Fin.ext h))
        exact Or.inr ⟨by omega, by omega⟩
      · by_cases hq0 : q.1 = 0
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inl ⟨by omega, by omega⟩
  have hcontrad : ∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin n),
      r₁ < r₂ → c₁ < c₂ →
      ((r₁, c₂) = (p, q) ∨ (r₂, c₁) = (p, q)) → False := by
    intro r₁ r₂ c₁ c₂ hrlt hclt hpos
    have hne11 : (r₁, c₁) ≠ (p, q) := by
      rcases hpos with h | h <;> intro h'
      · exact hclt.ne (congrArg Prod.snd (h'.trans h.symm))
      · exact hrlt.ne (congrArg Prod.fst (h'.trans h.symm))
    have hne22 : (r₂, c₂) ≠ (p, q) := by
      rcases hpos with h | h <;> intro h'
      · exact hrlt.ne' (congrArg Prod.fst (h'.trans h.symm))
      · exact hclt.ne' (congrArg Prod.snd (h'.trans h.symm))
    let a : ℝ := w (σ.symm (r₁, c₁)) * w (σ.symm (r₂, c₂))
    let b : ℝ := w (σ.symm (r₁, c₂)) * w (σ.symm (r₂, c₁))
    have ha : 0 < a := mul_pos (hw _) (hw _)
    have hb : 0 < b := mul_pos (hw _) (hw _)
    obtain ⟨c, hc, hεc, hneg⟩ := exists_pos_sign_sub_one_and_sub_mul_neg (ε 2) ha hb
    have hmem : L (scaleEntry i₀ j₀ c (onesMatrix m n)) ∈
        {A | A.IsSignRegularOfOrderWith r ε} := by
      rw [← hL]; exact ⟨_, hscale c hc hεc, rfl⟩
    have hpm := hmem.pairMinor_sign hr hrlt hclt
    simp only [monomial_apply_scaleEntry_onesMatrix hact, hσeq, hne11, hne22, ↓reduceIte] at hpm
    rcases hpos with h12 | h21
    · have hne21 : (r₂, c₁) ≠ (p, q) := fun h' ↦
        hrlt.ne' (congrArg Prod.fst (h'.trans h12.symm))
      simp only [h12, hne21, ↓reduceIte] at hpm
      have heq : w (σ.symm (r₁, c₁)) * w (σ.symm (r₂, c₂)) -
          c * w (σ.symm (p, q)) * w (σ.symm (r₂, c₁)) = a - c * b := by
        simp only [a, b, ← h12]; ring
      rw [heq] at hpm; linarith
    · have hne12 : (r₁, c₂) ≠ (p, q) := fun h' ↦
        hrlt.ne (congrArg Prod.fst (h'.trans h21.symm))
      simp only [h21, hne12, ↓reduceIte] at hpm
      have heq : w (σ.symm (r₁, c₁)) * w (σ.symm (r₂, c₂)) -
          w (σ.symm (r₁, c₂)) * (c * w (σ.symm (p, q))) = a - c * b := by
        simp only [a, b, ← h21]; ring
      rw [heq] at hpm; linarith
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hcontrad p ⟨m - 1, by omega⟩ ⟨0, by omega⟩ q
      (Fin.mk_lt_mk.mpr hp) (Fin.mk_lt_mk.mpr hq) (Or.inl rfl)
  · exact hcontrad ⟨0, by omega⟩ p q ⟨n - 1, by omega⟩
      (Fin.mk_lt_mk.mpr hp) (Fin.mk_lt_mk.mpr hq) (Or.inr rfl)

private lemma not_antiDiagCorner_image_off_antiDiagCorners {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hr : 2 ≤ r) {ε : ℕ → ℤˣ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    {i₀ : Fin m} {j₀ : Fin n}
    (hscale : ∀ c : ℝ, 0 < c → 0 ≤ (ε 2 : ℝ) * (1 - c) →
      (scaleEntry i₀ j₀ c (onesMatrix m n)).IsSignRegularOfOrderWith r ε) :
    σ (i₀, j₀) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∨
      σ (i₀, j₀) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne0n, hnem0⟩
  set p := (σ (i₀, j₀)).1
  set q := (σ (i₀, j₀)).2
  have hσeq : σ (i₀, j₀) = (p, q) := Prod.mk.eta.symm
  have hcases : (p.1 < m - 1 ∧ q.1 < n - 1) ∨ (0 < p.1 ∧ 0 < q.1) := by
    have hp : p.1 < m := p.2
    have hq : q.1 < n := q.2
    by_cases hp0 : p.1 = 0
    · have hqn : q.1 ≠ n - 1 := fun h ↦
        hne0n (by rw [hσeq]; exact Prod.ext (Fin.ext hp0) (Fin.ext h))
      exact Or.inl ⟨by omega, by omega⟩
    · by_cases hpm : p.1 = m - 1
      · have hq0 : q.1 ≠ 0 := fun h ↦
          hnem0 (by rw [hσeq]; exact Prod.ext (Fin.ext hpm) (Fin.ext h))
        exact Or.inr ⟨by omega, by omega⟩
      · by_cases hq0 : q.1 = 0
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
  have hcontrad : ∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin n),
      r₁ < r₂ → c₁ < c₂ →
      ((r₁, c₁) = (p, q) ∨ (r₂, c₂) = (p, q)) → False := by
    intro r₁ r₂ c₁ c₂ hrlt hclt hpos
    have hne12 : (r₁, c₂) ≠ (p, q) := by
      rcases hpos with h | h <;> intro h'
      · exact hclt.ne' (congrArg Prod.snd (h'.trans h.symm))
      · exact hrlt.ne (congrArg Prod.fst (h'.trans h.symm))
    have hne21 : (r₂, c₁) ≠ (p, q) := by
      rcases hpos with h | h <;> intro h'
      · exact hrlt.ne' (congrArg Prod.fst (h'.trans h.symm))
      · exact hclt.ne (congrArg Prod.snd (h'.trans h.symm))
    let a : ℝ := w (σ.symm (r₁, c₁)) * w (σ.symm (r₂, c₂))
    let b : ℝ := w (σ.symm (r₁, c₂)) * w (σ.symm (r₂, c₁))
    have ha : 0 < a := mul_pos (hw _) (hw _)
    have hb : 0 < b := mul_pos (hw _) (hw _)
    obtain ⟨c, hc, hεc, hneg⟩ := exists_pos_sign_one_sub_and_mul_sub_neg (ε 2) ha hb
    have hmem : L (scaleEntry i₀ j₀ c (onesMatrix m n)) ∈
        {A | A.IsSignRegularOfOrderWith r ε} := by
      rw [← hL]; exact ⟨_, hscale c hc hεc, rfl⟩
    have hpm := hmem.pairMinor_sign hr hrlt hclt
    simp only [monomial_apply_scaleEntry_onesMatrix hact, hσeq, hne12, hne21, ↓reduceIte] at hpm
    rcases hpos with h11 | h22
    · have hne22 : (r₂, c₂) ≠ (p, q) := fun h' ↦
        hrlt.ne' (congrArg Prod.fst (h'.trans h11.symm))
      simp only [h11, hne22, ↓reduceIte] at hpm
      have heq : c * w (σ.symm (p, q)) * w (σ.symm (r₂, c₂)) -
          w (σ.symm (r₁, c₂)) * w (σ.symm (r₂, c₁)) = c * a - b := by
        simp only [a, b, ← h11]; ring
      rw [heq] at hpm; linarith
    · have hne11 : (r₁, c₁) ≠ (p, q) := fun h' ↦
        hrlt.ne (congrArg Prod.fst (h'.trans h22.symm))
      simp only [h22, hne11, ↓reduceIte] at hpm
      have heq : w (σ.symm (r₁, c₁)) * (c * w (σ.symm (p, q))) -
          w (σ.symm (r₁, c₂)) * w (σ.symm (r₂, c₁)) = c * a - b := by
        simp only [a, b, ← h22]; ring
      rw [heq] at hpm; linarith
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · exact hcontrad p ⟨m - 1, by omega⟩ q ⟨n - 1, by omega⟩
      (Fin.mk_lt_mk.mpr hp) (Fin.mk_lt_mk.mpr hq) (Or.inl rfl)
  · exact hcontrad ⟨0, by omega⟩ p ⟨0, by omega⟩ q
      (Fin.mk_lt_mk.mpr hp) (Fin.mk_lt_mk.mpr hq) (Or.inr rfl)

/-- Corner combination restriction for fixed-pattern sign-regularity preservers
(`2 ≤ m`, `2 ≤ n`, `2 ≤ r`): the monomial permutation `σ` either fixes or swaps the main-diagonal
corners `(0, 0)` and `(m - 1, n - 1)`, and independently either fixes or swaps the anti-diagonal
corners `(0, n - 1)` and `(m - 1, 0)`. -/
theorem pattern_srPreserver_corner_combos {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    ((σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))) ∧
    ((σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))) := by
  obtain ⟨ε', hε'₁, hL'⟩ := reduce_eps_one ε hL
  have h00 := not_diagCorner_image_off_diagCorners hm hn hr hL' hw hact
    (fun c hc hε₂ ↦ (isSignRegularWith_scaleEntry_topLeft_onesMatrix hm hn hc hε'₁ hε₂).ofOrder r)
  have hmn := not_diagCorner_image_off_diagCorners hm hn hr hL' hw hact
    (fun c hc hε₂ ↦ (isSignRegularWith_scaleEntry_botRight_onesMatrix hm hn hc hε'₁ hε₂).ofOrder r)
  have h0n := not_antiDiagCorner_image_off_antiDiagCorners hm hn hr hL' hw hact
    (fun c hc hε₂ ↦ (isSignRegularWith_scaleEntry_topRight_onesMatrix hm hn hc hε'₁ hε₂).ofOrder r)
  have hm0 := not_antiDiagCorner_image_off_antiDiagCorners hm hn hr hL' hw hact
    (fun c hc hε₂ ↦ (isSignRegularWith_scaleEntry_botLeft_onesMatrix hm hn hc hε'₁ hε₂).ofOrder r)
  have hdiag_ne :
      ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin n) ≠ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
    fun h ↦ by have h1 := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h; simp at h1; omega
  have hanti_ne :
      ((⟨0, by omega⟩, ⟨n - 1, by omega⟩) : Fin m × Fin n) ≠ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) :=
    fun h ↦ by have h1 := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h; simp at h1; omega
  constructor
  · rcases h00 with h1 | h1 <;> rcases hmn with h2 | h2
    · exact absurd (σ.injective (h1.trans h2.symm)) hdiag_ne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (σ.injective (h1.trans h2.symm)) hdiag_ne
  · rcases h0n with h1 | h1 <;> rcases hm0 with h2 | h2
    · exact absurd (σ.injective (h1.trans h2.symm)) hanti_ne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (σ.injective (h1.trans h2.symm)) hanti_ne

/-- In the rectangular regime `2 ≤ n < m`, a fixed-pattern sign-regularity preserver (`2 ≤ r`)
cannot simultaneously fix `(0, 0)` and map `(m - 1, 0)` to `(0, n - 1)`. In particular, it cannot
fix `(0, 0), (m - 1, n - 1)` while swapping `(0, n - 1)` and `(m - 1, 0)`. -/
theorem pattern_srPreserver_not_transposed_corners {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) :
    False := by
  obtain ⟨ε', hε'₁, hL'⟩ := reduce_eps_one ε hL
  have hex : ∃ j : Fin m, (σ.symm (j, ⟨0, by omega⟩)).1 ≠ ⟨0, by omega⟩ := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun j : Fin m ↦ (σ.symm (j, ⟨0, by omega⟩)).2) := by
      intro j₁ j₂ h
      have hp : σ.symm (j₁, ⟨0, by omega⟩) = σ.symm (j₂, ⟨0, by omega⟩) :=
        Prod.ext ((hall j₁).trans (hall j₂).symm) h
      exact congrArg Prod.fst (σ.symm.injective hp)
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
    omega
  obtain ⟨j, hj_ne⟩ := hex
  have hs00 : (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)).1 = ⟨0, by omega⟩ := by
    rw [σ.symm_apply_eq.mpr h00.symm]
  have hs0n : (σ.symm (⟨0, by omega⟩, ⟨n - 1, by omega⟩)).1 ≠ ⟨0, by omega⟩ := by
    rw [σ.symm_apply_eq.mpr hm0.symm]
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hj_pos : (⟨0, by omega⟩ : Fin m) < j := by
    refine Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun hj0 ↦ ?_)
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    exact hj_ne (hj_eq ▸ hs00)
  have hn_pos : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
  let a : ℝ := w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) * w (σ.symm (j, ⟨n - 1, by omega⟩))
  let b : ℝ := w (σ.symm (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) * w (σ.symm (j, ⟨0, by omega⟩))
  have ha : 0 < a := mul_pos (hw _) (hw _)
  have hb : 0 < b := mul_pos (hw _) (hw _)
  by_cases hjn : (σ.symm (j, ⟨n - 1, by omega⟩)).1 = ⟨0, by omega⟩
  · obtain ⟨c, hc, hneg⟩ := exists_pos_sign_sq_mul_sub_neg (ε' 2) ha hb
    have hmem : L (scaleRow ⟨0, by omega⟩ c (onesMatrix m n)) ∈
        {A | A.IsSignRegularOfOrderWith r ε'} := by
      rw [← hL']
      exact ⟨_, (isSignRegularWith_scaleRow_onesMatrix ⟨0, by omega⟩ hc hε'₁).ofOrder r, rfl⟩
    have hpm := hmem.pairMinor_sign hr hj_pos hn_pos
    simp only [monomial_apply_scaleRow_onesMatrix hact, hs00, hs0n, hj_ne, hjn, ↓reduceIte] at hpm
    have heq : c * w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) *
        (c * w (σ.symm (j, ⟨n - 1, by omega⟩))) -
        w (σ.symm (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) * w (σ.symm (j, ⟨0, by omega⟩)) =
        c ^ 2 * a - b := by simp only [a, b]; ring
    rw [heq] at hpm; linarith
  · obtain ⟨c, hc, hneg⟩ := exists_pos_sign_mul_sub_neg (ε' 2) ha hb
    have hmem : L (scaleRow ⟨0, by omega⟩ c (onesMatrix m n)) ∈
        {A | A.IsSignRegularOfOrderWith r ε'} := by
      rw [← hL']
      exact ⟨_, (isSignRegularWith_scaleRow_onesMatrix ⟨0, by omega⟩ hc hε'₁).ofOrder r, rfl⟩
    have hpm := hmem.pairMinor_sign hr hj_pos hn_pos
    simp only [monomial_apply_scaleRow_onesMatrix hact, hs00, hs0n, hj_ne, hjn, ↓reduceIte] at hpm
    have heq : c * w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) * w (σ.symm (j, ⟨n - 1, by omega⟩)) -
        w (σ.symm (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) * w (σ.symm (j, ⟨0, by omega⟩)) =
        c * a - b := by simp only [a, b]; ring
    rw [heq] at hpm; linarith

end CornerCombinations

/-! ### 3. Row and column preservation -/

section RowColPreservation

private lemma perm_row_to_row_of_symm {m n : ℕ} {σ : Equiv.Perm (Fin m × Fin n)}
    (i₀ s : Fin m) (hs : ∀ j : Fin n, (σ.symm (s, j)).1 = i₀) :
    ∀ j : Fin n, (σ (i₀, j)).1 = s := by
  let S₁ : Finset (Fin m × Fin n) := Finset.univ.image fun j : Fin n ↦ (i₀, j)
  let S₂ : Finset (Fin m × Fin n) := Finset.univ.image fun j : Fin n ↦ (s, j)
  have hcard₁ : S₁.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hcard₂ : S₂.card = n := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Finset.card_univ,
      Fintype.card_fin]
  have hsub : S₂.image σ.symm ⊆ S₁ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨(σ.symm (s, j)).2, Finset.mem_univ _, ?_⟩
    exact Prod.ext (hs j).symm rfl
  have heq : S₂.image σ.symm = S₁ := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ σ.symm.injective, hcard₁, hcard₂])
  intro j
  have hmem : (i₀, j) ∈ S₂.image σ.symm := heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
  have hσ : σ (i₀, j) = (s, k) := by rw [← hy_eq, σ.apply_symm_apply]
  exact congrArg Prod.fst hσ

private lemma first_row_preserved {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∀ j : Fin n, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩ := by
  refine perm_row_to_row_of_symm ⟨0, by omega⟩ ⟨0, by omega⟩ fun p ↦ ?_
  by_cases hp0 : p = ⟨0, by omega⟩
  · subst hp0; rw [σ.symm_apply_eq.mpr h00.symm]
  · by_cases hpn : p = ⟨n - 1, by omega⟩
    · subst hpn; rw [σ.symm_apply_eq.mpr h0n.symm]
    · by_contra hne
      have hp_pos : (⟨0, by omega⟩ : Fin n) < p :=
        Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hp0 (Fin.ext h))
      have hm_pos : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := Fin.mk_lt_mk.mpr (by omega)
      have hs00 : (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)).1 = ⟨0, by omega⟩ := by
        rw [σ.symm_apply_eq.mpr h00.symm]
      have hsm0 : (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩)).1 ≠ ⟨0, by omega⟩ := by
        rw [σ.symm_apply_eq.mpr hm0.symm]; intro h; have := congrArg Fin.val h; simp at this; omega
      let a : ℝ := w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) *
        w (σ.symm (⟨m - 1, by omega⟩, p))
      let b : ℝ := w (σ.symm (⟨0, by omega⟩, p)) *
        w (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩))
      have ha : 0 < a := mul_pos (hw _) (hw _)
      have hb : 0 < b := mul_pos (hw _) (hw _)
      by_cases hmp : (σ.symm (⟨m - 1, by omega⟩, p)).1 = ⟨0, by omega⟩
      · obtain ⟨c, hc, hneg⟩ := exists_pos_sign_sq_mul_sub_neg (ε 2) ha hb
        have hmem : L (scaleRow ⟨0, by omega⟩ c (onesMatrix m n)) ∈
            {A | A.IsSignRegularOfOrderWith r ε} := by
          rw [← hL]
          exact ⟨_, (isSignRegularWith_scaleRow_onesMatrix ⟨0, by omega⟩ hc hε₁).ofOrder r, rfl⟩
        have hpm := hmem.pairMinor_sign hr hm_pos hp_pos
        simp only [monomial_apply_scaleRow_onesMatrix hact, hs00, hne, hsm0, hmp, ↓reduceIte] at hpm
        have heq : c * w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) *
            (c * w (σ.symm (⟨m - 1, by omega⟩, p))) -
            w (σ.symm (⟨0, by omega⟩, p)) * w (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) =
            c ^ 2 * a - b := by simp only [a, b]; ring
        rw [heq] at hpm; linarith
      · obtain ⟨c, hc, hneg⟩ := exists_pos_sign_mul_sub_neg (ε 2) ha hb
        have hmem : L (scaleRow ⟨0, by omega⟩ c (onesMatrix m n)) ∈
            {A | A.IsSignRegularOfOrderWith r ε} := by
          rw [← hL]
          exact ⟨_, (isSignRegularWith_scaleRow_onesMatrix ⟨0, by omega⟩ hc hε₁).ofOrder r, rfl⟩
        have hpm := hmem.pairMinor_sign hr hm_pos hp_pos
        simp only [monomial_apply_scaleRow_onesMatrix hact, hs00, hne, hsm0, hmp, ↓reduceIte] at hpm
        have heq : c * w (σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)) *
            w (σ.symm (⟨m - 1, by omega⟩, p)) -
            w (σ.symm (⟨0, by omega⟩, p)) * w (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) =
            c * a - b := by simp only [a, b]; ring
        rw [heq] at hpm; linarith

private lemma every_row_preserved {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    {ε : ℕ → ℤˣ} (hε₁ : ε 1 = 1)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hrow0 : ∀ j : Fin n, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩)
    (hrowm : ∀ j : Fin n, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩)
    (hcol0 : ∀ i : Fin m, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) :
    ∀ k : Fin m, ∃ s : Fin m, ∀ j : Fin n, (σ (k, j)).1 = s := by
  intro k
  by_cases hk0 : k = ⟨0, by omega⟩
  · subst hk0; exact ⟨⟨0, by omega⟩, hrow0⟩
  · by_cases hkm : k = ⟨m - 1, by omega⟩
    · subst hkm; exact ⟨⟨m - 1, by omega⟩, hrowm⟩
    · set s := (σ (k, ⟨0, by omega⟩)).1
      refine ⟨s, perm_row_to_row_of_symm k s fun j ↦ ?_⟩
      have hsk0 : σ (k, ⟨0, by omega⟩) = (s, ⟨0, by omega⟩) := Prod.ext rfl (hcol0 k)
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0; rw [σ.symm_apply_eq.mpr hsk0.symm]
      · by_contra hne
        have hs_lt : s < ⟨m - 1, by omega⟩ := by
          have hs_ne_m : s ≠ ⟨m - 1, by omega⟩ := by
            intro hsm
            have hsymm_m : ∀ q : Fin n, (σ.symm (⟨m - 1, by omega⟩, q)).1 = ⟨m - 1, by omega⟩ :=
              perm_row_to_row_of_symm (σ := σ.symm) ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ (by
                intro q; simpa using hrowm q)
            have hk_eq := hsymm_m ⟨0, by omega⟩
            have hp_eq : ((⟨m - 1, by omega⟩ : Fin m), (⟨0, by omega⟩ : Fin n)) =
                σ (k, ⟨0, by omega⟩) := Prod.ext hsm.symm (hcol0 k).symm
            rw [hp_eq, σ.symm_apply_apply] at hk_eq
            exact hkm hk_eq
          have hs_ub : s.1 < m := s.2
          have hs_ne_val : s.1 ≠ m - 1 := fun h ↦ hs_ne_m (Fin.ext h)
          exact Fin.lt_def.mpr (by dsimp; omega)
        have hj_pos : (⟨0, by omega⟩ : Fin n) < j :=
          Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h))
        have hsymm_m : ∀ q : Fin n, (σ.symm (⟨m - 1, by omega⟩, q)).1 = ⟨m - 1, by omega⟩ :=
          perm_row_to_row_of_symm (σ := σ.symm) ⟨m - 1, by omega⟩ ⟨m - 1, by omega⟩ (by
            intro q; simpa using hrowm q)
        have hm_ne_k : (⟨m - 1, by omega⟩ : Fin m) ≠ k := Ne.symm hkm
        have hss0 : (σ.symm (s, ⟨0, by omega⟩)).1 = k := by rw [σ.symm_apply_eq.mpr hsk0.symm]
        have hsm0 : (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩)).1 ≠ k := by
          rw [hsymm_m]; exact hm_ne_k
        have hsmj : (σ.symm (⟨m - 1, by omega⟩, j)).1 ≠ k := by rw [hsymm_m]; exact hm_ne_k
        let a : ℝ := w (σ.symm (s, ⟨0, by omega⟩)) * w (σ.symm (⟨m - 1, by omega⟩, j))
        let b : ℝ := w (σ.symm (s, j)) * w (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩))
        have ha : 0 < a := mul_pos (hw _) (hw _)
        have hb : 0 < b := mul_pos (hw _) (hw _)
        obtain ⟨c, hc, hneg⟩ := exists_pos_sign_mul_sub_neg (ε 2) ha hb
        have hmem : L (scaleRow k c (onesMatrix m n)) ∈
            {A | A.IsSignRegularOfOrderWith r ε} := by
          rw [← hL]
          exact ⟨_, (isSignRegularWith_scaleRow_onesMatrix k hc hε₁).ofOrder r, rfl⟩
        have hpm := hmem.pairMinor_sign hr hs_lt hj_pos
        simp only [monomial_apply_scaleRow_onesMatrix hact, hss0, hne, hsm0, hsmj,
          ↓reduceIte] at hpm
        have heq : c * w (σ.symm (s, ⟨0, by omega⟩)) * w (σ.symm (⟨m - 1, by omega⟩, j)) -
            w (σ.symm (s, j)) * w (σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) =
            c * a - b := by simp only [a, b]; ring
        rw [heq] at hpm; linarith

/-- Row and column preservation for fixed-pattern sign-regularity preservers fixing all four
corners (`2 ≤ m`, `2 ≤ n`, `2 ≤ r`): the first and last rows and columns are preserved, and every
row (resp. column) is mapped entirely into some row (resp. column). -/
theorem pattern_srPreserver_rows_cols {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    (∀ j : Fin n, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩) ∧
    (∀ j : Fin n, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩) ∧
    (∀ i : Fin m, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) ∧
    (∀ i : Fin m, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩) ∧
    (∀ i : Fin m, ∃ s : Fin m, ∀ j : Fin n, (σ (i, j)).1 = s) ∧
    (∀ j : Fin n, ∃ t : Fin n, ∀ i : Fin m, (σ (i, j)).2 = t) := by
  obtain ⟨ε', hε'₁, hL'⟩ := reduce_eps_one ε hL
  have hrow0 : ∀ j : Fin n, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩ :=
    first_row_preserved hm hn hr hε'₁ hL' hw hact h00 h0n hm0
  -- Conjugate by `bothExchangeLin m n` to get last-row preservation
  let revP : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr Fin.revPerm Fin.revPerm
  have hrev0m : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
  have hrev0n : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevm0 : Fin.rev (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrevn0 : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  let σB : Equiv.Perm (Fin m × Fin n) := revP.trans (σ.trans revP)
  have hactB : ∀ i j, ((bothExchangeLin m n).comp (L.comp (bothExchangeLin m n)))
      (Matrix.single i j 1) = w (revP (i, j)) •
        Matrix.single (σB (i, j)).1 (σB (i, j)).2 1 := fun i j ↦ by
    simp only [LinearMap.comp_apply, bothExchangeLin_single, hact, map_smul, σB, revP,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
      Fin.revPerm_apply]
  have hB00 : σB (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    simp [σB, revP, hrev0m, hrev0n, hmn, hrevm0, hrevn0]
  have hB0n : σB (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
    simp [σB, revP, hrev0m, hrevn0, hm0, hrevm0, hrev0n]
  have hBm0 : σB (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
    simp [σB, revP, hrevm0, hrev0n, h0n, hrev0m, hrevn0]
  have hrowm_rev := first_row_preserved hm hn hr hε'₁ (conj_bothExchange_preserves ε' hL')
    (fun p ↦ hw (revP p)) hactB hB00 hB0n hBm0
  have hrowm : ∀ j : Fin n, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩ := fun j ↦ by
    have h := hrowm_rev (Fin.rev j)
    simp only [σB, revP, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply, hrev0m, Fin.rev_rev] at h
    exact Fin.rev_injective (h.trans hrevm0.symm)
  -- Conjugate by `transposeLinearEquiv` to get column preservation
  let eT := Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ
  let LT := eT.toLinearMap.comp (L.comp eT.symm.toLinearMap)
  let σT : Equiv.Perm (Fin n × Fin m) :=
    (Equiv.prodComm (Fin n) (Fin m)).trans (σ.trans (Equiv.prodComm (Fin m) (Fin n)))
  have hactT : ∀ j i, LT (Matrix.single j i 1) =
      w (i, j) • Matrix.single (σT (j, i)).1 (σT (j, i)).2 1 := fun j i ↦ by
    have hsingle_symm : eT.symm (Matrix.single j i (1 : ℝ)) = Matrix.single i j 1 := by
      ext r s; simp [eT, Matrix.single_apply, and_comm]
    have hsingle_fwd : ∀ p q, eT (Matrix.single p q (1 : ℝ)) = Matrix.single q p 1 := fun p q ↦ by
      ext r s; simp [eT, Matrix.single_apply, and_comm]
    simp only [LT, LinearMap.comp_apply, LinearEquiv.coe_coe, hsingle_symm, hact, map_smul,
      hsingle_fwd, σT, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.fst_swap,
      Prod.snd_swap]
  have hLT := conj_transpose_preserves ε' hL'
  have hT00 : σT (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    simp [σT, h00]
  have hTnm : σT (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) =
      (⟨n - 1, by omega⟩, ⟨m - 1, by omega⟩) := by simp [σT, hmn]
  have hT0m : σT (⟨0, by omega⟩, ⟨m - 1, by omega⟩) = (⟨0, by omega⟩, ⟨m - 1, by omega⟩) := by
    simp [σT, hm0]
  have hTn0 : σT (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := by
    simp [σT, h0n]
  have hcol0 : ∀ i : Fin m, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩ := fun i ↦ by
    simpa [σT] using
      first_row_preserved hn hm hr hε'₁ hLT (fun p ↦ hw p.swap) hactT hT00 hT0m hTn0 i
  -- Last column via `bothExchange` on `LT`
  let revPT : Equiv.Perm (Fin n × Fin m) := Equiv.prodCongr Fin.revPerm Fin.revPerm
  let σTB : Equiv.Perm (Fin n × Fin m) := revPT.trans (σT.trans revPT)
  have hactTB : ∀ j i, ((bothExchangeLin n m).comp (LT.comp (bothExchangeLin n m)))
      (Matrix.single j i 1) = w (revPT (j, i)).swap •
        Matrix.single (σTB (j, i)).1 (σTB (j, i)).2 1 := fun j i ↦ by
    simp only [LinearMap.comp_apply, bothExchangeLin_single, hactT, map_smul, σTB, revPT,
      Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Prod.map_fst, Prod.map_snd,
      Fin.revPerm_apply, Prod.swap_prod_mk]
  have hTB00 : σTB (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    simp [σTB, revPT, hrev0n, hrev0m, hTnm, hrevn0, hrevm0]
  have hTB0m : σTB (⟨0, by omega⟩, ⟨m - 1, by omega⟩) = (⟨0, by omega⟩, ⟨m - 1, by omega⟩) := by
    simp [σTB, revPT, hrev0n, hrevm0, hTn0, hrevn0, hrev0m]
  have hTBn0 : σTB (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := by
    simp [σTB, revPT, hrevn0, hrev0m, hT0m, hrev0n, hrevm0]
  have hcoln_rev := first_row_preserved hn hm hr hε'₁ (conj_bothExchange_preserves ε' hLT)
    (fun p ↦ hw (revPT p).swap) hactTB hTB00 hTB0m hTBn0
  have hcoln : ∀ i : Fin m, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩ := fun i ↦ by
    have h := hcoln_rev (Fin.rev i)
    simp only [σTB, σT, revPT, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
      Fin.revPerm_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, hrev0n, Fin.rev_rev] at h
    exact Fin.rev_injective (h.trans hrevn0.symm)
  have hrows := every_row_preserved hm hn hr hε'₁ hL' hw hact hrow0 hrowm hcol0
  have hcols_T := every_row_preserved hn hm hr hε'₁ hLT (fun p ↦ hw p.swap) hactT
    (fun i ↦ by simpa [σT] using hcol0 i) (fun i ↦ by simpa [σT] using hcoln i)
    (fun j ↦ by simpa [σT] using hrow0 j)
  have hcols : ∀ j : Fin n, ∃ t : Fin n, ∀ i : Fin m, (σ (i, j)).2 = t := fun j ↦ by
    obtain ⟨t, ht⟩ := hcols_T j
    exact ⟨t, fun i ↦ by simpa [σT] using ht i⟩
  exact ⟨hrow0, hrowm, hcol0, hcoln, hrows, hcols⟩

/-- Under the hypotheses of `pattern_srPreserver_rows_cols`, the monomial permutation `σ` factors
as a product of a row permutation `π₁` and a column permutation `π₂` fixing the first and last
indices. -/
theorem pattern_srPreserver_prod_perm {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∃ (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)),
      (∀ i j, σ (i, j) = (π₁ i, π₂ j)) ∧
      π₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ π₁ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ ∧
      π₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ π₂ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
  obtain ⟨hrow0, hrowm, hcol0, hcoln, hrows, hcols⟩ :=
    pattern_srPreserver_rows_cols hm hn hr ε hL hw hact h00 hmn h0n hm0
  let f₁ : Fin m → Fin m := fun i ↦ (σ (i, ⟨0, by omega⟩)).1
  let f₂ : Fin n → Fin n := fun j ↦ (σ (⟨0, by omega⟩, j)).2
  have hf₁ : ∀ i j, (σ (i, j)).1 = f₁ i := fun i j ↦ by
    obtain ⟨s, hs⟩ := hrows i; rw [hs j, ← hs ⟨0, by omega⟩]
  have hf₂ : ∀ i j, (σ (i, j)).2 = f₂ j := fun i j ↦ by
    obtain ⟨t, ht⟩ := hcols j; rw [ht i, ← ht ⟨0, by omega⟩]
  have hinj₁ : Function.Injective f₁ := fun i₁ i₂ h ↦ by
    have hpair : σ (i₁, ⟨0, by omega⟩) = σ (i₂, ⟨0, by omega⟩) :=
      Prod.ext h ((hf₂ i₁ ⟨0, by omega⟩).trans (hf₂ i₂ ⟨0, by omega⟩).symm)
    exact congrArg Prod.fst (σ.injective hpair)
  have hinj₂ : Function.Injective f₂ := fun j₁ j₂ h ↦ by
    have hpair : σ (⟨0, by omega⟩, j₁) = σ (⟨0, by omega⟩, j₂) :=
      Prod.ext ((hf₁ ⟨0, by omega⟩ j₁).trans (hf₁ ⟨0, by omega⟩ j₂).symm) h
    exact congrArg Prod.snd (σ.injective hpair)
  refine ⟨Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hinj₁),
    Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hinj₂),
    fun i j ↦ Prod.ext (hf₁ i j) (hf₂ i j),
    hrow0 ⟨0, by omega⟩, hrowm ⟨0, by omega⟩, hcol0 ⟨0, by omega⟩, hcoln ⟨0, by omega⟩⟩

end RowColPreservation

/-! ### 4. Positive-diagonal factorization via `L` and `L⁻¹`, and generator action normal forms -/

section FactorizationAndNormalForms

/-- If a fixed-pattern sign-regularity preserver `L` (`2 ≤ m`, `2 ≤ n`, `2 ≤ r`) fixes every
standard matrix-unit position with positive weights, then applying `L` and `L⁻¹` to the all-ones
matrix forces every `2 × 2` minor of weights to vanish, so `L` is a positive diagonal
equivalence. -/
theorem exists_diagEquivLin_of_fixing_perm {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (ε : ℕ → ℤˣ) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {e : Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {w : Fin m × Fin n → ℝ}
    (heL : e.toLinearMap = L)
    (hL : L '' {A | A.IsSignRegularOfOrderWith r ε} = {A | A.IsSignRegularOfOrderWith r ε})
    (hesymm : e.symm '' {A | A.IsSignRegularOfOrderWith r ε} =
      {A | A.IsSignRegularOfOrderWith r ε})
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1) :
    ∃ (d₁ : Fin m → ℝ) (d₂ : Fin n → ℝ),
      (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ L = diagEquivLin d₁ d₂ := by
  let ε' : ℕ → ℤˣ := if ε 1 = 1 then ε else fun k ↦ (-1) ^ k * ε k
  have hε'₁ : ε' 1 = 1 := by
    by_cases h1 : ε 1 = 1
    · simp [ε', h1]
    · have hm1 : ε 1 = -1 := (Int.units_eq_one_or (ε 1)).resolve_left h1
      simp [ε', hm1]
  have hL' : L '' {A | A.IsSignRegularOfOrderWith r ε'} =
      {A | A.IsSignRegularOfOrderWith r ε'} := by
    by_cases h1 : ε 1 = 1
    · simpa [ε', h1] using hL
    · simpa [ε', h1] using (image_isSignRegularOfOrderWith_negSign_iff ε L).mpr hL
  have hesymm' : e.symm '' {A | A.IsSignRegularOfOrderWith r ε'} =
      {A | A.IsSignRegularOfOrderWith r ε'} := by
    by_cases h1 : ε 1 = 1
    · simpa [ε', h1] using hesymm
    · simpa [ε', h1] using
        (image_isSignRegularOfOrderWith_negSign_iff ε e.symm.toLinearMap).mpr hesymm
  have hact_symm : ∀ i j, e.symm.toLinearMap (Matrix.single i j 1) =
      (w (i, j))⁻¹ • Matrix.single i j 1 := fun i j ↦ by
    apply e.injective
    change e (e.symm (Matrix.single i j 1)) = e ((w (i, j))⁻¹ • Matrix.single i j 1)
    rw [e.apply_symm_apply, map_smul]
    have hLij : e (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 := by
      simpa [← heL] using hact i j
    rw [hLij, smul_smul, inv_mul_cancel₀ (hw (i, j)).ne', one_smul]
  have hLJ : (L (onesMatrix m n)).IsSignRegularOfOrderWith r ε' := by
    have hmem : L (onesMatrix m n) ∈ {A | A.IsSignRegularOfOrderWith r ε'} := by
      rw [← hL']
      exact ⟨onesMatrix m n, isSignRegularOfOrderWith_onesMatrix m n r hε'₁, rfl⟩
    exact hmem
  have heJ : (e.symm.toLinearMap (onesMatrix m n)).IsSignRegularOfOrderWith r ε' := by
    have hmem : e.symm (onesMatrix m n) ∈ {A | A.IsSignRegularOfOrderWith r ε'} := by
      rw [← hesymm']
      exact ⟨onesMatrix m n, isSignRegularOfOrderWith_onesMatrix m n r hε'₁, rfl⟩
    exact hmem
  have hLJ_entry : ∀ i j, L (onesMatrix m n) i j = w (i, j) := fun i j ↦ by
    have hact1 : ∀ a b, L (Matrix.single a b 1) =
        w (a, b) • Matrix.single ((1 : Equiv.Perm (Fin m × Fin n)) (a, b)).1
          ((1 : Equiv.Perm (Fin m × Fin n)) (a, b)).2 1 := hact
    have h := monomial_apply_of_single_eq hact1 (onesMatrix m n) i j
    have hid : (1 : Equiv.Perm (Fin m × Fin n)).symm (i, j) = (i, j) := rfl
    simpa [onesMatrix_apply, hid] using h
  have heJ_entry : ∀ i j, e.symm.toLinearMap (onesMatrix m n) i j = (w (i, j))⁻¹ := fun i j ↦ by
    have hact1 : ∀ a b, e.symm.toLinearMap (Matrix.single a b 1) =
        (fun p ↦ (w p)⁻¹) (a, b) • Matrix.single ((1 : Equiv.Perm (Fin m × Fin n)) (a, b)).1
          ((1 : Equiv.Perm (Fin m × Fin n)) (a, b)).2 1 := hact_symm
    have h := monomial_apply_of_single_eq (L := e.symm.toLinearMap)
      (σ := (1 : Equiv.Perm (Fin m × Fin n))) (w := fun p ↦ (w p)⁻¹) hact1 (onesMatrix m n) i j
    have hid : (1 : Equiv.Perm (Fin m × Fin n)).symm (i, j) = (i, j) := rfl
    simpa [onesMatrix_apply, hid] using h
  have hlt_eq : ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}, i₁ < i₂ → j₁ < j₂ →
      w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := by
    intro i₁ i₂ j₁ j₂ hi hj
    set a := w (i₁, j₁)
    set b := w (i₁, j₂)
    set c := w (i₂, j₁)
    set d := w (i₂, j₂)
    have ha : 0 < a := hw _
    have hb : 0 < b := hw _
    have hc : 0 < c := hw _
    have hd : 0 < d := hw _
    have h1 : 0 ≤ (ε' 2 : ℝ) * (a * d - b * c) := by
      simpa [hLJ_entry, a, b, c, d] using hLJ.pairMinor_sign hr hi hj
    have h2 : 0 ≤ (ε' 2 : ℝ) * (a⁻¹ * d⁻¹ - b⁻¹ * c⁻¹) := by
      simpa [heJ_entry, a, b, c, d] using heJ.pairMinor_sign hr hi hj
    have hprod_pos : 0 < a * b * c * d := by positivity
    have h2' : 0 ≤ (a * b * c * d) * ((ε' 2 : ℝ) * (a⁻¹ * d⁻¹ - b⁻¹ * c⁻¹)) :=
      mul_nonneg hprod_pos.le h2
    have halg : (a * b * c * d) * ((ε' 2 : ℝ) * (a⁻¹ * d⁻¹ - b⁻¹ * c⁻¹)) =
        -((ε' 2 : ℝ) * (a * d - b * c)) := by
      field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
      ring
    rw [halg] at h2'
    have hzero : (ε' 2 : ℝ) * (a * d - b * c) = 0 := by linarith
    have hεne : (ε' 2 : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or (ε' 2) with h | h <;> simp [h]
    have hsub : a * d - b * c = 0 := (mul_eq_zero.mp hzero).resolve_left hεne
    linarith
  have hmul : ∀ i₁ i₂ j₁ j₂, w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := by
    intro i₁ i₂ j₁ j₂
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · exact hlt_eq hi hj
      · ring
      · exact (hlt_eq hi hj).symm
    · ring
    · rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
      · linarith [hlt_eq hi hj]
      · ring
      · linarith [hlt_eq hi hj]
  exact eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero (by omega) (by omega) hw hact hmul

/-- Normal-form action on standard matrix units for any square composition in
`srPatternPreserverGen n n`: every matrix unit `E_{ij}` is mapped to a positive scalar multiple of
`E_{p₁, p₂}` where `(p₁, p₂)` is obtained from `(i, j)` by optional transposition and optional
simultaneous index reversal. -/
theorem isCompOf_srPatternPreserverGen_single_action_square {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen n n) L) :
    ∃ (rev tr : Bool) (c : Fin n × Fin n → ℝ), (∀ p, 0 < c p) ∧
      ∀ i j, L (Matrix.single i j 1) =
        let p := if tr then (j, i) else (i, j)
        c (i, j) • Matrix.single (if rev then Fin.rev p.1 else p.1)
          (if rev then Fin.rev p.2 else p.2) 1 := by
  let act : Bool → Bool → Fin n × Fin n → Fin n × Fin n := fun rev tr p ↦
    let q := if tr then (p.2, p.1) else p
    (if rev then Fin.rev q.1 else q.1, if rev then Fin.rev q.2 else q.2)
  have hact_comp : ∀ r₁ t₁ r₂ t₂ p,
      act r₁ t₁ (act r₂ t₂ p) = act (xor r₁ r₂) (xor t₁ t₂) p := by
    intro r₁ t₁ r₂ t₂ p
    cases r₁ <;> cases t₁ <;> cases r₂ <;> cases t₂ <;> simp [act]
  have hgen : ∀ g ∈ srPatternPreserverGen n n,
      ∃ (rev tr : Bool) (c : Fin n × Fin n → ℝ), (∀ p, 0 < c p) ∧
        ∀ i j, g (Matrix.single i j 1) =
          c (i, j) • Matrix.single (act rev tr (i, j)).1 (act rev tr (i, j)).2 1 := by
    intro g hg
    rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨_, rfl⟩
    · refine ⟨false, false, fun p ↦ d₁ p.1 * d₂ p.2,
        fun p ↦ mul_pos (hd₁ p.1) (hd₂ p.2), fun i j ↦ ?_⟩
      ext a b
      simp only [diagEquivLin_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
        act, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; ring
      · ring
    · refine ⟨true, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
      simpa [act] using bothExchangeLin_single i j
    · refine ⟨false, true, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
      ext a b; simp [act, Matrix.single_apply, and_comm]
  obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hL
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons g tl ih =>
    obtain ⟨r₁, t₁, c₁, hc₁, hact₁⟩ := hgen g (hl_mem g List.mem_cons_self)
    cases tl with
    | nil =>
      refine ⟨r₁, t₁, c₁, hc₁, fun i j ↦ ?_⟩
      simpa [act] using hact₁ i j
    | cons g₂ tl₂ =>
      obtain ⟨r₂, t₂, c₂, hc₂, hact₂⟩ :=
        ih (List.cons_ne_nil g₂ tl₂) (fun x hx ↦ hl_mem x (List.mem_cons_of_mem g hx))
      refine ⟨xor r₁ r₂, xor t₁ t₂, fun p ↦ c₁ (act r₂ t₂ p) * c₂ p,
        fun p ↦ mul_pos (hc₁ _) (hc₂ p), fun i j ↦ ?_⟩
      have h2 : (List.foldr LinearMap.comp LinearMap.id (g₂ :: tl₂)) (Matrix.single i j 1) =
          c₂ (i, j) • Matrix.single (act r₂ t₂ (i, j)).1 (act r₂ t₂ (i, j)).2 1 := by
        simpa [act] using hact₂ i j
      rw [List.foldr_cons, LinearMap.comp_apply, h2, map_smul, hact₁, smul_smul, hact_comp]
      simp only [act, mul_comm]

/-- Normal-form action on standard matrix units for any rectangular (`m ≠ n`) composition in
`srPatternPreserverGen m n`: every matrix unit `E_{ij}` is mapped to a positive scalar multiple of
either `E_{ij}` or `E_{Fin.rev i, Fin.rev j}`. -/
theorem isCompOf_srPatternPreserverGen_single_action_ne {m n : ℕ} (hne : m ≠ n)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : IsCompOf (srPatternPreserverGen m n) L) :
    ∃ (rev : Bool) (c : Fin m × Fin n → ℝ), (∀ p, 0 < c p) ∧
      ∀ i j, L (Matrix.single i j 1) =
        c (i, j) • Matrix.single (if rev then Fin.rev i else i)
          (if rev then Fin.rev j else j) 1 := by
  let act : Bool → Fin m × Fin n → Fin m × Fin n := fun rev p ↦
    (if rev then Fin.rev p.1 else p.1, if rev then Fin.rev p.2 else p.2)
  have hact_comp : ∀ r₁ r₂ p, act r₁ (act r₂ p) = act (xor r₁ r₂) p := by
    intro r₁ r₂ p
    cases r₁ <;> cases r₂ <;> simp [act]
  have hgen : ∀ g ∈ srPatternPreserverGen m n,
      ∃ (rev : Bool) (c : Fin m × Fin n → ℝ), (∀ p, 0 < c p) ∧
        ∀ i j, g (Matrix.single i j 1) =
          c (i, j) • Matrix.single (act rev (i, j)).1 (act rev (i, j)).2 1 := by
    intro g hg
    rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | ⟨hmn, rfl⟩
    · refine ⟨false, fun p ↦ d₁ p.1 * d₂ p.2,
        fun p ↦ mul_pos (hd₁ p.1) (hd₂ p.2), fun i j ↦ ?_⟩
      ext a b
      simp only [diagEquivLin_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
        act, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; ring
      · ring
    · refine ⟨true, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
      simpa [act] using bothExchangeLin_single i j
    · exact absurd hmn hne
  obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hL
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons g tl ih =>
    obtain ⟨r₁, c₁, hc₁, hact₁⟩ := hgen g (hl_mem g List.mem_cons_self)
    cases tl with
    | nil =>
      refine ⟨r₁, c₁, hc₁, fun i j ↦ ?_⟩
      simpa [act] using hact₁ i j
    | cons g₂ tl₂ =>
      obtain ⟨r₂, c₂, hc₂, hact₂⟩ :=
        ih (List.cons_ne_nil g₂ tl₂) (fun x hx ↦ hl_mem x (List.mem_cons_of_mem g hx))
      refine ⟨xor r₁ r₂, fun p ↦ c₁ (act r₂ p) * c₂ p,
        fun p ↦ mul_pos (hc₁ _) (hc₂ p), fun i j ↦ ?_⟩
      have h2 : (List.foldr LinearMap.comp LinearMap.id (g₂ :: tl₂)) (Matrix.single i j 1) =
          c₂ (i, j) • Matrix.single (act r₂ (i, j)).1 (act r₂ (i, j)).2 1 := by
        simpa [act] using hact₂ i j
      rw [List.foldr_cons, LinearMap.comp_apply, h2, map_smul, hact₁, smul_smul, hact_comp]
      simp only [act, mul_comm]

end FactorizationAndNormalForms

end Papers.arxiv_2408_02428
