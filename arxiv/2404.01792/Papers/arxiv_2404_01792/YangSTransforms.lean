module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.YangAlgebra

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Explicit $S$-Component Forward and Inverse Transformations and Source Discrepancies

Formalization of eqs. (263)–(273) of Martinić-Bilać, Meljanac, and Mignemi, "Realizations and
star-product of doubly $\kappa$-deformed Yang models" (`arXiv:2404.01792v1`), under standard Lean
axioms.

## Main declarations

- `lowerTriangularS_yangM`, `lowerTriangularS_yangX`, `lowerTriangularS_yangP`,
  `lowerTriangularS_yangP_invBeta`, `lowerTriangularS_yangH`: repaired forward component transforms
  under $\tilde{M} = S \hat{M} S^{\mathsf{T}}$ (correcting eqs. 265–267).
- `lowerTriangularSInv_yangM`, `lowerTriangularSInv_yangX`, `lowerTriangularSInv_yangP`,
  `lowerTriangularSInv_yangP_invBeta`, `lowerTriangularSInv_yangH`, `yangX_eq_lowerTriangularSInv`,
  `yangP_eq_lowerTriangularSInv`, `yangH_eq_lowerTriangularSInv`: repaired inverse component
  transforms expressing $\hat{M}, \hat{x}, \hat{p}, \hat{h}$ in terms of
  $\tilde{M}, \tilde{X}, \tilde{P}, \tilde{H}$ (correcting lines 271–273).
- `lowerTriangularS_eq265_paper_counterexample`, `lowerTriangularS_eq266_paper_counterexample`,
  `lowerTriangularS_eq267_paper_counterexample`, `lowerTriangularSInv_eq271_paper_counterexample`,
  `lowerTriangularSInv_eq272_paper_counterexample`,
  `lowerTriangularSInv_eq273_paper_counterexample`,
  `lowerTriangularS_forward_bSign_paper_counterexample`: genuine-carrier counterexamples over
  $\mathbb{C}$ to the seven errata in lines 265–273 of `main.tex`.

## Source correspondence and errata

- Matches Section 2 (lines 263–273) of `main.tex`
  (`arXiv:2404.01792v1`).
- Specifically, eqs. (265)–(267) in the source accidentally write the inverse coefficients
  ($1/\sigma, 1/\tau$) on the forward expressions $\tilde{X}_i, \tilde{P}_i, \tilde{H}$ and swap
  some signs, while eqs. (271)–(273) omit $\alpha,\beta$ scalings, misprint $\tau$ for $\upsilon$ in
  eq. (272), and misprint $+\sigma b^k$ instead of $-\sigma b^k$ in eq. (273).
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Explicit $S$-component forward & inverse transforms (lines 263–273) and errata -/

section SComponentTransforms

private theorem lowerTriangularS_topLeft {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    ∀ i : Fin 4, ∀ γ : Fin 6,
      lowerTriangularS σ υ τ a b (i.castAdd 2) γ = if γ = i.castAdd 2 then 1 else 0 := by
  intro i γ; induction γ using fin6_cases_castAdd with
  | h4 j => by_cases hij : i = j <;> simp [hij, eq_comm, castAdd2_eq_iff]
  | p4 => simp [(castAdd_ne_four i).symm]
  | p5 => simp [(castAdd_ne_five i).symm]

/-- Forward $S$-component relation $\tilde{M}_{jk} = \hat{M}_{jk}$ (line 263). -/
theorem lowerTriangularS_yangM {R L : Type*} [CommRing R] [AddCommMonoid L] [Module R L]
    (σ υ τ : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (j k : Fin 4) :
    yangM (congruentGen (lowerTriangularS σ υ τ a b) M) j k = yangM M j k :=
  congruentGen_topLeft_castAdd _ (lowerTriangularS_topLeft σ υ τ a b) M j k

/-- True forward relation for $\tilde{X}_j = \sigma \hat{x}_j + \beta a^k \hat{M}_{jk}$
(correcting eq. 265). -/
theorem lowerTriangularS_yangX {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (σ υ τ β : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangX β (congruentGen (lowerTriangularS σ υ τ a b) M) j =
      σ • yangX β M j + β • ∑ k : Fin 4, raise4 a k • yangM M j k := by
  rw [yangX_def, congruentGen_topLeft_col _ (lowerTriangularS_topLeft σ υ τ a b) M j 4]
  simp only [lowerTriangularS_apply_four_castAdd, lowerTriangularS_apply_four_four,
    lowerTriangularS_apply_four_five, zero_smul, add_zero, smul_add, smul_smul, yangX_def]
  rw [add_comm, mul_comm β σ]

/-- True forward relation for $\tilde{P}_j = \tau \hat{p}_j + \alpha \upsilon \hat{M}_{j4} +
\alpha b^k \hat{M}_{jk}$ (correcting eq. 266). -/
theorem lowerTriangularS_yangP {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (σ υ τ α : R) (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP α (congruentGen (lowerTriangularS σ υ τ a b) M) j =
      τ • yangP α M j + (α * υ) • M (j.castAdd 2) 4 +
        α • ∑ k : Fin 4, raise4 b k • yangM M j k := by
  rw [yangP_def, congruentGen_topLeft_col _ (lowerTriangularS_topLeft σ υ τ a b) M j 5]
  simp only [lowerTriangularS_apply_five_castAdd, lowerTriangularS_apply_five_four,
    lowerTriangularS_apply_five_five, smul_add, smul_smul, yangP_def]; module

/-- True forward relation for $\tilde{P}_j$ in terms of $\hat{p}_j, \hat{x}_j, \hat{M}_{jk}$ when
`β` is invertible (correcting eq. 266). -/
theorem lowerTriangularS_yangP_invBeta {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (σ υ τ α β : R) [Invertible β] (a b : Fin 4 → R) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP α (congruentGen (lowerTriangularS σ υ τ a b) M) j =
      τ • yangP α M j + (α * υ * ⅟β) • yangX β M j +
        α • ∑ k : Fin 4, raise4 b k • yangM M j k := by
  rw [lowerTriangularS_yangP]; congr 2
  rw [yangX_def, smul_smul, mul_assoc (α * υ) (⅟β) β, invOf_mul_self, mul_one]

/-- True forward relation for $\tilde{H}$ under $S$ (correcting eq. 267). -/
theorem lowerTriangularS_yangH {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {η : Matrix (Fin 6) (Fin 6) R} (σ υ τ α β : R) (a b : Fin 4 → R)
    {M : Fin 6 → Fin 6 → L} (hM : IsSo15gGenerators i η M) :
    yangH α β (congruentGen (lowerTriangularS σ υ τ a b) M) =
      (σ * τ) • yangH α β M + (α * υ) • ∑ k : Fin 4, raise4 a k • yangX β M k +
        (β * τ) • ∑ k : Fin 4, raise4 a k • yangP α M k -
        (α * σ) • ∑ k : Fin 4, raise4 b k • yangX β M k +
        (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k := by
  have h4k : ∀ k : Fin 4, (α * β * (σ * raise4 b k)) • M 4 (k.castAdd 2) =
      (-(α * β * σ) * raise4 b k) • M (k.castAdd 2) 4 := fun k => by
    rw [hM.antisymm 4 (k.castAdd 2), smul_neg, ← neg_smul]; congr 1; ring
  conv_lhs =>
    rw [yangH_def, congruentGen_def, sum_fin6_split]; simp only [sum_fin6_split]
    simp only [lowerTriangularS_apply_four_castAdd, lowerTriangularS_apply_four_four,
      lowerTriangularS_apply_four_five, lowerTriangularS_apply_five_castAdd,
      lowerTriangularS_apply_five_four, lowerTriangularS_apply_five_five, zero_mul, zero_smul,
      smul_zero, Finset.sum_const_zero, add_zero, hM.diag_zero 4, hM.diag_zero 5, smul_add,
      Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← yangM_def]
    simp only [h4k]
    rw [sum2_mul_smul (α * β), sum_mul_swap_smul (α * β) υ (raise4 a),
      sum_mul_swap_smul (α * β) τ (raise4 a), sum_mul_smul (-(α * β * σ))]
  conv_rhs =>
    simp only [yangH_def, yangX_def, yangP_def, smul_add, smul_sub, Finset.smul_sum, smul_smul]
    rw [sum_mul_swap_smul (α * υ) β (raise4 a), sum_mul_swap_smul (β * τ) α (raise4 a),
      sum_mul_swap_smul (α * σ) β (raise4 b), sum2_mul_smul (α * β)]
  module

private def lowerTriangularSInvSpec {R : Type*} [CommRing R] (σInv υ τInv : R)
    (a b : Fin 4 → R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.of fun μ ν =>
    if _hμ : μ.1 < 4 then
      if _hν : ν.1 < 4 then if μ = ν then 1 else 0 else 0
    else if μ = 4 then
      if hν : ν.1 < 4 then -σInv * raise4 a ⟨ν.1, hν⟩ else if ν = 4 then σInv else 0
    else
      if hν : ν.1 < 4 then τInv * υ * σInv * raise4 a ⟨ν.1, hν⟩ - τInv * raise4 b ⟨ν.1, hν⟩
      else if ν = 4 then -(τInv * υ * σInv) else τInv

private theorem sInvSpec_topLeft {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R)
    (i : Fin 4) (γ : Fin 6) :
    lowerTriangularSInvSpec σInv υ τInv a b (i.castAdd 2) γ =
      if γ = i.castAdd 2 then 1 else 0 := by
  induction γ using fin6_cases_castAdd with
  | h4 k => by_cases hik : i = k <;> simp [lowerTriangularSInvSpec, i.isLt, k.isLt, hik, eq_comm]
  | p4 => simp [lowerTriangularSInvSpec, i.isLt, (castAdd_ne_four i).symm]
  | p5 => simp [lowerTriangularSInvSpec, i.isLt, (castAdd_ne_five i).symm]

private theorem sInvSpec_four_castAdd {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R)
    (k : Fin 4) : lowerTriangularSInvSpec σInv υ τInv a b 4 (k.castAdd 2) = -σInv * raise4 a k := by
  simp [lowerTriangularSInvSpec, k.isLt, -raise4_apply]

private theorem sInvSpec_five_castAdd {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R)
    (k : Fin 4) :
    lowerTriangularSInvSpec σInv υ τInv a b 5 (k.castAdd 2) =
      τInv * υ * σInv * raise4 a k - τInv * raise4 b k := by
  simp [lowerTriangularSInvSpec, k.isLt, -raise4_apply]

private theorem sInvSpec_44 {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R) :
    lowerTriangularSInvSpec σInv υ τInv a b 4 4 = σInv := by simp [lowerTriangularSInvSpec]
private theorem sInvSpec_45 {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R) :
    lowerTriangularSInvSpec σInv υ τInv a b 4 5 = 0 := by simp [lowerTriangularSInvSpec]
private theorem sInvSpec_54 {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R) :
    lowerTriangularSInvSpec σInv υ τInv a b 5 4 = -(τInv * υ * σInv) := by
  simp [lowerTriangularSInvSpec]
private theorem sInvSpec_55 {R : Type*} [CommRing R] (σInv υ τInv : R) (a b : Fin 4 → R) :
    lowerTriangularSInvSpec σInv υ τInv a b 5 5 = τInv := by simp [lowerTriangularSInvSpec]

private theorem lowerTriangularSInv_eq_spec {R : Type*} [CommRing R]
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) :
    lowerTriangularSInv σInv υ τInv a b = lowerTriangularSInvSpec σInv υ τInv a b := by
  have h4 : ∀ j : Fin 4, (4 : Fin 6) ≠ j.castAdd 2 := fun j => (castAdd_ne_four j).symm
  have h5 : ∀ j : Fin 4, (5 : Fin 6) ≠ j.castAdd 2 := fun j => (castAdd_ne_five j).symm
  have hmul : lowerTriangularS σ υ τ a b * lowerTriangularSInvSpec σInv υ τInv a b = 1 := by
    ext μ ν; simp only [Matrix.mul_apply, sum_fin6_split]
    induction μ using fin6_cases_castAdd <;> induction ν using fin6_cases_castAdd
    · simp [lowerTriangularS_topLeft, sInvSpec_topLeft, h4, h5, castAdd2_eq_iff, Matrix.one_apply,
        eq_comm]
    · simp [lowerTriangularS_topLeft, sInvSpec_topLeft, sInvSpec_44, sInvSpec_54, h4, h5,
        castAdd_ne_four]
    · simp [lowerTriangularS_topLeft, sInvSpec_topLeft, sInvSpec_45, sInvSpec_55, h4, h5,
        castAdd_ne_five]
    · next j =>
      suffices raise4 a j + σ * (-σInv * raise4 a j) = 0 by
        simpa [sInvSpec_topLeft, sInvSpec_four_castAdd, sInvSpec_five_castAdd, castAdd2_eq_iff,
          h4, Matrix.one_apply]
      calc raise4 a j + σ * (-σInv * raise4 a j) = raise4 a j * (1 - σ * σInv) := by ring
        _ = 0 := by rw [hσ, sub_self, mul_zero]
    · simp [sInvSpec_topLeft, sInvSpec_44, sInvSpec_54, h4, hσ]
    · simp [sInvSpec_topLeft, sInvSpec_45, sInvSpec_55, h5]
    · next j =>
      suffices raise4 b j + υ * (-σInv * raise4 a j) +
          τ * (τInv * υ * σInv * raise4 a j - τInv * raise4 b j) = 0 by
        simpa [sInvSpec_topLeft, sInvSpec_four_castAdd, sInvSpec_five_castAdd, castAdd2_eq_iff,
          h5, Matrix.one_apply]
      calc raise4 b j + υ * (-σInv * raise4 a j) +
            τ * (τInv * υ * σInv * raise4 a j - τInv * raise4 b j)
          = raise4 b j * (1 - τ * τInv) + υ * σInv * raise4 a j * (τ * τInv - 1) := by ring
        _ = 0 := by rw [hτ, sub_self, mul_zero, mul_zero, add_zero]
    · suffices υ * σInv + τ * -(τInv * υ * σInv) = 0 by
        simpa [sInvSpec_topLeft, sInvSpec_44, sInvSpec_54, h4, h5]
      calc υ * σInv + τ * -(τInv * υ * σInv) = υ * σInv * (1 - τ * τInv) := by ring
        _ = 0 := by rw [hτ, sub_self, mul_zero]
    · simp [sInvSpec_topLeft, sInvSpec_45, sInvSpec_55, h5, hτ]
  calc lowerTriangularSInv σInv υ τInv a b
      = lowerTriangularSInv σInv υ τInv a b *
          (lowerTriangularS σ υ τ a b * lowerTriangularSInvSpec σInv υ τInv a b) := by
        rw [hmul, Matrix.mul_one]
    _ = (lowerTriangularSInv σInv υ τInv a b * lowerTriangularS σ υ τ a b) *
          lowerTriangularSInvSpec σInv υ τInv a b := (Matrix.mul_assoc _ _ _).symm
    _ = lowerTriangularSInvSpec σInv υ τInv a b := by
        rw [lowerTriangularSInv_mul_lowerTriangularS υ a b hσ hτ, Matrix.one_mul]

/-- Inverse $S$-component relation $\hat{M}_{jk} = \tilde{M}_{jk}$. -/
theorem lowerTriangularSInv_yangM {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {σ σInv τ τInv : R} (υ : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1)
    (M : Fin 6 → Fin 6 → L) (j k : Fin 4) :
    yangM (congruentGen (lowerTriangularSInv σInv υ τInv a b) M) j k = yangM M j k := by
  rw [lowerTriangularSInv_eq_spec υ a b hσ hτ]
  exact congruentGen_topLeft_castAdd _ (sInvSpec_topLeft σInv υ τInv a b) M j k

/-- True inverse $S$-component relation
$\hat{x}_j = \sigma^{-1} (\tilde{X}_j - \beta a^k \tilde{M}_{jk})$ (correcting line 271). -/
theorem lowerTriangularSInv_yangX {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {σ σInv τ τInv : R} (υ β : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1)
    (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangX β (congruentGen (lowerTriangularSInv σInv υ τInv a b) M) j =
      σInv • (yangX β M j - β • ∑ k : Fin 4, raise4 a k • yangM M j k) := by
  rw [lowerTriangularSInv_eq_spec υ a b hσ hτ, yangX_def,
    congruentGen_topLeft_col _ (sInvSpec_topLeft σInv υ τInv a b) M j 4]
  simp only [sInvSpec_four_castAdd, sInvSpec_44, sInvSpec_45, zero_smul, add_zero, yangX_def,
    smul_add, smul_sub, smul_smul, Finset.smul_sum]
  have h1 : ∀ k, β * (-σInv * raise4 a k) = -(σInv * β) * raise4 a k := fun _ => by ring
  have h2 : ∀ k, σInv * (β * raise4 a k) = (σInv * β) * raise4 a k := fun _ => by ring
  simp_rw [h1, h2, sum_mul_smul]; module

/-- True inverse $S$-component relation for $\hat{p}_j$ (correcting line 272). -/
theorem lowerTriangularSInv_yangP {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {σ σInv τ τInv : R} (υ α : R) (a b : Fin 4 → R) (hσ : σ * σInv = 1) (hτ : τ * τInv = 1)
    (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP α (congruentGen (lowerTriangularSInv σInv υ τInv a b) M) j =
      τInv • (yangP α M j - α • ∑ k : Fin 4, raise4 b k • yangM M j k) -
        (α * τInv * υ * σInv) • (M (j.castAdd 2) 4 - ∑ k : Fin 4, raise4 a k • yangM M j k) := by
  rw [lowerTriangularSInv_eq_spec υ a b hσ hτ, yangP_def,
    congruentGen_topLeft_col _ (sInvSpec_topLeft σInv υ τInv a b) M j 5]
  simp only [sInvSpec_five_castAdd, sInvSpec_54, sInvSpec_55, yangP_def, smul_add, sub_smul,
    smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  have h1 : ∀ k, α * (τInv * υ * σInv * raise4 a k) = (α * τInv * υ * σInv) * raise4 a k :=
    fun _ => by ring
  have h2 : ∀ k, α * (τInv * raise4 b k) = (τInv * α) * raise4 b k := fun _ => by ring
  have h3 : ∀ k, τInv * (α * raise4 b k) = (τInv * α) * raise4 b k := fun _ => by ring
  simp_rw [h1, h2, h3, sum_mul_smul]; module

/-- True inverse $S$-component relation for $\hat{p}_j$ in terms of $\tilde{P}_j, \tilde{X}_j,
\tilde{M}_{jk}$ when `β` is invertible (correcting line 272). -/
theorem lowerTriangularSInv_yangP_invBeta {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {σ σInv τ τInv : R} (υ α β : R) [Invertible β] (a b : Fin 4 → R) (hσ : σ * σInv = 1)
    (hτ : τ * τInv = 1) (M : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP α (congruentGen (lowerTriangularSInv σInv υ τInv a b) M) j =
      τInv • (yangP α M j - α • ∑ k : Fin 4, raise4 b k • yangM M j k) -
        (α * τInv * υ * σInv * ⅟β) •
          (yangX β M j - β • ∑ k : Fin 4, raise4 a k • yangM M j k) := by
  rw [lowerTriangularSInv_yangP υ α a b hσ hτ M j]; congr 1
  simp only [yangX_def, smul_sub, Finset.smul_sum, smul_smul]
  have hβ : α * τInv * υ * σInv * ⅟β * β = α * τInv * υ * σInv := by
    rw [mul_assoc _ (⅟β) β, invOf_mul_self, mul_one]
  simp only [hβ, show ∀ k, α * τInv * υ * σInv * ⅟β * (β * raise4 a k) =
    α * τInv * υ * σInv * raise4 a k from fun k => by rw [← mul_assoc _ β, hβ]]

/-- True inverse $S$-component relation for $\hat{h}$ under $S^{-1}$ (correcting line 273). -/
theorem lowerTriangularSInv_yangH {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {g : Matrix (Fin 6) (Fin 6) R} {σ σInv τ τInv : R} (υ α β : R) (a b : Fin 4 → R)
    (hσ : σ * σInv = 1) (hτ : τ * τInv = 1) {M : Fin 6 → Fin 6 → L}
    (hM : IsSo15gGenerators i g M) :
    yangH α β (congruentGen (lowerTriangularSInv σInv υ τInv a b) M) =
      (σInv * τInv) • (yangH α β M + α • ∑ k : Fin 4, raise4 b k • yangX β M k -
        β • ∑ k : Fin 4, raise4 a k • yangP α M k +
        (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM M h k) := by
  rw [lowerTriangularSInv_eq_spec υ a b hσ hτ]
  have hM4k : ∀ k : Fin 4,
      (σInv * (τInv * υ * σInv * raise4 a k - τInv * raise4 b k)) • M 4 (k.castAdd 2) =
      (σInv * τInv * raise4 b k - σInv * τInv * υ * σInv * raise4 a k) • M (k.castAdd 2) 4 :=
    fun k => by rw [hM.antisymm 4 (k.castAdd 2), smul_neg, ← neg_smul]; congr 1; ring
  have haa : ∑ h : Fin 4, ∑ k : Fin 4,
      (α * β * (-σInv * raise4 a h * (τInv * υ * σInv * raise4 a k))) •
        M (h.castAdd 2) (k.castAdd 2) = 0 := by
    have hs : ∀ h k, α * β * (-σInv * raise4 a h * (τInv * υ * σInv * raise4 a k)) =
        -(α * β * σInv * τInv * υ * σInv) * (raise4 a h * raise4 a k) := fun _ _ => by ring
    simp_rw [hs, sum2_mul_smul, ← yangM_def, sum_raise4_skew_zero M hM a, smul_zero]
  have hab : ∀ h k, α * β * (-σInv * raise4 a h * (τInv * raise4 b k)) =
      -(α * β * σInv * τInv) * (raise4 a h * raise4 b k) := fun _ _ => by ring
  have hk1 : ∀ k, α * β * (-σInv * raise4 a k * -(τInv * υ * σInv)) =
      (α * β * σInv * τInv * υ * σInv) * raise4 a k := fun _ => by ring
  have hk2 : ∀ k, α * β * (-σInv * raise4 a k * τInv) =
      -(α * β * σInv * τInv) * raise4 a k := fun _ => by ring
  have hk3 : ∀ k, α * β * (σInv * τInv * raise4 b k) =
      (α * β * σInv * τInv) * raise4 b k := fun _ => by ring
  have hk4 : ∀ k, α * β * (σInv * τInv * υ * σInv * raise4 a k) =
      (α * β * σInv * τInv * υ * σInv) * raise4 a k := fun _ => by ring
  have hr1 : ∀ x, σInv * τInv * (α * (raise4 b x * β)) =
      (σInv * τInv * α * β) * raise4 b x := fun _ => by ring
  have hr2 : ∀ x, σInv * τInv * (β * (raise4 a x * α)) =
      (σInv * τInv * β * α) * raise4 a x := fun _ => by ring
  have hr3 : ∀ x y, σInv * τInv * (α * β * (raise4 a x * raise4 b y)) =
      (σInv * τInv * α * β) * (raise4 a x * raise4 b y) := fun _ _ => by ring
  conv_lhs =>
    rw [yangH_def, congruentGen_def, sum_fin6_split]; simp only [sum_fin6_split]
    simp only [sInvSpec_four_castAdd, sInvSpec_five_castAdd, sInvSpec_44, sInvSpec_45, sInvSpec_54,
      sInvSpec_55, zero_mul, zero_smul, smul_zero, Finset.sum_const_zero, add_zero,
      hM.diag_zero 4, hM.diag_zero 5, smul_add, Finset.sum_add_distrib]
    simp only [hM4k]
    simp only [mul_sub, sub_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    simp only [haa]; simp only [hab, hk1, hk2, hk3, hk4]
    rw [sum2_mul_smul, sum_mul_smul, sum_mul_smul, sum_mul_smul]
    simp only [← yangM_def]
  conv_rhs =>
    simp only [yangH_def, yangX_def, yangP_def, smul_add, smul_sub, Finset.smul_sum, smul_smul]
    simp only [hr1, hr2, hr3]
    rw [sum_mul_smul (σInv * τInv * α * β), sum_mul_smul (σInv * τInv * β * α),
      sum2_mul_smul (σInv * τInv * α * β)]
  module

private theorem congruentGen_lowerTriangularSInv_mul {R L : Type*} [CommRing R] [AddCommMonoid L]
    [Module R L] (σ υ τ : R) [Invertible σ] [Invertible τ] (a b : Fin 4 → R)
    (Mhat : Fin 6 → Fin 6 → L) :
    congruentGen (lowerTriangularSInv (⅟σ) υ (⅟τ) a b)
      (congruentGen (lowerTriangularS σ υ τ a b) Mhat) = Mhat := by
  rw [← congruentGen_mul, lowerTriangularSInv_mul_lowerTriangularS υ a b
    (mul_invOf_self σ) (mul_invOf_self τ), congruentGen_one]

/-- Direct inversion of `Mtilde = congruentGen (lowerTriangularS σ υ τ a b) Mhat` for $\hat{x}_j$
when `σ, τ` are invertible. -/
theorem yangX_eq_lowerTriangularSInv {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (σ υ τ β : R) [Invertible σ] [Invertible τ] (a b : Fin 4 → R) (Mhat : Fin 6 → Fin 6 → L)
    (j : Fin 4) :
    yangX β Mhat j = ⅟σ • (yangX β (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j -
      β • ∑ k : Fin 4, raise4 a k •
        yangM (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j k) := by
  nth_rw 1 [← congruentGen_lowerTriangularSInv_mul σ υ τ a b Mhat]
  exact lowerTriangularSInv_yangX υ β a b (mul_invOf_self σ) (mul_invOf_self τ) _ j

/-- Direct inversion of `Mtilde = congruentGen (lowerTriangularS σ υ τ a b) Mhat` for $\hat{p}_j$
when `σ, τ, β` are invertible. -/
theorem yangP_eq_lowerTriangularSInv {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (σ υ τ α β : R) [Invertible σ] [Invertible τ] [Invertible β] (a b : Fin 4 → R)
    (Mhat : Fin 6 → Fin 6 → L) (j : Fin 4) :
    yangP α Mhat j = ⅟τ • (yangP α (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j -
        α • ∑ k : Fin 4, raise4 b k •
          yangM (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j k) -
      (α * ⅟τ * υ * ⅟σ * ⅟β) • (yangX β (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j -
        β • ∑ k : Fin 4, raise4 a k •
          yangM (congruentGen (lowerTriangularS σ υ τ a b) Mhat) j k) := by
  nth_rw 1 [← congruentGen_lowerTriangularSInv_mul σ υ τ a b Mhat]
  exact lowerTriangularSInv_yangP_invBeta υ α β a b (mul_invOf_self σ) (mul_invOf_self τ) _ j

/-- Direct inversion of `Mtilde = congruentGen (lowerTriangularS σ υ τ a b) Mhat` for $\hat{h}$
when `σ, τ` are invertible. -/
theorem yangH_eq_lowerTriangularSInv {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {i : R} {η g : Matrix (Fin 6) (Fin 6) R} (σ υ τ α β : R) [Invertible σ] [Invertible τ]
    (a b : Fin 4 → R) {Mhat : Fin 6 → Fin 6 → L} (hMhat : IsSo15gGenerators i η Mhat)
    (hg : lowerTriangularS σ υ τ a b * η * (lowerTriangularS σ υ τ a b)ᵀ = g) :
    let Mtilde := congruentGen (lowerTriangularS σ υ τ a b) Mhat
    yangH α β Mhat = (⅟σ * ⅟τ) • (yangH α β Mtilde +
      α • ∑ k : Fin 4, raise4 b k • yangX β Mtilde k -
      β • ∑ k : Fin 4, raise4 a k • yangP α Mtilde k +
      (α * β) • ∑ h : Fin 4, ∑ k : Fin 4, (raise4 a h * raise4 b k) • yangM Mtilde h k) := by
  intro Mtilde
  have hMtilde := hMhat.congruence (lowerTriangularS σ υ τ a b) hg
  calc yangH α β Mhat
      = yangH α β (congruentGen (lowerTriangularSInv (⅟σ) υ (⅟τ) a b) Mtilde) := by
        rw [congruentGen_lowerTriangularSInv_mul]
    _ = _ := lowerTriangularSInv_yangH υ α β a b (mul_invOf_self σ) (mul_invOf_self τ) hMtilde

private theorem lts_00 {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 0 0 = 1 := by
  simpa using lowerTriangularS_apply_castAdd σ υ τ a b 0 0
private theorem lts_04 {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 0 4 = 0 := lowerTriangularS_apply_castAdd_four σ υ τ a b 0
private theorem lts_05 {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 0 5 = 0 := lowerTriangularS_apply_castAdd_five σ υ τ a b 0
private theorem lts_40 {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 4 0 = -a 0 := by
  simpa using lowerTriangularS_apply_four_castAdd σ υ τ a b 0
private theorem lts_50 {R : Type*} [Ring R] (σ υ τ : R) (a b : Fin 4 → R) :
    lowerTriangularS σ υ τ a b 5 0 = -b 0 := by
  simpa using lowerTriangularS_apply_five_castAdd σ υ τ a b 0

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (265) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularS_eq265_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (2 : ℂ) 0 1 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangX 1 Mtilde 0 ≠
        (2 : ℂ)⁻¹ • (yangX 1 Mhat 0 - ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangM Mhat 0 k) := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 0) 4)
  simp [yangX_def, yangM_def, congruentGen_def, Fin.sum_univ_six, lts_00, lts_04, lts_40] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (266) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularS_eq266_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (1 : ℂ) 1 2 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangP 1 Mtilde 0 ≠
        (2 : ℂ)⁻¹ • (yangP 1 Mhat 0 - ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangM Mhat 0 k) -
          ((1 : ℂ) / ((1 : ℂ) * 2)) •
            (yangX 1 Mhat 0 - ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangM Mhat 0 k) := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 0) 5)
  simp [yangP_def, yangX_def, yangM_def, congruentGen_def, Fin.sum_univ_six,
    lts_00, lts_05, lts_50] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (267) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularS_eq267_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (1 : ℂ) 0 2 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangH 1 1 Mtilde ≠
        ((1 : ℂ) * 2)⁻¹ • (yangH 1 1 Mhat +
          ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangX 1 Mhat k -
          ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangP 1 Mhat k +
          ∑ h : Fin 4, ∑ k : Fin 4,
            (raise4 (0 : Fin 4 → ℂ) h * raise4 (0 : Fin 4 → ℂ) k) • yangM Mhat h k) := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 4) 5)
  simp [yangH_def, yangX_def, yangP_def, yangM_def, congruentGen_def, Fin.sum_univ_six] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (271) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularSInv_eq271_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (2 : ℂ) 0 1 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangX 1 Mhat 0 ≠
        (2 : ℂ) • yangX 1 Mtilde 0 + ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangM Mtilde 0 k := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 0) 4)
  simp [yangX_def, yangM_def, congruentGen_def, Fin.sum_univ_six, lts_00, lts_04, lts_40] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (272) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularSInv_eq272_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (1 : ℂ) 1 2 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangP 1 Mhat 0 ≠
        (2 : ℂ) • yangP 1 Mtilde 0 + (2 : ℂ) • yangX 1 Mtilde 0 +
          ∑ k : Fin 4, raise4 (0 : Fin 4 → ℂ) k • yangM Mtilde 0 k := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 0) 5)
  simp [yangP_def, yangX_def, yangM_def, congruentGen_def, Fin.sum_univ_six,
    lts_00, lts_05, lts_40, lts_50] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ to eq. (273) of `arXiv:2404.01792v1`. -/
theorem lowerTriangularSInv_eq273_paper_counterexample :
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (1 : ℂ) 0 2 0 0) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangH 1 1 Mhat ≠
        ((1 : ℂ) * 2) • yangH 1 1 Mtilde +
          ∑ k : Fin 4, ((1 : ℂ) * raise4 (0 : Fin 4 → ℂ) k + 0 * raise4 (0 : Fin 4 → ℂ) k) •
            yangX 1 Mtilde k +
          ∑ k : Fin 4, ((2 : ℂ) * raise4 (0 : Fin 4 → ℂ) k) • yangP 1 Mtilde k +
          ∑ h : Fin 4, ∑ k : Fin 4,
            (raise4 (0 : Fin 4 → ℂ) h * raise4 (0 : Fin 4 → ℂ) k) • yangM Mtilde h k := by
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 4) 5)
  simp [yangH_def, yangX_def, yangP_def, yangM_def, congruentGen_def, Fin.sum_univ_six] at he
  norm_num at he

/-- Genuine-carrier counterexample over $\mathbb{C}$ showing the sign error $+\sigma b^k$ in
line 273 even when interpreted as a forward relation for $\tilde{H}$. -/
theorem lowerTriangularS_forward_bSign_paper_counterexample :
    let b : Fin 4 → ℂ := ![1, 0, 0, 0]
    let Mhat := complexGen Complex.I (eta6 ℂ)
    let Mtilde := congruentGen (lowerTriangularS (1 : ℂ) 0 1 0 b) Mhat
    IsSo15gGenerators Complex.I (eta6 ℂ) Mhat ∧
      yangH 1 1 Mtilde ≠
        ((1 : ℂ) * 1) • yangH 1 1 Mhat + ∑ k : Fin 4, ((1 : ℂ) * raise4 b k) • yangX 1 Mhat k := by
  let b : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hM := complexGen_isSo15gGenerators Complex.I_mul_I (eta6_transpose ℂ)
  refine ⟨hM, fun h => ?_⟩
  have he := congrArg Complex.im (congrFun (congrFun h 4) 0)
  simp [yangH_def, yangX_def, congruentGen_def, Fin.sum_univ_six, Fin.sum_univ_four, lts_50] at he
  norm_num at he

end SComponentTransforms

end Papers.arxiv_2404_01792
