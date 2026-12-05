module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sh. Eshmirzayev, U. Bekbaev, "A description
   of automorphisms and derivations of all two-dimensional algebras over an arbitrary field",
   arXiv:2409.08814, https://arxiv.org/abs/2409.08814. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_08814/README.md.
-/

public import Papers.arxiv_2409_08814.CanonicalAlgebras

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphisms and Derivations in Characteristic Not 2 or 3 (Theorem 3.1)

This module formalizes Theorem 3.1 of Sh. Eshmirzayev and U. Bekbaev, *A Description of
Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field*
(`arXiv:2409.08814`, under standard Lean axioms), giving explicit coordinate matrix descriptions
of `autMatrices` and `derMatrices` (together with intrinsic rigidity corollaries) for all twelve
canonical structure-constants families $A_1 \dots A_{12}$ over a field of characteristic different
from $2$ and $3$ (with sharp minimal characteristic hypotheses per family, and including the
boundary value $\beta_1 = 4$ in $A_{10}(\beta_1)$).

## Main declarations

- `Papers.arxiv_2409_08814.autMatrices_algA1`, `Papers.arxiv_2409_08814.derMatrices_algA1`,
  `Papers.arxiv_2409_08814.autMatrices_algA2`, `Papers.arxiv_2409_08814.derMatrices_algA2`,
  `Papers.arxiv_2409_08814.autMatrices_algA3_of_ne_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA3_of_ne_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA3_zero_of_ne`,
  `Papers.arxiv_2409_08814.derMatrices_algA3_zero_of_ne`,
  `Papers.arxiv_2409_08814.autMatrices_algA3_zero_eq`,
  `Papers.arxiv_2409_08814.derMatrices_algA3_zero_eq`,
  `Papers.arxiv_2409_08814.autMatrices_algA4`, `Papers.arxiv_2409_08814.derMatrices_algA4`,
  `Papers.arxiv_2409_08814.autMatrices_algA5`, `Papers.arxiv_2409_08814.derMatrices_algA5`,
  `Papers.arxiv_2409_08814.autMatrices_algA6`, `Papers.arxiv_2409_08814.derMatrices_algA6`,
  `Papers.arxiv_2409_08814.autMatrices_algA7_of_ne_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA7_of_ne_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA7_zero_of_ne`,
  `Papers.arxiv_2409_08814.derMatrices_algA7_zero_of_ne`,
  `Papers.arxiv_2409_08814.autMatrices_algA7_zero_third`,
  `Papers.arxiv_2409_08814.derMatrices_algA7_zero_third`,
  `Papers.arxiv_2409_08814.autMatrices_algA8`, `Papers.arxiv_2409_08814.derMatrices_algA8`,
  `Papers.arxiv_2409_08814.autMatrices_algA9`, `Papers.arxiv_2409_08814.derMatrices_algA9`,
  `Papers.arxiv_2409_08814.autMatrices_algA10`, `Papers.arxiv_2409_08814.derMatrices_algA10`,
  `Papers.arxiv_2409_08814.autMatrices_algA10_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA10_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA10_four`,
  `Papers.arxiv_2409_08814.derMatrices_algA10_four`,
  `Papers.arxiv_2409_08814.autMatrices_algA11_of_ne_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA11_of_ne_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA11_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA11_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA12_of_ne_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA12_of_ne_zero`,
  `Papers.arxiv_2409_08814.autMatrices_algA12_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA12_zero`: complete automorphism and derivation matrix
  sets for $A_1 \dots A_{12}$ (Theorem 3.1).
- `Papers.arxiv_2409_08814.subsingleton_aut_algA1`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA2`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA4`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA6`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA8`: intrinsic automorphism rigidity corollaries.
- `Papers.arxiv_2409_08814.derivationLieAlgebra_algA1_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA2_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA3_eq_bot_of_ne_zero`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA4_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA6_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA7_eq_bot_of_ne_zero`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA8_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA10_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA11_eq_bot_of_ne_zero`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA12_eq_bot_of_ne_zero`: intrinsic derivation
  rigidity corollaries for all derivation-rigid branches of $A_1 \dots A_{12}$.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 3,
Theorem 3.1 (`\label{thm4}`, lines 401–1080).

## Formalization Notes

- In Theorem 3.1 (line 450), the left-hand side of the derivation formula for $A_6$ is written
  $Der(A_6(\alpha_1, \beta_1)) = \{0\}$, a typographical slip for $Der(A_6(\alpha_1, \alpha_4))$
  (confirmed by line 979 of the proof).
- In Theorem 3.1 for $A_{10}(\beta_1)$ (lines 483–498), the statement explicitly treats
  $\beta_1 \neq 0, 4$ and $\beta_1 = 0$ (noting $A_{10}(4) \simeq A_{10}(0)$ on line 760); we also
  export `autMatrices_algA10_four` (from Case 1 on lines 769–773) and `derMatrices_algA10_four` so
  every parameter $\beta_1 \in \mathbb{F}$ is covered directly.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

section CharNe23

variable {F : Type*} [Field F]

private theorem sq_eq_one_cases {d : F} (h : d * d = 1) : d = 1 ∨ d = -1 :=
  (mul_eq_zero.mp (by linear_combination h)).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private theorem mem_aut_mat2Mk_1_0 (M : StructMatrix F) (c d : F) :
    mat2Mk 1 0 c d ∈ autMatrices M ↔
      d ≠ 0 ∧
      (M.α₂ + M.α₃) * c + M.α₄ * (c * c) = 0 ∧
      M.α₂ * (1 - d) - M.α₄ * (c * d) = 0 ∧
      M.α₃ * (1 - d) - M.α₄ * (d * c) = 0 ∧
      M.α₄ * (1 - d * d) = 0 ∧
      c * M.α₁ + d * M.β₁ - M.β₁ - (M.β₂ + M.β₃) * c - M.β₄ * (c * c) = 0 ∧
      c * M.α₂ - M.β₄ * (c * d) = 0 ∧
      c * M.α₃ - M.β₄ * (d * c) = 0 ∧
      c * M.α₄ + M.β₄ * (d - d * d) = 0 := by
  rw [mem_autMatrices_mat2Mk_iff]
  have hd : (1 * d - 0 * c ≠ 0) ↔ d ≠ 0 := by simp
  rw [hd]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨by linear_combination -h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4, by linear_combination h5,
      by linear_combination h6, by linear_combination h7⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ↦
    ⟨by linear_combination -h0, by linear_combination h1, by linear_combination h2,
      by linear_combination h3, by linear_combination h4, by linear_combination h5,
      by linear_combination h6, by linear_combination h7⟩⟩

private theorem mem_der_mat2Mk_0_0 (M : StructMatrix F) (c d : F) :
    mat2Mk 0 0 c d ∈ derMatrices M ↔
      (M.α₂ + M.α₃) * c = 0 ∧
      M.α₄ * c + M.α₂ * d = 0 ∧
      M.α₄ * c + M.α₃ * d = 0 ∧
      2 * M.α₄ * d = 0 ∧
      -M.β₁ * d + (M.β₂ + M.β₃ - M.α₁) * c = 0 ∧
      (M.β₄ - M.α₂) * c = 0 ∧
      (M.β₄ - M.α₃) * c = 0 ∧
      -M.α₄ * c + M.β₄ * d = 0 := by
  rw [mem_derMatrices_mat2Mk_iff]
  exact ⟨fun ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ ↦
    ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2,
      by linear_combination e3, by linear_combination e4, by linear_combination e5,
      by linear_combination e6, by linear_combination e7⟩,
    fun ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ ↦
    ⟨by linear_combination e0, by linear_combination e1, by linear_combination e2,
      by linear_combination e3, by linear_combination e4, by linear_combination e5,
      by linear_combination e6, by linear_combination e7⟩⟩

/-! ### 1. Family $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ -/

/-- Automorphism matrices of $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$
(characteristic-free). -/
theorem autMatrices_algA1 (α₁ α₂ α₄ β₁ : F) :
    autMatrices (algA1 α₁ α₂ α₄ β₁) = {1} :=
  aut_eq_one_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Derivation matrices of $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ (characteristic-free). -/
theorem derMatrices_algA1 (α₁ α₂ α₄ β₁ : F) :
    derMatrices (algA1 α₁ α₂ α₄ β₁) = {0} :=
  der_eq_zero_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Intrinsic automorphism rigidity of $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
theorem subsingleton_aut_algA1 (α₁ α₂ α₄ β₁ : F) :
    Subsingleton ((algA1 α₁ α₂ α₄ β₁).Alg ≃ₙₐ[F] (algA1 α₁ α₂ α₄ β₁).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA1 α₁ α₂ α₄ β₁)

/-- Intrinsic derivation rigidity of $A_1(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
theorem derivationLieAlgebra_algA1_eq_bot (α₁ α₂ α₄ β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA1 α₁ α₂ α₄ β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA1 α₁ α₂ α₄ β₁)

/-! ### 2. Family $A_2(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_2(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$. -/
theorem autMatrices_algA2 {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA2 α₁ α₄ β₂) = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
    (algA2_rightTrace₁ α₁ α₄ β₂) (algA2_rightTrace₂ α₁ α₄ β₂) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
    algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hg
  rcases hg with ⟨_, _, _, _, _, h10, _, _, h13⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
  have hd : d = 1 := by linear_combination h10 + (1 - 2 * α₁ + β₂) * hc
  simp [hc, hd]

/-- Derivation matrices of $A_2(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA2 (h2 : (2 : F) ≠ 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA2 α₁ α₄ β₂) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA2_rightTrace₁ α₁ α₄ β₂) (algA2_rightTrace₂ α₁ α₄ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
    algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hD
  rcases hD with ⟨_, h1, _, h3, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3)).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_2(\alpha_1, \alpha_4, \beta_2)$ for
$\alpha_4 \neq 0$. -/
theorem subsingleton_aut_algA2 {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA2 α₁ α₄ β₂).Alg ≃ₙₐ[F] (algA2 α₁ α₄ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA2 hα₄)

/-- Intrinsic derivation rigidity of $A_2(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$. -/
theorem derivationLieAlgebra_algA2_eq_bot (h2 : (2 : F) ≠ 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA2 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA2 h2 hα₄)

/-! ### 3. Family $A_3(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_3(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$. -/
theorem autMatrices_algA3_of_ne_zero {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA3 α₁ α₄ β₂) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA3_rightTrace₁ α₁ α₄ β₂) (algA3_rightTrace₂ α₁ α₄ β₂) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hg
    rcases hg with ⟨_, _, _, _, h03, _, _, _, h13⟩
    have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
    have hd2 : d * d = 1 := by
      have h : 1 - d * d = 0 := (mul_eq_zero.mp h03).resolve_left hα₄
      linear_combination -h
    rcases sq_eq_one_cases hd2 with hd | hd <;> simp [hc, hd]
  · rintro (rfl | rfl) <;> rw [mem_aut_mat2Mk_1_0] <;>
      simp [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]

/-- Derivation matrices of $A_3(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA3_of_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA3 α₁ α₄ β₂) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA3_rightTrace₁ α₁ α₄ β₂) (algA3_rightTrace₂ α₁ α₄ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
    algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hD
  rcases hD with ⟨_, h1, _, h3, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3)).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_3(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$. -/
theorem derivationLieAlgebra_algA3_eq_bot_of_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₄ β₂ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA3 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA3_of_ne_zero h2 hα₄)

/-- Automorphism matrices of $A_3(\alpha_1, 0, \beta_2)$ when $\beta_2 \neq 2 \alpha_1 - 1$. -/
theorem autMatrices_algA3_zero_of_ne {α₁ β₂ : F} (hβ₂ : β₂ ≠ 2 * α₁ - 1) :
    autMatrices (algA3 α₁ 0 β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, hd, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA3_rightTrace₁ α₁ 0 β₂) (algA3_rightTrace₂ α₁ 0 β₂) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hg
    have hne : β₂ - (2 * α₁ - 1) ≠ 0 := sub_ne_zero.mpr hβ₂
    have hc : c = 0 := (mul_eq_zero.mp (show c * (β₂ - (2 * α₁ - 1)) = 0 by
      linear_combination -hg.2.2.2.2.2.1)).resolve_right hne
    exact ⟨d, hd, by simp [hc]⟩
  · rintro ⟨d, hd, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp [hd, algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]

/-- Derivation matrices of $A_3(\alpha_1, 0, \beta_2)$ when $\beta_2 \neq 2 \alpha_1 - 1$. -/
theorem derMatrices_algA3_zero_of_ne {α₁ β₂ : F} (hβ₂ : β₂ ≠ 2 * α₁ - 1) :
    derMatrices (algA3 α₁ 0 β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
      (algA3_rightTrace₁ α₁ 0 β₂) (algA3_rightTrace₂ α₁ 0 β₂) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hD
    have hne : β₂ - (2 * α₁ - 1) ≠ 0 := sub_ne_zero.mpr hβ₂
    have hc : c = 0 := (mul_eq_zero.mp (show (β₂ - (2 * α₁ - 1)) * c = 0 by
      linear_combination hD.2.2.2.2.1)).resolve_left hne
    exact ⟨d, by simp [hc]⟩
  · rintro ⟨d, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]

/-- Automorphism matrices of $A_3(\alpha_1, 0, 2 \alpha_1 - 1)$. -/
theorem autMatrices_algA3_zero_eq (α₁ : F) :
    autMatrices (algA3 α₁ 0 (2 * α₁ - 1)) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d} := by
  ext g
  refine ⟨fun hg ↦ aut_lowerTri_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 (2 * α₁ - 1)) (algA3_rightTrace₂ α₁ 0 (2 * α₁ - 1)) hg, ?_⟩
  rintro ⟨c, d, hd, rfl⟩
  rw [mem_aut_mat2Mk_1_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  exact ⟨hd, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_3(\alpha_1, 0, 2 \alpha_1 - 1)$. -/
theorem derMatrices_algA3_zero_eq (α₁ : F) :
    derMatrices (algA3 α₁ 0 (2 * α₁ - 1)) = {D | ∃ c d : F, D = mat2Mk 0 0 c d} := by
  ext D
  refine ⟨fun hD ↦ der_lowerRow_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 (2 * α₁ - 1)) (algA3_rightTrace₂ α₁ 0 (2 * α₁ - 1)) hD, ?_⟩
  rintro ⟨c, d, rfl⟩
  rw [mem_der_mat2Mk_0_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 4. Family $A_4(\beta_1, \beta_2)$ -/

/-- Automorphism matrices of $A_4(\beta_1, \beta_2)$ for $\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem autMatrices_algA4 (h2 : (2 : F) ≠ 0) (β₁ β₂ : F) :
    autMatrices (algA4 β₁ β₂) = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
    (algA4_rightTrace₁ β₁ β₂) (algA4_rightTrace₂ β₁ β₂) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA4_α₁, algA4_α₂, algA4_α₃, algA4_α₄,
    algA4_β₁, algA4_β₂, algA4_β₃, algA4_β₄] at hg
  rcases hg with ⟨_, h00, h01, _, _, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination h00)).resolve_left h2
  have hd : d = 1 := by linear_combination -h01
  simp [hc, hd]

/-- Derivation matrices of $A_4(\beta_1, \beta_2)$ for $\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA4 (h2 : (2 : F) ≠ 0) (β₁ β₂ : F) :
    derMatrices (algA4 β₁ β₂) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA4_rightTrace₁ β₁ β₂) (algA4_rightTrace₂ β₁ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA4_α₁, algA4_α₂, algA4_α₃, algA4_α₄,
    algA4_β₁, algA4_β₂, algA4_β₃, algA4_β₄] at hD
  rcases hD with ⟨e0, e1, _, _, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0)).resolve_left h2
  have hd : d = 0 := by linear_combination e1
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_4(\beta_1, \beta_2)$. -/
theorem subsingleton_aut_algA4 (h2 : (2 : F) ≠ 0) (β₁ β₂ : F) :
    Subsingleton ((algA4 β₁ β₂).Alg ≃ₙₐ[F] (algA4 β₁ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA4 h2 β₁ β₂)

/-- Intrinsic derivation rigidity of $A_4(\beta_1, \beta_2)$. -/
theorem derivationLieAlgebra_algA4_eq_bot (h2 : (2 : F) ≠ 0) (β₁ β₂ : F) :
    TauCeti.derivationLieAlgebra F (algA4 β₁ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA4 h2 β₁ β₂)

/-! ### 5. Family $A_5(\alpha_1)$ -/

/-- Automorphism matrices of $A_5(\alpha_1)$ (characteristic-free). -/
theorem autMatrices_algA5 (α₁ : F) :
    autMatrices (algA5 α₁) = {g | ∃ c : F, g = mat2Mk 1 0 c 1} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA5_rightTrace₁ α₁) (algA5_rightTrace₂ α₁) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄,
      algA5_β₁, algA5_β₂, algA5_β₃, algA5_β₄] at hg
    have hd : d = 1 := by linear_combination hg.2.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp only [algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄,
      algA5_β₁, algA5_β₂, algA5_β₃, algA5_β₄]
    exact ⟨one_ne_zero, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_5(\alpha_1)$ (characteristic-free). -/
theorem derMatrices_algA5 (α₁ : F) :
    derMatrices (algA5 α₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
      (algA5_rightTrace₁ α₁) (algA5_rightTrace₂ α₁) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄,
      algA5_β₁, algA5_β₂, algA5_β₃, algA5_β₄] at hD
    have hd : d = 0 := by linear_combination -hD.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA5_α₁, algA5_α₂, algA5_α₃, algA5_α₄,
      algA5_β₁, algA5_β₂, algA5_β₃, algA5_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 6. Family $A_6(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_6(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem autMatrices_algA6 {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA6 α₁ α₄) = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
    (algA6_leftTrace₁ α₁ α₄) (algA6_leftTrace₂ α₁ α₄) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
    algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hg
  rcases hg with ⟨_, _, _, _, _, h10, _, _, h13⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
  have hd : d = 1 := by linear_combination h10 + (1 - 3 * α₁) * hc
  simp [hc, hd]

/-- Derivation matrices of $A_6(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA6 (h2 : (2 : F) ≠ 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA6 α₁ α₄) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA6_leftTrace₁ α₁ α₄) (algA6_leftTrace₂ α₁ α₄) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
    algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hD
  rcases hD with ⟨_, h1, _, h3, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3)).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_6(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem subsingleton_aut_algA6 {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA6 α₁ α₄).Alg ≃ₙₐ[F] (algA6 α₁ α₄).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA6 hα₄)

/-- Intrinsic derivation rigidity of $A_6(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem derivationLieAlgebra_algA6_eq_bot (h2 : (2 : F) ≠ 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA6 α₁ α₄).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA6 h2 hα₄)

/-! ### 7. Family $A_7(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_7(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$. -/
theorem autMatrices_algA7_of_ne_zero {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA7 α₁ α₄) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA7_leftTrace₁ α₁ α₄) (algA7_leftTrace₂ α₁ α₄) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hg
    rcases hg with ⟨_, _, _, _, h03, _, _, _, h13⟩
    have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
    have hd2 : d * d = 1 := by
      have h : 1 - d * d = 0 := (mul_eq_zero.mp h03).resolve_left hα₄
      linear_combination -h
    rcases sq_eq_one_cases hd2 with hd | hd <;> simp [hc, hd]
  · rintro (rfl | rfl) <;> rw [mem_aut_mat2Mk_1_0] <;>
      simp [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]

/-- Derivation matrices of $A_7(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA7_of_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA7 α₁ α₄) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA7_leftTrace₁ α₁ α₄) (algA7_leftTrace₂ α₁ α₄) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
    algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hD
  rcases hD with ⟨_, h1, _, h3, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3)).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_7(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$. -/
theorem derivationLieAlgebra_algA7_eq_bot_of_ne_zero (h2 : (2 : F) ≠ 0) {α₁ α₄ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA7 α₁ α₄).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA7_of_ne_zero h2 hα₄)

/-- Automorphism matrices of $A_7(\alpha_1, 0)$ when $\alpha_1 \neq 3^{-1}$ and
$\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem autMatrices_algA7_zero_of_ne (h3 : (3 : F) ≠ 0) {α₁ : F} (hα₁ : α₁ ≠ (3 : F)⁻¹) :
    autMatrices (algA7 α₁ 0) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  have h3a : 3 * α₁ - 1 ≠ 0 := fun h ↦ hα₁ (by
    apply mul_left_cancel₀ h3
    rw [mul_inv_cancel₀ h3]
    linear_combination h)
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, hd, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA7_leftTrace₁ α₁ 0) (algA7_leftTrace₂ α₁ 0) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hg
    have hc : c = 0 := (mul_eq_zero.mp (show c * (3 * α₁ - 1) = 0 by
      linear_combination hg.2.2.2.2.2.1)).resolve_right h3a
    exact ⟨d, hd, by simp [hc]⟩
  · rintro ⟨d, hd, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp [hd, algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]

/-- Derivation matrices of $A_7(\alpha_1, 0)$ when $\alpha_1 \neq 3^{-1}$ and
$\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem derMatrices_algA7_zero_of_ne (h3 : (3 : F) ≠ 0) {α₁ : F} (hα₁ : α₁ ≠ (3 : F)⁻¹) :
    derMatrices (algA7 α₁ 0) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  have h3a : 1 - 3 * α₁ ≠ 0 := fun h ↦ hα₁ (by
    apply mul_left_cancel₀ h3
    rw [mul_inv_cancel₀ h3]
    linear_combination -h)
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA7_leftTrace₁ α₁ 0) (algA7_leftTrace₂ α₁ 0) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hD
    have hc : c = 0 := (mul_eq_zero.mp (show (1 - 3 * α₁) * c = 0 by
      linear_combination hD.2.2.2.2.1)).resolve_left h3a
    exact ⟨d, by simp [hc]⟩
  · rintro ⟨d, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]

/-- Automorphism matrices of $A_7(3^{-1}, 0)$ for $\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem autMatrices_algA7_zero_third (h3 : (3 : F) ≠ 0) :
    autMatrices (algA7 (3 : F)⁻¹ 0) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d} := by
  have h3i : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
  ext g
  refine ⟨fun hg ↦ aut_lowerTri_of_leftTrace
    (algA7_leftTrace₁ (3 : F)⁻¹ 0) (algA7_leftTrace₂ (3 : F)⁻¹ 0) hg, ?_⟩
  rintro ⟨c, d, hd, rfl⟩
  rw [mem_aut_mat2Mk_1_0]
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
  exact ⟨hd, by ring, by ring, by ring, by ring, by linear_combination c * h3i,
    by ring, by ring, by ring⟩

/-- Derivation matrices of $A_7(3^{-1}, 0)$ for $\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem derMatrices_algA7_zero_third (h3 : (3 : F) ≠ 0) :
    derMatrices (algA7 (3 : F)⁻¹ 0) = {D | ∃ c d : F, D = mat2Mk 0 0 c d} := by
  have h3i : (3 : F) * (3 : F)⁻¹ = 1 := mul_inv_cancel₀ h3
  ext D
  refine ⟨fun hD ↦ der_lowerRow_of_leftTrace
    (algA7_leftTrace₁ (3 : F)⁻¹ 0) (algA7_leftTrace₂ (3 : F)⁻¹ 0) hD, ?_⟩
  rintro ⟨c, d, rfl⟩
  rw [mem_der_mat2Mk_0_0]
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
  exact ⟨by ring, by ring, by ring, by ring, by linear_combination -c * h3i,
    by ring, by ring, by ring⟩

/-! ### 8. Family $A_8(\beta_1)$ -/

/-- Automorphism matrices of $A_8(\beta_1)$ for $\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem autMatrices_algA8 (h2 : (2 : F) ≠ 0) (β₁ : F) :
    autMatrices (algA8 β₁) = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
    (algA8_leftTrace₁ β₁) (algA8_leftTrace₂ β₁) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA8_α₁, algA8_α₂, algA8_α₃, algA8_α₄,
    algA8_β₁, algA8_β₂, algA8_β₃, algA8_β₄] at hg
  rcases hg with ⟨_, h00, h01, _, _, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination h00)).resolve_left h2
  have hd : d = 1 := by linear_combination -h01
  simp [hc, hd]

/-- Derivation matrices of $A_8(\beta_1)$ for $\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA8 (h2 : (2 : F) ≠ 0) (β₁ : F) :
    derMatrices (algA8 β₁) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA8_leftTrace₁ β₁) (algA8_leftTrace₂ β₁) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA8_α₁, algA8_α₂, algA8_α₃, algA8_α₄,
    algA8_β₁, algA8_β₂, algA8_β₃, algA8_β₄] at hD
  rcases hD with ⟨e0, e1, _, _, _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0)).resolve_left h2
  have hd : d = 0 := by linear_combination e1
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_8(\beta_1)$. -/
theorem subsingleton_aut_algA8 (h2 : (2 : F) ≠ 0) (β₁ : F) :
    Subsingleton ((algA8 β₁).Alg ≃ₙₐ[F] (algA8 β₁).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA8 h2 β₁)

/-- Intrinsic derivation rigidity of $A_8(\beta_1)$. -/
theorem derivationLieAlgebra_algA8_eq_bot (h2 : (2 : F) ≠ 0) (β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA8 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA8 h2 β₁)

/-! ### 9. Family $A_9$ -/

/-- Automorphism matrices of $A_9$ for $\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem autMatrices_algA9 (h3 : (3 : F) ≠ 0) :
    autMatrices (algA9 F) = {g | ∃ c : F, g = mat2Mk 1 0 c 1} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA9_leftTrace₁ h3) algA9_leftTrace₂ hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA9_α₁, algA9_α₂, algA9_α₃, algA9_α₄,
      algA9_β₁, algA9_β₂, algA9_β₃, algA9_β₄] at hg
    have hd : d = 1 := by linear_combination hg.2.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp only [algA9_α₁, algA9_α₂, algA9_α₃, algA9_α₄,
      algA9_β₁, algA9_β₂, algA9_β₃, algA9_β₄]
    exact ⟨one_ne_zero, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_9$ for $\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem derMatrices_algA9 (h3 : (3 : F) ≠ 0) :
    derMatrices (algA9 F) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA9_leftTrace₁ h3) algA9_leftTrace₂ hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA9_α₁, algA9_α₂, algA9_α₃, algA9_α₄,
      algA9_β₁, algA9_β₂, algA9_β₃, algA9_β₄] at hD
    have hd : d = 0 := by linear_combination -hD.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA9_α₁, algA9_α₂, algA9_α₃, algA9_α₄,
      algA9_β₁, algA9_β₂, algA9_β₃, algA9_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 10. Family $A_{10}(\beta_1)$ -/

private theorem kron2x2_mul {A B C D : Matrix (Fin 2) (Fin 2) F} :
    kron2x2 A B * kron2x2 C D = kron2x2 (A * C) (B * D) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, kron2x2_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private theorem kron2x2_one :
    kron2x2 (1 : Matrix (Fin 2) (Fin 2) F) 1 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [kron2x2_apply]

private theorem mem_aut_algA10_set2 {β₁ d : F} (h12d : 1 + 2 * d ≠ 0) (hd2 : d ^ 2 + d + 1 ≠ 0)
    (hβ : β₁ = (1 + 2 * d) ^ 2 / (d ^ 2 + d + 1)) :
    mat2Mk (-1 - d) (-(1 + d + d ^ 2) / (1 + 2 * d)) (1 + 2 * d) d ∈
      autMatrices (algA10 β₁) := by
  rw [mem_autMatrices_mat2Mk_iff]
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
    algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
  have hb12 : -(1 + d + d ^ 2) / (1 + 2 * d) * (1 + 2 * d) = -(1 + d + d ^ 2) :=
    div_mul_cancel₀ _ h12d
  have hβd : (d ^ 2 + d + 1) * β₁ = (1 + 2 * d) ^ 2 := by
    rw [hβ, mul_div_cancel₀ _ hd2]
  have hbβ : -(1 + d + d ^ 2) / (1 + 2 * d) * β₁ = -(1 + 2 * d) := by
    apply mul_left_cancel₀ hd2
    calc
      (d ^ 2 + d + 1) * (-(1 + d + d ^ 2) / (1 + 2 * d) * β₁) =
          -(1 + d + d ^ 2) / (1 + 2 * d) * ((d ^ 2 + d + 1) * β₁) := by ring
      _ = -(1 + d + d ^ 2) / (1 + 2 * d) * (1 + 2 * d) * (1 + 2 * d) := by rw [hβd]; ring
      _ = -(1 + d + d ^ 2) * (1 + 2 * d) := by rw [hb12]
      _ = (d ^ 2 + d + 1) * -(1 + 2 * d) := by ring
  generalize -(1 + d + d ^ 2) / (1 + 2 * d) = b at hb12 hbβ ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdet : (-1 - d) * d - b * (1 + 2 * d) = 1 := by linear_combination -hb12
    rw [hdet]
    exact one_ne_zero
  · linear_combination hbβ
  · linear_combination -hb12
  · linear_combination -hb12
  · linear_combination -hb12
  · linear_combination -hβd
  · linear_combination -(-1 - d) * hbβ
  · linear_combination -(-1 - d) * hbβ
  · linear_combination -b * hbβ + hb12

private theorem mem_aut_algA10_set3 {β₁ d : F} (hd0 : d ≠ 0) (h12d : 1 + 2 * d ≠ 0)
    (hβ : β₁ = (d - 1) * (1 + 2 * d) ^ 2 / d ^ 3) :
    mat2Mk (-d) (-(d + d ^ 2) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d ∈
      autMatrices (algA10 β₁) := by
  rw [mem_autMatrices_mat2Mk_iff]
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
    algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
  have h12d' : 1 + d * 2 ≠ 0 := by rwa [mul_comm]
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdet : (-d) * d - -(d + d ^ 2) / (1 + 2 * d) * ((2 * d ^ 2 - d - 1) / d) = -1 := by
      field_simp [hd0, h12d, h12d']
      ring
    rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero
  all_goals
    try rw [hβ]
    field_simp [hd0, hd3, h12d, h12d']
    ring

/-- Automorphism matrices of $A_{10}(\beta_1)$ when $\beta_1 \neq 0, 4$ and
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem autMatrices_algA10 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ0 : β₁ ≠ 0) (hβ4 : β₁ ≠ 4) :
    autMatrices (algA10 β₁) =
      {1} ∪
        {g | ∃ d : F, 1 + 2 * d ≠ 0 ∧ d ^ 2 + d + 1 ≠ 0 ∧
          β₁ = (1 + 2 * d) ^ 2 / (d ^ 2 + d + 1) ∧
          g = mat2Mk (-1 - d) (-(1 + d + d ^ 2) / (1 + 2 * d)) (1 + 2 * d) d} ∪
        {g | ∃ d : F, d ≠ 0 ∧ 1 + 2 * d ≠ 0 ∧
          β₁ = (d - 1) * (1 + 2 * d) ^ 2 / d ^ 3 ∧
          g = mat2Mk (-d) (-(d + d ^ 2) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hg
    rcases hg with ⟨hdet, e0, e1, _, e3, e4, e5, _, e7⟩
    have ha : a = b + 2 * b * d + d ^ 2 := by linear_combination e3
    have hc : c = d - d ^ 2 + b ^ 2 * β₁ := by linear_combination e7
    have hb_fac : b * (1 - d ^ 2 - b * (b + d) * β₁) = 0 := by
      linear_combination e1 - (1 - d) * ha + (b + d) * hc
    have hd_fac : d * (1 - d ^ 2 - b * (b + d) * β₁) = 0 := by
      linear_combination e5 - (1 + d) * hc + b * β₁ * ha
    by_cases hb0 : b = 0
    · subst hb0
      have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [h]; ring)
      have hd2 : d * d = 1 := by
        have h1 : 1 - d ^ 2 - 0 * (0 + d) * β₁ = 0 := (mul_eq_zero.mp hd_fac).resolve_left hd0
        linear_combination -h1
      rcases sq_eq_one_cases hd2 with rfl | rfl
      · left; left
        have ha1 : a = 1 := by linear_combination ha
        have hc0 : c = 0 := by linear_combination hc
        simp [ha1, hc0]
      · right
        have ha1 : a = 1 := by linear_combination ha
        have hc2 : c = -2 := by linear_combination hc
        subst ha1 hc2
        have hβ2 : β₁ = 2 := by
          have h2b : 2 * (β₁ - 2) = 0 := by linear_combination -e4
          exact sub_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_left h2)
        have h1m : (1 : F) + 2 * (-1) ≠ 0 := by
          rw [show (1 : F) + 2 * (-1) = -1 by ring]; exact neg_ne_zero.mpr one_ne_zero
        have h1m' : (1 : F) + (-1) * 2 ≠ 0 := by rwa [mul_comm]
        refine ⟨-1, neg_ne_zero.mpr one_ne_zero, h1m, ?_, ?_⟩
        · rw [hβ2]; field_simp [neg_ne_zero.mpr one_ne_zero, h1m, h1m']; ring
        · rw [mat2Mk_inj]
          refine ⟨by ring, ?_, ?_, rfl⟩
          · field_simp [h1m, h1m']; ring
          · field_simp [neg_ne_zero.mpr one_ne_zero]; ring
    · have hβ_eq : 1 - d ^ 2 - b * (b + d) * β₁ = 0 := (mul_eq_zero.mp hb_fac).resolve_left hb0
      by_cases hbd : b + d = 0
      · have hd2 : d * d = 1 := by
          have h : 1 - d ^ 2 = 0 := by linear_combination hβ_eq + b * β₁ * hbd
          linear_combination -h
        rcases sq_eq_one_cases hd2 with rfl | rfl
        · have hb1 : b = -1 := by linear_combination hbd
          subst hb1
          have ha2 : a = -2 := by linear_combination ha
          have hcβ : c = β₁ := by linear_combination hc
          have hβ3 : β₁ = 3 := by
            have hmul : β₁ * (β₁ - 3) = 0 := by rw [ha2, hcβ] at e4; linear_combination e4
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hβ0)
          have h12 : (1 : F) + 2 * 1 ≠ 0 := by rw [show (1 : F) + 2 * 1 = 3 by ring]; exact h3
          have hd2' : (1 : F) ^ 2 + 1 + 1 ≠ 0 := by
            rw [show (1 : F) ^ 2 + 1 + 1 = 3 by ring]; exact h3
          left; right
          refine ⟨1, h12, hd2', ?_, ?_⟩
          · rw [hβ3]
            have heq : ((1 : F) + 2 * 1) ^ 2 / ((1 : F) ^ 2 + 1 + 1) = 3 := by
              rw [show ((1 : F) + 2 * 1) ^ 2 = 3 * 3 by ring,
                show (1 : F) ^ 2 + 1 + 1 = 3 by ring, mul_div_cancel_right₀ _ h3]
            exact heq.symm
          · rw [mat2Mk_inj]
            refine ⟨by linear_combination ha2, ?_, ?_, rfl⟩
            · rw [show (1 : F) + 1 + 1 ^ 2 = 3 by ring, show (1 : F) + 2 * 1 = 3 by ring,
                neg_div, div_self h3]
            · linear_combination hcβ + hβ3
        · have hb1 : b = 1 := by linear_combination hbd
          subst hb1
          have ha0 : a = 0 := by linear_combination ha
          have hcβ : c = β₁ - 2 := by linear_combination hc
          have hβ1 : β₁ = 1 := by
            have hmul : (β₁ - 1) * (β₁ - 4) = 0 := by rw [ha0, hcβ] at e4; linear_combination e4
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hβ4))
          have h12 : (1 : F) + 2 * (-1) ≠ 0 := by
            rw [show (1 : F) + 2 * (-1) = -1 by ring]; exact neg_ne_zero.mpr one_ne_zero
          have hd2' : (-1 : F) ^ 2 + (-1) + 1 ≠ 0 := by
            rw [show (-1 : F) ^ 2 + (-1) + 1 = 1 by ring]; exact one_ne_zero
          left; right
          refine ⟨-1, h12, hd2', ?_, ?_⟩
          · rw [hβ1, show (1 : F) + 2 * (-1) = -1 by ring,
              show (-1 : F) ^ 2 + (-1) + 1 = 1 by ring]
            ring
          · rw [mat2Mk_inj]
            refine ⟨by linear_combination ha0, ?_, ?_, rfl⟩
            · rw [show (1 : F) + (-1) + (-1) ^ 2 = 1 by ring,
                show (1 : F) + 2 * (-1) = -1 by ring]
              ring
            · linear_combination hcβ + hβ1
      · have hd1 : 1 - d ≠ 0 := by
          intro h
          have hd_eq : d = 1 := by linear_combination -h
          have h0 : b * (b + d) * β₁ = 0 := by linear_combination -hβ_eq + (1 + d) * h
          exact hβ0 ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hb0 hbd))
        have hbc : (b + d) * c = (1 - d) * a := by
          linear_combination (b + d) * hc - (1 - d) * ha - b * hβ_eq
        have hpoly_mul : (1 - d) * ((b + d) * (1 + d) -
            (1 + 2 * b + d) * (b + 2 * b * d + d ^ 2) ^ 2) = 0 := by
          have hbc' : (b + d) * c = (1 - d) * (b + 2 * b * d + d ^ 2) := by rw [← ha, hbc]
          have he0' : (b + d) ^ 2 * (b * β₁) =
              (b + d) ^ 2 * (2 * (b + 2 * b * d + d ^ 2) * c + c ^ 2) := by
            rw [← ha]
            linear_combination (b + d) ^ 2 * e0
          linear_combination he0' + (b + d) * hβ_eq +
            (2 * (b + d) * (b + 2 * b * d + d ^ 2) + (b + d) * c +
              (1 - d) * (b + 2 * b * d + d ^ 2)) * hbc'
        have hpoly :
            (b + d) * (1 + d) - (1 + 2 * b + d) * (b + 2 * b * d + d ^ 2) ^ 2 = 0 :=
          (mul_eq_zero.mp hpoly_mul).resolve_left hd1
        by_cases h12d : 1 + 2 * d = 0
        · have hd_eq : d = -(2 : F)⁻¹ := by field_simp [h2]; linear_combination h12d
          rw [hd_eq] at hpoly hβ_eq
          have h3b : 3 * (4 * b - 3) = 0 := by
            field_simp [h2] at hpoly; linear_combination hpoly
          have h4b : 4 * b = 3 := by
            have h : 4 * b - 3 = 0 := (mul_eq_zero.mp h3b).resolve_left h3
            linear_combination h
          have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
          have hb_eq : b = 3 * (4 : F)⁻¹ := by field_simp [h4]; linear_combination h4b
          rw [hb_eq] at hβ_eq
          have h12 : (12 : F) ≠ 0 := by
            rw [show (12 : F) = 4 * 3 by ring]; exact mul_ne_zero h4 h3
          have h12β : 12 * (β₁ - 4) = 0 := by
            field_simp [h2, h4] at hβ_eq; linear_combination -hβ_eq
          exact False.elim (hβ4 (sub_eq_zero.mp ((mul_eq_zero.mp h12β).resolve_left h12)))
        · have hfac :
              (2 * b - (1 - d)) * ((1 + 2 * d) * b + (1 + d + d ^ 2)) *
                ((1 + 2 * d) * b + (d + d ^ 2)) = 0 := by
            linear_combination -hpoly
          rcases mul_eq_zero.mp hfac with h12 | hf3
          · rcases mul_eq_zero.mp h12 with hf1 | hf2
            · have hdp1 : 1 + d ≠ 0 := by
                intro h
                have h2b : 2 * (b - 1) = 0 := by linear_combination hf1 - h
                have hb1 : b = 1 := sub_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_left h2)
                exact hbd (by linear_combination hb1 + h)
              have hmul : (1 - d) * (1 + d) * (β₁ - 4) = 0 := by
                linear_combination -4 * hβ_eq - (2 * b + 2 * d) * β₁ * hf1 -
                  (1 - d) * β₁ * hf1
              exact False.elim (hβ4 (sub_eq_zero.mp
                ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd1 hdp1))))
            · have hd2 : d ^ 2 + d + 1 ≠ 0 := by
                intro h
                have h0 : (1 + 2 * d) * b = 0 := by linear_combination hf2 - h
                exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
              have hb12 : (1 + 2 * d) * b = -(1 + d + d ^ 2) := by linear_combination hf2
              have hbd12 : (1 + 2 * d) * (b + d) = d ^ 2 - 1 := by linear_combination hf2
              have hb_val : b = -(1 + d + d ^ 2) / (1 + 2 * d) :=
                eq_div_of_mul_eq h12d (by linear_combination hb12)
              have ha_val : a = -1 - d := by linear_combination ha + hf2
              have hdm : d ^ 2 - 1 ≠ 0 := by
                intro h
                have h0 : (1 + 2 * d) * (b + d) = 0 := by linear_combination hbd12 + h
                exact hbd ((mul_eq_zero.mp h0).resolve_left h12d)
              have hβ_val : β₁ = (1 + 2 * d) ^ 2 / (d ^ 2 + d + 1) := by
                have hprod :
                    (1 + 2 * d) ^ 2 * (b * (b + d)) = -(1 + d + d ^ 2) * (d ^ 2 - 1) := by
                  calc
                    (1 + 2 * d) ^ 2 * (b * (b + d)) =
                        ((1 + 2 * d) * b) * ((1 + 2 * d) * (b + d)) := by ring
                    _ = -(1 + d + d ^ 2) * (d ^ 2 - 1) := by rw [hb12, hbd12]
                have hmul : (d ^ 2 - 1) * ((d ^ 2 + d + 1) * β₁ - (1 + 2 * d) ^ 2) = 0 := by
                  linear_combination (1 + 2 * d) ^ 2 * hβ_eq + β₁ * hprod
                have heq := (mul_eq_zero.mp hmul).resolve_left hdm
                exact eq_div_of_mul_eq hd2 (by linear_combination heq)
              have hc_val : c = 1 + 2 * d := by
                have hmul : (d ^ 2 - 1) * (c - (1 + 2 * d)) = 0 := by
                  calc
                    (d ^ 2 - 1) * (c - (1 + 2 * d)) =
                        (d ^ 2 - 1) * c - (d ^ 2 - 1) * (1 + 2 * d) := by ring
                    _ = ((1 + 2 * d) * (b + d)) * c - (d ^ 2 - 1) * (1 + 2 * d) := by
                      rw [hbd12]
                    _ = (1 + 2 * d) * ((b + d) * c) - (d ^ 2 - 1) * (1 + 2 * d) := by ring
                    _ = (1 + 2 * d) * ((1 - d) * (-1 - d)) - (d ^ 2 - 1) * (1 + 2 * d) := by
                      rw [hbc, ha_val]
                    _ = 0 := by ring
                exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdm)
              left; right
              exact ⟨d, h12d, hd2, hβ_val, by rw [ha_val, hb_val, hc_val]⟩
          · have hd0 : d ≠ 0 := by
              intro h
              have h0 : (1 + 2 * d) * b = 0 := by
                linear_combination hf3 - (d + 1) * h
              exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
            have hb12 : (1 + 2 * d) * b = -(d + d ^ 2) := by linear_combination hf3
            have hbd12 : (1 + 2 * d) * (b + d) = d ^ 2 := by linear_combination hf3
            have hb_val : b = -(d + d ^ 2) / (1 + 2 * d) :=
              eq_div_of_mul_eq h12d (by linear_combination hb12)
            have ha_val : a = -d := by linear_combination ha + hf3
            have hdp1 : 1 + d ≠ 0 := by
              intro h
              have h0 : (1 + 2 * d) * b = 0 := by linear_combination hf3 - d * h
              exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
            have hβ_val : β₁ = (d - 1) * (1 + 2 * d) ^ 2 / d ^ 3 := by
              have hprod : (1 + 2 * d) ^ 2 * (b * (b + d)) = -(d + d ^ 2) * d ^ 2 := by
                calc
                  (1 + 2 * d) ^ 2 * (b * (b + d)) =
                      ((1 + 2 * d) * b) * ((1 + 2 * d) * (b + d)) := by ring
                  _ = -(d + d ^ 2) * d ^ 2 := by rw [hb12, hbd12]
              have hmul : (1 + d) * (d ^ 3 * β₁ - (d - 1) * (1 + 2 * d) ^ 2) = 0 := by
                linear_combination (1 + 2 * d) ^ 2 * hβ_eq + β₁ * hprod
              have heq := (mul_eq_zero.mp hmul).resolve_left hdp1
              have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
              exact eq_div_of_mul_eq hd3 (by linear_combination heq)
            have hc_val : c = (2 * d ^ 2 - d - 1) / d := by
              have hmul : d * (d * c - (2 * d ^ 2 - d - 1)) = 0 := by
                calc
                  d * (d * c - (2 * d ^ 2 - d - 1)) =
                      ((1 + 2 * d) * (b + d)) * c - d * (2 * d ^ 2 - d - 1) := by
                    rw [hbd12]; ring
                  _ = (1 + 2 * d) * ((b + d) * c) - d * (2 * d ^ 2 - d - 1) := by ring
                  _ = (1 + 2 * d) * ((1 - d) * (-d)) - d * (2 * d ^ 2 - d - 1) := by
                    rw [hbc, ha_val]
                  _ = 0 := by ring
              have heq := (mul_eq_zero.mp hmul).resolve_left hd0
              exact eq_div_of_mul_eq hd0 (by linear_combination heq)
            right
            exact ⟨d, hd0, h12d, hβ_val, by rw [ha_val, hb_val, hc_val]⟩
  · rintro ((rfl | ⟨d, h12d, hd2, hβ, rfl⟩) | ⟨d, hd0, h12d, hβ, rfl⟩)
    · exact one_mem_autMatrices _
    · exact mem_aut_algA10_set2 h12d hd2 hβ
    · exact mem_aut_algA10_set3 hd0 h12d hβ

/-- Derivation matrices of $A_{10}(\beta_1)$ when $\beta_1 \neq 0, 4$ and
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem derMatrices_algA10 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ0 : β₁ ≠ 0) (hβ4 : β₁ ≠ 4) :
    derMatrices (algA10 β₁) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
    ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
  rw [mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
    algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have h2a_d : 2 * a - d = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left hβ0
  have hcd : c + d = 0 := by linear_combination e1
  have hbd3 : 3 * (2 * b + d) = 0 := by linear_combination 2 * e3 + h2a_d
  have h2bd : 2 * b + d = 0 := (mul_eq_zero.mp hbd3).resolve_left h3
  have hb_mul : b * (β₁ - 4) = 0 := by linear_combination -e0 + 2 * hcd - 2 * h2bd
  have hb : b = 0 := (mul_eq_zero.mp hb_mul).resolve_right (sub_ne_zero.mpr hβ4)
  have hd : d = 0 := by linear_combination h2bd - 2 * hb
  have hc : c = 0 := by linear_combination hcd - hd
  have ha : a = 0 :=
    (mul_eq_zero.mp (show 2 * a = 0 by linear_combination h2a_d + hd)).resolve_left h2
  simp [ha, hb, hc, hd]

/-- Intrinsic derivation rigidity of $A_{10}(\beta_1)$ when $\beta_1 \neq 0, 4$. -/
theorem derivationLieAlgebra_algA10_eq_bot (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ0 : β₁ ≠ 0) (hβ4 : β₁ ≠ 4) :
    TauCeti.derivationLieAlgebra F (algA10 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA10 h2 h3 hβ0 hβ4)

/-- Automorphism matrices of $A_{10}(0)$ (characteristic-free). -/
theorem autMatrices_algA10_zero :
    autMatrices (algA10 (0 : F)) =
      {g | ∃ a : F, 3 * a + 1 ≠ 0 ∧ g = mat2Mk (3 * a + 1) a 0 1} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hg
    rcases hg with ⟨hdet, _, _, _, e3, e4, _, _, e7⟩
    have hc : c = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hc, h]; ring)
    have hd : d = 1 := by
      have h : d * (d - 1) = 0 := by linear_combination e7 - hc
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
    subst hc hd
    have ha : a = 3 * b + 1 := by linear_combination e3
    exact ⟨b, by simpa [ha] using hdet, by rw [ha]⟩
  · rintro ⟨a, ha, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
    exact ⟨by simpa using ha, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_{10}(0)$ for $\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem derMatrices_algA10_zero (h2 : (2 : F) ≠ 0) :
    derMatrices (algA10 (0 : F)) = {D | ∃ a : F, D = mat2Mk (3 * a) a 0 0} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hD
    rcases hD with ⟨e0, e1, _, e3, _, _, _, _⟩
    have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0)).resolve_left h2
    have hd : d = 0 := by linear_combination e1 - hc
    have ha : a = 3 * b := by linear_combination -e3 + 2 * hd
    exact ⟨b, by simp [ha, hc, hd]⟩
  · rintro ⟨a, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Automorphism matrices of the boundary algebra $A_{10}(4)$ for
$\mathrm{Char}(\mathbb{F}) \neq 2$. -/
theorem autMatrices_algA10_four (h2 : (2 : F) ≠ 0) :
    autMatrices (algA10 (4 : F)) =
      {g | ∃ d : F, 3 * d - 1 ≠ 0 ∧ g = mat2Mk ((1 + d) / 2) ((1 - d) / 2) (1 - d) d} := by
  let P : Matrix (Fin 2) (Fin 2) F := mat2Mk 1 0 (-2) (-1)
  have hP2 : P * P = 1 := by
    rw [mul_mat2Mk, ← mat2Mk_one, mat2Mk_inj]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hK2 : kron2x2 P P * kron2x2 P P = 1 := by rw [kron2x2_mul, hP2, kron2x2_one]
  have hconj0 :
      P * (algA10 (0 : F)).toMatrix2x4 = (algA10 (4 : F)).toMatrix2x4 * kron2x2 P P := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply] <;> ring
  have hconj4 :
      P * (algA10 (4 : F)).toMatrix2x4 = (algA10 (0 : F)).toMatrix2x4 * kron2x2 P P := by
    calc
      P * (algA10 (4 : F)).toMatrix2x4 =
          P * ((algA10 (4 : F)).toMatrix2x4 * (kron2x2 P P * kron2x2 P P)) := by
        rw [hK2, Matrix.mul_one]
      _ = P * (P * (algA10 (0 : F)).toMatrix2x4) * kron2x2 P P := by
        rw [← Matrix.mul_assoc ((algA10 (4 : F)).toMatrix2x4), ← hconj0]
        simp only [Matrix.mul_assoc]
      _ = (algA10 (0 : F)).toMatrix2x4 * kron2x2 P P := by
        rw [← Matrix.mul_assoc P, hP2, Matrix.one_mul]
  have hiff : ∀ g : Matrix (Fin 2) (Fin 2) F,
      g ∈ autMatrices (algA10 (4 : F)) ↔ P * g * P ∈ autMatrices (algA10 (0 : F)) := by
    intro g
    rw [mem_autMatrices_iff, mem_autMatrices_iff]
    have hdet : (P * g * P).det = g.det := by
      simp [P, Matrix.det_mul]
    rw [hdet]
    refine and_congr_right fun _ ↦ ?_
    have hL : (P * g * P) * (algA10 (0 : F)).toMatrix2x4 =
        P * (g * (algA10 (4 : F)).toMatrix2x4) * kron2x2 P P := by
      calc
        (P * g * P) * (algA10 (0 : F)).toMatrix2x4 =
            P * g * (P * (algA10 (0 : F)).toMatrix2x4) := Matrix.mul_assoc _ _ _
        _ = P * g * ((algA10 (4 : F)).toMatrix2x4 * kron2x2 P P) := by rw [hconj0]
        _ = P * (g * (algA10 (4 : F)).toMatrix2x4) * kron2x2 P P := by
          simp only [Matrix.mul_assoc]
    have hR : (algA10 (0 : F)).toMatrix2x4 * kron2x2 (P * g * P) (P * g * P) =
        P * ((algA10 (4 : F)).toMatrix2x4 * kron2x2 g g) * kron2x2 P P := by
      calc
        (algA10 (0 : F)).toMatrix2x4 * kron2x2 (P * g * P) (P * g * P) =
            ((algA10 (0 : F)).toMatrix2x4 * kron2x2 P P) * kron2x2 g g * kron2x2 P P := by
          rw [← kron2x2_mul, ← kron2x2_mul]
          simp only [Matrix.mul_assoc]
        _ = (P * (algA10 (4 : F)).toMatrix2x4) * kron2x2 g g * kron2x2 P P := by rw [← hconj4]
        _ = P * ((algA10 (4 : F)).toMatrix2x4 * kron2x2 g g) * kron2x2 P P := by
          simp only [Matrix.mul_assoc]
    rw [hL, hR]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    calc
      g * (algA10 (4 : F)).toMatrix2x4 =
          P * (P * (g * (algA10 (4 : F)).toMatrix2x4) * kron2x2 P P) * kron2x2 P P := by
        simp only [Matrix.mul_assoc, hK2, Matrix.mul_one]
        rw [← Matrix.mul_assoc P P, hP2, Matrix.one_mul]
      _ = P * (P * ((algA10 (4 : F)).toMatrix2x4 * kron2x2 g g) * kron2x2 P P) *
          kron2x2 P P := by
        rw [h]
      _ = (algA10 (4 : F)).toMatrix2x4 * kron2x2 g g := by
        simp only [Matrix.mul_assoc, hK2, Matrix.mul_one]
        rw [← Matrix.mul_assoc P P, hP2, Matrix.one_mul]
  ext g
  rw [hiff g, autMatrices_algA10_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hPgP⟩
    refine ⟨2 * a + 1, ?_, ?_⟩
    · have heq : 3 * (2 * a + 1) - 1 = 2 * (3 * a + 1) := by ring
      rw [heq]
      exact mul_ne_zero h2 ha
    · calc
        g = P * (P * g * P) * P := by
          rw [Matrix.mul_assoc P g P, ← Matrix.mul_assoc P P, hP2, Matrix.one_mul,
            Matrix.mul_assoc, hP2, Matrix.mul_one]
        _ = P * mat2Mk (3 * a + 1) a 0 1 * P := by rw [hPgP]
        _ = mat2Mk ((1 + (2 * a + 1)) / 2) ((1 - (2 * a + 1)) / 2)
            (1 - (2 * a + 1)) (2 * a + 1) := by
          simp only [P, mul_mat2Mk, mat2Mk_inj]
          refine ⟨by field_simp [h2]; ring, by field_simp [h2]; ring, by ring, by ring⟩
  · rintro ⟨d, hd, rfl⟩
    refine ⟨(d - 1) / 2, ?_, ?_⟩
    · have heq : 3 * ((d - 1) / 2) + 1 = (3 * d - 1) / 2 := by field_simp [h2]; ring
      rw [heq]
      exact div_ne_zero hd h2
    · simp only [P, mul_mat2Mk, mat2Mk_inj]
      refine ⟨by field_simp [h2]; ring, by field_simp [h2]; ring,
        by field_simp [h2]; ring, by field_simp [h2]; ring⟩

/-- Derivation matrices of the boundary algebra $A_{10}(4)$ for
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem derMatrices_algA10_four (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    derMatrices (algA10 (4 : F)) = {D | ∃ a : F, D = mat2Mk a (-a) (-2 * a) (2 * a)} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, e4, _, _, _⟩
    have h4 : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by ring]
      exact mul_ne_zero h2 h2
    have h2a_d : 2 * a - d = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left h4
    have hd : d = 2 * a := by linear_combination -h2a_d
    have hc : c = -2 * a := by linear_combination e1 - hd
    have hab3 : 3 * (a + b) = 0 := by linear_combination e3 + 2 * h2a_d
    have hb : b = -a := by
      have hab : a + b = 0 := (mul_eq_zero.mp hab3).resolve_left h3
      linear_combination hab
    exact ⟨a, by simp [hb, hc, hd]⟩
  · rintro ⟨a, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 11. Family $A_{11}(\beta_1)$ -/

/-- Automorphism matrices of $A_{11}(\beta_1)$ when $\beta_1 \neq 0$ (characteristic-free). -/
theorem autMatrices_algA11_of_ne_zero {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA11 β₁) =
      {g | ∃ a : F, a ^ 3 = 1 ∧ g = mat2Mk a 0 0 (a ^ 2)} ∪
        {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hg
    rcases hg with ⟨hdet, e0, e1, _, e3, e4, _, _, e7⟩
    rcases mul_eq_zero.mp (show c * d = 0 by linear_combination -e1) with hc | hd
    · have hb : b = 0 := (mul_eq_zero.mp (by linear_combination e0 + c * hc)).resolve_right hβ₁
      have ha0 : a ≠ 0 := fun h ↦ hdet (by rw [h, hc]; ring)
      have hd_eq : d = a ^ 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp (show β₁ * (d - a ^ 2) = 0 by
          linear_combination e4)).resolve_left hβ₁)
      have ha3 : a ^ 3 = 1 := by
        have h : a * (a ^ 3 - 1) = 0 := by linear_combination -e3 - (a ^ 2 + d) * hd_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha0)
      left
      exact ⟨a, ha3, by simp [hb, hc, hd_eq]⟩
    · have ha : a = 0 := by linear_combination e3 + d * hd
      have hb0 : b ≠ 0 := fun h ↦ hdet (by rw [h, hd]; ring)
      have hc_eq : c = β₁ * b ^ 2 := by linear_combination e7
      have hbinv3 : b⁻¹ ^ 3 = β₁ := by
        have hmul : b * β₁ * (b ^ 3 * β₁ - 1) = 0 := by
          linear_combination -e0 - (c + β₁ * b ^ 2) * hc_eq
        have h1 : b ^ 3 * β₁ = 1 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hb0 hβ₁))
        have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb0
        field_simp [hb0, hb3]
        linear_combination -h1
      have hc_inv : c = b⁻¹ := by
        rw [hc_eq, ← hbinv3]
        have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb0
        field_simp [hb0, hb3]
      right
      exact ⟨b, hb0, hbinv3, by simp [ha, hc_inv, hd]⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, hβ, rfl⟩)
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
        algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
      refine ⟨?_, by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring⟩
      · have hdet : a * a ^ 2 - 0 * 0 = 1 := by linear_combination ha
        rw [hdet]
        exact one_ne_zero
      · linear_combination -a * ha
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
        algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hdet : 0 * 0 - b * b⁻¹ = -1 := by rw [mul_inv_cancel₀ hb]; ring
        rw [hdet]
        exact neg_ne_zero.mpr one_ne_zero
      all_goals
        try rw [← hβ]
        have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb
        field_simp [hb, hb3]
        ring

/-- Derivation matrices of $A_{11}(\beta_1)$ when $\beta_1 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem derMatrices_algA11_of_ne_zero (h3 : (3 : F) ≠ 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA11 β₁) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
    ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
  rw [mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
    algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have hb : b = 0 := (mul_eq_zero.mp (by linear_combination -e0)).resolve_right hβ₁
  have hc : c = 0 := by linear_combination e1
  have h2a_d : 2 * a - d = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left hβ₁
  have hd : d = 0 :=
    (mul_eq_zero.mp (show 3 * d = 0 by linear_combination h2a_d + 2 * e3)).resolve_left h3
  have ha : a = 0 := by linear_combination -e3 + 2 * hd
  simp [ha, hb, hc, hd]

/-- Intrinsic derivation rigidity of $A_{11}(\beta_1)$ when $\beta_1 \neq 0$. -/
theorem derivationLieAlgebra_algA11_eq_bot_of_ne_zero (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ₁ : β₁ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA11 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA11_of_ne_zero h3 hβ₁)

/-- Automorphism matrices of $A_{11}(0)$ (characteristic-free). -/
theorem autMatrices_algA11_zero :
    autMatrices (algA11 (0 : F)) = {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hg
    rcases hg with ⟨hdet, _, _, _, e3, _, _, _, e7⟩
    have hc : c = 0 := by linear_combination e7
    have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hc, h]; ring)
    have ha : a = d ^ 2 := by linear_combination e3
    exact ⟨b, d, hd0, by simp [ha, hc]⟩
  · rintro ⟨b, d, hd, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
    refine ⟨?_, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    have hdet : d ^ 2 * d - b * 0 = d ^ 3 := by ring
    rw [hdet]
    exact pow_ne_zero 3 hd

/-- Derivation matrices of $A_{11}(0)$ (characteristic-free). -/
theorem derMatrices_algA11_zero :
    derMatrices (algA11 (0 : F)) = {D | ∃ a b : F, D = mat2Mk (2 * a) b 0 a} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, _, _, _, _⟩
    have hc : c = 0 := by linear_combination e1
    have ha : a = 2 * d := by linear_combination -e3
    exact ⟨d, b, by simp [ha, hc]⟩
  · rintro ⟨a, b, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 12. Family $A_{12}(\beta_1)$ -/

private theorem mem_aut_algA12_set2 (h2 : (2 : F) ≠ 0) {β₁ ε b : F}
    (hε : ε = 1 ∨ ε = -1) (hb : b ≠ 0) (hβ : β₁ = 3 / (4 * b ^ 2)) :
    mat2Mk (ε * (2 : F)⁻¹) b (ε * 3 / (4 * b)) (-(2 : F)⁻¹) ∈ autMatrices (algA12 β₁) := by
  rw [mem_autMatrices_mat2Mk_iff]
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
    algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hε0 : -ε ≠ 0 := by
    rcases hε with rfl | rfl
    · exact neg_ne_zero.mpr one_ne_zero
    · simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdet : ε * (2 : F)⁻¹ * -(2 : F)⁻¹ - b * (ε * 3 / (4 * b)) = -ε := by
      field_simp [h2, h4, hb]
      ring
    rw [hdet]
    exact hε0
  all_goals
    rcases hε with rfl | rfl <;> (try rw [hβ]) <;> field_simp [h2, h4, hb] <;> ring

/-- Automorphism matrices of $A_{12}(\beta_1)$ when $\beta_1 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem autMatrices_algA12_of_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA12 β₁) =
      {mat2Mk 1 0 0 1, mat2Mk (-1) 0 0 1} ∪
        {g | ∃ ε : F, (ε = 1 ∨ ε = -1) ∧ ∃ b : F, b ≠ 0 ∧ β₁ = 3 / (4 * b ^ 2) ∧
          g = mat2Mk (ε * (2 : F)⁻¹) b (ε * 3 / (4 * b)) (-(2 : F)⁻¹)} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hg
    rcases hg with ⟨hdet, e0, e1, _, e3, e4, e5, _, e7⟩
    rcases mul_eq_zero.mp (show b * (1 + 2 * d) = 0 by linear_combination -e3) with hb | h12d
    · have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hb, h]; ring)
      have hd1 : d = 1 := by
        have h : d * (d - 1) = 0 := by linear_combination e7 + b * β₁ * hb
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
      have hc : c = 0 := by
        have h : 2 * c = 0 := by linear_combination e5 + a * β₁ * hb - c * hd1
        exact (mul_eq_zero.mp h).resolve_left h2
      have ha2 : a * a = 1 := by
        have h : β₁ * (1 - a * a) = 0 := by linear_combination e4 - c * hc - β₁ * hd1
        have h1 : 1 - a * a = 0 := (mul_eq_zero.mp h).resolve_left hβ₁
        linear_combination -h1
      left
      rcases sq_eq_one_cases ha2 with rfl | rfl <;> simp [hb, hc, hd1]
    · have hd : d = -(2 : F)⁻¹ := by field_simp [h2]; linear_combination h12d
      have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
      have h4b2β : 4 * b ^ 2 * β₁ = 3 := by
        linear_combination -4 * e7 + (2 * d - 3) * h12d
      have hb0 : b ≠ 0 := by
        intro h
        rw [h] at h4b2β
        simp at h4b2β
        exact h3 h4b2β.symm
      have hβ_val : β₁ = 3 / (4 * b ^ 2) := by
        field_simp [h4, hb0]
        linear_combination h4b2β
      have h3a : 3 * a = 2 * b * c := by
        linear_combination 2 * e1 + a * h12d
      have hε2 : ((4 * b * c) / 3) * ((4 * b * c) / 3) = 1 := by
        have hsq : (4 * b * c) ^ 2 - 9 = 0 := by
          linear_combination 3 * h4b2β - 12 * b * e0 - 8 * b * c * h3a
        field_simp [h3]
        linear_combination hsq
      rcases sq_eq_one_cases hε2 with hε | hε
      · have h4bc : 4 * b * c = 3 := by
          field_simp [h3] at hε
          linear_combination hε
        have hc_val : c = 1 * 3 / (4 * b) := by
          field_simp [h4, hb0]
          linear_combination h4bc
        have ha_val : a = 1 * (2 : F)⁻¹ := by
          have h2a : 2 * a = 1 := by
            have h1 : 3 * (2 * a - 1) = 0 := by linear_combination 2 * h3a + h4bc
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h3)
          field_simp [h2]
          linear_combination h2a
        right
        exact ⟨1, Or.inl rfl, b, hb0, hβ_val, by rw [ha_val, hc_val, hd]⟩
      · have h4bc : 4 * b * c = -3 := by
          field_simp [h3] at hε
          linear_combination hε
        have hc_val : c = (-1 : F) * 3 / (4 * b) := by
          field_simp [h4, hb0]
          linear_combination h4bc
        have ha_val : a = (-1 : F) * (2 : F)⁻¹ := by
          have h2a : 2 * a = -1 := by
            have h1 : 3 * (2 * a + 1) = 0 := by linear_combination 2 * h3a + h4bc
            linear_combination (mul_eq_zero.mp h1).resolve_left h3
          field_simp [h2]
          linear_combination h2a
        right
        exact ⟨-1, Or.inr rfl, b, hb0, hβ_val, by rw [ha_val, hc_val, hd]⟩
  · rintro ((rfl | rfl) | ⟨ε, hε, b, hb, hβ, rfl⟩)
    · rw [mat2Mk_one]
      exact one_mem_autMatrices _
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
        algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
      exact ⟨by simp, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩
    · exact mem_aut_algA12_set2 h2 hε hb hβ

/-- Derivation matrices of $A_{12}(\beta_1)$ when $\beta_1 \neq 0$ and
$\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem derMatrices_algA12_of_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) {β₁ : F}
    (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA12 β₁) = {0} := by
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
    ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
  rw [mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
    algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have hd : d = 0 := by linear_combination e1
  have hb : b = 0 := (mul_eq_zero.mp (show 3 * b = 0 by linear_combination e3)).resolve_left h3
  have hc : c = 0 :=
    (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0 + β₁ * hb)).resolve_left h2
  have ha : a = 0 := by
    have h2a_d : 2 * a - d = 0 := (mul_eq_zero.mp (by linear_combination e4)).resolve_left hβ₁
    exact (mul_eq_zero.mp (show 2 * a = 0 by linear_combination h2a_d + hd)).resolve_left h2
  simp [ha, hb, hc, hd]

/-- Intrinsic derivation rigidity of $A_{12}(\beta_1)$ when $\beta_1 \neq 0$. -/
theorem derivationLieAlgebra_algA12_eq_bot_of_ne_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA12 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA12_of_ne_zero h2 h3 hβ₁)

/-- Automorphism matrices of $A_{12}(0)$ for $\mathrm{Char}(\mathbb{F}) \neq 3$. -/
theorem autMatrices_algA12_zero (h3 : (3 : F) ≠ 0) :
    autMatrices (algA12 (0 : F)) = {g | ∃ a : F, a ≠ 0 ∧ g = mat2Mk a 0 0 1} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hg
    rcases hg with ⟨hdet, _, _, _, e3, e4, _, _, e7⟩
    have hc : c = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hc, h]; ring)
    have hd : d = 1 := by
      have h : d * (d - 1) = 0 := by linear_combination e7
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
    have hb : b = 0 := by
      have h3b : 3 * b = 0 := by linear_combination -e3 - 2 * b * hd
      exact (mul_eq_zero.mp h3b).resolve_left h3
    have ha0 : a ≠ 0 := fun h ↦ hdet (by rw [h, hb]; ring)
    exact ⟨a, ha0, by simp [hb, hc, hd]⟩
  · rintro ⟨a, ha, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
    exact ⟨by simpa using ha, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_{12}(0)$ for $\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem derMatrices_algA12_zero (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    derMatrices (algA12 (0 : F)) = {D | ∃ a : F, D = mat2Mk a 0 0 0} := by
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hD
    rcases hD with ⟨e0, e1, _, e3, _, _, _, _⟩
    have hd : d = 0 := by linear_combination e1
    have hb : b = 0 := (mul_eq_zero.mp (show 3 * b = 0 by linear_combination e3)).resolve_left h3
    have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0)).resolve_left h2
    exact ⟨a, by simp [hb, hc, hd]⟩
  · rintro ⟨a, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

end CharNe23

end Papers.arxiv_2409_08814
