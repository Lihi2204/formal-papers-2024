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
# Automorphisms and Derivations in Characteristic `3` (Theorem 3.3)

This module formalizes Theorem 3.3 of Sh. Eshmirzayev and U. Bekbaev, *A Description of
Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field*
(`arXiv:2409.08814`, under standard Lean axioms), giving explicit coordinate matrix descriptions of
`autMatrices` and `derMatrices` (together with intrinsic rigidity corollaries) for all eleven
characteristic-$3$ canonical structure-constants families $A_{1,3} \dots A_{11,3}$ over a field
$\mathbb{F}$ with $\mathrm{Char}(\mathbb{F}) = 3$.

## Main declarations

- `Papers.arxiv_2409_08814.autMatrices_algA1Char3`,
  `Papers.arxiv_2409_08814.derMatrices_algA1Char3`, ...,
  `Papers.arxiv_2409_08814.autMatrices_algA11Char3_zero`,
  `Papers.arxiv_2409_08814.derMatrices_algA11Char3_zero`: complete automorphism and derivation
  matrix sets for $A_{1,3} \dots A_{11,3}$ (Theorem 3.3).
- `Papers.arxiv_2409_08814.subsingleton_aut_algA1Char3`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA2Char3`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA4Char3`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA6Char3`,
  `Papers.arxiv_2409_08814.subsingleton_aut_algA8Char3`: intrinsic automorphism rigidity
  corollaries.
- `Papers.arxiv_2409_08814.derivationLieAlgebra_algA1Char3_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA2Char3_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA3Char3_eq_bot_of_ne_zero`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA4Char3_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA6Char3_eq_bot`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA7Char3_eq_bot_of_ne_zero`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA8Char3_eq_bot`: intrinsic derivation rigidity
  corollaries.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 3,
Theorem 3.3 (`\label{thm4}`, lines 1279–1413).

## Formalization Notes

Minor typographical notation slips appear in the statement of Theorem 3.3: line 1348 writes
$Aut_{8,3}(\beta_1) = \{I\}$ for $Aut(A_{8,3}(\beta_1))$, line 1363 writes
$\{I \cup \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}\}$ for
$\{I, \begin{pmatrix} 1 & 0 \\ 1 & 2 \end{pmatrix}\}$, and line 1366 writes
$Der(A_{9,3}(\beta_1) = \dots \}$ missing a closing parenthesis and opening set brace. All
mathematical statements in Theorem 3.3 are valid in characteristic $3$.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra

section CharThreeAutDer

variable {F : Type*} [Field F]

private theorem two_ne_zero_of_char_three (h3 : (3 : F) = 0) : (2 : F) ≠ 0 := fun h2 ↦
  one_ne_zero (by linear_combination h3 - h2)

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

/-! ### 1. Family $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ -/

/-- Automorphism matrices of $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$
(characteristic-free). -/
theorem autMatrices_algA1Char3 (α₁ α₂ α₄ β₁ : F) :
    autMatrices (algA1Char3 α₁ α₂ α₄ β₁) = {1} := by
  rw [algA1Char3_eq]
  exact aut_eq_one_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Derivation matrices of $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$
(characteristic-free). -/
theorem derMatrices_algA1Char3 (α₁ α₂ α₄ β₁ : F) :
    derMatrices (algA1Char3 α₁ α₂ α₄ β₁) = {0} := by
  rw [algA1Char3_eq]
  exact der_eq_zero_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Intrinsic automorphism rigidity of $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
theorem subsingleton_aut_algA1Char3 (α₁ α₂ α₄ β₁ : F) :
    Subsingleton ((algA1Char3 α₁ α₂ α₄ β₁).Alg ≃ₙₐ[F] (algA1Char3 α₁ α₂ α₄ β₁).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA1Char3 α₁ α₂ α₄ β₁)

/-- Intrinsic derivation rigidity of $A_{1,3}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$. -/
theorem derivationLieAlgebra_algA1Char3_eq_bot (α₁ α₂ α₄ β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA1Char3 α₁ α₂ α₄ β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA1Char3 α₁ α₂ α₄ β₁)

/-! ### 2. Family $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$. -/
theorem autMatrices_algA2Char3 {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA2Char3 α₁ α₄ β₂) = {1} := by
  rw [algA2Char3_eq]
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

/-- Derivation matrices of $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derMatrices_algA2Char3 (h3 : (3 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA2Char3 α₁ α₄ β₂) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA2Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA2_rightTrace₁ α₁ α₄ β₂) (algA2_rightTrace₂ α₁ α₄ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
    algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hD
  rcases hD with ⟨_, h1, _, h3', _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3')).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ for
$\alpha_4 \neq 0$. -/
theorem subsingleton_aut_algA2Char3 {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA2Char3 α₁ α₄ β₂).Alg ≃ₙₐ[F] (algA2Char3 α₁ α₄ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA2Char3 hα₄)

/-- Intrinsic derivation rigidity of $A_{2,3}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derivationLieAlgebra_algA2Char3_eq_bot (h3 : (3 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA2Char3 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA2Char3 h3 hα₄)

/-! ### 3. Family $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$. -/
theorem autMatrices_algA3Char3_of_ne_zero {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA3Char3 α₁ α₄ β₂) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)} := by
  rw [algA3Char3_eq]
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

/-- Derivation matrices of $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derMatrices_algA3Char3_of_ne_zero (h3 : (3 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA3Char3 α₁ α₄ β₂) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA3Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA3_rightTrace₁ α₁ α₄ β₂) (algA3_rightTrace₂ α₁ α₄ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
    algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hD
  rcases hD with ⟨_, h1, _, h3', _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3')).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{3,3}(\alpha_1, \alpha_4, \beta_2)$ when $\alpha_4 \neq 0$
in characteristic `3`. -/
theorem derivationLieAlgebra_algA3Char3_eq_bot_of_ne_zero (h3 : (3 : F) = 0) {α₁ α₄ β₂ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA3Char3 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA3Char3_of_ne_zero h3 hα₄)

/-- Automorphism matrices of $A_{3,3}(\alpha_1, 0, \beta_2)$ when $\beta_2 \neq 2 \alpha_1 - 1$. -/
theorem autMatrices_algA3Char3_zero_of_ne {α₁ β₂ : F} (hβ₂ : β₂ ≠ 2 * α₁ - 1) :
    autMatrices (algA3Char3 α₁ 0 β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  rw [algA3Char3_eq]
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

/-- Derivation matrices of $A_{3,3}(\alpha_1, 0, \beta_2)$ when $\beta_2 \neq 2 \alpha_1 - 1$. -/
theorem derMatrices_algA3Char3_zero_of_ne {α₁ β₂ : F} (hβ₂ : β₂ ≠ 2 * α₁ - 1) :
    derMatrices (algA3Char3 α₁ 0 β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  rw [algA3Char3_eq]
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

/-- Automorphism matrices of $A_{3,3}(\alpha_1, 0, 2 \alpha_1 - 1)$. -/
theorem autMatrices_algA3Char3_zero_eq (α₁ : F) :
    autMatrices (algA3Char3 α₁ 0 (2 * α₁ - 1)) =
      {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d} := by
  rw [algA3Char3_eq]
  ext g
  refine ⟨fun hg ↦ aut_lowerTri_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 (2 * α₁ - 1)) (algA3_rightTrace₂ α₁ 0 (2 * α₁ - 1)) hg, ?_⟩
  rintro ⟨c, d, hd, rfl⟩
  rw [mem_aut_mat2Mk_1_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  exact ⟨hd, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_{3,3}(\alpha_1, 0, 2 \alpha_1 - 1)$. -/
theorem derMatrices_algA3Char3_zero_eq (α₁ : F) :
    derMatrices (algA3Char3 α₁ 0 (2 * α₁ - 1)) = {D | ∃ c d : F, D = mat2Mk 0 0 c d} := by
  rw [algA3Char3_eq]
  ext D
  refine ⟨fun hD ↦ der_lowerRow_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 (2 * α₁ - 1)) (algA3_rightTrace₂ α₁ 0 (2 * α₁ - 1)) hD, ?_⟩
  rintro ⟨c, d, rfl⟩
  rw [mem_der_mat2Mk_0_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-! ### 4. Family $A_{4,3}(\beta_1, \beta_2)$ -/

/-- Automorphism matrices of $A_{4,3}(\beta_1, \beta_2)$ in characteristic `3`. -/
theorem autMatrices_algA4Char3 (h3 : (3 : F) = 0) (β₁ β₂ : F) :
    autMatrices (algA4Char3 β₁ β₂) = {1} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA4Char3_eq]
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

/-- Derivation matrices of $A_{4,3}(\beta_1, \beta_2)$ in characteristic `3`. -/
theorem derMatrices_algA4Char3 (h3 : (3 : F) = 0) (β₁ β₂ : F) :
    derMatrices (algA4Char3 β₁ β₂) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA4Char3_eq]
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

/-- Intrinsic automorphism rigidity of $A_{4,3}(\beta_1, \beta_2)$ in characteristic `3`. -/
theorem subsingleton_aut_algA4Char3 (h3 : (3 : F) = 0) (β₁ β₂ : F) :
    Subsingleton ((algA4Char3 β₁ β₂).Alg ≃ₙₐ[F] (algA4Char3 β₁ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA4Char3 h3 β₁ β₂)

/-- Intrinsic derivation rigidity of $A_{4,3}(\beta_1, \beta_2)$ in characteristic `3`. -/
theorem derivationLieAlgebra_algA4Char3_eq_bot (h3 : (3 : F) = 0) (β₁ β₂ : F) :
    TauCeti.derivationLieAlgebra F (algA4Char3 β₁ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA4Char3 h3 β₁ β₂)

/-! ### 5. Family $A_{5,3}(\alpha_1)$ -/

/-- Automorphism matrices of $A_{5,3}(\alpha_1)$ (characteristic-free). -/
theorem autMatrices_algA5Char3 (α₁ : F) :
    autMatrices (algA5Char3 α₁) = {g | ∃ c : F, g = mat2Mk 1 0 c 1} := by
  rw [algA5Char3_eq]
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

/-- Derivation matrices of $A_{5,3}(\alpha_1)$ (characteristic-free). -/
theorem derMatrices_algA5Char3 (α₁ : F) :
    derMatrices (algA5Char3 α₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  rw [algA5Char3_eq]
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

/-! ### 6. Family $A_{6,3}(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_{6,3}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem autMatrices_algA6Char3 {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA6Char3 α₁ α₄) = {1} := by
  rw [algA6Char3_eq]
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

/-- Derivation matrices of $A_{6,3}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derMatrices_algA6Char3 (h3 : (3 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA6Char3 α₁ α₄) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA6Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA6_leftTrace₁ α₁ α₄) (algA6_leftTrace₂ α₁ α₄) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
    algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hD
  rcases hD with ⟨_, h1, _, h3', _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3')).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_{6,3}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem subsingleton_aut_algA6Char3 {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA6Char3 α₁ α₄).Alg ≃ₙₐ[F] (algA6Char3 α₁ α₄).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA6Char3 hα₄)

/-- Intrinsic derivation rigidity of $A_{6,3}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derivationLieAlgebra_algA6Char3_eq_bot (h3 : (3 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA6Char3 α₁ α₄).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA6Char3 h3 hα₄)

/-! ### 7. Family $A_{7,3}(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_{7,3}(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$. -/
theorem autMatrices_algA7Char3_of_ne_zero {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA7Char3 α₁ α₄) = {mat2Mk 1 0 0 1, mat2Mk 1 0 0 (-1)} := by
  rw [algA7Char3_eq]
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

/-- Derivation matrices of $A_{7,3}(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derMatrices_algA7Char3_of_ne_zero (h3 : (3 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA7Char3 α₁ α₄) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA7Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA7_leftTrace₁ α₁ α₄) (algA7_leftTrace₂ α₁ α₄) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
    algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hD
  rcases hD with ⟨_, h1, _, h3', _, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := (mul_eq_zero.mp (by linear_combination h3')).resolve_left (mul_ne_zero h2 hα₄)
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{7,3}(\alpha_1, \alpha_4)$ when $\alpha_4 \neq 0$ in
characteristic `3`. -/
theorem derivationLieAlgebra_algA7Char3_eq_bot_of_ne_zero (h3 : (3 : F) = 0) {α₁ α₄ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA7Char3 α₁ α₄).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA7Char3_of_ne_zero h3 hα₄)

/-- Automorphism matrices of $A_{7,3}(\alpha_1, 0)$ in characteristic `3`. -/
theorem autMatrices_algA7Char3_zero (h3 : (3 : F) = 0) (α₁ : F) :
    autMatrices (algA7Char3 α₁ 0) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  rw [algA7Char3_eq]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, hd, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA7_leftTrace₁ α₁ 0) (algA7_leftTrace₂ α₁ 0) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hg
    have hc : c = 0 := by linear_combination -hg.2.2.2.2.2.1 + c * α₁ * h3
    exact ⟨d, hd, by simp [hc]⟩
  · rintro ⟨d, hd, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp [hd, algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]

/-- Derivation matrices of $A_{7,3}(\alpha_1, 0)$ in characteristic `3`. -/
theorem derMatrices_algA7Char3_zero (h3 : (3 : F) = 0) (α₁ : F) :
    derMatrices (algA7Char3 α₁ 0) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  rw [algA7Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA7_leftTrace₁ α₁ 0) (algA7_leftTrace₂ α₁ 0) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hD
    have hc : c = 0 := by linear_combination hD.2.2.2.2.1 + c * α₁ * h3
    exact ⟨d, by simp [hc]⟩
  · rintro ⟨d, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄, algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]

/-! ### 8. Family $A_{8,3}(\beta_1)$ -/

/-- Automorphism matrices of $A_{8,3}(\beta_1)$ in characteristic `3`. -/
theorem autMatrices_algA8Char3 (h3 : (3 : F) = 0) (β₁ : F) :
    autMatrices (algA8Char3 β₁) = {1} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA8Char3_eq]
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

/-- Derivation matrices of $A_{8,3}(\beta_1)$ in characteristic `3`. -/
theorem derMatrices_algA8Char3 (h3 : (3 : F) = 0) (β₁ : F) :
    derMatrices (algA8Char3 β₁) = {0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA8Char3_eq]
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

/-- Intrinsic automorphism rigidity of $A_{8,3}(\beta_1)$ in characteristic `3`. -/
theorem subsingleton_aut_algA8Char3 (h3 : (3 : F) = 0) (β₁ : F) :
    Subsingleton ((algA8Char3 β₁).Alg ≃ₙₐ[F] (algA8Char3 β₁).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA8Char3 h3 β₁)

/-- Intrinsic derivation rigidity of $A_{8,3}(\beta_1)$ in characteristic `3`. -/
theorem derivationLieAlgebra_algA8Char3_eq_bot (h3 : (3 : F) = 0) (β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA8Char3 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA8Char3 h3 β₁)

/-! ### 9. Family $A_{9,3}(\beta_1)$ -/

private theorem kron2x2_mul {A B C D : Matrix (Fin 2) (Fin 2) F} :
    kron2x2 A B * kron2x2 C D = kron2x2 (A * C) (B * D) := by
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, kron2x2_apply, Fin.sum_univ_two, Fin.sum_univ_four] <;> ring

private theorem kron2x2_one :
    kron2x2 (1 : Matrix (Fin 2) (Fin 2) F) 1 = 1 := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [kron2x2_apply]

private theorem mem_aut_algA10_char3_branch (h3 : (3 : F) = 0) {β₁ d : F} (hd0 : d ≠ 0)
    (hd1 : d ≠ 1) (hβ : β₁ = (d ^ 3 - 1) / d ^ 3) :
    mat2Mk (-d) (-d * (1 + d) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d ∈
      autMatrices (algA10 β₁) := by
  rw [mem_autMatrices_mat2Mk_iff]
  simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
    algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
  have h12d : 1 + 2 * d ≠ 0 := by
    intro h
    exact hd1 (by linear_combination -h + d * h3)
  have h12d' : 1 + d * 2 ≠ 0 := by rwa [mul_comm]
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
  have hβ' : β₁ = (d - 1) * (1 + 2 * d) ^ 2 / d ^ 3 := by
    rw [hβ]
    field_simp [hd3]
    linear_combination -(d ^ 3 - d) * h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdet :
        (-d) * d - (-d * (1 + d) / (1 + 2 * d)) * ((2 * d ^ 2 - d - 1) / d) = -1 := by
      field_simp [hd0, h12d, h12d']
      ring
    rw [hdet]
    exact neg_ne_zero.mpr one_ne_zero
  all_goals
    try rw [hβ']
    field_simp [hd0, hd3, h12d, h12d']
    ring

private theorem algA10_char3_aut_of_ne_zero_one (h3 : (3 : F) = 0) {β₁ : F} (hβ0 : β₁ ≠ 0)
    (hβ1 : β₁ ≠ 1) {g : Matrix (Fin 2) (Fin 2) F} (hg : g ∈ autMatrices (algA10 β₁)) :
    g = 1 ∨ (β₁ = 2 ∧ g = mat2Mk 1 0 1 2) ∨
      ∃ d : F, d ≠ 0 ∧ d ≠ 1 ∧ β₁ = (d ^ 3 - 1) / d ^ 3 ∧
        g = mat2Mk (-d) (-d * (1 + d) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d := by
  have h2 := two_ne_zero_of_char_three h3
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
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
      have h : 1 - d ^ 2 - 0 * (0 + d) * β₁ = 0 := (mul_eq_zero.mp hd_fac).resolve_left hd0
      linear_combination -h
    rcases sq_eq_one_cases hd2 with rfl | rfl
    · left
      have ha1 : a = 1 := by linear_combination ha
      have hc0 : c = 0 := by linear_combination hc
      simp [ha1, hc0]
    · right; left
      have ha1 : a = 1 := by linear_combination ha
      have hc2 : c = -2 := by linear_combination hc
      subst ha1 hc2
      have hβ2 : β₁ = 2 := by
        have h2b : 2 * (β₁ - 2) = 0 := by linear_combination -e4
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2b).resolve_left h2)
      refine ⟨hβ2, ?_⟩
      rw [mat2Mk_inj]
      exact ⟨rfl, rfl, by linear_combination -h3, by linear_combination -h3⟩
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
        rw [ha2, hcβ] at e4
        have hβ_sq : β₁ * β₁ = 0 := by linear_combination e4 + β₁ * h3
        exact absurd (mul_self_eq_zero.mp hβ_sq) hβ0
      · have hb1 : b = 1 := by linear_combination hbd
        subst hb1
        have ha0 : a = 0 := by linear_combination ha
        have hcβ : c = β₁ - 2 := by linear_combination hc
        rw [ha0, hcβ] at e4
        have hβ_sq : (β₁ - 1) * (β₁ - 1) = 0 := by linear_combination e4 + (β₁ - 1) * h3
        exact absurd (sub_eq_zero.mp (mul_self_eq_zero.mp hβ_sq)) hβ1
    · have hd1 : 1 - d ≠ 0 := by
        intro h
        have h0 : b * (b + d) * β₁ = 0 := by linear_combination -hβ_eq + (1 + d) * h
        exact hβ0 ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hb0 hbd))
      have hd1' : d ≠ 1 := fun h ↦ hd1 (sub_eq_zero.mpr h.symm)
      have h12d : 1 + 2 * d ≠ 0 := fun h ↦ hd1 (by linear_combination h - d * h3)
      have hbc : (b + d) * c = (1 - d) * a := by
        linear_combination (b + d) * hc - (1 - d) * ha - b * hβ_eq
      have hpoly_mul :
          (1 - d) * ((b + d) * (1 + d) - (1 + 2 * b + d) * (b + 2 * b * d + d ^ 2) ^ 2) = 0 := by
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
      have hfac :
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
          have hmul : (1 - d) * (1 + d) * (β₁ - 1) = 0 := by
            linear_combination -4 * hβ_eq - (2 * b + 2 * d) * β₁ * hf1 -
              (1 - d) * β₁ * hf1 + (1 - d) * (1 + d) * h3
          exact absurd (sub_eq_zero.mp
            ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd1 hdp1))) hβ1
        · have hd2 : d ^ 2 + d + 1 ≠ 0 := by
            intro h
            have h0 : (1 + 2 * d) * b = 0 := by linear_combination hf2 - h
            exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
          have hb12 : (1 + 2 * d) * b = -(1 + d + d ^ 2) := by linear_combination hf2
          have hbd12 : (1 + 2 * d) * (b + d) = d ^ 2 - 1 := by linear_combination hf2
          have hdm : d ^ 2 - 1 ≠ 0 := by
            intro h
            have h0 : (1 + 2 * d) * (b + d) = 0 := by linear_combination hbd12 + h
            exact hbd ((mul_eq_zero.mp h0).resolve_left h12d)
          have hprod : (1 + 2 * d) ^ 2 * (b * (b + d)) = -(1 + d + d ^ 2) * (d ^ 2 - 1) := by
            calc
              (1 + 2 * d) ^ 2 * (b * (b + d)) =
                  ((1 + 2 * d) * b) * ((1 + 2 * d) * (b + d)) := by ring
              _ = -(1 + d + d ^ 2) * (d ^ 2 - 1) := by rw [hb12, hbd12]
          have hmul : (d ^ 2 - 1) * ((d ^ 2 + d + 1) * (β₁ - 1)) = 0 := by
            linear_combination (1 + 2 * d) ^ 2 * hβ_eq + β₁ * hprod +
              (d ^ 2 - 1) * (d ^ 2 + d) * h3
          have heq := (mul_eq_zero.mp hmul).resolve_left hdm
          exact absurd (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hd2)) hβ1
      · have hd0 : d ≠ 0 := by
          intro h
          have h0 : (1 + 2 * d) * b = 0 := by linear_combination hf3 - (d + 1) * h
          exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
        have hb12 : (1 + 2 * d) * b = -(d + d ^ 2) := by linear_combination hf3
        have hbd12 : (1 + 2 * d) * (b + d) = d ^ 2 := by linear_combination hf3
        have hb_val : b = -d * (1 + d) / (1 + 2 * d) :=
          eq_div_of_mul_eq h12d (by linear_combination hb12)
        have ha_val : a = -d := by linear_combination ha + hf3
        have hdp1 : 1 + d ≠ 0 := by
          intro h
          have h0 : (1 + 2 * d) * b = 0 := by linear_combination hf3 - d * h
          exact hb0 ((mul_eq_zero.mp h0).resolve_left h12d)
        have hβ_val : β₁ = (d ^ 3 - 1) / d ^ 3 := by
          have hprod : (1 + 2 * d) ^ 2 * (b * (b + d)) = -(d + d ^ 2) * d ^ 2 := by
            calc
              (1 + 2 * d) ^ 2 * (b * (b + d)) =
                  ((1 + 2 * d) * b) * ((1 + 2 * d) * (b + d)) := by ring
              _ = -(d + d ^ 2) * d ^ 2 := by rw [hb12, hbd12]
          have hmul : (1 + d) * (d ^ 3 * β₁ - (d ^ 3 - 1)) = 0 := by
            linear_combination (1 + 2 * d) ^ 2 * hβ_eq + β₁ * hprod +
              (1 + d) * (d ^ 3 - d) * h3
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
        right; right
        exact ⟨d, hd0, hd1', hβ_val, by rw [ha_val, hb_val, hc_val]⟩

/-- Automorphism matrices of $A_{9,3}(\beta_1)$ when $\beta_1 \neq 0, 1, 2$ in
characteristic `3`. -/
theorem autMatrices_algA9Char3_of_ne (h3 : (3 : F) = 0) {β₁ : F} (h0 : β₁ ≠ 0) (h1 : β₁ ≠ 1)
    (h2 : β₁ ≠ 2) :
    autMatrices (algA9Char3 β₁) =
      {1} ∪
        {g | ∃ d : F, d ≠ 0 ∧ d ≠ 1 ∧ β₁ = (d ^ 3 - 1) / d ^ 3 ∧
          g = mat2Mk (-d) (-d * (1 + d) / (1 + 2 * d)) ((2 * d ^ 2 - d - 1) / d) d} := by
  rw [algA9Char3_eq]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases algA10_char3_aut_of_ne_zero_one h3 h0 h1 hg with rfl | ⟨hβ2, _⟩ | hbranch
    · exact Or.inl rfl
    · exact absurd hβ2 h2
    · exact Or.inr hbranch
  · rintro (rfl | ⟨d, hd0, hd1, hβ, rfl⟩)
    · exact one_mem_autMatrices _
    · exact mem_aut_algA10_char3_branch h3 hd0 hd1 hβ

/-- Automorphism matrices of $A_{9,3}(0)$ in characteristic `3`. -/
theorem autMatrices_algA9Char3_zero (h3 : (3 : F) = 0) :
    autMatrices (algA9Char3 (0 : F)) = {g | ∃ b : F, g = mat2Mk 1 b 0 1} := by
  rw [algA9Char3_eq]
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
    have ha : a = 1 := by linear_combination e3 + b * h3
    exact ⟨b, by rw [ha]⟩
  · rintro ⟨b, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
    exact ⟨by simp, by ring, by ring, by ring, by linear_combination -b * h3,
      by ring, by ring, by ring, by ring⟩

/-- Automorphism matrices of $A_{9,3}(1)$ in characteristic `3`. -/
theorem autMatrices_algA9Char3_one (h3 : (3 : F) = 0) :
    autMatrices (algA9Char3 (1 : F)) =
      {g | ∃ d : F, g = mat2Mk ((1 + d) / 2) ((1 - d) / 2) (1 - d) d} := by
  have h2 := two_ne_zero_of_char_three h3
  have h41 : (4 : F) = 1 := by linear_combination h3
  rw [algA9Char3_eq]
  conv_lhs => rw [← h41]
  let P : Matrix (Fin 2) (Fin 2) F := mat2Mk 1 0 (-2) (-1)
  have hP2 : P * P = 1 := by
    rw [mul_mat2Mk, ← mat2Mk_one, mat2Mk_inj]
    exact ⟨by ring, by ring, by ring, by ring⟩
  have hK2 : kron2x2 P P * kron2x2 P P = 1 := by rw [kron2x2_mul, hP2, kron2x2_one]
  have hconj0 : P * (algA10 (0 : F)).toMatrix2x4 = (algA10 (4 : F)).toMatrix2x4 * kron2x2 P P := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [P, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, kron2x2_apply] <;> ring
  have hconj4 : P * (algA10 (4 : F)).toMatrix2x4 = (algA10 (0 : F)).toMatrix2x4 * kron2x2 P P := by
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
    have hdet : (P * g * P).det = g.det := by simp [P, Matrix.det_mul]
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
          kron2x2 P P := by rw [h]
      _ = (algA10 (4 : F)).toMatrix2x4 * kron2x2 g g := by
        simp only [Matrix.mul_assoc, hK2, Matrix.mul_one]
        rw [← Matrix.mul_assoc P P, hP2, Matrix.one_mul]
  have h0 : autMatrices (algA10 (0 : F)) = {g | ∃ b : F, g = mat2Mk 1 b 0 1} := by
    simpa only [algA9Char3_eq] using autMatrices_algA9Char3_zero h3
  ext g
  rw [hiff g, h0]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, hPgP⟩
    refine ⟨2 * b + 1, ?_⟩
    calc
      g = P * (P * g * P) * P := by
        rw [Matrix.mul_assoc P g P, ← Matrix.mul_assoc P P, hP2, Matrix.one_mul,
          Matrix.mul_assoc, hP2, Matrix.mul_one]
      _ = P * mat2Mk 1 b 0 1 * P := by rw [hPgP]
      _ = mat2Mk ((1 + (2 * b + 1)) / 2) ((1 - (2 * b + 1)) / 2)
          (1 - (2 * b + 1)) (2 * b + 1) := by
        simp only [P, mul_mat2Mk, mat2Mk_inj]
        refine ⟨?_, by field_simp [h2]; ring, ?_, by ring⟩
        · field_simp [h2]; linear_combination -2 * b * h3
        · linear_combination 2 * b * h3
  · rintro ⟨d, rfl⟩
    refine ⟨(d - 1) / 2, ?_⟩
    simp only [P, mul_mat2Mk, mat2Mk_inj]
    refine ⟨?_, by field_simp [h2]; ring, by field_simp [h2]; ring, by field_simp [h2]; ring⟩
    field_simp [h2]
    linear_combination (d - 1) * h3

/-- Automorphism matrices of $A_{9,3}(2)$ in characteristic `3`. -/
theorem autMatrices_algA9Char3_two (h3 : (3 : F) = 0) :
    autMatrices (algA9Char3 (2 : F)) = {1, mat2Mk 1 0 1 2} := by
  have h20 : (2 : F) ≠ 0 := two_ne_zero_of_char_three h3
  have h21 : (2 : F) ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
  rw [algA9Char3_eq]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rcases algA10_char3_aut_of_ne_zero_one h3 h20 h21 hg with rfl | ⟨_, rfl⟩ |
        ⟨d, hd0, _, hβ, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd0
      have hdp1_cubed : (d + 1) ^ 3 = 0 := by
        have hpow : d ^ 3 + 1 = 0 := by
          have hmul : 2 * d ^ 3 = d ^ 3 - 1 := by
            rw [hβ, div_mul_cancel₀ _ hd3]
          linear_combination hmul
        linear_combination hpow + (d ^ 2 + d) * h3
      have hdp1 : d + 1 = 0 := eq_zero_of_pow_eq_zero hdp1_cubed
      have hdm1 : d = -1 := eq_neg_of_add_eq_zero_left hdp1
      right
      rw [Set.mem_singleton_iff, mat2Mk_inj, hdm1]
      refine ⟨by ring, by ring, ?_, by linear_combination -h3⟩
      have hval : (2 * (-1 : F) ^ 2 - (-1) - 1) / (-1) = -2 := by ring
      rw [hval]
      linear_combination -h3
  · rintro (rfl | rfl)
    · exact one_mem_autMatrices _
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
        algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
      exact ⟨by simpa using h20,
        by linear_combination -h3, by linear_combination -h3, by linear_combination -h3,
        by linear_combination -h3, by linear_combination h3, by linear_combination h3,
        by linear_combination h3, by linear_combination h3⟩

/-- Derivation matrices of $A_{9,3}(\beta_1)$ for any $\beta_1 \in \mathbb{F}$ in
characteristic `3`. -/
theorem derMatrices_algA9Char3 (h3 : (3 : F) = 0) (β₁ : F) :
    derMatrices (algA9Char3 β₁) =
      {D | ∃ b : F, D = mat2Mk (2 * b * β₁) b (2 * b * β₁) (b * β₁)} := by
  rw [algA9Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄] at hD
    rcases hD with ⟨e0, e1, _, e3, _, _, _, _⟩
    have hc : c = -d := by linear_combination e1
    have hd : d = b * β₁ := by linear_combination e0 - 2 * hc + d * h3
    have hc' : c = 2 * b * β₁ := by linear_combination hc - hd - b * β₁ * h3
    have ha : a = 2 * b * β₁ := by linear_combination -e3 + b * h3 + 2 * hd
    exact ⟨b, by simp [ha, hc', hd]⟩
  · rintro ⟨b, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA10_α₁, algA10_α₂, algA10_α₃, algA10_α₄,
      algA10_β₁, algA10_β₂, algA10_β₃, algA10_β₄]
    exact ⟨by linear_combination b * β₁ * h3,
      by linear_combination b * β₁ * h3,
      by linear_combination b * β₁ * h3,
      by linear_combination b * h3,
      by linear_combination b * β₁ ^ 2 * h3,
      by linear_combination -b * β₁ * h3,
      by linear_combination -b * β₁ * h3,
      by linear_combination -b * β₁ * h3⟩

/-! ### 10. Family $A_{10,3}(\beta_1)$ -/

/-- Automorphism matrices of $A_{10,3}(\beta_1)$ when $\beta_1 \neq 0$ (characteristic-free). -/
theorem autMatrices_algA10Char3_of_ne_zero {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA10Char3 β₁) =
      {g | ∃ a : F, a ^ 3 = 1 ∧ g = mat2Mk a 0 0 (a ^ 2)} ∪
        {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0} := by
  rw [algA10Char3_eq]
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

/-- Derivation matrices of $A_{10,3}(\beta_1)$ when $\beta_1 \neq 0$ in characteristic `3`. -/
theorem derMatrices_algA10Char3_of_ne_zero (h3 : (3 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA10Char3 β₁) = {D | ∃ a : F, D = mat2Mk a 0 0 (-a)} := by
  rw [algA10Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hD
    rcases hD with ⟨e0, e1, _, e3, _, _, _, _⟩
    have hb : b = 0 := (mul_eq_zero.mp (by linear_combination -e0)).resolve_right hβ₁
    have hc : c = 0 := by linear_combination e1
    have hd : d = -a := by linear_combination -e3 + d * h3
    exact ⟨a, by simp [hb, hc, hd]⟩
  · rintro ⟨a, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
    exact ⟨by ring, by ring, by ring, by linear_combination -a * h3,
      by linear_combination a * β₁ * h3, by ring, by ring, by ring⟩

/-- Automorphism matrices of $A_{10,3}(0)$ (characteristic-free). -/
theorem autMatrices_algA10Char3_zero :
    autMatrices (algA10Char3 (0 : F)) = {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d} := by
  rw [algA10Char3_eq]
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

/-- Derivation matrices of $A_{10,3}(0)$ in characteristic `3`. -/
theorem derMatrices_algA10Char3_zero (h3 : (3 : F) = 0) :
    derMatrices (algA10Char3 (0 : F)) = {D | ∃ a b : F, D = mat2Mk a b 0 (-a)} := by
  rw [algA10Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, _, _, _, _⟩
    have hc : c = 0 := by linear_combination e1
    have hd : d = -a := by linear_combination -e3 + d * h3
    exact ⟨a, b, by simp [hc, hd]⟩
  · rintro ⟨a, b, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA11_α₁, algA11_α₂, algA11_α₃, algA11_α₄,
      algA11_β₁, algA11_β₂, algA11_β₃, algA11_β₄]
    exact ⟨by ring, by ring, by ring, by linear_combination -a * h3,
      by ring, by ring, by ring, by ring⟩

/-! ### 11. Family $A_{11,3}(\beta_1)$ -/

/-- Automorphism matrices of $A_{11,3}(\beta_1)$ when $\beta_1 \neq 0$ in characteristic `3`. -/
theorem autMatrices_algA11Char3_of_ne_zero (h3 : (3 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA11Char3 β₁) = {mat2Mk 1 0 0 1, mat2Mk (-1) 0 0 1} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA11Char3_eq]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hg
    rcases hg with ⟨hdet, _, e1, _, e3, e4, e5, _, e7⟩
    by_cases hb : b = 0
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
      rcases sq_eq_one_cases ha2 with rfl | rfl <;> simp [hb, hc, hd1]
    · have h12d : 1 + 2 * d = 0 :=
        (mul_eq_zero.mp (show b * (1 + 2 * d) = 0 by linear_combination -e3)).resolve_left hb
      have hd1 : d = 1 := by linear_combination -h12d + d * h3
      have hc : c = 0 :=
        (mul_eq_zero.mp (show b * c = 0 by linear_combination -e1 - a * hd1)).resolve_left hb
      have hbβ : b ^ 2 * β₁ = 0 := by linear_combination -e7 + d * hd1
      exact absurd hbβ (mul_ne_zero (pow_ne_zero 2 hb) hβ₁)
  · rintro (rfl | rfl)
    · rw [mat2Mk_one]
      exact one_mem_autMatrices _
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
        algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
      exact ⟨by simp, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_{11,3}(\beta_1)$ when $\beta_1 \neq 0$ in characteristic `3`. -/
theorem derMatrices_algA11Char3_of_ne_zero (h3 : (3 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA11Char3 β₁) = {D | ∃ c : F, D = mat2Mk 0 (2 * c / β₁) c 0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA11Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hD
    rcases hD with ⟨e0, e1, _, _, e4, _, _, _⟩
    have hd : d = 0 := by linear_combination e1
    have ha : a = 0 := by
      have h2a : 2 * a = 0 :=
        (mul_eq_zero.mp (show β₁ * (2 * a) = 0 by linear_combination e4 + β₁ * hd)).resolve_left hβ₁
      exact (mul_eq_zero.mp h2a).resolve_left h2
    have hb : b = 2 * c / β₁ := eq_div_of_mul_eq hβ₁ (by linear_combination -e0)
    exact ⟨c, by simp [ha, hb, hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
    have hmul : 2 * c / β₁ * β₁ = 2 * c := div_mul_cancel₀ _ hβ₁
    refine ⟨by linear_combination -hmul, by ring, by ring,
      by linear_combination (2 * c / β₁) * h3, by ring,
      by linear_combination hmul, by linear_combination hmul, by ring⟩

/-- Automorphism matrices of $A_{11,3}(0)$ in characteristic `3`. -/
theorem autMatrices_algA11Char3_zero (h3 : (3 : F) = 0) :
    autMatrices (algA11Char3 (0 : F)) = {g | ∃ a b : F, a ≠ 0 ∧ g = mat2Mk a b 0 1} := by
  rw [algA11Char3_eq]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, g = mat2Mk a b c d :=
      ⟨g 0 0, g 0 1, g 1 0, g 1 1, eq_mat2Mk g⟩
    rw [mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hg
    rcases hg with ⟨hdet, _, _, _, _, e4, _, _, e7⟩
    have hc : c = 0 := mul_self_eq_zero.mp (by linear_combination e4)
    have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hc, h]; ring)
    have hd : d = 1 := by
      have h : d * (d - 1) = 0 := by linear_combination e7
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hd0)
    have ha0 : a ≠ 0 := fun h ↦ hdet (by rw [h, hc]; ring)
    exact ⟨a, b, ha0, by simp [hc, hd]⟩
  · rintro ⟨a, b, ha, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
    exact ⟨by simpa using ha, by ring, by ring, by ring,
      by linear_combination -b * h3, by ring, by ring, by ring, by ring⟩

/-- Derivation matrices of $A_{11,3}(0)$ in characteristic `3`. -/
theorem derMatrices_algA11Char3_zero (h3 : (3 : F) = 0) :
    derMatrices (algA11Char3 (0 : F)) = {D | ∃ a b : F, D = mat2Mk a b 0 0} := by
  have h2 := two_ne_zero_of_char_three h3
  rw [algA11Char3_eq]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : F, D = mat2Mk a b c d :=
      ⟨D 0 0, D 0 1, D 1 0, D 1 1, eq_mat2Mk D⟩
    rw [mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄] at hD
    rcases hD with ⟨e0, e1, _, _, _, _, _, _⟩
    have hd : d = 0 := by linear_combination e1
    have hc : c = 0 := (mul_eq_zero.mp (show 2 * c = 0 by linear_combination e0)).resolve_left h2
    exact ⟨a, b, by simp [hc, hd]⟩
  · rintro ⟨a, b, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA12_α₁, algA12_α₂, algA12_α₃, algA12_α₄,
      algA12_β₁, algA12_β₂, algA12_β₃, algA12_β₄]
    exact ⟨by ring, by ring, by ring, by linear_combination b * h3,
      by ring, by ring, by ring, by ring⟩

end CharThreeAutDer

end Papers.arxiv_2409_08814
