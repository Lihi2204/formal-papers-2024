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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2409_08814.CanonicalAlgebras

import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Automorphisms and Derivations in Characteristic `2` (Theorem 3.2)

This module formalizes Theorem 3.2 of Sh. Eshmirzayev and U. Bekbaev, *A Description of
Automorphisms and Derivations of All Two-Dimensional Algebras over an Arbitrary Field*
(`arXiv:2409.08814`, under standard Lean axioms), giving explicit coordinate matrix descriptions of
`autMatrices` and `derMatrices` (together with intrinsic rigidity corollaries) for all eleven
characteristic-$2$ canonical structure-constants families $A_{1,2} \dots A_{11,2}$, as well as the
Erratum 4 counterexample for $A_{8,2}(0)$ over $\mathbb{F}_2$.

## Main declarations

- `Papers.arxiv_2409_08814.autMatrices_algA1Char2`,
  `Papers.arxiv_2409_08814.derMatrices_algA1Char2`, ...,
  `Papers.arxiv_2409_08814.autMatrices_algA11Char2`,
  `Papers.arxiv_2409_08814.derMatrices_algA11Char2`: complete automorphism and derivation matrix
  sets for $A_{1,2} \dots A_{11,2}$ (Theorem 3.2).
- `Papers.arxiv_2409_08814.subsingleton_aut_algA1Char2`,
  `Papers.arxiv_2409_08814.derivationLieAlgebra_algA1Char2_eq_bot`, and intrinsic rigidity
  corollaries for all rigid branches of $A_{1,2} \dots A_{11,2}$.
- `Papers.arxiv_2409_08814.erratum4_algA8Char2_zero_zmod2`: Erratum 4 counterexample showing
  that the unguarded $A_{8,2}(0)$ formula fails invertibility at $b = 1$ over $\mathbb{F}_2$.
- `Papers.arxiv_2409_08814.erratum5_algA10Char2_one_zmod2`: Erratum 5 counterexample showing
  that over $\mathbb{F}_2$ at $\beta_1 = 1$, no $d$ satisfies $\beta_1 = d + d^2$, whereas
  `autMatrices (algA10Char2 1) = {1, mat2Mk 1 0 1 1}`.

## Source correspondence

Corresponds to `Aut-Der-2dimalg-Arxiv-16.08.26.tex`, Section 3,
Theorem 3.2 (`\label{thm4}`, lines 1085–1277).

## Formalization Notes

- **Erratum 4 ($A_{8,2}(0)$, lines 1203–1210)**: Theorem 3.2 omits the invertibility condition
  $1 + b \neq 0$ in $\mathrm{Aut}(A_{8,2}(0))$; over $\mathbb{F}_2$, $b = 1$ yields the singular
  matrix `mat2Mk 0 1 0 1`, witnessed by `erratum4_algA8Char2_zero_zmod2`.
- **Erratum 5 ($A_{10,2}(\beta_1)$, lines 1249–1264)**: Theorem 3.2 writes all six matrices of
  $\mathrm{Aut}(A_{10,2}(\beta_1))$ inside a single set qualified by `where β₁ = d + d²`; when
  $\beta_1 = d + d^2$ has no root in $\mathbb{F}$ (e.g. $\beta_1 = 1$ over $\mathbb{F}_2$), $I$ and
  `mat2Mk 1 0 1 1` remain automorphisms (`autMatrices_algA10Char2`,
  `erratum5_algA10Char2_one_zmod2`).
- **$A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ derivations (line 1090)**: Theorem 3.2 states
  $Der(A_{2,2}(\alpha_1, \alpha_4, \beta_2)) = \{0\}$ when $\alpha_4 \neq 0$ or $\beta_2 \neq 1$,
  which relies on Theorem 2.6's canonical domain $\alpha_4 \neq 0 \lor (\alpha_4 = 0 \land
  \beta_2 = 1)$ (outside it, `derMatrices_algA2Char2_zero` gives $1$-dimensional derivations,
  witnessed at $\alpha_4 = 0, \beta_2 = 0$ over $\mathbb{F}_2$ by
  `algA2Char2_zero_zero_der_ne_singleton_zero_zmod2`).
- Minor typographical slips in Theorem 3.2: line 1151 writes $Der(A_{5,2}(1, 0))$ as a single matrix
  without set notation, and line 1215 writes $a, b \in \mathbb{F}$ for $a, c \in \mathbb{F}$ in
  $Der(A_{8,2}(0))$.
-/

public section

namespace Papers.arxiv_2409_08814

open TwoDimAlgebra
open scoped CharTwo

local macro "ring2" : tactic =>
  `(tactic| first | ring1 | (apply sub_eq_zero.mp; (conv_lhs => ring_nf); simp))
local macro "lc2" ppSpace colGt e:term : tactic =>
  `(tactic| linear_combination (norm := ring2) ($e))
local macro "fs2" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring2))

section CharTwoAutDer

variable {F : Type*} [Field F]

private theorem charTwo (h2 : (2 : F) = 0) : CharP F 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2

private theorem char2_eq (h2 : (2 : F) = 0) {x y : F} (h : x + y = 0) : x = y := by
  linear_combination h - y * h2

private theorem char2_sq_eq_one_iff (h2 : (2 : F) = 0) {x : F} : x ^ 2 = 1 ↔ x = 1 := by
  have := charTwo h2
  exact ⟨fun h ↦ char2_eq h2 (eq_zero_of_pow_eq_zero (by lc2 h : (x + 1) ^ 2 = 0)),
    fun h ↦ by rw [h, one_pow]⟩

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

private theorem algA4Char2_rightTrace₁ (h2 : (2 : F) = 0) (α₁ β₁ β₂ : F) :
    (algA4Char2 α₁ β₁ β₂).rightTrace₁ = 1 := by
  rw [StructMatrix.rightTrace₁_def, algA4Char2_α₁, algA4Char2_β₃]
  linear_combination α₁ * h2

private theorem algA4Char2_rightTrace₂ (h2 : (2 : F) = 0) (α₁ β₁ β₂ : F) :
    (algA4Char2 α₁ β₁ β₂).rightTrace₂ = 0 := by
  rw [StructMatrix.rightTrace₂_def, algA4Char2_α₂, algA4Char2_β₄]
  linear_combination h2

private theorem algA7Char2_leftTrace₁ (h2 : (2 : F) = 0) (α₁ β₁ : F) :
    (algA7Char2 α₁ β₁).leftTrace₁ = 1 := by
  rw [StructMatrix.leftTrace₁_def, algA7Char2_α₁, algA7Char2_β₂]
  linear_combination α₁ * h2

private theorem algA7Char2_leftTrace₂ (h2 : (2 : F) = 0) (α₁ β₁ : F) :
    (algA7Char2 α₁ β₁).leftTrace₂ = 0 := by
  rw [StructMatrix.leftTrace₂_def, algA7Char2_α₃, algA7Char2_β₄]
  linear_combination h2

/-! ### 1. Family $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ -/

/-- Automorphism matrices of $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in
characteristic `2`. -/
theorem autMatrices_algA1Char2 (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ : F) :
    autMatrices (algA1Char2 α₁ α₂ α₄ β₁) = {1} := by
  rw [algA1Char2_eq_algA1 h2]
  exact aut_eq_one_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Derivation matrices of $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in
characteristic `2`. -/
theorem derMatrices_algA1Char2 (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ : F) :
    derMatrices (algA1Char2 α₁ α₂ α₄ β₁) = {0} := by
  rw [algA1Char2_eq_algA1 h2]
  exact der_eq_zero_of_traceMatrix_eq_one (traceMatrix_algA1 α₁ α₂ α₄ β₁)

/-- Intrinsic automorphism rigidity of $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in
characteristic `2`. -/
theorem subsingleton_aut_algA1Char2 (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ : F) :
    Subsingleton ((algA1Char2 α₁ α₂ α₄ β₁).Alg ≃ₙₐ[F] (algA1Char2 α₁ α₂ α₄ β₁).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA1Char2 h2 α₁ α₂ α₄ β₁)

/-- Intrinsic derivation rigidity of $A_{1,2}(\alpha_1, \alpha_2, \alpha_4, \beta_1)$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA1Char2_eq_bot (h2 : (2 : F) = 0) (α₁ α₂ α₄ β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA1Char2 α₁ α₂ α₄ β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA1Char2 h2 α₁ α₂ α₄ β₁)

/-! ### 2. Family $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem autMatrices_algA2Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA2Char2 α₁ α₄ β₂) = {1} := by
  rw [algA2Char2_eq_algA2 h2]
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

/-- Intrinsic automorphism rigidity of $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$
in characteristic `2`. -/
theorem subsingleton_aut_algA2Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA2Char2 α₁ α₄ β₂).Alg ≃ₙₐ[F] (algA2Char2 α₁ α₄ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA2Char2_of_ne_zero h2 hα₄)

/-- Derivation matrices of $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem derMatrices_algA2Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA2Char2 α₁ α₄ β₂) = {0} := by
  have := charTwo h2
  rw [algA2Char2_eq_algA2 h2]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA2_rightTrace₁ α₁ α₄ β₂) (algA2_rightTrace₂ α₁ α₄ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
    algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hD
  rcases hD with ⟨_, h1, _, _, h10, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := by lc2 h10 - (1 + β₂) * hc
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$
in characteristic `2`. -/
theorem derivationLieAlgebra_algA2Char2_eq_bot_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA2Char2 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA2Char2_of_ne_zero h2 hα₄)

/-- Derivation matrices of Theorem 2.6's canonical algebra $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$
($\alpha_4 \neq 0 \lor (\alpha_4 = 0 \land \beta_2 = 1)$) when $\alpha_4 \neq 0 \lor
\beta_2 \neq 1$. -/
theorem derMatrices_algA2Char2_of_ne (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F}
    (hcanon : α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 1)) (h : α₄ ≠ 0 ∨ β₂ ≠ 1) :
    derMatrices (algA2Char2 α₁ α₄ β₂) = {0} := by
  rcases hcanon with hα₄ | ⟨_, hβ₂⟩
  · exact derMatrices_algA2Char2_of_ne_zero h2 hα₄
  · rcases h with hα₄ | hne
    · exact derMatrices_algA2Char2_of_ne_zero h2 hα₄
    · exact absurd hβ₂ hne

/-- Intrinsic derivation rigidity of Theorem 2.6's canonical $A_{2,2}(\alpha_1, \alpha_4, \beta_2)$
when $\alpha_4 \neq 0 \lor \beta_2 \neq 1$. -/
theorem derivationLieAlgebra_algA2Char2_eq_bot_of_ne (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F}
    (hcanon : α₄ ≠ 0 ∨ (α₄ = 0 ∧ β₂ = 1)) (h : α₄ ≠ 0 ∨ β₂ ≠ 1) :
    TauCeti.derivationLieAlgebra F (algA2Char2 α₁ α₄ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA2Char2_of_ne h2 hcanon h)

/-- Automorphism matrices of $A_{2,2}(\alpha_1, 0, 1)$ in characteristic `2`. -/
theorem autMatrices_algA2Char2_zero_one (h2 : (2 : F) = 0) (α₁ : F) :
    autMatrices (algA2Char2 α₁ 0 1) = {g | ∃ c : F, g = mat2Mk 1 0 c 1} := by
  have := charTwo h2
  rw [algA2Char2_eq_algA2 h2]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA2_rightTrace₁ α₁ 0 1) (algA2_rightTrace₂ α₁ 0 1) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
      algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hg
    rcases hg with ⟨_, _, _, _, _, h10, _, _, _⟩
    have hd : d = 1 := by lc2 h10
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
      algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄]
    exact ⟨one_ne_zero, by ring2, by ring2, by ring2, by ring2,
      by ring2, by ring2, by ring2, by ring2⟩

/-- Full derivation matrix description of $A_{2,2}(\alpha_1, 0, \beta_2)$ for arbitrary
$\beta_2 \in \mathbb{F}$ in characteristic `2`. -/
theorem derMatrices_algA2Char2_zero (h2 : (2 : F) = 0) (α₁ β₂ : F) :
    derMatrices (algA2Char2 α₁ 0 β₂) = {D | ∃ c : F, D = mat2Mk 0 0 c ((1 + β₂) * c)} := by
  have := charTwo h2
  rw [algA2Char2_eq_algA2 h2]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
      (algA2_rightTrace₁ α₁ 0 β₂) (algA2_rightTrace₂ α₁ 0 β₂) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
      algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄] at hD
    have hd : d = (1 + β₂) * c := by lc2 hD.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA2_α₁, algA2_α₂, algA2_α₃, algA2_α₄,
      algA2_β₁, algA2_β₂, algA2_β₃, algA2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{2,2}(\alpha_1, 0, 1)$ in characteristic `2`. -/
theorem derMatrices_algA2Char2_zero_one (h2 : (2 : F) = 0) (α₁ : F) :
    derMatrices (algA2Char2 α₁ 0 1) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  have := charTwo h2
  rw [derMatrices_algA2Char2_zero h2 α₁ 1]
  simp

/-! ### 3. Family $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$ -/

/-- Automorphism matrices of $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem autMatrices_algA3Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA3Char2 α₁ α₄ β₂) = {1} := by
  rw [algA3Char2_eq_algA3 h2]
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
    (algA3_rightTrace₁ α₁ α₄ β₂) (algA3_rightTrace₂ α₁ α₄ β₂) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
    algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hg
  rcases hg with ⟨_, _, _, _, h03, _, _, _, h13⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
  have hd2 : d ^ 2 = 1 := by
    have h : 1 - d * d = 0 := (mul_eq_zero.mp h03).resolve_left hα₄
    linear_combination -h
  have hd : d = 1 := (char2_sq_eq_one_iff h2).mp hd2
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$ for $\alpha_4 \neq 0$
in characteristic `2`. -/
theorem subsingleton_aut_algA3Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA3Char2 α₁ α₄ β₂).Alg ≃ₙₐ[F] (algA3Char2 α₁ α₄ β₂).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA3Char2_of_ne_zero h2 hα₄)

/-- Automorphism matrices of $A_{3,2}(\alpha_1, 0, \beta_2)$ for $\beta_2 \neq 1$ in
characteristic `2`. -/
theorem autMatrices_algA3Char2_zero_of_ne (h2 : (2 : F) = 0) {α₁ β₂ : F} (hβ₂ : β₂ ≠ 1) :
    autMatrices (algA3Char2 α₁ 0 β₂) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  have := charTwo h2
  rw [algA3Char2_eq_algA3 h2]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, hd, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA3_rightTrace₁ α₁ 0 β₂) (algA3_rightTrace₂ α₁ 0 β₂) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hg
    rcases hg with ⟨_, _, _, _, _, h10, _, _, _⟩
    have hne : β₂ + 1 ≠ 0 := fun h ↦ hβ₂ (char2_eq h2 h)
    have hc : c = 0 := (mul_eq_zero.mp (show c * (β₂ + 1) = 0 by
      lc2 -h10)).resolve_right hne
    exact ⟨d, hd, by simp [hc]⟩
  · rintro ⟨d, hd, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp [hd, algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄, algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]

/-- Derivation matrices of $A_{3,2}(\alpha_1, \alpha_4, \beta_2)$ when
$\alpha_4 \neq 0 \lor \beta_2 \neq 1$ in characteristic `2`. -/
theorem derMatrices_algA3Char2_of_ne (h2 : (2 : F) = 0) {α₁ α₄ β₂ : F}
    (h : α₄ ≠ 0 ∨ β₂ ≠ 1) :
    derMatrices (algA3Char2 α₁ α₄ β₂) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  have := charTwo h2
  rw [algA3Char2_eq_algA3 h2]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
      (algA3_rightTrace₁ α₁ α₄ β₂) (algA3_rightTrace₂ α₁ α₄ β₂) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄] at hD
    have hc : c = 0 := by
      rcases h with hα₄ | hβ₂
      · exact (mul_eq_zero.mp (by linear_combination hD.2.1)).resolve_left hα₄
      · have hne : β₂ + 1 ≠ 0 := fun e ↦ hβ₂ (char2_eq h2 e)
        exact (mul_eq_zero.mp (show (β₂ + 1) * c = 0 by lc2 hD.2.2.2.2.1)).resolve_left hne
    exact ⟨d, by simp [hc]⟩
  · rintro ⟨d, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
      algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Automorphism matrices of $A_{3,2}(\alpha_1, 0, 1)$ in characteristic `2`. -/
theorem autMatrices_algA3Char2_zero_one (h2 : (2 : F) = 0) (α₁ : F) :
    autMatrices (algA3Char2 α₁ 0 1) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d} := by
  have := charTwo h2
  rw [algA3Char2_eq_algA3 h2]
  ext g
  refine ⟨fun hg ↦ aut_lowerTri_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 1) (algA3_rightTrace₂ α₁ 0 1) hg, ?_⟩
  rintro ⟨c, d, hd, rfl⟩
  rw [mem_aut_mat2Mk_1_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
    algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄, hd, ne_eq, not_false_eq_true, true_and]
  exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{3,2}(\alpha_1, 0, 1)$ in characteristic `2`. -/
theorem derMatrices_algA3Char2_zero_one (h2 : (2 : F) = 0) (α₁ : F) :
    derMatrices (algA3Char2 α₁ 0 1) = {D | ∃ c d : F, D = mat2Mk 0 0 c d} := by
  have := charTwo h2
  rw [algA3Char2_eq_algA3 h2]
  ext D
  refine ⟨fun hD ↦ der_lowerRow_of_rightTrace
    (algA3_rightTrace₁ α₁ 0 1) (algA3_rightTrace₂ α₁ 0 1) hD, ?_⟩
  rintro ⟨c, d, rfl⟩
  rw [mem_der_mat2Mk_0_0]
  simp only [algA3_α₁, algA3_α₂, algA3_α₃, algA3_α₄,
    algA3_β₁, algA3_β₂, algA3_β₃, algA3_β₄]
  exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 4. Family $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ -/

/-- Automorphism matrices of $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ in characteristic `2`. -/
theorem autMatrices_algA4Char2 (h2 : (2 : F) = 0) (α₁ β₁ β₂ : F) :
    autMatrices (algA4Char2 α₁ β₁ β₂) = {1, mat2Mk 1 0 (1 + β₂) 1} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_rightTrace
      (algA4Char2_rightTrace₁ h2 α₁ β₁ β₂) (algA4Char2_rightTrace₂ h2 α₁ β₁ β₂) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA4Char2_α₁, algA4Char2_α₂, algA4Char2_α₃, algA4Char2_α₄,
      algA4Char2_β₁, algA4Char2_β₂, algA4Char2_β₃, algA4Char2_β₄] at hg
    rcases hg with ⟨_, _, h01, _, _, h10, _, _, _⟩
    have hd : d = 1 := by linear_combination -h01
    subst hd
    have hcf : c * (c + (1 + β₂)) = 0 := by lc2 -h10
    rcases mul_eq_zero.mp hcf with rfl | hcb
    · simp
    · simp [char2_eq h2 hcb]
  · rintro (rfl | rfl)
    · exact one_mem_autMatrices _
    · rw [mem_aut_mat2Mk_1_0]
      simp only [algA4Char2_α₁, algA4Char2_α₂, algA4Char2_α₃, algA4Char2_α₄,
        algA4Char2_β₁, algA4Char2_β₂, algA4Char2_β₃, algA4Char2_β₄]
      exact ⟨one_ne_zero, by ring2, by ring2, by ring2, by ring2,
        by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ for $\beta_2 \neq 1$ in
characteristic `2`. -/
theorem derMatrices_algA4Char2_of_ne (h2 : (2 : F) = 0) {α₁ β₁ β₂ : F} (hβ₂ : β₂ ≠ 1) :
    derMatrices (algA4Char2 α₁ β₁ β₂) = {0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
    (algA4Char2_rightTrace₁ h2 α₁ β₁ β₂) (algA4Char2_rightTrace₂ h2 α₁ β₁ β₂) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA4Char2_α₁, algA4Char2_α₂, algA4Char2_α₃, algA4Char2_α₄,
    algA4Char2_β₁, algA4Char2_β₂, algA4Char2_β₃, algA4Char2_β₄] at hD
  rcases hD with ⟨_, h1, _, _, h4, _, _, _⟩
  have hd : d = 0 := by linear_combination h1
  have hne : β₂ + 1 ≠ 0 := fun h ↦ hβ₂ (char2_eq h2 h)
  have hc : c = 0 := (mul_eq_zero.mp (show (β₂ + 1) * c = 0 by
    lc2 h4 + β₁ * hd)).resolve_left hne
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ for $\beta_2 \neq 1$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA4Char2_eq_bot_of_ne (h2 : (2 : F) = 0) {α₁ β₁ β₂ : F}
    (hβ₂ : β₂ ≠ 1) :
    TauCeti.derivationLieAlgebra F (algA4Char2 α₁ β₁ β₂).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA4Char2_of_ne h2 hβ₂)

/-- Derivation matrices of $A_{4,2}(\alpha_1, \beta_1, 1)$ in characteristic `2`. -/
theorem derMatrices_algA4Char2_one (h2 : (2 : F) = 0) (α₁ β₁ : F) :
    derMatrices (algA4Char2 α₁ β₁ 1) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_rightTrace
      (algA4Char2_rightTrace₁ h2 α₁ β₁ 1) (algA4Char2_rightTrace₂ h2 α₁ β₁ 1) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA4Char2_α₁, algA4Char2_α₂, algA4Char2_α₃, algA4Char2_α₄,
      algA4Char2_β₁, algA4Char2_β₂, algA4Char2_β₃, algA4Char2_β₄] at hD
    have hd : d = 0 := by linear_combination hD.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA4Char2_α₁, algA4Char2_α₂, algA4Char2_α₃, algA4Char2_α₄,
      algA4Char2_β₁, algA4Char2_β₂, algA4Char2_β₃, algA4Char2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 5. Family $A_{5,2}(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_{5,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ (holds over any
field). -/
theorem autMatrices_algA5Char2_of_ne_zero {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA5Char2 α₁ α₄) = {1} := by
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  have hm := traceMatrix_mul_aut hg
  have hr00 : (traceMatrix (algA5Char2 α₁ α₄) * g) 0 0 =
      (traceMatrix (algA5Char2 α₁ α₄)) 0 0 := congrFun (congrFun hm 0) 0
  have hr01 : (traceMatrix (algA5Char2 α₁ α₄) * g) 0 1 =
      (traceMatrix (algA5Char2 α₁ α₄)) 0 1 := congrFun (congrFun hm 0) 1
  have hr10 : (traceMatrix (algA5Char2 α₁ α₄) * g) 1 0 =
      (traceMatrix (algA5Char2 α₁ α₄)) 1 0 := congrFun (congrFun hm 1) 0
  have hr11 : (traceMatrix (algA5Char2 α₁ α₄) * g) 1 1 =
      (traceMatrix (algA5Char2 α₁ α₄)) 1 1 := congrFun (congrFun hm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, traceMatrix_0_0, traceMatrix_0_1,
    traceMatrix_1_0, traceMatrix_1_1, StructMatrix.rightTrace₁_def, StructMatrix.rightTrace₂_def,
    StructMatrix.leftTrace₁_def, StructMatrix.leftTrace₂_def, algA5Char2_α₁, algA5Char2_α₂,
    algA5Char2_α₃, algA5Char2_β₂, algA5Char2_β₃, algA5Char2_β₄] at hr00 hr01 hr10 hr11
  have h00 : g 0 0 = 1 := by linear_combination hr10 - hr00
  have h01 : g 0 1 = 0 := by linear_combination hr11 - hr01
  have hge : g = mat2Mk 1 0 (g 1 0) (g 1 1) := by conv_lhs => rw [eq_mat2Mk g]; rw [h00, h01]
  rw [hge] at hg ⊢
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA5Char2_α₁, algA5Char2_α₂, algA5Char2_α₃, algA5Char2_α₄,
    algA5Char2_β₁, algA5Char2_β₂, algA5Char2_β₃, algA5Char2_β₄] at hg
  rcases hg with ⟨_, _, _, _, _, h10, _, _, h13⟩
  have hc : g 1 0 = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
  rw [hc] at h10
  have hd : g 1 1 = 1 := by linear_combination h10
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_{5,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$. -/
theorem subsingleton_aut_algA5Char2_of_ne_zero {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA5Char2 α₁ α₄).Alg ≃ₙₐ[F] (algA5Char2 α₁ α₄).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA5Char2_of_ne_zero hα₄)

/-- Derivation matrices of $A_{5,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem derMatrices_algA5Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    derMatrices (algA5Char2 α₁ α₄) = {0} := by
  rw [algA5Char2_eq_algA6 h2]
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA6_leftTrace₁ α₁ α₄) (algA6_leftTrace₂ α₁ α₄) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
    algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hD
  rcases hD with ⟨_, h1, _, _, h4, _, _, _⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h1)).resolve_left hα₄
  have hd : d = 0 := by linear_combination -h4 + (1 - 3 * α₁) * hc
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{5,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA5Char2_eq_bot_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ : F}
    (hα₄ : α₄ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA5Char2 α₁ α₄).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA5Char2_of_ne_zero h2 hα₄)

/-- Automorphism matrices of $A_{5,2}(1, 0)$ in characteristic `2`. -/
theorem autMatrices_algA5Char2_one_zero (h2 : (2 : F) = 0) :
    autMatrices (algA5Char2 (1 : F) 0) = {g | ∃ c : F, g = mat2Mk 1 0 c 1} := by
  have := charTwo h2
  rw [algA5Char2_eq_algA6 h2]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA6_leftTrace₁ (1 : F) 0) (algA6_leftTrace₂ (1 : F) 0) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
      algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hg
    rcases hg with ⟨_, _, _, _, _, h10, _, _, _⟩
    have hd : d = 1 := by lc2 h10
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
      algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄]
    exact ⟨one_ne_zero, by ring2, by ring2, by ring2, by ring2,
      by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{5,2}(1, 0)$ in characteristic `2`. -/
theorem derMatrices_algA5Char2_one_zero (h2 : (2 : F) = 0) :
    derMatrices (algA5Char2 (1 : F) 0) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  have := charTwo h2
  rw [algA5Char2_eq_algA6 h2]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA6_leftTrace₁ (1 : F) 0) (algA6_leftTrace₂ (1 : F) 0) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
      algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄] at hD
    have hd : d = 0 := by lc2 -hD.2.2.2.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA6_α₁, algA6_α₂, algA6_α₃, algA6_α₄,
      algA6_β₁, algA6_β₂, algA6_β₃, algA6_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 6. Family $A_{6,2}(\alpha_1, \alpha_4)$ -/

/-- Automorphism matrices of $A_{6,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem autMatrices_algA6Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    autMatrices (algA6Char2 α₁ α₄) = {1} := by
  rw [algA6Char2_eq_algA7 h2]
  ext g
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ one_mem_autMatrices _⟩
  obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
    (algA7_leftTrace₁ α₁ α₄) (algA7_leftTrace₂ α₁ α₄) hg
  rw [mem_aut_mat2Mk_1_0] at hg
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
    algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hg
  rcases hg with ⟨_, _, _, _, h03, _, _, _, h13⟩
  have hc : c = 0 := (mul_eq_zero.mp (by linear_combination h13)).resolve_right hα₄
  have hd2 : d ^ 2 = 1 := by
    have h : 1 - d * d = 0 := (mul_eq_zero.mp h03).resolve_left hα₄
    linear_combination -h
  have hd : d = 1 := (char2_sq_eq_one_iff h2).mp hd2
  simp [hc, hd]

/-- Intrinsic automorphism rigidity of $A_{6,2}(\alpha_1, \alpha_4)$ for $\alpha_4 \neq 0$ in
characteristic `2`. -/
theorem subsingleton_aut_algA6Char2_of_ne_zero (h2 : (2 : F) = 0) {α₁ α₄ : F} (hα₄ : α₄ ≠ 0) :
    Subsingleton ((algA6Char2 α₁ α₄).Alg ≃ₙₐ[F] (algA6Char2 α₁ α₄).Alg) :=
  subsingleton_aut_of_autMatrices_eq_singleton_one (autMatrices_algA6Char2_of_ne_zero h2 hα₄)

/-- Automorphism matrices of $A_{6,2}(\alpha_1, 0)$ for $\alpha_1 \neq 1$ in
characteristic `2`. -/
theorem autMatrices_algA6Char2_zero_of_ne (h2 : (2 : F) = 0) {α₁ : F} (hα₁ : α₁ ≠ 1) :
    autMatrices (algA6Char2 α₁ 0) = {g | ∃ d : F, d ≠ 0 ∧ g = mat2Mk 1 0 0 d} := by
  have := charTwo h2
  rw [algA6Char2_eq_algA7 h2]
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, hd, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA7_leftTrace₁ α₁ 0) (algA7_leftTrace₂ α₁ 0) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hg
    rcases hg with ⟨_, _, _, _, _, h10, _, _, _⟩
    have hne : α₁ + 1 ≠ 0 := fun h ↦ hα₁ (char2_eq h2 h)
    have hc : c = 0 := (mul_eq_zero.mp (show c * (α₁ + 1) = 0 by
      lc2 h10)).resolve_right hne
    exact ⟨d, hd, by simp [hc]⟩
  · rintro ⟨d, hd, rfl⟩
    rw [mem_aut_mat2Mk_1_0]
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄, hd, ne_eq, not_false_eq_true, true_and]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{6,2}(\alpha_1, \alpha_4)$ when $\alpha_1 \neq 1 \lor \alpha_4 \neq 0$
in characteristic `2`. -/
theorem derMatrices_algA6Char2_of_ne (h2 : (2 : F) = 0) {α₁ α₄ : F} (h : α₁ ≠ 1 ∨ α₄ ≠ 0) :
    derMatrices (algA6Char2 α₁ α₄) = {D | ∃ d : F, D = mat2Mk 0 0 0 d} := by
  have := charTwo h2
  rw [algA6Char2_eq_algA7 h2]
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA7_leftTrace₁ α₁ α₄) (algA7_leftTrace₂ α₁ α₄) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄] at hD
    have hc : c = 0 := by
      rcases h with hα₁ | hα₄
      · have hne : α₁ + 1 ≠ 0 := fun e ↦ hα₁ (char2_eq h2 e)
        exact (mul_eq_zero.mp (show (α₁ + 1) * c = 0 by lc2 hD.2.2.2.2.1)).resolve_left hne
      · exact (mul_eq_zero.mp (by linear_combination hD.2.1)).resolve_left hα₄
    exact ⟨d, by simp [hc]⟩
  · rintro ⟨d, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
      algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Automorphism matrices of $A_{6,2}(1, 0)$ in characteristic `2`. -/
theorem autMatrices_algA6Char2_one_zero (h2 : (2 : F) = 0) :
    autMatrices (algA6Char2 (1 : F) 0) = {g | ∃ c d : F, d ≠ 0 ∧ g = mat2Mk 1 0 c d} := by
  have := charTwo h2
  rw [algA6Char2_eq_algA7 h2]
  ext g
  refine ⟨fun hg ↦ aut_lowerTri_of_leftTrace
    (algA7_leftTrace₁ (1 : F) 0) (algA7_leftTrace₂ (1 : F) 0) hg, ?_⟩
  rintro ⟨c, d, hd, rfl⟩
  rw [mem_aut_mat2Mk_1_0]
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
    algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄, hd, ne_eq, not_false_eq_true, true_and]
  exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{6,2}(1, 0)$ in characteristic `2`. -/
theorem derMatrices_algA6Char2_one_zero (h2 : (2 : F) = 0) :
    derMatrices (algA6Char2 (1 : F) 0) = {D | ∃ c d : F, D = mat2Mk 0 0 c d} := by
  have := charTwo h2
  rw [algA6Char2_eq_algA7 h2]
  ext D
  refine ⟨fun hD ↦ der_lowerRow_of_leftTrace
    (algA7_leftTrace₁ (1 : F) 0) (algA7_leftTrace₂ (1 : F) 0) hD, ?_⟩
  rintro ⟨c, d, rfl⟩
  rw [mem_der_mat2Mk_0_0]
  simp only [algA7_α₁, algA7_α₂, algA7_α₃, algA7_α₄,
    algA7_β₁, algA7_β₂, algA7_β₃, algA7_β₄]
  exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 7. Family $A_{7,2}(\alpha_1, \beta_1)$ -/

/-- Automorphism matrices of $A_{7,2}(\alpha_1, \beta_1)$ in characteristic `2`. -/
theorem autMatrices_algA7Char2 (h2 : (2 : F) = 0) (α₁ β₁ : F) :
    autMatrices (algA7Char2 α₁ β₁) = {1, mat2Mk 1 0 (α₁ + 1) 1} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨c, d, _, rfl⟩ := aut_lowerTri_of_leftTrace
      (algA7Char2_leftTrace₁ h2 α₁ β₁) (algA7Char2_leftTrace₂ h2 α₁ β₁) hg
    rw [mem_aut_mat2Mk_1_0] at hg
    simp only [algA7Char2_α₁, algA7Char2_α₂, algA7Char2_α₃, algA7Char2_α₄,
      algA7Char2_β₁, algA7Char2_β₂, algA7Char2_β₃, algA7Char2_β₄] at hg
    rcases hg with ⟨_, _, h01, _, _, h10, _, _, _⟩
    have hd : d = 1 := by linear_combination -h01
    subst hd
    have hcf : c * (c + (α₁ + 1)) = 0 := by lc2 -h10
    rcases mul_eq_zero.mp hcf with rfl | hca
    · simp
    · simp [char2_eq h2 hca]
  · rintro (rfl | rfl)
    · exact one_mem_autMatrices _
    · rw [mem_aut_mat2Mk_1_0]
      simp only [algA7Char2_α₁, algA7Char2_α₂, algA7Char2_α₃, algA7Char2_α₄,
        algA7Char2_β₁, algA7Char2_β₂, algA7Char2_β₃, algA7Char2_β₄]
      exact ⟨one_ne_zero, by ring2, by ring2, by ring2, by ring2,
        by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{7,2}(\alpha_1, \beta_1)$ for $\alpha_1 \neq 1$ in
characteristic `2`. -/
theorem derMatrices_algA7Char2_of_ne (h2 : (2 : F) = 0) {α₁ : F} (hα₁ : α₁ ≠ 1) (β₁ : F) :
    derMatrices (algA7Char2 α₁ β₁) = {0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
    (algA7Char2_leftTrace₁ h2 α₁ β₁) (algA7Char2_leftTrace₂ h2 α₁ β₁) hD
  rw [mem_der_mat2Mk_0_0] at hD
  simp only [algA7Char2_α₁, algA7Char2_α₂, algA7Char2_α₃, algA7Char2_α₄,
    algA7Char2_β₁, algA7Char2_β₂, algA7Char2_β₃, algA7Char2_β₄] at hD
  rcases hD with ⟨_, h1, _, _, h4, _, _, _⟩
  have hd : d = 0 := by linear_combination h1
  have hne : α₁ + 1 ≠ 0 := fun h ↦ hα₁ (char2_eq h2 h)
  have hc : c = 0 := (mul_eq_zero.mp (show (α₁ + 1) * c = 0 by
    lc2 h4 + β₁ * hd)).resolve_left hne
  simp [hc, hd]

/-- Intrinsic derivation rigidity of $A_{7,2}(\alpha_1, \beta_1)$ for $\alpha_1 \neq 1$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA7Char2_eq_bot_of_ne (h2 : (2 : F) = 0) {α₁ : F} (hα₁ : α₁ ≠ 1)
    (β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA7Char2 α₁ β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA7Char2_of_ne h2 hα₁ β₁)

/-- Derivation matrices of $A_{7,2}(1, \beta_1)$ in characteristic `2`. -/
theorem derMatrices_algA7Char2_one (h2 : (2 : F) = 0) (β₁ : F) :
    derMatrices (algA7Char2 (1 : F) β₁) = {D | ∃ c : F, D = mat2Mk 0 0 c 0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · obtain ⟨c, d, rfl⟩ := der_lowerRow_of_leftTrace
      (algA7Char2_leftTrace₁ h2 1 β₁) (algA7Char2_leftTrace₂ h2 1 β₁) hD
    rw [mem_der_mat2Mk_0_0] at hD
    simp only [algA7Char2_α₁, algA7Char2_α₂, algA7Char2_α₃, algA7Char2_α₄,
      algA7Char2_β₁, algA7Char2_β₂, algA7Char2_β₃, algA7Char2_β₄] at hD
    have hd : d = 0 := by linear_combination hD.2.1
    exact ⟨c, by simp [hd]⟩
  · rintro ⟨c, rfl⟩
    rw [mem_der_mat2Mk_0_0]
    simp only [algA7Char2_α₁, algA7Char2_α₂, algA7Char2_α₃, algA7Char2_α₄,
      algA7Char2_β₁, algA7Char2_β₂, algA7Char2_β₃, algA7Char2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 8. Family $A_{8,2}(\beta_1)$ -/

/-- Automorphism matrices of $A_{8,2}(\beta_1)$ for $\beta_1 \neq 0$ in characteristic `2`. -/
theorem autMatrices_algA8Char2_of_ne_zero (h2 : (2 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA8Char2 β₁) =
      {1} ∪
      {g | ∃ d : F, d ^ 2 + d + 1 ≠ 0 ∧ β₁ = (d ^ 2 + d + 1)⁻¹ ∧
        g = mat2Mk (1 + d) (1 + d + d ^ 2) 1 d} ∪
      {g | ∃ d : F, d ≠ 0 ∧ β₁ = (1 + d) / d ^ 3 ∧
        g = mat2Mk d (d + d ^ 2) ((1 + d) / d) d} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
    simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
      algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄] at hg
    rcases hg with ⟨hdet, h00, h01, _, h03, h10, _, _, h13⟩
    have hc2 : b * β₁ = c ^ 2 := by lc2 h00
    have ha : a = b + d ^ 2 := by lc2 h03
    have hc : c = d + d ^ 2 + b ^ 2 * β₁ := by lc2 h13
    have h01' : a * (1 + d) + c * (b + d) = 0 := by lc2 h01
    have h10' : d * β₁ = a ^ 2 * β₁ + c ^ 2 := by lc2 h10
    by_cases hb : b = 0
    · have hc0 : c = 0 := eq_zero_of_pow_eq_zero (by rw [← hc2, hb, zero_mul])
      have hd0 : d ≠ 0 := fun h ↦ hdet (by rw [hb, h, mul_zero, zero_mul, sub_zero])
      rw [hb] at ha hc
      rw [hc0] at hc
      have hd1 : d = 1 := by
        have hdd : d * (1 + d) = 0 := by lc2 hc
        exact (char2_eq h2 ((mul_eq_zero.mp hdd).resolve_left hd0)).symm
      rw [hd1] at ha
      have ha1 : a = 1 := by lc2 ha
      left; left; rw [Set.mem_singleton_iff]
      conv_lhs => rw [eq_mat2Mk g]
      rw [← mat2Mk_one, mat2Mk_inj]
      exact ⟨ha1, hb, hc0, hd1⟩
    · have hd_eq : d = a ^ 2 + b := by
        have hmul : (d + (a ^ 2 + b)) * β₁ = 0 := by lc2 h10' + hc2
        exact char2_eq h2 ((mul_eq_zero.mp hmul).resolve_right hβ₁)
      have had : (a + d) * (a + d + 1) = 0 := by lc2 ha + hd_eq
      rcases mul_eq_zero.mp had with had0 | had1
      · have had_eq : a = d := char2_eq h2 had0
        rw [had_eq] at ha
        have hb_eq : b = d + d ^ 2 := by lc2 ha
        have hd0 : d ≠ 0 := fun h ↦ hb (by rw [hb_eq, h]; ring)
        have hd1 : 1 + d ≠ 0 := fun h ↦ hb (by rw [hb_eq]; lc2 d * h)
        rw [had_eq, hb_eq] at h01'
        have hcd : c * d = 1 + d := by
          have hm : d * (c * d + (1 + d)) = 0 := by lc2 h01'
          exact char2_eq h2 ((mul_eq_zero.mp hm).resolve_left hd0)
        have hc_eq : c = (1 + d) / d := eq_div_of_mul_eq hd0 hcd
        have hβ : β₁ = (1 + d) / d ^ 3 := by
          rw [eq_div_iff (pow_ne_zero 3 hd0)]
          apply mul_left_cancel₀ hd1
          have h1 : (1 + d) * (β₁ * d ^ 3) = d ^ 2 * (b * β₁) := by rw [hb_eq]; ring2
          rw [h1, hc2, hc_eq]
          fs2
        right
        refine ⟨d, hd0, hβ, ?_⟩
        conv_lhs => rw [eq_mat2Mk g]
        rw [mat2Mk_inj]
        exact ⟨had_eq, hb_eq, hc_eq, rfl⟩
      · have had_eq : a = 1 + d := by lc2 had1
        rw [had_eq] at ha
        have hb_eq : b = 1 + d + d ^ 2 := by lc2 ha
        have hd2 : d ^ 2 + d + 1 ≠ 0 := fun h ↦ hb (by lc2 hb_eq - h)
        rw [had_eq, hb_eq] at h01'
        have hfact : (1 + d ^ 2) * (1 + c) = 0 := by lc2 h01'
        rcases mul_eq_zero.mp hfact with h1d | h1c
        · have hd1 : d = 1 := by
            have hp : (1 + d) ^ 2 = 0 := by lc2 h1d
            exact (char2_eq h2 (eq_zero_of_pow_eq_zero hp)).symm
          rw [hd1] at hc
          have ha0 : a = 0 := by have h := had_eq; rw [hd1] at h; lc2 h
          have hb1 : b = 1 := by have h := hb_eq; rw [hd1] at h; lc2 h
          rw [hb1] at hc hc2
          have hcb : c = β₁ := by lc2 hc
          have hcc : c * (c + 1) = 0 := by lc2 hc2 + hcb
          have hc1 : c = 1 := by
            rcases mul_eq_zero.mp hcc with hc0 | hc1
            · exact absurd (by lc2 hcb - hc0) hβ₁
            · exact char2_eq h2 hc1
          have hβ1 : β₁ = 1 := by rw [← hcb, hc1]
          have hβ : β₁ = (d ^ 2 + d + 1)⁻¹ := by rw [hd1, hβ1]; simp
          left; right
          refine ⟨d, hd2, hβ, ?_⟩
          conv_lhs => rw [eq_mat2Mk g]
          rw [mat2Mk_inj]
          exact ⟨had_eq, hb_eq, hc1, rfl⟩
        · have hc1 : c = 1 := (char2_eq h2 h1c).symm
          rw [hb_eq, hc1] at hc2
          have hβ : β₁ = (d ^ 2 + d + 1)⁻¹ := eq_inv_of_mul_eq_one_right (by lc2 hc2)
          left; right
          refine ⟨d, hd2, hβ, ?_⟩
          conv_lhs => rw [eq_mat2Mk g]
          rw [mat2Mk_inj]
          exact ⟨had_eq, hb_eq, hc1, rfl⟩
  · rintro ((rfl | ⟨d, hd, hβ, rfl⟩) | ⟨d, hd, hβ, rfl⟩)
    · exact one_mem_autMatrices _
    · set q := (d ^ 2 + d + 1)⁻¹
      have hq : (d ^ 2 + d + 1) * q = 1 := mul_inv_cancel₀ hd
      rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
        algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄, hβ]
      refine ⟨?_, by lc2 hq, by ring2, by ring2, by ring2,
        by lc2 hq, by lc2 (1 + d) * hq, by lc2 (1 + d) * hq, by lc2 (1 + d + d ^ 2) * hq⟩
      · have h1 : (1 + d) * d - (1 + d + d ^ 2) * 1 = 1 := by ring2
        rw [h1]; exact one_ne_zero
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
        algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄, hβ]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : d * d - (d + d ^ 2) * ((1 + d) / d) = 1 := by fs2
        rw [h1]; exact one_ne_zero
      all_goals fs2

/-- Derivation matrices of $A_{8,2}(\beta_1)$ for $\beta_1 \neq 0$ in characteristic `2`. -/
theorem derMatrices_algA8Char2_of_ne_zero (h2 : (2 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA8Char2 β₁) = {0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
    algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have hb : D 0 1 = 0 := (mul_eq_zero.mp (show D 0 1 * β₁ = 0 by lc2 -e0)).resolve_right hβ₁
  have hd : D 1 1 = 0 := (mul_eq_zero.mp (show D 1 1 * β₁ = 0 by lc2 -e4)).resolve_right hβ₁
  rw [hb] at e3
  rw [hd] at e1
  have ha : D 0 0 = 0 := by lc2 -e3
  have hc : D 1 0 = 0 := by lc2 e1
  rw [Set.mem_singleton_iff]
  conv_lhs => rw [eq_mat2Mk D]
  rw [← mat2Mk_zero, mat2Mk_inj]
  exact ⟨ha, hb, hc, hd⟩

/-- Intrinsic derivation rigidity of $A_{8,2}(\beta_1)$ for $\beta_1 \neq 0$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA8Char2_eq_bot_of_ne_zero (h2 : (2 : F) = 0) {β₁ : F}
    (hβ₁ : β₁ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA8Char2 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA8Char2_of_ne_zero h2 hβ₁)

/-- Automorphism matrices of $A_{8,2}(0)$ in characteristic `2` (incorporating the Erratum 4
invertibility guard $1 + b \neq 0$). -/
theorem autMatrices_algA8Char2_zero (h2 : (2 : F) = 0) :
    autMatrices (algA8Char2 (0 : F)) = {g | ∃ b : F, 1 + b ≠ 0 ∧ g = mat2Mk (1 + b) b 0 1} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
      algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄] at hg
    rcases hg with ⟨hdet, h00, _, _, h03, _, _, _, h13⟩
    have hc : g 1 0 = 0 := eq_zero_of_pow_eq_zero (by lc2 -h00 : g 1 0 ^ 2 = 0)
    rw [hc] at h13
    have hdd : g 1 1 * (1 + g 1 1) = 0 := by lc2 h13
    have hd0 : g 1 1 ≠ 0 := fun h ↦ hdet (by rw [h, hc, mul_zero, mul_zero, sub_zero])
    have hd1 : g 1 1 = 1 := (char2_eq h2 ((mul_eq_zero.mp hdd).resolve_left hd0)).symm
    rw [hd1] at h03
    have ha : g 0 0 = 1 + g 0 1 := by lc2 h03
    have hb1 : 1 + g 0 1 ≠ 0 := by simpa [ha, hc, hd1] using hdet
    refine ⟨g 0 1, hb1, ?_⟩
    conv_lhs => rw [eq_mat2Mk g]
    rw [mat2Mk_inj]
    exact ⟨ha, rfl, hc, hd1⟩
  · rintro ⟨b, hb, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
      algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄]
    refine ⟨by simpa using hb, by ring2, by ring2, by ring2, by ring2,
      by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{8,2}(0)$ in characteristic `2`. -/
theorem derMatrices_algA8Char2_zero (h2 : (2 : F) = 0) :
    derMatrices (algA8Char2 (0 : F)) = {D | ∃ a c : F, D = mat2Mk a a c c} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
      algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, _, _, _, _⟩
    have hb : D 0 1 = D 0 0 := by lc2 -e3
    have hd : D 1 1 = D 1 0 := by lc2 e1
    refine ⟨D 0 0, D 1 0, ?_⟩
    conv_lhs => rw [eq_mat2Mk D]
    rw [mat2Mk_inj]
    exact ⟨rfl, hb, rfl, hd⟩
  · rintro ⟨a, c, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA8Char2_α₁, algA8Char2_α₂, algA8Char2_α₃, algA8Char2_α₄,
      algA8Char2_β₁, algA8Char2_β₂, algA8Char2_β₃, algA8Char2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 9. Family $A_{9,2}(\beta_1)$ -/

/-- Automorphism matrices of $A_{9,2}(\beta_1)$ for $\beta_1 \neq 0$ (holds over any field). -/
theorem autMatrices_algA9Char2_of_ne_zero {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    autMatrices (algA9Char2 β₁) =
      {g | ∃ d : F, d ^ 3 = 1 ∧ g = mat2Mk (d ^ 2) 0 0 d} ∪
      {g | ∃ b : F, b ≠ 0 ∧ b⁻¹ ^ 3 = β₁ ∧ g = mat2Mk 0 b b⁻¹ 0} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
    simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
      algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄] at hg
    rcases hg with ⟨hdet, h00, h01, _, h03, h10, h11, _, h13⟩
    have hab : a * b = 0 := (mul_eq_zero.mp (by linear_combination -h11)).resolve_left hβ₁
    have ha : a = d ^ 2 := by linear_combination h03
    rcases mul_eq_zero.mp hab with ha0 | hb0
    · have hd0 : d = 0 := eq_zero_of_pow_eq_zero (by linear_combination -ha + ha0 : d ^ 2 = 0)
      have hbc : b * c ≠ 0 := by simpa [ha0, hd0] using hdet
      have hb : b ≠ 0 := left_ne_zero_of_mul hbc
      have hc : c = β₁ * b ^ 2 := by linear_combination h13
      have hc2 : c ^ 2 = b * β₁ := by linear_combination -h00
      have hβb3 : β₁ * b ^ 3 = 1 := by
        apply mul_right_cancel₀ (mul_ne_zero hβ₁ hb)
        calc
          β₁ * b ^ 3 * (β₁ * b) = (β₁ * b ^ 2) ^ 2 := by ring
          _ = c ^ 2 := by rw [hc]
          _ = 1 * (b * β₁) := by rw [hc2, one_mul]
          _ = 1 * (β₁ * b) := by ring
      have hc_inv : c = b⁻¹ := by
        apply mul_right_cancel₀ hb
        rw [inv_mul_cancel₀ hb, hc]
        linear_combination hβb3
      have hb3 : b⁻¹ ^ 3 = β₁ := by
        apply mul_right_cancel₀ (pow_ne_zero 3 hb)
        rw [← mul_pow, inv_mul_cancel₀ hb, one_pow]
        exact hβb3.symm
      right; refine ⟨b, hb, hb3, ?_⟩
      conv_lhs => rw [eq_mat2Mk g]
      rw [mat2Mk_inj]
      exact ⟨ha0, rfl, hc_inv, hd0⟩
    · have hc0 : c = 0 := by rw [hb0] at h13; linear_combination h13
      have had : a * d ≠ 0 := by simpa [hb0, hc0] using hdet
      have hd0 : d ≠ 0 := right_ne_zero_of_mul had
      have hd3 : d ^ 3 = 1 := by
        rw [ha] at h10
        have hdd : d ^ 4 = d := (mul_right_cancel₀ hβ₁ (by linear_combination h10)).symm
        apply mul_right_cancel₀ hd0
        linear_combination hdd
      left; refine ⟨d, hd3, ?_⟩
      conv_lhs => rw [eq_mat2Mk g]
      rw [mat2Mk_inj]
      exact ⟨ha, hb0, hc0, rfl⟩
  · rintro (⟨d, hd3, rfl⟩ | ⟨b, hb, hb3, rfl⟩)
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
        algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hdet : d ^ 2 * d - 0 * 0 = 1 := by linear_combination hd3
        rw [hdet]; exact one_ne_zero
      · ring
      · ring
      · ring
      · ring
      · calc
          0 * 0 + d * β₁ = 1 * (d * β₁) := by ring
          _ = d ^ 3 * (d * β₁) := by rw [hd3]
          _ = _ := by ring
      · ring
      · ring
      · ring
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
        algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄, ← hb3]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hdet : (0 : F) * 0 - b * b⁻¹ = -1 := by rw [mul_inv_cancel₀ hb]; ring
        rw [hdet]; exact neg_ne_zero.mpr one_ne_zero
      all_goals fs2

/-- Derivation matrices of $A_{9,2}(\beta_1)$ for $\beta_1 \neq 0$ in characteristic `2`. -/
theorem derMatrices_algA9Char2_of_ne_zero (h2 : (2 : F) = 0) {β₁ : F} (hβ₁ : β₁ ≠ 0) :
    derMatrices (algA9Char2 β₁) = {0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
    algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have hb : D 0 1 = 0 :=
    (mul_eq_zero.mp (show D 0 1 * β₁ = 0 by linear_combination -e0)).resolve_right hβ₁
  have hc : D 1 0 = 0 := by linear_combination e1
  have ha : D 0 0 = 0 := by lc2 -e3
  have hd : D 1 1 = 0 := (mul_eq_zero.mp (show β₁ * D 1 1 = 0 by lc2 -e4)).resolve_left hβ₁
  rw [Set.mem_singleton_iff]
  conv_lhs => rw [eq_mat2Mk D]
  rw [← mat2Mk_zero, mat2Mk_inj]
  exact ⟨ha, hb, hc, hd⟩

/-- Intrinsic derivation rigidity of $A_{9,2}(\beta_1)$ for $\beta_1 \neq 0$ in
characteristic `2`. -/
theorem derivationLieAlgebra_algA9Char2_eq_bot_of_ne_zero (h2 : (2 : F) = 0) {β₁ : F}
    (hβ₁ : β₁ ≠ 0) :
    TauCeti.derivationLieAlgebra F (algA9Char2 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero
    (derMatrices_algA9Char2_of_ne_zero h2 hβ₁)

/-- Automorphism matrices of $A_{9,2}(0)$ (holds over any field). -/
theorem autMatrices_algA9Char2_zero :
    autMatrices (algA9Char2 (0 : F)) =
      {g | ∃ b d : F, d ≠ 0 ∧ g = mat2Mk (d ^ 2) b 0 d} := by
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
      algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄] at hg
    rcases hg with ⟨hdet, h00, _, _, h03, _, _, _, _⟩
    have hc : g 1 0 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -h00 : g 1 0 ^ 2 = 0)
    have ha : g 0 0 = g 1 1 ^ 2 := by linear_combination h03
    have hd : g 1 1 ≠ 0 := fun h ↦ hdet (by rw [ha, h, hc, zero_pow two_ne_zero]; ring)
    refine ⟨g 0 1, g 1 1, hd, ?_⟩
    conv_lhs => rw [eq_mat2Mk g]
    rw [mat2Mk_inj]
    exact ⟨ha, rfl, hc, rfl⟩
  · rintro ⟨b, d, hd, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
      algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄]
    refine ⟨?_, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    simpa using pow_ne_zero 3 hd

/-- Derivation matrices of $A_{9,2}(0)$ in characteristic `2`. -/
theorem derMatrices_algA9Char2_zero (h2 : (2 : F) = 0) :
    derMatrices (algA9Char2 (0 : F)) = {D | ∃ b d : F, D = mat2Mk 0 b 0 d} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
      algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, _, _, _, _⟩
    have ha : D 0 0 = 0 := by lc2 -e3
    have hc : D 1 0 = 0 := by linear_combination e1
    refine ⟨D 0 1, D 1 1, ?_⟩
    conv_lhs => rw [eq_mat2Mk D]
    rw [mat2Mk_inj]
    exact ⟨ha, rfl, hc, rfl⟩
  · rintro ⟨b, d, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA9Char2_α₁, algA9Char2_α₂, algA9Char2_α₃, algA9Char2_α₄,
      algA9Char2_β₁, algA9Char2_β₂, algA9Char2_β₃, algA9Char2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

/-! ### 10. Family $A_{10,2}(\beta_1)$ -/

/-- Automorphism matrices of $A_{10,2}(\beta_1)$ in characteristic `2`. -/
theorem autMatrices_algA10Char2 (h2 : (2 : F) = 0) (β₁ : F) :
    autMatrices (algA10Char2 β₁) =
      {1, mat2Mk 1 0 1 1} ∪
      {g | ∃ d : F, β₁ = d + d ^ 2 ∧
        (g = mat2Mk d 1 (1 + d ^ 2) d ∨
         g = mat2Mk d 1 (1 + d + d ^ 2) (1 + d) ∨
         g = mat2Mk (1 + d) 1 (1 + d + d ^ 2) d ∨
         g = mat2Mk (1 + d) 1 (d ^ 2) (1 + d))} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    set a := g 0 0; set b := g 0 1; set c := g 1 0; set d := g 1 1
    simp only [algA10Char2_α₁, algA10Char2_α₂, algA10Char2_α₃, algA10Char2_α₄,
      algA10Char2_β₁, algA10Char2_β₂, algA10Char2_β₃, algA10Char2_β₄] at hg
    rcases hg with ⟨hdet, h00, h01, _, h03, h10, _, _, h13⟩
    have hb_eq : b * (b + 1) = 0 := by lc2 -h03
    rcases mul_eq_zero.mp hb_eq with hb0 | hb1
    · rw [hb0] at h00 h01 hdet
      have ha_eq : a * (a + 1) = 0 := by lc2 h00
      have had : a * d ≠ 0 := by simpa using hdet
      have ha1 : a = 1 :=
        char2_eq h2 ((mul_eq_zero.mp ha_eq).resolve_left (left_ne_zero_of_mul had))
      rw [ha1] at h01 h10
      have hd1 : d = 1 := by lc2 h01
      rw [hd1] at h10
      have hc_eq : c * (c + 1) = 0 := by lc2 -h10
      left
      rw [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases mul_eq_zero.mp hc_eq with hc0 | hc1
      · left; conv_lhs => rw [eq_mat2Mk g]
        rw [← mat2Mk_one, mat2Mk_inj]; exact ⟨ha1, hb0, hc0, hd1⟩
      · have hc1' : c = 1 := char2_eq h2 hc1
        right; conv_lhs => rw [eq_mat2Mk g]
        rw [mat2Mk_inj]; exact ⟨ha1, hb0, hc1', hd1⟩
    · have hb_val : b = 1 := char2_eq h2 hb1
      rw [hb_val] at h00 h01 h13
      have hβa : β₁ = a + a ^ 2 := by lc2 -h00
      have hβd : β₁ = d + d ^ 2 := by lc2 -h13
      have hc_val : c = 1 + a * d := by lc2 h01
      have had : (a + d) * (a + d + 1) = 0 := by lc2 hβd - hβa
      right
      refine ⟨d, hβd, ?_⟩
      rcases mul_eq_zero.mp had with had0 | had1
      · have ha_val : a = d := char2_eq h2 had0
        rw [ha_val] at hc_val
        have hc' : c = 1 + d ^ 2 := by lc2 hc_val
        left; conv_lhs => rw [eq_mat2Mk g]
        rw [mat2Mk_inj]; exact ⟨ha_val, hb_val, hc', rfl⟩
      · have ha_val : a = 1 + d := by lc2 had1
        rw [ha_val] at hc_val
        have hc' : c = 1 + d + d ^ 2 := by lc2 hc_val
        right; right; left; conv_lhs => rw [eq_mat2Mk g]
        rw [mat2Mk_inj]; exact ⟨ha_val, hb_val, hc', rfl⟩
  · rintro ((rfl | rfl) | ⟨d, rfl, hcases⟩)
    · exact one_mem_autMatrices _
    · rw [mem_autMatrices_mat2Mk_iff]
      simp only [algA10Char2_α₁, algA10Char2_α₂, algA10Char2_α₃, algA10Char2_α₄,
        algA10Char2_β₁, algA10Char2_β₂, algA10Char2_β₃, algA10Char2_β₄]
      refine ⟨by norm_num, by ring2, by ring2, by ring2, by ring2,
        by ring2, by ring2, by ring2, by ring2⟩
    · rcases hcases with rfl | rfl | rfl | rfl <;>
      · rw [mem_autMatrices_mat2Mk_iff]
        simp only [algA10Char2_α₁, algA10Char2_α₂, algA10Char2_α₃, algA10Char2_α₄,
          algA10Char2_β₁, algA10Char2_β₂, algA10Char2_β₃, algA10Char2_β₄]
        refine ⟨fun h ↦ one_ne_zero (by lc2 -h), by ring2, by ring2, by ring2, by ring2,
          by ring2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{10,2}(\beta_1)$ in characteristic `2`. -/
theorem derMatrices_algA10Char2 (h2 : (2 : F) = 0) (β₁ : F) :
    derMatrices (algA10Char2 β₁) = {0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, fun hD ↦ hD.symm ▸ zero_mem_derMatrices _⟩
  rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
  simp only [algA10Char2_α₁, algA10Char2_α₂, algA10Char2_α₃, algA10Char2_α₄,
    algA10Char2_β₁, algA10Char2_β₂, algA10Char2_β₃, algA10Char2_β₄] at hD
  rcases hD with ⟨e0, e1, _, e3, e4, _, _, _⟩
  have hb : D 0 1 = 0 := by lc2 e3
  rw [hb] at e0 e1
  have ha : D 0 0 = 0 := by lc2 e0
  have hd : D 1 1 = 0 := by lc2 e1
  rw [hd] at e4
  have hc : D 1 0 = 0 := by lc2 -e4
  rw [Set.mem_singleton_iff]
  conv_lhs => rw [eq_mat2Mk D]
  rw [← mat2Mk_zero, mat2Mk_inj]
  exact ⟨ha, hb, hc, hd⟩

/-- Intrinsic derivation rigidity of $A_{10,2}(\beta_1)$ in characteristic `2`. -/
theorem derivationLieAlgebra_algA10Char2_eq_bot (h2 : (2 : F) = 0) (β₁ : F) :
    TauCeti.derivationLieAlgebra F (algA10Char2 β₁).Alg = ⊥ :=
  derivationLieAlgebra_eq_bot_of_derMatrices_eq_singleton_zero (derMatrices_algA10Char2 h2 β₁)

/-! ### 11. Family $A_{11,2}(\beta_1)$ -/

/-- Automorphism matrices of $A_{11,2}(\beta_1)$ in characteristic `2`. -/
theorem autMatrices_algA11Char2 (h2 : (2 : F) = 0) (β₁ : F) :
    autMatrices (algA11Char2 β₁) =
      {g | ∃ a c : F, a ≠ 0 ∧ c ^ 2 = (1 + a ^ 2) * β₁ ∧ g = mat2Mk a 0 c 1} := by
  have := charTwo h2
  ext g
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [eq_mat2Mk g, mem_autMatrices_mat2Mk_iff] at hg
    simp only [algA11Char2_α₁, algA11Char2_α₂, algA11Char2_α₃, algA11Char2_α₄,
      algA11Char2_β₁, algA11Char2_β₂, algA11Char2_β₃, algA11Char2_β₄] at hg
    rcases hg with ⟨hdet, _, h01, _, h03, h10, _, _, _⟩
    have hb : g 0 1 = 0 := by lc2 h03
    have ha : g 0 0 ≠ 0 := fun h ↦ hdet (by rw [h, hb, zero_mul, zero_mul, sub_zero])
    rw [hb] at h01
    have hd : g 1 1 = 1 := mul_left_cancel₀ ha (by linear_combination -h01)
    rw [hd] at h10
    have hc2 : g 1 0 ^ 2 = (1 + g 0 0 ^ 2) * β₁ := by lc2 -h10
    refine ⟨g 0 0, g 1 0, ha, hc2, ?_⟩
    conv_lhs => rw [eq_mat2Mk g]
    rw [mat2Mk_inj]
    exact ⟨rfl, hb, rfl, hd⟩
  · rintro ⟨a, c, ha, hc2, rfl⟩
    rw [mem_autMatrices_mat2Mk_iff]
    simp only [algA11Char2_α₁, algA11Char2_α₂, algA11Char2_α₃, algA11Char2_α₄,
      algA11Char2_β₁, algA11Char2_β₂, algA11Char2_β₃, algA11Char2_β₄]
    refine ⟨by simpa using ha, by ring2, by ring2, by ring2, by ring2,
      by lc2 -hc2, by ring2, by ring2, by ring2⟩

/-- Derivation matrices of $A_{11,2}(\beta_1)$ in characteristic `2`. -/
theorem derMatrices_algA11Char2 (h2 : (2 : F) = 0) (β₁ : F) :
    derMatrices (algA11Char2 β₁) = {D | ∃ a c : F, D = mat2Mk a 0 c 0} := by
  have := charTwo h2
  ext D
  refine ⟨fun hD ↦ ?_, ?_⟩
  · rw [eq_mat2Mk D, mem_derMatrices_mat2Mk_iff] at hD
    simp only [algA11Char2_α₁, algA11Char2_α₂, algA11Char2_α₃, algA11Char2_α₄,
      algA11Char2_β₁, algA11Char2_β₂, algA11Char2_β₃, algA11Char2_β₄] at hD
    rcases hD with ⟨_, e1, _, e3, _, _, _, _⟩
    have hb : D 0 1 = 0 := by lc2 e3
    have hd : D 1 1 = 0 := by linear_combination e1
    refine ⟨D 0 0, D 1 0, ?_⟩
    conv_lhs => rw [eq_mat2Mk D]
    rw [mat2Mk_inj]
    exact ⟨rfl, hb, rfl, hd⟩
  · rintro ⟨a, c, rfl⟩
    rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA11Char2_α₁, algA11Char2_α₂, algA11Char2_α₃, algA11Char2_α₄,
      algA11Char2_β₁, algA11Char2_β₂, algA11Char2_β₃, algA11Char2_β₄]
    exact ⟨by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2, by ring2⟩

end CharTwoAutDer

/-! ### 12. Erratum 4 and $A_{2,2}$ domain boundary counterexamples over $\mathbb{F}_2$ -/

section Erratum4

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Erratum 4 counterexample (Theorem 3.2, lines 1203–1210): over `ZMod 2`, `b = 1` satisfies
the unguarded $A_{8,2}(0)$ formula `mat2Mk (1 + b) b 0 1`, yet `mat2Mk 0 1 0 1` has determinant
`0` and therefore does not belong to `autMatrices (algA8Char2 (0 : ZMod 2))`. -/
theorem erratum4_algA8Char2_zero_zmod2 :
    mat2Mk (1 + (1 : ZMod 2)) 1 0 1 ∈
        {g : Matrix (Fin 2) (Fin 2) (ZMod 2) | ∃ b : ZMod 2, g = mat2Mk (1 + b) b 0 1} ∧
      mat2Mk (1 + (1 : ZMod 2)) 1 0 1 ∉ autMatrices (algA8Char2 (0 : ZMod 2)) := by
  refine ⟨⟨1, rfl⟩, fun h ↦ ?_⟩
  have hdet := ((mem_autMatrices_iff (algA8Char2 (0 : ZMod 2)) _).mp h).1
  rw [det_mat2Mk] at hdet
  exact hdet (by decide)

/-- Witness over `ZMod 2` explaining why `derMatrices_algA2Char2_of_ne` requires the Theorem 2.6
canonical domain constraint $\alpha_4 \neq 0 \lor (\alpha_4 = 0 \land \beta_2 = 1)$: at
$\alpha_4 = 0, \beta_2 = 0$ we have $\alpha_4 \neq 0 \lor \beta_2 \neq 1$, yet
`mat2Mk 0 0 1 1 ≠ 0` belongs to `derMatrices (algA2Char2 0 0 0)`. -/
theorem algA2Char2_zero_zero_der_ne_singleton_zero_zmod2 :
    ((0 : ZMod 2) ≠ 0 ∨ (0 : ZMod 2) ≠ 1) ∧
      mat2Mk (0 : ZMod 2) 0 1 1 ∈ derMatrices (algA2Char2 (0 : ZMod 2) 0 0) ∧
      mat2Mk (0 : ZMod 2) 0 1 1 ≠ 0 := by
  refine ⟨Or.inr (by decide), ?_, fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) ?_⟩
  · rw [mem_derMatrices_mat2Mk_iff]
    simp only [algA2Char2_α₁, algA2Char2_α₂, algA2Char2_α₃, algA2Char2_α₄,
      algA2Char2_β₁, algA2Char2_β₂, algA2Char2_β₃, algA2Char2_β₄]
    decide
  · simpa using congrFun (congrFun h 1) 0

/-- Erratum 5 counterexample (Theorem 3.2, lines 1249–1264): over `ZMod 2` at `β₁ = 1`, no
`d : ZMod 2` satisfies `1 = d + d ^ 2`, yet `autMatrices (algA10Char2 (1 : ZMod 2))` equals the
two-element set `{1, mat2Mk 1 0 1 1}`. -/
theorem erratum5_algA10Char2_one_zmod2 :
    (¬ ∃ d : ZMod 2, (1 : ZMod 2) = d + d ^ 2) ∧
      autMatrices (algA10Char2 (1 : ZMod 2)) = {1, mat2Mk 1 0 1 1} := by
  have hno : ¬ ∃ d : ZMod 2, (1 : ZMod 2) = d + d ^ 2 := by decide
  refine ⟨hno, ?_⟩
  rw [autMatrices_algA10Char2 (by decide : (2 : ZMod 2) = 0) 1]
  ext g
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    or_iff_left_iff_imp]
  rintro ⟨d, hd, _⟩
  exact False.elim (hno ⟨d, hd⟩)

end Erratum4

end Papers.arxiv_2409_08814
