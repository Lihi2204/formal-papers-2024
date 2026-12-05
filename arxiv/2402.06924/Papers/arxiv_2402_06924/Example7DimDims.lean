module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06924.Degenerations
public import Papers.arxiv_2402_06924.Example7DimBasic
public import Papers.arxiv_2402_06924.Example7DimMaster
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# 7-Dimensional Nilpotent Lie Algebras $\mathfrak{g}_I(\alpha)$ and $\mathfrak{g}_G$: Dimensions

This module completes the formalization of Example 3.1 (`main.tex:570-653`) of Edison Alberto
Fernández-Culma, *Extended derivations of algebras* (`arXiv:2402.06924`):

* **Specializations for $\mathfrak{g}_I(\alpha)$ ($\alpha \neq 0$)**: Exact dimensions for
  $\mathcal{D}(1, 1, 1)$, $\mathcal{D}(0, 1, 1)$, $\mathcal{T}(0)$, $\mathcal{T}(\frac{1}{2})$,
  $\mathcal{T}(\beta)$ ($\dim = 17$ on roots of $2\alpha\beta^2 + (-5\alpha + 1)\beta + 2\alpha =
  0$), $\mathcal{T}(t)$ ($\dim = 16$ otherwise), and the three parameter regimes $\alpha = 1$,
  $\alpha = \frac{1}{10}$, and $\alpha \neq 0, 1, \frac{1}{10}$ (`main.tex:589-623`).
* **Specializations for $\mathfrak{g}_G = \mathfrak{g}_I(0)$**: Exact dimensions for
  $\mathcal{T}(0)$ ($19$), $\mathcal{T}(t)$ ($16$ for $t \neq 0$), $\mathcal{D}(1, 1, 1)$ ($11$),
  $\mathcal{D}(0, 1, 1)$ ($11$), $\mathcal{D}(2, 1, 1)$ ($9$), and $\mathcal{D}(1 - 2t, 1, 1)$
  ($8$ otherwise) (`main.tex:638-647`).
* **Non-degeneration (`main.tex:649-653`)**: Proof via Proposition 3.1 (`DegeneratesTo`) that over
  $\mathbb{C}$, $\mathfrak{g}_I(\alpha)$ with $\alpha \neq 0$ cannot degenerate to $\mathfrak{g}_G$,
  both via $\mathcal{T}(\beta)$ and via $(1 - 2\beta, 1, 1)$-derivations.
-/

public section

namespace Papers.arxiv_2402_06924

section Example3_1Computations

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
private theorem poly_one_sub_two_eq (α t : K) :
    α * (1 - 2 * t) ^ 2 + 3 * α * (1 - 2 * t) - (1 - 2 * t) + 1 =
      2 * (2 * α * t ^ 2 + (-5 * α + 1) * t + 2 * α) := by ring

/-- For every $\alpha \neq 0$, $\dim \mathcal{D}(1, 1, 1)(\mathfrak{g}_I(\alpha)) = 10$
(`main.tex:591`). -/
theorem finrank_D_one_one_one_gI {α : K} (hα : α ≠ 0) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 1 1 1) = 10 := by
  rw [finrank_D_s_one_one_gI]; simp [hα]

/-- For every $\alpha \neq 0$, $\dim \mathcal{T}(0)(\mathfrak{g}_I(\alpha)) = 18$
(`main.tex:591`). -/
theorem finrank_tDerivation_zero_gI {α : K} (hα : α ≠ 0) :
    Module.finrank K (tDerivationSubmodule (gI α) 0) = 18 := by
  have h1 : (0 : K) ≠ (2 : K)⁻¹ := fun h ↦ inv_ne_zero two_ne_zero h.symm
  have h2 : (0 : K) ≠ -(2 : K)⁻¹ := fun h ↦ neg_ne_zero.mpr (inv_ne_zero two_ne_zero) h.symm
  have hs : (1 - 2 * (0 : K) : K) = 1 := by ring
  rw [finrank_tDerivation_eq_add_eight α 0 h1 h2, hs, finrank_D_one_one_one_gI hα]

/-- For every $\alpha \neq 0$, $\dim \mathcal{D}(0, 1, 1)(\mathfrak{g}_I(\alpha)) = 10$
(`main.tex:592`). -/
theorem finrank_D_zero_one_one_gI {α : K} (hα : α ≠ 0) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 0 1 1) = 10 := by
  rw [finrank_D_s_one_one_gI]; simp [hα]

/-- For every $\alpha \neq 0$ and root $\beta \in K$ of
$2\alpha\beta^2 + (-5\alpha + 1)\beta + 2\alpha = 0$,
$\dim \mathcal{T}(\beta)(\mathfrak{g}_I(\alpha)) = 17$ (`main.tex:593`). -/
theorem finrank_tDerivation_root_gI {α β : K} (hα : α ≠ 0)
    (hβ : 2 * α * β ^ 2 + (-5 * α + 1) * β + 2 * α = 0) :
    Module.finrank K (tDerivationSubmodule (gI α) β) = 17 := by
  have hp : α * (1 - 2 * β) ^ 2 + 3 * α * (1 - 2 * β) - (1 - 2 * β) + 1 = 0 := by
    rw [poly_one_sub_two_eq, hβ, mul_zero]
  have hβ1 : β ≠ (2 : K)⁻¹ := fun h ↦ by
    have h1 : (1 - 2 * β : K) = 0 := by rw [h]; field_simp [two_ne_zero]; ring
    rw [h1] at hp; norm_num at hp
  by_cases hβ2 : β = -(2 : K)⁻¹
  · subst hβ2
    have hs2 : (1 - 2 * (-(2 : K)⁻¹) : K) = 2 := by field_simp [two_ne_zero]; ring
    have hd2 : Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 2 1 1) = 10 := by
      rw [finrank_D_s_one_one_gI]
      have hp2 : α * (2 : K) ^ 2 + 3 * α * 2 - 2 + 1 = 0 := hs2 ▸ hp
      simp [hα, hp2]
    rw [finrank_tDerivation_neg_half, hd2]
  · rw [finrank_tDerivation_eq_add_eight α β hβ1 hβ2, finrank_D_s_one_one_gI]
    have hs2 : 1 - 2 * β ≠ 2 := fun h ↦ hβ2 (by field_simp [two_ne_zero]; linear_combination -h)
    have h012 : ¬ (1 - 2 * β = 0 ∨ 1 - 2 * β = 1 ∨ 1 - 2 * β = 2) := by
      rintro (h | h | h)
      · exact hβ1 (by field_simp [two_ne_zero]; linear_combination -h)
      · exact hα (by
          have hb0 : β = 0 := by linear_combination -h / 2
          have ha0 : 2 * α = 0 := by simpa [hb0] using hβ
          exact (mul_eq_zero.mp ha0).resolve_left two_ne_zero)
      · exact hs2 h
    rw [ite_nat_of_false h012]
    simp [hp, hα]

/-- For every $\alpha \neq 0$ and $t \neq 0$ with
$2\alpha t^2 + (-5\alpha + 1)t + 2\alpha \neq 0$,
$\dim \mathcal{T}(t)(\mathfrak{g}_I(\alpha)) = 16$ (`main.tex:594`). -/
theorem finrank_tDerivation_generic_gI {α t : K} (hα : α ≠ 0) (ht0 : t ≠ 0)
    (htβ : 2 * α * t ^ 2 + (-5 * α + 1) * t + 2 * α ≠ 0) :
    Module.finrank K (tDerivationSubmodule (gI α) t) = 16 := by
  by_cases ht1 : t = (2 : K)⁻¹
  · subst ht1; exact finrank_tDerivation_half α
  · have hp : α * (1 - 2 * t) ^ 2 + 3 * α * (1 - 2 * t) - (1 - 2 * t) + 1 ≠ 0 := by
      rw [poly_one_sub_two_eq]; exact mul_ne_zero two_ne_zero htβ
    by_cases ht2 : t = -(2 : K)⁻¹
    · subst ht2
      have hs2 : (1 - 2 * (-(2 : K)⁻¹) : K) = 2 := by field_simp [two_ne_zero]; ring
      have hp2 : α * (2 : K) ^ 2 + 3 * α * 2 - 2 + 1 ≠ 0 := hs2 ▸ hp
      rw [finrank_tDerivation_neg_half, finrank_D_s_one_one_gI]
      simp [hα, hp2]
    · rw [finrank_tDerivation_eq_add_eight α t ht1 ht2, finrank_D_s_one_one_gI]
      have hs0 : 1 - 2 * t ≠ 0 := fun h ↦ ht1 (by field_simp [two_ne_zero]; linear_combination -h)
      have hs1 : 1 - 2 * t ≠ 1 := fun h ↦ ht0 (by linear_combination -h / 2)
      have hs2 : 1 - 2 * t ≠ 2 := fun h ↦ ht2 (by field_simp [two_ne_zero]; linear_combination -h)
      simp [hs0, hs1, hs2, hp, hα]

/-- When $\alpha = 1$: $\dim \mathcal{D}(2, 1, 1)(\mathfrak{g}_I(1)) = 9$,
$\dim \mathcal{D}(-1, 1, 1)(\mathfrak{g}_I(1)) = 9$, and for $t \neq 0, \pm\frac{1}{2}, 1$,
$\dim \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_I(1)) = 8$ (`main.tex:598-602`). -/
theorem finrank_D_gI_one :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI (1 : K)) 2 1 1) = 9 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI (1 : K)) (-1) 1 1) = 9 ∧
    ∀ t : K, t ≠ 0 → t ≠ (2 : K)⁻¹ → t ≠ -(2 : K)⁻¹ → t ≠ 1 →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI (1 : K)) (1 - 2 * t) 1 1) = 8 := by
  refine ⟨?_, ?_, fun t ht0 ht1 ht2 htone ↦ ?_⟩
  · rw [finrank_D_s_one_one_gI]
    have hp : (2 : K) ^ 2 + 3 * 2 - 2 + 1 ≠ 0 := by norm_num
    simp [hp]
  · rw [finrank_D_s_one_one_gI]
    have hp : (1 : K) * (-1) ^ 2 + 3 * 1 * (-1) - (-1) + 1 = 0 := by ring
    have h0 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h1 : (-1 : K) ≠ 1 := by
      intro h; have : (2 : K) = 0 := by linear_combination -h
      exact two_ne_zero this
    have h2 : (-1 : K) ≠ 2 := by
      intro h; have : (3 : K) = 0 := by linear_combination -h
      exact (by norm_num : (3 : K) ≠ 0) this
    rw [ite_nat_of_true (Or.inr (Or.inr hp))]
    simp [h0, h1, h2]
  · rw [finrank_D_s_one_one_gI]
    have hs0 : 1 - 2 * t ≠ 0 := fun h ↦ ht1 (by field_simp [two_ne_zero]; linear_combination -h)
    have hs1 : 1 - 2 * t ≠ 1 := fun h ↦ ht0 (by linear_combination -h / 2)
    have hs2 : 1 - 2 * t ≠ 2 := fun h ↦ ht2 (by field_simp [two_ne_zero]; linear_combination -h)
    have hp : (1 - 2 * t) ^ 2 + 3 * (1 - 2 * t) - (1 - 2 * t) + 1 ≠ 0 := by
      have heq : (1 - 2 * t) ^ 2 + 3 * (1 - 2 * t) - (1 - 2 * t) + 1 = 4 * (t - 1) ^ 2 := by ring
      rw [heq]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (sub_ne_zero.mpr htone))
    simp [hs0, hs1, hs2, hp]

/-- When $\alpha = \frac{1}{10}$: $\dim \mathcal{D}(2, 1, 1)(\mathfrak{g}_I(\frac{1}{10})) = 10$,
$\dim \mathcal{D}(5, 1, 1)(\mathfrak{g}_I(\frac{1}{10})) = 9$, and for
$t \neq 0, \pm\frac{1}{2}, -2$,
$\dim \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_I(\frac{1}{10})) = 8$ (`main.tex:604-611`). -/
theorem finrank_D_gI_one_tenth :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI ((10 : K)⁻¹)) 2 1 1) = 10 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI ((10 : K)⁻¹)) 5 1 1) = 9 ∧
    ∀ t : K, t ≠ 0 → t ≠ (2 : K)⁻¹ → t ≠ -(2 : K)⁻¹ → t ≠ -2 →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI ((10 : K)⁻¹)) (1 - 2 * t) 1 1) =
        8 := by
  have h10 : (10 : K) ≠ 0 := by norm_num
  have ha0 : (10 : K)⁻¹ ≠ 0 := inv_ne_zero h10
  refine ⟨?_, ?_, fun t ht0 ht1 ht2 htm2 ↦ ?_⟩
  · rw [finrank_D_s_one_one_gI]
    have hp : (10 : K)⁻¹ * 2 ^ 2 + 3 * (10 : K)⁻¹ * 2 - 2 + 1 = 0 := by field_simp [h10]; ring
    simp [ha0, hp]
  · rw [finrank_D_s_one_one_gI]
    have hp : (10 : K)⁻¹ * 5 ^ 2 + 3 * (10 : K)⁻¹ * 5 - 5 + 1 = 0 := by field_simp [h10]; ring
    have h50 : (5 : K) ≠ 0 := by norm_num
    have h51 : (5 : K) ≠ 1 := by
      intro h; have : (4 : K) = 0 := by linear_combination h
      exact (by norm_num : (4 : K) ≠ 0) this
    simp [ha0, h50, h51, hp]
  · rw [finrank_D_s_one_one_gI]
    have hs0 : 1 - 2 * t ≠ 0 := fun h ↦ ht1 (by field_simp [two_ne_zero]; linear_combination -h)
    have hs1 : 1 - 2 * t ≠ 1 := fun h ↦ ht0 (by linear_combination -h / 2)
    have hs2 : 1 - 2 * t ≠ 2 := fun h ↦ ht2 (by field_simp [two_ne_zero]; linear_combination -h)
    have hp : (10 : K)⁻¹ * (1 - 2 * t) ^ 2 + 3 * (10 : K)⁻¹ * (1 - 2 * t) - (1 - 2 * t) + 1 ≠
        0 := by
      have heq : (10 : K)⁻¹ * (1 - 2 * t) ^ 2 + 3 * (10 : K)⁻¹ * (1 - 2 * t) - (1 - 2 * t) + 1 =
          (5 : K)⁻¹ * (2 * t + 1) * (t + 2) := by field_simp [h10]; ring
      rw [heq]
      refine mul_ne_zero (mul_ne_zero (inv_ne_zero (by norm_num)) ?_) ?_
      · intro h; exact ht2 (by field_simp [two_ne_zero]; linear_combination h)
      · intro h; exact htm2 (eq_neg_of_add_eq_zero_left h)
    simp [ha0, hs0, hs1, hs2, hp]

/-- When $\alpha \neq 0, 1, \frac{1}{10}$:
$\dim \mathcal{D}(2, 1, 1)(\mathfrak{g}_I(\alpha)) = 9$,
$\dim \mathcal{D}(1 - 2\beta, 1, 1)(\mathfrak{g}_I(\alpha)) = 9$ for every root $\beta$ of
$2\alpha\beta^2 + (-5\alpha + 1)\beta + 2\alpha = 0$, and
$\dim \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_I(\alpha)) = 8$ whenever
$t \neq 0, \pm\frac{1}{2}$ and $2\alpha t^2 + (-5\alpha + 1)t + 2\alpha \neq 0$
(`main.tex:613-623`). -/
theorem finrank_D_gI_generic {α : K} (ha0 : α ≠ 0) (ha10 : α ≠ (10 : K)⁻¹) :
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) 2 1 1) = 9 ∧
    (∀ β : K, 2 * α * β ^ 2 + (-5 * α + 1) * β + 2 * α = 0 →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) (1 - 2 * β) 1 1) = 9) ∧
    (∀ t : K, t ≠ 0 → t ≠ (2 : K)⁻¹ → t ≠ -(2 : K)⁻¹ →
      2 * α * t ^ 2 + (-5 * α + 1) * t + 2 * α ≠ 0 →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gI α) (1 - 2 * t) 1 1) = 8) := by
  have h10 : (10 : K) ≠ 0 := by norm_num
  refine ⟨?_, fun β hβ ↦ ?_, fun t ht0 ht1 ht2 htβ ↦ ?_⟩
  · rw [finrank_D_s_one_one_gI]
    have hp : α * (2 : K) ^ 2 + 3 * α * 2 - 2 + 1 ≠ 0 := fun h ↦ ha10 <| by
      have : 10 * α = 1 := by linear_combination h
      field_simp [h10]; linear_combination this
    simp [ha0, hp]
  · rw [finrank_D_s_one_one_gI]
    have hp : α * (1 - 2 * β) ^ 2 + 3 * α * (1 - 2 * β) - (1 - 2 * β) + 1 = 0 := by
      rw [poly_one_sub_two_eq, hβ, mul_zero]
    have hs0 : 1 - 2 * β ≠ 0 := fun h ↦ by
      have : (1 : K) = 0 := by linear_combination hp - (α * (1 - 2 * β) + 3 * α - 1) * h
      exact one_ne_zero this
    have hs1 : 1 - 2 * β ≠ 1 := fun h ↦ ha0 <| by
      have hb0 : β = 0 := by linear_combination -h / 2
      have : 2 * α = 0 := by simpa [hb0] using hβ
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have hs2 : 1 - 2 * β ≠ 2 := fun h ↦ ha10 <| by
      have h10a : 10 * α - 1 = 0 := by
        linear_combination hp - (α * (1 - 2 * β + 2) + 3 * α - 1) * h
      field_simp [h10]; linear_combination h10a
    simp [ha0, hs0, hs1, hs2, hp]
  · rw [finrank_D_s_one_one_gI]
    have hs0 : 1 - 2 * t ≠ 0 := fun h ↦ ht1 (by field_simp [two_ne_zero]; linear_combination -h)
    have hs1 : 1 - 2 * t ≠ 1 := fun h ↦ ht0 (by linear_combination -h / 2)
    have hs2 : 1 - 2 * t ≠ 2 := fun h ↦ ht2 (by field_simp [two_ne_zero]; linear_combination -h)
    have hp : α * (1 - 2 * t) ^ 2 + 3 * α * (1 - 2 * t) - (1 - 2 * t) + 1 ≠ 0 := by
      rw [poly_one_sub_two_eq]; exact mul_ne_zero two_ne_zero htβ
    simp [ha0, hs0, hs1, hs2, hp]

/-- Dimensions of all extended derivation spaces of $\mathfrak{g}_G = \mathfrak{g}_I(0)$
(`main.tex:638-647`):
* $\dim \mathrm{QC}(\mathfrak{g}_G) = 8$,
* $\dim \mathcal{D}(0, 1, 0)(\mathfrak{g}_G) = 7$, $\dim \mathcal{D}(1, 1, 0)(\mathfrak{g}_G) = 3$,
  and $\dim \mathcal{D}(t, 1, 0)(\mathfrak{g}_G) = 2$ for $t \neq 0, 1$,
* $\dim \mathcal{T}(0)(\mathfrak{g}_G) = 19$ and $\dim \mathcal{T}(t)(\mathfrak{g}_G) = 16$ for
  $t \neq 0$,
* $\dim \mathcal{D}(1, 1, 1)(\mathfrak{g}_G) = 11$, $\dim \mathcal{D}(0, 1, 1)(\mathfrak{g}_G) =
  11$, $\dim \mathcal{D}(2, 1, 1)(\mathfrak{g}_G) = 9$, and
  $\dim \mathcal{D}(1 - 2t, 1, 1)(\mathfrak{g}_G) = 8$ for $t \neq 0, \pm\frac{1}{2}$. -/
theorem finrank_gG_summary :
    Module.finrank K (quasiCentroidSubmodule (gG (K := K))) = 8 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 0 1 0) = 7 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 1 1 0) = 3 ∧
    (∀ t : K, t ≠ 0 → t ≠ 1 →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) t 1 0) = 2) ∧
    Module.finrank K (tDerivationSubmodule (gG (K := K)) 0) = 19 ∧
    (∀ t : K, t ≠ 0 → Module.finrank K (tDerivationSubmodule (gG (K := K)) t) = 16) ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 1 1 1) = 11 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 0 1 1) = 11 ∧
    Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 2 1 1) = 9 ∧
    (∀ t : K, t ≠ 0 → t ≠ (2 : K)⁻¹ → t ≠ -(2 : K)⁻¹ →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) (1 - 2 * t) 1 1) = 8) := by
  have h111 : Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 1 1 1) = 11 := by
    rw [gG_def, finrank_D_s_one_one_gI]; simp
  have h011 : Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 0 1 1) = 11 := by
    rw [gG_def, finrank_D_s_one_one_gI]; simp
  have h211 : Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) 2 1 1) = 9 := by
    rw [gG_def, finrank_D_s_one_one_gI]; norm_num
  have hgen : ∀ t : K, t ≠ 0 → t ≠ (2 : K)⁻¹ → t ≠ -(2 : K)⁻¹ →
      Module.finrank K (alphaBetaGammaDerivationSubmodule (gG (K := K)) (1 - 2 * t) 1 1) = 8 := by
    intro t ht0 ht1 ht2
    rw [gG_def, finrank_D_s_one_one_gI]
    have hs0 : 1 - 2 * t ≠ 0 := fun h ↦ ht1 (by field_simp [two_ne_zero]; linear_combination -h)
    have hs1 : 1 - 2 * t ≠ 1 := fun h ↦ ht0 (by linear_combination -h / 2)
    have hs2 : 1 - 2 * t ≠ 2 := fun h ↦ ht2 (by field_simp [two_ne_zero]; linear_combination -h)
    have hp : (0 : K) * (1 - 2 * t) ^ 2 + 3 * 0 * (1 - 2 * t) - (1 - 2 * t) + 1 ≠ 0 := fun h ↦
      ht0 (by linear_combination h / 2)
    rw [ite_nat_of_false (by tauto), ite_nat_of_false (by tauto),
      ite_nat_of_false (by tauto)]
  refine ⟨?_, ?_, ?_, fun t ht0 ht1 ↦ ?_, ?_, fun t ht0 ↦ ?_, h111, h011, h211, hgen⟩
  · rw [gG_def]; exact finrank_quasiCentroid_gI (0 : K)
  · rw [gG_def]; exact finrank_D_zero_one_zero_gI (0 : K)
  · rw [gG_def]; exact finrank_D_one_one_zero_gI (0 : K)
  · rw [gG_def]; exact finrank_D_t_one_zero_gI (0 : K) t ht0 ht1
  · have h1 : (0 : K) ≠ (2 : K)⁻¹ := fun h ↦ inv_ne_zero two_ne_zero h.symm
    have h2 : (0 : K) ≠ -(2 : K)⁻¹ := fun h ↦ neg_ne_zero.mpr (inv_ne_zero two_ne_zero) h.symm
    have hs : (1 - 2 * (0 : K) : K) = 1 := by ring
    rw [gG_def, finrank_tDerivation_eq_add_eight (0 : K) 0 h1 h2, hs, ← gG_def, h111]
  · by_cases ht1 : t = (2 : K)⁻¹
    · subst ht1; rw [gG_def]; exact finrank_tDerivation_half (0 : K)
    · by_cases ht2 : t = -(2 : K)⁻¹
      · subst ht2; rw [gG_def, finrank_tDerivation_neg_half, ← gG_def, h211]
      · rw [gG_def, finrank_tDerivation_eq_add_eight (0 : K) t ht1 ht2, ← gG_def,
          hgen t ht0 ht1 ht2]

end Example3_1Computations

section NonDegeneration

private theorem exists_beta_root_complex {α : ℂ} (hα : α ≠ 0) :
    ∃ β : ℂ, β ≠ 0 ∧ 2 * α * β ^ 2 + (-5 * α + 1) * β + 2 * α = 0 := by
  let p : Polynomial ℂ :=
    Polynomial.C (2 * α) * Polynomial.X ^ 2 +
    Polynomial.C (-5 * α + 1) * Polynomial.X +
    Polynomial.C (2 * α)
  have hp2 : p.coeff 2 = 2 * α := by
    simp only [p, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hdeg : (0 : WithBot ℕ) < p.degree := by
    have h2 : 2 ≤ p.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hp2]; exact mul_ne_zero two_ne_zero hα)
    rw [← Polynomial.natDegree_pos_iff_degree_pos]; omega
  rcases Complex.exists_root hdeg with ⟨β, hβ⟩
  have heq : 2 * α * β ^ 2 + (-5 * α + 1) * β + 2 * α = 0 := by
    simpa [p] using hβ
  have hβ0 : β ≠ 0 := fun h ↦ mul_ne_zero two_ne_zero hα (by simpa [h] using heq)
  exact ⟨β, hβ0, heq⟩

/-- **Non-degeneration in Example 3.1 (`main.tex:649-653`)**: Over $\mathbb{C}$, for every
$\alpha \neq 0$, $\mathfrak{g}_I(\alpha)$ cannot degenerate to $\mathfrak{g}_G = \mathfrak{g}_I(0)$.
Proved via Proposition 3.1 (`DegeneratesTo`) using $\mathcal{T}(\beta)$ where $\beta \neq 0$
satisfies $2\alpha\beta^2 + (-5\alpha + 1)\beta + 2\alpha = 0$. -/
theorem not_degeneratesTo_gI_gG {α : ℂ} (hα : α ≠ 0) :
    ¬ DegeneratesTo (gI α) (gG (K := ℂ)) := by
  intro hdeg
  rcases exists_beta_root_complex hα with ⟨β, hβ0, hβ⟩
  have hle := hdeg.finrank_tDerivation_le β
  rw [finrank_tDerivation_root_gI hα hβ, finrank_gG_summary.2.2.2.2.2.1 β hβ0] at hle
  omega

/-- **Alternative proof of non-degeneration (`main.tex:652-653`)**: Over $\mathbb{C}$, for every
$\alpha \neq 0$, $\mathfrak{g}_I(\alpha)$ cannot degenerate to $\mathfrak{g}_G$ using
$(1 - 2\beta, 1, 1)$-derivations directly. -/
theorem not_degeneratesTo_gI_gG_via_alphaBetaGamma {α : ℂ} (hα : α ≠ 0) :
    ¬ DegeneratesTo (gI α) (gG (K := ℂ)) := by
  intro hdeg
  rcases exists_beta_root_complex hα with ⟨β, hβ0, hβ⟩
  have hle := hdeg.finrank_alphaBetaGamma_le (α₁ := 1 - 2 * β) (α₂ := 1) (α₃ := 1)
    (Or.inr (Or.inl one_ne_zero))
  have hdimI : Module.finrank ℂ (alphaBetaGammaDerivationSubmodule (gI α) (1 - 2 * β) 1 1) =
      if β = -(2 : ℂ)⁻¹ then 10 else 9 := by
    by_cases hα10 : α = (10 : ℂ)⁻¹
    · subst hα10
      have h10 : (10 : ℂ) ≠ 0 := by norm_num
      have hfac : (2 * (10 : ℂ)⁻¹ * β ^ 2 + (-5 * (10 : ℂ)⁻¹ + 1) * β + 2 * (10 : ℂ)⁻¹) =
          (10 : ℂ)⁻¹ * (2 * β + 1) * (β + 2) := by
        field_simp [h10]; ring
      rw [hfac] at hβ
      rcases mul_eq_zero.mp hβ with h2b | hb2
      · have hb : β = -(2 : ℂ)⁻¹ := by
          have h2b' : 2 * β + 1 = 0 :=
            (mul_eq_zero.mp h2b).resolve_left (inv_ne_zero h10)
          linear_combination h2b' / 2
        have hs : (1 - 2 * β : ℂ) = 2 := by rw [hb]; ring
        rw [ite_nat_of_true hb, hs, finrank_D_gI_one_tenth.1]
      · have hb : β = -2 := eq_neg_of_add_eq_zero_left hb2
        have hne : β ≠ -(2 : ℂ)⁻¹ := by rw [hb]; norm_num
        have hs : (1 - 2 * β : ℂ) = 5 := by rw [hb]; ring
        rw [ite_nat_of_false hne, hs, finrank_D_gI_one_tenth.2.1]
    · have hne : β ≠ -(2 : ℂ)⁻¹ := fun hb ↦ by
        rw [hb] at hβ
        exact hα10 (by linear_combination hβ / 5)
      rw [ite_nat_of_false hne, (finrank_D_gI_generic hα hα10).2.1 β hβ]
  have hdimG :
      Module.finrank ℂ (alphaBetaGammaDerivationSubmodule (gG (K := ℂ)) (1 - 2 * β) 1 1) =
        if β = -(2 : ℂ)⁻¹ then 9 else 8 := by
    by_cases hb : β = -(2 : ℂ)⁻¹
    · have hs : (1 - 2 * β : ℂ) = 2 := by rw [hb]; ring
      rw [ite_nat_of_true hb, hs, finrank_gG_summary.2.2.2.2.2.2.2.2.1]
    · have hb1 : β ≠ (2 : ℂ)⁻¹ := fun h ↦ by
        have hp : α * (1 - 2 * β) ^ 2 + 3 * α * (1 - 2 * β) - (1 - 2 * β) + 1 = 0 := by
          rw [poly_one_sub_two_eq, hβ, mul_zero]
        have hs0 : (1 - 2 * β : ℂ) = 0 := by rw [h]; ring
        rw [hs0] at hp; norm_num at hp
      rw [ite_nat_of_false hb, finrank_gG_summary.2.2.2.2.2.2.2.2.2 β hβ0 hb1 hb]
  rw [hdimI, hdimG] at hle
  split_ifs at hle <;> omega

end NonDegeneration

end Papers.arxiv_2402_06924

end
