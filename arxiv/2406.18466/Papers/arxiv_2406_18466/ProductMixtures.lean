module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nicholas Day, J. Robert Johnson,
   "Equilibria in a Hypercube Spatial Voting Model", arXiv:2406.18466,
   https://arxiv.org/abs/2406.18466. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2406_18466.SubcubeRestriction

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2406_18466.EquilibriumBounds
import TauCeti.InformationTheory.Hamming

/-!
# Mixtures of Two Product Measures: Dichotomy and Asymptotic Threshold

This module formalizes the mixed-product-measure theory of Section 5 of A. Nicholas Day and
J. Robert Johnson, *Equilibria in a Hypercube Spatial Voting Model* (`arXiv:2406.18466v1`):

- **Mixture of two homogeneous product distributions and binomial upper-tail weights**:
  `mixProdDist`, `isProbDist_mixProdDist`, `marginalZeroWeight_mixProdDist`,
  `binomTailHalf`, `mixProdPayoffSeq`, `binomTailHalf_eq_cubePayoff₁`,
  `cubePayoff₁_homProductDist_zero`, `cubePayoff₁_mixProdDist_zero`.
- **Recurrence, symmetry, strict monotonicity, and asymptotics of $x_d(p)$**:
  `binomTailHalf_two_mul_add_two`, `binomTailHalf_two_mul_add_one_sub`, `binomTailHalf_symm`,
  `hasDerivAt_binomTailHalf_odd`, `strictMonoOn_binomTailHalf_prob`,
  `tendsto_binomTailHalf_one`, `tendsto_binomTailHalf_zero`, `tendsto_mixProdPayoffSeq`.
- **Best-response dichotomy, asymptotic threshold, and parameter examples**:
  `mix_prod_dichotomy`, `mix_prod_dichotomy_of_marginalZeroWeight`,
  `mix_prod_asymptotic_bestResponse_iff`, `mix_prod_asymptotic_iff`,
  `mix_prod_dichotomy_minority`, `mix_prod_asymptotic_minority_iff`,
  `example_mixProd_two_thirds`, `example_mixProd_literal_source_parameters`,
  `example_mixProd_near_three_quarters`, `exists_mixProd_near_three_quarters_no_equilibrium`.

## Source correspondence

- **Section 5, Theorem 6 (`\label{mix-prod}`, lines 378–401 and 424–471)**:
  `mixProdDist` through `exists_mixProd_near_three_quarters_no_equilibrium`.

## Formalization Notes

- **Near-$3/4$ mixed product parameter choice (`main.tex` line 400)**: the paper writes that
  $\alpha = \frac{1}{2} + \epsilon$, $p_1 = \frac{1}{2} - \epsilon$, $p_2 = \frac{1}{2} + \epsilon$
  with large $d$ yields an example with no equilibrium whose marginal zero weight
  $w_i^0 = (1 - \alpha)(1 - p_1) + \alpha(1 - p_2)$ approaches $\frac{3}{4}$. For all
  $0 < \epsilon < \frac{1}{2}$, those values instead satisfy
  $w_i^0 = \frac{1}{2} - 2\epsilon^2 < \frac{1}{2}$ and $(\mathbf{1}, \mathbf{1})$ is an
  equilibrium for every $d$ (`example_mixProd_literal_source_parameters`). Replacing
  $p_1 = \frac{1}{2} - \epsilon$ by $p_1 = \epsilon$ ($0 < \epsilon < \frac{1}{6}$) gives
  $w_i^0 = \frac{3}{4} - \frac{3}{2}\epsilon > \frac{1}{2}$ approaching $\frac{3}{4}$ with no
  equilibrium for all sufficiently large $d$ (`example_mixProd_near_three_quarters`,
  `exists_mixProd_near_three_quarters_no_equilibrium`).
- **Even-$d$ difference display (`main.tex` line 459)**: writes $t$ in place of $d$.
-/

@[expose] public section

namespace Papers.arxiv_2406_18466

open scoped BigOperators

section MixOfProductMeasures

private lemma finTwo_cases (a : Fin 2) : a = 0 ∨ a = 1 := by omega
private lemma hammingNorm_le_dim {d : ℕ} (X : Fin d → Fin 2) : hammingNorm X ≤ d := by
  simpa [Fintype.card_fin] using hammingNorm_le_card_fintype (x := X)

/-- Mixture of two homogeneous product distributions `(1 - α) * μ_{p₁} + α * μ_{p₂}` on $Q_d$. -/
noncomputable def mixProdDist (d : ℕ) (α p₁ p₂ : ℝ) (X : Fin d → Fin 2) : ℝ :=
  (1 - α) * homProductDist d p₁ X + α * homProductDist d p₂ X

/-- Definitional expansion of `mixProdDist`. -/
theorem mixProdDist_def (d : ℕ) (α p₁ p₂ : ℝ) : mixProdDist d α p₁ p₂ =
    fun X ↦ (1 - α) * homProductDist d p₁ X + α * homProductDist d p₂ X := rfl

/-- Evaluation of `mixProdDist`. -/
@[simp, grind =] theorem mixProdDist_apply (d : ℕ) (α p₁ p₂ : ℝ) (X : Fin d → Fin 2) :
    mixProdDist d α p₁ p₂ X = (1 - α) * homProductDist d p₁ X + α * homProductDist d p₂ X := rfl

/-- `mixProdDist d α p₁ p₂` is a probability distribution when `α, p₁, p₂ ∈ Set.Icc 0 1`. -/
theorem isProbDist_mixProdDist (d : ℕ) {α p₁ p₂ : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) :
    ProbabilityTheory.IsProbDist (mixProdDist d α p₁ p₂) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun X ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (homProductDist_nonneg hp₁ X))
    (mul_nonneg hα.1 (homProductDist_nonneg hp₂ X)), ?_⟩
  simp only [mixProdDist_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_homProductDist, mul_one]; ring

/-- The $i$-th marginal zero weight of `mixProdDist d α p₁ p₂`. -/
theorem marginalZeroWeight_mixProdDist {d : ℕ} (α p₁ p₂ : ℝ) (i : Fin d) :
    marginalZeroWeight (mixProdDist d α p₁ p₂) i = (1 - α) * (1 - p₁) + α * (1 - p₂) := by
  simp only [marginalZeroWeight_def, mixProdDist_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← marginalZeroWeight_def, ← marginalZeroWeight_def,
    marginalZeroWeight_homProductDist, marginalZeroWeight_homProductDist]

/-- Payoff linearity for `mixProdDist`. -/
theorem cubePayoff₁_mixProdDist (d : ℕ) (α p₁ p₂ : ℝ) (A B : Fin d → Fin 2) :
    cubePayoff₁ (mixProdDist d α p₁ p₂) A B =
      (1 - α) * cubePayoff₁ (homProductDist d p₁) A B +
        α * cubePayoff₁ (homProductDist d p₂) A B := by
  simp only [cubePayoff₁_def, mixProdDist_apply, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Complementing coordinates in `mixProdDist` replaces `(α, p₁, p₂)` by
`(1 - α, 1 - p₂, 1 - p₁)`. -/
theorem mixProdDist_comp_cubeCompl (d : ℕ) (α p₁ p₂ : ℝ) :
    mixProdDist d α p₁ p₂ ∘ cubeCompl = mixProdDist d (1 - α) (1 - p₂) (1 - p₁) := by
  ext X; simp only [Function.comp_apply, mixProdDist_apply]
  have h1 := congrFun (homProductDist_comp_cubeCompl d p₁) X
  have h2 := congrFun (homProductDist_comp_cubeCompl d p₂) X
  simp only [Function.comp_apply] at h1 h2; rw [h1, h2]; ring

/-- Upper-half binomial tail weight $x_d(p)$ matching
`cubePayoff₁ (homProductDist d p) (cubeOne d) 0`. -/
noncomputable def binomTailHalf (d : ℕ) (p : ℝ) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ d < 2 * (i : ℕ)),
    (d.choose i : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (d - i)) +
    (1 / 2 : ℝ) *
      (if Even d then (d.choose (d / 2) : ℝ) * p ^ (d / 2) * (1 - p) ^ (d - d / 2) else 0)

/-- Definitional expansion of `binomTailHalf`. -/
theorem binomTailHalf_def (d : ℕ) (p : ℝ) :
    binomTailHalf d p = (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ d < 2 * (i : ℕ)),
        (d.choose i : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (d - i)) + (1 / 2 : ℝ) *
        (if Even d then (d.choose (d / 2) : ℝ) * p ^ (d / 2) * (1 - p) ^ (d - d / 2) else 0) :=
  rfl

/-- Sequence $a_d = (1 - \alpha) x_d(p_1) + \alpha x_d(p_2)$ giving the payoff against `0` of
any vertex of Hamming weight $d$. -/
noncomputable def mixProdPayoffSeq (d : ℕ) (α p₁ p₂ : ℝ) : ℝ :=
  (1 - α) * binomTailHalf d p₁ + α * binomTailHalf d p₂

/-- Definitional expansion of `mixProdPayoffSeq`. -/
theorem mixProdPayoffSeq_def (d : ℕ) (α p₁ p₂ : ℝ) :
    mixProdPayoffSeq d α p₁ p₂ = (1 - α) * binomTailHalf d p₁ + α * binomTailHalf d p₂ := rfl

private lemma mem_cubeVoronoiCell_cubeOne_zero {d : ℕ} (X : Fin d → Fin 2) :
    X ∈ cubeVoronoiCell (cubeOne d) 0 ↔ d < 2 * hammingNorm X := by
  have := hammingNorm_le_dim X
  simp only [mem_cubeVoronoiCell, ← cubeCompl_zero d, hammingDist_cubeCompl_right,
    hammingDist_zero_right]; omega

private lemma mem_cubeVoronoiTie_cubeOne_zero {d : ℕ} (X : Fin d → Fin 2) :
    X ∈ cubeVoronoiTie (cubeOne d) 0 ↔ 2 * hammingNorm X = d := by
  have := hammingNorm_le_dim X
  simp only [mem_cubeVoronoiTie, ← cubeCompl_zero d, hammingDist_cubeCompl_right,
    hammingDist_zero_right]; omega

private lemma sum_filter_hammingNorm_eq {d k : ℕ} (p : ℝ) :
    (∑ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = k),
      homProductDist d p X) = (d.choose k : ℝ) * p ^ k * (1 - p) ^ (d - k) := by
  have hconst : ∀ X ∈ Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = k),
      homProductDist d p X = p ^ k * (1 - p) ^ (d - k) := fun X hX ↦ by
    rw [homProductDist_apply, (Finset.mem_filter.mp hX).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.powersetCard k : Finset (Finset (Fin d))).card = d.choose k := by
    rw [Finset.card_powersetCard, Finset.card_fin]
  have hcard : (Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = k)).card =
      d.choose k := by
    rw [← hc]
    refine Finset.card_bij (fun X _ ↦ Finset.univ.filter fun i ↦ X i = 1) (fun X hX ↦ ?_)
      (fun X₁ _ X₂ _ hEq ↦ ?_) (fun S hS ↦ ?_)
    · rw [← (Finset.mem_filter.mp hX).2, hammingNorm_eq_card_filter_eq_one]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩
    · ext i; have heq1 : X₁ i = 1 ↔ X₂ i = 1 := by simpa using Finset.ext_iff.mp hEq i
      rcases finTwo_cases (X₁ i) with h1 | h1 <;> rcases finTwo_cases (X₂ i) with h2 | h2 <;>
        simp_all
    · let X : Fin d → Fin 2 := fun i ↦ if i ∈ S then 1 else 0
      have hfilt : (Finset.univ.filter fun i ↦ X i = 1) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]
        split_ifs with h <;> simp [h]
      refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfilt⟩
      rw [hammingNorm_eq_card_filter_eq_one, hfilt, (Finset.mem_powersetCard.mp hS).2]
  rw [hcard]; ring

/-- `binomTailHalf d p` equals `cubePayoff₁ (homProductDist d p) (cubeOne d) 0`. -/
theorem binomTailHalf_eq_cubePayoff₁ (d : ℕ) (p : ℝ) :
    binomTailHalf d p = cubePayoff₁ (homProductDist d p) (cubeOne d) 0 := by
  have hcell : cubeVoronoiCell (cubeOne d) 0 =
      Finset.univ.filter (fun X : Fin d → Fin 2 ↦ d < 2 * hammingNorm X) := by
    ext X
    simp only [mem_cubeVoronoiCell_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  have htie : cubeVoronoiTie (cubeOne d) 0 =
      Finset.univ.filter (fun X : Fin d → Fin 2 ↦ 2 * hammingNorm X = d) := by
    ext X
    simp only [mem_cubeVoronoiTie_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsum_cell : (∑ X ∈ cubeVoronoiCell (cubeOne d) 0, homProductDist d p X) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ d < 2 * (i : ℕ)),
        (d.choose i : ℝ) * p ^ (i : ℕ) * (1 - p) ^ (d - i) := by
    rw [hcell, ← Finset.sum_fiberwise_of_maps_to
      (g := fun X : Fin d → Fin 2 ↦ (⟨hammingNorm X, by have := hammingNorm_le_dim X; omega⟩ :
        Fin (d + 1)))
      (s := Finset.univ.filter (fun X : Fin d → Fin 2 ↦ d < 2 * hammingNorm X))
      (t := Finset.univ.filter (fun i : Fin (d + 1) ↦ d < 2 * (i : ℕ)))
      (fun X hX ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hfilt : (Finset.univ.filter (fun X : Fin d → Fin 2 ↦ d < 2 * hammingNorm X)).filter
        (fun X ↦ (⟨hammingNorm X, by have := hammingNorm_le_dim X; omega⟩ : Fin (d + 1)) = i) =
        Finset.univ.filter (fun X : Fin d → Fin 2 ↦ hammingNorm X = (i : ℕ)) := by
      ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      exact ⟨fun h ↦ h.2, fun hEq ↦ ⟨hEq ▸ (Finset.mem_filter.mp hi).2, hEq⟩⟩
    rw [hfilt, sum_filter_hammingNorm_eq]
  have hsum_tie : (∑ X ∈ cubeVoronoiTie (cubeOne d) 0, homProductDist d p X) =
      if Even d then (d.choose (d / 2) : ℝ) * p ^ (d / 2) * (1 - p) ^ (d - d / 2) else 0 := by
    by_cases hEven : Even d
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hEven h]; obtain ⟨m, rfl⟩ := hEven
      have hfilt : cubeVoronoiTie (cubeOne (m + m)) 0 =
          Finset.univ.filter (fun X : Fin (m + m) → Fin 2 ↦ hammingNorm X = m) := by
        ext X; rw [htie]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfilt, show (m + m) / 2 = m by omega, sum_filter_hammingNorm_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hEven]
      have hfilt : cubeVoronoiTie (cubeOne d) 0 = ∅ := by
        ext X; rw [htie]; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]; exact fun hEq ↦ hEven ⟨hammingNorm X, by omega⟩
      rw [hfilt, Finset.sum_empty]
  rw [binomTailHalf_def, cubePayoff₁_def, hsum_cell, hsum_tie]

private lemma sum_subcubeRestriction_homProductDist_eq {d : ℕ} (p : ℝ) (X : Fin d → Fin 2)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ U ∈ Finset.univ.filter (fun U : diffCoords 0 X → Fin 2 ↦ P (hammingNorm U)),
        subcubeRestriction (homProductDist d p) 0 X U) =
      ∑ U' ∈ Finset.univ.filter (fun U' : Fin (hammingNorm X) → Fin 2 ↦ P (hammingNorm U')),
        homProductDist (hammingNorm X) p U' :=
  Finset.sum_bij (fun U _ ↦ U ∘ diffCoordsZeroEquiv X)
    (fun _ hU ↦ by simpa [Equiv.hammingNorm_comp] using hU)
    (fun _ _ _ _ hEq ↦ funext fun i ↦ by
      have h := congrFun hEq ((diffCoordsZeroEquiv X).symm i)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h)
    (fun U' hU' ↦ ⟨U' ∘ (diffCoordsZeroEquiv X).symm, by simpa [Equiv.hammingNorm_comp] using hU',
      funext fun i ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply]⟩)
    (fun U _ ↦ by
      have h := subcubeRestriction_homProductDist_zero p X (U ∘ diffCoordsZeroEquiv X)
      rwa [show (U ∘ diffCoordsZeroEquiv X) ∘ (diffCoordsZeroEquiv X).symm = U from
        funext fun j ↦ by simp only [Function.comp_apply, Equiv.apply_symm_apply]] at h)

/-- Payoff against `0` of any vertex `X` under `homProductDist d p` equals
`binomTailHalf (hammingNorm X) p`. -/
theorem cubePayoff₁_homProductDist_zero {d : ℕ} (p : ℝ) (X : Fin d → Fin 2) :
    cubePayoff₁ (homProductDist d p) X 0 = binomTailHalf (hammingNorm X) p := by
  rw [cubePayoff₁_eq_zero_subcubeRestriction, binomTailHalf_eq_cubePayoff₁, cubePayoff₁_def,
    sum_subcubeRestriction_homProductDist_eq p X (fun k ↦ hammingNorm X < 2 * k),
    sum_subcubeRestriction_homProductDist_eq p X (fun k ↦ 2 * k = hammingNorm X)]
  congr 1
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext U'
    simp only [mem_cubeVoronoiCell_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  · congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext U'
    simp only [mem_cubeVoronoiTie_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Payoff against `0` of any vertex `X` under `mixProdDist d α p₁ p₂` equals
`mixProdPayoffSeq (hammingNorm X) α p₁ p₂`. -/
theorem cubePayoff₁_mixProdDist_zero {d : ℕ} (α p₁ p₂ : ℝ) (X : Fin d → Fin 2) :
    cubePayoff₁ (mixProdDist d α p₁ p₂) X 0 = mixProdPayoffSeq (hammingNorm X) α p₁ p₂ := by
  rw [cubePayoff₁_mixProdDist, cubePayoff₁_homProductDist_zero, cubePayoff₁_homProductDist_zero,
    mixProdPayoffSeq_def]

/-- `binomTailHalf 0 p = 1 / 2`. -/
@[simp]
theorem binomTailHalf_zero (p : ℝ) : binomTailHalf 0 p = 1 / 2 := by
  simp [binomTailHalf_def]

/-- `binomTailHalf 1 p = p`. -/
@[simp]
theorem binomTailHalf_one (p : ℝ) : binomTailHalf 1 p = p := by
  rw [binomTailHalf_eq_cubePayoff₁, cubePayoff₁_def]
  have hX_cases : ∀ X : Fin 1 → Fin 2, X = 0 ∨ X = cubeOne 1 := fun X ↦
    (finTwo_cases (X 0)).imp (fun h ↦ funext fun i ↦ by fin_cases i; exact h)
      (fun h ↦ funext fun i ↦ by fin_cases i; exact h)
  have h01 : (0 : Fin 1 → Fin 2) ≠ cubeOne 1 := fun h ↦ absurd (congrFun h 0) (by decide)
  have hd01 : hammingDist (0 : Fin 1 → Fin 2) (cubeOne 1) = 1 := by
    rw [hammingDist_zero_left, hammingNorm_cubeOne]
  have hd10 : hammingDist (cubeOne 1) 0 = 1 := by
    rw [hammingDist_zero_right, hammingNorm_cubeOne]
  have hcell : cubeVoronoiCell (cubeOne 1) 0 = {cubeOne 1} := by
    ext X; rw [mem_cubeVoronoiCell, Finset.mem_singleton]
    rcases hX_cases X with rfl | rfl <;> simp [hd01, hd10, h01]
  have htie : cubeVoronoiTie (cubeOne 1) 0 = ∅ := by
    ext X; rw [mem_cubeVoronoiTie]
    rcases hX_cases X with rfl | rfl <;> simp [hd01, hd10]
  rw [hcell, htie, Finset.sum_singleton, Finset.sum_empty, homProductDist_apply,
    hammingNorm_cubeOne]; simp

private noncomputable def layerInd (d k : ℕ) : ℝ :=
  if d < 2 * k then 1 else if 2 * k = d then 1 / 2 else 0

private lemma layerInd_of_lt {d k : ℕ} (h : d < 2 * k) : layerInd d k = 1 := by
  simp [layerInd, h]
private lemma layerInd_of_eq {d k : ℕ} (h : 2 * k = d) : layerInd d k = 1 / 2 := by
  dsimp [layerInd]; split_ifs <;> first | omega | rfl
private lemma layerInd_of_gt {d k : ℕ} (h : 2 * k < d) : layerInd d k = 0 := by
  dsimp [layerInd]; split_ifs <;> first | omega | rfl

private lemma binomTailHalf_eq_sum_layerInd (d : ℕ) (p : ℝ) :
    binomTailHalf d p = ∑ X : Fin d → Fin 2, layerInd d (hammingNorm X) * homProductDist d p X := by
  rw [binomTailHalf_eq_cubePayoff₁, cubePayoff₁_def]
  have hcell : ∑ X ∈ cubeVoronoiCell (cubeOne d) 0, homProductDist d p X =
      ∑ X : Fin d → Fin 2, if d < 2 * hammingNorm X then homProductDist d p X else 0 := by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext X
    simp only [mem_cubeVoronoiCell_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  have htie : (1 / 2 : ℝ) * ∑ X ∈ cubeVoronoiTie (cubeOne d) 0, homProductDist d p X =
      ∑ X : Fin d → Fin 2,
        if 2 * hammingNorm X = d then (1 / 2 : ℝ) * homProductDist d p X else 0 := by
    rw [Finset.mul_sum, ← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl); ext X
    simp only [mem_cubeVoronoiTie_cubeOne_zero, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hcell, htie, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ ↦ ?_; dsimp [layerInd]; split_ifs <;> first | omega | ring

private lemma binomTailHalf_succ_sub (d : ℕ) (p : ℝ) :
    binomTailHalf (d + 1) p - binomTailHalf d p = ∑ Y : Fin d → Fin 2,
      ((1 - p) * layerInd (d + 1) (hammingNorm Y) +
        p * layerInd (d + 1) (hammingNorm Y + 1) - layerInd d (hammingNorm Y)) *
        homProductDist d p Y := by
  rw [binomTailHalf_eq_sum_layerInd (d + 1) p, binomTailHalf_eq_sum_layerInd d p]
  let e := Fin.consEquiv (fun _ : Fin (d + 1) ↦ Fin 2)
  have hsplit : (∑ X : Fin (d + 1) → Fin 2,
      layerInd (d + 1) (hammingNorm X) * homProductDist (d + 1) p X) =
      ∑ Y : Fin d → Fin 2, ((1 - p) * layerInd (d + 1) (hammingNorm Y) +
        p * layerInd (d + 1) (hammingNorm Y + 1)) * homProductDist d p Y := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    let c (b : Fin 2) : Fin (d + 1) → Fin 2 := Fin.cons (α := fun _ ↦ Fin 2) b Y
    have hnorm0 : hammingNorm (c 0) = hammingNorm Y := by
      rw [hammingNorm_eq_card_filter_eq_one, hammingNorm_eq_card_filter_eq_one,
        Fin.univ_succ, Finset.filter_cons]
      have h0 : c 0 0 = 0 := rfl
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (h0.symm.trans h) (by decide),
        Finset.filter_map, Finset.card_map]; simp [c]
    have hnorm1 : hammingNorm (c 1) = hammingNorm Y + 1 := by
      rw [hammingNorm_eq_card_filter_eq_one, hammingNorm_eq_card_filter_eq_one,
        Fin.univ_succ, Finset.filter_cons]
      have h1 : c 1 0 = 1 := rfl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Finset.card_cons,
        Finset.filter_map, Finset.card_map]; simp [c, Nat.add_comm]
    have hdist : ∀ b : Fin 2, homProductDist (d + 1) p (c b) =
        (if b = 1 then p else 1 - p) * homProductDist d p Y := fun b ↦ by
      rw [← productCubeDist_const, ← productCubeDist_const, productCubeDist_apply,
        productCubeDist_apply, Fin.prod_univ_succ]; simp [c]
    change layerInd (d + 1) (hammingNorm (c 0)) * homProductDist (d + 1) p (c 0) +
        layerInd (d + 1) (hammingNorm (c 1)) * homProductDist (d + 1) p (c 1) = _
    rw [hnorm0, hnorm1, hdist 0, hdist 1]; simp only [Fin.isValue, zero_ne_one, ↓reduceIte]; ring
  rw [hsplit, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun Y _ ↦ by ring

/-- Even-step invariance of `binomTailHalf`:
`binomTailHalf (2 * m + 2) p = binomTailHalf (2 * m + 1) p`. -/
theorem binomTailHalf_two_mul_add_two (m : ℕ) (p : ℝ) :
    binomTailHalf (2 * m + 2) p = binomTailHalf (2 * m + 1) p := by
  rw [← sub_eq_zero, binomTailHalf_succ_sub (2 * m + 1) p]
  have hterm : ∀ Y : Fin (2 * m + 1) → Fin 2,
      ((1 - p) * layerInd (2 * m + 1 + 1) (hammingNorm Y) +
        p * layerInd (2 * m + 1 + 1) (hammingNorm Y + 1) -
        layerInd (2 * m + 1) (hammingNorm Y)) * homProductDist (2 * m + 1) p Y =
      (if hammingNorm Y = m then (1 / 2 : ℝ) * p * homProductDist (2 * m + 1) p Y else 0) -
        (if hammingNorm Y = m + 1 then (1 / 2 : ℝ) * (1 - p) * homProductDist (2 * m + 1) p Y
          else 0) := fun Y ↦ by
    rcases lt_trichotomy (hammingNorm Y) m with hk | hk | hk
    · rw [layerInd_of_gt (by omega), layerInd_of_gt (by omega), layerInd_of_gt (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
    · rw [hk, layerInd_of_gt (by omega), layerInd_of_eq (by omega), layerInd_of_gt (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_right_iff.mpr (by omega)]; ring
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hkm | hkm
      · rw [← hkm, layerInd_of_eq (by omega), layerInd_of_lt (by omega), layerInd_of_lt (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · rw [layerInd_of_lt (by omega), layerInd_of_lt (by omega), layerInd_of_lt (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_filter_hammingNorm_eq]
  have hchoose : (2 * m + 1).choose m = (2 * m + 1).choose (m + 1) := by
    have h := (Nat.choose_symm (by omega : m ≤ 2 * m + 1)).symm
    rwa [show 2 * m + 1 - m = m + 1 by omega] at h
  rw [hchoose, show 2 * m + 1 - m = m + 1 by omega, show 2 * m + 1 - (m + 1) = m by omega]; ring

/-- Odd-step difference of `binomTailHalf`. -/
theorem binomTailHalf_two_mul_add_one_sub (m : ℕ) (p : ℝ) :
    binomTailHalf (2 * m + 1) p - binomTailHalf (2 * m) p =
      (1 / 2 : ℝ) * ((2 * m).choose m : ℝ) * (p * (1 - p)) ^ m * (2 * p - 1) := by
  rw [binomTailHalf_succ_sub (2 * m) p]
  have hterm : ∀ Y : Fin (2 * m) → Fin 2, ((1 - p) * layerInd (2 * m + 1) (hammingNorm Y) +
        p * layerInd (2 * m + 1) (hammingNorm Y + 1) - layerInd (2 * m) (hammingNorm Y)) *
        homProductDist (2 * m) p Y =
      if hammingNorm Y = m then (1 / 2 : ℝ) * (2 * p - 1) * homProductDist (2 * m) p Y
        else 0 := fun Y ↦ by
    rcases lt_trichotomy (hammingNorm Y) m with hk | hk | hk
    · rw [layerInd_of_gt (by omega), layerInd_of_gt (by omega), layerInd_of_gt (by omega),
        ite_eq_right_iff.mpr (by omega)]; ring
    · rw [hk, layerInd_of_gt (by omega), layerInd_of_lt (by omega), layerInd_of_eq (by omega),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    · rw [layerInd_of_lt (by omega), layerInd_of_lt (by omega), layerInd_of_lt (by omega),
        ite_eq_right_iff.mpr (by omega)]; ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum, sum_filter_hammingNorm_eq]
  rw [show 2 * m - m = m by omega, mul_pow]; ring

/-- Symmetry of `binomTailHalf` under `p ↦ 1 - p`. -/
theorem binomTailHalf_symm (d : ℕ) (p : ℝ) : binomTailHalf d (1 - p) = 1 - binomTailHalf d p := by
  have hflip : cubeCompl = cubeFlip (Finset.univ : Finset (Fin d)) :=
    funext fun X ↦ (cubeFlip_univ X).symm
  rw [binomTailHalf_eq_cubePayoff₁, binomTailHalf_eq_cubePayoff₁, ← homProductDist_comp_cubeCompl,
    hflip, cubePayoff₁_comp_cubeFlip, ← hflip, cubeCompl_cubeOne, cubeCompl_zero]
  have hdisj := disjoint_cubeVoronoiCell (0 : Fin d → Fin 2) (cubeOne d)
  have hdisjT := Finset.disjoint_union_left.mpr
    ⟨disjoint_cubeVoronoiCell_cubeVoronoiTie (0 : Fin d → Fin 2) (cubeOne d),
      disjoint_cubeVoronoiCell_swap_cubeVoronoiTie (0 : Fin d → Fin 2) (cubeOne d)⟩
  rw [cubePayoff₁_def, cubePayoff₁_def, cubeVoronoiTie_comm (cubeOne d) 0]
  have htot : (∑ X ∈ cubeVoronoiCell 0 (cubeOne d), homProductDist d p X) +
      (∑ X ∈ cubeVoronoiCell (cubeOne d) 0, homProductDist d p X) +
      (∑ X ∈ cubeVoronoiTie 0 (cubeOne d), homProductDist d p X) = 1 := by
    rw [← Finset.sum_union hdisj, ← Finset.sum_union hdisjT,
      cubeVoronoiCell_union_cubeVoronoiCell_union_cubeVoronoiTie, sum_homProductDist]
  linarith

/-- Strict odd-step increase of `binomTailHalf` when `1 / 2 < p` and `p < 1`. -/
theorem binomTailHalf_two_mul_add_one_gt_of_half_lt (m : ℕ) {p : ℝ} (hp1 : 1 / 2 < p)
    (hp2 : p < 1) : binomTailHalf (2 * m) p < binomTailHalf (2 * m + 1) p := by
  rw [← sub_pos, binomTailHalf_two_mul_add_one_sub]
  have hpos1 : (0 : ℝ) < ((2 * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hpos2 : 0 < p * (1 - p) := mul_pos (by linarith) (sub_pos.mpr hp2)
  have hpos3 : 0 < 2 * p - 1 := by linarith
  positivity

/-- Strict odd-step decrease of `binomTailHalf` when `0 < p` and `p < 1 / 2`. -/
theorem binomTailHalf_two_mul_add_one_lt_of_lt_half (m : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1 / 2) : binomTailHalf (2 * m + 1) p < binomTailHalf (2 * m) p := by
  have h := binomTailHalf_two_mul_add_one_gt_of_half_lt m (p := 1 - p) (by linarith) (by linarith)
  rw [binomTailHalf_symm, binomTailHalf_symm] at h; linarith

/-- Exact derivative of `binomTailHalf (2 * m + 1)` with respect to `p`. -/
theorem hasDerivAt_binomTailHalf_odd (m : ℕ) (p : ℝ) :
    HasDerivAt (binomTailHalf (2 * m + 1))
      ((2 * m + 1 : ℝ) * ((2 * m).choose m : ℝ) * (p * (1 - p)) ^ m) p := by
  induction m with
  | zero =>
    have hfun : binomTailHalf 1 = id := funext binomTailHalf_one
    simpa [hfun] using hasDerivAt_id p
  | succ m ih =>
    have hfun : binomTailHalf (2 * (m + 1) + 1) = fun x ↦
        binomTailHalf (2 * m + 1) x + (1 / 2 : ℝ) * ((2 * m + 2).choose (m + 1) : ℝ) *
          ((x * (1 - x)) ^ (m + 1) * (2 * x - 1)) := funext fun x ↦ by
      have hsub := binomTailHalf_two_mul_add_one_sub (m + 1) x
      have hev := binomTailHalf_two_mul_add_two m x
      rw [show 2 * (m + 1) = 2 * m + 2 by omega] at hsub
      rw [show 2 * (m + 1) + 1 = 2 * m + 2 + 1 by omega]; linarith
    rw [hfun]
    have hq : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * p) p :=
      ((hasDerivAt_id p).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))).congr_deriv
        (by dsimp; ring)
    have hpow : HasDerivAt (fun x : ℝ ↦ (x * (1 - x)) ^ (m + 1))
        ((m + 1 : ℝ) * (p * (1 - p)) ^ m * (1 - 2 * p)) p :=
      (hq.pow (m + 1)).congr_deriv (by push_cast; ring)
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 p :=
      (((hasDerivAt_id p).const_mul 2).sub_const (1 : ℝ)).congr_deriv (by ring)
    refine (ih.add ((hpow.mul hlin).const_mul
      ((1 / 2 : ℝ) * ((2 * m + 2).choose (m + 1) : ℝ)))).congr_deriv ?_
    have hcomb1 : (m + 1) * (2 * m + 2).choose (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
      linarith [Nat.add_one_mul_choose_eq (2 * m + 1) m]
    have hcomb2 : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
      have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have h := Nat.choose_symm (by omega : m ≤ 2 * m + 1)
        rwa [show 2 * m + 1 - m = m + 1 by omega] at h
      have h := Nat.add_one_mul_choose_eq (2 * m) m; rw [hsym] at h; linarith
    have hreal : 2 * ((2 * m + 1 : ℝ) * ((2 * m).choose m : ℝ)) =
        (m + 1 : ℝ) * ((2 * m + 2).choose (m + 1) : ℝ) := by
      exact_mod_cast (show 2 * ((2 * m + 1) * (2 * m).choose m) =
        (m + 1) * (2 * m + 2).choose (m + 1) by linarith)
    set A := ((2 * m).choose m : ℝ); set B := ((2 * m + 2).choose (m + 1) : ℝ); set q := p * (1 - p)
    have hsq : (1 - 2 * p) * (2 * p - 1) = -(1 - 4 * q) := by dsimp [q]; ring
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ q m]
    calc (2 * m + 1 : ℝ) * A * q ^ m + (1 / 2 : ℝ) * B *
          ((m + 1 : ℝ) * q ^ m * (1 - 2 * p) * (2 * p - 1) + q ^ m * q * 2)
        = q ^ m * ((2 * m + 1 : ℝ) * A - (1 / 2 : ℝ) * ((m + 1 : ℝ) * B) * (1 - 4 * q) +
            B * q) := by rw [mul_assoc _ (1 - 2 * p) (2 * p - 1), hsq]; ring
      _ = q ^ m * ((2 * m + 1 : ℝ) * A - (2 * m + 1 : ℝ) * A * (1 - 4 * q) + B * q) := by
          rw [← hreal]; ring
      _ = q ^ m * q * (2 * (2 * ((2 * m + 1 : ℝ) * A)) + B) := by ring
      _ = (2 * (m + 1 : ℝ) + 1) * B * (q ^ m * q) := by rw [hreal]; ring
      _ = _ := by dsimp only [B]; push_cast; ring

/-- For `1 ≤ d`, `binomTailHalf d` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_binomTailHalf_prob {d : ℕ} (hd : 1 ≤ d) :
    StrictMonoOn (binomTailHalf d) (Set.Ioo 0 1) := by
  have hodd : ∀ m : ℕ, StrictMonoOn (binomTailHalf (2 * m + 1)) (Set.Ioo 0 1) := fun m ↦ by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 1)
      (fun x _ ↦ (hasDerivAt_binomTailHalf_odd m x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hasDerivAt_binomTailHalf_odd m x).hasDerivWithinAt) (fun x hx ↦ ?_)
    rw [interior_Ioo] at hx
    have hchoose : (0 : ℝ) < ((2 * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hprod : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2); positivity
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨m, rfl⟩
  · cases k with
    | zero => omega
    | succ m =>
      have hfun : binomTailHalf d = binomTailHalf (2 * m + 1) :=
        funext fun p ↦ by rw [show d = 2 * m + 2 by omega, binomTailHalf_two_mul_add_two]
      rw [hfun]; exact hodd m
  · exact hodd m

private lemma sum_binom_weights (d : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i)) = 1 := by
  have h := (add_pow p (1 - p) d).symm; simp only [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans h

private lemma sum_binom_first_moment (d : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (d + 1), (i : ℝ) * ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i))) =
      (d : ℝ) * p := by
  cases d with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℝ) * (((n + 1).choose (i + 1) : ℝ) *
        p ^ (i + 1) * (1 - p) ^ (n + 1 - (i + 1))) =
        ((n + 1 : ℝ) * p) * ((n.choose i : ℝ) * p ^ i * (1 - p) ^ (n - i)) := fun i _ ↦ by
      have hreal : ((i + 1 : ℕ) : ℝ) * ((n + 1).choose (i + 1) : ℝ) =
          (n + 1 : ℝ) * (n.choose i : ℝ) := by
        exact_mod_cast (show (i + 1) * (n + 1).choose (i + 1) = (n + 1) * n.choose i by
          linarith [Nat.add_one_mul_choose_eq n i])
      rw [Nat.succ_sub_succ, pow_succ']; linear_combination (p ^ i * p * (1 - p) ^ (n - i)) * hreal
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_weights]; push_cast; ring

private lemma sum_binom_falling_second_moment (d : ℕ) (p : ℝ) :
    (∑ i ∈ Finset.range (d + 1), (i : ℝ) * ((i : ℝ) - 1) *
      ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i))) = (d : ℝ) * ((d : ℝ) - 1) * p ^ 2 := by
  cases d with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp [Finset.sum_range_succ]
    | succ m =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ i ∈ Finset.range (m + 1), ((i + 1 + 1 : ℕ) : ℝ) * (((i + 1 + 1 : ℕ) : ℝ) - 1) *
          (((m + 1 + 1).choose (i + 1 + 1) : ℝ) * p ^ (i + 1 + 1) *
            (1 - p) ^ (m + 1 + 1 - (i + 1 + 1))) =
          ((m + 2 : ℝ) * (m + 1 : ℝ) * p ^ 2) * ((m.choose i : ℝ) * p ^ i * (1 - p) ^ (m - i)) :=
        fun i _ ↦ by
          have h1 : (i + 2) * (m + 2).choose (i + 2) = (m + 2) * (m + 1).choose (i + 1) := by
            linarith [Nat.add_one_mul_choose_eq (m + 1) (i + 1)]
          have h2 : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
            linarith [Nat.add_one_mul_choose_eq m i]
          have hreal : ((i + 2 : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) * ((m + 2).choose (i + 2) : ℝ) =
              (m + 2 : ℝ) * (m + 1 : ℝ) * (m.choose i : ℝ) := by
            exact_mod_cast (show (i + 2) * (i + 1) * (m + 2).choose (i + 2) =
              (m + 2) * (m + 1) * m.choose i by nlinarith)
          have hpow : p ^ (i + 1 + 1) = p ^ 2 * p ^ i := by
            rw [show i + 1 + 1 = i + 2 by omega, pow_add]; ring
          have hc1 : ((i + 1 + 1 : ℕ) : ℝ) - 1 = ((i + 1 : ℕ) : ℝ) := by push_cast; ring
          have hc2 : ((i + 1 + 1 : ℕ) : ℝ) = ((i + 2 : ℕ) : ℝ) := by push_cast; ring
          rw [hc1, hc2, show m + 1 + 1 - (i + 1 + 1) = m - i by omega, hpow,
            show m + 1 + 1 = m + 2 by omega]
          linear_combination (p ^ 2 * p ^ i * (1 - p) ^ (m - i)) * hreal
      have hz : ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) *
          (((m + 1 + 1).choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (m + 1 + 1 - 1)) = 0 := by norm_num
      rw [hz, add_zero, Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_weights]
      push_cast; ring

private lemma sum_binom_variance (d : ℕ) (p : ℝ) : (∑ i ∈ Finset.range (d + 1),
    ((i : ℝ) - (d : ℝ) * p) ^ 2 * ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i))) =
      (d : ℝ) * p * (1 - p) := by
  have hexp : ∀ i : ℕ, ((i : ℝ) - (d : ℝ) * p) ^ 2 *
      ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i)) =
      (i : ℝ) * ((i : ℝ) - 1) * ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i)) +
      (1 - 2 * (d : ℝ) * p) * ((i : ℝ) * ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i))) +
      ((d : ℝ) * p) ^ 2 * ((d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i)) := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_binom_falling_second_moment, sum_binom_first_moment, sum_binom_weights]; ring

/-- For `1 / 2 < p < 1`, `binomTailHalf d p → 1` as `d → ∞`. -/
theorem tendsto_binomTailHalf_one {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    Filter.Tendsto (fun d ↦ binomTailHalf d p) Filter.atTop (nhds 1) := by
  let C : ℝ := p * (1 - p) / (p - 1 / 2) ^ 2
  have hpIcc : p ∈ Set.Icc 0 1 := ⟨by linarith, hp2.le⟩
  have hle_one : ∀ d : ℕ, binomTailHalf d p ≤ 1 := fun d ↦ by
    rw [binomTailHalf_eq_cubePayoff₁, cubePayoff₁_def]
    have htie := Finset.sum_nonneg (s := cubeVoronoiTie (cubeOne d) 0) fun X _ ↦
      homProductDist_nonneg hpIcc X
    have hsub : (∑ X ∈ cubeVoronoiCell (cubeOne d) 0, homProductDist d p X) +
        ∑ X ∈ cubeVoronoiTie (cubeOne d) 0, homProductDist d p X ≤ 1 := by
      rw [← sum_homProductDist d p,
        ← Finset.sum_union (disjoint_cubeVoronoiCell_cubeVoronoiTie (cubeOne d) 0)]
      exact Finset.sum_le_univ_sum_of_nonneg (homProductDist_nonneg hpIcc)
    linarith
  have hcheb : ∀ d : ℕ, 1 ≤ d → 1 - C / (d : ℝ) ≤ binomTailHalf d p := fun d hd ↦ by
    let w (i : ℕ) : ℝ := (d.choose i : ℝ) * p ^ i * (1 - p) ^ (d - i)
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by
      have h0 : 0 ≤ p := by linarith
      have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp2.le; positivity
    have hsplit_tail : 1 - binomTailHalf d p ≤
        ∑ i ∈ Finset.range (d + 1), if 2 * i ≤ d then w i else 0 := by
      have htop : (∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ d < 2 * (i : ℕ)), w i) =
          ∑ i ∈ Finset.range (d + 1), if d < 2 * i then w i else 0 := by
        rw [Finset.sum_filter]
        exact Fin.sum_univ_eq_sum_range (fun i ↦ if d < 2 * i then w i else 0) (d + 1)
      have hsum1 : 1 = (∑ i ∈ Finset.range (d + 1), if d < 2 * i then w i else 0) +
          ∑ i ∈ Finset.range (d + 1), if 2 * i ≤ d then w i else 0 := by
        rw [← sum_binom_weights d p, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | omega | ring
      have heven : 0 ≤ (1 / 2 : ℝ) * (if Even d then w (d / 2) else 0) := by
        split_ifs; exacts [mul_nonneg (by norm_num) (hw_nonneg _), by norm_num]
      dsimp only [w] at htop hsum1 heven; rw [binomTailHalf_def, htop]; linarith
    have hmarkov : ((d : ℝ) * (p - 1 / 2)) ^ 2 *
        (∑ i ∈ Finset.range (d + 1), if 2 * i ≤ d then w i else 0) ≤ (d : ℝ) * p * (1 - p) := by
      calc ((d : ℝ) * (p - 1 / 2)) ^ 2 *
            (∑ i ∈ Finset.range (d + 1), if 2 * i ≤ d then w i else 0)
          = ∑ i ∈ Finset.range (d + 1),
              if 2 * i ≤ d then ((d : ℝ) * (p - 1 / 2)) ^ 2 * w i else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
        _ ≤ ∑ i ∈ Finset.range (d + 1), ((i : ℝ) - (d : ℝ) * p) ^ 2 * w i :=
            Finset.sum_le_sum fun i _ ↦ by
              split_ifs with hi
              · have hle_r : (i : ℝ) ≤ (d : ℝ) / 2 := by
                  have : ((2 * i : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi
                  push_cast at this; linarith
                have hsq : ((d : ℝ) * (p - 1 / 2)) ^ 2 ≤ ((i : ℝ) - (d : ℝ) * p) ^ 2 := by
                  rw [show ((i : ℝ) - (d : ℝ) * p) ^ 2 = ((d : ℝ) * p - (i : ℝ)) ^ 2 by ring]
                  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
                  have hp0 : 0 ≤ p - 1 / 2 := by linarith
                  exact sq_le_sq' (by nlinarith) (by linarith)
                exact mul_le_mul_of_nonneg_right hsq (hw_nonneg i)
              · exact mul_nonneg (sq_nonneg _) (hw_nonneg i)
        _ = (d : ℝ) * p * (1 - p) := sum_binom_variance d p
    have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
    have hcoeff_pos : 0 < ((d : ℝ) * (p - 1 / 2)) ^ 2 := by
      have hp_pos : 0 < p - 1 / 2 := by linarith
      positivity
    have hdiv := (le_div_iff₀' hcoeff_pos).mpr hmarkov
    have hcalc : (d : ℝ) * p * (1 - p) / ((d : ℝ) * (p - 1 / 2)) ^ 2 = C / (d : ℝ) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'; have hp_ne : p - 1 / 2 ≠ 0 := by linarith
      dsimp only [C]; field_simp
    linarith
  have htend_low : Filter.Tendsto (fun d : ℕ ↦ 1 - C / (d : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat C)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds ?_
    (Filter.Eventually.of_forall hle_one)
  filter_upwards [Filter.eventually_ge_atTop 1] with d hd; exact hcheb d hd

/-- For `0 < p < 1 / 2`, `binomTailHalf d p → 0` as `d → ∞`. -/
theorem tendsto_binomTailHalf_zero {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    Filter.Tendsto (fun d ↦ binomTailHalf d p) Filter.atTop (nhds 0) := by
  have h1 := tendsto_binomTailHalf_one (p := 1 - p) (by linarith) (by linarith)
  have hfun : (fun d ↦ binomTailHalf d p) = fun d ↦ 1 - binomTailHalf d (1 - p) :=
    funext fun d ↦ by rw [binomTailHalf_symm]; ring
  rw [hfun]; simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- For `0 < p₁ < 1 / 2 < p₂ < 1`, `mixProdPayoffSeq d α p₁ p₂ → α` as `d → ∞`. -/
theorem tendsto_mixProdPayoffSeq (α : ℝ) {p₁ p₂ : ℝ} (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2)
    (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1) :
    Filter.Tendsto (fun d ↦ mixProdPayoffSeq d α p₁ p₂) Filter.atTop (nhds α) := by
  have h1 := tendsto_binomTailHalf_zero hp₁0 hp₁half
  have h2 := tendsto_binomTailHalf_one hp₂half hp₂1
  have hlim := ((tendsto_const_nhds (x := 1 - α)).mul h1).add ((tendsto_const_nhds (x := α)).mul h2)
  simpa only [mixProdPayoffSeq_def, mul_zero, mul_one, zero_add] using hlim


private lemma mixProdPayoffSeq_two_mul_add_two (m : ℕ) (α p₁ p₂ : ℝ) :
    mixProdPayoffSeq (2 * m + 2) α p₁ p₂ = mixProdPayoffSeq (2 * m + 1) α p₁ p₂ := by
  simp [mixProdPayoffSeq_def, binomTailHalf_two_mul_add_two]

private lemma mixProdPayoffSeq_two_mul_add_one_sub (m : ℕ) (α p₁ p₂ : ℝ) :
    mixProdPayoffSeq (2 * m + 1) α p₁ p₂ - mixProdPayoffSeq (2 * m) α p₁ p₂ =
      (1 / 2 : ℝ) * ((2 * m).choose m : ℝ) * (α * (2 * p₂ - 1) * (p₂ * (1 - p₂)) ^ m -
        (1 - α) * (1 - 2 * p₁) * (p₁ * (1 - p₁)) ^ m) := by
  simp only [mixProdPayoffSeq_def]
  rw [show (1 - α) * binomTailHalf (2 * m + 1) p₁ + α * binomTailHalf (2 * m + 1) p₂ -
      ((1 - α) * binomTailHalf (2 * m) p₁ + α * binomTailHalf (2 * m) p₂) =
      (1 - α) * (binomTailHalf (2 * m + 1) p₁ - binomTailHalf (2 * m) p₁) +
        α * (binomTailHalf (2 * m + 1) p₂ - binomTailHalf (2 * m) p₂) by ring,
    binomTailHalf_two_mul_add_one_sub, binomTailHalf_two_mul_add_one_sub]; ring

private lemma mixProdPayoffSeq_le_max_endpoints {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : 1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂)) (d : ℕ) : ∀ k ≤ d,
    mixProdPayoffSeq k α p₁ p₂ ≤ max (mixProdPayoffSeq 0 α p₁ p₂) (mixProdPayoffSeq d α p₁ p₂) := by
  let C₁ := (1 - α) * (1 - 2 * p₁); let C₂ := α * (2 * p₂ - 1)
  let r₁ := p₁ * (1 - p₁); let r₂ := p₂ * (1 - p₂)
  have hC₁ : 0 < C₁ := mul_pos (sub_pos.mpr hα1) (by linarith)
  have hC₂ : 0 < C₂ := mul_pos hα0 (by linarith)
  have hr₁ : 0 < r₁ := mul_pos hp₁0 (by linarith)
  have hr₂ : 0 < r₂ := mul_pos (by linarith) (sub_pos.mpr hp₂1)
  have hdiff0 : C₂ < C₁ := by dsimp only [C₁, C₂]; linarith
  have hstep_sign : ∀ m : ℕ, 0 < mixProdPayoffSeq (2 * m + 1) α p₁ p₂ -
      mixProdPayoffSeq (2 * m) α p₁ p₂ ↔ C₁ * r₁ ^ m < C₂ * r₂ ^ m := fun m ↦ by
    rw [mixProdPayoffSeq_two_mul_add_one_sub]
    have hc : 0 < (1 / 2 : ℝ) * ((2 * m).choose m : ℝ) := by
      have : (0 : ℝ) < ((2 * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      positivity
    rw [mul_pos_iff_of_pos_left hc]; exact sub_pos
  have hstep_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      mixProdPayoffSeq (2 * m₁) α p₁ p₂ < mixProdPayoffSeq (2 * m₁ + 1) α p₁ p₂ →
      mixProdPayoffSeq (2 * m₂) α p₁ p₂ < mixProdPayoffSeq (2 * m₂ + 1) α p₁ p₂ := by
    intro m₁ m₂ hm h1; rw [← sub_pos, hstep_sign] at h1 ⊢
    have hr12 : r₁ < r₂ := by
      by_contra hle; push Not at hle
      have hC := mul_le_mul hdiff0.le (pow_le_pow_left₀ hr₂.le hle m₁) (by positivity) hC₁.le
      linarith
    have h1' : C₁ < C₂ * (r₂ / r₁) ^ m₁ := by
      rw [div_pow, mul_div_assoc', lt_div_iff₀ (pow_pos hr₁ m₁)]; exact h1
    have h2' := h1'.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ((one_lt_div hr₁).mpr hr12).le hm) hC₂.le)
    rwa [div_pow, mul_div_assoc', lt_div_iff₀ (pow_pos hr₁ m₂)] at h2'
  intro k hkd; by_cases hk0 : mixProdPayoffSeq k α p₁ p₂ ≤ mixProdPayoffSeq 0 α p₁ p₂
  · exact hk0.trans (le_max_left _ _)
  · push Not at hk0
    have hex_inc : ∃ m₁ : ℕ, 2 * m₁ + 1 ≤ k ∧
        mixProdPayoffSeq (2 * m₁) α p₁ p₂ < mixProdPayoffSeq (2 * m₁ + 1) α p₁ p₂ := by
      by_contra hnone; push Not at hnone
      have hle_zero : ∀ j ≤ k, mixProdPayoffSeq j α p₁ p₂ ≤ mixProdPayoffSeq 0 α p₁ p₂ := by
        intro j hjk; induction j with
        | zero => exact le_rfl
        | succ j ih =>
          rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hj2 : j = 2 * m := by omega
            rw [show j + 1 = 2 * m + 1 by omega]
            exact (hnone m (by omega)).trans (by rw [← hj2]; exact ih (by omega))
          · have hj1 : j = 2 * m + 1 := by omega
            rw [show j + 1 = 2 * m + 2 by omega, mixProdPayoffSeq_two_mul_add_two, ← hj1]
            exact ih (by omega)
      exact absurd (hle_zero k le_rfl) (not_le_of_gt hk0)
    obtain ⟨m₁, hm₁k, hm₁inc⟩ := hex_inc
    have hmono_tail : ∀ j, k ≤ j → mixProdPayoffSeq k α p₁ p₂ ≤ mixProdPayoffSeq j α p₁ p₂ := by
      intro j hkj; induction j with
      | zero => rw [show k = 0 by omega]
      | succ j ih =>
        rcases eq_or_lt_of_le hkj with rfl | hlt
        · exact le_rfl
        · have ih' := ih (by omega); rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
          · have hj2 : j = 2 * m := by omega
            have hstep := hstep_mono m₁ m (by omega) hm₁inc
            rw [show j + 1 = 2 * m + 1 by omega]; exact ih'.trans (by rw [hj2]; exact hstep.le)
          · have hj1 : j = 2 * m + 1 := by omega
            rw [show j + 1 = 2 * m + 2 by omega, mixProdPayoffSeq_two_mul_add_two, ← hj1]; exact ih'
    exact (hmono_tail d hkd).trans (le_max_right _ _)

/-- **Dichotomy for mixtures of two homogeneous product measures**: when `0 < α < 1`,
`0 < p₁ < 1 / 2 < p₂ < 1`, and `1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂)`, either `(0, 0)` is an
equilibrium or `cubeOne d` is a best response to `0`. -/
theorem mix_prod_dichotomy (d : ℕ) {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : 1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂)) :
    (IsCubeBestResponse (mixProdDist d α p₁ p₂) 0 0 ∧
        IsCubeEquilibrium (mixProdDist d α p₁ p₂) 0 0) ∨
      IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) 0 := by
  have hmax : ∀ A : Fin d → Fin 2, cubePayoff₁ (mixProdDist d α p₁ p₂) A 0 ≤
      max (cubePayoff₁ (mixProdDist d α p₁ p₂) 0 0)
        (cubePayoff₁ (mixProdDist d α p₁ p₂) (cubeOne d) 0) := fun A ↦ by
    rw [cubePayoff₁_mixProdDist_zero, cubePayoff₁_mixProdDist_zero, cubePayoff₁_mixProdDist_zero,
      hammingNorm_zero, hammingNorm_cubeOne]
    exact mixProdPayoffSeq_le_max_endpoints hα0 hα1 hp₁0 hp₁half hp₂half hp₂1 hw d
      (hammingNorm A) (hammingNorm_le_dim A)
  rcases le_total (cubePayoff₁ (mixProdDist d α p₁ p₂) (cubeOne d) 0)
      (cubePayoff₁ (mixProdDist d α p₁ p₂) 0 0) with hle | hge
  · refine Or.inl ⟨fun A ↦ by simpa [max_eq_left hle] using hmax A, ?_⟩
    rw [isCubeEquilibrium_iff_forall_le]
    exact ⟨fun A ↦ by simpa [max_eq_left hle] using hmax A,
      fun B ↦ by simpa [max_eq_left hle] using hmax B⟩
  · exact Or.inr fun A ↦ by simpa [max_eq_right hge] using hmax A

/-- Marginal-weight formulation of `mix_prod_dichotomy`. -/
theorem mix_prod_dichotomy_of_marginalZeroWeight {d : ℕ} (hd : 0 < d) {α p₁ p₂ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂)
    (hp₂1 : p₂ < 1) (hw : ∀ i : Fin d, 1 / 2 < marginalZeroWeight (mixProdDist d α p₁ p₂) i) :
    (IsCubeBestResponse (mixProdDist d α p₁ p₂) 0 0 ∧
        IsCubeEquilibrium (mixProdDist d α p₁ p₂) 0 0) ∨
      IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) 0 :=
  mix_prod_dichotomy d hα0 hα1 hp₁0 hp₁half hp₂half hp₂1
    (by simpa only [marginalZeroWeight_mixProdDist] using hw ⟨0, hd⟩)

/-- Asymptotic best-response threshold for mixtures of two homogeneous product measures:
`cubeOne d` is a best response to `0` for all large `d` iff `1 / 2 < α`. -/
theorem mix_prod_asymptotic_bestResponse_iff {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : 1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂)) :
    (∃ D : ℕ, ∀ d ≥ D, IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) 0) ↔ 1 / 2 < α := by
  constructor
  · rintro ⟨D, hD⟩
    have hbr_ge : ∀ d ≥ D, 1 / 2 ≤ mixProdPayoffSeq d α p₁ p₂ := fun d hd ↦ by
      have hprob_d := isProbDist_mixProdDist d ⟨hα0.le, hα1.le⟩ ⟨hp₁0.le, by linarith⟩
        ⟨by linarith, hp₂1.le⟩
      have hpay := hD d hd 0
      rwa [cubePayoff₁_self hprob_d 0, cubePayoff₁_mixProdDist_zero, hammingNorm_cubeOne] at hpay
    have hα_ge : 1 / 2 ≤ α := by
      refine ge_of_tendsto (tendsto_mixProdPayoffSeq α hp₁0 hp₁half hp₂half hp₂1) ?_
      filter_upwards [Filter.eventually_ge_atTop D] with d hd; exact hbr_ge d hd
    rcases eq_or_lt_of_le hα_ge with hα_eq | hα_gt
    · exfalso; let d₀ := max D 1
      have hp_lt : p₂ < 1 - p₁ := by rw [← hα_eq] at hw; linarith
      have hlt := strictMonoOn_binomTailHalf_prob (le_max_right D 1)
        ⟨by linarith, hp₂1⟩ ⟨by linarith, by linarith⟩ hp_lt
      rw [binomTailHalf_symm] at hlt
      have had : mixProdPayoffSeq d₀ α p₁ p₂ < 1 / 2 := by
        rw [mixProdPayoffSeq_def, ← hα_eq]; linarith
      linarith [hbr_ge d₀ (le_max_left D 1)]
    · exact hα_gt
  · intro hα_gt
    have hev := (tendsto_mixProdPayoffSeq α hp₁0 hp₁half hp₂half hp₂1).eventually
      (Ioi_mem_nhds hα_gt)
    rw [Filter.eventually_atTop] at hev; obtain ⟨D, hD⟩ := hev; refine ⟨D, fun d hd ↦ ?_⟩
    have hprob := isProbDist_mixProdDist d ⟨hα0.le, hα1.le⟩ ⟨hp₁0.le, by linarith⟩
      ⟨by linarith, hp₂1.le⟩
    have hlt : 1 / 2 < cubePayoff₁ (mixProdDist d α p₁ p₂) (cubeOne d) 0 := by
      rw [cubePayoff₁_mixProdDist_zero, hammingNorm_cubeOne]; exact hD d hd
    rcases mix_prod_dichotomy d hα0 hα1 hp₁0 hp₁half hp₂half hp₂1 hw with ⟨hbr0, _⟩ | hbr1
    · exfalso; have hle := hbr0 (cubeOne d); rw [cubePayoff₁_self hprob 0] at hle; linarith
    · exact hbr1

/-- Asymptotic threshold for mixtures of two homogeneous product measures: `cubeOne d` is a
best response to `0` and `(0, 0)` fails to be an equilibrium for all large `d` iff `1 / 2 < α`. -/
theorem mix_prod_asymptotic_iff {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : 1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂)) :
    (∃ D : ℕ, ∀ d ≥ D, IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) 0 ∧
        ¬ IsCubeEquilibrium (mixProdDist d α p₁ p₂) 0 0) ↔ 1 / 2 < α := by
  refine ⟨fun ⟨D, hD⟩ ↦ (mix_prod_asymptotic_bestResponse_iff hα0 hα1 hp₁0 hp₁half hp₂half hp₂1
    hw).mp ⟨D, fun d hd ↦ (hD d hd).1⟩, fun hα_gt ↦ ?_⟩
  have hev := (tendsto_mixProdPayoffSeq α hp₁0 hp₁half hp₂half hp₂1).eventually
    (Ioi_mem_nhds hα_gt)
  rw [Filter.eventually_atTop] at hev; obtain ⟨D₁, hD₁⟩ := hev
  obtain ⟨D₂, hD₂⟩ :=
    (mix_prod_asymptotic_bestResponse_iff hα0 hα1 hp₁0 hp₁half hp₂half hp₂1 hw).mpr hα_gt
  refine ⟨max D₁ D₂, fun d hd ↦ ⟨hD₂ d (le_trans (le_max_right _ _) hd), fun heq ↦ ?_⟩⟩
  have hprob := isProbDist_mixProdDist d ⟨hα0.le, hα1.le⟩ ⟨hp₁0.le, by linarith⟩
    ⟨by linarith, hp₂1.le⟩
  have hle := heq.1 (cubeOne d)
  rw [cubePayoff₁_self hprob 0, cubePayoff₁_mixProdDist_zero, hammingNorm_cubeOne] at hle
  linarith [hD₁ d (le_trans (le_max_left _ _) hd)]

private lemma isCubeBestResponse_comp_cubeFlip_iff {d : ℕ} (μ : (Fin d → Fin 2) → ℝ)
    (S : Finset (Fin d)) (A B : Fin d → Fin 2) :
    IsCubeBestResponse (μ ∘ cubeFlip S) A B ↔
      IsCubeBestResponse μ (cubeFlip S A) (cubeFlip S B) := by
  simp only [isCubeBestResponse_iff, cubePayoff₁_comp_cubeFlip]
  exact ⟨fun h A' ↦ by simpa using h (cubeFlip S A'), fun h A' ↦ h (cubeFlip S A')⟩

/-- Symmetric minority-side dichotomy when `(1 - α) * (1 - p₁) + α * (1 - p₂) < 1 / 2`. -/
theorem mix_prod_dichotomy_minority (d : ℕ) {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : (1 - α) * (1 - p₁) + α * (1 - p₂) < 1 / 2) :
    (IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) (cubeOne d) ∧
        IsCubeEquilibrium (mixProdDist d α p₁ p₂) (cubeOne d) (cubeOne d)) ∨
      IsCubeBestResponse (mixProdDist d α p₁ p₂) 0 (cubeOne d) := by
  have hdich := mix_prod_dichotomy d (α := 1 - α) (p₁ := 1 - p₂) (p₂ := 1 - p₁)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hflip : cubeCompl = cubeFlip (Finset.univ : Finset (Fin d)) :=
    funext fun X ↦ (cubeFlip_univ X).symm
  rw [← mixProdDist_comp_cubeCompl, hflip] at hdich
  rwa [isCubeBestResponse_comp_cubeFlip_iff, isCubeBestResponse_comp_cubeFlip_iff,
    isCubeEquilibrium_comp_cubeFlip_iff, ← hflip, cubeCompl_zero, cubeCompl_cubeOne] at hdich

/-- Symmetric asymptotic threshold on the minority side `(1 - α) * (1 - p₁) + α * (1 - p₂) < 1 / 2`:
`0` is a best response to `cubeOne d` and `(cubeOne d, cubeOne d)` is not an equilibrium for all
large `d` iff `α < 1 / 2`. -/
theorem mix_prod_asymptotic_minority_iff {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : (1 - α) * (1 - p₁) + α * (1 - p₂) < 1 / 2) :
    (∃ D : ℕ, ∀ d ≥ D, IsCubeBestResponse (mixProdDist d α p₁ p₂) 0 (cubeOne d) ∧
        ¬ IsCubeEquilibrium (mixProdDist d α p₁ p₂) (cubeOne d) (cubeOne d)) ↔ α < 1 / 2 := by
  have hasym := mix_prod_asymptotic_iff (α := 1 - α) (p₁ := 1 - p₂) (p₂ := 1 - p₁)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hflip : ∀ d, (cubeCompl : (Fin d → Fin 2) → _) = cubeFlip Finset.univ :=
    fun d ↦ funext fun X ↦ (cubeFlip_univ X).symm
  simp_rw [← mixProdDist_comp_cubeCompl, hflip, isCubeBestResponse_comp_cubeFlip_iff,
    isCubeEquilibrium_comp_cubeFlip_iff, ← hflip, cubeCompl_zero, cubeCompl_cubeOne] at hasym
  exact hasym.trans ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma no_equilibrium_of_mixProd_gt {d : ℕ} {α p₁ p₂ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp₁0 : 0 < p₁) (hp₁half : p₁ < 1 / 2) (hp₂half : 1 / 2 < p₂) (hp₂1 : p₂ < 1)
    (hw : 1 / 2 < (1 - α) * (1 - p₁) + α * (1 - p₂))
    (hne : ¬ IsCubeEquilibrium (mixProdDist d α p₁ p₂) 0 0) :
    ∀ A B : Fin d → Fin 2, ¬ IsCubeEquilibrium (mixProdDist d α p₁ p₂) A B := by
  intro A B heq
  have hprob := isProbDist_mixProdDist d ⟨hα0.le, hα1.le⟩ ⟨hp₁0.le, by linarith⟩
    ⟨by linarith, hp₂1.le⟩
  have hzero := eq_zero_of_isCubeEquilibrium hprob
    (fun i ↦ by rw [marginalZeroWeight_mixProdDist]; exact hw) heq
  rw [hzero.1, hzero.2] at heq; exact hne heq

/-- Paper example with `α = 2 / 3`, `p₁ = 1 / 5`, `p₂ = 3 / 5`: `w_i^0 = 8 / 15 > 1 / 2`, yet
for all sufficiently large `d`, `cubeOne d` is a best response to `0` and no equilibrium exists. -/
theorem example_mixProd_two_thirds :
    (∀ {d : ℕ} (i : Fin d),
      marginalZeroWeight (mixProdDist d (2 / 3) (1 / 5) (3 / 5)) i = 8 / 15) ∧
      ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
        IsCubeBestResponse (mixProdDist d (2 / 3) (1 / 5) (3 / 5)) (cubeOne d) 0 ∧
          ∀ A B : Fin d → Fin 2,
            ¬ IsCubeEquilibrium (mixProdDist d (2 / 3) (1 / 5) (3 / 5)) A B := by
  refine ⟨fun i ↦ by rw [marginalZeroWeight_mixProdDist]; norm_num, ?_⟩
  obtain ⟨D, hD⟩ := (mix_prod_asymptotic_iff (α := 2 / 3) (p₁ := 1 / 5) (p₂ := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).mpr (by norm_num)
  refine ⟨max D 1, le_max_right D 1 |>.trans_lt' zero_lt_one, fun d hd ↦ ?_⟩
  have hDd := hD d (le_trans (le_max_left D 1) hd)
  exact ⟨hDd.1, no_equilibrium_of_mixProd_gt (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hDd.2⟩

/-- Under the symmetric parameter choice `α = 1 / 2 + ε`, `p₁ = 1 / 2 - ε`,
`p₂ = 1 / 2 + ε` (`0 < ε < 1 / 2`): every marginal zero weight equals `1 / 2 - 2 * ε ^ 2 < 1 / 2`
and `(cubeOne d, cubeOne d)` is a pure equilibrium for every `d : ℕ`. -/
theorem example_mixProd_literal_source_parameters {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    (∀ {d : ℕ} (i : Fin d), marginalZeroWeight (mixProdDist d (1 / 2 + ε) (1 / 2 - ε) (1 / 2 + ε))
        i = 1 / 2 - 2 * ε ^ 2) ∧
      ∀ d : ℕ, IsCubeEquilibrium (mixProdDist d (1 / 2 + ε) (1 / 2 - ε) (1 / 2 + ε))
        (cubeOne d) (cubeOne d) := by
  refine ⟨fun i ↦ by rw [marginalZeroWeight_mixProdDist]; ring, fun d ↦ ?_⟩
  have hflip : cubeCompl = cubeFlip (Finset.univ : Finset (Fin d)) :=
    funext fun X ↦ (cubeFlip_univ X).symm
  rw [← cubeCompl_zero d, ← cubeFlip_univ, ← isCubeEquilibrium_comp_cubeFlip_iff, ← hflip,
    mixProdDist_comp_cubeCompl]
  let α' := 1 - (1 / 2 + ε); let p₁' := 1 - (1 / 2 + ε); let p₂' := 1 - (1 / 2 - ε)
  have hstep : ∀ m : ℕ,
      mixProdPayoffSeq (2 * m + 1) α' p₁' p₂' ≤ mixProdPayoffSeq (2 * m) α' p₁' p₂' := fun m ↦ by
    rw [← sub_nonpos, mixProdPayoffSeq_two_mul_add_one_sub]
    have hr : p₁' * (1 - p₁') = p₂' * (1 - p₂') := by dsimp only [p₁', p₂']; ring
    have hcoeff : α' * (2 * p₂' - 1) - (1 - α') * (1 - 2 * p₁') = -(4 * ε ^ 2) := by
      dsimp only [α', p₁', p₂']; ring
    rw [← hr, ← mul_sub_right_distrib, hcoeff]
    have hbin : (0 : ℝ) ≤ ((2 * m).choose m : ℝ) := by positivity
    have hprod : 0 ≤ p₁' * (1 - p₁') :=
      mul_nonneg (by dsimp only [p₁']; linarith) (by dsimp only [p₁']; linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) hbin)
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (pow_nonneg hprod m))
  have hle_zero : ∀ k : ℕ,
      mixProdPayoffSeq k α' p₁' p₂' ≤ mixProdPayoffSeq 0 α' p₁' p₂' := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hk2 : k = 2 * m := by omega
        rw [show k + 1 = 2 * m + 1 by omega]; exact (hstep m).trans (by rw [← hk2]; exact ih)
      · have hk1 : k = 2 * m + 1 := by omega
        rw [show k + 1 = 2 * m + 2 by omega, mixProdPayoffSeq_two_mul_add_two, ← hk1]; exact ih
  rw [isCubeEquilibrium_iff_forall_le]; refine ⟨fun A ↦ ?_, fun B ↦ ?_⟩ <;>
  · rw [cubePayoff₁_mixProdDist_zero, cubePayoff₁_mixProdDist_zero, hammingNorm_zero]
    exact hle_zero _

/-- Repaired near-`3 / 4` family with `α = 1 / 2 + ε`, `p₁ = ε`, `p₂ = 1 / 2 + ε`
(`0 < ε < 1 / 6`): `w_i^0 = 3 / 4 - (3 / 2) * ε > 1 / 2` approaches `3 / 4` as `ε → 0⁺`, and for
all sufficiently large `d`, `cubeOne d` is a best response to `0` and no equilibrium exists. -/
theorem example_mixProd_near_three_quarters {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 6) :
    (∀ {d : ℕ} (i : Fin d), marginalZeroWeight (mixProdDist d (1 / 2 + ε) ε (1 / 2 + ε)) i =
        3 / 4 - (3 / 2 : ℝ) * ε) ∧ 1 / 2 < 3 / 4 - (3 / 2 : ℝ) * ε ∧
      ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
        IsCubeBestResponse (mixProdDist d (1 / 2 + ε) ε (1 / 2 + ε)) (cubeOne d) 0 ∧
          ∀ A B : Fin d → Fin 2,
            ¬ IsCubeEquilibrium (mixProdDist d (1 / 2 + ε) ε (1 / 2 + ε)) A B := by
  have hw : 1 / 2 < (1 - (1 / 2 + ε)) * (1 - ε) + (1 / 2 + ε) * (1 - (1 / 2 + ε)) := by linarith
  refine ⟨fun i ↦ by rw [marginalZeroWeight_mixProdDist]; ring, by linarith, ?_⟩
  obtain ⟨D, hD⟩ := (mix_prod_asymptotic_iff (α := 1 / 2 + ε) (p₁ := ε) (p₂ := 1 / 2 + ε)
    (by linarith) (by linarith) hε0 (by linarith) (by linarith) (by linarith) hw).mpr
    (by linarith)
  refine ⟨max D 1, le_max_right D 1 |>.trans_lt' zero_lt_one, fun d hd ↦ ?_⟩
  have hDd := hD d (le_trans (le_max_left D 1) hd)
  exact ⟨hDd.1, no_equilibrium_of_mixProd_gt (by linarith) (by linarith) hε0 (by linarith)
    (by linarith) (by linarith) hw hDd.2⟩

/-- For every `δ > 0`, there exists a mixed product measure with `w_i^0 > 3 / 4 - δ` that has
no pure equilibrium for all sufficiently large `d`. -/
theorem exists_mixProd_near_three_quarters_no_equilibrium {δ : ℝ} (hδ : 0 < δ) :
    ∃ α p₁ p₂ : ℝ, 0 < α ∧ α < 1 ∧ 0 < p₁ ∧ p₁ < 1 / 2 ∧ 1 / 2 < p₂ ∧ p₂ < 1 ∧
      3 / 4 - δ < (1 - α) * (1 - p₁) + α * (1 - p₂) ∧
      ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D,
        IsCubeBestResponse (mixProdDist d α p₁ p₂) (cubeOne d) 0 ∧
          ∀ A B : Fin d → Fin 2, ¬ IsCubeEquilibrium (mixProdDist d α p₁ p₂) A B := by
  let ε : ℝ := min (1 / 12) (δ / 3)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε16 : ε < 1 / 6 := (min_le_left _ _).trans_lt (by norm_num)
  have hεd : (3 / 2 : ℝ) * ε < δ := by have h1 : ε ≤ δ / 3 := min_le_right _ _; linarith
  obtain ⟨_, _, D, hD0, hD⟩ := example_mixProd_near_three_quarters hε0 hε16
  exact ⟨1 / 2 + ε, ε, 1 / 2 + ε, by linarith, by linarith, hε0, by linarith,
    by linarith, by linarith, by linarith, D, hD0, hD⟩

end MixOfProductMeasures

end Papers.arxiv_2406_18466
