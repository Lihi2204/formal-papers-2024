module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa Bednarczuk, The Hung Tran, Monika Syga,
   "Primal-dual algorithm for weakly convex functions under sharpness conditions",
   arXiv:2410.20977, https://arxiv.org/abs/2410.20977v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_20977.DualFirstAlgorithm
public import Papers.arxiv_2410_20977.LagrangianExamples

import PaperLib.Analysis.Variational.MoreauDecomposition
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.EReal.Operations

/-!
# Section 7: Numerical Examples and Weakly Convex Optimization Models

Formalization of the analytical identities, proximal operators, dual representations, and weak
convexity properties supporting the numerical models in Section 7 (`sec: lsc-pd numerical`) of
Bednarczuk, Tran, and Syga, *Primal-dual algorithm for weakly convex functions under sharpness
conditions* (`arXiv:2410.20977`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20977.proximalMap_abs`,
  `Papers.arxiv_2410_20977.example6_step_condition`: soft-thresholding proximal formula for
  `|·|` and convergence parameter verification on `example4L`.
* `Papers.arxiv_2410_20977.example7L`,
  `Papers.arxiv_2410_20977.example7_weaklyConvex_concave`,
  `Papers.arxiv_2410_20977.example7_params_bounds`: coupled quadratic-deviation Lagrangian,
  `2`-weak convexity/concavity, and numerical step/radius bounds.
* `Papers.arxiv_2410_20977.fenchelConjugate_half_norm_sq_sub`,
  `Papers.arxiv_2410_20977.proximalMap_half_norm_sq_sub`,
  `Papers.arxiv_2410_20977.proximalMap_conjugate_half_norm_sq_sub`: Hilbert Fenchel conjugate
  and proximal operators for the least-squares fidelity `‖w - b‖² / 2` and its conjugate.
* `Papers.arxiv_2410_20977.isRhoWeaklyConvex_abs_norm_sq_sub`,
  `Papers.arxiv_2410_20977.proximalMap_abs_norm_sq_sub`,
  `Papers.arxiv_2410_20977.abs_norm_sq_sub_sharp`: `2`-weak convexity, closed-form proximal
  operator, and sharpness of `|‖x‖² - c|`.
* `Papers.arxiv_2410_20977.discreteGrad`, `Papers.arxiv_2410_20977.discreteDiv`,
  `Papers.arxiv_2410_20977.isotropicTV`, `Papers.arxiv_2410_20977.tvDualBall`,
  `Papers.arxiv_2410_20977.tvDualIndicator`,
  `Papers.arxiv_2410_20977.fenchelConjugate_tvDualIndicator`,
  `Papers.arxiv_2410_20977.isotropicTV_comp_discreteGrad_eq_iSup`: 2D discrete gradient and
  divergence operators on `EuclideanSpace ℝ (Fin n × Fin n)` and Fenchel dual representation of
  isotropic total variation.
* `Papers.arxiv_2410_20977.isRhoWeaklyConvex_wc1`,
  `Papers.arxiv_2410_20977.isRhoWeaklyConvex_wc2`,
  `Papers.arxiv_2410_20977.isRhoWeaklyConvex_wc3`,
  `Papers.arxiv_2410_20977.isRhoWeaklyConvex_wc4`,
  `Papers.arxiv_2410_20977.isRhoWeaklyConvex_add_isotropicTV_comp_discreteGrad`: weak convexity
  moduli for the total-variation imaging models.

## Source correspondence

* Subsection 7.1 (`main.tex:1958-2041`):
  - Example 6 (`\label{ex: num Lagrange inf-sharp 3}`, `main.tex:1960-1991`): `proximalMap_abs`,
    `example6_step_condition`.
  - Example 7 (`\label{ex: inf-sharp Lagrange 4}`, `main.tex:2001-2040`): `example7L`,
    `example7_weaklyConvex_concave`, `example7_params_bounds`.
* Subsection 7.2 (`main.tex:2042-2128`):
  - Dual update of `‖y - b‖² / 2` (`main.tex:2061-2064`): `fenchelConjugate_half_norm_sq_sub`,
    `proximalMap_half_norm_sq_sub`, `proximalMap_conjugate_half_norm_sq_sub`.
  - Weakly convex model `|‖x‖² - c|` (`main.tex:2054-2072`): `isRhoWeaklyConvex_abs_norm_sq_sub`,
    `proximalMap_abs_norm_sq_sub`, `abs_norm_sq_sub_sharp`.
* Subsection 7.3 (`main.tex:2130-2195`):
  - Models `(WC-1)`–`(WC-4)` (`main.tex:2135-2139`): `isRhoWeaklyConvex_wc1`,
    `isRhoWeaklyConvex_wc2`, `isRhoWeaklyConvex_wc3`, `isRhoWeaklyConvex_wc4`,
    `isRhoWeaklyConvex_add_isotropicTV_comp_discreteGrad`.
  - Discrete gradient, divergence, and isotropic TV duality (`main.tex:2144-2169`):
    `discreteGrad`, `discreteDiv`, `isotropicTV`, `tvDualBall`, `tvDualIndicator`,
    `fenchelConjugate_tvDualIndicator`, `isotropicTV_comp_discreteGrad_eq_iSup`.

## Formalization Notes

* `main.tex:2012` computes `μ / (max {1/(2σ), 1/(2τ)} - A) ≈ 0.3199` for `τ = 0.25`, `σ = 0.35`,
  `θ = 1`, `ρ = 2`, `μ = 0.9`, and `‖L‖ = 1`; the exact value is
  `0.9 / (2 - (0.3 - √(7/80)) / 0.7) ≈ 0.45135` (`example7_params_bounds`).
-/

@[expose] public section

namespace Papers.arxiv_2410_20977

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Shared convexity and indicator helpers -/

section Helpers

private lemma convexOn_abs_add_affine (a b : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| + a * x + b) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : |s * x + t * y| ≤ s * |x| + t * |y| := by
    calc |s * x + t * y| ≤ |s * x| + |t * y| := abs_add_le _ _
      _ = s * |x| + t * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
  have hb : s * b + t * b = b := by linear_combination b * hst
  linarith

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {t : Finset ι} {f : ι → E → ℝ} (hconv : Convex ℝ s)
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [Finset.smul_sum]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 hx hy ha hb hab

private lemma isRhoWeaklyConvex_coe_add_convexOn {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] {ρ : ℝ} (hρ : 0 ≤ ρ) {h c : X → ℝ}
    (hh : IsRhoWeaklyConvex ρ (fun x ↦ (h x : EReal))) (hc : ConvexOn ℝ Set.univ c) :
    IsRhoWeaklyConvex ρ (fun x ↦ ((h x + c x : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex hρ,
    NonsmoothOptimization.isWeaklyConvex_iff] at hh ⊢
  have hadd : (fun x : X ↦ h x + c x + ρ / 2 * ‖x‖ ^ 2) =
      (fun x : X ↦ (h x + ρ / 2 * ‖x‖ ^ 2) + c x) := by
    ext x; ring
  rw [hadd]
  exact hh.add hc

private lemma convexOn_norm_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ConvexOn ℝ Set.univ (fun x : X ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq_tri := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
      a * b * (‖x‖ - ‖y‖) ^ 2 := by
    conv_lhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]

private lemma convexOn_norm_sub_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (b : X) :
    ConvexOn ℝ Set.univ (fun x : X ↦ ‖x - b‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  have hcomb : s • x + t • y - b = s • (x - b) + t • (y - b) := by
    calc s • x + t • y - b
        = s • x + t • y - (s + t) • b := by rw [hst, one_smul]
      _ = s • (x - b) + t • (y - b) := by rw [add_smul, smul_sub, smul_sub]; abel
  dsimp only
  rw [hcomb]
  exact convexOn_norm_sq.2 (mem_univ (x - b)) (mem_univ (y - b)) hs ht hst

private lemma moreauYosidaResolvent_coe_add_const {H : Type*} [NormedAddCommGroup H]
    (u : H → ℝ) (c : ℝ) (τ : ℝ≥0) (x : H) :
    TauCeti.moreauYosidaResolvent (fun y ↦ ((u y + c : ℝ) : EReal)) τ x =
      TauCeti.moreauYosidaResolvent (fun y ↦ ((u y : ℝ) : EReal)) τ x := by
  ext p
  simp only [TauCeti.mem_moreauYosidaResolvent_iff, EReal.coe_add]
  refine and_congr_right fun _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [add_right_comm ((u p : ℝ) : EReal), add_right_comm ((u z : ℝ) : EReal)]
  have hle (a b : EReal) : a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (c : EReal)⟩
    have := add_le_add_left h ((-c : ℝ) : EReal)
    rwa [add_assoc, add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      add_zero] at this
  exact hle _ _

private lemma lowerSemicontinuous_indicator_of_isClosed {E : Type*} [TopologicalSpace E]
    {s : Set E} [DecidablePred (· ∈ s)] (hs : IsClosed s) :
    LowerSemicontinuous (fun x ↦ if x ∈ s then (0 : EReal) else ⊤) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a using EReal.rec with
  | bot =>
    have hbot : (fun x : E ↦ if x ∈ s then (0 : EReal) else ⊤) ⁻¹' Set.Iic ⊥ = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_Iic, mem_empty_iff_false, iff_false, le_bot_iff]
      split_ifs <;> simp
    rw [hbot]; exact isClosed_empty
  | top =>
    have htop : (fun x : E ↦ if x ∈ s then (0 : EReal) else ⊤) ⁻¹' Set.Iic ⊤ = Set.univ := by
      ext x; simp
    rw [htop]; exact isClosed_univ
  | coe r =>
    by_cases hr : 0 ≤ r
    · have heq : (fun x : E ↦ if x ∈ s then (0 : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) = s := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic]; split_ifs with hx
        · exact iff_of_true (EReal.coe_le_coe_iff.mpr hr) hx
        · exact iff_of_false (not_le_of_gt (EReal.coe_lt_top r)) hx
      rw [heq]; exact hs
    · have heq : (fun x : E ↦ if x ∈ s then (0 : EReal) else ⊤) ⁻¹' Set.Iic (r : EReal) = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, mem_empty_iff_false, iff_false]; split_ifs
        · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; exact hr
        · exact not_le_of_gt (EReal.coe_lt_top r)
      rw [heq]; exact isClosed_empty

end Helpers

/-! ### Subsection 7.1: Inf-sharp numerical models -/

section InfSharpModels

/-- Explicit soft-thresholding proximal operator for `x ↦ |x|` on `ℝ` with `0 < γ`. -/
theorem proximalMap_abs {γ : ℝ≥0} (hγ : 0 < γ) (x₀ : ℝ) :
    TauCeti.proximalMap (fun x : ℝ ↦ ((|x| : ℝ) : EReal)) γ x₀ =
      if (γ : ℝ) ≤ x₀ then x₀ - γ else if x₀ ≤ -(γ : ℝ) then x₀ + γ else 0 := by
  let φ : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
  have hφ : TauCeti.IsProper φ := TauCeti.isProper_coe _
  have hconv : Convex ℝ {p : ℝ × ℝ | φ p.1 ≤ p.2} := by
    have h1 := TauCeti.convexOn_iff_convex_epigraph_ite (Ω := (Set.univ : Set ℝ)) (u := abs)
    simp only [mem_univ, ↓reduceIte] at h1
    exact h1.mp (by simpa using convexOn_abs_add_affine 0 0)
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hγ_pos : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hγ_ne : (γ : ℝ) ≠ 0 := hγ_pos.ne'
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hφ hconv hlsc hγ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hφ hconv hγ,
    TauCeti.mem_subdifferential_coe_iff]
  intro x'
  rw [innerₗ_apply_apply, real_inner_smul_right, Real.inner_apply]
  split_ifs with h1 h2
  · have hsub : (γ : ℝ)⁻¹ * ((x' - (x₀ - γ)) * (x₀ - (x₀ - γ))) = x' - (x₀ - γ) := by
      field_simp; ring
    rw [abs_of_nonneg (sub_nonneg.mpr h1), hsub]
    linarith [le_abs_self x']
  · have hsub : (γ : ℝ)⁻¹ * ((x' - (x₀ + γ)) * (x₀ - (x₀ + γ))) = -(x' - (x₀ + γ)) := by
      field_simp; ring
    have hnonpos : x₀ + γ ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos, hsub]
    linarith [neg_le_abs x']
  · have hlt1 : x₀ < γ := lt_of_not_ge h1
    have hlt2 : -(γ : ℝ) < x₀ := lt_of_not_ge h2
    have hle1 : |x₀| ≤ γ := abs_le.mpr ⟨hlt2.le, hlt1.le⟩
    have hbd : (γ : ℝ)⁻¹ * (x' * x₀) ≤ |x'| := by
      rw [mul_comm x' x₀, ← mul_assoc]
      have hmul : (γ : ℝ)⁻¹ * x₀ * x' ≤ |(γ : ℝ)⁻¹ * x₀ * x'| := le_abs_self _
      have habs : |(γ : ℝ)⁻¹ * x₀| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hγ_pos, inv_mul_eq_div, div_le_one hγ_pos]
        exact hle1
      rw [abs_mul] at hmul
      nlinarith [abs_nonneg x']
    simpa using hbd

/-- Parameter verification and convergence applicability of `dualFirst_tendsto_saddlePointSet`
for the Lagrangian `|x| + x * y - |y|` with `σ = 3 / 4`, `τ = 1 / 4`, `θ = 1`, `ρ = 0`. -/
theorem example6_step_condition :
    let f : ℝ → EReal := fun x ↦ ((|x| : ℝ) : EReal)
    let g : ℝ → EReal := fun y ↦ if |y| ≤ 1 then (0 : EReal) else ⊤
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let σ : ℝ≥0 := ⟨3 / 4, by norm_num⟩
    let τ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
    (∀ x y, example4L x y = lagrangian f g L x y) ∧
      TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ IsRhoWeaklyConvex 0 f ∧
      TauCeti.IsProper g ∧ Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} ∧ LowerSemicontinuous g ∧
      IsInfSharpLagrangian (lagrangian f g L) 1 ∧
      (0 < (0 : ℝ) ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ)) ∧
      ((σ : ℝ) * 0 + 1 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) ∧
      (Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1) ∧
      (∀ x₀ y₀ : ℝ,
        Metric.infDist (dualFirstIterates f g L σ τ 1 x₀ y₀ 0)
            (saddlePointSet (lagrangian f g L)) <
          1 / (max (1 / (2 * (σ : ℝ))) (1 / (2 * (τ : ℝ))) - min
            ((1 - Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) / (2 * (τ : ℝ)))
            ((1 - (σ : ℝ) * 0 - 1 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖) /
              (2 * (σ : ℝ)))) →
        ∃ z_star ∈ saddlePointSet (lagrangian f g L),
          Filter.Tendsto (dualFirstIterates f g L σ τ 1 x₀ y₀) Filter.atTop (𝓝 z_star)) := by
  intro f g L σ τ
  have heq : ∀ x y, example4L x y = lagrangian f g L x y := example4_eq_lagrangian
  have hlag_eq : lagrangian f g L = example4L := funext₂ fun x y ↦ (heq x y).symm
  have hf_prop : TauCeti.IsProper f := TauCeti.isProper_coe _
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous
  have hf_wc : IsRhoWeaklyConvex 0 f := by
    rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl, NonsmoothOptimization.isWeaklyConvex_iff]
    simpa using convexOn_abs_add_affine 0 0
  have hg_prop : TauCeti.IsProper g :=
    TauCeti.isProper_iff.2 ⟨fun y ↦ by dsimp only [g]; split_ifs <;> simp, ⟨0, by simp [g]⟩⟩
  have hg_conv : Convex ℝ {q : ℝ × ℝ | g q.1 ≤ q.2} := by
    have hepi : {q : ℝ × ℝ | g q.1 ≤ q.2} = {q : ℝ × ℝ | |q.1| ≤ 1 ∧ 0 ≤ q.2} := by
      ext ⟨y, r⟩; simp only [mem_ofPred_eq, g]
      split_ifs with hy
      · simp [hy]
      · simp [hy, not_le_of_gt (EReal.coe_lt_top r)]
    rw [hepi]
    intro ⟨y₁, r₁⟩ hy₁ ⟨y₂, r₂⟩ hy₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hy₁ hy₂ ⊢
    refine ⟨?_, by nlinarith [hy₁.2, hy₂.2]⟩
    calc |a * y₁ + b * y₂| ≤ |a * y₁| + |b * y₂| := abs_add_le _ _
      _ = a * |y₁| + b * |y₂| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by nlinarith [hy₁.1, hy₂.1]
      _ = 1 := by linear_combination hab
  have hg_lsc : LowerSemicontinuous g := by
    have heq_g : g = fun y ↦ if y ∈ Set.Icc (-1 : ℝ) 1 then (0 : EReal) else ⊤ := by
      ext y; dsimp only [g]
      by_cases h1 : |y| ≤ 1 <;> by_cases h2 : y ∈ Set.Icc (-1 : ℝ) 1
      · simp [h1, h2]
      · exact absurd (abs_le.mp h1) h2
      · exact absurd (abs_le.mpr h2) h1
      · simp [h1, h2]
    rw [heq_g]
    exact lowerSemicontinuous_indicator_of_isClosed isClosed_Icc
  have hsharp : IsInfSharpLagrangian (lagrangian f g L) 1 := by
    rw [hlag_eq]; exact example4_isInfSharp
  have hnondeg : 0 < (0 : ℝ) ∨ L ≠ 0 ∨ (σ : ℝ) ≠ (τ : ℝ) := Or.inr (Or.inr (by
    rw [show (σ : ℝ) = 3 / 4 from rfl, show (τ : ℝ) = 1 / 4 from rfl]; norm_num))
  have hLnorm : ‖L‖ = 1 := ContinuousLinearMap.norm_id
  have hsqrt : Real.sqrt ((σ : ℝ) * (τ : ℝ)) < 1 := by
    rw [Real.sqrt_lt' one_pos, show (σ : ℝ) = 3 / 4 from rfl,
      show (τ : ℝ) = 1 / 4 from rfl]; norm_num
  have hL : Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by rwa [hLnorm, mul_one]
  have hstep : (σ : ℝ) * 0 + 1 * Real.sqrt ((σ : ℝ) * (τ : ℝ)) * ‖L‖ < 1 := by
    simpa using hL
  refine ⟨heq, hf_prop, hf_lsc, hf_wc, hg_prop, hg_conv, hg_lsc, hsharp, hnondeg, hstep, hL,
    fun x₀ y₀ h0 ↦ ?_⟩
  exact dualFirst_tendsto_saddlePointSet hf_prop hf_lsc hf_wc hg_prop hg_conv hg_lsc L
    (NNReal.coe_pos.mp (by rw [show (σ : ℝ) = 3 / 4 from rfl]; norm_num))
    (NNReal.coe_pos.mp (by rw [show (τ : ℝ) = 1 / 4 from rfl]; norm_num))
    (by norm_num : (1 : ℝ) ∈ Set.Icc 0 1) hstep hL hsharp hnondeg x₀ y₀ h0

/-- Coupled weakly convex-concave Lagrangian `|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2|`
on `ℝ × ℝ`. -/
def example7L (x y : ℝ) : EReal :=
  ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal)

/-- Definitional formula for `example7L`. -/
theorem example7L_def :
    example7L = fun x y : ℝ ↦ ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal) :=
  rfl

/-- Applied formula for `example7L`. -/
@[simp, grind =]
theorem example7L_apply (x y : ℝ) :
    example7L x y = ((|x| + |x ^ 2 - 2| + x * y - |y| - |y ^ 2 - 2| : ℝ) : EReal) :=
  rfl

/-- `example7L` is `2`-weakly convex in the first variable and `2`-weakly concave in the second
variable. -/
theorem example7_weaklyConvex_concave :
    (∀ y : ℝ, IsRhoWeaklyConvex 2 (fun x ↦ example7L x y)) ∧
      (∀ x : ℝ, IsRhoWeaklyConvex 2 (fun y ↦ -example7L x y)) := by
  have hbase := example1_isRhoWeaklyConvex (-Real.sqrt 2) (Real.sqrt 2)
  have hbase' : IsRhoWeaklyConvex 2 (fun t : ℝ ↦ ((|t ^ 2 - 2| : ℝ) : EReal)) := by
    have heq : (fun t : ℝ ↦ ((|t ^ 2 - 2| : ℝ) : EReal)) =
        fun t : ℝ ↦ ((|(t - (-Real.sqrt 2)) * (t - Real.sqrt 2)| : ℝ) : EReal) := by
      ext t
      have hmul : (t - -Real.sqrt 2) * (t - Real.sqrt 2) = t ^ 2 - 2 := by
        calc (t - -Real.sqrt 2) * (t - Real.sqrt 2)
            = t ^ 2 - (Real.sqrt 2) ^ 2 := by ring
          _ = t ^ 2 - 2 := by rw [Real.sq_sqrt (by norm_num)]
      rw [hmul]
    rwa [heq]
  constructor
  · intro y
    have hfun : (fun x : ℝ ↦ example7L x y) =
        fun x : ℝ ↦ ((|x ^ 2 - 2| + (|x| + y * x + (-|y| - |y ^ 2 - 2|)) : ℝ) : EReal) := by
      ext x; simp only [example7L_apply]; congr 1; ring
    rw [hfun]
    exact isRhoWeaklyConvex_coe_add_convexOn (by norm_num) hbase'
      (convexOn_abs_add_affine y (-|y| - |y ^ 2 - 2|))
  · intro x
    have hfun : (fun y : ℝ ↦ -example7L x y) =
        fun y : ℝ ↦ ((|y ^ 2 - 2| + (|y| + (-x) * y + (-|x| - |x ^ 2 - 2|)) : ℝ) : EReal) := by
      ext y; simp only [example7L_apply, ← EReal.coe_neg]; congr 1; ring
    rw [hfun]
    exact isRhoWeaklyConvex_coe_add_convexOn (by norm_num) hbase'
      (convexOn_abs_add_affine (-x) (-|x| - |x ^ 2 - 2|))

/-- Verification of the step-size inequality, contraction constant `A ∈ (0.005, 0.007)`, and
exact local radius `R ∈ (0.44, 0.46)` for `τ = 1/4, σ = 7/20, θ = 1, ρ = 2, μ = 9/10, ‖L‖ = 1`.
-/
theorem example7_params_bounds :
    let τ : ℝ := 1 / 4
    let σ : ℝ := 7 / 20
    let θ : ℝ := 1
    let ρ : ℝ := 2
    let μ : ℝ := 9 / 10
    let normL : ℝ := 1
    let A : ℝ := min ((1 - Real.sqrt (σ * τ) * normL) / (2 * τ))
      ((1 - σ * ρ - θ * Real.sqrt (σ * τ) * normL) / (2 * σ))
    let R : ℝ := μ / (max (1 / (2 * σ)) (1 / (2 * τ)) - A)
    (σ * ρ + θ * Real.sqrt (σ * τ) * normL < 1) ∧
      (0.005 < A ∧ A < 0.007) ∧ (0.44 < R ∧ R < 0.46) := by
  intro τ σ θ ρ μ normL A R
  set s := Real.sqrt (σ * τ)
  have hsq_lo : (0.2955 : ℝ) < s :=
    Real.lt_sqrt_of_sq_lt (by rw [show σ = 7 / 20 from rfl, show τ = 1 / 4 from rfl]; norm_num)
  have hsq_hi : s < 0.296 := by
    dsimp only [s]; rw [Real.sqrt_lt' (by norm_num),
      show σ = 7 / 20 from rfl, show τ = 1 / 4 from rfl]; norm_num
  have hstep : σ * ρ + θ * s * normL < 1 := by
    dsimp only [σ, ρ, θ, normL]; linarith
  have hmin : A = (1 - σ * ρ - θ * s * normL) / (2 * σ) := by
    dsimp only [A]
    change min ((1 - s * normL) / (2 * τ)) ((1 - σ * ρ - θ * s * normL) / (2 * σ)) = _
    refine min_eq_right ?_
    rw [div_le_div_iff₀ (by dsimp only [σ]; positivity) (by dsimp only [τ]; positivity)]
    dsimp only [τ, σ, θ, ρ, normL]
    linarith
  have hA_lo : 0.005 < A := by
    rw [hmin, lt_div_iff₀ (by dsimp only [σ]; positivity)]
    dsimp only [σ, ρ, θ, normL]; linarith
  have hA_hi : A < 0.007 := by
    rw [hmin, div_lt_iff₀ (by dsimp only [σ]; positivity)]
    dsimp only [σ, ρ, θ, normL]; linarith
  have hmax : max (1 / (2 * σ)) (1 / (2 * τ)) = 2 := by
    norm_num [σ, τ]
  have hR_eq : R = μ / (2 - A) := by dsimp only [R]; rw [hmax]
  have hden_pos : 0 < 2 - A := by linarith
  have hR_lo : 0.44 < R := by
    rw [hR_eq, lt_div_iff₀ hden_pos]; dsimp only [μ]; nlinarith
  have hR_hi : R < 0.46 := by
    rw [hR_eq, div_lt_iff₀ hden_pos]; dsimp only [μ]; nlinarith
  exact ⟨hstep, ⟨hA_lo, hA_hi⟩, ⟨hR_lo, hR_hi⟩⟩

end InfSharpModels

/-! ### Subsection 7.2: Least-squares and weakly convex norm-squared models -/

section NormSqModels

/-- Fenchel conjugate of the shifted half-squared-norm `w ↦ ‖w - b‖² / 2` on a real inner
product space `Y`. -/
theorem fenchelConjugate_half_norm_sq_sub {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] (b y : Y) :
    TauCeti.fenchelConjugate (innerₗ Y) (fun w : Y ↦ ((‖w - b‖ ^ 2 / 2 : ℝ) : EReal)) y =
      ((‖y‖ ^ 2 / 2 + ⟪y, b⟫_ℝ : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  refine le_antisymm (iSup_le fun w ↦ ?_) (le_iSup_of_le (b + y) ?_)
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖(w - b) - y‖ ^ 2 / 2 := by positivity
    have hid : ‖(w - b) - y‖ ^ 2 / 2 =
        (‖y‖ ^ 2 / 2 + ⟪y, b⟫_ℝ) - (⟪y, w⟫_ℝ - ‖w - b‖ ^ 2 / 2) := by
      rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_comm w y,
        real_inner_comm b y]
      ring
    linarith
  · rw [add_sub_cancel_left, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_right,
      real_inner_self_eq_norm_sq]
    linarith

/-- Explicit proximal operator of `w ↦ ‖w - b‖² / 2` on a real inner product space `Y` for
`0 < τ`. -/
theorem proximalMap_half_norm_sq_sub {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : Y) {τ : ℝ≥0} (hτ : 0 < τ) (y₀ : Y) :
    TauCeti.proximalMap (fun w : Y ↦ ((‖w - b‖ ^ 2 / 2 : ℝ) : EReal)) τ y₀ =
      (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • b) := by
  let φ : Y → EReal := fun w ↦ ((‖w - b‖ ^ 2 / 2 : ℝ) : EReal)
  let p : Y := (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • b)
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have h1τ : (1 + (τ : ℝ)) ≠ 0 := by positivity
  have hp_sub : p - b = (1 + (τ : ℝ))⁻¹ • (y₀ - b) := by
    calc p - b
        = (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • b) - (1 + (τ : ℝ))⁻¹ • ((1 + (τ : ℝ)) • b) := by
          rw [smul_smul, inv_mul_cancel₀ h1τ, one_smul]
      _ = (1 + (τ : ℝ))⁻¹ • (y₀ - b) := by
          rw [← smul_sub, add_smul, one_smul]; congr 1; abel
  have hid (w : Y) : ‖w - b‖ ^ 2 / 2 + ‖y₀ - w‖ ^ 2 / (2 * (τ : ℝ)) =
      ‖y₀ - b‖ ^ 2 / (2 * (1 + (τ : ℝ))) + (1 + (τ : ℝ)) / (2 * (τ : ℝ)) * ‖w - p‖ ^ 2 := by
    have hcomp := TauCeti.norm_sq_div_two_add_norm_sub_sq_div hτ_pos.ne' h1τ (y₀ - b) (w - b)
    have hsub1 : (y₀ - b) - (w - b) = y₀ - w := by abel
    have hsub2 : (w - b) - (1 + (τ : ℝ))⁻¹ • (y₀ - b) = w - p := by
      rw [← hp_sub]; abel
    rwa [hsub1, hsub2] at hcomp
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent φ τ y₀ := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top y₀ p, fun z _ ↦ ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm]
    change (((‖p - b‖ ^ 2 / 2 : ℝ) : EReal) + ((‖y₀ - p‖ ^ 2 / (2 * τ) : ℝ) : EReal)) ≤
      ((‖z - b‖ ^ 2 / 2 : ℝ) : EReal) + ((‖y₀ - z‖ ^ 2 / (2 * τ) : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hid p, hid z, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have huniq : ∀ q ∈ TauCeti.moreauYosidaResolvent φ τ y₀, q = p := by
    intro q hq
    rw [TauCeti.mem_moreauYosidaResolvent_iff] at hq
    have hle := hq.2 p (edist_ne_top y₀ p)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, dist_eq_norm] at hle
    change (((‖q - b‖ ^ 2 / 2 : ℝ) : EReal) + ((‖y₀ - q‖ ^ 2 / (2 * τ) : ℝ) : EReal)) ≤
      ((‖p - b‖ ^ 2 / 2 : ℝ) : EReal) + ((‖y₀ - p‖ ^ 2 / (2 * τ) : ℝ) : EReal) at hle
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hid q, hid p, sub_self,
      norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hle
    have hc_pos : 0 < (1 + (τ : ℝ)) / (2 * (τ : ℝ)) := by positivity
    have hnorm : ‖q - p‖ = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg ‖q - p‖]) (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  exact huniq _ (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_mem⟩)

/-- Explicit proximal operator of the Fenchel conjugate of `w ↦ ‖w - b‖² / 2` on a real inner
product space `Y` for `0 < τ`. -/
theorem proximalMap_conjugate_half_norm_sq_sub {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (b : Y) {τ : ℝ≥0} (hτ : 0 < τ) (y₀ : Y) :
    TauCeti.proximalMap
        (TauCeti.fenchelConjugate (innerₗ Y) (fun w : Y ↦ ((‖w - b‖ ^ 2 / 2 : ℝ) : EReal)))
        τ y₀ =
      (1 + (τ : ℝ))⁻¹ • (y₀ - (τ : ℝ) • b) := by
  let φc := TauCeti.fenchelConjugate (innerₗ Y) (fun w : Y ↦ ((‖w - b‖ ^ 2 / 2 : ℝ) : EReal))
  let ψ : Y → EReal := fun w ↦ ((‖w - (-b)‖ ^ 2 / 2 : ℝ) : EReal)
  have hshift : (fun w : Y ↦ ((‖w - (-b)‖ ^ 2 / 2 + (-(‖b‖ ^ 2 / 2)) : ℝ) : EReal)) = φc := by
    ext w
    dsimp only [φc]
    rw [fenchelConjugate_half_norm_sq_sub]
    congr 1
    rw [sub_neg_eq_add, norm_add_sq_real]
    ring
  have hres : TauCeti.moreauYosidaResolvent φc τ y₀ = TauCeti.moreauYosidaResolvent ψ τ y₀ := by
    rw [← hshift]
    exact moreauYosidaResolvent_coe_add_const (fun w ↦ ‖w - (-b)‖ ^ 2 / 2) (-(‖b‖ ^ 2 / 2)) τ y₀
  have hprox_sub := proximalMap_half_norm_sq_sub (-b) hτ y₀
  have hsmul :
      (1 + (τ : ℝ))⁻¹ • (y₀ + (τ : ℝ) • (-b)) = (1 + (τ : ℝ))⁻¹ • (y₀ - (τ : ℝ) • b) := by
    rw [smul_neg, ← sub_eq_add_neg]
  rw [hsmul] at hprox_sub
  let p : Y := (1 + (τ : ℝ))⁻¹ • (y₀ - (τ : ℝ) • b)
  change TauCeti.proximalMap φc τ y₀ = p
  rw [TauCeti.proximalMap_def, hres, ← TauCeti.proximalMap_def]
  exact hprox_sub

/-- `x ↦ |‖x‖² - c|` is `2`-weakly convex on any real inner product space `X`. -/
theorem isRhoWeaklyConvex_abs_norm_sq_sub {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (c : ℝ) :
    IsRhoWeaklyConvex 2 (fun x : X ↦ ((|‖x‖ ^ 2 - c| : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num),
    NonsmoothOptimization.isWeaklyConvex_iff]
  have hrew : (fun x : X ↦ |‖x‖ ^ 2 - c| + 2 / 2 * ‖x‖ ^ 2) =
      fun x : X ↦ max (2 * ‖x‖ ^ 2 - c) c := by
    ext x
    rw [div_self two_ne_zero, one_mul]
    rcases le_total c (‖x‖ ^ 2) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith)]
      ring
  rw [hrew]
  refine ConvexOn.sup ?_ (convexOn_const c convex_univ)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left
    (convexOn_norm_sq.2 (mem_univ x) (mem_univ y) ha hb hab) (by norm_num : (0 : ℝ) ≤ 2)
  simp only [smul_eq_mul] at h2
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith

/-- Explicit closed-form proximal operator of `x ↦ |‖x‖² - c|` (`c > 0`, `0 < σ`, `2σ < 1`)
on any real inner product space `X`. -/
theorem proximalMap_abs_norm_sq_sub {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {c : ℝ} (hc : 0 < c) {σ : ℝ≥0} (hσ : 0 < σ) (h2σ : 2 * (σ : ℝ) < 1) (z : X) :
    TauCeti.proximalMap (fun x : X ↦ ((|‖x‖ ^ 2 - c| : ℝ) : EReal)) σ z =
      if (1 + 2 * (σ : ℝ)) ^ 2 * c < ‖z‖ ^ 2 then (1 + 2 * (σ : ℝ))⁻¹ • z
      else if (1 - 2 * (σ : ℝ)) ^ 2 * c ≤ ‖z‖ ^ 2 then (Real.sqrt c / ‖z‖) • z
      else (1 - 2 * (σ : ℝ))⁻¹ • z := by
  let φ : X → EReal := fun x ↦ ((|‖x‖ ^ 2 - c| : ℝ) : EReal)
  let s : ℝ := σ
  have hs_pos : 0 < s := NNReal.coe_pos.mpr hσ
  have h1m2s_pos : 0 < 1 - 2 * s := sub_pos.mpr h2σ
  have h1p2s_pos : 0 < 1 + 2 * s := by positivity
  let p : X :=
    if (1 + 2 * s) ^ 2 * c < ‖z‖ ^ 2 then (1 + 2 * s)⁻¹ • z
    else if (1 - 2 * s) ^ 2 * c ≤ ‖z‖ ^ 2 then (Real.sqrt c / ‖z‖) • z
    else (1 - 2 * s)⁻¹ • z
  have hp_scale : ∃ α : ℝ, 0 ≤ α ∧ p = α • z := by
    dsimp only [p]
    split_ifs
    · exact ⟨(1 + 2 * s)⁻¹, by positivity, rfl⟩
    · exact ⟨Real.sqrt c / ‖z‖, by positivity, rfl⟩
    · exact ⟨(1 - 2 * s)⁻¹, by positivity, rfl⟩
  have hp_lower : ∀ x : X,
      (1 - 2 * s) / (2 * s) * (‖x‖ - ‖p‖) ^ 2 + (‖z‖ * ‖x‖ - ⟪z, x⟫_ℝ) / s ≤
        (|‖x‖ ^ 2 - c| + ‖z - x‖ ^ 2 / (2 * s)) - (|‖p‖ ^ 2 - c| + ‖z - p‖ ^ 2 / (2 * s)) := by
    intro x
    set d := ‖z‖; set r := ‖x‖; set r₀ := ‖p‖
    obtain ⟨α, hα, hp_eq⟩ := hp_scale
    have hr₀_eq : r₀ = α * d := by
      rw [show r₀ = ‖p‖ from rfl, hp_eq, norm_smul, Real.norm_of_nonneg hα]
    have hzp : ‖z - p‖ ^ 2 = (d - r₀) ^ 2 := by
      have hsub : z - p = (1 - α) • z := by rw [hp_eq, sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hr₀_eq]; ring
    have hzx : ‖z - x‖ ^ 2 = (d - r) ^ 2 + 2 * (d * r - ⟪z, x⟫_ℝ) := by
      rw [norm_sub_sq_real]; change d ^ 2 - 2 * ⟪z, x⟫_ℝ + r ^ 2 = _; ring
    have hsplit : (‖z - x‖ ^ 2 - ‖z - p‖ ^ 2) / (2 * s) =
        ((d - r) ^ 2 - (d - r₀) ^ 2) / (2 * s) + (d * r - ⟪z, x⟫_ℝ) / s := by
      rw [hzp, hzx]; field_simp; ring
    suffices h1d : (1 - 2 * s) / (2 * s) * (r - r₀) ^ 2 ≤
        |r ^ 2 - c| - |r₀ ^ 2 - c| + ((d - r) ^ 2 - (d - r₀) ^ 2) / (2 * s) by
      linarith [hsplit, (sub_div (‖z - x‖ ^ 2) (‖z - p‖ ^ 2) (2 * s)).symm,
        (sub_div ((d - r) ^ 2) ((d - r₀) ^ 2) (2 * s)).symm]
    by_cases h1 : (1 + 2 * s) ^ 2 * c < d ^ 2
    · have hp1 : p = (1 + 2 * s)⁻¹ • z := by
        change (if (1 + 2 * s) ^ 2 * c < d ^ 2 then (1 + 2 * s)⁻¹ • z
          else if (1 - 2 * s) ^ 2 * c ≤ d ^ 2 then (Real.sqrt c / d) • z
          else (1 - 2 * s)⁻¹ • z) = _
        simp only [h1, ↓reduceIte]
      have hr₀1 : r₀ = (1 + 2 * s)⁻¹ * d := by
        rw [show r₀ = ‖p‖ from rfl, hp1, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hrc : c < r₀ ^ 2 := by
        rw [hr₀1, mul_pow, inv_pow, ← div_eq_inv_mul, lt_div_iff₀ (pow_pos h1p2s_pos 2)]
        linarith
      have hid1 : (r ^ 2 - c) - (r₀ ^ 2 - c) + ((d - r) ^ 2 - (d - r₀) ^ 2) / (2 * s) =
          (1 + 2 * s) / (2 * s) * (r - r₀) ^ 2 := by
        rw [hr₀1]; field_simp; ring
      have hmono : (1 - 2 * s) / (2 * s) * (r - r₀) ^ 2 ≤ (1 + 2 * s) / (2 * s) * (r - r₀) ^ 2 :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
          (sq_nonneg _)
      rw [abs_of_pos (sub_pos.mpr hrc)]
      linarith [le_abs_self (r ^ 2 - c)]
    · by_cases h2 : (1 - 2 * s) ^ 2 * c ≤ d ^ 2
      · have hp2 : p = (Real.sqrt c / d) • z := by
          change (if (1 + 2 * s) ^ 2 * c < d ^ 2 then (1 + 2 * s)⁻¹ • z
            else if (1 - 2 * s) ^ 2 * c ≤ d ^ 2 then (Real.sqrt c / d) • z
            else (1 - 2 * s)⁻¹ • z) = _
          simp only [h1, h2, ↓reduceIte]
        have hd_pos : 0 < d := by
          have hpos_sq : 0 < d ^ 2 := lt_of_lt_of_le (mul_pos (pow_pos h1m2s_pos 2) hc) h2
          exact lt_of_le_of_ne (norm_nonneg z) (fun h ↦ by rw [← h] at hpos_sq; norm_num at hpos_sq)
        have hr₀2 : r₀ = Real.sqrt c := by
          rw [show r₀ = ‖p‖ from rfl, hp2, norm_smul, Real.norm_of_nonneg (by positivity)]
          change Real.sqrt c / d * d = Real.sqrt c
          exact div_mul_cancel₀ _ hd_pos.ne'
        have hrc0 : r₀ ^ 2 - c = 0 := by rw [hr₀2, Real.sq_sqrt hc.le, sub_self]
        have hd_lo : (1 - 2 * s) * Real.sqrt c ≤ d := by
          rw [← Real.sqrt_sq h1m2s_pos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_iff]
          exact ⟨norm_nonneg z, h2⟩
        have hd_hi : d ≤ (1 + 2 * s) * Real.sqrt c := by
          have hle := le_of_not_gt h1
          rw [← Real.sqrt_sq h1p2s_pos.le, ← Real.sqrt_mul (sq_nonneg _),
            ← Real.sqrt_sq (show 0 ≤ d from norm_nonneg z)]
          exact Real.sqrt_le_sqrt hle
        rw [hrc0, hr₀2, abs_zero, sub_zero]
        rcases le_total (Real.sqrt c) r with hr | hr
        · have hrc_nn : 0 ≤ r ^ 2 - c := by
            have : (Real.sqrt c) ^ 2 ≤ r ^ 2 :=
              sq_le_sq' (by linarith [Real.sqrt_nonneg c]) hr
            linarith [Real.sq_sqrt hc.le]
          rw [abs_of_nonneg hrc_nn]
          have hid2 : (r ^ 2 - c) + ((d - r) ^ 2 - (d - Real.sqrt c) ^ 2) / (2 * s) -
              (1 - 2 * s) / (2 * s) * (r - Real.sqrt c) ^ 2 =
              2 * (r - Real.sqrt c) ^ 2 + ((1 + 2 * s) * Real.sqrt c - d) / s *
                (r - Real.sqrt c) := by
            field_simp; ring_nf; simp only [Real.sq_sqrt hc.le]; ring
          have hpos2 : 0 ≤ 2 * (r - Real.sqrt c) ^ 2 +
              ((1 + 2 * s) * Real.sqrt c - d) / s * (r - Real.sqrt c) :=
            add_nonneg (by positivity)
              (mul_nonneg (div_nonneg (sub_nonneg.mpr hd_hi) hs_pos.le) (sub_nonneg.mpr hr))
          linarith
        · have hrc_np : r ^ 2 - c ≤ 0 := by
            have : r ^ 2 ≤ (Real.sqrt c) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hr 2
            linarith [Real.sq_sqrt hc.le]
          rw [abs_of_nonpos hrc_np]
          have hid2 : -(r ^ 2 - c) + ((d - r) ^ 2 - (d - Real.sqrt c) ^ 2) / (2 * s) -
              (1 - 2 * s) / (2 * s) * (r - Real.sqrt c) ^ 2 =
              (d - (1 - 2 * s) * Real.sqrt c) / s * (Real.sqrt c - r) := by
            field_simp; ring_nf; simp only [Real.sq_sqrt hc.le]; ring
          have hpos2 : 0 ≤ (d - (1 - 2 * s) * Real.sqrt c) / s * (Real.sqrt c - r) :=
            mul_nonneg (div_nonneg (sub_nonneg.mpr hd_lo) hs_pos.le) (sub_nonneg.mpr hr)
          linarith
      · have hp3 : p = (1 - 2 * s)⁻¹ • z := by
          change (if (1 + 2 * s) ^ 2 * c < d ^ 2 then (1 + 2 * s)⁻¹ • z
            else if (1 - 2 * s) ^ 2 * c ≤ d ^ 2 then (Real.sqrt c / d) • z
            else (1 - 2 * s)⁻¹ • z) = _
          simp only [h1, h2, ↓reduceIte]
        have hr₀3 : r₀ = (1 - 2 * s)⁻¹ * d := by
          rw [show r₀ = ‖p‖ from rfl, hp3, norm_smul, Real.norm_of_nonneg (by positivity)]
        have hlt_sq : d ^ 2 < (1 - 2 * s) ^ 2 * c := lt_of_not_ge h2
        have hrc : r₀ ^ 2 < c := by
          rw [hr₀3, mul_pow, inv_pow, ← div_eq_inv_mul, div_lt_iff₀ (pow_pos h1m2s_pos 2)]
          linarith [hlt_sq]
        have hid3 : (c - r ^ 2) - (c - r₀ ^ 2) + ((d - r) ^ 2 - (d - r₀) ^ 2) / (2 * s) =
            (1 - 2 * s) / (2 * s) * (r - r₀) ^ 2 := by
          rw [hr₀3]; field_simp; ring
        rw [abs_of_neg (sub_neg.mpr hrc), neg_sub]
        linarith [neg_le_abs (r ^ 2 - c)]
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent φ σ z := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff]
    refine ⟨edist_ne_top z p, fun x _ ↦ ?_⟩
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm]
    change (((|‖p‖ ^ 2 - c| : ℝ) : EReal) + ((‖z - p‖ ^ 2 / (2 * s) : ℝ) : EReal)) ≤
      ((|‖x‖ ^ 2 - c| : ℝ) : EReal) + ((‖z - x‖ ^ 2 / (2 * s) : ℝ) : EReal)
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcs : 0 ≤ ‖z‖ * ‖x‖ - ⟪z, x⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm z x)
    have hnn : 0 ≤ (1 - 2 * s) / (2 * s) * (‖x‖ - ‖p‖) ^ 2 + (‖z‖ * ‖x‖ - ⟪z, x⟫_ℝ) / s :=
      add_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (div_nonneg hcs hs_pos.le)
    linarith [hp_lower x]
  have huniq : ∀ q ∈ TauCeti.moreauYosidaResolvent φ σ z, q = p := by
    intro q hq
    rw [TauCeti.mem_moreauYosidaResolvent_iff] at hq
    have hle := hq.2 p (edist_ne_top z p)
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hσ, dist_eq_norm, dist_eq_norm] at hle
    change (((|‖q‖ ^ 2 - c| : ℝ) : EReal) + ((‖z - q‖ ^ 2 / (2 * s) : ℝ) : EReal)) ≤
      ((|‖p‖ ^ 2 - c| : ℝ) : EReal) + ((‖z - p‖ ^ 2 / (2 * s) : ℝ) : EReal) at hle
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hcs : 0 ≤ ‖z‖ * ‖q‖ - ⟪z, q⟫_ℝ := sub_nonneg.mpr (real_inner_le_norm z q)
    have hcomb := (hp_lower q).trans (sub_nonpos.mpr hle)
    have hc1 : 0 < (1 - 2 * s) / (2 * s) := by positivity
    have hnorm_eq : ‖q‖ = ‖p‖ := by
      have hsq0 : (‖q‖ - ‖p‖) ^ 2 = 0 := by
        nlinarith [div_nonneg hcs hs_pos.le, sq_nonneg (‖q‖ - ‖p‖)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hinner_eq : ⟪z, q⟫_ℝ = ‖z‖ * ‖q‖ := by
      have hdiv0 : (‖z‖ * ‖q‖ - ⟪z, q⟫_ℝ) / s = 0 :=
        le_antisymm (by nlinarith [mul_nonneg hc1.le (sq_nonneg (‖q‖ - ‖p‖))])
          (div_nonneg hcs hs_pos.le)
      have h0 : ‖z‖ * ‖q‖ - ⟪z, q⟫_ℝ = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right hs_pos.ne'
      linarith
    obtain ⟨α, hα, hp_eq⟩ := hp_scale
    have hqp_inner : ⟪q, p⟫_ℝ = ‖p‖ ^ 2 := by
      have hp_norm : ‖p‖ = α * ‖z‖ := by rw [hp_eq, norm_smul, Real.norm_of_nonneg hα]
      calc ⟪q, p⟫_ℝ = α * ⟪q, z⟫_ℝ := by rw [hp_eq, real_inner_smul_right]
        _ = α * (‖z‖ * ‖q‖) := by rw [real_inner_comm, hinner_eq]
        _ = ‖p‖ ^ 2 := by rw [hnorm_eq, ← mul_assoc, ← hp_norm, sq]
    have hdiff : ‖q - p‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hnorm_eq, hqp_inner]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  exact huniq _ (TauCeti.proximalMap_mem_of_nonempty ⟨p, hp_mem⟩)

/-- Global `√c`-sharpness of `x ↦ |‖x‖² - c|` (`c > 0`) on any nontrivial normed space `X`. -/
theorem abs_norm_sq_sub_sharp {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] {c : ℝ} (hc : 0 < c) :
    let S : Set X := {x : X | ‖x‖ ^ 2 = c}
    S.Nonempty ∧ ∀ x : X, Real.sqrt c * Metric.infDist x S ≤ |‖x‖ ^ 2 - c| := by
  intro S
  obtain ⟨u, hu⟩ := exists_ne (0 : X)
  have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hs₀ : (Real.sqrt c / ‖u‖) • u ∈ S := by
    change ‖(Real.sqrt c / ‖u‖) • u‖ ^ 2 = c
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_norm,
      Real.sq_sqrt hc.le]
  have hS : S.Nonempty := ⟨_, hs₀⟩
  refine ⟨hS, fun x ↦ ?_⟩
  have hdist : Metric.infDist x S ≤ |‖x‖ - Real.sqrt c| := by
    by_cases hx : x = 0
    · rw [hx, norm_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg c)]
      have hle := Metric.infDist_le_dist_of_mem (x := (0 : X)) hs₀
      rw [dist_zero_left] at hle
      have hnorm : ‖(Real.sqrt c / ‖u‖) • u‖ = Real.sqrt c := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu_norm]
      rwa [hnorm] at hle
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : X := (Real.sqrt c / ‖x‖) • x
      have hy : y ∈ S := by
        change ‖(Real.sqrt c / ‖x‖) • x‖ ^ 2 = c
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx_pos.ne',
          Real.sq_sqrt hc.le]
      have hle := Metric.infDist_le_dist_of_mem (x := x) hy
      have hdist_y : dist x y = |‖x‖ - Real.sqrt c| := by
        rw [dist_eq_norm]
        have hsub : x - y = (1 - Real.sqrt c / ‖x‖) • x := by
          dsimp only [y]; rw [sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs,
          show |1 - Real.sqrt c / ‖x‖| * ‖x‖ = |‖x‖ - Real.sqrt c| by
            rw [← abs_of_pos hx_pos, ← abs_mul, abs_of_pos hx_pos]
            congr 1; field_simp]
      rwa [hdist_y] at hle
  have hmul : Real.sqrt c * Metric.infDist x S ≤ (‖x‖ + Real.sqrt c) * |‖x‖ - Real.sqrt c| :=
    mul_le_mul (by linarith [norm_nonneg x]) hdist Metric.infDist_nonneg (by positivity)
  have heq : (‖x‖ + Real.sqrt c) * |‖x‖ - Real.sqrt c| = |‖x‖ ^ 2 - c| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + Real.sqrt c), ← abs_mul]
    congr 1
    rw [show (‖x‖ + Real.sqrt c) * (‖x‖ - Real.sqrt c) = ‖x‖ ^ 2 - (Real.sqrt c) ^ 2 by ring,
      Real.sq_sqrt hc.le]
  exact hmul.trans_eq heq

end NormSqModels

/-! ### Subsection 7.3: Discrete 2D Gradient, Divergence, Isotropic TV, and TV Models -/

section DiscreteTV

/-- Discrete 2D forward gradient `∇ : ℝ^{n×n} → ℝ^{n×n×2}` with zero boundary padding. -/
def discreteGrad (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 fun ijk : Fin n × Fin n × Fin 2 ↦
        if ijk.2.2 = 0 then
          if h : ijk.1.val + 1 < n then
            u.ofLp (⟨ijk.1.val + 1, h⟩, ijk.2.1) - u.ofLp (ijk.1, ijk.2.1)
          else 0
        else
          if h : ijk.2.1.val + 1 < n then
            u.ofLp (ijk.1, ⟨ijk.2.1.val + 1, h⟩) - u.ofLp (ijk.1, ijk.2.1)
          else 0
      map_add' := fun u v ↦ by
        ext ijk
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun r u ↦ by
        ext ijk
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs <;> ring }

/-- Definitional formula for `discreteGrad`. -/
theorem discreteGrad_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n × Fin n)) :
    discreteGrad n u = WithLp.toLp 2 fun ijk : Fin n × Fin n × Fin 2 ↦
      if ijk.2.2 = 0 then
        if h : ijk.1.val + 1 < n then
          u.ofLp (⟨ijk.1.val + 1, h⟩, ijk.2.1) - u.ofLp (ijk.1, ijk.2.1)
        else 0
      else
        if h : ijk.2.1.val + 1 < n then
          u.ofLp (ijk.1, ⟨ijk.2.1.val + 1, h⟩) - u.ofLp (ijk.1, ijk.2.1)
        else 0 :=
  rfl

/-- Coordinate evaluation of `discreteGrad`. -/
@[simp, grind =]
theorem discreteGrad_apply (n : ℕ) (u : EuclideanSpace ℝ (Fin n × Fin n))
    (ijk : Fin n × Fin n × Fin 2) :
    (discreteGrad n u).ofLp ijk =
      if ijk.2.2 = 0 then
        if h : ijk.1.val + 1 < n then
          u.ofLp (⟨ijk.1.val + 1, h⟩, ijk.2.1) - u.ofLp (ijk.1, ijk.2.1)
        else 0
      else
        if h : ijk.2.1.val + 1 < n then
          u.ofLp (ijk.1, ⟨ijk.2.1.val + 1, h⟩) - u.ofLp (ijk.1, ijk.2.1)
        else 0 :=
  rfl

/-- Discrete 2D divergence `div : ℝ^{n×n×2} → ℝ^{n×n}`, defined as `-∇*`. -/
def discreteDiv (n : ℕ) :
    EuclideanSpace ℝ (Fin n × Fin n × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n) :=
  -(ContinuousLinearMap.adjoint (discreteGrad n))

/-- Definitional formula for `discreteDiv`. -/
theorem discreteDiv_def (n : ℕ) :
    discreteDiv n = -(ContinuousLinearMap.adjoint (discreteGrad n)) :=
  rfl

/-- Adjoint identity `⟪discreteGrad n u, p⟫ = -⟪u, discreteDiv n p⟫`. -/
theorem inner_discreteGrad_eq_neg_inner_discreteDiv (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n × Fin n))
    (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :
    ⟪discreteGrad n u, p⟫_ℝ = -⟪u, discreteDiv n p⟫_ℝ := by
  rw [discreteDiv_def, neg_apply, inner_neg_right, neg_neg,
    ContinuousLinearMap.adjoint_inner_right]

/-- Coordinate backward-difference formula for `discreteDiv`. -/
@[simp, grind =]
theorem discreteDiv_apply (n : ℕ)
    (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) (i j : Fin n) :
    (discreteDiv n p).ofLp (i, j) =
      ((if i.val + 1 < n then p.ofLp (i, j, 0) else 0) -
        (if 0 < i.val then
          p.ofLp (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j, 0) else 0)) +
      ((if j.val + 1 < n then p.ofLp (i, j, 1) else 0) -
        (if 0 < j.val then
          p.ofLp (i, ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 1) else 0)) := by
  let e : EuclideanSpace ℝ (Fin n × Fin n) := EuclideanSpace.single (i, j) (1 : ℝ)
  have hinner : (discreteDiv n p).ofLp (i, j) = ⟪e, discreteDiv n p⟫_ℝ := by
    simpa [e] using (EuclideanSpace.inner_single_left (i, j) (1 : ℝ) (discreteDiv n p)).symm
  rw [hinner, show ⟪e, discreteDiv n p⟫_ℝ = -⟪discreteGrad n e, p⟫_ℝ by
    rw [inner_discreteGrad_eq_neg_inner_discreteDiv, neg_neg]]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hsum : ∀ i' : Fin n, (∑ jk : Fin n × Fin 2, ⟪(discreteGrad n e) (i', jk.1, jk.2),
      p (i', jk.1, jk.2)⟫_ℝ) =
      ∑ j' : Fin n, ((discreteGrad n e).ofLp (i', j', 0) * p.ofLp (i', j', 0) +
        (discreteGrad n e).ofLp (i', j', 1) * p.ofLp (i', j', 1)) := fun i' ↦ by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Fin.sum_univ_two]
    simp [mul_comm]
  simp_rw [hsum, Finset.sum_add_distrib]
  have he (a b : Fin n) : e.ofLp (a, b) = if a = i ∧ b = j then (1 : ℝ) else 0 := by
    simp [e, PiLp.single_apply, Prod.ext_iff]
  have h0 : (∑ i' : Fin n, ∑ j' : Fin n, (discreteGrad n e).ofLp (i', j', 0) * p.ofLp (i', j', 0)) =
      (if 0 < i.val then
        p.ofLp (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j, 0) else 0) -
      (if i.val + 1 < n then p.ofLp (i, j, 0) else 0) := by
    have hsplit : ∀ i' : Fin n,
        (∑ j' : Fin n, (discreteGrad n e).ofLp (i', j', 0) * p.ofLp (i', j', 0)) =
          (discreteGrad n e).ofLp (i', j, 0) * p.ofLp (i', j, 0) := fun i' ↦
      Finset.sum_eq_single j (fun j' _ hj' ↦ by simp [discreteGrad_apply, he, hj'])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)
    simp_rw [hsplit]
    have hval (i' : Fin n) : (discreteGrad n e).ofLp (i', j, 0) =
        (if i'.val + 1 = i.val then 1 else 0) -
          (if i' = i ∧ i'.val + 1 < n then 1 else 0) := by
      simp only [discreteGrad_apply, ↓reduceIte, he, and_true]
      by_cases hlt : i'.val + 1 < n
      · simp only [hlt, ↓reduceDIte, and_true, Fin.ext_iff]
      · have hne : i'.val + 1 ≠ i.val := by omega
        simp [hlt, hne]
    simp_rw [hval, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    have hprev : (∑ i' : Fin n, if i'.val + 1 = i.val then p.ofLp (i', j, 0) else 0) =
        if 0 < i.val then
          p.ofLp (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩, j, 0) else 0 := by
      split_ifs with hi
      · rw [Finset.sum_eq_single
          (⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ : Fin n)]
        · simp [Nat.sub_add_cancel hi]
        · intro i' _ hne
          have hne_val : i'.val + 1 ≠ i.val := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hne_val]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have : i'.val + 1 ≠ i.val := by omega
        simp [this]
    have hcurr : (∑ i' : Fin n, if i' = i ∧ i'.val + 1 < n then p.ofLp (i', j, 0) else 0) =
        if i.val + 1 < n then p.ofLp (i, j, 0) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [hprev, hcurr]
  have h1 : (∑ i' : Fin n, ∑ j' : Fin n, (discreteGrad n e).ofLp (i', j', 1) * p.ofLp (i', j', 1)) =
      (if 0 < j.val then
        p.ofLp (i, ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 1) else 0) -
      (if j.val + 1 < n then p.ofLp (i, j, 1) else 0) := by
    rw [Finset.sum_comm]
    have hsplit : ∀ j' : Fin n,
        (∑ i' : Fin n, (discreteGrad n e).ofLp (i', j', 1) * p.ofLp (i', j', 1)) =
          (discreteGrad n e).ofLp (i, j', 1) * p.ofLp (i, j', 1) := fun j' ↦
      Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [discreteGrad_apply, he, hi'])
        (fun hmem ↦ absurd (Finset.mem_univ i) hmem)
    simp_rw [hsplit]
    have hval (j' : Fin n) : (discreteGrad n e).ofLp (i, j', 1) =
        (if j'.val + 1 = j.val then 1 else 0) -
          (if j' = j ∧ j'.val + 1 < n then 1 else 0) := by
      have hne10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [discreteGrad_apply, hne10, ↓reduceIte, he, true_and]
      by_cases hlt : j'.val + 1 < n
      · simp only [hlt, ↓reduceDIte, and_true, Fin.ext_iff]
      · have hne : j'.val + 1 ≠ j.val := by omega
        simp [hlt, hne]
    simp_rw [hval, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
    have hprev : (∑ j' : Fin n, if j'.val + 1 = j.val then p.ofLp (i, j', 1) else 0) =
        if 0 < j.val then
          p.ofLp (i, ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, 1) else 0 := by
      split_ifs with hj
      · rw [Finset.sum_eq_single
          (⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ : Fin n)]
        · simp [Nat.sub_add_cancel hj]
        · intro j' _ hne
          have hne_val : j'.val + 1 ≠ j.val := fun h ↦ hne (Fin.ext (by dsimp; omega))
          simp [hne_val]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have : j'.val + 1 ≠ j.val := by omega
        simp [this]
    have hcurr : (∑ j' : Fin n, if j' = j ∧ j'.val + 1 < n then p.ofLp (i, j', 1) else 0) =
        if j.val + 1 < n then p.ofLp (i, j, 1) else 0 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    rw [hprev, hcurr]
  rw [h0, h1]
  ring

private def coordPairCLM (n : ℕ) (i j : Fin n) :
    EuclideanSpace ℝ (Fin n × Fin n × Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ WithLp.toLp 2 fun k : Fin 2 ↦ p.ofLp (i, j, k)
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp }

private lemma norm_coordPairCLM (n : ℕ) (i j : Fin n)
    (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :
    ‖coordPairCLM n i j p‖ =
      Real.sqrt ((p.ofLp (i, j, 0)) ^ 2 + (p.ofLp (i, j, 1)) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [coordPairCLM, Real.norm_eq_abs, sq_abs]

/-- Isotropic discrete total variation norm `∑_{i,j} √(p_{i,j,0}² + p_{i,j,1}²)`. -/
def isotropicTV (n : ℕ) (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) : ℝ :=
  ∑ ij : Fin n × Fin n,
    Real.sqrt ((p.ofLp (ij.1, ij.2, 0)) ^ 2 + (p.ofLp (ij.1, ij.2, 1)) ^ 2)

/-- Definitional formula for `isotropicTV`. -/
theorem isotropicTV_def (n : ℕ) :
    isotropicTV n = fun p ↦ ∑ ij : Fin n × Fin n,
      Real.sqrt ((p.ofLp (ij.1, ij.2, 0)) ^ 2 + (p.ofLp (ij.1, ij.2, 1)) ^ 2) :=
  rfl

/-- Applied formula for `isotropicTV`. -/
@[simp, grind =]
theorem isotropicTV_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :
    isotropicTV n p = ∑ ij : Fin n × Fin n,
      Real.sqrt ((p.ofLp (ij.1, ij.2, 0)) ^ 2 + (p.ofLp (ij.1, ij.2, 1)) ^ 2) :=
  rfl

/-- Dual `ℓ^∞` unit ball `{p | ∀ i j, √(p_{i,j,0}² + p_{i,j,1}²) ≤ 1}` for isotropic TV. -/
def tvDualBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :=
  {p | ∀ i j : Fin n, Real.sqrt ((p.ofLp (i, j, 0)) ^ 2 + (p.ofLp (i, j, 1)) ^ 2) ≤ 1}

/-- Definitional formula for `tvDualBall`. -/
theorem tvDualBall_def (n : ℕ) :
    tvDualBall n =
      {p | ∀ i j : Fin n, Real.sqrt ((p.ofLp (i, j, 0)) ^ 2 + (p.ofLp (i, j, 1)) ^ 2) ≤ 1} :=
  rfl

/-- Membership characterization for `tvDualBall`. -/
@[simp, grind =]
theorem mem_tvDualBall_iff (n : ℕ) (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :
    p ∈ tvDualBall n ↔
      ∀ i j : Fin n, Real.sqrt ((p.ofLp (i, j, 0)) ^ 2 + (p.ofLp (i, j, 1)) ^ 2) ≤ 1 :=
  Iff.rfl

/-- Extended-real indicator function of `tvDualBall n`. -/
def tvDualIndicator (n : ℕ) (p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) : EReal := by
  classical exact if p ∈ tvDualBall n then 0 else ⊤

/-- Definitional formula for `tvDualIndicator`. -/
theorem tvDualIndicator_def (n : ℕ) :
    tvDualIndicator n =
      fun p ↦ by classical exact if p ∈ tvDualBall n then (0 : EReal) else ⊤ :=
  rfl

/-- Value of `tvDualIndicator` inside `tvDualBall n`. -/
@[simp, grind =]
theorem tvDualIndicator_apply_mem {n : ℕ} {p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)}
    (hp : p ∈ tvDualBall n) :
    tvDualIndicator n p = 0 := by
  classical
  simp only [tvDualIndicator, hp, ↓reduceIte]

/-- Value of `tvDualIndicator` outside `tvDualBall n`. -/
@[simp, grind =]
theorem tvDualIndicator_apply_not_mem {n : ℕ} {p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)}
    (hp : p ∉ tvDualBall n) :
    tvDualIndicator n p = ⊤ := by
  classical
  simp only [tvDualIndicator, hp, ↓reduceIte]

/-- `tvDualBall n` is convex. -/
theorem convex_tvDualBall (n : ℕ) : Convex ℝ (tvDualBall n) := by
  have heq : tvDualBall n =
      ⋂ (i : Fin n) (j : Fin n), (coordPairCLM n i j) ⁻¹' Metric.closedBall 0 1 := by
    ext p
    simp [mem_tvDualBall_iff, norm_coordPairCLM]
  rw [heq]
  exact convex_iInter fun i ↦ convex_iInter fun j ↦
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).linear_preimage
      (coordPairCLM n i j).toLinearMap

/-- `tvDualBall n` is closed. -/
theorem isClosed_tvDualBall (n : ℕ) : IsClosed (tvDualBall n) := by
  have heq : tvDualBall n =
      ⋂ (i : Fin n) (j : Fin n), (coordPairCLM n i j) ⁻¹' Metric.closedBall 0 1 := by
    ext p
    simp [mem_tvDualBall_iff, norm_coordPairCLM]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    Metric.isClosed_closedBall.preimage (coordPairCLM n i j).continuous

/-- `tvDualIndicator n` is proper. -/
theorem isProper_tvDualIndicator (n : ℕ) : TauCeti.IsProper (tvDualIndicator n) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun p ↦ ?_, ⟨0, ?_⟩⟩
  · by_cases hp : p ∈ tvDualBall n
    · simp [hp]
    · simp [hp]
  · have h0 : (0 : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) ∈ tvDualBall n := by
      simp [mem_tvDualBall_iff]
    simp [h0]

/-- `tvDualIndicator n` has a convex real epigraph. -/
theorem convex_epigraph_tvDualIndicator (n : ℕ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2) × ℝ |
      tvDualIndicator n p.1 ≤ p.2} := by
  intro ⟨p₁, r₁⟩ hp₁ ⟨p₂, r₂⟩ hp₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp₁ hp₂ ⊢
  have hm₁ : p₁ ∈ tvDualBall n := by
    by_contra hnot
    rw [tvDualIndicator_apply_not_mem hnot] at hp₁
    exact (not_le_of_gt (EReal.coe_lt_top r₁)) hp₁
  have hm₂ : p₂ ∈ tvDualBall n := by
    by_contra hnot
    rw [tvDualIndicator_apply_not_mem hnot] at hp₂
    exact (not_le_of_gt (EReal.coe_lt_top r₂)) hp₂
  rw [tvDualIndicator_apply_mem hm₁, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₁
  rw [tvDualIndicator_apply_mem hm₂, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hp₂
  rw [tvDualIndicator_apply_mem ((convex_tvDualBall n) hm₁ hm₂ ha hb hab), ← EReal.coe_zero,
    EReal.coe_le_coe_iff]
  nlinarith

/-- `tvDualIndicator n` is lower semicontinuous. -/
theorem lowerSemicontinuous_tvDualIndicator (n : ℕ) :
    LowerSemicontinuous (tvDualIndicator n) := by
  classical
  have heq : tvDualIndicator n = fun p ↦ if p ∈ tvDualBall n then (0 : EReal) else ⊤ := by
    ext p
    by_cases hp : p ∈ tvDualBall n <;> simp [hp]
  rw [heq]
  exact lowerSemicontinuous_indicator_of_isClosed (isClosed_tvDualBall n)

/-- The Fenchel conjugate of `tvDualIndicator n` is `isotropicTV n`. -/
theorem fenchelConjugate_tvDualIndicator (n : ℕ)
    (q : EuclideanSpace ℝ (Fin n × Fin n × Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n × Fin n × Fin 2)))
        (tvDualIndicator n) q =
      ((isotropicTV n q : ℝ) : EReal) := by
  rw [fenchelConjugate_innerₗ_eq_iSup]
  have hinner : ∀ p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2),
      ⟪q, p⟫_ℝ = ∑ ij : Fin n × Fin n, ⟪coordPairCLM n ij.1 ij.2 q, coordPairCLM n ij.1 ij.2 p⟫_ℝ :=
    fun p ↦ by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [coordPairCLM]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · by_cases hp : p ∈ tvDualBall n
    · rw [tvDualIndicator_apply_mem hp, sub_zero, EReal.coe_le_coe_iff, hinner p,
        isotropicTV_apply]
      refine Finset.sum_le_sum fun ij _ ↦ ?_
      have hcs := real_inner_le_norm (coordPairCLM n ij.1 ij.2 q) (coordPairCLM n ij.1 ij.2 p)
      have hnorm_p : ‖coordPairCLM n ij.1 ij.2 p‖ ≤ 1 := by
        rw [norm_coordPairCLM]; exact hp ij.1 ij.2
      rw [← norm_coordPairCLM n ij.1 ij.2 q]
      exact hcs.trans (mul_le_of_le_one_right (norm_nonneg _) hnorm_p)
    · rw [tvDualIndicator_apply_not_mem hp, EReal.sub_top]; exact bot_le
  · let r : Fin n → Fin n → ℝ := fun i j ↦
      Real.sqrt ((q.ofLp (i, j, 0)) ^ 2 + (q.ofLp (i, j, 1)) ^ 2)
    let p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2) := WithLp.toLp 2 fun ijk ↦
      if r ijk.1 ijk.2.1 = 0 then 0 else q.ofLp ijk / r ijk.1 ijk.2.1
    have hp_mem : p ∈ tvDualBall n := by
      intro i j
      dsimp only [p]
      by_cases hr : r i j = 0
      · simp [hr]
      · simp only [hr, ↓reduceIte, div_pow]
        rw [← add_div, show (q.ofLp (i, j, 0)) ^ 2 + (q.ofLp (i, j, 1)) ^ 2 = (r i j) ^ 2 from
          (Real.sq_sqrt (by positivity)).symm, div_self (pow_ne_zero 2 hr), Real.sqrt_one]
    refine le_iSup_of_le p ?_
    rw [tvDualIndicator_apply_mem hp_mem, sub_zero, EReal.coe_le_coe_iff, hinner p,
      isotropicTV_apply]
    refine le_of_eq (Finset.sum_congr rfl fun ij _ ↦ ?_).symm
    change ⟪coordPairCLM n ij.1 ij.2 q, coordPairCLM n ij.1 ij.2 p⟫_ℝ = r ij.1 ij.2
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    have hp0 : (coordPairCLM n ij.1 ij.2 p).ofLp 0 =
        if r ij.1 ij.2 = 0 then 0 else q.ofLp (ij.1, ij.2, 0) / r ij.1 ij.2 := rfl
    have hp1 : (coordPairCLM n ij.1 ij.2 p).ofLp 1 =
        if r ij.1 ij.2 = 0 then 0 else q.ofLp (ij.1, ij.2, 1) / r ij.1 ij.2 := rfl
    have hq0' : (coordPairCLM n ij.1 ij.2 q).ofLp 0 = q.ofLp (ij.1, ij.2, 0) := rfl
    have hq1' : (coordPairCLM n ij.1 ij.2 q).ofLp 1 = q.ofLp (ij.1, ij.2, 1) := rfl
    rw [Real.inner_apply, Real.inner_apply, hq0', hq1', hp0, hp1]
    by_cases hr : r ij.1 ij.2 = 0
    · have h0 : q.ofLp (ij.1, ij.2, 0) ^ 2 + q.ofLp (ij.1, ij.2, 1) ^ 2 = 0 := by
        simpa [r, Real.sqrt_eq_zero (by positivity :
          0 ≤ q.ofLp (ij.1, ij.2, 0) ^ 2 + q.ofLp (ij.1, ij.2, 1) ^ 2)] using hr
      have hq0 : q.ofLp (ij.1, ij.2, 0) = 0 := by nlinarith [sq_nonneg (q.ofLp (ij.1, ij.2, 1))]
      have hq1 : q.ofLp (ij.1, ij.2, 1) = 0 := by nlinarith [sq_nonneg (q.ofLp (ij.1, ij.2, 0))]
      simp [hr, hq0, hq1]
    · simp only [hr, ↓reduceIte]
      have hsq : q.ofLp (ij.1, ij.2, 0) ^ 2 + q.ofLp (ij.1, ij.2, 1) ^ 2 = (r ij.1 ij.2) ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      rw [← mul_div_assoc, ← mul_div_assoc, ← sq, ← sq, ← add_div, hsq, sq,
        mul_div_cancel_right₀ _ hr]

/-- Dual supremum representation of `isotropicTV n (discreteGrad n u)` via `discreteDiv n` and
`tvDualIndicator n`. -/
theorem isotropicTV_comp_discreteGrad_eq_iSup (n : ℕ)
    (u : EuclideanSpace ℝ (Fin n × Fin n)) :
    ((isotropicTV n (discreteGrad n u) : ℝ) : EReal) =
      ⨆ p : EuclideanSpace ℝ (Fin n × Fin n × Fin 2),
        ((-⟪u, discreteDiv n p⟫_ℝ : ℝ) : EReal) - tvDualIndicator n p := by
  rw [← fenchelConjugate_tvDualIndicator n (discreteGrad n u), fenchelConjugate_innerₗ_eq_iSup]
  refine iSup_congr fun p ↦ ?_
  rw [inner_discreteGrad_eq_neg_inner_discreteDiv]

/-- `isotropicTV n` is convex on `EuclideanSpace ℝ (Fin n × Fin n × Fin 2)`. -/
theorem convexOn_isotropicTV (n : ℕ) :
    ConvexOn ℝ Set.univ (isotropicTV n) := by
  have heq : isotropicTV n = fun p ↦ ∑ ij : Fin n × Fin n, ‖coordPairCLM n ij.1 ij.2 p‖ := by
    ext p; simp [isotropicTV_apply, norm_coordPairCLM]
  rw [heq]
  refine convexOn_finset_sum convex_univ fun ij _ ↦ ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
  simp only [map_add, map_smul, smul_eq_mul]
  calc ‖a • coordPairCLM n ij.1 ij.2 p + b • coordPairCLM n ij.1 ij.2 q‖
      ≤ ‖a • coordPairCLM n ij.1 ij.2 p‖ + ‖b • coordPairCLM n ij.1 ij.2 q‖ := norm_add_le _ _
    _ = a * ‖coordPairCLM n ij.1 ij.2 p‖ + b * ‖coordPairCLM n ij.1 ij.2 q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

/-- Adding `isotropicTV n (discreteGrad n x)` preserves `ρ`-weak convexity. -/
theorem isRhoWeaklyConvex_add_isotropicTV_comp_discreteGrad {n : ℕ} {ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin n × Fin n) → ℝ}
    (hf : IsRhoWeaklyConvex ρ (fun x ↦ (f x : EReal))) :
    IsRhoWeaklyConvex ρ (fun x ↦ ((f x + isotropicTV n (discreteGrad n x) : ℝ) : EReal)) := by
  refine isRhoWeaklyConvex_coe_add_convexOn hf.1 hf ?_
  exact (convexOn_isotropicTV n).comp_linearMap (discreteGrad n).toLinearMap

/-- Weak convexity (`2 * lam`) of the scaled norm-squared fidelity `lam * |‖x‖² - b|`. -/
theorem isRhoWeaklyConvex_wc1 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {lam : ℝ} (hlam : 0 ≤ lam) (b : ℝ) :
    IsRhoWeaklyConvex (2 * lam) (fun x : X ↦ ((lam * |‖x‖ ^ 2 - b| : ℝ) : EReal)) := by
  have hbase := isRhoWeaklyConvex_abs_norm_sq_sub (X := X) b
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num)] at hbase
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by linarith)]
  simpa [mul_comm lam 2, Pi.smul_apply, smul_eq_mul] using hbase.smul hlam

/-- Weak convexity (`2`) of `|‖x‖² - ‖x₀‖²| + (lam / 2) * ‖x - b‖²` for `0 ≤ lam`. -/
theorem isRhoWeaklyConvex_wc2 {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ b : X) :
    IsRhoWeaklyConvex 2
      (fun x : X ↦ ((|‖x‖ ^ 2 - ‖x₀‖ ^ 2| + lam / 2 * ‖x - b‖ ^ 2 : ℝ) : EReal)) :=
  isRhoWeaklyConvex_coe_add_convexOn (by norm_num) (isRhoWeaklyConvex_abs_norm_sq_sub (‖x₀‖ ^ 2))
    ((convexOn_norm_sub_sq b).smul (by linarith))

/-- Convexity (`0`-weak convexity) of `∑ |x_{i,j} - (x₀)_{i,j}| + (lam / 2) * ‖x - b‖²` for
`0 ≤ lam`. -/
theorem isRhoWeaklyConvex_wc3 (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ b : EuclideanSpace ℝ (Fin n × Fin n)) :
    IsRhoWeaklyConvex 0
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ((∑ ij : Fin n × Fin n, |x.ofLp ij - x₀.ofLp ij| +
            lam / 2 * ‖x - b‖ ^ 2 : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex le_rfl, NonsmoothOptimization.isWeaklyConvex_iff]
  simp only [zero_div, zero_mul, add_zero]
  refine ConvexOn.add (convexOn_finset_sum convex_univ fun ij _ ↦ ?_)
    ((convexOn_norm_sub_sq b).smul (by linarith))
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsub : s * x.ofLp ij + t * y.ofLp ij - x₀.ofLp ij =
      s * (x.ofLp ij - x₀.ofLp ij) + t * (y.ofLp ij - x₀.ofLp ij) := by
    calc s * x.ofLp ij + t * y.ofLp ij - x₀.ofLp ij
        = s * x.ofLp ij + t * y.ofLp ij - (s + t) * x₀.ofLp ij := by rw [hst, one_mul]
      _ = _ := by ring
  rw [hsub]
  calc |s * (x.ofLp ij - x₀.ofLp ij) + t * (y.ofLp ij - x₀.ofLp ij)|
      ≤ |s * (x.ofLp ij - x₀.ofLp ij)| + |t * (y.ofLp ij - x₀.ofLp ij)| := abs_add_le _ _
    _ = s * |x.ofLp ij - x₀.ofLp ij| + t * |y.ofLp ij - x₀.ofLp ij| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]

/-- Weak convexity (`2`) of `∑ |x_{i,j}² - (x₀)_{i,j}²| + (lam / 2) * ‖x - b‖²` for `0 ≤ lam`.
-/
theorem isRhoWeaklyConvex_wc4 (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ b : EuclideanSpace ℝ (Fin n × Fin n)) :
    IsRhoWeaklyConvex 2
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        ((∑ ij : Fin n × Fin n, |x.ofLp ij ^ 2 - x₀.ofLp ij ^ 2| +
            lam / 2 * ‖x - b‖ ^ 2 : ℝ) : EReal)) := by
  rw [isRhoWeaklyConvex_coe_iff_isWeaklyConvex (by norm_num),
    NonsmoothOptimization.isWeaklyConvex_iff]
  have hrew : (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
      ∑ ij : Fin n × Fin n, |x.ofLp ij ^ 2 - x₀.ofLp ij ^ 2| +
        lam / 2 * ‖x - b‖ ^ 2 + 2 / 2 * ‖x‖ ^ 2) =
      fun x ↦ (∑ ij : Fin n × Fin n, max (2 * x.ofLp ij ^ 2 - x₀.ofLp ij ^ 2)
        (x₀.ofLp ij ^ 2)) + lam / 2 * ‖x - b‖ ^ 2 := by
    ext x
    have hnx : ‖x‖ ^ 2 = ∑ ij : Fin n × Fin n, x.ofLp ij ^ 2 := EuclideanSpace.real_norm_sq_eq x
    rw [div_self two_ne_zero, one_mul, hnx]
    have hsum : (∑ ij : Fin n × Fin n, |x.ofLp ij ^ 2 - x₀.ofLp ij ^ 2|) +
        ∑ ij : Fin n × Fin n, x.ofLp ij ^ 2 =
        ∑ ij : Fin n × Fin n, max (2 * x.ofLp ij ^ 2 - x₀.ofLp ij ^ 2) (x₀.ofLp ij ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rcases le_total (x₀.ofLp ij ^ 2) (x.ofLp ij ^ 2) with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right (by linarith)]; ring
    linarith
  rw [hrew]
  refine ConvexOn.add (convexOn_finset_sum convex_univ fun ij _ ↦ ?_)
    ((convexOn_norm_sub_sq b).smul (by linarith))
  refine ConvexOn.sup ?_ (convexOn_const _ convex_univ)
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq : (s * x.ofLp ij + t * y.ofLp ij) ^ 2 ≤ s * x.ofLp ij ^ 2 + t * y.ofLp ij ^ 2 := by
    have h2 := (convexOn_norm_sq (X := ℝ)).2 (mem_univ (x.ofLp ij)) (mem_univ (y.ofLp ij))
      hs ht hst
    simpa [Real.norm_eq_abs, sq_abs, smul_eq_mul] using h2
  have hc : s * x₀.ofLp ij ^ 2 + t * x₀.ofLp ij ^ 2 = x₀.ofLp ij ^ 2 := by
    linear_combination x₀.ofLp ij ^ 2 * hst
  linarith

end DiscreteTV

end

end Papers.arxiv_2410_20977

end
