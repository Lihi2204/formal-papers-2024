module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Jerome, "Linear Reduction and
   Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains",
   arXiv:2412.01918 (v1), https://arxiv.org/abs/2412.01918. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Papers.arxiv_2412_01918.DriftDiffusionMap

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Global Lipschitz Continuity of Derivatives and Narrow-Domain $F_\lambda$ Bound

This module formalizes Section 3.4 and Lemma 3.4 of Joseph W. Jerome, *Linear Reduction and
Homotopy Control for Steady Drift-Diffusion Systems in Narrow Convex Domains*
(`arXiv:2412.01918v1`), under standard Lean axioms:

* `exists_lipschitz_driftDiffusionFh`: global operator-norm Lipschitz continuity of the state
  Fréchet derivative $F_h(h, \lambda)$ in $(h, \lambda)$ (`Proposition 3.2`, `\label{Lipw}`).
* `exists_lipschitz_driftDiffusionFlam`: global operator-norm Lipschitz continuity of the
  parameter Fréchet derivative $F_\lambda(h, \lambda)$ in $(h, \lambda)$ (`Proposition 3.3`,
  `\label{Lipmu}`).
* `norm_driftDiffusionFlam_le`: uniform narrow-domain operator-norm estimate
  $\|F_\lambda(h, \lambda)\| \le \|a_n\|_{L^2(\Omega)} + \|a_p\|_{L^2(\Omega)} +
  (2d / \sqrt{2}) R$ (`Lemma 3.4`).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2412_01918

private instance instFactOneLeFourL : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private lemma holderTriple_four_four_two_L : ENNReal.HolderTriple 4 4 2 := ⟨by
  change ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((4 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((2 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma holderTriple_two_two_one_L : ENNReal.HolderTriple 2 2 1 := ⟨by
  change ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0) : ℝ≥0∞)⁻¹ = ((1 : ℝ≥0) : ℝ≥0∞)⁻¹
  rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv (by positivity),
    ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num⟩

private lemma integrable_inner_of_memLp_L {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : α → E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_L
  (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma setIntegral_abs_mul_le_l2_L {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_L
  have hmul := eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable
    (hpqr := holderTriple_two_two_one_L)
  have hint : Integrable (fun x ↦ |f x| * |g x|) μ := hf.norm.integrable_mul hg.norm
  have hof : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) = ∫⁻ x, ‖(f • g) x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    change ENNReal.ofReal (|f x| * |g x|) = ‖f x * g x‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs, abs_mul]
  have hle_enn : ENNReal.ofReal (∫ x, |f x| * |g x| ∂μ) ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
    rw [hof,
      ← eLpNorm_one_eq_lintegral_eNorm (hf.aestronglyMeasurable.smul hg.aestronglyMeasurable)]
    exact hmul
  have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle_enn
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), ENNReal.toReal_mul] at hto

private lemma scalar_bilin_sum_le {c C_v C_g S nrm d₁ d₂ e₁ e₂ : ℝ}
    (hc : 0 ≤ c) (hCv : 0 ≤ C_v) (hCg : 0 ≤ C_g)
    (hd1 : d₁ ≤ S) (he1 : e₁ ≤ nrm) (hd2 : d₂ ≤ S) (he2 : e₂ ≤ nrm)
    (hd1_nn : 0 ≤ d₁) (he1_nn : 0 ≤ e₁) (hd2_nn : 0 ≤ d₂) (he2_nn : 0 ≤ e₂) :
    c * (C_v * e₁) * (C_g * d₁) + c * (C_v * d₂) * (C_g * e₂) ≤
      (2 * c * C_v * C_g) * S * nrm := by
  have h1 : c * (C_v * e₁) * (C_g * d₁) ≤ c * (C_v * nrm) * (C_g * S) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 hCv) hc)
      (mul_le_mul_of_nonneg_left hd1 hCg)
      (mul_nonneg hCg hd1_nn)
      (mul_nonneg hc (mul_nonneg hCv (he1_nn.trans he1)))
  have h2 : c * (C_v * d₂) * (C_g * e₂) ≤ c * (C_v * S) * (C_g * nrm) :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hCv) hc)
      (mul_le_mul_of_nonneg_left he2 hCg)
      (mul_nonneg hCg he2_nn)
      (mul_nonneg hc (mul_nonneg hCv (hd2_nn.trans hd2)))
  have h3 : c * (C_v * nrm) * (C_g * S) + c * (C_v * S) * (C_g * nrm) =
      (2 * c * C_v * C_g) * S * nrm := by ring
  linarith

private lemma setIntegral_inner_scalar_l4_grad_l4_le {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : MemLp v 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : MemLp g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (ψ : Lp (EuclideanSpace ℝ (Fin N)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (c : ℝ) (hc : 0 ≤ c) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * v x) • g x, ψ x⟫_ℝ| ≤
      c * (eLpNorm v 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal *
        (eLpNorm g 4 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal * ‖ψ‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_L
  have hprod : MemLp (fun x ↦ (c * v x) • g x) 2 μ := (hv.const_mul c).smul hg
  have hint : Integrable (fun x ↦ ⟪(c * v x) • g x, ψ x⟫_ℝ) μ :=
    integrable_inner_of_memLp_L hprod (Lp.memLp ψ)
  have hcs_raw := setIntegral_abs_mul_le_l2_L hprod.norm (Lp.memLp ψ).norm
  have hcs : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪(c * v x) • g x, ψ x⟫_ℝ| ≤
      (eLpNorm (fun x ↦ (c * v x) • g x) 2 μ).toReal * ‖ψ‖ := by
    have heq_l : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ‖(c * v x) • g x‖ * ‖ψ x‖ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          |‖(c * v x) • g x‖| * |‖ψ x‖| := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    have hnorm_int : Integrable (fun x ↦ ‖(c * v x) • g x‖ * ‖ψ x‖) μ := by
      have : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one_L
      exact hprod.norm.integrable_mul (Lp.memLp ψ).norm
    calc |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ⟪(c * v x) • g x, ψ x⟫_ℝ|
        ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), |⟪(c * v x) • g x, ψ x⟫_ℝ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))), ‖(c * v x) • g x‖ * ‖ψ x‖ :=
          integral_mono hint.norm hnorm_int fun x ↦ abs_real_inner_le_norm _ _
      _ ≤ (eLpNorm (fun x ↦ ‖(c * v x) • g x‖) 2 μ).toReal *
            (eLpNorm (fun x ↦ ‖ψ x‖) 2 μ).toReal := heq_l.symm ▸ hcs_raw
      _ = (eLpNorm (fun x ↦ (c * v x) • g x) 2 μ).toReal * ‖ψ‖ := by
          rw [eLpNorm_norm _ hprod.aestronglyMeasurable,
            eLpNorm_norm _ (Lp.aestronglyMeasurable ψ), ← Lp.norm_def]
  have h4 : (eLpNorm (fun x ↦ (c * v x) • g x) 2 μ).toReal ≤
      c * (eLpNorm v 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
    have hmul := eLpNorm_smul_le_mul_eLpNorm
      (hv.aestronglyMeasurable.const_mul c) hg.aestronglyMeasurable
      (hpqr := holderTriple_four_four_two_L)
    have hcv_eq : eLpNorm (fun y ↦ c * v y) 4 μ = ‖c‖ₑ * eLpNorm v 4 μ :=
      eLpNorm_const_smul c v 4 μ
    have hne1 : eLpNorm (fun y ↦ c * v y) 4 μ ≠ ⊤ := (hv.const_mul c).eLpNorm_ne_top
    have hne2 : eLpNorm g 4 μ ≠ ⊤ := hg.eLpNorm_ne_top
    have hto := (ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hmul).trans_eq
      ENNReal.toReal_mul
    rw [hcv_eq, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg c), abs_of_nonneg hc] at hto
    have hfin : (eLpNorm (fun x ↦ (c * v x) • g x) 2 μ).toReal ≤
        c * (eLpNorm v 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
      calc (eLpNorm (fun x ↦ (c * v x) • g x) 2 μ).toReal
          = (eLpNorm ((fun x ↦ c * v x) • g) 2 (volume.restrict (Omega : Set _))).toReal := rfl
        _ ≤ c * (eLpNorm v 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
            simpa only [mul_assoc] using hto
    exact hfin
  exact hcs.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg ψ))

section LipschitzAndUniformBounds

variable {N : ℕ} (hN : N = 2 ∨ N = 3)
  {Omega : Opens (EuclideanSpace ℝ (Fin N))}
  (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
  (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))

private lemma state_coe1_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h₁ h₂ : DriftDiffusionState N Omega) :
    ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2) =
      (h₂.1 : TauCeti.Wkp volume Omega 2 2) - (h₁.1 : TauCeti.Wkp volume Omega 2 2) := by
  rw [Prod.fst_sub]; exact AddSubgroupClass.coe_sub h₂.1 h₁.1

private lemma state_coe21_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h₁ h₂ : DriftDiffusionState N Omega) :
    ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) =
      (h₂.2.1 : TauCeti.W1p volume Omega 2) - (h₁.2.1 : TauCeti.W1p volume Omega 2) := by
  rw [Prod.snd_sub, Prod.fst_sub]; exact AddSubgroupClass.coe_sub h₂.2.1 h₁.2.1

private lemma state_coe22_sub {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (h₁ h₂ : DriftDiffusionState N Omega) :
    ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2) =
      (h₂.2.2 : TauCeti.W1p volume Omega 2) - (h₁.2.2 : TauCeti.W1p volume Omega 2) := by
  rw [Prod.snd_sub, Prod.snd_sub]; exact AddSubgroupClass.coe_sub h₂.2.2 h₁.2.2

private lemma wkp_grad_add_sub_cancel {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (u₁ u₂ a : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u₂ + a)) -
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u₁ + a)) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (u₂ - u₁)) := by
  simp only [← TauCeti.W1p.gradientL_apply, ← TauCeti.Wkp.firstOrderL_apply, ← map_sub,
    add_sub_add_right_eq_sub]

private lemma w1p_val_add_sub_cancel {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (z₁ z₂ a : TauCeti.W1p volume Omega 2) :
    TauCeti.W1p.value (z₂ + a) - TauCeti.W1p.value (z₁ + a) =
      TauCeti.W1p.value (z₂ - z₁) := by
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.valueL_apply, ← map_sub,
    add_sub_add_right_eq_sub, TauCeti.W1p.valueL_apply]

private lemma pointwise_flux2_diff_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d_diff c : ℝ) (gσ g₁ g₂ gr : E) (vσ n₁ n₂ : ℝ) :
    (d_diff • gσ - (c * vσ) • g₂ - (c * n₂) • gr) -
      (d_diff • gσ - (c * vσ) • g₁ - (c * n₁) • gr) =
      -((c * vσ) • (g₂ - g₁) + (c * (n₂ - n₁)) • gr) := by
  rw [mul_sub, sub_smul, smul_sub]
  abel

private lemma pointwise_flux3_diff_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (d_diff c : ℝ) (gτ g₁ g₂ gr : E) (vτ p₁ p₂ : ℝ) :
    (d_diff • gτ + (c * vτ) • g₂ + (c * p₂) • gr) -
      (d_diff • gτ + (c * vτ) • g₁ + (c * p₁) • gr) =
      (c * vτ) • (g₂ - g₁) + (c * (p₂ - p₁)) • gr := by
  rw [mul_sub, sub_smul, smul_sub]
  abel

private lemma integral_flux2_diff_ae_eq {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (c_n d_n : ℝ)
    {gσ gφ gu₁ gu₂ gρ' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {vσ vn₁ vn₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf₁ : Integrable
      (fun x ↦ ⟪d_n • gσ x - (c_n * vσ x) • gu₁ x - (c_n * vn₁ x) • gρ' x, gφ x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hf₂ : Integrable
      (fun x ↦ ⟪d_n • gσ x - (c_n * vσ x) • gu₂ x - (c_n * vn₂ x) • gρ' x, gφ x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {gu_diff : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {vn_diff : EuclideanSpace ℝ (Fin N) → ℝ}
    (hgu : (fun x ↦ gu₂ x - gu₁ x)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] gu_diff)
    (hvn : (fun x ↦ vn₂ x - vn₁ x)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] vn_diff) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_n • gσ x - (c_n * vσ x) • gu₂ x - (c_n * vn₂ x) • gρ' x, gφ x⟫_ℝ) -
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_n • gσ x - (c_n * vσ x) • gu₁ x - (c_n * vn₁ x) • gρ' x, gφ x⟫_ℝ) =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪(c_n * vσ x) • gu_diff x + (c_n * vn_diff x) • gρ' x, gφ x⟫_ℝ := by
  refine (integral_sub hf₂ hf₁).symm.trans ((integral_congr_ae ?_).trans (integral_neg _))
  filter_upwards [hgu, hvn] with x hxu hxn
  rw [← inner_sub_left, ← inner_neg_left]
  refine congrArg (fun z ↦ ⟪z, gφ x⟫_ℝ) ?_
  rw [pointwise_flux2_diff_eq, hxu, hxn]

private lemma integral_flux3_diff_ae_eq {N : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin N))} (c_p d_p : ℝ)
    {gτ gψ gu₁ gu₂ gρ' : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {vτ vp₁ vp₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hf₁ : Integrable
      (fun x ↦ ⟪d_p • gτ x + (c_p * vτ x) • gu₁ x + (c_p * vp₁ x) • gρ' x, gψ x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    (hf₂ : Integrable
      (fun x ↦ ⟪d_p • gτ x + (c_p * vτ x) • gu₂ x + (c_p * vp₂ x) • gρ' x, gψ x⟫_ℝ)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))
    {gu_diff : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {vp_diff : EuclideanSpace ℝ (Fin N) → ℝ}
    (hgu : (fun x ↦ gu₂ x - gu₁ x)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] gu_diff)
    (hvp : (fun x ↦ vp₂ x - vp₁ x)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))] vp_diff) :
    (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_p • gτ x + (c_p * vτ x) • gu₂ x + (c_p * vp₂ x) • gρ' x, gψ x⟫_ℝ) -
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪d_p • gτ x + (c_p * vτ x) • gu₁ x + (c_p * vp₁ x) • gρ' x, gψ x⟫_ℝ) =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c_p * vτ x) • gu_diff x + (c_p * vp_diff x) • gρ' x, gψ x⟫_ℝ := by
  refine (integral_sub hf₂ hf₁).symm.trans (integral_congr_ae ?_)
  filter_upwards [hgu, hvp] with x hxu hxp
  rw [← inner_sub_left]
  refine congrArg (fun z ↦ ⟪z, gψ x⟫_ℝ) ?_
  rw [pointwise_flux3_diff_eq, hxu, hxp]

private lemma fh_snd_fst_diff_integral_eq (P : DriftDiffusionParams N Omega)
    (h₁ h₂ h' : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ)
    (φ : TauCeti.W1p0 volume Omega 2) :
    ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
        driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.1 φ =
      - ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
          ⟪(P.c_n * TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) x +
            (P.c_n * TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) x) •
              TauCeti.W1p.gradient
                (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
            TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_L
  have hsub_eq : ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.1 φ =
      (driftDiffusionFh hN hbdd hconv P h₂ lam₂ h').2.1 φ -
        (driftDiffusionFh hN hbdd hconv P h₁ lam₁ h').2.1 φ :=
    rfl
  let u₁ : TauCeti.Wkp volume Omega 2 2 := (h₁.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let u₂ : TauCeti.Wkp volume Omega 2 2 := (h₂.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let n₁ : TauCeti.W1p volume Omega 2 := (h₁.2.1 : TauCeti.W1p volume Omega 2) + P.a_n
  let n₂ : TauCeti.W1p volume Omega 2 := (h₂.2.1 : TauCeti.W1p volume Omega 2) + P.a_n
  let σ' : TauCeti.W1p volume Omega 2 := h'.2.1
  let r' : TauCeti.Wkp volume Omega 2 2 := h'.1
  have hint_fn : ∀ (u : TauCeti.Wkp volume Omega 2 2) (n : TauCeti.W1p volume Omega 2),
      Integrable (fun x ↦ ⟪P.d_n • TauCeti.W1p.gradient σ' x -
        (P.c_n * TauCeti.W1p.value σ' x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x -
        (P.c_n * TauCeti.W1p.value n x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 r') x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ := by
    intro u n
    have hp1 : MemLp (fun x ↦ (P.c_n * TauCeti.W1p.value σ' x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
      ((memLp_value_l4_of_convex hN hbdd hconv σ').const_mul P.c_n).smul
        (memLp_grad_wkp2_l4 hN hbdd hconv u)
    have hp2 : MemLp (fun x ↦ (P.c_n * TauCeti.W1p.value n x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 r') x) 2 μ :=
      ((memLp_value_l4_of_convex hN hbdd hconv n).const_mul P.c_n).smul
        (memLp_grad_wkp2_l4 hN hbdd hconv r')
    exact integrable_inner_of_memLp_L
      ((Lp.memLp (TauCeti.W1p.gradient σ')).const_smul P.d_n |>.sub hp1 |>.sub hp2)
      (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)))
  have hgu : (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) x -
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁) x)
      =ᵐ[μ] TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) := by
    have hu_eq : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) -
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁) =
        TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) := by
      have hsub := state_coe1_sub h₁ h₂
      exact (wkp_grad_add_sub_cancel (h₁.1 : TauCeti.Wkp volume Omega 2 2)
        (h₂.1 : TauCeti.Wkp volume Omega 2 2) P.a_u).trans (congrArg (fun z ↦
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 z)) hsub.symm)
    have hae := Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁))
    exact hae.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun F : Lp _ 2 _ ↦ (F : _ → _))
      hu_eq))
  have hgn : (fun x ↦ TauCeti.W1p.value n₂ x - TauCeti.W1p.value n₁ x)
      =ᵐ[μ] TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) := by
    have hn_eq : TauCeti.W1p.value n₂ - TauCeti.W1p.value n₁ =
        TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) := by
      have hsub := state_coe21_sub h₁ h₂
      exact (w1p_val_add_sub_cancel (h₁.2.1 : TauCeti.W1p volume Omega 2)
        (h₂.2.1 : TauCeti.W1p volume Omega 2) P.a_n).trans (congrArg TauCeti.W1p.value hsub.symm)
    have hae := Lp.coeFn_sub (TauCeti.W1p.value n₂) (TauCeti.W1p.value n₁)
    exact hae.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun F : Lp ℝ 2 _ ↦ (F : _ → _))
      hn_eq))
  exact hsub_eq.trans ((congrArg₂ (· - ·)
    (driftDiffusionFh_snd_fst_apply hN hbdd hconv P h₂ lam₂ h' φ)
    (driftDiffusionFh_snd_fst_apply hN hbdd hconv P h₁ lam₁ h' φ)).trans
    (integral_flux2_diff_ae_eq P.c_n P.d_n (hint_fn u₁ n₁) (hint_fn u₂ n₂) hgu hgn))

private lemma fh_snd_snd_diff_integral_eq (P : DriftDiffusionParams N Omega)
    (h₁ h₂ h' : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ)
    (ψ : TauCeti.W1p0 volume Omega 2) :
    ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
        driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.2 ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(P.c_p * TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) x +
          (P.c_p * TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2) x) •
            TauCeti.W1p.gradient
              (TauCeti.Wkp.firstOrder 1 (h'.1 : TauCeti.Wkp volume Omega 2 2)) x,
          TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_L
  have hsub_eq : ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.2 ψ =
      (driftDiffusionFh hN hbdd hconv P h₂ lam₂ h').2.2 ψ -
        (driftDiffusionFh hN hbdd hconv P h₁ lam₁ h').2.2 ψ :=
    rfl
  let u₁ : TauCeti.Wkp volume Omega 2 2 := (h₁.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let u₂ : TauCeti.Wkp volume Omega 2 2 := (h₂.1 : TauCeti.Wkp volume Omega 2 2) + P.a_u
  let p₁ : TauCeti.W1p volume Omega 2 := (h₁.2.2 : TauCeti.W1p volume Omega 2) + P.a_p
  let p₂ : TauCeti.W1p volume Omega 2 := (h₂.2.2 : TauCeti.W1p volume Omega 2) + P.a_p
  let τ' : TauCeti.W1p volume Omega 2 := h'.2.2
  let r' : TauCeti.Wkp volume Omega 2 2 := h'.1
  have hint_fn : ∀ (u : TauCeti.Wkp volume Omega 2 2) (p : TauCeti.W1p volume Omega 2),
      Integrable (fun x ↦ ⟪P.d_p • TauCeti.W1p.gradient τ' x +
        (P.c_p * TauCeti.W1p.value τ' x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x +
        (P.c_p * TauCeti.W1p.value p x) • TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 r') x,
        TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ := by
    intro u p
    have hp1 : MemLp (fun x ↦ (P.c_p * TauCeti.W1p.value τ' x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u) x) 2 μ :=
      ((memLp_value_l4_of_convex hN hbdd hconv τ').const_mul P.c_p).smul
        (memLp_grad_wkp2_l4 hN hbdd hconv u)
    have hp2 : MemLp (fun x ↦ (P.c_p * TauCeti.W1p.value p x) •
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 r') x) 2 μ :=
      ((memLp_value_l4_of_convex hN hbdd hconv p).const_mul P.c_p).smul
        (memLp_grad_wkp2_l4 hN hbdd hconv r')
    exact integrable_inner_of_memLp_L
      ((Lp.memLp (TauCeti.W1p.gradient τ')).const_smul P.d_p |>.add hp1 |>.add hp2)
      (Lp.memLp (TauCeti.W1p.gradient (ψ : TauCeti.W1p volume Omega 2)))
  have hgu : (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) x -
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁) x)
      =ᵐ[μ] TauCeti.W1p.gradient
        (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) := by
    have hu_eq : TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂) -
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁) =
        TauCeti.W1p.gradient
          (TauCeti.Wkp.firstOrder 1 ((h₂ - h₁).1 : TauCeti.Wkp volume Omega 2 2)) := by
      have hsub := state_coe1_sub h₁ h₂
      exact (wkp_grad_add_sub_cancel (h₁.1 : TauCeti.Wkp volume Omega 2 2)
        (h₂.1 : TauCeti.Wkp volume Omega 2 2) P.a_u).trans (congrArg (fun z ↦
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 z)) hsub.symm)
    have hae := Lp.coeFn_sub (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₂))
      (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 u₁))
    exact hae.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun F : Lp _ 2 _ ↦ (F : _ → _))
      hu_eq))
  have hgp : (fun x ↦ TauCeti.W1p.value p₂ x - TauCeti.W1p.value p₁ x)
      =ᵐ[μ] TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2) := by
    have hp_eq : TauCeti.W1p.value p₂ - TauCeti.W1p.value p₁ =
        TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2) := by
      have hsub := state_coe22_sub h₁ h₂
      exact (w1p_val_add_sub_cancel (h₁.2.2 : TauCeti.W1p volume Omega 2)
        (h₂.2.2 : TauCeti.W1p volume Omega 2) P.a_p).trans (congrArg TauCeti.W1p.value hsub.symm)
    have hae := Lp.coeFn_sub (TauCeti.W1p.value p₂) (TauCeti.W1p.value p₁)
    exact hae.symm.trans (Filter.EventuallyEq.of_eq (congrArg (fun F : Lp ℝ 2 _ ↦ (F : _ → _))
      hp_eq))
  exact hsub_eq.trans ((congrArg₂ (· - ·)
    (driftDiffusionFh_snd_snd_apply hN hbdd hconv P h₂ lam₂ h' ψ)
    (driftDiffusionFh_snd_snd_apply hN hbdd hconv P h₁ lam₁ h' ψ)).trans
    (integral_flux3_diff_ae_eq P.c_p P.d_p (hint_fn u₁ p₁) (hint_fn u₂ p₂) hgu hgp))

private lemma fh_bilin_weak_norm_le {N : ℕ} (hN : N = 2 ∨ N = 3)
    {Omega : Opens (EuclideanSpace ℝ (Fin N))}
    (hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin N))))
    (hconv : Convex ℝ (Omega : Set (EuclideanSpace ℝ (Fin N))))
    {c C_v4 C_g4 : ℝ} (hc : 0 < c) (hCv4 : 0 < C_v4) (hCg4 : 0 < C_g4)
    (hL4_val : ∀ z : TauCeti.W1p volume Omega 2,
      (eLpNorm (TauCeti.W1p.value z) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤ C_v4 * ‖z‖)
    (hL4_grad : ∀ r : TauCeti.Wkp volume Omega 2 2,
      (eLpNorm (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 r)) 4
        (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N))))).toReal ≤ C_g4 * ‖r‖)
    {ρ₁ ρ₂ ρ' : TauCeti.Wkp volume Omega 2 2}
    {σ₁ σ₂ σ' : TauCeti.W1p volume Omega 2}
    {d_state n_prime : ℝ}
    (hρd : ‖ρ₂ - ρ₁‖ ≤ d_state) (hσd : ‖σ₂ - σ₁‖ ≤ d_state)
    (hρ' : ‖ρ'‖ ≤ n_prime) (hσ' : ‖σ'‖ ≤ n_prime)
    (φ : TauCeti.W1p0 volume Omega 2) :
    |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * TauCeti.W1p.value σ' x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x +
          (c * TauCeti.W1p.value (σ₂ - σ₁) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      (2 * c * C_v4 * C_g4) * d_state * n_prime * ‖φ‖ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two_L
  have hp1 : MemLp (fun x ↦ (c * TauCeti.W1p.value σ' x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv σ').const_mul c).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv (ρ₂ - ρ₁))
  have hp2 : MemLp (fun x ↦ (c * TauCeti.W1p.value (σ₂ - σ₁) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x) 2 μ :=
    ((memLp_value_l4_of_convex hN hbdd hconv (σ₂ - σ₁)).const_mul c).smul
      (memLp_grad_wkp2_l4 hN hbdd hconv ρ')
  have hi1 : Integrable (fun x ↦ ⟪(c * TauCeti.W1p.value σ' x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_L hp1
      (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)))
  have hi2 : Integrable (fun x ↦ ⟪(c * TauCeti.W1p.value (σ₂ - σ₁) x) •
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
      TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) μ :=
    integrable_inner_of_memLp_L hp2
      (Lp.memLp (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)))
  have hsplit : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪(c * TauCeti.W1p.value σ' x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x +
        (c * TauCeti.W1p.value (σ₂ - σ₁) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ =
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * TauCeti.W1p.value σ' x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) +
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
        ⟪(c * TauCeti.W1p.value (σ₂ - σ₁) x) •
            TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
          TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ) := by
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [inner_add_left]
  rw [hsplit]
  have hb1 : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪(c * TauCeti.W1p.value σ' x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 (ρ₂ - ρ₁)) x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      c * (C_v4 * ‖σ'‖) * (C_g4 * ‖ρ₂ - ρ₁‖) *
        ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ := by
    have h := setIntegral_inner_scalar_l4_grad_l4_le
      (memLp_value_l4_of_convex hN hbdd hconv σ')
      (memLp_grad_wkp2_l4 hN hbdd hconv (ρ₂ - ρ₁))
      (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)) c hc.le
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hL4_val σ') hc.le) (hL4_grad (ρ₂ - ρ₁))
        ENNReal.toReal_nonneg (mul_nonneg hc.le (mul_nonneg hCv4.le (norm_nonneg σ'))))
      (norm_nonneg _))
  have hb2 : |∫ x in (Omega : Set (EuclideanSpace ℝ (Fin N))),
      ⟪(c * TauCeti.W1p.value (σ₂ - σ₁) x) •
          TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 ρ') x,
        TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2) x⟫_ℝ| ≤
      c * (C_v4 * ‖σ₂ - σ₁‖) * (C_g4 * ‖ρ'‖) *
        ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ := by
    have h := setIntegral_inner_scalar_l4_grad_l4_le
      (memLp_value_l4_of_convex hN hbdd hconv (σ₂ - σ₁))
      (memLp_grad_wkp2_l4 hN hbdd hconv ρ')
      (TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)) c hc.le
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (hL4_val (σ₂ - σ₁)) hc.le) (hL4_grad ρ')
        ENNReal.toReal_nonneg (mul_nonneg hc.le (mul_nonneg hCv4.le (norm_nonneg (σ₂ - σ₁)))))
      (norm_nonneg _))
  have hsum := scalar_bilin_sum_le hc.le hCv4.le hCg4.le hρd hσ' hσd hρ'
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hgrad_le : ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ ≤ ‖φ‖ :=
    TauCeti.W1p.norm_gradient_le _
  calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
    _ ≤ c * (C_v4 * ‖σ'‖) * (C_g4 * ‖ρ₂ - ρ₁‖) *
          ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ +
        c * (C_v4 * ‖σ₂ - σ₁‖) * (C_g4 * ‖ρ'‖) *
          ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ := add_le_add hb1 hb2
    _ = (c * (C_v4 * ‖σ'‖) * (C_g4 * ‖ρ₂ - ρ₁‖) +
          c * (C_v4 * ‖σ₂ - σ₁‖) * (C_g4 * ‖ρ'‖)) *
          ‖TauCeti.W1p.gradient (φ : TauCeti.W1p volume Omega 2)‖ := by ring
    _ ≤ ((2 * c * C_v4 * C_g4) * d_state * n_prime) * ‖φ‖ :=
        mul_le_mul hsum hgrad_le (norm_nonneg _)
          (mul_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans hρd))
            ((norm_nonneg _).trans hσ'))
    _ = (2 * c * C_v4 * C_g4) * d_state * n_prime * ‖φ‖ := by ring

private lemma addGroup_fh1_diff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam₁ lam₂ : ℝ) (L v₁ v₂ : V) :
    (-L + lam₂ • (v₁ - v₂)) - (-L + lam₁ • (v₁ - v₂)) = (lam₂ - lam₁) • (v₁ - v₂) := by
  rw [sub_smul]
  abel

private lemma addGroup_flam_diff {V : Type*} [AddCommGroup V] [Module ℝ V]
    (θ : ℝ) (a₁ b₁ a₂ b₂ : V) :
    θ • (a₂ - b₂) - θ • (a₁ - b₁) = θ • ((a₂ - a₁) - (b₂ - b₁)) := by
  rw [← smul_sub]
  congr 1
  abel

/-- Operator-norm contraction bound `‖TauCeti.W1p.valueL‖ ≤ 1`. -/
lemma norm_w1p_valueL_le_one {N : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin N))} :
    ‖(TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2) :
      TauCeti.W1p volume Omega 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin N)))))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, TauCeti.W1p.valueL_apply]
    exact TauCeti.W1p.norm_value_le u

/-- Explicit global Lipschitz constant `3 + 2 (c_n + c_p) C_{v4} C_{g4}` for both
`driftDiffusionFh` and `driftDiffusionFlam` (`Propositions 3.2–3.3`, `Remark 3.2`). -/
@[expose]
def homotopyLipConst (P : DriftDiffusionParams N Omega) : ℝ :=
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  3 + 2 * (P.c_n + P.c_p) * C_v4 * C_g4

/-- Definitional unfolding of `homotopyLipConst`. -/
theorem homotopyLipConst_def (P : DriftDiffusionParams N Omega) :
    homotopyLipConst hN hbdd hconv P =
      3 + 2 * (P.c_n + P.c_p) *
        Classical.choose (exists_h1_l4_bound hN hbdd hconv) *
        Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) :=
  rfl

/-- Lower bound `3 ≤ homotopyLipConst`. -/
theorem homotopyLipConst_three_le (P : DriftDiffusionParams N Omega) :
    3 ≤ homotopyLipConst hN hbdd hconv P := by
  dsimp only [homotopyLipConst]
  have hCv4 := (Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)).1.le
  have hCg4 := (Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)).1.le
  have := P.hc_n.le; have := P.hc_p.le
  linarith [show 0 ≤ 2 * (P.c_n + P.c_p) *
    Classical.choose (exists_h1_l4_bound hN hbdd hconv) *
    Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) by positivity]

/-- Positivity of `homotopyLipConst`. -/
theorem homotopyLipConst_pos (P : DriftDiffusionParams N Omega) :
    0 < homotopyLipConst hN hbdd hconv P :=
  lt_of_lt_of_le (by norm_num) (homotopyLipConst_three_le hN hbdd hconv P)

private lemma driftDiffusionFh_lipschitz_raw (P : DriftDiffusionParams N Omega)
    (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ) :
    ‖driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁‖ ≤
      (2 * ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖ +
        2 * (P.c_n + P.c_p) *
          Classical.choose (exists_h1_l4_bound hN hbdd hconv) *
          Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) + 1) *
        Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) := by
  let C_v4 := Classical.choose (exists_h1_l4_bound hN hbdd hconv)
  have hCv4_spec := Classical.choose_spec (exists_h1_l4_bound hN hbdd hconv)
  have hCv4 : 0 < C_v4 := hCv4_spec.1
  have hL4_val := hCv4_spec.2
  let C_g4 := Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCg4_spec := Classical.choose_spec (exists_grad_wkp2_l4_bound hN hbdd hconv)
  have hCg4 : 0 < C_g4 := hCg4_spec.1
  have hL4_grad := hCg4_spec.2
  let C_v2 : ℝ := ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖
  have hCv2_nn : 0 ≤ C_v2 :=
    norm_nonneg (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  let C₁ : ℝ := 2 * C_v2
  let C₂ : ℝ := 2 * (P.c_n + P.c_p) * C_v4 * C_g4
  have hC1 : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC2 : 0 ≤ C₂ := by
    have := P.hc_n.le; have := P.hc_p.le; dsimp only [C₂]; positivity
  have hCL_pos : 0 < C₁ + C₂ + 1 := by linarith
  change _ ≤ (C₁ + C₂ + 1) * Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2)
  let S : ℝ := Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hsqrt_h : ‖h₂ - h₁‖ ≤ S :=
    (Real.sqrt_sq (norm_nonneg (h₂ - h₁))).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg |lam₂ - lam₁|]))
  have hsqrt_lam : |lam₂ - lam₁| ≤ S :=
    (Real.sqrt_sq (abs_nonneg (lam₂ - lam₁))).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖h₂ - h₁‖]))
  refine (driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁).opNorm_le_bound
    (mul_nonneg hCL_pos.le hS) fun h' ↦ ?_
  have hρ_diff : ‖(h₂ - h₁).1‖ ≤ ‖h₂ - h₁‖ := le_max_left _ _
  have hσ_diff : ‖(h₂ - h₁).2.1‖ ≤ ‖h₂ - h₁‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hτ_diff : ‖(h₂ - h₁).2.2‖ ≤ ‖h₂ - h₁‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hρ' : ‖h'.1‖ ≤ ‖h'‖ := le_max_left _ _
  have hσ' : ‖h'.2.1‖ ≤ ‖h'‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hτ' : ‖h'.2.2‖ ≤ ‖h'‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hcomp1 : ‖((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').1‖ ≤ (C₁ + C₂ + 1) * S * ‖h'‖ := by
    have hsub1 : ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
        driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').1 =
        (driftDiffusionFh hN hbdd hconv P h₂ lam₂ h').1 -
          (driftDiffusionFh hN hbdd hconv P h₁ lam₁ h').1 :=
      rfl
    have heq1 : ((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
        driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').1 =
        (lam₂ - lam₁) • (TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)) := by
      refine (hsub1.trans (congrArg₂ (· - ·)
        (driftDiffusionFh_fst_apply hN hbdd hconv P h₂ lam₂ h')
        (driftDiffusionFh_fst_apply hN hbdd hconv P h₁ lam₁ h'))).trans ?_
      exact addGroup_fh1_diff lam₁ lam₂ _ _ _
    rw [heq1, norm_smul, Real.norm_eq_abs]
    have hv1 : ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2)‖ ≤ C_v2 * ‖h'‖ := by
      rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2)]
      exact ((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hσ' hCv2_nn)
    have hv2 : ‖TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ C_v2 * ‖h'‖ := by
      rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2)]
      exact ((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hτ' hCv2_nn)
    have hv_diff : ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ C₁ * ‖h'‖ := by
      calc ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
              TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖
          ≤ ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2)‖ +
              ‖TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖ := norm_sub_le _ _
        _ ≤ C_v2 * ‖h'‖ + C_v2 * ‖h'‖ := add_le_add hv1 hv2
        _ = C₁ * ‖h'‖ := by dsimp only [C₁]; ring
    have h4 : |lam₂ - lam₁| * ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ C₁ * S * ‖h'‖ := by
      calc |lam₂ - lam₁| * ‖TauCeti.W1p.value (h'.2.1 : TauCeti.W1p volume Omega 2) -
            TauCeti.W1p.value (h'.2.2 : TauCeti.W1p volume Omega 2)‖
          ≤ |lam₂ - lam₁| * (C₁ * ‖h'‖) :=
            mul_le_mul_of_nonneg_left hv_diff (abs_nonneg _)
        _ = C₁ * |lam₂ - lam₁| * ‖h'‖ := by ring
        _ ≤ C₁ * S * ‖h'‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_lam hC1) (norm_nonneg h')
    have hC1_le : C₁ ≤ C₁ + C₂ + 1 := by linarith
    exact h4.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1_le hS) (norm_nonneg h'))
  have hcomp2 : ‖((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.1‖ ≤ (C₁ + C₂ + 1) * S * ‖h'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hCL_pos.le hS) (norm_nonneg h')) fun φ ↦ ?_
    have heq := (congrArg norm
      (fh_snd_fst_diff_integral_eq hN hbdd hconv P h₁ h₂ h' lam₁ lam₂ φ)).trans
      ((norm_neg _).trans (Real.norm_eq_abs _))
    have hb := fh_bilin_weak_norm_le hN hbdd hconv P.hc_n hCv4 hCg4
      hL4_val hL4_grad (hρ_diff.trans hsqrt_h) (hσ_diff.trans hsqrt_h) hρ' hσ' φ
    have hcn_le : 2 * P.c_n * C_v4 * C_g4 ≤ C₁ + C₂ + 1 := by
      have hpos : 0 ≤ 2 * P.c_p * C_v4 * C_g4 := by have := P.hc_p.le; positivity
      have hsum : 2 * P.c_n * C_v4 * C_g4 + 2 * P.c_p * C_v4 * C_g4 = C₂ := by
        dsimp only [C₂]; ring
      linarith
    exact heq.trans_le (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcn_le hS) (norm_nonneg h')) (norm_nonneg φ)))
  have hcomp3 : ‖((driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁) h').2.2‖ ≤ (C₁ + C₂ + 1) * S * ‖h'‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (mul_nonneg hCL_pos.le hS) (norm_nonneg h')) fun ψ ↦ ?_
    have heq := (congrArg norm
      (fh_snd_snd_diff_integral_eq hN hbdd hconv P h₁ h₂ h' lam₁ lam₂ ψ)).trans
      (Real.norm_eq_abs _)
    have hb := fh_bilin_weak_norm_le hN hbdd hconv P.hc_p hCv4 hCg4
      hL4_val hL4_grad (hρ_diff.trans hsqrt_h) (hτ_diff.trans hsqrt_h) hρ' hτ' ψ
    have hcp_le : 2 * P.c_p * C_v4 * C_g4 ≤ C₁ + C₂ + 1 := by
      have hpos : 0 ≤ 2 * P.c_n * C_v4 * C_g4 := by have := P.hc_n.le; positivity
      have hsum : 2 * P.c_p * C_v4 * C_g4 + 2 * P.c_n * C_v4 * C_g4 = C₂ := by
        dsimp only [C₂]; ring
      linarith
    exact heq.trans_le (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcp_le hS) (norm_nonneg h')) (norm_nonneg ψ)))
  exact max_le hcomp1 (max_le hcomp2 hcomp3)

/-- Explicit global Lipschitz bound for `driftDiffusionFh` with constant `homotopyLipConst`
(`Proposition 3.2`, `\label{Lipw}`). -/
theorem norm_driftDiffusionFh_sub_le (P : DriftDiffusionParams N Omega)
    (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ) :
    ‖driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
      driftDiffusionFh hN hbdd hconv P h₁ lam₁‖ ≤
      homotopyLipConst hN hbdd hconv P *
        Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) := by
  have hraw := driftDiffusionFh_lipschitz_raw hN hbdd hconv P h₁ h₂ lam₁ lam₂
  have hv2 : ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖ ≤ 1 :=
    norm_w1p_valueL_le_one
  have hconst : 2 * ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖ +
      2 * (P.c_n + P.c_p) * Classical.choose (exists_h1_l4_bound hN hbdd hconv) *
        Classical.choose (exists_grad_wkp2_l4_bound hN hbdd hconv) + 1 ≤
      homotopyLipConst hN hbdd hconv P := by
    dsimp only [homotopyLipConst]
    linarith
  exact hraw.trans (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _))

/-- Global Lipschitz continuity of $F_h$ in $(h, \lambda)$ (`Proposition 3.2`, `\label{Lipw}`). -/
theorem exists_lipschitz_driftDiffusionFh (P : DriftDiffusionParams N Omega) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ),
        ‖driftDiffusionFh hN hbdd hconv P h₂ lam₂ -
          driftDiffusionFh hN hbdd hconv P h₁ lam₁‖ ≤
          C_L * Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) :=
  ⟨homotopyLipConst hN hbdd hconv P, homotopyLipConst_pos hN hbdd hconv P,
    fun h₁ h₂ lam₁ lam₂ ↦ norm_driftDiffusionFh_sub_le hN hbdd hconv P h₁ h₂ lam₁ lam₂⟩

/-- Explicit global Lipschitz bound for `driftDiffusionFlam` with constant `3`
(`Proposition 3.3`, `\label{Lipmu}`). -/
theorem norm_driftDiffusionFlam_sub_le (P : DriftDiffusionParams N Omega)
    (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ) :
    ‖driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁‖ ≤
      3 * Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) := by
  have hv2 : ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖ ≤ 1 :=
    norm_w1p_valueL_le_one
  let C_v : ℝ := ‖TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)‖
  have hCv_nn : 0 ≤ C_v :=
    norm_nonneg (TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2))
  have hCv_pos : 0 < 2 * C_v + 1 := by linarith
  have hraw : ‖driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁‖ ≤
      (2 * C_v + 1) * Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) := by
    let S : ℝ := Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    have hsqrt_h : ‖h₂ - h₁‖ ≤ S :=
      (Real.sqrt_sq (norm_nonneg (h₂ - h₁))).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg |lam₂ - lam₁|]))
    refine (driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁).opNorm_le_bound
      (mul_nonneg hCv_pos.le hS) fun θ ↦ ?_
    have hσ_diff : ‖(h₂ - h₁).2.1‖ ≤ ‖h₂ - h₁‖ := (le_max_left _ _).trans (le_max_right _ _)
    have hτ_diff : ‖(h₂ - h₁).2.2‖ ≤ ‖h₂ - h₁‖ := (le_max_right _ _).trans (le_max_right _ _)
    have hvσ :
        ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2)‖ ≤
          C_v * ‖h₂ - h₁‖ := by
      rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2)]
      exact ((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hσ_diff hCv_nn)
    have hvτ :
        ‖TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖ ≤
          C_v * ‖h₂ - h₁‖ := by
      rw [← TauCeti.W1p.valueL_apply (mu := volume) (Omega := Omega) (p := 2)]
      exact ((TauCeti.W1p.valueL (mu := volume) (Omega := Omega) (p := 2)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hτ_diff hCv_nn)
    have hv_le : ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) -
        TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖ ≤
        2 * C_v * ‖h₂ - h₁‖ := by
      calc ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) -
              TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖
          ≤ ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2)‖ +
              ‖TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖ :=
            norm_sub_le _ _
        _ ≤ C_v * ‖h₂ - h₁‖ + C_v * ‖h₂ - h₁‖ := add_le_add hvσ hvτ
        _ = 2 * C_v * ‖h₂ - h₁‖ := by ring
    have heq1 : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).1 =
        θ • (TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)) := by
      have hsub1 : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).1 =
          (driftDiffusionFlam P h₂ θ).1 - (driftDiffusionFlam P h₁ θ).1 :=
        rfl
      have heq_f : (driftDiffusionFlam P h₂ θ).1 - (driftDiffusionFlam P h₁ θ).1 =
          θ • (TauCeti.W1p.value ((h₂.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
            TauCeti.W1p.value ((h₂.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) -
          θ • (TauCeti.W1p.value ((h₁.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
            TauCeti.W1p.value ((h₁.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) :=
        congrArg₂ (· - ·)
          (congrArg Prod.fst (driftDiffusionFlam_apply P h₂ θ))
          (congrArg Prod.fst (driftDiffusionFlam_apply P h₁ θ))
      have hvs : TauCeti.W1p.value ((h₂.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
          TauCeti.W1p.value ((h₁.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) =
          TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) :=
        (w1p_val_add_sub_cancel (h₁.2.1 : TauCeti.W1p volume Omega 2)
          (h₂.2.1 : TauCeti.W1p volume Omega 2) P.a_n).trans
          (congrArg TauCeti.W1p.value (state_coe21_sub h₁ h₂).symm)
      have hvt : TauCeti.W1p.value ((h₂.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) -
          TauCeti.W1p.value ((h₁.2.2 : TauCeti.W1p volume Omega 2) + P.a_p) =
          TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2) :=
        (w1p_val_add_sub_cancel (h₁.2.2 : TauCeti.W1p volume Omega 2)
          (h₂.2.2 : TauCeti.W1p volume Omega 2) P.a_p).trans
          (congrArg TauCeti.W1p.value (state_coe22_sub h₁ h₂).symm)
      exact (hsub1.trans heq_f).trans ((addGroup_flam_diff θ _ _ _ _).trans
        (congrArg (θ • ·) (congrArg₂ (· - ·) hvs hvt)))
    have h2Cv_le : 2 * C_v ≤ 2 * C_v + 1 := by linarith
    have hbound : ‖((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).1‖ ≤
        (2 * C_v + 1) * S * ‖θ‖ := by
      rw [heq1, norm_smul, Real.norm_eq_abs]
      have h4 : |θ| * ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) -
          TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖ ≤
          (2 * C_v + 1) * S * |θ| := by
        calc |θ| * ‖TauCeti.W1p.value ((h₂ - h₁).2.1 : TauCeti.W1p volume Omega 2) -
              TauCeti.W1p.value ((h₂ - h₁).2.2 : TauCeti.W1p volume Omega 2)‖
            ≤ |θ| * (2 * C_v * ‖h₂ - h₁‖) := mul_le_mul_of_nonneg_left hv_le (abs_nonneg θ)
          _ ≤ |θ| * ((2 * C_v + 1) * ‖h₂ - h₁‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2Cv_le (norm_nonneg _)) (abs_nonneg θ)
          _ ≤ |θ| * ((2 * C_v + 1) * S) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsqrt_h hCv_pos.le) (abs_nonneg θ)
          _ = (2 * C_v + 1) * S * |θ| := by ring
      exact h4
    have hzero21 : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.1 = 0 := by
      have hs : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.1 =
          (driftDiffusionFlam P h₂ θ).2.1 - (driftDiffusionFlam P h₁ θ).2.1 :=
        rfl
      refine (hs.trans (congrArg₂ (· - ·)
        (congrArg (fun x ↦ x.2.1) (driftDiffusionFlam_apply P h₂ θ))
        (congrArg (fun x ↦ x.2.1) (driftDiffusionFlam_apply P h₁ θ)))).trans ?_
      exact sub_self 0
    have hzero22 : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.2 = 0 := by
      have hs : ((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.2 =
          (driftDiffusionFlam P h₂ θ).2.2 - (driftDiffusionFlam P h₁ θ).2.2 :=
        rfl
      refine (hs.trans (congrArg₂ (· - ·)
        (congrArg (fun x ↦ x.2.2) (driftDiffusionFlam_apply P h₂ θ))
        (congrArg (fun x ↦ x.2.2) (driftDiffusionFlam_apply P h₁ θ)))).trans ?_
      exact sub_self 0
    have h021 : ‖((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.1‖ ≤
        (2 * C_v + 1) * S * ‖θ‖ := by
      rw [hzero21, norm_zero]
      exact mul_nonneg (mul_nonneg hCv_pos.le hS) (norm_nonneg θ)
    have h022 : ‖((driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁) θ).2.2‖ ≤
        (2 * C_v + 1) * S * ‖θ‖ := by
      rw [hzero22, norm_zero]
      exact mul_nonneg (mul_nonneg hCv_pos.le hS) (norm_nonneg θ)
    exact max_le hbound (max_le h021 h022)
  have hle3 : 2 * C_v + 1 ≤ 3 := by dsimp only [C_v]; linarith
  exact hraw.trans (mul_le_mul_of_nonneg_right hle3 (Real.sqrt_nonneg _))

/-- Global Lipschitz bound for `driftDiffusionFlam` using the shared constant `homotopyLipConst`
(`Proposition 3.3`, `\label{Lipmu}`). -/
theorem norm_driftDiffusionFlam_sub_le_homotopyLipConst (P : DriftDiffusionParams N Omega)
    (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ) :
    ‖driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁‖ ≤
      homotopyLipConst hN hbdd hconv P *
        Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) :=
  (norm_driftDiffusionFlam_sub_le P h₁ h₂ lam₁ lam₂).trans
    (mul_le_mul_of_nonneg_right (homotopyLipConst_three_le hN hbdd hconv P)
      (Real.sqrt_nonneg _))

/-- Global Lipschitz continuity of $F_\lambda$ in $(h, \lambda)$ (`Proposition 3.3`,
`\label{Lipmu}`). -/
theorem exists_lipschitz_driftDiffusionFlam (P : DriftDiffusionParams N Omega) :
    ∃ C_L : ℝ, 0 < C_L ∧
      ∀ (h₁ h₂ : DriftDiffusionState N Omega) (lam₁ lam₂ : ℝ),
        ‖driftDiffusionFlam P h₂ - driftDiffusionFlam P h₁‖ ≤
          C_L * Real.sqrt (‖h₂ - h₁‖ ^ 2 + |lam₂ - lam₁| ^ 2) :=
  ⟨3, by norm_num, fun h₁ h₂ lam₁ lam₂ ↦
    norm_driftDiffusionFlam_sub_le P h₁ h₂ lam₁ lam₂⟩

/-- Uniform narrow-domain bound on the parameter derivative $F_\lambda(h, \lambda)$ (`Lemma 3.4`):
if $\Omega$ has width $d > 0$ and $\|h\|_{\mathcal{H}} \le R$, then
$\|F_\lambda(h, \lambda)\| \le \|a_n\|_{L^2(\Omega)} + \|a_p\|_{L^2(\Omega)} + (2d / \sqrt{2}) R$.
-/
theorem norm_driftDiffusionFlam_le (hN : N = 2 ∨ N = 3) (P : DriftDiffusionParams N Omega)
    (h : DriftDiffusionState N Omega) {d R : ℝ}
    (hwidth : HasDomainWidth (Omega : Set (EuclideanSpace ℝ (Fin N))) d)
    (hh : ‖h‖ ≤ R) :
    ‖driftDiffusionFlam P h‖ ≤
      ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R := by
  have : NeZero N := by rcases hN with rfl | rfl <;> exact ⟨by decide⟩
  have hd : 0 < d := (hasDomainWidth_def _ _).1 hwidth |>.1
  have hR : 0 ≤ R := (norm_nonneg h).trans hh
  have hcoeff : 0 ≤ d / Real.sqrt 2 := by positivity
  have hσ_diff : ‖(h.2.1 : TauCeti.W1p volume Omega 2)‖ ≤ R :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hh
  have hτ_diff : ‖(h.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ R :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hh
  have hσ_l2 : ‖TauCeti.W1p.value (h.2.1 : TauCeti.W1p volume Omega 2)‖ ≤ (d / Real.sqrt 2) * R :=
    (poincare_l2_le_width_div_sqrt_two hwidth h.2.1).trans
      (mul_le_mul_of_nonneg_left ((TauCeti.W1p.norm_gradient_le _).trans hσ_diff) hcoeff)
  have hτ_l2 : ‖TauCeti.W1p.value (h.2.2 : TauCeti.W1p volume Omega 2)‖ ≤ (d / Real.sqrt 2) * R :=
    (poincare_l2_le_width_div_sqrt_two hwidth h.2.2).trans
      (mul_le_mul_of_nonneg_left ((TauCeti.W1p.norm_gradient_le _).trans hτ_diff) hcoeff)
  refine (driftDiffusionFlam P h).opNorm_le_bound (by positivity) fun θ ↦ ?_
  have h1 : (driftDiffusionFlam P h θ).1 =
      θ • (TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
        TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)) :=
    congrArg Prod.fst (driftDiffusionFlam_apply P h θ)
  have h21 : (driftDiffusionFlam P h θ).2.1 = 0 :=
    congrArg (fun x ↦ x.2.1) (driftDiffusionFlam_apply P h θ)
  have h22 : (driftDiffusionFlam P h θ).2.2 = 0 :=
    congrArg (fun x ↦ x.2.2) (driftDiffusionFlam_apply P h θ)
  have hvs := w1p_value_add (h.2.1 : TauCeti.W1p volume Omega 2) P.a_n
  have hvt := w1p_value_add (h.2.2 : TauCeti.W1p volume Omega 2) P.a_p
  have hv_le : ‖TauCeti.W1p.value ((h.2.1 : TauCeti.W1p volume Omega 2) + P.a_n) -
      TauCeti.W1p.value ((h.2.2 : TauCeti.W1p volume Omega 2) + P.a_p)‖ ≤
      ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R := by
    rw [hvs, hvt]
    calc ‖TauCeti.W1p.value (h.2.1 : TauCeti.W1p volume Omega 2) + TauCeti.W1p.value P.a_n -
          (TauCeti.W1p.value (h.2.2 : TauCeti.W1p volume Omega 2) + TauCeti.W1p.value P.a_p)‖
        = ‖TauCeti.W1p.value P.a_n - TauCeti.W1p.value P.a_p +
            (TauCeti.W1p.value (h.2.1 : TauCeti.W1p volume Omega 2) -
              TauCeti.W1p.value (h.2.2 : TauCeti.W1p volume Omega 2))‖ := by congr 1; abel
      _ ≤ ‖TauCeti.W1p.value P.a_n - TauCeti.W1p.value P.a_p‖ +
            ‖TauCeti.W1p.value (h.2.1 : TauCeti.W1p volume Omega 2) -
              TauCeti.W1p.value (h.2.2 : TauCeti.W1p volume Omega 2)‖ := norm_add_le _ _
      _ ≤ (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
            (‖TauCeti.W1p.value (h.2.1 : TauCeti.W1p volume Omega 2)‖ +
              ‖TauCeti.W1p.value (h.2.2 : TauCeti.W1p volume Omega 2)‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖) +
            ((d / Real.sqrt 2) * R + (d / Real.sqrt 2) * R) :=
          add_le_add le_rfl (add_le_add hσ_l2 hτ_l2)
      _ = ‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R := by
          ring
  have hbound : ‖(driftDiffusionFlam P h θ).1‖ ≤
      (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R) *
        ‖θ‖ := by
    rw [h1, norm_smul, Real.norm_eq_abs]
    calc |θ| * _ ≤ |θ| * (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ +
            (2 * d / Real.sqrt 2) * R) := mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
      _ = _ := by ring
  have h021 : ‖(driftDiffusionFlam P h θ).2.1‖ ≤
      (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R) *
        ‖θ‖ := by
    rw [h21, norm_zero]; positivity
  have h022 : ‖(driftDiffusionFlam P h θ).2.2‖ ≤
      (‖TauCeti.W1p.value P.a_n‖ + ‖TauCeti.W1p.value P.a_p‖ + (2 * d / Real.sqrt 2) * R) *
        ‖θ‖ := by
    rw [h22, norm_zero]; positivity
  exact max_le hbound (max_le h021 h022)

end LipschitzAndUniformBounds

end Papers.arxiv_2412_01918
