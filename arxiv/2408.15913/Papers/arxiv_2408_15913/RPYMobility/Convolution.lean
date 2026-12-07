module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v3.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.RPYMobility.Tensor

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Convolution Square-Root Identity for the RPY Mobility Tensor

This module proves the exact three-dimensional $L^2(\mathbb{R}^3)$ convolution square-root
identity for the Rotne--Prager--Yamakawa (RPY) mobility tensor in Section 3.1 of Maxian and Donev
(`arXiv:2408.15913v3`) under standard Lean axioms, reducing the general two-blob integral via
$O(3)$ frame equivariance to cylindrical coordinates and passing to the coinciding-blob limit by
dominated convergence.

## Main declarations

- `integral_HKernel_mulVec_dotProduct_eq_rpyTensor`: exact convolution identity
  $\int_{\mathbb{R}^3} (\mathbf{H}_{\mu,a}(\mathbf{z}-\mathbf{x}) F_1) \cdot
  (\mathbf{H}_{\mu,a}(\mathbf{z}-\mathbf{y}) F_2)\, d\mathbf{z}
  = F_1 \cdot \mathbf{M}_{\mathrm{RPY}}(\mathbf{x},\mathbf{y}; a) F_2$.

## Source correspondence

Corresponds to `NonLocalHydroTemporal.tex` (`arXiv:2408.15913v3`),
Section 3.1 (`\label{sec:Mob}`, `\eqref{eq:MbttRPY}`, lines 418--429).

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix MeasureTheory
open scoped Kronecker MatrixOrder InnerProductSpace RealInnerProductSpace Topology Finset ENNReal

namespace Papers.arxiv_2408_15913

private def euc3ToZ2XY : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private lemma measurePreserving_euc3ToZ2XY : MeasurePreserving euc3ToZ2XY volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans
      ((MeasurePreserving.id _).prod (volume_preserving_finTwoArrow ℝ)))

private lemma norm_sq_euc3 (z : EuclideanSpace ℝ (Fin 3)) :
    ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]


private def coordSwapEquiv (i j : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 (fun k ↦ z (Equiv.swap i j k))
  invFun z := WithLp.toLp 2 (fun k ↦ z (Equiv.swap i j k))
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp
  left_inv z := by ext k; simp [Equiv.swap_apply_self]
  right_inv z := by ext k; simp [Equiv.swap_apply_self]
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Equiv.sum_comp (Equiv.swap i j) fun k ↦ z k ^ 2

private def coordNegEquiv (i : Fin 3) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun z := WithLp.toLp 2 (fun k ↦ if k = i then -z k else z k)
  invFun z := WithLp.toLp 2 (fun k ↦ if k = i then -z k else z k)
  map_add' x y := by ext k; dsimp only [WithLp.ofLp_toLp, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c z := by
    ext k; dsimp only [WithLp.ofLp_toLp, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv z := by ext k; dsimp only [WithLp.ofLp_toLp]; split_ifs <;> simp
  right_inv z := by ext k; dsimp only [WithLp.ofLp_toLp]; split_ifs <;> simp
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by
      change ‖if k = i then -z k else z k‖ ^ 2 = ‖z k‖ ^ 2; split_ifs <;> simp

private lemma cross_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : (c • u) ⨯₃ v = c • (u ⨯₃ v) := by
  ext i
  match i with
  | 0 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero]; ring
  | 1 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  | 2 =>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private def e2Vec : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

private lemma e2Vec_norm : ‖e2Vec‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_euc3]; simp [e2Vec]


private lemma integral_axis_cylindrical {R a α β : ℝ} (ha : 0 < a) (_hR : 0 < R)
    {φ : ℝ → ℝ} {Ival : ℝ}
    (hint : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
      else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
        (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) volume)
    (hval : ∀ z₂ ∈ Set.Iio (R / 2),
      IntegrableOn (fun ρ ↦
        if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0
        else (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) /
          ((ρ ^ 2 + z₂ ^ 2) * Real.sqrt (ρ ^ 2 + z₂ ^ 2) *
            ((ρ ^ 2 + (z₂ - R) ^ 2) * Real.sqrt (ρ ^ 2 + (z₂ - R) ^ 2)))) (Set.Ioi 0) →
      ∫ ρ in Set.Ioi (0 : ℝ),
        (if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0
         else (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) /
           ((ρ ^ 2 + z₂ ^ 2) * Real.sqrt (ρ ^ 2 + z₂ ^ 2) *
            ((ρ ^ 2 + (z₂ - R) ^ 2) * Real.sqrt (ρ ^ 2 + (z₂ - R) ^ 2)))) =
        φ z₂)
    (hz2_int : ∫ z₂ in Set.Iio (R / 2), φ z₂ = Ival) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
      (if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
       else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
         (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) = 4 * Real.pi * Ival := by
  let h : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
    else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) / (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)
  let g : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    if p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2 ≤ a ^ 2 ∨
        p.2.1 ^ 2 + p.2.2 ^ 2 + (p.1 - R) ^ 2 ≤ a ^ 2 then 0
    else (α * (p.2.1 ^ 2 + p.2.2 ^ 2) + β * p.1 * (p.1 - R)) /
      ((p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2) * Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + p.1 ^ 2) *
        ((p.2.1 ^ 2 + p.2.2 ^ 2 + (p.1 - R) ^ 2) *
          Real.sqrt (p.2.1 ^ 2 + p.2.2 ^ 2 + (p.1 - R) ^ 2)))
  have heq : h = fun z ↦ g (euc3ToZ2XY z) := by
    ext z
    have heuc : euc3ToZ2XY z = (z 2, (z 0, z 1)) := rfl
    rw [heuc]
    have hnsq1 : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := norm_sq_euc3 z
    have hnsq2 : ‖z - R • e2Vec‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + (z 2 - R) ^ 2 := by
      rw [norm_sq_euc3]; simp [e2Vec]
    have hn3_1 : ‖z‖ ^ 3 = ‖z‖ ^ 2 * Real.sqrt (‖z‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]; ring
    have hn3_2 : ‖z - R • e2Vec‖ ^ 3 =
        ‖z - R • e2Vec‖ ^ 2 * Real.sqrt (‖z - R • e2Vec‖ ^ 2) := by
      rw [Real.sqrt_sq (norm_nonneg _)]; ring
    have hle1 : ‖z‖ ≤ a ↔ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 ≤ a ^ 2 := by
      rw [← hnsq1]; constructor <;> intro hl
      · exact sq_le_sq' (by linarith [norm_nonneg z]) hl
      · exact (abs_le_of_sq_le_sq' hl ha.le).2
    have hle2 : ‖z - R • e2Vec‖ ≤ a ↔ z 0 ^ 2 + z 1 ^ 2 + (z 2 - R) ^ 2 ≤ a ^ 2 := by
      rw [← hnsq2]; constructor <;> intro hl
      · exact sq_le_sq' (by linarith [norm_nonneg (z - R • e2Vec)]) hl
      · exact (abs_le_of_sq_le_sq' hl ha.le).2
    simp only [h, g, hle1, hle2, hn3_1, hn3_2, hnsq1, hnsq2]
  have hint_g : Integrable g (volume : Measure (ℝ × (ℝ × ℝ))) := by
    rw [← measurePreserving_euc3ToZ2XY.integrable_comp_emb euc3ToZ2XY.measurableEmbedding]
    change Integrable (fun z ↦ g (euc3ToZ2XY z)) volume; rw [← heq]; exact hint
  change (∫ z, h z) = _
  rw [heq, measurePreserving_euc3ToZ2XY.integral_comp euc3ToZ2XY.measurableEmbedding g]
  change (∫ p : ℝ × (ℝ × ℝ), g p ∂(volume.prod volume)) = _
  rw [integral_prod g hint_g]
  have hint_z2 : Integrable (fun z₂ : ℝ ↦ ∫ q : ℝ × ℝ, g (z₂, q)) volume :=
    hint_g.integral_prod_left
  have hsymm : ∀ z₂ q, g (R - z₂, q) = g (z₂, q) := fun z₂ q ↦ by
    have hs1 : (R - z₂) ^ 2 = (z₂ - R) ^ 2 := by ring
    have hs2 : ((R - z₂) - R) ^ 2 = z₂ ^ 2 := by ring
    have hs3 : (R - z₂) * ((R - z₂) - R) = z₂ * (z₂ - R) := by ring
    by_cases h1 : q.1 ^ 2 + q.2 ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ q.1 ^ 2 + q.2 ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2
    · have h1' : q.1 ^ 2 + q.2 ^ 2 + (R - z₂) ^ 2 ≤ a ^ 2 ∨
          q.1 ^ 2 + q.2 ^ 2 + (R - z₂ - R) ^ 2 ≤ a ^ 2 := by
        rw [hs1, hs2]; exact h1.symm
      simp only [g, h1, h1', ↓reduceIte]
    · have h1' :
          ¬ (q.1 ^ 2 + q.2 ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 ∨ q.1 ^ 2 + q.2 ^ 2 + z₂ ^ 2 ≤ a ^ 2) :=
        fun h ↦ h1 h.symm
      simp only [g, hs1, hs2, h1, h1', ↓reduceIte]; ring
  have hhalf : ∫ z₂ : ℝ, (∫ q : ℝ × ℝ, g (z₂, q)) =
      2 * ∫ z₂ in Set.Iio (R / 2), (∫ q : ℝ × ℝ, g (z₂, q)) := by
    have hsplit : (Set.univ : Set ℝ) \ {R / 2} = Set.Iio (R / 2) ∪ Set.Ioi (R / 2) := by
      ext z₂
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, Set.mem_union,
        Set.mem_Iio, Set.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hmp : MeasurePreserving (fun z₂ : ℝ ↦ R - z₂) volume volume :=
      (measurePreserving_add_left volume R).comp (Measure.measurePreserving_neg volume)
    have hemb : MeasurableEmbedding (fun z₂ : ℝ ↦ R - z₂) := by
      have heq_f : (fun z₂ : ℝ ↦ R - z₂) = (fun x ↦ R + x) ∘ (fun x ↦ -x) := by ext x; simp; ring
      rw [heq_f]
      exact (Homeomorph.addLeft R).measurableEmbedding.comp (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun z₂ : ℝ ↦ R - z₂) ⁻¹' Set.Ioi (R / 2) = Set.Iio (R / 2) := by
      ext z₂; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
      constructor <;> intro h <;> linarith
    have hIoi : ∫ z₂ in Set.Ioi (R / 2), (∫ q : ℝ × ℝ, g (z₂, q)) =
        ∫ z₂ in Set.Iio (R / 2), (∫ q : ℝ × ℝ, g (z₂, q)) := by
      rw [← hmp.setIntegral_preimage_emb hemb (fun z₂ ↦ ∫ q : ℝ × ℝ, g (z₂, q)) (Set.Ioi (R / 2)),
        hpre]
      exact setIntegral_congr_fun (μ := volume) measurableSet_Iio fun z₂ _ ↦ by simp_rw [hsymm]
    have hcompl : ∫ z₂ in (Set.univ : Set ℝ) \ {R / 2}, (∫ q : ℝ × ℝ, g (z₂, q)) =
        ∫ z₂ : ℝ, (∫ q : ℝ × ℝ, g (z₂, q)) := by
      rw [← setIntegral_univ]; congr 1
      rw [Set.sdiff_eq, Set.univ_inter, restrict_compl_singleton, Measure.restrict_univ]
    have hdisj : Disjoint (Set.Iio (R / 2)) (Set.Ioi (R / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2
    rw [← hcompl, hsplit,
      setIntegral_union hdisj measurableSet_Ioi hint_z2.integrableOn hint_z2.integrableOn,
      hIoi, two_mul]
  have hpol_ae : ∀ᵐ z₂ : ℝ, z₂ ∈ Set.Iio (R / 2) →
      (∫ q : ℝ × ℝ, g (z₂, q)) = 2 * Real.pi * φ z₂ := by
    filter_upwards [hint_g.prod_right_ae] with z₂ hq hz₂
    rw [← integral_comp_polarCoord_symm]
    let fr : ℝ → ℝ := fun ρ ↦
      if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0
      else (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) /
        ((ρ ^ 2 + z₂ ^ 2) * Real.sqrt (ρ ^ 2 + z₂ ^ 2) *
          ((ρ ^ 2 + (z₂ - R) ^ 2) * Real.sqrt (ρ ^ 2 + (z₂ - R) ^ 2)))
    have hsc : ∀ p : ℝ × ℝ, (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 :=
      fun p ↦ by
        calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
          _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hpol : ∫ p in polarCoord.target, p.1 • g (z₂, polarCoord.symm p) =
        ∫ p in polarCoord.target, fr p.1 := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p _ ↦ ?_
      by_cases h : p.1 ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ p.1 ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2
      · simp [g, polarCoord_symm_apply, hsc p, smul_eq_mul, fr, h]
      · simp only [g, polarCoord_symm_apply, hsc p, smul_eq_mul, fr, h, ↓reduceIte]; ring
    have hm_fr : Measurable fr := by
      have hm1 : Measurable fun ρ : ℝ ↦ ρ ^ 2 + z₂ ^ 2 :=
        (measurable_id.pow_const 2).add measurable_const
      have hm2 : Measurable fun ρ : ℝ ↦ ρ ^ 2 + (z₂ - R) ^ 2 :=
        (measurable_id.pow_const 2).add measurable_const
      refine Measurable.ite ((measurableSet_le hm1 measurable_const).union
        (measurableSet_le hm2 measurable_const)) measurable_const ?_
      exact (measurable_id.mul ((measurable_const.mul (measurable_id.pow_const 2)).add
        measurable_const)).div ((hm1.mul hm1.sqrt).mul (hm2.mul hm2.sqrt))
    have hphi_int : Integrable (fun p : ℝ × ℝ ↦ fr p.1)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod
          (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
      have hfin : ∫⁻ p in polarCoord.target, ‖fr p.1‖ₑ < ⊤ := by
        have hc : ∫⁻ p in polarCoord.target, ‖fr p.1‖ₑ =
            ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖g (z₂, polarCoord.symm p)‖ₑ := by
          refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
          have hfr_eq : fr p.1 = p.1 * g (z₂, polarCoord.symm p) := by
            by_cases h : p.1 ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ p.1 ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2
            · simp [fr, g, polarCoord_symm_apply, hsc p, h]
            · simp only [fr, g, polarCoord_symm_apply, hsc p, h, ↓reduceIte]; ring
          rw [hfr_eq, eNorm_mul, Real.eNorm_of_nonneg hp.1.le, smul_eq_mul]
        rw [hc, lintegral_comp_polarCoord_symm (fun q ↦ ‖g (z₂, q)‖ₑ)]
        exact hq.hasFiniteIntegral
      refine ⟨(hm_fr.comp measurable_fst).aestronglyMeasurable, ?_⟩
      change (∫⁻ p : ℝ × ℝ, ‖fr p.1‖ₑ ∂((volume.restrict _).prod (volume.restrict _))) < ⊤
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]; exact hfin
    have hfr_int : IntegrableOn fr (Set.Ioi (0 : ℝ)) := by
      refine ⟨hm_fr.aestronglyMeasurable, ?_⟩
      change (∫⁻ ρ in Set.Ioi (0 : ℝ), ‖fr ρ‖ₑ) < ⊤
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have hpi0 : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
        rw [ENNReal.ofReal_ne_zero_iff]; linarith [Real.pi_pos]
      have hprod : ∫⁻ p : ℝ × ℝ, ‖fr p.1‖ₑ
          ∂((volume.restrict (Set.Ioi (0 : ℝ))).prod
            (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
          (∫⁻ ρ in Set.Ioi (0 : ℝ), ‖fr ρ‖ₑ) * ENNReal.ofReal (2 * Real.pi) := by
        simpa [Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add, ← two_mul] using
          lintegral_prod_mul (μ := volume.restrict (Set.Ioi (0 : ℝ)))
            (ν := volume.restrict (Set.Ioo (-Real.pi) Real.pi))
            (f := fun ρ ↦ ‖fr ρ‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
            hm_fr.eNorm.aemeasurable aemeasurable_const
      have hlt := hphi_int.hasFiniteIntegral
      change (∫⁻ p : ℝ × ℝ, ‖fr p.1‖ₑ ∂_) < ⊤ at hlt
      rw [hprod, htop, ENNReal.top_mul hpi0] at hlt
      exact lt_irrefl ⊤ hlt
    rw [hpol, show polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi from rfl,
      show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict, integral_prod _ hphi_int]
    have hphi : ∀ ρ : ℝ, ∫ _ in Set.Ioo (-Real.pi) Real.pi, fr ρ = (2 * Real.pi) * fr ρ :=
      fun ρ ↦ by
        rw [setIntegral_const, smul_eq_mul,
          Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
        ring
    simp_rw [hphi]
    rw [integral_const_mul, hval z₂ hz₂ hfr_int]
  rw [hhalf, setIntegral_congr_ae (μ := volume) measurableSet_Iio hpol_ae]
  have hm : ∫ z₂ in Set.Iio (R / 2), (2 * Real.pi) * φ z₂ =
      (2 * Real.pi) * ∫ z₂ in Set.Iio (R / 2), φ z₂ :=
    integral_const_mul (2 * Real.pi) φ
  change 2 * ∫ z₂ in Set.Iio (R / 2), (2 * Real.pi) * φ z₂ = 4 * Real.pi * Ival
  rw [hm, hz2_int]; ring

private lemma radial_axis_integral {a R z₂ α β : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hz : z₂ < R / 2)
    (hfr_int : IntegrableOn (fun ρ : ℝ ↦
      if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0
      else (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) /
        ((ρ ^ 2 + z₂ ^ 2) * Real.sqrt (ρ ^ 2 + z₂ ^ 2) *
          ((ρ ^ 2 + (z₂ - R) ^ 2) * Real.sqrt (ρ ^ 2 + (z₂ - R) ^ 2)))) (Set.Ioi 0)) :
    ∫ ρ in Set.Ioi (0 : ℝ),
      (if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0
       else (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) /
         ((ρ ^ 2 + z₂ ^ 2) * Real.sqrt (ρ ^ 2 + z₂ ^ 2) *
          ((ρ ^ 2 + (z₂ - R) ^ 2) * Real.sqrt (ρ ^ 2 + (z₂ - R) ^ 2)))) =
      if |z₂| ≤ a then
        (α * (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) + (a ^ 2 - z₂ ^ 2)) +
          β * z₂ * (z₂ - R)) /
          (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) *
            (a + Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2)) ^ 2)
      else if z₂ < -a then (α + β) / (R - 2 * z₂) ^ 2
      else (α - β) / R ^ 2 := by
  let c₁ : ℝ := z₂ ^ 2
  let c₂ : ℝ := (z₂ - R) ^ 2
  have hc_lt : c₁ < c₂ := by dsimp only [c₁, c₂]; nlinarith
  let r₁ : ℝ → ℝ := fun ρ ↦ Real.sqrt (ρ ^ 2 + c₁)
  let r₂ : ℝ → ℝ := fun ρ ↦ Real.sqrt (ρ ^ 2 + c₂)
  let F : ℝ → ℝ := fun ρ ↦
    -(α * (r₁ ρ * r₂ ρ + ρ ^ 2) + β * z₂ * (z₂ - R)) / (r₁ ρ * r₂ ρ * (r₁ ρ + r₂ ρ) ^ 2)
  let f' : ℝ → ℝ := fun ρ ↦
    (ρ * (α * ρ ^ 2 + β * z₂ * (z₂ - R))) / ((ρ ^ 2 + c₁) * r₁ ρ * ((ρ ^ 2 + c₂) * r₂ ρ))
  let fr : ℝ → ℝ := fun ρ ↦
    if ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 ∨ ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2 then 0 else f' ρ
  let ρ₀ : ℝ := if |z₂| ≤ a then Real.sqrt (a ^ 2 - z₂ ^ 2) else 0
  have hρ₀_nn : 0 ≤ ρ₀ := by dsimp only [ρ₀]; split_ifs <;> positivity
  have hρ₀_pos : a ^ 2 ≤ ρ₀ ^ 2 + c₁ := by
    dsimp only [ρ₀, c₁]
    split_ifs with h
    · rw [Real.sq_sqrt (sub_nonneg.mpr ((sq_abs z₂).symm ▸ by gcongr))]; ring_nf; exact le_rfl
    · have hza : a ^ 2 < z₂ ^ 2 := (sq_abs z₂).symm ▸ by gcongr; exact not_le.mp h
      linarith
  have hderiv : ∀ ρ ∈ Set.Ici ρ₀, HasDerivAt F (f' ρ) ρ := fun ρ hρ ↦ by
    have hpos1 : 0 < ρ ^ 2 + c₁ := by
      have : ρ₀ ^ 2 ≤ ρ ^ 2 := sq_le_sq' (by linarith [Set.mem_Ici.mp hρ]) hρ
      linarith [sq_pos_of_pos ha]
    have hpos2 : 0 < ρ ^ 2 + c₂ := lt_trans hpos1 (by linarith)
    have hr1_pos : 0 < r₁ ρ := Real.sqrt_pos.mpr hpos1
    have hr2_pos : 0 < r₂ ρ := Real.sqrt_pos.mpr hpos2
    have hd1 : HasDerivAt r₁ (ρ / r₁ ρ) ρ := by
      dsimp only [r₁]
      convert ((hasDerivAt_pow 2 ρ).add_const c₁).sqrt hpos1.ne' using 1
      simp only [Nat.cast_ofNat]; field_simp; ring
    have hd2 : HasDerivAt r₂ (ρ / r₂ ρ) ρ := by
      dsimp only [r₂]
      convert ((hasDerivAt_pow 2 ρ).add_const c₂).sqrt hpos2.ne' using 1
      simp only [Nat.cast_ofNat]; field_simp; ring
    have hnum : HasDerivAt (fun x ↦ -(α * (r₁ x * r₂ x + x ^ 2) + β * z₂ * (z₂ - R)))
        (-(α * (ρ / r₁ ρ * r₂ ρ + r₁ ρ * (ρ / r₂ ρ) + 2 * ρ))) ρ := by
      have h := (((hd1.mul hd2).add (hasDerivAt_pow 2 ρ)).const_mul α).add_const (β * z₂ * (z₂ - R))
      convert h.neg using 1; ring
    have hden : HasDerivAt (fun x ↦ r₁ x * r₂ x * (r₁ x + r₂ x) ^ 2)
        ((ρ / r₁ ρ * r₂ ρ + r₁ ρ * (ρ / r₂ ρ)) * (r₁ ρ + r₂ ρ) ^ 2 +
          r₁ ρ * r₂ ρ * (2 * (r₁ ρ + r₂ ρ) * (ρ / r₁ ρ + ρ / r₂ ρ))) ρ := by
      have hsq : HasDerivAt (fun x ↦ (r₁ x + r₂ x) ^ 2)
          (2 * (r₁ ρ + r₂ ρ) * (ρ / r₁ ρ + ρ / r₂ ρ)) ρ := by
        convert (hd1.add hd2).pow 2 using 1; simp [Nat.cast_ofNat]
      convert (hd1.mul hd2).mul hsq using 1
    convert hnum.div hden (by positivity) using 1
    have hs1 : ρ ^ 2 + c₁ = r₁ ρ ^ 2 := (Real.sq_sqrt hpos1.le).symm
    have hs2 : ρ ^ 2 + c₂ = r₂ ρ ^ 2 := (Real.sq_sqrt hpos2.le).symm
    dsimp only [f']
    rw [hs1, hs2]; field_simp; ring
  have htend : Filter.Tendsto F Filter.atTop (𝓝 0) := by
    let C : ℝ := (2 * |α| + |β * z₂ * (z₂ - R)|) / 4
    have hdiv : Filter.Tendsto (fun ρ : ℝ ↦ C / ρ ^ 2) Filter.atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C)).div_atTop (Filter.tendsto_pow_atTop (by norm_num))
    refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun ρ hρ1 ↦ ?_⟩) hdiv
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
    have hr1_pos : 0 < r₁ ρ :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ0) (sq_nonneg _))
    have hr2_pos : 0 < r₂ ρ :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hρ0) (sq_nonneg _))
    have hr1_ge : ρ ≤ r₁ ρ := by
      have := Real.sqrt_le_sqrt (show ρ ^ 2 ≤ ρ ^ 2 + c₁ by linarith [sq_nonneg z₂])
      rwa [Real.sqrt_sq hρ0.le] at this
    have hr2_ge : ρ ≤ r₂ ρ := by
      have := Real.sqrt_le_sqrt (show ρ ^ 2 ≤ ρ ^ 2 + c₂ by linarith [sq_nonneg (z₂ - R)])
      rwa [Real.sqrt_sq hρ0.le] at this
    have hr12_ge : 1 ≤ r₁ ρ * r₂ ρ :=
      one_le_mul_of_one_le_of_one_le (hρ1.trans hr1_ge) (hρ1.trans hr2_ge)
    have hr_sq : ρ ^ 2 ≤ r₁ ρ * r₂ ρ := by
      rw [sq]; exact mul_le_mul hr1_ge hr2_ge hρ0.le hr1_pos.le
    have hden_ge : 4 * ρ ^ 2 * (r₁ ρ * r₂ ρ) ≤ r₁ ρ * r₂ ρ * (r₁ ρ + r₂ ρ) ^ 2 := by
      have hsq : (2 * ρ) ^ 2 ≤ (r₁ ρ + r₂ ρ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      nlinarith [mul_nonneg hr1_pos.le hr2_pos.le]
    have hden_pos : 0 < r₁ ρ * r₂ ρ * (r₁ ρ + r₂ ρ) ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hnum : |-(α * (r₁ ρ * r₂ ρ + ρ ^ 2) + β * z₂ * (z₂ - R))| ≤
        (2 * |α| + |β * z₂ * (z₂ - R)|) * (r₁ ρ * r₂ ρ) := by
      rw [abs_neg]
      have hpos_sum : 0 ≤ r₁ ρ * r₂ ρ + ρ ^ 2 := by positivity
      have h1 : |α * (r₁ ρ * r₂ ρ + ρ ^ 2)| ≤ 2 * |α| * (r₁ ρ * r₂ ρ) := by
        rw [abs_mul, abs_of_nonneg hpos_sum]; nlinarith [abs_nonneg α]
      have h2 : |β * z₂ * (z₂ - R)| ≤ |β * z₂ * (z₂ - R)| * (r₁ ρ * r₂ ρ) :=
        le_mul_of_one_le_right (abs_nonneg _) hr12_ge
      calc |α * (r₁ ρ * r₂ ρ + ρ ^ 2) + β * z₂ * (z₂ - R)|
          ≤ |α * (r₁ ρ * r₂ ρ + ρ ^ 2)| + |β * z₂ * (z₂ - R)| := abs_add_le _ _
        _ ≤ 2 * |α| * (r₁ ρ * r₂ ρ) + |β * z₂ * (z₂ - R)| * (r₁ ρ * r₂ ρ) := add_le_add h1 h2
        _ = (2 * |α| + |β * z₂ * (z₂ - R)|) * (r₁ ρ * r₂ ρ) := by ring
    have hdiv_le : |-(α * (r₁ ρ * r₂ ρ + ρ ^ 2) + β * z₂ * (z₂ - R))| /
          (r₁ ρ * r₂ ρ * (r₁ ρ + r₂ ρ) ^ 2) ≤
        ((2 * |α| + |β * z₂ * (z₂ - R)|) * (r₁ ρ * r₂ ρ)) / (4 * ρ ^ 2 * (r₁ ρ * r₂ ρ)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden_ge
    have hCeq : ((2 * |α| + |β * z₂ * (z₂ - R)|) * (r₁ ρ * r₂ ρ)) / (4 * ρ ^ 2 * (r₁ ρ * r₂ ρ)) =
        C / ρ ^ 2 := by
      have hr_ne : r₁ ρ * r₂ ρ ≠ 0 := by positivity
      dsimp only [C]; field_simp
    calc |-(α * (r₁ ρ * r₂ ρ + ρ ^ 2) + β * z₂ * (z₂ - R))| / (r₁ ρ * r₂ ρ * (r₁ ρ + r₂ ρ) ^ 2)
        ≤ _ := hdiv_le
      _ = C / ρ ^ 2 := hCeq
  have hfr_Ioi : IntegrableOn fr (Set.Ioi ρ₀) := hfr_int.mono_set (Set.Ioi_subset_Ioi hρ₀_nn)
  have hfr_Ioc : IntegrableOn fr (Set.Ioc 0 ρ₀) := hfr_int.mono_set (fun _ h ↦ h.1)
  have hcongr_Ioi : Set.EqOn fr f' (Set.Ioi ρ₀) := fun ρ hρ ↦ by
    have hgt1 : ¬ (ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2) := by
      have : ρ₀ ^ 2 < ρ ^ 2 := by nlinarith [Set.mem_Ioi.mp hρ]
      dsimp only [c₁] at hρ₀_pos; linarith
    have hgt2 : ¬ (ρ ^ 2 + (z₂ - R) ^ 2 ≤ a ^ 2) := by
      dsimp only [c₁, c₂] at hc_lt; linarith
    simp [fr, hgt1, hgt2]
  have hint_f' : IntegrableOn f' (Set.Ioi ρ₀) := hfr_Ioi.congr_fun hcongr_Ioi measurableSet_Ioi
  have hval_Ioi : ∫ ρ in Set.Ioi ρ₀, fr ρ = -F ρ₀ := by
    rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioi hcongr_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' htend, zero_sub]
  have hval_Ioc : ∫ ρ in Set.Ioc 0 ρ₀, fr ρ = 0 := by
    have hcongr : Set.EqOn fr (fun _ ↦ 0) (Set.Ioc 0 ρ₀) := fun ρ hρ ↦ by
      by_cases hle : |z₂| ≤ a
      · simp only [ρ₀, hle, ↓reduceIte] at hρ
        have h1 := hρ.1; have h2 := hρ.2
        have : ρ ^ 2 ≤ a ^ 2 - z₂ ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (a ^ 2 - z₂ ^ 2)]) h2
          rwa [Real.sq_sqrt (sub_nonneg.mpr ((sq_abs z₂).symm ▸ by gcongr))] at this
        simp [fr, show ρ ^ 2 + z₂ ^ 2 ≤ a ^ 2 by linarith]
      · simp only [ρ₀, hle, ↓reduceIte] at hρ; exfalso; linarith [hρ.1, hρ.2]
    rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioc hcongr, integral_zero]
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 ρ₀ ∪ Set.Ioi ρ₀ :=
    (Set.Ioc_union_Ioi_eq_Ioi hρ₀_nn).symm
  change ∫ ρ in Set.Ioi (0 : ℝ), fr ρ = _
  rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hfr_Ioc hfr_Ioi,
    hval_Ioc, hval_Ioi, zero_add]
  dsimp only [F, r₁, r₂, c₁, c₂, ρ₀]
  split_ifs with h1 h2
  · have hz2 : z₂ ^ 2 ≤ a ^ 2 := (sq_abs z₂).symm ▸ by gcongr
    have hs1 : Real.sqrt (Real.sqrt (a ^ 2 - z₂ ^ 2) ^ 2 + z₂ ^ 2) = a := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hz2), show a ^ 2 - z₂ ^ 2 + z₂ ^ 2 = a ^ 2 by ring,
        Real.sqrt_sq ha.le]
    have hs2 : Real.sqrt (Real.sqrt (a ^ 2 - z₂ ^ 2) ^ 2 + (z₂ - R) ^ 2) =
        Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hz2)]; congr 1; ring
    rw [hs1, hs2, Real.sq_sqrt (sub_nonneg.mpr hz2)]; ring
  · have hz_neg : z₂ < 0 := lt_of_lt_of_le h2 (by linarith)
    have hs1 : Real.sqrt (0 ^ 2 + z₂ ^ 2) = -z₂ := by
      rw [zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs, abs_of_nonpos hz_neg.le]
    have hzr : z₂ - R < 0 := by linarith
    have hs2 : Real.sqrt (0 ^ 2 + (z₂ - R) ^ 2) = R - z₂ := by
      rw [zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs, abs_of_nonpos hzr.le]; ring
    have hz_ne : z₂ ≠ 0 := hz_neg.ne
    have hzr_ne : R - z₂ ≠ 0 := by linarith
    have hR2z_ne : R - 2 * z₂ ≠ 0 := by linarith
    rw [hs1, hs2]; field_simp; ring
  · have hz_pos : 0 < z₂ := by
      rcases lt_or_ge 0 z₂ with h | h; · exact h
      · exfalso
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact h1 (by simpa using ha.le)
        · have h1' := not_le.mp h1; rw [abs_of_neg hlt] at h1'; linarith
    have hs1 : Real.sqrt (0 ^ 2 + z₂ ^ 2) = z₂ := by
      rw [zero_pow (by decide), zero_add, Real.sqrt_sq hz_pos.le]
    have hzr : z₂ - R < 0 := by linarith
    have hs2 : Real.sqrt (0 ^ 2 + (z₂ - R) ^ 2) = R - z₂ := by
      rw [zero_pow (by decide), zero_add, Real.sqrt_sq_eq_abs, abs_of_nonpos hzr.le]; ring
    have hz_ne : z₂ ≠ 0 := hz_pos.ne'
    have hzr_ne : R - z₂ ≠ 0 := by linarith
    have hR0 : R ≠ 0 := hR.ne'
    rw [hs1, hs2, show z₂ + (R - z₂) = R by ring]; field_simp; ring

private lemma z2_axis_integral {a R α β : ℝ} (ha : 0 < a) (hR : 0 < R) :
    ∫ z₂ in Set.Iio (R / 2),
      (if |z₂| ≤ a then
        (α * (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) + (a ^ 2 - z₂ ^ 2)) +
          β * z₂ * (z₂ - R)) /
          (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) *
            (a + Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2)) ^ 2)
       else if z₂ < -a then (α + β) / (R - 2 * z₂) ^ 2
       else (α - β) / R ^ 2) =
      if 2 * a < R then
        α * (1 / R - 2 * a ^ 2 / (3 * R ^ 3)) + β * (2 * a ^ 2 / (3 * R ^ 3))
      else
        α * (2 / (3 * a) - R / (8 * a ^ 2)) + β * (1 / (3 * a) - R / (8 * a ^ 2)) := by
  let ψ : ℝ → ℝ := fun z₂ ↦
    if |z₂| ≤ a then
      (α * (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) + (a ^ 2 - z₂ ^ 2)) +
        β * z₂ * (z₂ - R)) /
        (a * Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) *
          (a + Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2)) ^ 2)
    else if z₂ < -a then (α + β) / (R - 2 * z₂) ^ 2
    else (α - β) / R ^ 2
  have hIio : IntegrableOn ψ (Set.Iic (-a)) ∧
      ∫ z₂ in Set.Iic (-a), ψ z₂ = (α + β) / (2 * (R + 2 * a)) := by
    have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hemb : MeasurableEmbedding (fun z₂ : ℝ ↦ -z₂) := (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : (fun z₂ : ℝ ↦ -z₂) ⁻¹' Set.Iio (-a) = Set.Ioi a := by ext z₂; simp
    let f_pos : ℝ → ℝ := fun z₂ ↦ (R + 2 * z₂)⁻¹ ^ 2
    let F_pos : ℝ → ℝ := fun z₂ ↦ -(1 / (2 * (R + 2 * z₂)))
    have hderiv : ∀ z₂ ∈ Set.Ici a, HasDerivAt F_pos (f_pos z₂) z₂ := fun z₂ hz₂ ↦ by
      have hp : 0 < R + 2 * z₂ := by linarith [Set.mem_Ici.mp hz₂]
      have h1 : HasDerivAt (fun x ↦ 2 * (R + 2 * x)) 4 z₂ := by
        have := ((hasDerivAt_id z₂).const_mul 2 |>.const_add R).const_mul 2
        simpa [show (2 : ℝ) * (2 * 1) = 4 by norm_num, show (2 : ℝ) * 2 = 4 by norm_num] using this
      convert (h1.inv (by positivity)).neg using 1
      · ext x; simp [F_pos]
      · dsimp only [f_pos]; field_simp; ring
    have hnn : ∀ z₂ ∈ Set.Ioi a, 0 ≤ f_pos z₂ := fun _ _ ↦ by positivity
    have htend : Filter.Tendsto F_pos Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun z₂ : ℝ ↦ 2 * (R + 2 * z₂)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num)
          (tendsto_const_nhds.add_atTop (Filter.tendsto_id.const_mul_atTop (by norm_num)))
      simpa [F_pos, div_eq_mul_inv] using h1.inv_tendsto_atTop.neg
    have hint_pos : IntegrableOn (fun z₂ ↦ (α + β) * f_pos z₂) (Set.Ioi a) :=
      (integrableOn_Ioi_deriv_of_nonneg' hderiv hnn htend).const_mul _
    have hval_pos : ∫ z₂ in Set.Ioi a, (α + β) * f_pos z₂ = (α + β) / (2 * (R + 2 * a)) := by
      rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htend, zero_sub]
      have : R + 2 * a ≠ 0 := by linarith
      dsimp only [F_pos]; field_simp
    have hcongr : Set.EqOn (fun z₂ ↦ ψ (-z₂)) (fun z₂ ↦ (α + β) * f_pos z₂) (Set.Ioi a) := by
      intro z₂ hz₂
      have hgt : a < z₂ := Set.mem_Ioi.mp hz₂
      have hnot : ¬ (|-z₂| ≤ a) := by rw [abs_neg, abs_of_pos (ha.trans hgt)]; linarith
      simp only [ψ, hnot, ↓reduceIte, show -z₂ < -a by linarith, f_pos]
      rw [show R - 2 * (-z₂) = R + 2 * z₂ by ring, div_eq_mul_inv, inv_pow]
    have hint1 : IntegrableOn ψ (Set.Iio (-a)) := by
      rw [← hneg.integrableOn_comp_preimage hemb, hpre]
      exact hint_pos.congr_fun hcongr.symm measurableSet_Ioi
    have hval1 : ∫ z₂ in Set.Iio (-a), ψ z₂ = (α + β) / (2 * (R + 2 * a)) := by
      rw [← hneg.setIntegral_preimage_emb hemb ψ (Set.Iio (-a)), hpre,
        setIntegral_congr_fun (μ := volume) measurableSet_Ioi hcongr, hval_pos]
    exact ⟨hint1.congr_set_ae Iio_ae_eq_Iic.symm,
      (setIntegral_congr_set Iio_ae_eq_Iic).symm.trans hval1⟩
  let b : ℝ := min a (R / 2)
  have hle_ab : -a ≤ b := le_min (by linarith) (by linarith)
  let r₂ : ℝ → ℝ := fun z₂ ↦ Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2)
  let s : ℝ → ℝ := fun z₂ ↦ a + r₂ z₂
  let G : ℝ → ℝ := fun s ↦
    (α * (-s ^ 3 / 3 + 2 * a * s ^ 2 + (2 * R ^ 2 - 4 * a ^ 2) * s + R ^ 4 / s) +
     β * (s ^ 3 / 3 - 2 * a * s ^ 2 + 4 * a ^ 2 * s + R ^ 4 / s)) / (4 * a * R ^ 3)
  have hr2_pos : ∀ z₂ ∈ Set.uIcc (-a) b, 0 < a ^ 2 - 2 * R * z₂ + R ^ 2 := fun z₂ hz₂ ↦ by
    have hzb : z₂ ≤ R / 2 :=
      (Set.mem_Icc.mp (Set.uIcc_of_le hle_ab ▸ hz₂)).2.trans (min_le_right _ _)
    nlinarith [sq_pos_of_pos ha]
  have hmid_eq : ∀ z₂ ∈ Set.uIcc (-a) b,
      ψ z₂ = (α * (a * r₂ z₂ + (a ^ 2 - z₂ ^ 2)) + β * z₂ * (z₂ - R)) /
        (a * r₂ z₂ * s z₂ ^ 2) := fun z₂ hz₂ ↦ by
    have hmem := Set.uIcc_of_le hle_ab ▸ hz₂
    have hle : |z₂| ≤ a := abs_le.mpr ⟨hmem.1, hmem.2.trans (min_le_left _ _)⟩
    simp [ψ, hle, r₂, s]
  have hmid_deriv : ∀ z₂ ∈ Set.uIcc (-a) b,
      HasDerivAt (fun x ↦ -G (s x))
        ((α * (a * r₂ z₂ + (a ^ 2 - z₂ ^ 2)) + β * z₂ * (z₂ - R)) /
          (a * r₂ z₂ * s z₂ ^ 2)) z₂ := fun z₂ hz₂ ↦ by
    have hpos := hr2_pos z₂ hz₂
    have hr_pos : 0 < r₂ z₂ := Real.sqrt_pos.mpr hpos
    have hs_pos : 0 < s z₂ := by dsimp only [s]; linarith
    have hs_deriv : HasDerivAt s (-R / r₂ z₂) z₂ := by
      have h1 : HasDerivAt (fun x ↦ a ^ 2 - 2 * R * x + R ^ 2) (-2 * R) z₂ := by
        simpa using
          ((hasDerivAt_const z₂ (a ^ 2)).sub ((hasDerivAt_id z₂).const_mul (2 * R))).add_const
            (R ^ 2)
      dsimp only [s, r₂]
      convert (hasDerivAt_const z₂ a).add (h1.sqrt hpos.ne') using 1
      have : Real.sqrt (a ^ 2 - 2 * R * z₂ + R ^ 2) ≠ 0 := hr_pos.ne'
      field_simp; ring
    have hG_deriv : HasDerivAt G
        ((α * (-s z₂ ^ 2 + 4 * a * s z₂ + (2 * R ^ 2 - 4 * a ^ 2) - R ^ 4 / s z₂ ^ 2) +
          β * (s z₂ ^ 2 - 4 * a * s z₂ + 4 * a ^ 2 - R ^ 4 / s z₂ ^ 2)) / (4 * a * R ^ 3))
        (s z₂) := by
      have hp3 : HasDerivAt (fun u : ℝ ↦ -u ^ 3 / 3) (-(s z₂ ^ 2)) (s z₂) := by
        convert ((hasDerivAt_pow 3 (s z₂)).neg.div_const 3) using 1; ring
      have hp3' : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (s z₂ ^ 2) (s z₂) := by
        convert ((hasDerivAt_pow 3 (s z₂)).div_const 3) using 1; ring
      have hp2 : HasDerivAt (fun u : ℝ ↦ 2 * a * u ^ 2) (4 * a * s z₂) (s z₂) := by
        convert ((hasDerivAt_pow 2 (s z₂)).const_mul (2 * a)) using 1; ring
      have hp1 : ∀ c : ℝ, HasDerivAt (fun u : ℝ ↦ c * u) c (s z₂) := fun c ↦ by
        simpa using (hasDerivAt_id (s z₂)).const_mul c
      have hinv : HasDerivAt (fun u : ℝ ↦ R ^ 4 / u) (-(R ^ 4 / s z₂ ^ 2)) (s z₂) := by
        convert ((hasDerivAt_id (s z₂)).inv hs_pos.ne').const_mul (R ^ 4) using 1
        · ext u; simp [div_eq_mul_inv]
        · have : s z₂ ≠ 0 := hs_pos.ne'; simp only [id]; field_simp
      have hA := ((hp3.add hp2).add (hp1 (2 * R ^ 2 - 4 * a ^ 2))).add hinv
      have hB := ((hp3'.sub hp2).add (hp1 (4 * a ^ 2))).add hinv
      have hd := ((hA.const_mul α).add (hB.const_mul β)).div_const (4 * a * R ^ 3)
      exact hd
    have hcomp := (hG_deriv.comp z₂ hs_deriv).neg
    have hrsq : r₂ z₂ ^ 2 = a ^ 2 - 2 * R * z₂ + R ^ 2 := Real.sq_sqrt hpos.le
    have ha0 : a ≠ 0 := ha.ne'
    have hR0 : R ≠ 0 := hR.ne'
    have hpoly1 : 4 * R ^ 2 * (a * r₂ z₂ + a ^ 2 - z₂ ^ 2) =
        -(s z₂ ^ 4 - 4 * a * s z₂ ^ 3 - (2 * R ^ 2 - 4 * a ^ 2) * s z₂ ^ 2 + R ^ 4) := by
      dsimp only [s]
      have hs4 : (a + r₂ z₂) ^ 4 =
          a ^ 4 + 4 * a ^ 3 * r₂ z₂ + 6 * a ^ 2 * (r₂ z₂ ^ 2) + 4 * a * r₂ z₂ * (r₂ z₂ ^ 2) +
            (r₂ z₂ ^ 2) ^ 2 := by ring
      have hs3 : (a + r₂ z₂) ^ 3 =
          a ^ 3 + 3 * a ^ 2 * r₂ z₂ + 3 * a * (r₂ z₂ ^ 2) + r₂ z₂ * (r₂ z₂ ^ 2) := by ring
      have hs2 : (a + r₂ z₂) ^ 2 = a ^ 2 + 2 * a * r₂ z₂ + r₂ z₂ ^ 2 := by ring
      rw [hs4, hs3, hs2, hrsq]; ring
    have hpoly2 : 4 * R ^ 2 * (z₂ * (z₂ - R)) =
        s z₂ ^ 4 - 4 * a * s z₂ ^ 3 + 4 * a ^ 2 * s z₂ ^ 2 - R ^ 4 := by
      dsimp only [s]
      have hs4 : (a + r₂ z₂) ^ 4 =
          a ^ 4 + 4 * a ^ 3 * r₂ z₂ + 6 * a ^ 2 * (r₂ z₂ ^ 2) + 4 * a * r₂ z₂ * (r₂ z₂ ^ 2) +
            (r₂ z₂ ^ 2) ^ 2 := by ring
      have hs3 : (a + r₂ z₂) ^ 3 =
          a ^ 3 + 3 * a ^ 2 * r₂ z₂ + 3 * a * (r₂ z₂ ^ 2) + r₂ z₂ * (r₂ z₂ ^ 2) := by ring
      have hs2 : (a + r₂ z₂) ^ 2 = a ^ 2 + 2 * a * r₂ z₂ + r₂ z₂ ^ 2 := by ring
      rw [hs4, hs3, hs2, hrsq]; ring
    have hsne : s z₂ ≠ 0 := hs_pos.ne'
    have hrne : r₂ z₂ ≠ 0 := hr_pos.ne'
    have hderiv_val : -((α * (-s z₂ ^ 2 + 4 * a * s z₂ + (2 * R ^ 2 - 4 * a ^ 2)
        - R ^ 4 / s z₂ ^ 2) +
          β * (s z₂ ^ 2 - 4 * a * s z₂ + 4 * a ^ 2 - R ^ 4 / s z₂ ^ 2)) / (4 * a * R ^ 3) *
          (-R / r₂ z₂)) =
        (α * (a * r₂ z₂ + (a ^ 2 - z₂ ^ 2)) + β * z₂ * (z₂ - R)) / (a * r₂ z₂ * s z₂ ^ 2) := by
      field_simp
      calc α * (s z₂ ^ 2 * (s z₂ * (-s z₂ + 4 * a) + (2 * R ^ 2 - 4 * a ^ 2)) - R ^ 4) +
            β * (s z₂ ^ 2 * (s z₂ * (s z₂ - 4 * a) + 4 * a ^ 2) - R ^ 4)
          = α * (4 * R ^ 2 * (a * r₂ z₂ + a ^ 2 - z₂ ^ 2)) +
            β * (4 * R ^ 2 * (z₂ * (z₂ - R))) := by rw [hpoly1, hpoly2]; ring
        _ = 4 * R ^ 2 * (α * (a * r₂ z₂ + (a ^ 2 - z₂ ^ 2)) + β * z₂ * (z₂ - R)) := by ring
    exact hderiv_val ▸ hcomp
  have hmid_cont : ContinuousOn ψ (Set.Icc (-a) b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsub : Continuous fun x : Set.Icc (-a) b ↦
        (α * (a * r₂ x + (a ^ 2 - (x : ℝ) ^ 2)) + β * x * (x - R)) /
          (a * r₂ x * s x ^ 2) := by
      refine Continuous.div (by fun_prop) (by fun_prop) fun x ↦ ?_
      have hp := hr2_pos x (Set.mem_uIcc.mpr (Or.inl x.2))
      have hrp : 0 < r₂ x := Real.sqrt_pos.mpr hp
      have hsp : 0 < s x := by dsimp only [s]; linarith
      positivity
    exact hsub.congr fun x ↦ (hmid_eq x (Set.mem_uIcc.mpr (Or.inl x.2))).symm
  have hmid_int : IntegrableOn ψ (Set.Ioc (-a) b) :=
    hmid_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmid_val : ∫ z₂ in Set.Ioc (-a) b, ψ z₂ = G (s (-a)) - G (s b) := by
    have hsub_cont : ContinuousOn (fun z₂ ↦
        (α * (a * r₂ z₂ + (a ^ 2 - z₂ ^ 2)) + β * z₂ * (z₂ - R)) / (a * r₂ z₂ * s z₂ ^ 2))
        (Set.uIcc (-a) b) := by
      refine (hmid_cont.mono (Set.uIcc_of_le hle_ab).le).congr fun z₂ hz₂ ↦ ?_
      exact (hmid_eq z₂ (Set.uIcc_of_le hle_ab ▸ hz₂)).symm
    rw [← intervalIntegral.integral_of_le hle_ab,
      intervalIntegral.integral_congr (fun z₂ hz₂ ↦ hmid_eq z₂ hz₂),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hmid_deriv hsub_cont.intervalIntegrable]
    ring
  have hs_lo : s (-a) = R + 2 * a := by
    dsimp only [s, r₂]
    rw [show a ^ 2 - 2 * R * (-a) + R ^ 2 = (R + a) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
  have ha0 : a ≠ 0 := ha.ne'
  have hR0 : R ≠ 0 := hR.ne'
  have hRa0 : R + 2 * a ≠ 0 := by linarith
  by_cases hR2a : 2 * a < R
  · have hb : b = a := min_eq_left (by linarith)
    have hsb : s a = R := by
      dsimp only [s, r₂]
      rw [show a ^ 2 - 2 * R * a + R ^ 2 = (R - a) ^ 2 by ring, Real.sqrt_sq (by linarith)]; ring
    have hIoo_hi : IntegrableOn ψ (Set.Ioo a (R / 2)) ∧
        ∫ z₂ in Set.Ioo a (R / 2), ψ z₂ = (R / 2 - a) * ((α - β) / R ^ 2) := by
      have hcongr : Set.EqOn ψ (fun _ ↦ (α - β) / R ^ 2) (Set.Ioo a (R / 2)) := fun z₂ hz₂ ↦ by
        have hgt : ¬ (|z₂| ≤ a) := not_le.mpr ((Set.mem_Ioo.mp hz₂).1.trans_le (le_abs_self z₂))
        have hngt : ¬ (z₂ < -a) := not_lt.mpr (by linarith [(Set.mem_Ioo.mp hz₂).1])
        simp [ψ, hgt, hngt]
      refine ⟨(integrableOn_const (by simp [Real.volume_Ioo])).congr_fun hcongr.symm
        measurableSet_Ioo, ?_⟩
      rw [setIntegral_congr_fun (μ := volume) measurableSet_Ioo hcongr, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
    have hunion : Set.Iio (R / 2) = (Set.Iic (-a) ∪ Set.Ioc (-a) a) ∪ Set.Ioo a (R / 2) := by
      ext z₂; simp only [Set.mem_Iio, Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · intro h
        rcases le_or_gt z₂ (-a) with h1 | h1
        · exact Or.inl (Or.inl h1)
        · rcases le_or_gt z₂ a with h2 | h2
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · exact Or.inr ⟨h2, h⟩
      · intro h; rcases h with (h | h) | h <;> [linarith; linarith [h.2]; exact h.2]
    have hd1 : Disjoint (Set.Iic (-a)) (Set.Ioc (-a) a) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
    have hd2 : Disjoint (Set.Iic (-a) ∪ Set.Ioc (-a) a) (Set.Ioo a (R / 2)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases h1 with h1 | h1
        · exact absurd (Set.mem_Iic.mp h1) (not_le.mpr (by linarith [h2.1]))
        · exact absurd h1.2 (not_le.mpr h2.1)
    have hmid_int' : IntegrableOn ψ (Set.Ioc (-a) a) := hb ▸ hmid_int
    have hmid_val' : ∫ z₂ in Set.Ioc (-a) a, ψ z₂ = G (R + 2 * a) - G R := by
      rw [← hs_lo, ← hsb]; exact hb ▸ hmid_val
    rw [hunion, setIntegral_union hd2 measurableSet_Ioo (hIio.1.union hmid_int') hIoo_hi.1,
      setIntegral_union hd1 measurableSet_Ioc hIio.1 hmid_int',
      hIio.2, hmid_val', hIoo_hi.2, ite_eq_left_iff.mpr (fun h ↦ absurd hR2a h)]
    dsimp only [G]; field_simp; ring
  · have hb : b = R / 2 := min_eq_right (by linarith)
    have hsb : s (R / 2) = 2 * a := by
      dsimp only [s, r₂]
      rw [show a ^ 2 - 2 * R * (R / 2) + R ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha.le]; ring
    have hunion : Set.Iio (R / 2) = Set.Iic (-a) ∪ Set.Ioo (-a) (R / 2) := by
      ext z₂; simp only [Set.mem_Iio, Set.mem_Iic, Set.mem_union, Set.mem_Ioo]
      constructor
      · intro h
        rcases le_or_gt z₂ (-a) with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h⟩
      · intro h; rcases h with h | h
        · exact lt_of_le_of_lt h (by linarith)
        · exact h.2
    have hd : Disjoint (Set.Iic (-a)) (Set.Ioo (-a) (R / 2)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.1 h1
    have hmid_oo : IntegrableOn ψ (Set.Ioo (-a) (R / 2)) :=
      (hb ▸ hmid_int).mono_set Set.Ioo_subset_Ioc_self
    have hmid_val' : ∫ z₂ in Set.Ioo (-a) (R / 2), ψ z₂ = G (R + 2 * a) - G (2 * a) := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← hs_lo, ← hsb]; exact hb ▸ hmid_val
    rw [hunion, setIntegral_union hd measurableSet_Ioo hIio.1 hmid_oo,
      hIio.2, hmid_val', ite_eq_right_iff.mpr (fun h ↦ absurd h hR2a)]
    dsimp only [G]; field_simp; ring

private lemma HKernel_axis_quad {μ a R : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (z : EuclideanSpace ℝ (Fin 3)) :
    let fn2 := (HKernel μ a z *ᵥ Pi.single 2 1) ⬝ᵥ
      (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 2 1)
    let fn0 := (HKernel μ a z *ᵥ Pi.single 0 1) ⬝ᵥ
      (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 0 1)
    let fn1 := (HKernel μ a z *ᵥ Pi.single 1 1) ⬝ᵥ
      (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 1 1)
    let c := (16 * Real.pi ^ 2 * μ)⁻¹
    let K := fun α β : ℝ ↦ if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then (0 : ℝ)
      else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
        (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)
    fn2 = c * K 1 0 ∧ (fn0 + fn1) / 2 = c * K (1 / 2) 1 ∧
      ∀ α β : ℝ, K α β = (16 * Real.pi ^ 2 * μ) * ((α - β / 2) * fn2 + β * ((fn0 + fn1) / 2)) := by
  intro fn2 fn0 fn1 c K
  have hcalc : ∀ α β : ℝ,
      (α - β / 2) * fn2 + β * ((fn0 + fn1) / 2) = c * K α β := by
    intro α β
    dsimp only [fn2, fn0, fn1, c, K]
    by_cases h1 : ‖z‖ ≤ a <;> by_cases h2 : ‖z - R • e2Vec‖ ≤ a
    · simp only [HKernel_mulVec, gKernel_def, h1, h2, or_self, ↓reduceIte]; simp
    · simp only [HKernel_mulVec, gKernel_def, h1, h2, true_or, ↓reduceIte]; simp
    · simp only [HKernel_mulVec, gKernel_def, h1, h2, or_true, ↓reduceIte]; simp
    · simp only [HKernel_mulVec, gKernel_def, h1, h2, ↓reduceIte]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hnz1 : ‖z‖ ≠ 0 := (lt_of_lt_of_le ha (not_le.mp h1).le).ne'
      have hnz2 : ‖z - R • e2Vec‖ ≠ 0 := (lt_of_lt_of_le ha (not_le.mp h2).le).ne'
      simp_rw [cross_smul_left]
      simp [dotProduct, Fin.sum_univ_three, e2Vec, cross_apply, Matrix.vecHead, Matrix.vecTail]
      have hμ0 : μ ≠ 0 := hμ.ne'
      have hμ_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
      have hnz1' : ‖z‖ ^ 3 ≠ 0 := pow_ne_zero 3 hnz1
      have hnz2' : ‖z - R • e2Vec‖ ^ 3 ≠ 0 := pow_ne_zero 3 hnz2
      field_simp
      rw [hμ_sq]; ring
  have h1 := hcalc 1 0; norm_num at h1
  have h2 := hcalc (1 / 2) 1; norm_num at h2
  refine ⟨h1, h2, fun α β ↦ ?_⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hμ0 : μ ≠ 0 := hμ.ne'
  have h3 := hcalc α β; dsimp only [c] at h3 ⊢; rw [h3]; field_simp

private lemma integral_HKernel_ne {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) (F₁ F₂ : Fin 3 → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂) =
      F₁ ⬝ᵥ (rpyTensor μ a x y *ᵥ F₂) := by
  let R : ℝ := ‖y - x‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  let u : EuclideanSpace ℝ (Fin 3) := R⁻¹ • (y - x)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_cancel₀ hR.ne']
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_map_e3 hu
  have hQR : Q (R • e2Vec) = y - x := by
    rw [map_smul]; dsimp only [e2Vec]; rw [hQ]; simp [u, smul_smul, hR.ne']
  let G₁ : Fin 3 → ℝ := (Q.symm (WithLp.toLp 2 F₁)).ofLp
  let G₂ : Fin 3 → ℝ := (Q.symm (WithLp.toLp 2 F₂)).ofLp
  have htr : ∫ z : EuclideanSpace ℝ (Fin 3),
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂) =
      ∫ z : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a z *ᵥ G₁) ⬝ᵥ (HKernel μ a (z - R • e2Vec) *ᵥ G₂) := by
    rw [← integral_add_right_eq_self _ x]
    have hc :=
      Q.measurePreserving.integral_comp Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun w ↦ (HKernel μ a w *ᵥ F₁) ⬝ᵥ (HKernel μ a (w - (y - x)) *ᵥ F₂))
    have hshift : ∀ w : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a (w + x - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (w + x - y) *ᵥ F₂) =
        (HKernel μ a w *ᵥ F₁) ⬝ᵥ (HKernel μ a (w - (y - x)) *ᵥ F₂) := fun w ↦ by
      rw [add_sub_cancel_right, show w + x - y = w - (y - x) by abel]
    simp_rw [hshift]
    rw [← hc]
    congr 1; ext z
    have : Q z - (y - x) = Q (z - R • e2Vec) := by rw [Q.map_sub, hQR]
    rw [this]; exact HKernel_linearIsometryEquiv Q z (z - R • e2Vec) F₁ F₂
  have hR_eq : F₁ ⬝ᵥ (rpyTensor μ a x y *ᵥ F₂) = G₁ ⬝ᵥ (rpyTensor μ a 0 (R • e2Vec) *ᵥ G₂) := by
    have hshift : rpyTensor μ a x y = rpyTensor μ a (Q 0) (Q (R • e2Vec)) := by
      rw [map_zero, hQR]
      simp only [rpyTensor_def, stokesletTensor_def, doubletTensor_def, zero_sub, ← neg_sub y x,
        norm_neg, unitDirOuter_neg]
    rw [hshift]; exact rpyTensor_linearIsometryEquiv Q 0 (R • e2Vec) F₁ F₂
  rw [htr, hR_eq]
  let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun v₁ v₂ ↦
    ∫ z : EuclideanSpace ℝ (Fin 3),
      (HKernel μ a z *ᵥ v₁) ⬝ᵥ (HKernel μ a (z - R • e2Vec) *ᵥ v₂)
  have hint_B : ∀ v₁ v₂, Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (HKernel μ a z *ᵥ v₁) ⬝ᵥ (HKernel μ a (z - R • e2Vec) *ᵥ v₂)) volume :=
    fun v₁ v₂ ↦ by simpa only [sub_zero] using
      integrable_HKernel_mulVec_dotProduct hμ ha 0 (R • e2Vec) v₁ v₂
  have hB_bilin : ∀ i j : Fin 3,
      B (Pi.single i 1) (Pi.single j 1) = rpyTensor μ a 0 (R • e2Vec) i j := by
    intro i j
    have hdiag_off : ∀ i j : Fin 3, i ≠ j → B (Pi.single i 1) (Pi.single j 1) = 0 := by
      intro i j hij
      let k : Fin 3 := if i ≠ 2 then i else j
      have hk2 : k ≠ 2 := by
        dsimp only [k]; split_ifs with h
        · exact h
        · exact (not_not.mp h) ▸ hij.symm
      have hk_fix : coordNegEquiv k (R • e2Vec) = R • e2Vec := by
        ext m; change (if m = k then -(R • e2Vec).ofLp m else (R • e2Vec).ofLp m) =
          (R • e2Vec).ofLp m
        split_ifs with hm
        · subst hm
          have h0 : e2Vec.ofLp k = 0 := by
            have hk' : k = 0 ∨ k = 1 := by omega
            rcases hk' with h | h <;> simp [h, e2Vec]
          simp [h0]
        · rfl
      have hcomp := (coordNegEquiv k).measurePreserving.integral_comp
        (coordNegEquiv k).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ (HKernel μ a z *ᵥ Pi.single i 1) ⬝ᵥ
          (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single j 1))
      have hneg : ∀ z : EuclideanSpace ℝ (Fin 3),
          (HKernel μ a (coordNegEquiv k z) *ᵥ Pi.single i 1) ⬝ᵥ
            (HKernel μ a (coordNegEquiv k z - R • e2Vec) *ᵥ Pi.single j 1) =
          -((HKernel μ a z *ᵥ Pi.single i 1) ⬝ᵥ
            (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single j 1)) := fun z ↦ by
        nth_rw 1 [← hk_fix]
        rw [← (coordNegEquiv k).map_sub,
          HKernel_linearIsometryEquiv (coordNegEquiv k) z (z - R • e2Vec)]
        have hs : ∀ m : Fin 3,
            ((coordNegEquiv k).symm
              (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1))).ofLp =
            if m = k then -(Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1)
            else Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1 := fun m ↦ by
          have hsym : (coordNegEquiv k).symm
              (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1)) =
              WithLp.toLp 2 (if m = k then -(Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1)
                else Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1) := by
            rw [(coordNegEquiv k).symm_apply_eq]
            ext p
            change Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1 p =
              if p = k then -(if m = k then -(Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1)
                else Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1) p
              else (if m = k then -(Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1)
                else Pi.single (M := fun _ : Fin 3 ↦ ℝ) m 1) p
            by_cases hmk : m = k <;> by_cases hpm : p = m <;> by_cases hpk : p = k <;>
              simp_all
          simpa using congrArg WithLp.ofLp hsym
        rw [hs i, hs j]; dsimp only [k]
        by_cases hi : i ≠ 2
        · simp [hi, hij.symm, mulVec_neg, neg_dotProduct]
        · simp [hi, hij, mulVec_neg, dotProduct_neg]
      change B (Pi.single i 1) (Pi.single j 1) = 0
      dsimp only [B]
      have hint_eq : ∫ x, (HKernel μ a (coordNegEquiv k x) *ᵥ Pi.single i 1) ⬝ᵥ
          (HKernel μ a (coordNegEquiv k x - R • e2Vec) *ᵥ Pi.single j 1) =
          -(∫ x, (HKernel μ a x *ᵥ Pi.single i 1) ⬝ᵥ
            (HKernel μ a (x - R • e2Vec) *ᵥ Pi.single j 1)) := by
        rw [← integral_neg]; congr 1; ext z; exact hneg z
      have hI : ∫ y, (HKernel μ a y *ᵥ Pi.single i 1) ⬝ᵥ
          (HKernel μ a (y - R • e2Vec) *ᵥ Pi.single j 1) =
          -(∫ x, (HKernel μ a x *ᵥ Pi.single i 1) ⬝ᵥ
            (HKernel μ a (x - R • e2Vec) *ᵥ Pi.single j 1)) := hcomp.symm.trans hint_eq
      linarith
    have hswap01_s0 : ((coordSwapEquiv 0 1).symm
        (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0 1))).ofLp =
        Pi.single (M := fun _ : Fin 3 ↦ ℝ) 1 1 := by
      have hsym : (coordSwapEquiv 0 1).symm
          (WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 0 1)) =
          WithLp.toLp 2 (Pi.single (M := fun _ : Fin 3 ↦ ℝ) 1 1) := by
        rw [(coordSwapEquiv 0 1).symm_apply_eq]
        ext m
        fin_cases m <;>
          simp [coordSwapEquiv, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
      simpa using congrArg WithLp.ofLp hsym
    have hswap01 : B (Pi.single 0 1) (Pi.single 0 1) = B (Pi.single 1 1) (Pi.single 1 1) := by
      have hfix : coordSwapEquiv 0 1 (R • e2Vec) = R • e2Vec := by
        ext m; fin_cases m <;>
          simp [coordSwapEquiv, e2Vec, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
      have hcomp := (coordSwapEquiv 0 1).measurePreserving.integral_comp
        (coordSwapEquiv 0 1).toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun z ↦ (HKernel μ a z *ᵥ Pi.single 0 1) ⬝ᵥ
          (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 0 1))
      dsimp only [B]; rw [← hcomp]; congr 1; ext z
      nth_rw 1 [← hfix]
      rw [← (coordSwapEquiv 0 1).map_sub,
        HKernel_linearIsometryEquiv (coordSwapEquiv 0 1) z (z - R • e2Vec), hswap01_s0]
    have hK_eval : ∀ α β : ℝ,
        ∫ z : EuclideanSpace ℝ (Fin 3),
          (if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
           else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
             (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) =
        4 * Real.pi * (if 2 * a < R then
            α * (1 / R - 2 * a ^ 2 / (3 * R ^ 3)) + β * (2 * a ^ 2 / (3 * R ^ 3))
          else
            α * (2 / (3 * a) - R / (8 * a ^ 2)) + β * (1 / (3 * a) - R / (8 * a ^ 2))) := by
      intro α β
      have hrel : (fun z : EuclideanSpace ℝ (Fin 3) ↦
          if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
          else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
            (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) =
          fun z ↦ (16 * Real.pi ^ 2 * μ) *
            ((α - β / 2) * ((HKernel μ a z *ᵥ Pi.single 2 1) ⬝ᵥ
                (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 2 1)) +
              β * (((HKernel μ a z *ᵥ Pi.single 0 1) ⬝ᵥ
                  (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 0 1) +
                (HKernel μ a z *ᵥ Pi.single 1 1) ⬝ᵥ
                  (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 1 1)) / 2)) := by
        ext z; exact (HKernel_axis_quad hμ ha z).2.2 α β
      have hint_K : Integrable (fun z : EuclideanSpace ℝ (Fin 3) ↦
          if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
          else (α * (z 0 ^ 2 + z 1 ^ 2) + β * z 2 * (z 2 - R)) /
            (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) volume := by
        rw [hrel]
        exact (((hint_B _ _).const_mul _).add
          (((hint_B _ _).add (hint_B _ _)).div_const 2 |>.const_mul _)).const_mul _
      exact integral_axis_cylindrical ha hR hint_K
        (fun z₂ hz₂ hfr ↦ radial_axis_integral ha hR hz₂ hfr) (z2_axis_integral ha hR)
    have hB22 : B (Pi.single 2 1) (Pi.single 2 1) = rpyTensor μ a 0 (R • e2Vec) 2 2 := by
      have hsub : ∀ z, (HKernel μ a z *ᵥ Pi.single 2 1) ⬝ᵥ
          (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 2 1) =
          (16 * Real.pi ^ 2 * μ)⁻¹ * (if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
            else (1 * (z 0 ^ 2 + z 1 ^ 2) + 0 * z 2 * (z 2 - R)) /
              (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) := fun z ↦ (HKernel_axis_quad hμ ha z).1
      simp_rw [B, hsub, integral_const_mul, hK_eval 1 0]
      have hn : ‖(0 : EuclideanSpace ℝ (Fin 3)) - R • e2Vec‖ = R := by
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hR.le, e2Vec_norm, mul_one]
      have hn' : ‖R • e2Vec‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, e2Vec_norm, mul_one]
      have hne0 : R • e2Vec ≠ 0 := smul_ne_zero hR.ne' (by
        rw [ne_eq, ← norm_eq_zero, e2Vec_norm]; exact one_ne_zero)
      have hu2 : unitDirOuter (R • e2Vec) 2 2 = 1 := by
        rw [unitDirOuter_apply_of_ne_zero hne0, hn']; simp [e2Vec]; field_simp
      rw [rpyTensor_def]; dsimp only; rw [hn]
      split_ifs
      · rw [stokesletTensor_def, doubletTensor_def]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          smul_eq_mul, zero_sub, norm_neg, hn', unitDirOuter_neg, hu2]
        have hpi := Real.pi_ne_zero; have hμ0 := hμ.ne'
        have ha0 := ha.ne'; have hR0 := hR.ne'; field_simp; ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          zero_sub, unitDirOuter_neg, hu2]
        have hpi := Real.pi_ne_zero; have hμ0 := hμ.ne'
        have ha0 := ha.ne'; have hR0 := hR.ne'; field_simp; ring
    have hB00 : B (Pi.single 0 1) (Pi.single 0 1) = rpyTensor μ a 0 (R • e2Vec) 0 0 := by
      have hsub : ∀ z, ((HKernel μ a z *ᵥ Pi.single 0 1) ⬝ᵥ
          (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 0 1) +
          (HKernel μ a z *ᵥ Pi.single 1 1) ⬝ᵥ
          (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 1 1)) / 2 =
          (16 * Real.pi ^ 2 * μ)⁻¹ * (if ‖z‖ ≤ a ∨ ‖z - R • e2Vec‖ ≤ a then 0
            else ((1 / 2) * (z 0 ^ 2 + z 1 ^ 2) + 1 * z 2 * (z 2 - R)) /
              (‖z‖ ^ 3 * ‖z - R • e2Vec‖ ^ 3)) := fun z ↦ (HKernel_axis_quad hμ ha z).2.1
      have havg : B (Pi.single 0 1) (Pi.single 0 1) =
          ∫ z, ((HKernel μ a z *ᵥ Pi.single 0 1) ⬝ᵥ
            (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 0 1) +
            (HKernel μ a z *ᵥ Pi.single 1 1) ⬝ᵥ
            (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single 1 1)) / 2 := by
        dsimp only [B]
        rw [integral_div, integral_add (hint_B _ _) (hint_B _ _)]
        have hs : B (Pi.single 0 1) (Pi.single 0 1) = B (Pi.single 1 1) (Pi.single 1 1) := hswap01
        dsimp only [B] at hs; rw [← hs]; ring
      rw [havg]; simp_rw [hsub, integral_const_mul, hK_eval (1 / 2) 1]
      have hn : ‖(0 : EuclideanSpace ℝ (Fin 3)) - R • e2Vec‖ = R := by
        rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hR.le, e2Vec_norm, mul_one]
      have hn' : ‖R • e2Vec‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg hR.le, e2Vec_norm, mul_one]
      have hne0 : R • e2Vec ≠ 0 := smul_ne_zero hR.ne' (by
        rw [ne_eq, ← norm_eq_zero, e2Vec_norm]; exact one_ne_zero)
      have hu0 : unitDirOuter (R • e2Vec) 0 0 = 0 := by
        rw [unitDirOuter_apply_of_ne_zero hne0]; simp [e2Vec]
      rw [rpyTensor_def]; dsimp only; rw [hn]
      split_ifs
      · rw [stokesletTensor_def, doubletTensor_def]
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          smul_eq_mul, zero_sub, norm_neg, hn', unitDirOuter_neg, hu0]
        have hpi := Real.pi_ne_zero; have hμ0 := hμ.ne'
        have ha0 := ha.ne'; have hR0 := hR.ne'; field_simp; ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          zero_sub, unitDirOuter_neg, hu0]
        have hpi := Real.pi_ne_zero; have hμ0 := hμ.ne'
        have ha0 := ha.ne'; have hR0 := hR.ne'; field_simp; ring
    have hB11 : B (Pi.single 1 1) (Pi.single 1 1) = rpyTensor μ a 0 (R • e2Vec) 1 1 := by
      have heq : rpyTensor μ a 0 (R • e2Vec) 1 1 = rpyTensor μ a 0 (R • e2Vec) 0 0 := by
        have hfix : coordSwapEquiv 0 1 (R • e2Vec) = R • e2Vec := by
          ext m; fin_cases m <;>
            simp [coordSwapEquiv, e2Vec, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]
        have hsym := rpyTensor_linearIsometryEquiv (μ := μ) (a := a)
          (coordSwapEquiv 0 1) 0 (R • e2Vec) (Pi.single 0 1) (Pi.single 0 1)
        simp only [map_zero, hfix, hswap01_s0] at hsym
        have h11 : Pi.single 1 (1 : ℝ) ⬝ᵥ (rpyTensor μ a 0 (R • e2Vec) *ᵥ Pi.single 1 1) =
            rpyTensor μ a 0 (R • e2Vec) 1 1 := by
          simp [dotProduct, mulVec, Fin.sum_univ_three]
        have h00 : Pi.single 0 (1 : ℝ) ⬝ᵥ (rpyTensor μ a 0 (R • e2Vec) *ᵥ Pi.single 0 1) =
            rpyTensor μ a 0 (R • e2Vec) 0 0 := by
          simp [dotProduct, mulVec, Fin.sum_univ_three]
        linarith
      rw [← hswap01, hB00, heq]
    have hM_off : ∀ i j : Fin 3, i ≠ j → rpyTensor μ a 0 (R • e2Vec) i j = 0 := by
      intro i j hij
      have hne0 : R • e2Vec ≠ 0 := smul_ne_zero hR.ne' (by
        rw [ne_eq, ← norm_eq_zero, e2Vec_norm]; exact one_ne_zero)
      have hu_off : unitDirOuter (R • e2Vec) i j = 0 := by
        rw [unitDirOuter_apply_of_ne_zero hne0]
        fin_cases i <;> fin_cases j <;> simp_all [e2Vec]
      rw [rpyTensor_def]; dsimp only
      split_ifs
      · simp [stokesletTensor_def, doubletTensor_def, Matrix.one_apply_ne hij, hu_off,
          unitDirOuter_neg]
      · simp [Matrix.one_apply_ne hij, hu_off, unitDirOuter_neg]
    fin_cases i <;> fin_cases j
    · exact hB00
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact hB11
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact (hdiag_off _ _ (by decide)).trans (hM_off _ _ (by decide)).symm
    · exact hB22
  have hG1_exp : G₁ = ∑ i : Fin 3, G₁ i • Pi.single i 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hG2_exp : G₂ = ∑ j : Fin 3, G₂ j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  calc B G₁ G₂
      = ∑ i : Fin 3, G₁ i * B (Pi.single i 1) G₂ := by
          dsimp only [B]
          have h1 : ∀ z, (HKernel μ a z *ᵥ G₁) ⬝ᵥ (HKernel μ a (z - R • e2Vec) *ᵥ G₂) =
              ∑ i : Fin 3, G₁ i * ((HKernel μ a z *ᵥ Pi.single i 1) ⬝ᵥ
                (HKernel μ a (z - R • e2Vec) *ᵥ G₂)) := fun z ↦ by
            nth_rw 1 [hG1_exp]
            simp_rw [mulVec_sum, mulVec_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul]
          simp_rw [h1]; rw [integral_finsetSum _ fun i _ ↦ (hint_B _ _).const_mul _]
          simp_rw [integral_const_mul]
    _ = ∑ i : Fin 3, G₁ i * ∑ j : Fin 3, G₂ j * B (Pi.single i 1) (Pi.single j 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; dsimp only [B]
          have h2 : ∀ z, (HKernel μ a z *ᵥ Pi.single i 1) ⬝ᵥ
              (HKernel μ a (z - R • e2Vec) *ᵥ G₂) =
              ∑ j : Fin 3, G₂ j * ((HKernel μ a z *ᵥ Pi.single i 1) ⬝ᵥ
                (HKernel μ a (z - R • e2Vec) *ᵥ Pi.single j 1)) := fun z ↦ by
            nth_rw 1 [hG2_exp]
            simp_rw [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
          simp_rw [h2]; rw [integral_finsetSum _ fun j _ ↦ (hint_B _ _).const_mul _]
          simp_rw [integral_const_mul]
    _ = G₁ ⬝ᵥ (rpyTensor μ a 0 (R • e2Vec) *ᵥ G₂) := by
          simp only [hB_bilin, dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma continuous_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuousAt_const]
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))


private lemma integral_HKernel_self {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - x) *ᵥ F₂) =
      F₁ ⬝ᵥ (rpyTensor μ a x x *ᵥ F₂) := by
  let yseq : ℕ → EuclideanSpace ℝ (Fin 3) := fun n ↦ x + ((a / 2) / ((n : ℝ) + 1)) • e2Vec
  have hne : ∀ n : ℕ, x ≠ yseq n := fun n h ↦ by
    have h0 : ((a / 2) / ((n : ℝ) + 1)) • e2Vec = 0 := by
      have := congrArg (· - x) h
      dsimp only [yseq] at this; rw [add_sub_cancel_left, sub_self] at this; exact this.symm
    rw [smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (by positivity)
    · have := congrArg norm h0; rw [e2Vec_norm, norm_zero] at this; norm_num at this
  have hy_lim : Filter.Tendsto yseq Filter.atTop (𝓝 x) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (a / 2) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa [yseq] using (tendsto_const_nhds (x := x)).add (h0.smul_const e2Vec)
  have hrhs : Filter.Tendsto (fun n ↦ F₁ ⬝ᵥ (rpyTensor μ a x (yseq n) *ᵥ F₂))
      Filter.atTop (𝓝 (F₁ ⬝ᵥ (rpyTensor μ a x x *ᵥ F₂))) := by
    have hM : Continuous fun y ↦ rpyTensor μ a x y :=
      (continuous_rpyTensor μ ha).comp (Continuous.prodMk_right x)
    have hc : Continuous fun y ↦ F₁ ⬝ᵥ (rpyTensor μ a x y *ᵥ F₂) := by
      simp only [dotProduct, mulVec]
      refine continuous_sum Finset.univ fun i _ ↦ ?_
      refine continuous_const.mul (continuous_sum Finset.univ fun j _ ↦ ?_)
      exact ((continuous_apply j).comp ((continuous_apply i).comp hM)).mul continuous_const
    exact (hc.tendsto x).comp hy_lim
  let bound : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦
    (4 * ‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) * ‖WithLp.toLp 2 (gKernel a (z - x))‖ ^ 2
  have hbound_int : Integrable bound volume :=
    ((integrable_gKernel_norm_sq ha).comp_sub_right x).const_mul _
  have hmeas : ∀ n, AEStronglyMeasurable (fun z : EuclideanSpace ℝ (Fin 3) ↦
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - yseq n) *ᵥ F₂)) volume :=
    fun n ↦ (integrable_HKernel_mulVec_dotProduct hμ ha x (yseq n) F₁ F₂).aestronglyMeasurable
  have hdom : ∀ n, ∀ᵐ z ∂volume,
      ‖(HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - yseq n) *ᵥ F₂)‖ ≤ bound z := fun n ↦
    Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      refine (abs_dotProduct_HKernel_le hμ a (z - x) (z - yseq n) F₁ F₂).trans ?_
      have hgn : ‖WithLp.toLp 2 (gKernel a (z - x))‖ *
          ‖WithLp.toLp 2 (gKernel a (z - yseq n))‖ ≤
          4 * ‖WithLp.toLp 2 (gKernel a (z - x))‖ ^ 2 := by
        by_cases hzx : ‖z - x‖ ≤ a
        · simp [gKernel_def, hzx]
        · by_cases hzy : ‖z - yseq n‖ ≤ a
          · simp [gKernel_def, hzy]
          · have hsm : ‖yseq n - x‖ ≤ a / 2 := by
              dsimp only [yseq]; rw [add_sub_cancel_left, norm_smul, e2Vec_norm, mul_one,
                Real.norm_of_nonneg (by positivity)]
              exact div_le_self (div_nonneg ha.le (by norm_num)) (by linarith)
            have htri : ‖z - x‖ ≤ 2 * ‖z - yseq n‖ := by
              have := norm_sub_le (z - yseq n) (x - yseq n)
              have h1 : ‖x - yseq n‖ ≤ a / 2 := by simpa [norm_sub_rev] using hsm
              rw [show (z - yseq n) - (x - yseq n) = z - x by abel] at this
              linarith [not_le.mp hzy]
            have h4 : ‖WithLp.toLp 2 (gKernel a (z - yseq n))‖ ≤
                4 * ‖WithLp.toLp 2 (gKernel a (z - x))‖ := by
              have hsq4 : ‖WithLp.toLp 2 (gKernel a (z - yseq n))‖ ^ 2 ≤
                  (4 * ‖WithLp.toLp 2 (gKernel a (z - x))‖) ^ 2 := by
                rw [gKernel_norm_sq ha, ite_eq_right (fun h ↦ absurd h hzy), mul_pow,
                  gKernel_norm_sq ha, ite_eq_right (fun h ↦ absurd h hzx)]
                have hx0 : 0 < ‖z - x‖ := ha.trans (not_le.mp hzx)
                have hy0 : 0 < ‖z - yseq n‖ := ha.trans (not_le.mp hzy)
                have hpi := Real.pi_ne_zero
                rw [show (4 : ℝ) ^ 2 * (16 * Real.pi ^ 2 * ‖z - x‖ ^ 4)⁻¹ =
                    (Real.pi ^ 2 * ‖z - x‖ ^ 4)⁻¹ by field_simp; ring,
                  inv_le_inv₀ (by positivity) (by positivity)]
                have h4le : ‖z - x‖ ^ 4 ≤ (2 * ‖z - yseq n‖) ^ 4 := by gcongr
                have h4eq : (2 * ‖z - yseq n‖) ^ 4 = 16 * ‖z - yseq n‖ ^ 4 := by ring
                rw [h4eq] at h4le
                linarith [mul_le_mul_of_nonneg_left h4le (sq_nonneg Real.pi)]
              nlinarith [norm_nonneg (WithLp.toLp 2 (gKernel a (z - yseq n))),
                norm_nonneg (WithLp.toLp 2 (gKernel a (z - x)))]
            calc _ ≤ ‖WithLp.toLp 2 (gKernel a (z - x))‖ *
                    (4 * ‖WithLp.toLp 2 (gKernel a (z - x))‖) :=
                  mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
              _ = _ := by ring
      calc (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) *
            (‖WithLp.toLp 2 (gKernel a (z - x))‖ * ‖WithLp.toLp 2 (gKernel a (z - yseq n))‖)
          ≤ (‖WithLp.toLp 2 F₁‖ * ‖WithLp.toLp 2 F₂‖ / μ) *
              (4 * ‖WithLp.toLp 2 (gKernel a (z - x))‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hgn (by positivity)
        _ = bound z := by dsimp only [bound]; ring
  have hlim : ∀ᵐ z ∂volume, Filter.Tendsto (fun n ↦
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - yseq n) *ᵥ F₂))
      Filter.atTop (𝓝 ((HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - x) *ᵥ F₂))) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.addHaar_sphere volume x a)] with z hz_sph
    have hzx : ‖z - x‖ ≠ a := by simpa [Metric.mem_sphere, dist_eq_norm] using hz_sph
    have hxz : ‖x - z‖ ≠ a := by rwa [norm_sub_rev]
    have hcont : ContinuousAt (fun y ↦ HKernel μ a (z - y) *ᵥ F₂) x := by
      have hc := (continuousAt_HKernel_mulVec_of_norm_ne (μ := μ) ha.le z F₂ hxz).neg
      refine hc.congr (Filter.Eventually.of_forall fun y ↦ ?_)
      have hg_neg : gKernel a (z - y) = -gKernel a (y - z) := by
        simp only [gKernel_def, ← neg_sub y z, norm_neg, WithLp.ofLp_neg]
        split_ifs
        · simp
        · ext i; simp; ring
      ext i; simp only [HKernel_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hg_neg]
      fin_cases i <;> simp [cross_apply] <;> ring
    have hdot_cont : ContinuousAt (fun y ↦
        (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂)) x :=
      continuousAt_sum Finset.univ fun i _ ↦
        continuousAt_const.mul (continuousAt_pi.mp hcont i)
    exact hdot_cont.tendsto.comp hy_lim
  have hlhs : Filter.Tendsto (fun n ↦ ∫ z : EuclideanSpace ℝ (Fin 3),
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - yseq n) *ᵥ F₂))
      Filter.atTop (𝓝 (∫ z : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - x) *ᵥ F₂))) :=
    tendsto_integral_of_dominated_convergence bound hmeas hbound_int hdom hlim
  have heq_seq : ∀ n, ∫ z : EuclideanSpace ℝ (Fin 3),
      (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - yseq n) *ᵥ F₂) =
      F₁ ⬝ᵥ (rpyTensor μ a x (yseq n) *ᵥ F₂) :=
    fun n ↦ integral_HKernel_ne hμ ha (hne n) F₁ F₂
  simp_rw [heq_seq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- **Convolution square-root identity for the RPY mobility tensor:**
$\mathbf{M}_{\mathrm{RPY}}(\mathbf{x},\mathbf{y}; a)_{ij} =
\int_{\mathbb{R}^3} (\mathbf{H}_{\mu,a}(\mathbf{z}-\mathbf{x})
\mathbf{H}_{\mu,a}(\mathbf{z}-\mathbf{y})^T)_{ij}\, d\mathbf{z}$
tested against arbitrary vectors `F₁, F₂`. -/
theorem integral_HKernel_mulVec_dotProduct_eq_rpyTensor {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    (x y : EuclideanSpace ℝ (Fin 3)) (F₁ F₂ : Fin 3 → ℝ) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        (HKernel μ a (z - x) *ᵥ F₁) ⬝ᵥ (HKernel μ a (z - y) *ᵥ F₂) =
      F₁ ⬝ᵥ (rpyTensor μ a x y *ᵥ F₂) := by
  by_cases hxy : x = y
  · subst hxy; exact integral_HKernel_self hμ ha x F₁ F₂
  · exact integral_HKernel_ne hμ ha hxy F₁ F₂


end Papers.arxiv_2408_15913
