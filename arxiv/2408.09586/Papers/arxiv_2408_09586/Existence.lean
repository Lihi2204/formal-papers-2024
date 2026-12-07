module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua M. Siktar, "Existence of Solutions
   for Fractional Optimal Control Problems with Superlinear-subcritical Controls",
   arXiv:2408.09586, https://arxiv.org/abs/2408.09586. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09586.ControlClosure
public import Papers.arxiv_2408_09586.ErrataWitnesses

import Papers.arxiv_2408_09586.FractionalCoercivity
import Papers.arxiv_2408_09586.FractionalHsLp
import PaperLib.Analysis.Sobolev.Duality.Basic
import PaperLib.Analysis.Variational.WeakStarCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Existence of Optimal Controls and Discussion (Section 4, `arXiv:2408.09586v2`)

Formalization of Section 4 of Joshua M. Siktar, *Existence of Solutions for Fractional Optimal
Control Problems with Superlinear-subcritical Controls* (`arXiv:2408.09586v2`), under standard
Lean axioms:

- **Subsection 4.1 (`Main Existence Results`)**:
  - `exists_minimizer_nonlocalControl` (Theorem 4.1): existence
    of an optimal state–control pair `(u_bar, g_bar) ∈ NonlocalAdmissiblePairs` minimizing the
    nonlocal cost functional `nonlocalCost u_des lam S`.
  - `exists_minimizer_localControl` (Theorem 4.2): existence of an
    optimal state–control pair `(u_bar, g_bar) ∈ LocalAdmissiblePairs` minimizing the local cost
    functional `localCost u_des lam S`.
- **Subsection 4.2 (`Discussion`)**:
  - `exists_minimizer_fractionalKernel` (Corollary 4.3):
    specialization to the fractional Laplacian kernel `K_s(x) = ‖x‖^{-(n + 2s)}` minimizing the
    `H^s(Ω)` cost functional `hsCost s u_des lam S` over `NonlocalAdmissiblePairs`.
  - `nonlocalCost_eq_compliance_of_zero_des`, `localCost_eq_compliance_of_zero_des`,
    `compliance_zero_penalty_min_zero`, `local_compliance_zero_penalty_min_zero`,
    `zero_not_isAdmissibleControl`, and `zero_not_isLocalAdmissibleControl`
    (Remark 4.4): compliance reformulation when `u_des = 0`, zero
    degeneracy at `lam = 0`, and non-admissibility of `g ≡ 0`.
  - `perturbedNonlocalEnergy`, `perturbedNonlocalEnergyFrechet`, and
    `perturbedNonlocalEnergy_and_frechet_eq` (Remark 4.5):
    lower-order `- (η / 2) ∫_Ω u(x)^2 dx` perturbation identity.
  - `nonlocalL2TrackingCost` and `nonlocal_state_superquadratic_scaling` (Remark 4.6):
    superquadratic a priori scaling `[u]^2 ≤ C₁ [u] + C₂ [u]^q` for
    nontrivial states showing why an `L^2`-only tracking cost fails to yield a priori `X(Ω)` bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_09586

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal Topology

/-! ### 1. Hilbert-Space Weak Compactness and Lower Semicontinuity Helpers -/

section HilbertWeakHelpers

private lemma eventually_norm_sub_sq_ge_of_weak {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {y : ℕ → H} {y₀ : H} (w₀ : H)
    (hy : Tendsto (fun j ↦ inner ℝ (y j) (y₀ - w₀)) atTop (𝓝 (inner ℝ y₀ (y₀ - w₀))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ‖y₀ - w₀‖ ^ 2 - ε ≤ ‖y j - w₀‖ ^ 2 := by
  have hlim := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr (hlim.imp fun N hN j hj ↦ ?_)
  have h1 := (abs_lt.mp (by simpa [Real.dist_eq] using hN j hj)).1
  have hdecomp : ‖y j - w₀‖ ^ 2 =
      ‖y j - y₀‖ ^ 2 + 2 * (inner ℝ (y j) (y₀ - w₀) - inner ℝ y₀ (y₀ - w₀)) +
        ‖y₀ - w₀‖ ^ 2 := by
    have hsplit : y j - w₀ = (y j - y₀) + (y₀ - w₀) := by abel
    rw [hsplit, norm_add_sq_real, inner_sub_left]
  nlinarith [sq_nonneg ‖y j - y₀‖]

private lemma sum_le_of_tendsto_add_of_eventually_ge {a b : ℕ → ℝ} {m A B : ℝ}
    (hab : Tendsto (fun j ↦ a j + b j) atTop (𝓝 m)) (hb : Tendsto b atTop (𝓝 B))
    (ha : ∀ ε > 0, ∀ᶠ j in atTop, A - ε ≤ a j) :
    A + B ≤ m := by
  have ha_lim : Tendsto a atTop (𝓝 (m - B)) := by
    simpa using hab.sub hb
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hle : A - ε ≤ m - B := ge_of_tendsto ha_lim (ha ε hε)
  linarith

end HilbertWeakHelpers

/-! ### 2. Cylinder `L^2` Representation of `[u - u_des]_{X(Ω)}` and Penalty Convergence -/

section CylinderAndPenalty

variable {n : ℕ}

private lemma aemeasurable_kernel_of_admissible (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K) :
    AEMeasurable K volume := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  have hdenom : AEMeasurable (fun x : E ↦ min (‖x‖ ^ 2) (1 : ℝ)) volume :=
    ((continuous_norm.pow 2).min continuous_const).measurable.aemeasurable
  refine ((hK.integrable_min.aestronglyMeasurable.aemeasurable).div hdenom).congr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with x hx
  exact mul_div_cancel_left₀ (K x)
    (lt_min (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)) zero_lt_one).ne'

private lemma quasiMeasurePreserving_sub_prod :
    QuasiMeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 - z.2)
      (volume.prod volume) volume := by
  let E := EuclideanSpace ℝ (Fin n)
  let e : (E × E) ≃ᵐ (E × E) :=
    { toFun := fun z ↦ (z.1, z.1 - z.2), invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun z ↦ by ext <;> simp, right_inv := fun z ↦ by ext <;> simp
      measurable_toFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      measurable_invFun := measurable_fst.prodMk (measurable_fst.sub measurable_snd) }
  have he_mp : MeasurePreserving e (volume.prod volume) (volume.prod volume) := by
    refine ⟨e.measurable, Measure.ext fun S hS ↦ ?_⟩
    rw [Measure.map_apply e.measurable hS, Measure.prod_apply (e.measurable hS),
      Measure.prod_apply hS]
    refine lintegral_congr fun x ↦ ?_
    have hpre : Prod.mk x ⁻¹' (e ⁻¹' S) = (fun y ↦ x + -y) ⁻¹' (Prod.mk x ⁻¹' S) := by
      ext y; simp [e, sub_eq_add_neg]
    rw [hpre]
    exact ((measurePreserving_add_left volume x).comp
      (Measure.measurePreserving_neg volume)).measure_preimage
        (measurable_prodMk_left hS).nullMeasurableSet
  exact Measure.quasiMeasurePreserving_snd.comp he_mp.quasiMeasurePreserving

private lemma ae_fst_ne_snd_ex (hn : 0 < n) :
    ∀ᵐ z ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod volume), z.1 ≠ z.2 := by
  let E := EuclideanSpace ℝ (Fin n)
  have _ : Nontrivial E := by
    rw [← Module.finrank_pos_iff (R := ℝ), finrank_euclideanSpace, Fintype.card_fin]; exact hn
  rw [ae_iff]; push Not
  change (volume.prod volume) (diagonal E) = 0
  rw [Measure.prod_apply isClosed_diagonal.measurableSet]
  refine lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun x ↦ ?_)
  have hpre : Prod.mk x ⁻¹' diagonal E = {x} := by ext y; simp [diagonal, eq_comm]
  dsimp only; rw [hpre]; exact measure_singleton x

private lemma memLp_xCylinder_of_memXSpace (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemXSpace K Ω f) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.sqrt (K (z.1 - z.2)) * (f z.1 - f z.2)) 2
      ((volume.prod volume).restrict (nonlocalCylinder Ω)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hdiag := ae_fst_ne_snd_ex hn
  have haesm : AEStronglyMeasurable
      (fun z : E × E ↦ Real.sqrt (K (z.1 - z.2)) * (f z.1 - f z.2))
      ((volume.prod volume).restrict (nonlocalCylinder Ω)) :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      ((aemeasurable_kernel_of_admissible hn hK).comp_quasiMeasurePreserving
        quasiMeasurePreserving_sub_prod)).mul
      ((hf.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hf.1.aemeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd))).aestronglyMeasurable.restrict
  have hcongr : ∫⁻ z in nonlocalCylinder Ω,
      ‖Real.sqrt (K (z.1 - z.2)) * (f z.1 - f z.2)‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) =
      kernelGagliardoEnergy K Ω f := by
    rw [kernelGagliardoEnergy_def]
    refine setLIntegral_congr_fun_ae ((hΩ.prod MeasurableSet.univ).union
      (MeasurableSet.univ.prod hΩ)) ?_
    filter_upwards [hdiag] with z hne _
    have hKnn : 0 ≤ K (z.1 - z.2) := hK.nonneg _ (sub_ne_zero.mpr hne)
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hKnn]
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
    ENNReal.toReal_ofNat, hcongr]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.2.2

private def xCylinderLp (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemXSpace K Ω f) :
    Lp ℝ 2 ((volume.prod volume).restrict (nonlocalCylinder Ω)) :=
  (memLp_xCylinder_of_memXSpace hn hK hΩ hf).toLp _

private lemma norm_xCylinderLp_sq (hn : 0 < n) {s : ℝ}
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasurableSet Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemXSpace K Ω f) :
    ‖xCylinderLp hn hK hΩ hf‖ ^ 2 = xSeminorm K Ω f ^ 2 := by
  have hdiag := ae_fst_ne_snd_ex hn
  have hLp_eq : ‖xCylinderLp hn hK hΩ hf‖ ^ 2 = (kernelGagliardoEnergy K Ω f).toReal := by
    rw [Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat,
      ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    congr 1
    rw [kernelGagliardoEnergy_def]
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_xCylinder_of_memXSpace hn hK hΩ hf).coeFn_toLp,
      ae_restrict_of_ae hdiag] with z hzd hne
    have hKnn : 0 ≤ K (z.1 - z.2) := hK.nonneg _ (sub_ne_zero.mpr hne)
    dsimp only [xCylinderLp]
    rw [hzd, eNorm_mul, mul_pow,
      Real.eNorm_eq_ofReal (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt hKnn, ENNReal.rpow_two]
  rw [hLp_eq, xSeminorm_def, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
  norm_num

private lemma norm_xZeroSpace_eq_xSeminorm {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) :
    ‖u‖ = xSeminorm K (Ω : Set (EuclideanSpace ℝ (Fin n))) (u.val : _ → ℝ) := by
  obtain ⟨hn, _, _, _, _, hK⟩ := h.out
  let E := EuclideanSpace ℝ (Fin n)
  have h_eq_sq : ‖u‖ ^ 2 = xSeminorm K (Ω : Set E) (u.val : E → ℝ) ^ 2 := by
    have h1 : ‖u‖ ^ 2 = (∫⁻ z, ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume)).toReal := by
      rw [XZeroSpace.norm_eq_norm_diff, Lp.norm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          (Lp.aestronglyMeasurable u.diff), ENNReal.toReal_ofNat,
        ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h2 : xSeminorm K (Ω : Set E) (u.val : E → ℝ) ^ 2 =
        (kernelGagliardoEnergy K (Ω : Set E) (u.val : E → ℝ)).toReal := by
      rw [xSeminorm_def, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]; norm_num
    rw [h1, h2]; congr 1
    have hcompl_eq : (nonlocalCylinder (Ω : Set E))ᶜ =
        (Ω : Set E)ᶜ ×ˢ (Ω : Set E)ᶜ := by
      rw [nonlocalCylinder_eq_compl, compl_compl]
    have hcompl_meas : MeasurableSet ((Ω : Set E)ᶜ ×ˢ (Ω : Set E)ᶜ) :=
      Ω.isOpen.measurableSet.compl.prod Ω.isOpen.measurableSet.compl
    have hcompl_zero : ∫⁻ z in (nonlocalCylinder (Ω : Set E))ᶜ,
        ‖u.diff z‖ₑ ^ (2 : ℝ) ∂(volume.prod volume) = 0 := by
      rw [hcompl_eq, lintegral_eq_zero_iff'
        (Lp.aestronglyMeasurable u.diff |>.eNorm.pow_const _ |>.restrict)]
      change ∀ᵐ z ∂(volume.prod volume).restrict ((Ω : Set E)ᶜ ×ˢ (Ω : Set E)ᶜ),
        ‖u.diff z‖ₑ ^ (2 : ℝ) = 0
      rw [ae_restrict_iff' hcompl_meas]
      have hz_all : ∀ᵐ x ∂volume, x ∈ (Ω : Set E)ᶜ → u.val x = 0 :=
        (ae_restrict_iff' Ω.isOpen.measurableSet.compl).mp u.ae_zero_compl
      filter_upwards [u.diff_ae,
        Measure.quasiMeasurePreserving_fst.ae hz_all,
        Measure.quasiMeasurePreserving_snd.ae hz_all] with z hzd hz1 hz2 hz_mem
      rw [hzd, hz1 hz_mem.1, hz2 hz_mem.2, sub_zero, mul_zero, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num)]
    have hmeas_cyl : MeasurableSet (nonlocalCylinder (Ω : Set E)) :=
      (Ω.isOpen.measurableSet.prod MeasurableSet.univ).union
        (MeasurableSet.univ.prod Ω.isOpen.measurableSet)
    rw [← lintegral_add_compl _ hmeas_cyl, hcompl_zero, add_zero, kernelGagliardoEnergy_def]
    refine setLIntegral_congr_fun_ae hmeas_cyl ?_
    filter_upwards [u.diff_ae, ae_fst_ne_snd_ex hn] with z hzd hne _
    rw [hzd, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2, Real.sq_sqrt (hK.nonneg _ (sub_ne_zero.mpr hne))]
  have hnn1 : 0 ≤ ‖u‖ := norm_nonneg u
  have hnn2 : 0 ≤ xSeminorm K (Ω : Set E) (u.val : E → ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  nlinarith

private def xZeroToCylinderLpCLM {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)] :
    XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K →L[ℝ]
      Lp ℝ 2
        ((volume.prod volume).restrict (nonlocalCylinder (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
  have hn : 0 < n := h.out.1
  have hΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  have hK : IsAdmissibleKernel n h.out.2.2.2.choose K := h.out.2.2.2.choose_spec.2
  LinearMap.mkContinuous
    { toFun := fun u ↦ xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)
      map_add' := fun u v ↦ Lp.ext (by
        filter_upwards
          [(memLp_xCylinder_of_memXSpace hn hK hΩ
             (XZeroSpace.memXSpace_val hn hK (u + v))).coeFn_toLp,
           (memLp_xCylinder_of_memXSpace hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)).coeFn_toLp,
           (memLp_xCylinder_of_memXSpace hn hK hΩ (XZeroSpace.memXSpace_val hn hK v)).coeFn_toLp,
           Lp.coeFn_add (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u))
             (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK v)),
           ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_add u.val v.val)),
           ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_add u.val v.val))]
          with z h1 h2 h3 h4 hz1 hz2
        simp only [Pi.add_apply] at h4 hz1 hz2
        change (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK (u + v))) z =
          (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u) +
            xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK v)) z
        have h1' : (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK (u + v))) z =
            Real.sqrt (K (z.1 - z.2)) * ((u + v).val z.1 - (u + v).val z.2) := h1
        have h2' : (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)) z =
            Real.sqrt (K (z.1 - z.2)) * (u.val z.1 - u.val z.2) := h2
        have h3' : (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK v)) z =
            Real.sqrt (K (z.1 - z.2)) * (v.val z.1 - v.val z.2) := h3
        have hz1' : (u + v).val z.1 = u.val z.1 + v.val z.1 := hz1
        have hz2' : (u + v).val z.2 = u.val z.2 + v.val z.2 := hz2
        rw [h4, h1', h2', h3', hz1', hz2']; ring)
      map_smul' := fun c u ↦ Lp.ext (by
        filter_upwards
          [(memLp_xCylinder_of_memXSpace hn hK hΩ
             (XZeroSpace.memXSpace_val hn hK (c • u))).coeFn_toLp,
           (memLp_xCylinder_of_memXSpace hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)).coeFn_toLp,
           Lp.coeFn_smul c (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)),
           ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (Lp.coeFn_smul c u.val)),
           ae_restrict_of_ae (Measure.quasiMeasurePreserving_snd.ae (Lp.coeFn_smul c u.val))]
          with z h1 h2 h3 hz1 hz2
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 hz1 hz2 ⊢
        change (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK (c • u))) z =
          (c • xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)) z
        have h1' : (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK (c • u))) z =
            Real.sqrt (K (z.1 - z.2)) * ((c • u).val z.1 - (c • u).val z.2) := h1
        have h2' : (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)) z =
            Real.sqrt (K (z.1 - z.2)) * (u.val z.1 - u.val z.2) := h2
        have hz1' : (c • u).val z.1 = c * u.val z.1 := hz1
        have hz2' : (c • u).val z.2 = c * u.val z.2 := hz2
        rw [h3, h1', h2', hz1', hz2']; ring) }
    1
    fun u ↦ by
      rw [one_mul, LinearMap.coe_mk, AddHom.coe_mk]
      have hsq := norm_xCylinderLp_sq hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)
      rw [← norm_xZeroSpace_eq_xSeminorm] at hsq
      nlinarith [norm_nonneg (xCylinderLp hn hK hΩ (XZeroSpace.memXSpace_val hn hK u)),
        norm_nonneg u]

private lemma memXSpace_sub {s : ℝ} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (hn : 0 < n) (hK : IsAdmissibleKernel n s K) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemXSpace K Ω f) (hg : MemXSpace K Ω g) :
    MemXSpace K Ω (fun x ↦ f x - g x) := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (K (z.1 - z.2)) * ‖(f z.1 - g z.1) - (f z.2 - g z.2)‖ₑ ^ (2 : ℝ) ≤
        (4 : ℝ≥0∞) * (ENNReal.ofReal (K (z.1 - z.2)) * ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) +
          ENNReal.ofReal (K (z.1 - z.2)) * ‖g z.1 - g z.2‖ₑ ^ (2 : ℝ)) := fun z ↦ by
    have hsub : |(f z.1 - f z.2) - (g z.1 - g z.2)| ^ 2 ≤
        4 * (|f z.1 - f z.2| ^ 2 + |g z.1 - g z.2| ^ 2) := by
      rw [sq_abs]; nlinarith [sq_nonneg ((f z.1 - f z.2) + (g z.1 - g z.2)),
        sq_abs (f z.1 - f z.2), sq_abs (g z.1 - g z.2)]
    have he : ‖(f z.1 - g z.1) - (f z.2 - g z.2)‖ₑ ^ (2 : ℝ) ≤
        (4 : ℝ≥0∞) * (‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) + ‖g z.1 - g z.2‖ₑ ^ (2 : ℝ)) := by
      have hrew : (f z.1 - g z.1) - (f z.2 - g z.2) = (f z.1 - f z.2) - (g z.1 - g z.2) := by ring
      rw [hrew]; simp only [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      have h4 : ENNReal.ofReal (|(f z.1 - f z.2) - (g z.1 - g z.2)| ^ 2) ≤
          ENNReal.ofReal 4 * ENNReal.ofReal (|f z.1 - f z.2| ^ 2 + |g z.1 - g z.2| ^ 2) := by
        rw [← ENNReal.ofReal_mul (by norm_num)]; exact ENNReal.ofReal_le_ofReal hsub
      simpa using h4
    calc ENNReal.ofReal (K (z.1 - z.2)) * ‖(f z.1 - g z.1) - (f z.2 - g z.2)‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (K (z.1 - z.2)) *
            ((4 : ℝ≥0∞) * (‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) + ‖g z.1 - g z.2‖ₑ ^ (2 : ℝ))) :=
          mul_le_mul_right he _
      _ = _ := by ring
  have haemu : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (K (z.1 - z.2)) * ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ))
      ((volume.prod volume).restrict (nonlocalCylinder Ω)) := by
    refine ((ENNReal.measurable_ofReal.comp_aemeasurable
      ((aemeasurable_kernel_of_admissible hn hK).comp_quasiMeasurePreserving
        quasiMeasurePreserving_sub_prod)).mul ?_).mono_measure Measure.restrict_le_self
    exact (((hf.1.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hf.1.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).eNorm).pow_const 2
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
    (ENNReal.add_ne_top.mpr ⟨hf.2.2, hg.2.2⟩)) ?_
  calc kernelGagliardoEnergy K Ω (fun x ↦ f x - g x)
      ≤ ∫⁻ z in nonlocalCylinder Ω,
          (4 : ℝ≥0∞) * (ENNReal.ofReal (K (z.1 - z.2)) * ‖f z.1 - f z.2‖ₑ ^ (2 : ℝ) +
            ENNReal.ofReal (K (z.1 - z.2)) * ‖g z.1 - g z.2‖ₑ ^ (2 : ℝ))
          ∂(volume.prod volume) := lintegral_mono hpt
    _ = (4 : ℝ≥0∞) * (kernelGagliardoEnergy K Ω f + kernelGagliardoEnergy K Ω g) := by
        rw [lintegral_const_mul' (4 : ℝ≥0∞) _ (by norm_num),
          lintegral_add_left' haemu _, kernelGagliardoEnergy_def, kernelGagliardoEnergy_def]

private lemma norm_sub_xCylinderLp_eq_xSeminorm {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {u_des : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_des : MemXSpace K (Ω : Set (EuclideanSpace ℝ (Fin n))) u_des)
    (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) :
    ‖xZeroToCylinderLpCLM u -
        xCylinderLp h.out.1 h.out.2.2.2.choose_spec.2 Ω.isOpen.measurableSet hu_des‖ =
      xSeminorm K (Ω : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ u.val x - u_des x) := by
  have hn : 0 < n := h.out.1
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  have hK : IsAdmissibleKernel n h.out.2.2.2.choose K := h.out.2.2.2.choose_spec.2
  have hmem_diff : MemXSpace K (Ω : Set _) (fun x ↦ u.val x - u_des x) :=
    memXSpace_sub hn hK (XZeroSpace.memXSpace_val hn hK u) hu_des
  have heq_Lp : xZeroToCylinderLpCLM u - xCylinderLp hn hK hΩm hu_des =
      xCylinderLp hn hK hΩm hmem_diff := Lp.ext (by
    dsimp only [xCylinderLp]
    filter_upwards
      [(memLp_xCylinder_of_memXSpace hn hK hΩm (XZeroSpace.memXSpace_val hn hK u)).coeFn_toLp,
       (memLp_xCylinder_of_memXSpace hn hK hΩm hu_des).coeFn_toLp,
       (memLp_xCylinder_of_memXSpace hn hK hΩm hmem_diff).coeFn_toLp,
       Lp.coeFn_sub (xZeroToCylinderLpCLM u) (xCylinderLp hn hK hΩm hu_des)]
      with z h1 h2 h3 h4
    change (xZeroToCylinderLpCLM u - xCylinderLp hn hK hΩm hu_des) z =
      (xCylinderLp hn hK hΩm hmem_diff) z
    rw [h4, Pi.sub_apply]
    have h1' : (xZeroToCylinderLpCLM u) z =
        Real.sqrt (K (z.1 - z.2)) * (u.val z.1 - u.val z.2) := h1
    have h2' : (xCylinderLp hn hK hΩm hu_des) z =
        Real.sqrt (K (z.1 - z.2)) * (u_des z.1 - u_des z.2) := h2
    have h3' : (xCylinderLp hn hK hΩm hmem_diff) z =
        Real.sqrt (K (z.1 - z.2)) * ((u.val z.1 - u_des z.1) - (u.val z.2 - u_des z.2)) := h3
    rw [h1', h2', h3']; ring)
  rw [heq_Lp]
  have hsq := norm_xCylinderLp_sq hn hK hΩm hmem_diff
  have hnn1 : 0 ≤ ‖xCylinderLp hn hK hΩm hmem_diff‖ := norm_nonneg _
  have hnn2 : 0 ≤ xSeminorm K (Ω : Set _) (fun x ↦ u.val x - u_des x) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  nlinarith

private lemma tendsto_integral_abs_control_eval
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ_ar r q : ℝ} {C : ℝ → ℝ}
    {g_k : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hc_k : ∀ k, IsControlCore Ω a₁ a₂ μ_ar r q C (g_k k))
    (hunif : ∀ M > 0, TendstoUniformlyOn
      (fun k (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ g_k k p.1 p.2)
      (fun p ↦ g p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M))
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (q - 1)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    Tendsto (fun k ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g_k k x (S x)|)
      atTop (𝓝 (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x (S x)|)) := by
  obtain ⟨ha₁, ha₂, _, _, hq, _, _, _, _, _⟩ := hc_k 0
  classical
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  have hq1_pos : 0 < q - 1 := by linarith
  have hS_int : Integrable (fun x ↦ |S x| ^ (q - 1)) μ := by
    have he := hS.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq1_pos).ne'
      ENNReal.ofReal_ne_top hS.aestronglyMeasurable, ENNReal.toReal_ofReal hq1_pos.le] at he
    have hlt : ∫⁻ x, ‖|S x| ^ (q - 1)‖ₑ ∂μ < ⊤ := by
      have hcongr : ∀ x, ‖|S x| ^ (q - 1)‖ₑ = ‖S x‖ₑ ^ (q - 1) := fun x ↦ by
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq1_pos.le]
      simp_rw [hcongr]
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he; exact lt_irrefl ⊤ he
    exact ⟨(((Real.continuous_rpow_const hq1_pos.le).comp
      continuous_abs).measurable.comp_aemeasurable
      hS.aestronglyMeasurable.aemeasurable).aestronglyMeasurable, hlt⟩
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ a₁ + a₂ * |S x| ^ (q - 1)
  have hbound_int : Integrable bound μ := (integrable_const a₁).add (hS_int.const_mul a₂)
  have haesm_k : ∀ k, AEStronglyMeasurable (fun x ↦ |g_k k x (S x)|) μ := fun k ↦ by
    have hcar := isCaratheodoryNemytskii_extendZero (hc_k k)
    have hcomp := MeasureTheory.PDE.aestronglyMeasurable_comp_of_caratheodory
      (ae_restrict_mem Ω.isOpen.measurableSet) hcar.measurable_left hcar.continuous_right
      hS.aestronglyMeasurable
    refine hcomp.norm.congr ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp only [hx, ↓reduceIte, Real.norm_eq_abs]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound haesm_k hbound_int
    (fun k ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    exact (hc_k k).2.2.2.2.2.2.2.2.1 x hx (S x)
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    let M := |S x| + 1
    have hmem_prod : (x, S x) ∈ ((Ω : Set _) ×ˢ Set.Ioo (-M) M) :=
      ⟨hx, Set.mem_Ioo.mpr ⟨by linarith [neg_abs_le (S x)], by linarith [le_abs_self (S x)]⟩⟩
    have hpt := (hunif M (by positivity)).tendsto_at hmem_prod
    exact continuous_abs.continuousAt.tendsto.comp hpt

end CylinderAndPenalty

/-! ### 3. Main Existence Results (Theorems 4.1–4.2) and Fractional Corollary 4.3 -/

section MainExistence

variable {n : ℕ}

private lemma controlCore_cylinder_subseq
    (hn0 : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ}
    {g_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hcore : ∀ k, IsControlCore Ω a₁ a₂ μ r q C (g_seq k)) :
    ∃ (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ∀ M > 0, TendstoUniformlyOn
        (fun j (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ g_seq (φ j) p.1 p.2)
        (fun p ↦ g_bar p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M) := by
  obtain ⟨_, _, _, hr_gt, _, _, _, _, _, _⟩ := hcore 0
  have hr_ge1 : 1 ≤ r := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr_ge1⟩
  obtain ⟨φ, g_pair, hφ_mono, _, hunif_pair, _⟩ :=
    MeasureTheory.exists_subseq_tendstoUniformlyOn_all_cylinders (Ω := Ω) (r := r)
      hn0 hΩ hr_gt C
      (fun j ↦ (hcore j).2.2.2.2.2.2.1)
      (fun j M hM ↦ (hcore j).2.2.2.2.2.2.2.1 hr_ge1 M hM)
  exact ⟨fun x t ↦ g_pair (x, t), φ, hφ_mono, hunif_pair⟩

private lemma nonlocal_subseq_limit
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {p_seq : ℕ → XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K ×
      (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hp_mem : ∀ k, p_seq k ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C)
    {R_u : ℝ} (hu_bdd : ∀ k, ‖(p_seq k).1‖ ≤ R_u) :
    ∃ (u_bar : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)
      (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (u_bar, g_bar) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C ∧
      (∀ M > 0, TendstoUniformlyOn
        (fun j (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ (p_seq (φ j)).2 p.1 p.2)
        (fun p ↦ g_bar p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) ∧
      (∀ w : Lp ℝ 2 ((volume.prod volume).restrict
          (nonlocalCylinder (Ω : Set (EuclideanSpace ℝ (Fin n))))),
        Tendsto (fun j ↦ inner ℝ (xZeroToCylinderLpCLM (p_seq (φ j)).1) w)
          atTop (𝓝 (inner ℝ (xZeroToCylinderLpCLM u_bar) w))) ∧
      Tendsto
        (fun j ↦ toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)
          (p_seq (φ j)).1)
        atTop (𝓝 (toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) u_bar)) := by
  obtain ⟨u_bar, _, φ₁, hφ₁_mono, hu_weak₁⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded hu_bdd
  obtain ⟨g_bar, φ₂, hφ₂_mono, hunif_pair⟩ :=
    controlCore_cylinder_subseq (by omega) hΩ (fun j ↦ (hp_mem (φ₁ j)).1.2.2.2.1)
  have hu_weak : Tendsto
      (fun j ↦ toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)
        (p_seq (φ₁ (φ₂ j))).1)
      atTop (𝓝 (toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) u_bar)) :=
    hu_weak₁.comp hφ₂_mono.tendsto_atTop
  have hp_sub : ∀ j, ((p_seq (φ₁ (φ₂ j))).1, (p_seq (φ₁ (φ₂ j))).2) ∈
      NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C := fun j ↦ hp_mem (φ₁ (φ₂ j))
  have hpair_bar := nonlocalAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak hn hs0 hs1 hΩ hK
    hp_sub hunif_pair hu_weak
  refine ⟨u_bar, g_bar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, hpair_bar, hunif_pair, fun w ↦ ?_,
    hu_weak⟩
  let ℓ : StrongDual ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) :=
    (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 ((volume.prod volume).restrict
        (nonlocalCylinder (Ω : Set (EuclideanSpace ℝ (Fin n)))))) w).comp xZeroToCylinderLpCLM
  have h1 := ((WeakBilin.eval_continuous
    (topDualPairing ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)).flip ℓ).tendsto
    (toWeakSpace ℝ (XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K) u_bar)).comp hu_weak
  change Tendsto (fun j ↦ inner ℝ w (xZeroToCylinderLpCLM (p_seq ((φ₁ ∘ φ₂) j)).1)) atTop
    (𝓝 (inner ℝ w (xZeroToCylinderLpCLM u_bar))) at h1
  simpa only [real_inner_comm w] using h1

private lemma tendsto_of_csInf_le_lt_add_inv {α : Type*} (costSet : Set ℝ)
    (hcost_bdd : BddBelow costSet) (f : ℕ → α) (J : α → ℝ)
    (hf_mem : ∀ k, J (f k) ∈ costSet)
    (hf_lt : ∀ k, J (f k) < sInf costSet + 1 / ((k : ℝ) + 1)) :
    Tendsto (fun k ↦ J (f k)) atTop (𝓝 (sInf costSet)) := by
  have hadd : Tendsto (fun k : ℕ ↦ sInf costSet + 1 / ((k : ℝ) + 1)) atTop
      (𝓝 (sInf costSet + 0)) :=
    (tendsto_const_nhds (x := sInf costSet)).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hadd
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hadd
    (fun k ↦ csInf_le hcost_bdd (hf_mem k)) (fun k ↦ (hf_lt k).le)

/-- **Theorem 4.1**: on a bounded Lipschitz domain
`Ω ⊂ ℝ^n` (`n > 2`) with an admissible nonlocal kernel `K` (`0 < s < 1`), when the nonlocal
admissible state–control set `\mathcal{A}` (with fixed small-`t` modulus `δ` and coercivity
floor `c₀`) is nonempty, there exists an optimal state–control pair
`(\overline{u_s}, \overline{g_s}) ∈ \mathcal{A}` minimizing `I_s(u, g)` over `\mathcal{A}`. -/
theorem exists_minimizer_nonlocalControl
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [h : Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    (hA_ne : (NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C).Nonempty)
    {u_des : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_des : MemXSpace K (Ω : Set (EuclideanSpace ℝ (Fin n))) u_des)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (q - 1)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (u_bar : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)
      (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (u_bar, g_bar) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C ∧
        ∀ p ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C,
          nonlocalCost u_des lam S u_bar g_bar ≤ nonlocalCost u_des lam S p.1 p.2 := by
  have hn0 : 0 < n := by omega
  have hΩm : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) := Ω.isOpen.measurableSet
  let A := NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C
  let costSet : Set ℝ :=
    (fun p : XZeroSpace (Ω : Set _) K × _ ↦ nonlocalCost u_des lam S p.1 p.2) '' A
  have hcost_nonneg : ∀ (u : XZeroSpace (Ω : Set _) K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 ≤ nonlocalCost u_des lam S u g := fun u g ↦ by
    rw [nonlocalCost_def]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _))
  have hcost_ne : costSet.Nonempty := hA_ne.image _
  have hcost_bdd : BddBelow costSet := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hcost_nonneg p.1 p.2⟩
  let m : ℝ := sInf costSet
  have hex_seq : ∀ k : ℕ, ∃ p ∈ A, nonlocalCost u_des lam S p.1 p.2 < m + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨p, hpA, rfl⟩, hy⟩ := (csInf_lt_iff hcost_bdd hcost_ne).mp
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨p, hpA, hy⟩
  choose p_seq hp_mem hp_lt using hex_seq
  have hp_tendsto : Tendsto (fun k ↦ nonlocalCost u_des lam S (p_seq k).1 (p_seq k).2)
      atTop (𝓝 m) :=
    tendsto_of_csInf_le_lt_add_inv costSet hcost_bdd p_seq
      (fun p ↦ nonlocalCost u_des lam S p.1 p.2) (fun k ↦ ⟨p_seq k, hp_mem k, rfl⟩) hp_lt
  have hxsem_nonneg : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      0 ≤ xSeminorm K (Ω : Set _) f := fun f ↦ by
    rw [xSeminorm_def]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  let R_u : ℝ := Real.sqrt (m + 1) + xSeminorm K (Ω : Set _) u_des
  have hu_bdd : ∀ k : ℕ, ‖(p_seq k).1‖ ≤ R_u := fun k ↦ by
    have h1 : xSeminorm K (Ω : Set _) (fun x ↦ (p_seq k).1.val x - u_des x) ^ 2 ≤ m + 1 := by
      have hcost_k := (hp_lt k).le
      rw [nonlocalCost_def] at hcost_k
      have hpen : 0 ≤ lam * ∫ x in (Ω : Set _), |(p_seq k).2 x (S x)| :=
        mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _)
      have hfrac : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    have h2 : xSeminorm K (Ω : Set _) (fun x ↦ (p_seq k).1.val x - u_des x) ≤
        Real.sqrt (m + 1) := by
      rw [← Real.sqrt_sq (hxsem_nonneg _)]
      exact Real.sqrt_le_sqrt h1
    have htri : ‖(p_seq k).1‖ ≤
        xSeminorm K (Ω : Set _) (fun x ↦ (p_seq k).1.val x - u_des x) +
          xSeminorm K (Ω : Set _) u_des := by
      rw [norm_xZeroSpace_eq_xSeminorm]
      have hsq1 := norm_sub_xCylinderLp_eq_xSeminorm hu_des (p_seq k).1
      have hsq2 := norm_xCylinderLp_sq hn0 hK hΩm hu_des
      have hsq3 := norm_xCylinderLp_sq hn0 hK hΩm (XZeroSpace.memXSpace_val hn0 hK (p_seq k).1)
      have hnn_u := hxsem_nonneg ((p_seq k).1.val : _ → ℝ)
      have hnn_d := hxsem_nonneg u_des
      have hnorm_u : ‖xZeroToCylinderLpCLM (p_seq k).1‖ =
          xSeminorm K (Ω : Set _) ((p_seq k).1.val : _ → ℝ) := by
        have h1 : ‖xZeroToCylinderLpCLM (p_seq k).1‖ ^ 2 =
            xSeminorm K (Ω : Set _) ((p_seq k).1.val : _ → ℝ) ^ 2 := hsq3
        nlinarith [norm_nonneg (xZeroToCylinderLpCLM (p_seq k).1)]
      have hnorm_d : ‖xCylinderLp hn0 hK hΩm hu_des‖ = xSeminorm K (Ω : Set _) u_des := by
        nlinarith [norm_nonneg (xCylinderLp hn0 hK hΩm hu_des)]
      rw [← hnorm_u, ← hsq1, ← hnorm_d, add_comm]
      exact norm_le_insert' (xZeroToCylinderLpCLM (p_seq k).1) (xCylinderLp hn0 hK hΩm hu_des)
    exact htri.trans (add_le_add_left h2 _)
  obtain ⟨u_bar, g_bar, φ, hφ_mono, hpair_bar, hunif, hc_sub_weak, _⟩ :=
    nonlocal_subseq_limit hn hs0 hs1 hΩ hK hp_mem hu_bdd
  have hpen_tendsto : Tendsto (fun j ↦ lam * ∫ x in (Ω : Set _), |(p_seq (φ j)).2 x (S x)|)
      atTop (𝓝 (lam * ∫ x in (Ω : Set _), |g_bar x (S x)|)) :=
    (tendsto_integral_abs_control_eval hΩ (fun j ↦ (hp_mem (φ j)).1.2.2.2.1) hunif hS).const_mul lam
  have hcost_le_m : nonlocalCost u_des lam S u_bar g_bar ≤ m := by
    rw [nonlocalCost_def]
    refine sum_le_of_tendsto_add_of_eventually_ge
      ((hp_tendsto.comp hφ_mono.tendsto_atTop).congr fun j ↦
        nonlocalCost_def u_des lam S (p_seq (φ j)).1 (p_seq (φ j)).2)
      hpen_tendsto fun ε hε ↦ ?_
    have hev := eventually_norm_sub_sq_ge_of_weak
      (xCylinderLp h.out.1 h.out.2.2.2.choose_spec.2 hΩm hu_des) (hc_sub_weak _) hε
    refine hev.mono fun j hj ↦ ?_
    rwa [norm_sub_xCylinderLp_eq_xSeminorm hu_des u_bar,
      norm_sub_xCylinderLp_eq_xSeminorm hu_des (p_seq (φ j)).1] at hj
  exact ⟨u_bar, g_bar, hpair_bar, fun p hp ↦ hcost_le_m.trans (csInf_le hcost_bdd ⟨p, hp, rfl⟩)⟩

private lemma poincare_h1ZeroSpace (hn0 : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {R₀ : ℝ} (hsub_ball : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 R₀)
    (u : H1ZeroSpace Ω) :
    ‖TauCeti.W1p.value (u : H1Space Ω)‖ ≤ 2 * R₀ * ‖TauCeti.W1p.gradient (u : H1Space Ω)‖ := by
  have hclosedL : IsClosed {v : H1Space Ω | ‖W1p.valueL v‖ ≤ 2 * R₀ * ‖W1p.gradientL v‖} :=
    isClosed_le (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.norm.const_mul _)
  have hclosed : IsClosed {v : H1Space Ω | ‖W1p.value v‖ ≤ 2 * R₀ * ‖W1p.gradient v‖} := by
    simpa only [W1p.valueL_apply, W1p.gradientL_apply] using hclosedL
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) u.2
  have hk : (n - 1) + 1 = n := Nat.sub_add_cancel hn0
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n - 1) + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hk.symm)
  let V : Opens (EuclideanSpace ℝ (Fin ((n - 1) + 1))) :=
    ⟨e '' (Ω : Set _), e.toHomeomorph.isOpenMap _ Ω.isOpen⟩
  have hV_ball : (V : Set (EuclideanSpace ℝ (Fin ((n - 1) + 1)))) ⊆ Metric.ball 0 R₀ := by
    rintro _ ⟨x, hx, rfl⟩; simpa [dist_eq_norm] using hsub_ball hx
  let ψ : TestFunction V ℝ ⊤ :=
    { toFun := fun y ↦ φ (e.symm y), contDiff' := φ.contDiff.comp e.symm.contDiff,
      hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph,
      tsupport_subset' := fun y hy ↦ by
        have hy' : e.symm y ∈ tsupport φ := by
          have hpre : (e.symm : _ → _) ⁻¹' closure (Function.support φ) =
              closure ((e.symm : _ → _) ⁻¹' Function.support φ) :=
            e.symm.toHomeomorph.preimage_closure (Function.support φ)
          exact (Set.ext_iff.mp hpre y).mpr hy
        exact ⟨e.symm y, φ.tsupport_subset hy', e.apply_symm_apply y⟩ }
  have hpoinc_V := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (p := (2 : ℝ≥0∞)) hV_ball (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
  have hval_eq : ∀ {k : ℕ} {W : Opens (EuclideanSpace ℝ (Fin k))} (f : TestFunction W ℝ ⊤),
      ‖W1p.value (W1p.ofTestFunctionₗ volume W 2 f)‖ = (eLpNorm (f : _ → ℝ) 2 volume).toReal :=
    fun f ↦ by
      rw [W1p.value_ofTestFunctionₗ, Lp.norm_def, ← Lp.eNorm_def, enorm_testFunctionLp_eq_eLpNorm]
  have hgrad_eq : ∀ {k : ℕ} {W : Opens (EuclideanSpace ℝ (Fin k))} (f : TestFunction W ℝ ⊤),
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume W 2 f)‖ =
        (eLpNorm (fderiv ℝ (f : _ → ℝ)) 2 volume).toReal := fun f ↦ by
    rw [W1p.gradient_ofTestFunctionₗ, Lp.norm_def, ← Lp.eNorm_def,
      enorm_gradientTestFunctionLp_eq_eLpNorm_fderiv]
  have hmp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  have heLp_val : eLpNorm (ψ : _ → ℝ) 2 volume = eLpNorm (φ : _ → ℝ) 2 volume :=
    eLpNorm_comp_measurePreserving φ.contDiff.continuous.aestronglyMeasurable hmp
  have hfderiv_ψ : ∀ y, fderiv ℝ (ψ : _ → ℝ) y =
      (fderiv ℝ (φ : _ → ℝ) (e.symm y)).comp e.symm.toContinuousLinearMap :=
    fun y ↦ ((φ.contDiff.differentiable (by simp) (e.symm y)).hasFDerivAt.comp y
      e.symm.toContinuousLinearEquiv.hasFDerivAt).fderiv
  have heLp_grad : eLpNorm (fderiv ℝ (ψ : _ → ℝ)) 2 volume =
      eLpNorm (fderiv ℝ (φ : _ → ℝ)) 2 volume := by
    have hnorm_eq : ∀ y,
        ‖fderiv ℝ (ψ : _ → ℝ) y‖ₑ = ‖fderiv ℝ (φ : _ → ℝ) (e.symm y)‖ₑ := fun y ↦ by
      have hop : ‖fderiv ℝ (ψ : _ → ℝ) y‖ = ‖fderiv ℝ (φ : _ → ℝ) (e.symm y)‖ := by
        refine le_antisymm ?_ ?_
        · rw [hfderiv_ψ y]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _)
              e.symm.toLinearIsometry.norm_toContinuousLinearMap_le)
        · have hback : fderiv ℝ (φ : _ → ℝ) (e.symm y) =
              (fderiv ℝ (ψ : _ → ℝ) y).comp e.toContinuousLinearMap := by
            ext v; simp [hfderiv_ψ y]
          rw [hback]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_of_le_one_right (norm_nonneg _)
              e.toLinearIsometry.norm_toContinuousLinearMap_le)
      exact ENNReal.coe_inj.mpr (NNReal.eq hop)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (φ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (ψ.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    simp only [ENNReal.rpow_two]
    simp_rw [hnorm_eq]
    have hf_aem : AEMeasurable (fun x ↦ ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2)
        (Measure.map e.symm volume) := by
      rw [hmp.map_eq]
      exact ((((φ.contDiff.continuous_fderiv (by simp)).eNorm).measurable).pow_const
        2).aemeasurable
    have hint_eq : ∫⁻ x, ‖fderiv ℝ (φ : _ → ℝ) (e.symm x)‖ₑ ^ 2 ∂volume =
        ∫⁻ x, ‖fderiv ℝ (φ : _ → ℝ) x‖ₑ ^ 2 ∂volume := by
      refine (lintegral_map' hf_aem hmp.measurable.aemeasurable).symm.trans ?_
      rw [hmp.map_eq]
    exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / 2 : ℝ)) hint_eq
  change ‖W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)‖ ≤
    2 * R₀ * ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ)‖
  rw [hval_eq φ, hgrad_eq φ, ← heLp_val, ← heLp_grad, ← hval_eq ψ, ← hgrad_eq ψ]
  exact hpoinc_V

private lemma local_subseq_limit
    (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {p_seq : ℕ → H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    (hp_mem : ∀ k, p_seq k ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C)
    {R_u : ℝ} (hu_bdd : ∀ k, ‖(p_seq k).1‖ ≤ R_u) :
    ∃ (u_bar : H1ZeroSpace Ω) (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (u_bar, g_bar) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C ∧
      (∀ M > 0, TendstoUniformlyOn
        (fun j (p : EuclideanSpace ℝ (Fin n) × ℝ) ↦ (p_seq (φ j)).2 p.1 p.2)
        (fun p ↦ g_bar p.1 p.2) atTop ((Ω : Set _) ×ˢ Set.Ioo (-M) M)) ∧
      (∀ v : H1Space Ω,
        Tendsto (fun j ↦ inner ℝ (TauCeti.W1p.gradient ((p_seq (φ j)).1 : H1Space Ω))
          (TauCeti.W1p.gradient v))
          atTop (𝓝 (inner ℝ (TauCeti.W1p.gradient (u_bar : H1Space Ω))
            (TauCeti.W1p.gradient v)))) := by
  have hu_bdd_w1p0 : Bornology.IsBounded
      (Set.range (fun k ↦ ((p_seq k).1 : TauCeti.W1p0 volume Ω 2))) :=
    isBounded_iff_forall_norm_le.mpr ⟨R_u, by rintro _ ⟨k, rfl⟩; exact hu_bdd k⟩
  obtain ⟨u_bar, φ₁, hφ₁_mono, hu_weak₁⟩ :=
    TauCeti.W1p0.exists_subseq_tendsto_toWeakSpace (mu := volume) (Omega := Ω) (p := 2)
      (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hu_bdd_w1p0
  obtain ⟨g_bar, φ₂, hφ₂_mono, hunif_pair⟩ :=
    controlCore_cylinder_subseq (by omega) hΩ (fun j ↦ (hp_mem (φ₁ j)).1.2.2.2.1)
  have hu_weak : Tendsto (fun j ↦ toWeakSpace ℝ (H1ZeroSpace Ω) (p_seq (φ₁ (φ₂ j))).1)
      atTop (𝓝 (toWeakSpace ℝ _ u_bar)) := hu_weak₁.comp hφ₂_mono.tendsto_atTop
  have hp_sub : ∀ j, ((p_seq (φ₁ (φ₂ j))).1, (p_seq (φ₁ (φ₂ j))).2) ∈
      LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C := fun j ↦ hp_mem (φ₁ (φ₂ j))
  have hpair_bar := localAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak hn hΩ
    hp_sub hunif_pair hu_weak
  refine ⟨u_bar, g_bar, φ₁ ∘ φ₂, hφ₁_mono.comp hφ₂_mono, hpair_bar, hunif_pair, fun v ↦ ?_⟩
  let gradEval : H1ZeroSpace Ω →L[ℝ] ℝ :=
    (innerSL ℝ (W1p.gradient v)).comp
      ((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).comp
        (TauCeti.w1p0Submodule volume Ω 2).subtypeL)
  have h1 := ((WeakBilin.eval_continuous (topDualPairing ℝ (H1ZeroSpace Ω)).flip gradEval).tendsto
    (toWeakSpace ℝ (H1ZeroSpace Ω) u_bar)).comp hu_weak
  change Tendsto (fun j ↦ gradEval (p_seq ((φ₁ ∘ φ₂) j)).1) atTop (𝓝 (gradEval u_bar)) at h1
  simp only [gradEval, ContinuousLinearMap.comp_apply, innerSL_apply_apply, W1p.gradientL_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype] at h1
  simpa only [real_inner_comm (W1p.gradient v)] using h1

private lemma local_minimizing_seq_bounded
    (hn0 : 0 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u_des : H1Space Ω) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {p_seq : ℕ → H1ZeroSpace Ω × (EuclideanSpace ℝ (Fin n) → ℝ → ℝ)}
    {m : ℝ}
    (hp_lt : ∀ k : ℕ, localCost u_des lam S (p_seq k).1 (p_seq k).2 < m + 1 / ((k : ℝ) + 1)) :
    ∃ R_u : ℝ, ∀ k : ℕ, ‖(p_seq k).1‖ ≤ R_u := by
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨R_ball, hR_ball⟩ := hbdd.subset_ball 0
  let R₀ := max R_ball 1
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right R_ball 1)
  have hsub_ball : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 R₀ :=
    hR_ball.trans (Metric.ball_subset_ball (le_max_left R_ball 1))
  refine ⟨(2 * R₀ + 1) * (Real.sqrt (m + 1) + ‖TauCeti.W1p.gradient u_des‖), fun k ↦ ?_⟩
  have h1 : ‖TauCeti.W1p.gradient (((p_seq k).1 : H1Space Ω) - u_des)‖ ^ 2 ≤ m + 1 := by
    have hcost_k := (hp_lt k).le
    rw [localCost_def] at hcost_k
    have hpen : 0 ≤ lam * ∫ x in (Ω : Set _), |(p_seq k).2 x (S x)| :=
      mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _)
    have hfrac : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    exact (le_add_of_nonneg_right hpen).trans (hcost_k.trans (add_le_add_right hfrac m))
  have h2 : ‖TauCeti.W1p.gradient (((p_seq k).1 : H1Space Ω) - u_des)‖ ≤ Real.sqrt (m + 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h1
  have hgrad_le : ‖TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω)‖ ≤
      Real.sqrt (m + 1) + ‖TauCeti.W1p.gradient u_des‖ := by
    have hsub : TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω) =
        TauCeti.W1p.gradient (((p_seq k).1 : H1Space Ω) - u_des) +
          TauCeti.W1p.gradient u_des := by
      have hlin : W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) ((p_seq k).1 : H1Space Ω) =
          W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)
            (((p_seq k).1 : H1Space Ω) - u_des) +
          W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) u_des := by
        rw [← map_add, sub_add_cancel]
      simpa only [W1p.gradientL_apply] using hlin
    rw [hsub]; exact (norm_add_le _ _).trans (add_le_add h2 le_rfl)
  calc ‖(p_seq k).1‖
      = ‖(((p_seq k).1 : H1Space Ω) : Sobolev1JetLp volume Ω 2)‖ := by
        rw [← Submodule.norm_coe, ← Submodule.norm_coe ((p_seq k).1 : H1Space Ω)]
    _ ≤ ‖TauCeti.W1p.value ((p_seq k).1 : H1Space Ω)‖ +
          ‖TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω)‖ := by
        simpa only [W1p.value_coe, W1p.gradient_coe] using
          Sobolev1JetLp.norm_le_norm_value_add_norm_gradient
            (((p_seq k).1 : H1Space Ω) : Sobolev1JetLp volume Ω 2)
      _ ≤ 2 * R₀ * ‖TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω)‖ +
            1 * ‖TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω)‖ := by
          rw [one_mul]
          exact add_le_add_left (poincare_h1ZeroSpace hn0 hsub_ball (p_seq k).1) _
      _ = (2 * R₀ + 1) * ‖TauCeti.W1p.gradient ((p_seq k).1 : H1Space Ω)‖ := by ring
      _ ≤ (2 * R₀ + 1) * (Real.sqrt (m + 1) + ‖TauCeti.W1p.gradient u_des‖) :=
          mul_le_mul_of_nonneg_left hgrad_le (by positivity)

private lemma w1p_gradient_sub {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u v : H1Space Ω) :
    TauCeti.W1p.gradient (u - v) = TauCeti.W1p.gradient u - TauCeti.W1p.gradient v := by
  have hlin : W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) (u - v) =
      W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) u -
      W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) v :=
    map_sub _ _ _
  simpa only [W1p.gradientL_apply] using hlin

/-- **Theorem 4.2**: on a bounded Lipschitz domain `Ω ⊂ ℝ^n`
(`n > 2`), when the local admissible state–control set `\mathcal{A}^{loc}` (with fixed
small-`t` modulus `δ` and coercivity floor `c₀`) is nonempty, there exists an optimal
state–control pair `(\overline{u}, \overline{g}) ∈ \mathcal{A}^{loc}` minimizing `I_{loc}(u, g)`
over `\mathcal{A}^{loc}`. -/
theorem exists_minimizer_localControl
    (hn : 2 < n) {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    (hA_ne : (LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C).Nonempty)
    (u_des : H1Space Ω) {lam : ℝ} (hlam : 0 ≤ lam)
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (q - 1)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (u_bar : H1ZeroSpace Ω) (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (u_bar, g_bar) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C ∧
        ∀ p ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C,
          localCost u_des lam S u_bar g_bar ≤ localCost u_des lam S p.1 p.2 := by
  have hn0 : 0 < n := by omega
  let A := LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C
  let costSet : Set ℝ := (fun p : H1ZeroSpace Ω × _ ↦ localCost u_des lam S p.1 p.2) '' A
  have hcost_nonneg : ∀ (u : H1ZeroSpace Ω) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      0 ≤ localCost u_des lam S u g := fun u g ↦ by
    rw [localCost_def]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _))
  have hcost_ne : costSet.Nonempty := hA_ne.image _
  have hcost_bdd : BddBelow costSet := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hcost_nonneg p.1 p.2⟩
  let m : ℝ := sInf costSet
  have hex_seq : ∀ k : ℕ, ∃ p ∈ A, localCost u_des lam S p.1 p.2 < m + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨p, hpA, rfl⟩, hy⟩ := (csInf_lt_iff hcost_bdd hcost_ne).mp
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨p, hpA, hy⟩
  choose p_seq hp_mem hp_lt using hex_seq
  have hp_tendsto : Tendsto (fun k ↦ localCost u_des lam S (p_seq k).1 (p_seq k).2)
      atTop (𝓝 m) :=
    tendsto_of_csInf_le_lt_add_inv costSet hcost_bdd p_seq
      (fun p ↦ localCost u_des lam S p.1 p.2) (fun k ↦ ⟨p_seq k, hp_mem k, rfl⟩) hp_lt
  obtain ⟨R_u, hu_bdd⟩ := local_minimizing_seq_bounded hn0 hΩ u_des hlam hp_lt
  have hp_mem' : ∀ k, p_seq k ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C := hp_mem
  obtain ⟨u_bar, g_bar, φ, hφ_mono, hpair_bar, hunif, hgrad_sub_weak⟩ :=
    local_subseq_limit hn hΩ hp_mem' hu_bdd
  have hpen_tendsto : Tendsto (fun j ↦ lam * ∫ x in (Ω : Set _), |(p_seq (φ j)).2 x (S x)|)
      atTop (𝓝 (lam * ∫ x in (Ω : Set _), |g_bar x (S x)|)) :=
    (tendsto_integral_abs_control_eval hΩ (fun j ↦ (hp_mem (φ j)).1.2.2.2.1) hunif hS).const_mul lam
  have hcost_le_m : localCost u_des lam S u_bar g_bar ≤ m := by
    rw [localCost_def]
    refine sum_le_of_tendsto_add_of_eventually_ge
      ((hp_tendsto.comp hφ_mono.tendsto_atTop).congr fun j ↦
        localCost_def u_des lam S (p_seq (φ j)).1 (p_seq (φ j)).2)
      hpen_tendsto fun ε hε ↦ ?_
    have hw1 := w1p_gradient_sub (u_bar : H1Space Ω) u_des
    have hdir : Tendsto
        (fun j ↦ inner ℝ (TauCeti.W1p.gradient ((p_seq (φ j)).1 : H1Space Ω))
          (TauCeti.W1p.gradient (u_bar : H1Space Ω) - TauCeti.W1p.gradient u_des))
        atTop (𝓝 (inner ℝ (TauCeti.W1p.gradient (u_bar : H1Space Ω))
          (TauCeti.W1p.gradient (u_bar : H1Space Ω) - TauCeti.W1p.gradient u_des))) := by
      simpa only [hw1] using hgrad_sub_weak ((u_bar : H1Space Ω) - u_des)
    have hev := eventually_norm_sub_sq_ge_of_weak (TauCeti.W1p.gradient u_des) hdir hε
    refine hev.mono fun j hj ↦ ?_
    have hw2 := w1p_gradient_sub ((p_seq (φ j)).1 : H1Space Ω) u_des
    simpa only [hw1, hw2] using hj
  exact ⟨u_bar, g_bar, hpair_bar, fun p hp ↦ hcost_le_m.trans (csInf_le hcost_bdd ⟨p, hp, rfl⟩)⟩

/-- **Corollary 4.3**: for the fractional Laplacian kernel
`K_s(x) = ‖x‖^{-(n + 2s)}` (`0 < s < 1`, `n > 2`), there exists an optimal state–control pair
`(\overline{u_s}, \overline{g_s})` minimizing the fractional `H^s(Ω)` cost functional
`hsCost s u_des lam S` over all admissible weak solutions in `\widetilde{X}(\mathbb{R}^n) × Z_{ad}`,
with `\overline{u_s}` lying in `H^s(Ω)`. -/
theorem exists_minimizer_fractionalKernel
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s' : ℝ, 0 < s' ∧ IsAdmissibleKernel n s' (fractionalKernel n s))]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    (hA_ne : (NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C).Nonempty)
    {u_des : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_des : u_des ∈ HsSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) s)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    (hS : MemLp S (ENNReal.ofReal (q - 1)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    ∃ (u_bar : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s))
      (g_bar : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
      (u_bar, g_bar) ∈
          NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C ∧
        (u_bar.val : EuclideanSpace ℝ (Fin n) → ℝ) ∈ HsSpace (Ω : Set _) s ∧
        ∀ p ∈ NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C,
          hsCost s u_des lam S u_bar g_bar ≤ hsCost s u_des lam S p.1 p.2 := by
  have hn0 : 0 < n := by omega
  have hK := isAdmissibleKernel_fractionalKernel hn0 hs0 hs1
  let A := NonlocalAdmissiblePairs Ω (fractionalKernel n s) s a₁ a₂ μ r q ω₀ c₀ δ C
  let costSet : Set ℝ :=
    (fun p : XZeroSpace (Ω : Set _) (fractionalKernel n s) × _ ↦
      hsCost s u_des lam S p.1 p.2) '' A
  have hcost_nonneg : ∀ (u : XZeroSpace (Ω : Set _) (fractionalKernel n s))
      (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ), 0 ≤ hsCost s u_des lam S u g := fun u g ↦ by
    rw [hsCost_def]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _))
  have hcost_ne : costSet.Nonempty := hA_ne.image _
  have hcost_bdd : BddBelow costSet := ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hcost_nonneg p.1 p.2⟩
  let m : ℝ := sInf costSet
  have hex_seq : ∀ k : ℕ, ∃ p ∈ A, hsCost s u_des lam S p.1 p.2 < m + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨p, hpA, rfl⟩, hy⟩ := (csInf_lt_iff hcost_bdd hcost_ne).mp
      (lt_add_of_pos_right m (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
    exact ⟨p, hpA, hy⟩
  choose p_seq hp_mem hp_lt using hex_seq
  have hp_tendsto : Tendsto (fun k ↦ hsCost s u_des lam S (p_seq k).1 (p_seq k).2)
      atTop (𝓝 m) :=
    tendsto_of_csInf_le_lt_add_inv costSet hcost_bdd p_seq
      (fun p ↦ hsCost s u_des lam S p.1 p.2) (fun k ↦ ⟨p_seq k, hp_mem k, rfl⟩) hp_lt
  have hM₀ : ∀ k : ℕ, hsSeminorm (Ω : Set _) s ((p_seq k).1.val : _ → ℝ) ≤
      Real.sqrt (m + 1) + hsSeminorm (Ω : Set _) s u_des := fun k ↦ by
    have h1 : hsSeminorm (Ω : Set _) s (fun x ↦ (p_seq k).1.val x - u_des x) ^ 2 ≤ m + 1 := by
      have hcost_k := (hp_lt k).le; rw [hsCost_def] at hcost_k
      have hpen : 0 ≤ lam * ∫ x in (Ω : Set _), |(p_seq k).2 x (S x)| :=
        mul_nonneg hlam (integral_nonneg fun _ ↦ abs_nonneg _)
      have hfrac : 1 / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      linarith
    have h2 : hsSeminorm (Ω : Set _) s (((p_seq k).1.val : _ → ℝ) - u_des) ≤
        Real.sqrt (m + 1) :=
      Real.le_sqrt_of_sq_le h1
    have hu_hs : ((p_seq k).1.val : _ → ℝ) ∈ HsSpace (Ω : Set _) s :=
      ((xSpace_continuousEmbedding_hsSpace hn0 hK (Ω : Set _)).choose_spec.2
        (p_seq k).1.val (XZeroSpace.memXSpace_val hn0 hK (p_seq k).1)).1
    have hdiff_hs : ((p_seq k).1.val : _ → ℝ) - u_des ∈ HsSpace (Ω : Set _) s :=
      sub_mem hu_hs hu_des
    have hneg_des : -u_des ∈ HsSpace (Ω : Set _) s :=
      neg_mem hu_des
    have htri := hsSeminorm_sub_le hn0 s hdiff_hs hneg_des
    have hfun : (fun x ↦ (((p_seq k).1.val : _ → ℝ) - u_des) x - (-u_des) x) =
        ((p_seq k).1.val : _ → ℝ) := by ext x; simp
    have hneg_semi : hsSeminorm (Ω : Set _) s (-u_des) = hsSeminorm (Ω : Set _) s u_des := by
      simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using
        hsSeminorm_smul_eq hn0 s (-1) hu_des
    rw [hfun, hneg_semi] at htri
    exact htri.trans (add_le_add h2 le_rfl)
  obtain ⟨R_u, hu_bdd⟩ := hs_bounded_of_hsSeminorm_bounded hn hs0 hs1 hΩ hK hp_mem hM₀
  obtain ⟨u_bar, g_bar, φ, hφ_mono, hpair_bar, hunif, _, hu_weak⟩ :=
    nonlocal_subseq_limit hn hs0 hs1 hΩ hK hp_mem hu_bdd
  have hpen_tendsto : Tendsto (fun j ↦ lam * ∫ x in (Ω : Set _), |(p_seq (φ j)).2 x (S x)|)
      atTop (𝓝 (lam * ∫ x in (Ω : Set _), |g_bar x (S x)|)) :=
    (tendsto_integral_abs_control_eval hΩ (fun j ↦ (hp_mem (φ j)).1.2.2.2.1) hunif hS).const_mul lam
  have hcost_le_m : hsCost s u_des lam S u_bar g_bar ≤ m := by
    rw [hsCost_def]
    refine sum_le_of_tendsto_add_of_eventually_ge
      ((hp_tendsto.comp hφ_mono.tendsto_atTop).congr fun j ↦
        hsCost_def s u_des lam S (p_seq (φ j)).1 (p_seq (φ j)).2)
      hpen_tendsto fun ε hε ↦ ?_
    let L := Lp ℝ 2 ((volume.prod volume).restrict
      ((Ω : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    let w : L := xZeroToHsDomainLpCLM hs0 hs1 u_bar - hsDomainLp hn0 s hu_des
    let ℓ : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) (fractionalKernel n s) →L[ℝ] ℝ :=
      (innerSL ℝ w).comp (xZeroToHsDomainLpCLM hs0 hs1)
    have hdir0 : Tendsto (fun j ↦ inner ℝ (xZeroToHsDomainLpCLM hs0 hs1 (p_seq (φ j)).1) w)
        atTop (𝓝 (inner ℝ (xZeroToHsDomainLpCLM hs0 hs1 u_bar) w)) := by
      have h0 := ((WeakBilin.eval_continuous
        (topDualPairing ℝ (XZeroSpace (Ω : Set _) (fractionalKernel n s))).flip ℓ).tendsto
        (toWeakSpace ℝ _ u_bar)).comp hu_weak
      change Tendsto (fun j ↦ ℓ (p_seq (φ j)).1) atTop (𝓝 (ℓ u_bar)) at h0
      simp only [ℓ, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h0
      have hfn : (fun j ↦ inner ℝ w (xZeroToHsDomainLpCLM hs0 hs1 (p_seq (φ j)).1)) =
          fun j ↦ inner ℝ (xZeroToHsDomainLpCLM hs0 hs1 (p_seq (φ j)).1) w :=
        funext fun j ↦ real_inner_comm _ _
      have hlim : inner ℝ w (xZeroToHsDomainLpCLM hs0 hs1 u_bar) =
          inner ℝ (xZeroToHsDomainLpCLM hs0 hs1 u_bar) w := real_inner_comm _ _
      rwa [hfn, hlim] at h0
    have hev := eventually_norm_sub_sq_ge_of_weak (hsDomainLp hn0 s hu_des) hdir0 hε
    refine hev.mono fun j hj ↦ ?_
    rwa [norm_sub_hsDomainLp_eq_hsSeminorm hs0 hs1 hu_des u_bar,
      norm_sub_hsDomainLp_eq_hsSeminorm hs0 hs1 hu_des (p_seq (φ j)).1] at hj
  obtain ⟨_, _, hu_hs⟩ := xSpace_continuousEmbedding_hsSpace (by omega : 0 < n) hK (Ω : Set _)
  exact ⟨u_bar, g_bar, hpair_bar,
    (hu_hs u_bar.val (XZeroSpace.memXSpace_val (by omega : 0 < n) hK u_bar)).1,
    fun p hp ↦ hcost_le_m.trans (csInf_le hcost_bdd ⟨p, hp, rfl⟩)⟩

end MainExistence

/-! ### 4. Discussion Remarks (Remarks 4.4–4.6) -/

section DiscussionRemarks

variable {n : ℕ}

/-- **Remark 4.4 (nonlocal compliance reformulation)**: when
`u_des = 0`, for any admissible state–control pair `(u, g) ∈ \mathcal{A}`, the weak state
equation `(J^K_g)'(u)(u) = 0` yields `[u]^2_{X(\Omega)} = \int_\Omega g(x, u(x)) u(x)\,dx`, so
`I_s(u, g) = \int_\Omega g(x, u(x)) u(x)\,dx + \lambda \int_\Omega |g(x, S(x))|\,dx`. -/
theorem nonlocalCost_eq_compliance_of_zero_des
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {s a₁ a₂ μ r q ω₀ c₀ lam : ℝ} {δ C : ℝ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hp : (u, g) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C) :
    nonlocalCost (fun _ ↦ 0) lam S u g =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), g x (u.val x) * u.val x) +
        lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x (S x)| := by
  have heq0 : nonlocalEnergyFrechet g u u = 0 := hp.2 u
  rw [nonlocalEnergyFrechet_def, sub_eq_zero, real_inner_self_eq_norm_sq,
    norm_xZeroSpace_eq_xSeminorm] at heq0
  rw [nonlocalCost_def]
  simp only [sub_zero, heq0]

/-- **Remark 4.4 (local compliance reformulation)**: when
`u_des = 0`, for any admissible local state–control pair `(u, g) ∈ \mathcal{A}^{loc}`, the weak
state equation `(J^{loc}_g)'(u)(u) = 0` yields
`I_{loc}(u, g) = \int_\Omega g(x, u(x)) u(x)\,dx + \lambda \int_\Omega |g(x, S(x))|\,dx`. -/
theorem localCost_eq_compliance_of_zero_des
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω₀ c₀ lam : ℝ} {δ C : ℝ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : H1ZeroSpace Ω} {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hp : (u, g) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C) :
    localCost (0 : H1Space Ω) lam S u g =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        g x (TauCeti.W1p.value (u : H1Space Ω) x) * TauCeti.W1p.value (u : H1Space Ω) x) +
        lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), |g x (S x)| := by
  have heq0 : localEnergyFrechet g u u = 0 := hp.2 u
  rw [localEnergyFrechet_def, sub_eq_zero, real_inner_self_eq_norm_sq] at heq0
  rw [localCost_def]
  simp only [sub_zero, heq0]

/-- **Remark 4.4 (zero-penalty degeneracy)**: when `u_des = 0` and
`lam = 0`, any trivial state–control pair `(0, g) ∈ \mathcal{A}` attains the global minimum cost
`0`, explaining why `lam > 0` is required for nontrivial compliance minimization. -/
theorem compliance_zero_penalty_min_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {s a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsAdmissibleControlRepaired Ω s a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ((0 : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K), g) ∈
        NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C ∧
      nonlocalCost (fun _ ↦ 0) 0 S (0 : XZeroSpace (Ω : Set _) K) g = 0 ∧
      ∀ p ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C,
        nonlocalCost (fun _ ↦ 0) 0 S (0 : XZeroSpace (Ω : Set _) K) g ≤
          nonlocalCost (fun _ ↦ 0) 0 S p.1 p.2 := by
  refine ⟨zero_mem_nonlocalAdmissiblePairs hg, ?_, fun p _ ↦ ?_⟩
  · rw [nonlocalCost_def, zero_mul, add_zero]
    have hnorm0 : xSeminorm K (Ω : Set _) ((0 : XZeroSpace (Ω : Set _) K).val : _ → ℝ) = 0 := by
      rw [← norm_xZeroSpace_eq_xSeminorm, norm_zero]
    have hfun : (fun x ↦ (0 : XZeroSpace (Ω : Set _) K).val x - (0 : ℝ)) =
        ((0 : XZeroSpace (Ω : Set _) K).val : _ → ℝ) := by ext x; simp
    rw [hfun, hnorm0]; norm_num
  · rw [nonlocalCost_def, zero_mul, add_zero, nonlocalCost_def, zero_mul, add_zero]
    have hnorm0 : xSeminorm K (Ω : Set _) ((0 : XZeroSpace (Ω : Set _) K).val : _ → ℝ) = 0 := by
      rw [← norm_xZeroSpace_eq_xSeminorm, norm_zero]
    have hfun : (fun x ↦ (0 : XZeroSpace (Ω : Set _) K).val x - (0 : ℝ)) =
        ((0 : XZeroSpace (Ω : Set _) K).val : _ → ℝ) := by ext x; simp
    rw [hfun, hnorm0]; norm_num; exact sq_nonneg _

/-- **Remark 4.4 (local zero-penalty degeneracy)**: when `u_des = 0`
and `lam = 0`, any trivial state–control pair `(0, g) ∈ \mathcal{A}^{loc}` attains the global
minimum cost `0`, explaining why `lam > 0` is required for nontrivial local compliance. -/
theorem local_compliance_zero_penalty_min_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hg : IsLocalAdmissibleControlRepaired Ω a₁ a₂ μ r q ω₀ c₀ δ C g) :
    ((0 : H1ZeroSpace Ω), g) ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C ∧
      localCost (0 : H1Space Ω) 0 S (0 : H1ZeroSpace Ω) g = 0 ∧
      ∀ p ∈ LocalAdmissiblePairs Ω a₁ a₂ μ r q ω₀ c₀ δ C,
        localCost (0 : H1Space Ω) 0 S (0 : H1ZeroSpace Ω) g ≤
          localCost (0 : H1Space Ω) 0 S p.1 p.2 := by
  have hgrad0 : TauCeti.W1p.gradient (((0 : H1ZeroSpace Ω) : H1Space Ω) - 0) = 0 := by
    have hcoe0 : ((0 : H1ZeroSpace Ω) : H1Space Ω) = 0 := rfl
    have hlin : W1p.gradientL (mu := volume) (Omega := Ω) (p := 2) (0 : H1Space Ω) = 0 := map_zero _
    rw [hcoe0, sub_zero]
    simpa only [W1p.gradientL_apply] using hlin
  have hcost0 : localCost (0 : H1Space Ω) 0 S (0 : H1ZeroSpace Ω) g = 0 := by
    rw [localCost_def, zero_mul, add_zero, hgrad0, norm_zero]; norm_num
  refine ⟨zero_mem_localAdmissiblePairs hg, hcost0, fun p _ ↦ ?_⟩
  rw [hcost0, localCost_def]
  exact add_nonneg (sq_nonneg _) (mul_nonneg le_rfl (integral_nonneg fun _ ↦ abs_nonneg _))

/-- **Remark 4.4**: condition `A4` precludes the identically zero
control `g ≡ 0` from belonging to `Z_{ad}` on any nonempty open set `Ω`. -/
theorem zero_not_isAdmissibleControl {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {s a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} :
    ¬ IsAdmissibleControl Ω s a₁ a₂ μ r q C (fun _ _ ↦ 0) := by
  rintro ⟨_, _, ω, hω, har⟩
  obtain ⟨x, hx⟩ := hΩ_ne
  have hlt := (har x hx ω (le_abs_self ω)).1
  simp [antiderivG_def] at hlt

/-- **Remark 4.4**: condition `A4` precludes the identically zero
control `g ≡ 0` from belonging to `Z^{loc}_{ad}` on any nonempty open set `Ω`. -/
theorem zero_not_isLocalAdmissibleControl {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    {a₁ a₂ μ r q : ℝ} {C : ℝ → ℝ} :
    ¬ IsLocalAdmissibleControl Ω a₁ a₂ μ r q C (fun _ _ ↦ 0) := by
  rintro ⟨_, _, ω, hω, har⟩
  obtain ⟨x, hx⟩ := hΩ_ne
  have hlt := (har x hx ω (le_abs_self ω)).1
  simp [antiderivG_def] at hlt

/-- Lower-order perturbed nonlocal energy
`J^{K, η}_g(u) := J^K_g(u) - (η / 2) ∫_Ω u(x)^2 dx`. -/
@[expose] def perturbedNonlocalEnergy {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (eta : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) : ℝ :=
  nonlocalEnergy g u - (eta / 2) * ∫ x in Ω, u.val x ^ 2

/-- Unfolding lemma for `perturbedNonlocalEnergy`. -/
theorem perturbedNonlocalEnergy_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (eta : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u : XZeroSpace Ω K) :
    perturbedNonlocalEnergy eta g u =
      nonlocalEnergy g u - (eta / 2) * ∫ x in Ω, u.val x ^ 2 := rfl

/-- Fréchet derivative of the lower-order perturbed nonlocal energy
`(J^{K, η}_g)'(u)(v) := (J^K_g)'(u)(v) - η ∫_Ω u(x) v(x) dx`. -/
@[expose] def perturbedNonlocalEnergyFrechet {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (eta : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : XZeroSpace Ω K) : ℝ :=
  nonlocalEnergyFrechet g u v - eta * ∫ x in Ω, u.val x * v.val x

/-- Unfolding lemma for `perturbedNonlocalEnergyFrechet`. -/
theorem perturbedNonlocalEnergyFrechet_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (eta : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : XZeroSpace Ω K) :
    perturbedNonlocalEnergyFrechet eta g u v =
      nonlocalEnergyFrechet g u v - eta * ∫ x in Ω, u.val x * v.val x := rfl

/-- **Remark 4.5**: decomposition of the lower-order perturbed
energy and its Fréchet derivative into the unperturbed nonlocal functional plus the `L^2(Ω)`
mass term. -/
theorem perturbedNonlocalEnergy_and_frechet_eq {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    [Fact (0 < n ∧ MeasurableSet Ω ∧ IsBounded Ω ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    (eta : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (u v : XZeroSpace Ω K) :
    perturbedNonlocalEnergy eta g u =
        (1 / 2 : ℝ) * ‖u‖ ^ 2 - (∫ x in Ω, antiderivG g x (u.val x)) -
          (eta / 2) * ∫ x in Ω, u.val x ^ 2 ∧
      perturbedNonlocalEnergyFrechet eta g u v =
        inner ℝ u v - (∫ x in Ω, g x (u.val x) * v.val x) -
          eta * ∫ x in Ω, u.val x * v.val x := by
  rw [perturbedNonlocalEnergy, nonlocalEnergy_def, perturbedNonlocalEnergyFrechet,
    nonlocalEnergyFrechet_def]
  exact ⟨rfl, rfl⟩

/-- `L^2`-only tracking cost functional
`I_{L^2}(u, g) := (1 / 2) ‖u - u_des‖_{L^2(Ω)}^2 + ∫_Ω |g(x, S(x))| dx`. -/
@[expose] def nonlocalL2TrackingCost {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (eLpNorm (fun x ↦ u.val x - u_des x) 2 (volume.restrict Ω)).toReal ^ 2 +
    ∫ x in Ω, |g x (S x)|

/-- Unfolding lemma for `nonlocalL2TrackingCost`. -/
theorem nonlocalL2TrackingCost_def {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {K : EuclideanSpace ℝ (Fin n) → ℝ}
    (u_des : EuclideanSpace ℝ (Fin n) → ℝ) (S : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : XZeroSpace Ω K) (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    nonlocalL2TrackingCost u_des S u g =
      (1 / 2 : ℝ) * (eLpNorm (fun x ↦ u.val x - u_des x) 2 (volume.restrict Ω)).toReal ^ 2 +
        ∫ x in Ω, |g x (S x)| := rfl

/-- **Remark 4.6**: uniform superquadratic scaling `[u]^2_{X(\Omega)} ≤ C_1 [u]_{X(\Omega)} +
C_2 [u]^q_{X(\Omega)}` (`q > 2`) across all weak solutions `(u, g) ∈ \mathcal{A}`, showing why an
`L^2`-only tracking cost fails to bound `[u]_{X(\Omega)}` a priori. -/
theorem nonlocal_state_superquadratic_scaling
    (hn : 2 < n) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {K : EuclideanSpace ℝ (Fin n) → ℝ} (hK : IsAdmissibleKernel n s K)
    [Fact (0 < n ∧ MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
      ∃ s : ℝ, 0 < s ∧ IsAdmissibleKernel n s K)]
    {a₁ a₂ μ r q ω₀ c₀ : ℝ} {δ C : ℝ → ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hq : 2 < q) (hqs : q < sobolevCritFrac n s) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (u : XZeroSpace (Ω : Set (EuclideanSpace ℝ (Fin n))) K)
        (g : EuclideanSpace ℝ (Fin n) → ℝ → ℝ),
        (u, g) ∈ NonlocalAdmissiblePairs Ω K s a₁ a₂ μ r q ω₀ c₀ δ C →
        xSeminorm K (Ω : Set (EuclideanSpace ℝ (Fin n))) (u.val : _ → ℝ) ^ 2 ≤
          C₁ * xSeminorm K (Ω : Set (EuclideanSpace ℝ (Fin n))) (u.val : _ → ℝ) +
            C₂ * xSeminorm K (Ω : Set (EuclideanSpace ℝ (Fin n))) (u.val : _ → ℝ) ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1_pos : 0 < q - 1 := by linarith
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  let ι := xZeroToLpCLM hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩
  let μ_Ω := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hfin : IsFiniteMeasure μ_Ω :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  let C₁ : ℝ :=
    a₁ * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * (‖ι‖ + 1) + 1
  let C₂ : ℝ := a₂ * (‖ι‖ + 1) ^ q + 1
  refine ⟨C₁, C₂, by positivity, by positivity, fun u g hp ↦ ?_⟩
  have hcore : IsControlCore Ω a₁ a₂ μ r q C g := hp.1.2.2.2.1
  have hgrowth : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ t : ℝ,
      |g x t| ≤ a₁ + a₂ * |t| ^ (q - 1) := hcore.2.2.2.2.2.2.2.2.1
  have h_eq : ‖u‖ ^ 2 = ∫ x in (Ω : Set _), g x (u.val x) * u.val x := by
    have h0 := hp.2 u
    rw [nonlocalEnergyFrechet_def, sub_eq_zero, real_inner_self_eq_norm_sq] at h0
    exact h0
  have hιu_ae : (ι u : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[μ_Ω] (u.val : _ → ℝ) :=
    xZeroToLpCLM_apply_ae hn hs0 hs1 hΩ hK ⟨by linarith, hqs⟩ u
  have hint_q : Integrable (fun x ↦ |u.val x| ^ q) μ_Ω := by
    have he := (Lp.memLp (ι u)).eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hq0.le] at he
    have hlt : ∫⁻ x, ‖|u.val x| ^ q‖ₑ ∂μ_Ω < ⊤ := by
      have hcongr : (fun x ↦ ‖|u.val x| ^ q‖ₑ) =ᵐ[μ_Ω] fun x ↦ ‖(ι u) x‖ₑ ^ q := by
        filter_upwards [hιu_ae] with x hx
        rw [← hx, Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      rw [lintegral_congr_ae hcongr]
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at he; exact lt_irrefl ⊤ he
    exact ⟨(((Real.continuous_rpow_const hq0.le).comp
      continuous_abs).measurable.comp_aemeasurable
      ((Lp.aestronglyMeasurable u.val).restrict.aemeasurable)).aestronglyMeasurable, hlt⟩
  have hq_norm_le : (∫ x in (Ω : Set _), |u.val x| ^ q) ≤ (‖ι‖ * ‖u‖) ^ q := by
    have hnorm_eq : (∫ x in (Ω : Set _), |u.val x| ^ q) = ‖ι u‖ ^ q := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint_q.1,
        Lp.norm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable _),
        ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
        one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hιu_ae] with x hx
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le,
        ← Real.eNorm_eq_ofReal_abs, hx]
    rw [hnorm_eq]
    exact Real.rpow_le_rpow (norm_nonneg _) (ι.le_opNorm u) hq0.le
  have hint_1 : Integrable (fun x ↦ |u.val x|) μ_Ω := by
    simpa only [Real.norm_eq_abs] using
      (((Lp.memLp u.val).restrict (s := (Ω : Set (EuclideanSpace ℝ (Fin n))))).integrable
        one_le_two).norm
  have h1_norm_le : (∫ x in (Ω : Set _), |u.val x|) ≤
      (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * (‖ι‖ * ‖u‖) := by
    have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.one_le_ofReal.mpr (by linarith : 1 ≤ q))
      ((Lp.aestronglyMeasurable u.val).restrict (s := (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    simp only [ENNReal.toReal_one, one_div_one, ENNReal.toReal_ofReal hq0.le,
      Measure.restrict_apply_univ] at hhold
    have h1_eq : (∫ x in (Ω : Set _), |u.val x|) = (eLpNorm u.val 1 μ_Ω).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hint_1.1,
        eLpNorm_one_eq_lintegral_eNorm ((Lp.aestronglyMeasurable u.val).restrict)]
      simp only [Real.eNorm_eq_ofReal_abs]; rfl
    rw [h1_eq]
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top (ι u))
        (ENNReal.rpow_ne_top_of_nonneg
          (sub_nonneg.mpr ((div_le_one (a := (1 : ℝ)) hq0).mpr (by linarith)))
          hbdd.measure_lt_top.ne))
      (hhold.trans_eq (by rw [eLpNorm_congr_ae hιu_ae]))
    rw [ENNReal.toReal_mul, ← Lp.norm_def, ← ENNReal.toReal_rpow] at hto
    calc (eLpNorm u.val 1 μ_Ω).toReal
        ≤ ‖ι u‖ * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) := hto
      _ = (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * ‖ι u‖ := mul_comm _ _
      _ ≤ (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * (‖ι‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ι.le_opNorm u) (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  rw [← norm_xZeroSpace_eq_xSeminorm, h_eq]
  have hint_g : Integrable (fun x ↦ g x (u.val x) * u.val x) μ_Ω := by
    classical
    have hcar := isCaratheodoryNemytskii_extendZero hcore
    have haesm := (MeasureTheory.PDE.aestronglyMeasurable_comp_of_caratheodory
      (ae_restrict_mem Ω.isOpen.measurableSet) hcar.measurable_left hcar.continuous_right
      ((Lp.aestronglyMeasurable u.val).restrict)).mul (Lp.aestronglyMeasurable u.val).restrict
    refine ((hint_1.const_mul a₁).add (hint_q.const_mul a₂)).mono'
      (haesm.congr (by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact congrArg (· * u.val x) (ite_eq_left_iff.mpr fun hnx ↦ False.elim (hnx hx)))) ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hgr := hgrowth x hx (u.val x)
    have hpow : |u.val x| ^ (q - 1) * |u.val x| = |u.val x| ^ q := by
      by_cases hx0 : u.val x = 0
      · simp [hx0, Real.zero_rpow hq1_pos.ne', Real.zero_rpow hq0.ne']
      · rw [← Real.rpow_add_one (abs_pos.mpr hx0).ne', sub_add_cancel]
    calc |g x (u.val x)| * |u.val x| ≤ (a₁ + a₂ * |u.val x| ^ (q - 1)) * |u.val x| :=
          mul_le_mul_of_nonneg_right hgr (abs_nonneg _)
      _ = a₁ * |u.val x| + a₂ * |u.val x| ^ q := by rw [add_mul, mul_assoc, hpow]
  have hint_le : ∫ x in (Ω : Set _), g x (u.val x) * u.val x ≤
      a₁ * (∫ x in (Ω : Set _), |u.val x|) + a₂ * ∫ x in (Ω : Set _), |u.val x| ^ q := by
    calc ∫ x in (Ω : Set _), g x (u.val x) * u.val x
        ≤ ∫ x in (Ω : Set _), (a₁ * |u.val x| + a₂ * |u.val x| ^ q) := by
          refine integral_mono_ae hint_g ((hint_1.const_mul a₁).add (hint_q.const_mul a₂)) ?_
          filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
          have hgr := hgrowth x hx (u.val x)
          have hpow : |u.val x| ^ (q - 1) * |u.val x| = |u.val x| ^ q := by
            by_cases hx0 : u.val x = 0
            · simp [hx0, Real.zero_rpow hq1_pos.ne', Real.zero_rpow hq0.ne']
            · rw [← Real.rpow_add_one (abs_pos.mpr hx0).ne', sub_add_cancel]
          calc g x (u.val x) * u.val x ≤ |g x (u.val x) * u.val x| := le_abs_self _
            _ = |g x (u.val x)| * |u.val x| := abs_mul _ _
            _ ≤ (a₁ + a₂ * |u.val x| ^ (q - 1)) * |u.val x| :=
                mul_le_mul_of_nonneg_right hgr (abs_nonneg _)
            _ = a₁ * |u.val x| + a₂ * |u.val x| ^ q := by rw [add_mul, mul_assoc, hpow]
      _ = a₁ * (∫ x in (Ω : Set _), |u.val x|) + a₂ * ∫ x in (Ω : Set _), |u.val x| ^ q := by
          dsimp only [μ_Ω] at hint_1 hint_q
          rw [integral_add (hint_1.const_mul a₁) (hint_q.const_mul a₂),
            integral_const_mul, integral_const_mul]
  have hterm1 : a₁ * (∫ x in (Ω : Set _), |u.val x|) ≤ C₁ * ‖u‖ := by
    have hvol_nn : 0 ≤ (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) :=
      Real.rpow_nonneg ENNReal.toReal_nonneg _
    have hmul1 : a₁ * (∫ x in (Ω : Set _), |u.val x|) ≤
        (a₁ * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * ‖ι‖) * ‖u‖ := by
      have := mul_le_mul_of_nonneg_left h1_norm_le ha₁.le
      linarith
    have hmul2 :
        (a₁ * (volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) ^ (1 - 1 / q) * ‖ι‖) * ‖u‖ ≤
          C₁ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₁]; nlinarith [norm_nonneg ι]) (norm_nonneg u)
    exact hmul1.trans hmul2
  have hterm2 : a₂ * ∫ x in (Ω : Set _), |u.val x| ^ q ≤ C₂ * ‖u‖ ^ q := by
    have hpow_le : (‖ι‖ * ‖u‖) ^ q ≤ (‖ι‖ + 1) ^ q * ‖u‖ ^ q := by
      rw [Real.mul_rpow (norm_nonneg ι) (norm_nonneg u)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg ι) (by linarith) hq0.le)
        (Real.rpow_nonneg (norm_nonneg u) q)
    have hmul1 : a₂ * ∫ x in (Ω : Set _), |u.val x| ^ q ≤
        (a₂ * (‖ι‖ + 1) ^ q) * ‖u‖ ^ q := by
      have := mul_le_mul_of_nonneg_left (hq_norm_le.trans hpow_le) ha₂.le
      linarith
    have hmul2 : (a₂ * (‖ι‖ + 1) ^ q) * ‖u‖ ^ q ≤ C₂ * ‖u‖ ^ q :=
      mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith)
        (Real.rpow_nonneg (norm_nonneg u) q)
    exact hmul1.trans hmul2
  linarith

end DiscussionRemarks

end Papers.arxiv_2408_09586

end
