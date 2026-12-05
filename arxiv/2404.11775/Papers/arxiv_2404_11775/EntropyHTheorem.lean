module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2404_11775.ConservationLaws
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient
/-!
# Entropy Dissipation, Cross-Term Identities, and Multi-Species H-Theorem
Single-species Fisher dissipation, generic Maxwellian Laplacian identity (with sign fix), pairwise
cross-term dissipation, parameter constraints, multi-species H-theorem, and concrete witnesses.
## Main declarations
* `integral_log_maxwellian_mul_linearFokkerPlanckOp`,
  `integral_log_mul_linearFokkerPlanckOp_eq_neg_fisher`,
  `integral_log_mul_linearFokkerPlanckOp_le_zero`,
  `integral_log_mul_linearFokkerPlanckOp_eq_zero_iff`,
  `integral_log_mul_intraCollisionOp_le_zero`, `integral_log_mul_intraCollisionOp_eq_zero_iff`,
  `integral_log_mul_linearFokkerPlanckOp_eq_laplacian`,
  `counterexample_lemma_genericMaxwellianIdentity_sign`,
  `integral_log_mul_linearFokkerPlanckOp_sub`, `integral_log_mul_pairwiseCollisionOp_eq`,
  `pairwise_entropy_dissipation_eq`, `pairwise_entropy_dissipation_le_zero`,
  `pairwise_entropy_dissipation_eq_zero_iff`, `deltaParam_eq_sum_gamma`,
  `gamma_lt_zero_of_one_lt_alpha`, `hasDerivWithinAt_totalEntropy`,
  `derivWithin_totalEntropy_le_zero`, `derivWithin_totalEntropy_eq_zero_iff`.
## Source correspondence & errata
* `main.tex` (`arXiv:2404.11775v1`), Section 4.
* Errata: (1) generic Maxwellian identity negates the Laplacian (`-∫ f Δ(log f - log M)` vs
  `+∫ f Δ(log f - log M)`); (2) H-theorem iff needs `0 < λ_{i,i}` (for `N = 1`) and strict
  off-diagonal `0 < λ_{i,j}`, `α_{i,j} < 1`, `β_{i,j} < 1` (`EntropyWitnesses`).
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775
open EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Real
open scoped ContDiff Gradient RealInnerProductSpace
/-! ### 1. Single-Species Entropy Dissipation and Fisher Information -/
section SingleSpeciesEntropy
variable {d : ℕ}
private lemma contDiff_log_pos {g : Vel d → ℝ} {k : WithTop ℕ∞} (hg : ContDiff ℝ k g)
    (hpos : ∀ v, 0 < g v) : ContDiff ℝ k (fun v ↦ Real.log (g v)) :=
  contDiff_iff_contDiffAt.mpr fun v ↦ (contDiffAt_log.mpr (hpos v).ne').comp v hg.contDiffAt
private lemma contDiff_log_maxwellian {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    ContDiff ℝ 2 (fun v ↦ Real.log (maxwellian n u θ v)) :=
  contDiff_log_pos ((maxwellian_contDiff u).of_le (by simp : (2 : ℕ∞) ≤ ∞)) (maxwellian_pos hn hθ u)
private lemma differentiable_div_maxwellian {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    Differentiable ℝ (fun w ↦ f w / maxwellian n u θ w) := fun w ↦ by
  simp_rw [div_eq_mul_inv]; exact (hf.contDiff.differentiable (by simp) w).mul
    (((maxwellian_contDiff u).differentiable (by simp) w).inv (maxwellian_pos hn hθ u w).ne')
private lemma fpFlux_eq_grad_add {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ}
    (hn : 0 < n) (hθ : 0 < θ) (u w : Vel d) : maxwellian n u θ w •
    ∇ (fun z ↦ f z / maxwellian n u θ z) w = ∇ f w + θ⁻¹ • (f w • (w - u)) := by
  rw [maxwellian_smul_gradient_div_eq ((maxwellian_contDiff u).differentiable (by simp) w)
    (hf.contDiff.differentiable (by simp) w) (maxwellian_pos hn hθ u w),
    gradient_log_maxwellian hn hθ u w, neg_smul, smul_neg, sub_neg_eq_add, smul_comm]
private lemma differentiable_fpFlux {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ}
    (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) : Differentiable ℝ (fun w ↦ maxwellian n u θ w •
    ∇ (fun z ↦ f z / maxwellian n u θ z) w) := (funext (fpFlux_eq_grad_add hf hn hθ u)) ▸
  ((hf.contDiff.gradient_right (m := 1) (by simp)).differentiable one_ne_zero).fun_add
    (((hf.contDiff.differentiable (by simp)).fun_smul (differentiable_fun_id.fun_sub
      (differentiable_const u))).const_smul θ⁻¹)
private lemma integral_log_div_mul_linearFokkerPlanckOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    ∫ v, Real.log (f v / maxwellian n u θ v) * linearFokkerPlanckOp (maxwellian n u θ) f v =
      -∫ v, (maxwellian n u θ v ^ 2 / f v) * ‖∇ (fun z ↦ f z / maxwellian n u θ z) v‖ ^ 2 := by
  simp_rw [linearFokkerPlanckOp_def]; rw [integral_mul_vecDivergence_eq_neg (fun w ↦
    (differentiable_div_maxwellian hf hn hθ u w).log (div_pos (hf.pos w) (maxwellian_pos hn hθ u
      w)).ne') (differentiable_fpFlux hf hn hθ u) (hf.hasZeroBoundaryFlux_log_div_fpFlux hn hθ u)
    (hf.integrable_log_div_linearFokkerPlanckOp hn hθ u)]
  refine congrArg Neg.neg (integral_congr_ae (ae_of_all _ fun w ↦ ?_))
  have hM := maxwellian_pos hn hθ u w; have hfw := hf.pos w
  have hg : ∇ (fun z ↦ log (f z / maxwellian n u θ z)) w = (f w / maxwellian n u θ w)⁻¹ •
      ∇ (fun z ↦ f z / maxwellian n u θ z) w := (HasDerivAt.comp_hasGradientAt (g := fun z ↦
    f z / maxwellian n u θ z) (hasDerivAt_log (div_pos hfw hM).ne') (differentiable_div_maxwellian
    hf hn hθ u w).hasGradientAt).gradient
  dsimp only; rw [hg, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hfw.ne', hM.ne']
private lemma integrable_log_mul_vecDivergence_gradient {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) :
    Integrable (fun v ↦ Real.log (f v) * vecDivergence (∇ f) v) := by
  obtain ⟨C₁, _, a, ha, hexp⟩ := hf.exp_decay; obtain ⟨C₂, _, p, hlog⟩ := hf.log_poly_growth
  have hf2 : ContDiff ℝ 2 f := hf.contDiff.of_le (by simp)
  have hc : Continuous (vecDivergence (∇ f)) := (show vecDivergence (∇ f) = Δ f from funext
    fun _ ↦ vecDivergence_gradient_eq_laplacian hf2.contDiffAt) ▸ hf2.continuous_laplacian
  refine ((integrable_pow_mul_exp_neg_norm (d := d) ha p).const_mul (C₂ * ((d : ℝ) * C₁))).mono'
    ((contDiff_log_pos hf2 hf.pos).continuous.mul hc).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hdiv : |vecDivergence (∇ f) v| ≤ (d : ℝ) * C₁ * exp (-a * ‖v‖) := by
    rw [vecDivergence_eq_sum, ← Real.norm_eq_abs]; refine (norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul Finset.univ _ (C₁ * exp (-a * ‖v‖)) fun k _ ↦ ?_).trans_eq
        (by simp [mul_assoc]))
    exact ((norm_inner_le_norm (single k (1 : ℝ)) _).trans (by
      simpa using (fderiv ℝ (∇ f) v).le_opNorm (single k 1))).trans (hexp v).2.2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (mul_le_mul (hlog v).1 hdiv (abs_nonneg _) (by positivity)).trans_eq (by ring)
private lemma integrable_log_mul_pairwiseCollisionOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (lam θ : ℝ) (u : Vel d) :
    Integrable (fun v ↦ Real.log (f v) * pairwiseCollisionOp lam θ u f v) := by
  by_cases hθ0 : θ = 0; · subst hθ0; simp [pairwiseCollisionOp_def]
  have h1 : Differentiable ℝ (fun w ↦ f w • (w - u)) := (hf.contDiff.differentiable
    (by simp)).fun_smul (differentiable_fun_id.fun_sub (differentiable_const u))
  have h2 : Differentiable ℝ (∇ f) :=
    (hf.contDiff.gradient_right (m := 1) (by simp)).differentiable one_ne_zero
  rw [show (fun v ↦ log (f v) * pairwiseCollisionOp lam θ u f v) = fun v ↦ lam * (log (f v) *
      linearFokkerPlanckOp (maxwellian 1 u 1) f v) + (lam * (θ - 1)) * (log (f v) *
      vecDivergence (∇ f) v) from funext fun v ↦ by
    have hL : linearFokkerPlanckOp (maxwellian 1 u 1) f v = vecDivergence (∇ f) v +
        vecDivergence (fun w ↦ f w • (w - u)) v := by
      rw [linearFokkerPlanckOp_def, show (fun w ↦ maxwellian 1 u 1 w • ∇ (fun z ↦ f z /
        maxwellian 1 u 1 z) w) = fun w ↦ ∇ f w + f w • (w - u) from funext fun w ↦ by
        rw [fpFlux_eq_grad_add hf one_pos one_pos u w, inv_one, one_smul],
        vecDivergence_add (h2 v) (h1 v)]
    have hC : pairwiseCollisionOp lam θ u f v = lam * vecDivergence (fun w ↦ f w • (w - u)) v +
        lam * θ * vecDivergence (∇ f) v := by
      rw [pairwiseCollisionOp_def, show (fun w ↦ (f w / θ) • (w - u) + ∇ f w) = fun w ↦ θ⁻¹ •
        (f w • (w - u)) + ∇ f w from funext fun w ↦ by rw [div_eq_inv_mul, mul_smul],
        vecDivergence_add (show DifferentiableAt ℝ (fun w ↦ θ⁻¹ • (f w • (w - u))) v from
        (h1 v).const_smul θ⁻¹) (h2 v), vecDivergence_const_smul]; field_simp [hθ0]
    rw [hL, hC]; ring]
  exact ((hf.integrable_log_linearFokkerPlanckOp one_pos one_pos u).const_mul lam).add
    ((integrable_log_mul_vecDivergence_gradient hf).const_mul (lam * (θ - 1)))
private lemma integral_log_mul_pairwiseCollisionOp_eq_mul_fp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (lam : ℝ)
    (u : Vel d) : ∫ v, Real.log (f v) * pairwiseCollisionOp lam θ u f v = lam * θ * ∫ v,
      Real.log (f v) * linearFokkerPlanckOp (maxwellian n u θ) f v := by
  simp_rw [pairwiseCollisionOp_eq_linearFokkerPlanckOp hn hθ lam u (hf.contDiff.of_le (by simp)),
    mul_left_comm (Real.log _), integral_const_mul]
/-- Vanishing of $\int \log(M)\,\mathcal{L}(f, M)\,d\mathbf{v}$ for the local Maxwellian. -/
theorem integral_log_maxwellian_mul_linearFokkerPlanckOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    let n := numberDensity f; let u := bulkVelocity m f; let θ := temperature d m f / m
    let M := maxwellian n u θ; ∫ v, Real.log (M v) * linearFokkerPlanckOp M f v = 0 := by
  intro n u θ M; have hn := hf.numberDensity_pos; have hθ := div_pos (hf.temperature_pos hd hm) hm
  let L := linearFokkerPlanckOp M f
  let c₀ : ℝ := log (n / (2 * π * θ) ^ ((d : ℝ) / 2)) - ‖u‖ ^ 2 / (2 * θ)
  have hlogM (v : Vel d) : log (M v) * L v = (c₀ * L v + θ⁻¹ * ⟪L v • v, u⟫) - (m * θ)⁻¹ *
      ((m * (‖v‖ ^ 2 / 2)) * L v) := by
    dsimp only [L, M, c₀]; rw [congrFun (maxwellian_def n u θ) v, Real.log_mul (by positivity)
      (exp_pos _).ne', Real.log_exp, norm_sub_sq_real, real_inner_smul_left]
    field_simp [hm.ne', hθ.ne']; ring
  have h0 : Integrable (fun v ↦ c₀ * L v) := by
    dsimp only [L, M, n, u, θ]; simp_rw [linearFokkerPlanckOp_def]
    exact (hf.hasZeroBoundaryFlux_fpFlux hn hθ u).integrable_div.const_mul c₀
  have h1 : Integrable (fun v ↦ θ⁻¹ * ⟪L v • v, u⟫) :=
    ((hf.integrable_linearFokkerPlanckOp_smul_id hn hθ u).inner_const u).const_mul θ⁻¹
  have h01 : Integrable (fun v ↦ c₀ * L v + θ⁻¹ * ⟪L v • v, u⟫) := h0.add h1
  have h2 : Integrable (fun v ↦ (m * θ)⁻¹ * ((m * (‖v‖ ^ 2 / 2)) * L v)) :=
    ((hf.integrable_norm_sq_linearFokkerPlanckOp hn hθ u).const_mul ((m * θ)⁻¹ * (m / 2))).congr
      (ae_of_all _ fun v ↦ by dsimp only; ring)
  have hi1 : ∫ v, θ⁻¹ * ⟪L v • v, u⟫ = 0 := by
    have hmv := integral_linearFokkerPlanckOp_smul_id hf hn hθ hm.ne' u; dsimp only [u] at hmv
    simp_rw [mul_smul, integral_smul, sub_self, smul_zero, smul_eq_zero] at hmv
    rw [integral_const_mul, show (fun v ↦ ⟪L v • v, u⟫) = fun v ↦ ⟪u, L v • v⟫ from funext fun _ ↦
      real_inner_comm _ _, integral_inner (hf.integrable_linearFokkerPlanckOp_smul_id hn hθ u) u,
      hmv.resolve_left hm.ne', inner_zero_right, mul_zero]
  change ∫ v, log (M v) * L v = 0; rw [funext hlogM, integral_sub h01 h2, integral_add h0 h1,
    integral_const_mul, integral_linearFokkerPlanckOp_eq_zero hf hn hθ u, mul_zero, hi1,
    integral_const_mul, integral_norm_sq_mul_linearFokkerPlanckOp hf hd.ne' hn hθ hm.ne' u]
  simp [u, θ]
/-- Equality between logarithmic Fokker-Planck dissipation and negative Fisher information. -/
theorem integral_log_mul_linearFokkerPlanckOp_eq_neg_fisher {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    let n := numberDensity f; let u := bulkVelocity m f; let θ := temperature d m f / m
    let M := maxwellian n u θ; ∫ v, Real.log (f v) * linearFokkerPlanckOp M f v =
      -∫ v, (M v ^ 2 / f v) * ‖∇ (fun z ↦ f z / M z) v‖ ^ 2 := by
  intro n u θ M; have hn := hf.numberDensity_pos; have hθ := div_pos (hf.temperature_pos hd hm) hm
  let L := linearFokkerPlanckOp M f; have hsp (v : Vel d) : log (f v / M v) * L v =
      log (f v) * L v - log (M v) * L v := by
    rw [Real.log_div (hf.pos v).ne' (maxwellian_pos hn hθ u v).ne', sub_mul]
  have hif := hf.integrable_log_linearFokkerPlanckOp hn hθ u
  have hiM : Integrable (fun v ↦ log (M v) * L v) := (hif.sub
    (hf.integrable_log_div_linearFokkerPlanckOp hn hθ u)).congr (ae_of_all _ fun v ↦ by
      simp only [Pi.sub_apply]; rw [hsp v]; ring)
  have heq := integral_log_div_mul_linearFokkerPlanckOp hf hn hθ u; rwa [integral_congr_ae
    (ae_of_all volume hsp), integral_sub hif hiM,
    integral_log_maxwellian_mul_linearFokkerPlanckOp hf hd hm, sub_zero] at heq
/-- Non-positivity of logarithmic Fokker-Planck dissipation against the local Maxwellian. -/
theorem integral_log_mul_linearFokkerPlanckOp_le_zero {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    let M := maxwellian (numberDensity f) (bulkVelocity m f) (temperature d m f / m)
    ∫ v, Real.log (f v) * linearFokkerPlanckOp M f v ≤ 0 :=
  (integral_log_mul_linearFokkerPlanckOp_eq_neg_fisher hf hd hm).trans_le (neg_nonpos.mpr
    (integral_nonneg fun v ↦ mul_nonneg (div_nonneg (sq_nonneg _) (hf.pos v).le) (sq_nonneg _)))
/-- Vanishing logarithmic Fokker-Planck dissipation against the local Maxwellian iff $f = M$. -/
theorem integral_log_mul_linearFokkerPlanckOp_eq_zero_iff {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) :
    let M := maxwellian (numberDensity f) (bulkVelocity m f) (temperature d m f / m)
    ∫ v, Real.log (f v) * linearFokkerPlanckOp M f v = 0 ↔ f = M := by
  intro M; have hn := hf.numberDensity_pos; have hθ := div_pos (hf.temperature_pos hd hm) hm
  let u := bulkVelocity m f; refine ⟨fun h0 ↦ ?_, fun hfm ↦ ?_⟩
  · rw [integral_log_mul_linearFokkerPlanckOp_eq_neg_fisher hf hd hm, neg_eq_zero] at h0
    have hc : Continuous (fun v ↦ (M v ^ 2 / f v) * ‖∇ (fun z ↦ f z / M z) v‖ ^ 2) :=
      (((maxwellian_contDiff u).continuous.pow 2).div hf.contDiff.continuous fun z ↦
        (hf.pos z).ne').mul ((((hf.contDiff.of_le (by simp)).div ((maxwellian_contDiff u).of_le
        (by simp)) fun z ↦ (maxwellian_pos hn hθ u z).ne').continuous_gradient
        one_ne_zero).norm.pow 2)
    have hev := funext_iff.mp ((hc.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun v ↦ mul_nonneg (div_nonneg (sq_nonneg _)
        (hf.pos v).le) (sq_nonneg _)) (hf.integrable_fisherDissipation hn hθ u)).mp h0))
    have hfd0 (v : Vel d) : fderiv ℝ (fun z ↦ f z / M z) v = 0 := by
      have hp := div_pos (pow_pos (maxwellian_pos hn hθ u v) 2) (hf.pos v); rw [← toDual_gradient,
        show ∇ (fun z ↦ f z / M z) v = 0 by simpa [sq_eq_zero_iff] using
          (mul_eq_zero.mp (hev v)).resolve_left hp.ne', map_zero]
    have hfc (v : Vel d) : f v = (f 0 / M 0) * M v := (div_eq_iff (maxwellian_pos hn hθ u
      v).ne').mp (is_const_of_fderiv_eq_zero (differentiable_div_maxwellian hf hn hθ u) hfd0 v 0)
    have hint : ∫ v, f v = (f 0 / M 0) * ∫ v, M v :=
      (integral_congr_ae (ae_of_all volume hfc)).trans (integral_const_mul (f 0 / M 0) M)
    rw [← numberDensity_def, integral_maxwellian _ u hθ] at hint
    ext v; rw [hfc v, mul_right_cancel₀ hn.ne' (hint.symm.trans (one_mul _).symm), one_mul]
  · have hself : ∀ v, linearFokkerPlanckOp M M v = 0 :=
      linearFokkerPlanckOp_self_eq_zero fun w ↦ (maxwellian_pos hn hθ u w).ne'
    rw [congrArg (linearFokkerPlanckOp M) hfm]; simp_rw [hself, mul_zero, integral_zero]
/-- Non-positivity of the intra-species logarithmic entropy dissipation for `0 ≤ lam`. -/
theorem integral_log_mul_intraCollisionOp_le_zero {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) {lam : ℝ}
    (hlam : 0 ≤ lam) : let u := bulkVelocity m f; let θ := temperature d m f / m
    ∫ v, Real.log (f v) * pairwiseCollisionOp lam θ u f v ≤ 0 := by
  intro u θ; have hθ := div_pos (hf.temperature_pos hd hm) hm; rw
    [integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf hf.numberDensity_pos hθ lam _]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam hθ.le)
    (integral_log_mul_linearFokkerPlanckOp_le_zero hf hd hm)
/-- Intra-species entropy dissipation characterization for `0 < lam`, `0 < m`, `0 < d`. -/
theorem integral_log_mul_intraCollisionOp_eq_zero_iff {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) {lam : ℝ}
    (hlam : 0 < lam) : let n := numberDensity f; let u := bulkVelocity m f
    let θ := temperature d m f / m
    ∫ v, Real.log (f v) * pairwiseCollisionOp lam θ u f v = 0 ↔ f = maxwellian n u θ := by
  intro n u θ; have hθ := div_pos (hf.temperature_pos hd hm) hm; rw
    [integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf hf.numberDensity_pos hθ lam _, mul_eq_zero,
      or_iff_right (mul_pos hlam hθ).ne']; exact integral_log_mul_linearFokkerPlanckOp_eq_zero_iff
    hf hd hm
end SingleSpeciesEntropy
/-! ### 2. Generic Maxwellian Identity and Inter-Species Decomposition -/
section GenericAndMixed
variable {d : ℕ}
/-- Generic Maxwellian entropy identity $\int \log(f)\,\mathcal{L}(f, M) =
\int f\,\Delta(\log f - \log M)$. -/
theorem integral_log_mul_linearFokkerPlanckOp_eq_laplacian {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) :
    ∫ v, Real.log (f v) * linearFokkerPlanckOp (maxwellian n u θ) f v =
      ∫ v, f v * Δ (fun z ↦ Real.log (f z) - Real.log (maxwellian n u θ z)) v := by
  let M := maxwellian n u θ; have hM_cd : ContDiff ℝ ∞ M := maxwellian_contDiff u
  have hlogf_cd := contDiff_log_pos hf.contDiff hf.pos; have hlogf_d := hlogf_cd.differentiable
    (by simp); have hlogM_cd := contDiff_log_pos hM_cd (maxwellian_pos hn hθ u)
  have hinner_eq (v : Vel d) : ⟪∇ (fun z ↦ log (f z)) v, M v • ∇ (fun z ↦ f z / M z) v⟫ =
      ⟪∇ f v, ∇ (fun z ↦ log (f z) - log (M z)) v⟫ := by
    have hgf : f v • ∇ (fun z ↦ log (f z)) v = ∇ f v := by
      have hg : ∇ (fun z ↦ log (f z)) v = (f v)⁻¹ • ∇ f v := (HasDerivAt.comp_hasGradientAt
        (g := f) (hasDerivAt_log (hf.pos v).ne') (hf.contDiff.differentiable (by simp)
        v).hasGradientAt).gradient
      rw [hg, smul_smul, mul_inv_cancel₀ (hf.pos v).ne', one_smul]
    rw [maxwellian_smul_gradient_div_eq (hM_cd.differentiable (by simp) v)
      (hf.contDiff.differentiable (by simp) v) (maxwellian_pos hn hθ u v), show (fun z ↦ log (f z)
      - log (M z)) = (fun z ↦ log (f z)) - fun z ↦ log (M z) from rfl, TauCeti.gradient_sub
      (hlogf_d v) ((hlogM_cd.differentiable (by simp)) v), inner_sub_right, inner_sub_right,
      real_inner_smul_right, show f v * ⟪∇ (fun z ↦ log (f z)) v, ∇ (fun z ↦ log (M z)) v⟫ =
      ⟪∇ f v, ∇ (fun z ↦ log (M z)) v⟫ by rw [← hgf, real_inner_smul_left], real_inner_comm]
  have hdiv0 := integral_vecDivergence_eq_zero (hf.hasZeroBoundaryFlux_smul_grad_log_diff hn hθ u)
  have hdiv_split : vecDivergence (fun w ↦ f w • ∇ (fun z ↦ log (f z) - log (M z)) w) = fun v ↦
      f v * Δ (fun z ↦ log (f z) - log (M z)) v + ⟪∇ f v, ∇ (fun z ↦ log (f z) - log (M z)) v⟫ :=
    funext fun v ↦ by rw [vecDivergence_smul (hf.contDiff.differentiable (by simp) v)
      (((hlogf_cd.sub hlogM_cd).gradient_right (m := 1) (by simp)).differentiable one_ne_zero v),
      vecDivergence_gradient_eq_laplacian ((hlogf_cd.sub hlogM_cd).of_le
      (by simp : (2 : ℕ∞) ≤ ∞)).contDiffAt]
  rw [hdiv_split, integral_add (hf.integrable_mul_laplacian_log_diff hn hθ u)
    (hf.integrable_inner_grad_log_diff hn hθ u)] at hdiv0; simp_rw [linearFokkerPlanckOp_def]
  rw [integral_mul_vecDivergence_eq_neg hlogf_d (differentiable_fpFlux hf hn hθ u)
    (hf.hasZeroBoundaryFlux_log_fpFlux hn hθ u) (hf.integrable_log_linearFokkerPlanckOp hn hθ u),
    integral_congr_ae (ae_of_all volume hinner_eq)]; linarith
/-- 1D counterexample to the negated sign in the generic Maxwellian entropy identity. -/
theorem counterexample_lemma_genericMaxwellianIdentity_sign :
    let f : Vel 1 → ℝ := maxwellian 1 0 1; let M : Vel 1 → ℝ := maxwellian 1 0 2
    IsAdmissibleVelocityDensity 1 f ∧ (∫ v, Real.log (f v) * linearFokkerPlanckOp M f v = -1 / 2)
      ∧ (-∫ v, f v * Δ (fun z ↦ Real.log (f z) - Real.log (M z)) v = 1 / 2) ∧
      (∫ v, Real.log (f v) * linearFokkerPlanckOp M f v ≠
        -∫ v, f v * Δ (fun z ↦ Real.log (f z) - Real.log (M z)) v) := by
  intro f M; have hf := isAdmissibleVelocityDensity_maxwellian (d := 1) one_pos one_pos 0
  have hlap (v : Vel 1) : Δ (fun z ↦ log (f z) - log (M z)) v = -1 / 2 := by
    rw [show (fun z ↦ log (f z) - log (M z)) = (fun z ↦ log (f z)) - fun z ↦ log (M z) from rfl,
      ContDiffAt.laplacian_sub (contDiff_log_maxwellian one_pos one_pos (0 : Vel 1)).contDiffAt
      (contDiff_log_maxwellian one_pos two_pos (0 : Vel 1)).contDiffAt,
      laplacian_log_maxwellian one_pos one_pos 0 v, laplacian_log_maxwellian one_pos two_pos 0 v]
    norm_num
  have hint : ∫ v, f v * Δ (fun z ↦ log (f z) - log (M z)) v = -1 / 2 := by
    simp_rw [hlap, integral_mul_const]; dsimp only [f]; rw [integral_maxwellian 1 0 one_pos]
    norm_num
  have ht := (integral_log_mul_linearFokkerPlanckOp_eq_laplacian hf one_pos two_pos 0).trans hint
  exact ⟨hf, ht, by rw [hint]; norm_num, by rw [ht, hint]; norm_num⟩
/-- Difference identity for logarithmic Fokker-Planck dissipation against two Maxwellians. -/
theorem integral_log_mul_linearFokkerPlanckOp_sub {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {n₁ θ₁ n₂ θ₂ : ℝ} (hn₁ : 0 < n₁) (hθ₁ : 0 < θ₁)
    (hn₂ : 0 < n₂) (hθ₂ : 0 < θ₂) (u₁ u₂ : Vel d) :
    (∫ v, Real.log (f v) * linearFokkerPlanckOp (maxwellian n₁ u₁ θ₁) f v) -
        (∫ v, Real.log (f v) * linearFokkerPlanckOp (maxwellian n₂ u₂ θ₂) f v) =
      ∫ v, f v * Δ (fun z ↦ Real.log (maxwellian n₂ u₂ θ₂ z) -
        Real.log (maxwellian n₁ u₁ θ₁ z)) v := by
  have hcd := contDiff_log_pos (hf.contDiff.of_le (by simp : (2 : ℕ∞) ≤ ∞)) hf.pos
  have h1 := contDiff_log_maxwellian hn₁ hθ₁ u₁; have h2 := contDiff_log_maxwellian hn₂ hθ₂ u₂
  rw [integral_log_mul_linearFokkerPlanckOp_eq_laplacian hf hn₁ hθ₁ u₁,
    integral_log_mul_linearFokkerPlanckOp_eq_laplacian hf hn₂ hθ₂ u₂, ← integral_sub
    (hf.integrable_mul_laplacian_log_diff hn₁ hθ₁ u₁)
    (hf.integrable_mul_laplacian_log_diff hn₂ hθ₂ u₂)]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  have hl (g h : Vel d → ℝ) (hg : ContDiffAt ℝ 2 g v) (hh : ContDiffAt ℝ 2 h v) :
      Δ (fun z ↦ g z - h z) v = Δ g v - Δ h v := ContDiffAt.laplacian_sub hg hh
  rw [hl _ _ (hcd.contDiffAt (x := v)) h1.contDiffAt, hl _ _ (hcd.contDiffAt (x := v))
    h2.contDiffAt, hl _ _ h2.contDiffAt h1.contDiffAt]; ring
private lemma integral_mul_laplacian_log_maxwellian_sub (f : Vel d → ℝ) {n₁ θ₁ n₂ θ₂ : ℝ}
    (hn₁ : 0 < n₁) (hθ₁ : 0 < θ₁) (hn₂ : 0 < n₂) (hθ₂ : 0 < θ₂) (u₁ u₂ : Vel d) :
    ∫ v, f v * Δ (fun z ↦ Real.log (maxwellian n₂ u₂ θ₂ z) - Real.log (maxwellian n₁ u₁ θ₁ z))
      v = (d : ℝ) * numberDensity f * (1 / θ₁ - 1 / θ₂) := by
  have hlap (v : Vel d) : Δ (fun z ↦ log (maxwellian n₂ u₂ θ₂ z) -
      log (maxwellian n₁ u₁ θ₁ z)) v = (d : ℝ) * (1 / θ₁ - 1 / θ₂) := by
    rw [show (fun z ↦ log (maxwellian n₂ u₂ θ₂ z) - log (maxwellian n₁ u₁ θ₁ z)) = (fun z ↦
      log (maxwellian n₂ u₂ θ₂ z)) - fun z ↦ log (maxwellian n₁ u₁ θ₁ z) from rfl,
      ContDiffAt.laplacian_sub (contDiff_log_maxwellian hn₂ hθ₂ u₂).contDiffAt
      (contDiff_log_maxwellian hn₁ hθ₁ u₁).contDiffAt, laplacian_log_maxwellian hn₂ hθ₂ u₂ v,
      laplacian_log_maxwellian hn₁ hθ₁ u₁ v]; ring
  simp_rw [hlap, integral_mul_const, ← numberDensity_def]; ring
private lemma integral_log_mul_pairwiseCollisionOp_eq_fp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m) {T_mix : ℝ}
    (hT_mix : 0 < T_mix) (lam : ℝ) (u_mix : Vel d) : let n := numberDensity f
    let u := bulkVelocity m f; let T := temperature d m f; let θ := T / m; let θ_mix := T_mix / m
    ∫ v, Real.log (f v) * pairwiseCollisionOp lam θ_mix u_mix f v = lam * θ_mix * (∫ v,
      Real.log (f v) * linearFokkerPlanckOp (maxwellian n u θ) f v) + (d : ℝ) * n * lam *
        ((T - T_mix) / T) := by
  intro n u T θ θ_mix; dsimp only [n, u, T, θ, θ_mix]; have hn := hf.numberDensity_pos
  have hT := hf.temperature_pos hd hm; have hθ := div_pos hT hm; have hm' := div_pos hT_mix hm
  have hdiff := integral_log_mul_linearFokkerPlanckOp_sub hf hn hm' hn hθ u_mix (bulkVelocity m f)
  rw [integral_mul_laplacian_log_maxwellian_sub f hn hm' hn hθ u_mix (bulkVelocity m f)] at hdiff
  rw [integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf hn hm' lam u_mix, (eq_add_of_sub_eq
    hdiff).trans (add_comm _ _), mul_add]; congr 1; field_simp [hm.ne', hT.ne', hT_mix.ne']
/-- Inter-species logarithmic entropy dissipation as rescaled intra-species dissipation plus a
temperature-difference correction. -/
theorem integral_log_mul_pairwiseCollisionOp_eq {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : 0 < d) {m : ℝ} (hm : 0 < m)
    {lam_ij lam_ii T_mix : ℝ} (hlam_ii : 0 < lam_ii) (hT_mix : 0 < T_mix) (u_mix : Vel d) :
    let n := numberDensity f; let u := bulkVelocity m f; let T := temperature d m f
    let θ := T / m; let θ_mix := T_mix / m
    ∫ v, Real.log (f v) * pairwiseCollisionOp lam_ij θ_mix u_mix f v = ((lam_ij * θ_mix) /
      (lam_ii * θ)) * (∫ v, Real.log (f v) * pairwiseCollisionOp lam_ii θ u f v) + (d : ℝ) * n *
        lam_ij * ((T - T_mix) / T) := by
  intro n u T θ θ_mix; dsimp only [n, u, T, θ, θ_mix]; have hθ := div_pos (hf.temperature_pos hd hm)
    hm; rw [integral_log_mul_pairwiseCollisionOp_eq_fp hf hd hm hT_mix lam_ij u_mix,
    integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf hf.numberDensity_pos hθ lam_ii
      (bulkVelocity m f), ← mul_assoc (lam_ij * _ / _), div_mul_cancel₀ _ (mul_pos hlam_ii hθ).ne']
end GenericAndMixed
/-! ### 3. Pairwise Cross-Term Dissipation, Symmetry Bounds, and Multi-Species H-Theorem -/
section PairwiseAndHTheorem
variable {d N : ℕ}
private lemma mixtureTemperature_pair_pos {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    {α β γ : Fin N → Fin N → ℝ} {i j : Fin N} (hf_i : IsAdmissibleVelocityDensity d (f i))
    (hf_j : IsAdmissibleVelocityDensity d (f j)) (hd : 0 < d) (hm_i : 0 < m i) (hm_j : 0 < m j)
    (hadm : IsPhysicallyAdmissibleParams α β γ) :
    let u := fun k ↦ bulkVelocity (m k) (f k); let T := fun k ↦ temperature d (m k) (f k)
    0 < mixtureTemperature d β γ u T i j ∧ 0 < mixtureTemperature d β γ u T j i := by
  let u k := bulkVelocity (m k) (f k); let T k := temperature d (m k) (f k)
  have h := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm
  have hpos {a b : Fin N} (ha : 0 < T a) (hb : 0 < T b) :
      0 < mixtureTemperature d β γ u T a b := by
    have hγ := (h a b).2.2; rw [mixtureTemperature_def]; linarith [lt_min ha hb,
      mul_le_mul_of_nonneg_left (min_le_left (T a) (T b)) (h a b).2.1.1,
      mul_le_mul_of_nonneg_left (min_le_right (T a) (T b)) (sub_nonneg.mpr (h a b).2.1.2),
      (by positivity : 0 ≤ (1 / (d : ℝ)) * γ a b * ‖u a - u b‖ ^ 2)]
  exact ⟨hpos (hf_i.temperature_pos hd hm_i) (hf_j.temperature_pos hd hm_j),
    hpos (hf_j.temperature_pos hd hm_j) (hf_i.temperature_pos hd hm_i)⟩
private lemma mixtureTemp_cross_algebra {d : ℕ} (hd : 0 < d) {ni nj lij lji Ti Tj Tij Tji βij βji
    γij γji ud : ℝ} (hTi : Ti ≠ 0) (hTj : Tj ≠ 0) (hβ : ni * lij * (1 - βij) = nj * lji * (1 -
    βji)) (hTij : Tij = βij * Ti + (1 - βij) * Tj + (1 / (d : ℝ)) * γij * ud) (hTji : Tji = βji *
    Tj + (1 - βji) * Ti + (1 / (d : ℝ)) * γji * ud) : (d : ℝ) * ni * lij * ((Ti - Tij) / Ti) +
    (d : ℝ) * nj * lji * ((Tj - Tji) / Tj) = -((d : ℝ) * ni * lij * (1 - βij) * ((Ti - Tj) ^ 2 /
      (Ti * Tj))) - (ni * lij * γij * Tj + nj * lji * γji * Ti) * (ud / (Ti * Tj)) := by
  rw [hTij, hTji]; field_simp [Nat.cast_ne_zero.mpr hd.ne', hTi, hTj]
  linear_combination (d : ℝ) * Ti * (Ti - Tj) * hβ
private lemma pairwise_entropy_dissipation_eq_fp {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N} (hf_i : IsAdmissibleVelocityDensity d (f i))
    (hf_j : IsAdmissibleVelocityDensity d (f j)) (hd : 0 < d) (hm_i : 0 < m i) (hm_j : 0 < m j)
    (hT_ij : 0 < mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d
      (m k) (f k)) i j) (hT_ji : 0 < mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k))
      (fun k ↦ temperature d (m k) (f k)) j i) (hsym : IsModelSymmetric m (fun k ↦ numberDensity
      (f k)) lam α β γ) : let n k := numberDensity (f k); let u k := bulkVelocity (m k) (f k)
    let T k := temperature d (m k) (f k); let θ_ij := mixtureTheta (m i) (mixtureTemperature d β γ
      u T i j); let θ_ji := mixtureTheta (m j) (mixtureTemperature d β γ u T j i)
    (∫ v, Real.log (f i v) * pairwiseCollisionOp (lam i j) θ_ij (mixtureBulkVelocity α u i j) (f i)
      v) + (∫ v, Real.log (f j v) * pairwiseCollisionOp (lam j i) θ_ji (mixtureBulkVelocity α u j i)
      (f j) v) = lam i j * θ_ij * (∫ v, Real.log (f i v) * linearFokkerPlanckOp (maxwellian (n i)
      (u i) (T i / m i)) (f i) v) + lam j i * θ_ji * (∫ v, Real.log (f j v) * linearFokkerPlanckOp
      (maxwellian (n j) (u j) (T j / m j)) (f j) v) - (d : ℝ) * n i * lam i j * (1 - β i j) *
      ((T i - T j) ^ 2 / (T i * T j)) - (n i * lam i j * γ i j * T j + n j * lam j i * γ j i *
      T i) * (‖u i - u j‖ ^ 2 / (T i * T j)) := by
  intro n u T θ_ij θ_ji; dsimp only [n, u, T, θ_ij, θ_ji] at *; simp_rw [mixtureTheta_def]
  rw [integral_log_mul_pairwiseCollisionOp_eq_fp hf_i hd hm_i hT_ij (lam i j)
    (mixtureBulkVelocity α _ i j), integral_log_mul_pairwiseCollisionOp_eq_fp hf_j hd hm_j hT_ji
    (lam j i) (mixtureBulkVelocity α _ j i), add_add_add_comm, mixtureTemp_cross_algebra hd
    (hf_i.temperature_pos hd hm_i).ne' (hf_j.temperature_pos hd hm_j).ne' (hsym.beta_symm i j)
    (mixtureTemperature_def d β γ _ _ i j) (by rw [mixtureTemperature_def, norm_sub_rev (u j) _])]
  ring
/-- Pairwise cross-term entropy dissipation identity in terms of intra-species dissipation and
non-positive temperature and bulk-velocity difference terms. -/
theorem pairwise_entropy_dissipation_eq {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N} (hf_i : IsAdmissibleVelocityDensity d (f i))
    (hf_j : IsAdmissibleVelocityDensity d (f j)) (hd : 0 < d) (hm_i : 0 < m i) (hm_j : 0 < m j)
    (hlam_ii : 0 < lam i i) (hlam_jj : 0 < lam j j) (hT_ij : 0 < mixtureTemperature d β γ (fun k ↦
      bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j) (hT_ji : 0 <
      mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k)
      (f k)) j i) (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k)) lam α β γ) :
    let n := fun k ↦ numberDensity (f k); let u := fun k ↦ bulkVelocity (m k) (f k)
    let T := fun k ↦ temperature d (m k) (f k); let θ := fun k ↦ T k / m k
    let θ_ij := mixtureTheta (m i) (mixtureTemperature d β γ u T i j)
    let θ_ji := mixtureTheta (m j) (mixtureTemperature d β γ u T j i)
    (∫ v, Real.log (f i v) * pairwiseCollisionOp (lam i j) θ_ij (mixtureBulkVelocity α u i j)
      (f i) v) + (∫ v, Real.log (f j v) * pairwiseCollisionOp (lam j i) θ_ji
      (mixtureBulkVelocity α u j i) (f j) v) = ((lam i j * θ_ij) / (lam i i * θ i)) * (∫ v,
      Real.log (f i v) * pairwiseCollisionOp (lam i i) (θ i) (u i) (f i) v) + ((lam j i * θ_ji) /
      (lam j j * θ j)) * (∫ v, Real.log (f j v) * pairwiseCollisionOp (lam j j) (θ j) (u j) (f j)
      v) - (d : ℝ) * n i * lam i j * (1 - β i j) * ((T i - T j) ^ 2 / (T i * T j)) - (n i *
      lam i j * γ i j * T j + n j * lam j i * γ j i * T i) * (‖u i - u j‖ ^ 2 / (T i * T j)) := by
  intro n u T θ θ_ij θ_ji; dsimp only [n, u, T, θ, θ_ij, θ_ji] at *
  have hθi := div_pos (hf_i.temperature_pos hd hm_i) hm_i
  have hθj := div_pos (hf_j.temperature_pos hd hm_j) hm_j
  have hfp := pairwise_entropy_dissipation_eq_fp hf_i hf_j hd hm_i hm_j hT_ij hT_ji hsym
  dsimp only at hfp; rw [hfp, integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf_i
    hf_i.numberDensity_pos hθi (lam i i) (u i), integral_log_mul_pairwiseCollisionOp_eq_mul_fp hf_j
    hf_j.numberDensity_pos hθj (lam j j) (u j), ← mul_assoc (lam i j * _ / _), div_mul_cancel₀ _
    (mul_pos hlam_ii hθi).ne', ← mul_assoc (lam j i * _ / _), div_mul_cancel₀ _
    (mul_pos hlam_jj hθj).ne']
/-- Non-positivity of the pairwise cross-term entropy dissipation. -/
theorem pairwise_entropy_dissipation_le_zero {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N} (hf_i : IsAdmissibleVelocityDensity d (f i))
    (hf_j : IsAdmissibleVelocityDensity d (f j)) (hd : 0 < d) (hm_i : 0 < m i) (hm_j : 0 < m j)
    (hlam_ij : 0 ≤ lam i j) (hlam_ji : 0 ≤ lam j i) (hadm : IsPhysicallyAdmissibleParams α β γ)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k)) lam α β γ) :
    let u := fun k ↦ bulkVelocity (m k) (f k); let T := fun k ↦ temperature d (m k) (f k)
    let θ_ij := mixtureTheta (m i) (mixtureTemperature d β γ u T i j)
    let θ_ji := mixtureTheta (m j) (mixtureTemperature d β γ u T j i)
    (∫ v, Real.log (f i v) * pairwiseCollisionOp (lam i j) θ_ij (mixtureBulkVelocity α u i j)
      (f i) v) + (∫ v, Real.log (f j v) * pairwiseCollisionOp (lam j i) θ_ji
      (mixtureBulkVelocity α u j i) (f j) v) ≤ 0 := by
  intro u T θ_ij θ_ji; dsimp only [u, T, θ_ij, θ_ji]
  have hadm' := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm
  obtain ⟨hTij, hTji⟩ := mixtureTemperature_pair_pos hf_i hf_j hd hm_i hm_j hadm
  have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam_ij ((mixtureTheta_def _ _).symm ▸
    div_pos hTij hm_i).le) (integral_log_mul_linearFokkerPlanckOp_le_zero hf_i hd hm_i)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam_ji ((mixtureTheta_def _ _).symm ▸
    div_pos hTji hm_j).le) (integral_log_mul_linearFokkerPlanckOp_le_zero hf_j hd hm_j)
  have hni := hf_i.numberDensity_pos; have hnj := hf_j.numberDensity_pos
  have hTi := hf_i.temperature_pos hd hm_i; have hTj := hf_j.temperature_pos hd hm_j
  have hβ1 := sub_nonneg.mpr (hadm' i j).2.1.2; have hγi := (hadm' i j).2.2
  have hγj := (hadm' j i).2.2; rw [pairwise_entropy_dissipation_eq_fp hf_i hf_j hd hm_i hm_j hTij
    hTji hsym]; exact sub_nonpos.mpr (((sub_le_self _ (by positivity)).trans (add_nonpos h1
    h2)).trans (by positivity))
/-- Under `IsModelSymmetric`, `δ i j = n i * lam i j * γ i j + n j * lam j i * γ j i`. -/
theorem deltaParam_eq_sum_gamma {m n : Fin N → ℝ} {lam α β γ : Fin N → Fin N → ℝ}
    (hsym : IsModelSymmetric m n lam α β γ) (i j : Fin N) :
    deltaParam m n lam α i j = n i * lam i j * γ i j + n j * lam j i * γ j i := by
  linarith [hsym.delta_symm i j, hsym.gamma_symm i j]
/-- If `1 < α i j` under `IsModelSymmetric` and positive mass/density/rate, some `γ` is negative. -/
theorem gamma_lt_zero_of_one_lt_alpha {m n : Fin N → ℝ} {lam α β γ : Fin N → Fin N → ℝ}
    (hsym : IsModelSymmetric m n lam α β γ) {i j : Fin N} (hm : 0 < m i) (hn_i : 0 < n i)
    (hl_ij : 0 < lam i j) (hn_j : 0 ≤ n j) (hl_ji : 0 ≤ lam j i) (hα : 1 < α i j) :
    γ i j < 0 ∨ γ j i < 0 := by
  have hsum := deltaParam_eq_sum_gamma hsym i j; have hneg : deltaParam m n lam α i j < 0 := by
    rw [deltaParam_def]; exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hm hn_i) hl_ij)
      (sub_neg.mpr hα)
  by_contra hcon; push Not at hcon; have ⟨h1, h2⟩ := hcon
  linarith [(by positivity : 0 ≤ n i * lam i j * γ i j + n j * lam j i * γ j i)]
/-- Vanishing pairwise cross-term dissipation under strict inter-species coupling iff both
densities are Maxwellians sharing velocity and temperature. -/
theorem pairwise_entropy_dissipation_eq_zero_iff {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : Fin N → Fin N → ℝ} {i j : Fin N} (hf_i : IsAdmissibleVelocityDensity d (f i))
    (hf_j : IsAdmissibleVelocityDensity d (f j)) (hd : 0 < d) (hm_i : 0 < m i) (hm_j : 0 < m j)
    (hlam_ij : 0 < lam i j) (hlam_ji : 0 < lam j i) (hα : α i j < 1) (hβ : β i j < 1)
    (hadm : IsPhysicallyAdmissibleParams α β γ) (hsym : IsModelSymmetric m (fun k ↦ numberDensity
      (f k)) lam α β γ) :
    let n := fun k ↦ numberDensity (f k); let u := fun k ↦ bulkVelocity (m k) (f k)
    let T := fun k ↦ temperature d (m k) (f k)
    let θ_ij := mixtureTheta (m i) (mixtureTemperature d β γ u T i j)
    let θ_ji := mixtureTheta (m j) (mixtureTemperature d β γ u T j i)
    (∫ v, Real.log (f i v) * pairwiseCollisionOp (lam i j) θ_ij (mixtureBulkVelocity α u i j)
      (f i) v) + (∫ v, Real.log (f j v) * pairwiseCollisionOp (lam j i) θ_ji
      (mixtureBulkVelocity α u j i) (f j) v) = 0 ↔ f i = maxwellian (n i) (u i) (T i / m i) ∧
      f j = maxwellian (n j) (u j) (T j / m j) ∧ u i = u j ∧ T i = T j := by
  intro n u T θ_ij θ_ji; have hadm' := (isPhysicallyAdmissibleParams_iff α β γ).mp hadm
  obtain ⟨hTij, hTji⟩ := mixtureTemperature_pair_pos hf_i hf_j hd hm_i hm_j hadm
  have hθij : 0 < θ_ij := by dsimp only [θ_ij]; rw [mixtureTheta_def]; exact div_pos hTij hm_i
  have hθji : 0 < θ_ji := by dsimp only [θ_ji]; rw [mixtureTheta_def]; exact div_pos hTji hm_j
  have hni := hf_i.numberDensity_pos; have hnj := hf_j.numberDensity_pos
  have hTi := hf_i.temperature_pos hd hm_i; have hTj := hf_j.temperature_pos hd hm_j
  have hβ1 := sub_nonneg.mpr (hadm' i j).2.1.2; have hγi := (hadm' i j).2.2
  have hγj := (hadm' j i).2.2; let A := lam i j * θ_ij * (∫ v, log (f i v) *
    linearFokkerPlanckOp (maxwellian (n i) (u i) (T i / m i)) (f i) v)
  let B := lam j i * θ_ji * (∫ v, log (f j v) * linearFokkerPlanckOp (maxwellian (n j) (u j)
    (T j / m j)) (f j) v); let C := (d : ℝ) * n i * lam i j * (1 - β i j) * ((T i - T j) ^ 2 /
    (T i * T j)); let D := (n i * lam i j * γ i j * T j + n j * lam j i * γ j i * T i) *
    (‖u i - u j‖ ^ 2 / (T i * T j))
  have h1 : A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam_ij.le hθij.le)
    (integral_log_mul_linearFokkerPlanckOp_le_zero hf_i hd hm_i)
  have h2 : B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam_ji.le hθji.le)
    (integral_log_mul_linearFokkerPlanckOp_le_zero hf_j hd hm_j)
  have h3 : 0 ≤ C := by positivity
  have h4 : 0 ≤ D := by positivity
  have hfp := pairwise_entropy_dissipation_eq_fp hf_i hf_j hd hm_i hm_j hTij hTji hsym
  change _ = A + B - C - D at hfp; rw [hfp]; refine ⟨fun h0 ↦ ?_, fun ⟨hfi, hfj, hu, hT⟩ ↦ ?_⟩
  · have hfi := (integral_log_mul_linearFokkerPlanckOp_eq_zero_iff hf_i hd hm_i).mp ((mul_eq_zero.mp
      (le_antisymm h1 (by linarith only [h0, h2, h3, h4]))).resolve_left (mul_pos hlam_ij hθij).ne')
    have hfj := (integral_log_mul_linearFokkerPlanckOp_eq_zero_iff hf_j hd hm_j).mp ((mul_eq_zero.mp
      (le_antisymm h2 (by linarith only [h0, h1, h3, h4]))).resolve_left (mul_pos hlam_ji hθji).ne')
    have h1β := sub_pos.mpr hβ; have hT_eq : T i = T j := by
      by_contra hne; linarith only [h0, h1, h2, h4, mul_pos (by positivity : 0 < (d : ℝ) * n i *
        lam i j * (1 - β i j)) (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (mul_pos hTi
        hTj))]
    have hsum_pos : 0 < n i * lam i j * γ i j * T j + n j * lam j i * γ j i * T i := by
      have h1α := sub_pos.mpr hα
      have hδ : 0 < deltaParam m n lam α i j := by rw [deltaParam_def]; positivity
      have := deltaParam_eq_sum_gamma hsym i j; have hgi : 0 ≤ n i * lam i j * γ i j := by
        positivity
      have hgj : 0 ≤ n j * lam j i * γ j i := by positivity
      nlinarith [min_le_left (T j) (T i), min_le_right (T j) (T i), mul_pos hδ (lt_min hTj hTi)]
    have hu_eq : u i = u j := by
      by_contra hne; linarith only [h0, h1, h2, h3, mul_pos hsum_pos (div_pos (sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))) (mul_pos hTi hTj))]
    exact ⟨hfi, hfj, hu_eq, hT_eq⟩
  · dsimp only [A, B, C, D, n, u, T]; rw [(integral_log_mul_linearFokkerPlanckOp_eq_zero_iff hf_i
      hd hm_i).mpr hfi, (integral_log_mul_linearFokkerPlanckOp_eq_zero_iff hf_j hd hm_j).mpr hfj,
      show bulkVelocity (m i) (f i) = bulkVelocity (m j) (f j) from hu, show temperature d (m i)
      (f i) = temperature d (m j) (f j) from hT]; simp
private lemma sum_sum_diag_add_lt {E : Type*} [AddCommMonoid E] (A : Fin N → Fin N → E) :
    ∑ i : Fin N, ∑ j : Fin N, A i j = (∑ i : Fin N, A i i) +
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j), (A i j + A j i) := by
  have hs1 (i : Fin N) : ∑ j : Fin N, A i j = A i i + (∑ j ∈ Finset.univ.filter (i < ·), A i j)
      + ∑ j ∈ Finset.univ.filter (· < i), A i j := by
    have hsplit : (Finset.univ : Finset (Fin N)) = insert i (Finset.univ.filter (i < ·) ∪
        Finset.univ.filter (· < i)) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]; exact (eq_or_ne k i).imp_right fun h ↦ (ne_iff_lt_or_gt.mp h).symm
    nth_rw 1 [hsplit]; rw [Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ ↦ lt_asymm)]; abel
  have hswap : ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), A i j = ∑ i : Fin N,
      ∑ j ∈ Finset.univ.filter (i < ·), A j i := by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  simp_rw [hs1, Finset.sum_add_distrib, hswap]; rw [add_assoc]
/-- Time derivative of total entropy decomposed into intra- and cross-species terms within `I`. -/
theorem hasDerivWithinAt_totalEntropy {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : ℝ → Fin N → Fin N → ℝ} (hf_smooth : IsSmoothTimeEvolution d N I f)
    (hsol : IsMLBSolution I m lam α β γ f) {t : ℝ} (ht_mem : t ∈ I) :
    let u := fun k ↦ bulkVelocity (m k) (f k t)
    let T := fun k ↦ temperature d (m k) (f k t)
    let C := fun i j v ↦ pairwiseCollisionOp (lam t i j) (mixtureTheta (m i) (mixtureTemperature d
      (β t) (γ t) u T i j)) (mixtureBulkVelocity (α t) u i j) (f i t) v
    HasDerivWithinAt (fun s ↦ totalEntropy (fun i ↦ f i s)) ((∑ i : Fin N, ∫ v, Real.log
      (f i t v) * C i i v) + ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ i < j),
      ((∫ v, Real.log (f i t v) * C i j v) + (∫ v, Real.log (f j t v) * C j i v))) I t := by
  intro u T C
  have hsum : HasDerivWithinAt (fun s ↦ totalEntropy (fun i ↦ f i s))
      (∑ i : Fin N, ∫ v, log (f i t v) * derivWithin (fun s ↦ f i s v) I t) I t := by
    simpa only [totalEntropy_def] using
      HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
        hf_smooth.hasDerivWithinAt_speciesEntropy i t ht_mem
  refine hsum.congr_deriv ?_
  have hint (i : Fin N) : ∫ v, log (f i t v) * derivWithin (fun s ↦ f i s v) I t =
      ∑ j : Fin N, ∫ v, log (f i t v) * C i j v := by
    simp_rw [(isMLBSolution_iff I m lam α β γ f).mp hsol i t ht_mem, Finset.mul_sum]
    exact integral_finsetSum _ fun j _ ↦
      integrable_log_mul_pairwiseCollisionOp (hf_smooth.admissible i t ht_mem) _ _ _
  simp_rw [hint]
  exact sum_sum_diag_add_lt (fun i j ↦ ∫ v, log (f i t v) * C i j v)
/-- Multi-species entropy dissipation inequality $\frac{d}{dt}\mathcal{H}[\mathbf{f}] \le 0$
within `I`. -/
theorem derivWithin_totalEntropy_le_zero {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ}
    {lam α β γ : ℝ → Fin N → Fin N → ℝ} (hf_smooth : IsSmoothTimeEvolution d N I f)
    (hsol : IsMLBSolution I m lam α β γ f) (hd : 0 < d) (hm : ∀ i, 0 < m i) {t : ℝ}
    (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t) (hlam : ∀ i j, 0 ≤ lam t i j)
    (hadm : IsPhysicallyAdmissibleParams (α t) (β t) (γ t))
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t ≤ 0 := by
  rw [(hasDerivWithinAt_totalEntropy hf_smooth hsol ht_mem).derivWithin ht]; dsimp only
  refine add_nonpos (Finset.sum_nonpos fun i _ ↦ ?_) (Finset.sum_nonpos fun i _ ↦
    Finset.sum_nonpos fun j _ ↦ pairwise_entropy_dissipation_le_zero
      (hf_smooth.admissible i t ht_mem) (hf_smooth.admissible j t ht_mem) hd (hm i) (hm j)
      (hlam i j) (hlam j i) hadm hsym)
  rw [mixtureBulkVelocity_self, mixtureTemperature_self, mixtureTheta_def]
  exact integral_log_mul_intraCollisionOp_le_zero (hf_smooth.admissible i t ht_mem) hd (hm i)
    (hlam i i)
/-- Multi-species H-theorem equilibrium characterization within `I` under strict inter-species
coupling (requiring `0 < lam t i i` only in the single-species case `N = 1`). -/
theorem derivWithin_totalEntropy_eq_zero_iff {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ}
    {m : Fin N → ℝ} {lam α β γ : ℝ → Fin N → Fin N → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hd : 0 < d) (hN : 0 < N) (hm : ∀ i, 0 < m i) {t : ℝ} (ht_mem : t ∈ I)
    (ht : UniqueDiffWithinAt ℝ I t) (hlam_diag : ∀ i, 0 ≤ lam t i i)
    (hlam_one : N = 1 → ∀ i, 0 < lam t i i)
    (hcoupling : ∀ i j, i ≠ j → 0 < lam t i j ∧ α t i j < 1 ∧ β t i j < 1)
    (hadm : IsPhysicallyAdmissibleParams (α t) (β t) (γ t))
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    derivWithin (fun s ↦ totalEntropy (fun i ↦ f i s)) I t = 0 ↔
      ∀ i, f i t = maxwellian (numberDensity (f i t)) (equilibriumVelocity m (fun k ↦ f k t))
        (equilibriumTemperature d m (fun k ↦ f k t) / m i) := by
  let n := fun k ↦ numberDensity (f k t); let u := fun k ↦ bulkVelocity (m k) (f k t)
  let T := fun k ↦ temperature d (m k) (f k t)
  let C := fun i j v ↦ pairwiseCollisionOp (lam t i j)
    (mixtureTheta (m i) (mixtureTemperature d (β t) (γ t) u T i j))
    (mixtureBulkVelocity (α t) u i j) (f i t) v
  let D (i : Fin N) := ∫ v, log (f i t v) * C i i v
  let P (i j : Fin N) := (∫ v, log (f i t v) * C i j v) + (∫ v, log (f j t v) * C j i v)
  let u_inf := equilibriumVelocity m (fun k ↦ f k t)
  let T_inf := equilibriumTemperature d m (fun k ↦ f k t)
  have ha := hf_smooth.admissible
  rw [(hasDerivWithinAt_totalEntropy hf_smooth hsol ht_mem).derivWithin ht]
  have hD_eq (i : Fin N) : D i = ∫ v, log (f i t v) * pairwiseCollisionOp (lam t i i) (T i / m i)
      (u i) (f i t) v := by
    dsimp only [D, C]; rw [mixtureBulkVelocity_self, mixtureTemperature_self, mixtureTheta_def]
  have hdle (i : Fin N) : D i ≤ 0 := hD_eq i ▸
    integral_log_mul_intraCollisionOp_le_zero (ha i t ht_mem) hd (hm i) (hlam_diag i)
  have hole {i j : Fin N} (hij : i < j) : P i j ≤ 0 := pairwise_entropy_dissipation_le_zero
    (ha i t ht_mem) (ha j t ht_mem) hd (hm i) (hm j) (hcoupling i j hij.ne).1.le
    (hcoupling j i hij.ne.symm).1.le hadm hsym
  refine ⟨fun h0 ↦ ?_, fun heq ↦ ?_⟩
  · change (∑ i, D i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), P i j = 0 at h0
    have hS (i : Fin N) : ∑ j ∈ Finset.univ.filter (i < ·), P i j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ hole (Finset.mem_filter.mp hj).2
    have hds : ∑ i, D i = 0 := by
      linarith only [h0, Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hdle i,
        Finset.sum_nonpos (s := Finset.univ) fun i _ ↦ hS i]
    have hos : ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), P i j = 0 := by linarith only [h0, hds]
    have hd0 (i : Fin N) : D i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ hdle k).mp hds i (Finset.mem_univ _)
    have ho0 {i j : Fin N} (hij : i < j) : P i j = 0 := (Finset.sum_eq_zero_iff_of_nonpos fun k hk
      ↦ hole (Finset.mem_filter.mp hk).2).mp ((Finset.sum_eq_zero_iff_of_nonpos fun k _ ↦ hS k).mp
        hos i (Finset.mem_univ _)) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    have hpair {i j : Fin N} (hij : i < j) :
        f i t = maxwellian (n i) (u i) (T i / m i) ∧
        f j t = maxwellian (n j) (u j) (T j / m j) ∧ u i = u j ∧ T i = T j :=
      (pairwise_entropy_dissipation_eq_zero_iff (ha i t ht_mem) (ha j t ht_mem) hd (hm i) (hm j)
        (hcoupling i j hij.ne).1 (hcoupling j i hij.ne.symm).1 (hcoupling i j hij.ne).2.1
        (hcoupling i j hij.ne).2.2 hadm hsym).mp (ho0 hij)
    have hfi (i : Fin N) : f i t = maxwellian (n i) (u i) (T i / m i) := by
      rcases eq_or_ne N 1 with rfl | hN1
      · exact (integral_log_mul_intraCollisionOp_eq_zero_iff (ha i t ht_mem) hd (hm i)
          (hlam_one rfl i)).mp (hD_eq i ▸ hd0 i)
      · let j : Fin N := ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩
        have hij_ne : i ≠ j := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [j] at hv
          rcases Nat.lt_or_ge (i.val + 1) N with hlt | hge
          · rw [Nat.mod_eq_of_lt hlt] at hv; omega
          · have hi_eq : i.val + 1 = N := by omega
            rw [hi_eq, Nat.mod_self] at hv; omega
        rcases lt_or_gt_of_ne hij_ne with hlt | hgt
        · exact (hpair hlt).1
        · exact (hpair hgt).2.1
    let i₀ : Fin N := ⟨0, hN⟩
    have huv (i : Fin N) : u i = u i₀ ∧ T i = T i₀ := by
      rcases lt_trichotomy i i₀ with h | rfl | h
      exacts [(hpair h).2.2, ⟨rfl, rfl⟩, ⟨(hpair h).2.2.1.symm, (hpair h).2.2.2.symm⟩]
    have huinf : u_inf = u i₀ := by
      have hρ := Finset.sum_pos (fun k _ ↦ massDensity_def (m k) (f k t) ▸ mul_pos (hm k)
        (ha k t ht_mem).numberDensity_pos) ⟨i₀, Finset.mem_univ _⟩
      dsimp only [u_inf]; rw [equilibriumVelocity_def]; simp_rw [show ∀ k, bulkVelocity (m k)
        (f k t) = u i₀ from fun k ↦ (huv k).1, ← Finset.sum_smul, smul_smul,
        inv_mul_cancel₀ hρ.ne', one_smul]
    have hTinf : T_inf = T i₀ := by
      have hn := Finset.sum_pos (fun k _ ↦ (ha k t ht_mem).numberDensity_pos)
        ⟨i₀, Finset.mem_univ _⟩
      dsimp only [T_inf]; rw [equilibriumTemperature_def]; simp_rw [show ∀ k, temperature d (m k)
        (f k t) = T i₀ from fun k ↦ (huv k).2, show ∀ k, bulkVelocity (m k) (f k t) = u i₀ from
        fun k ↦ (huv k).1, show equilibriumVelocity m (fun k ↦ f k t) = u i₀ from huinf]
      simp [← Finset.sum_mul, hn.ne']
    intro i; change f i t = maxwellian (n i) u_inf (T_inf / m i)
    rw [hfi i, (huv i).1, (huv i).2, huinf, hTinf]
  · change (∑ i, D i) + ∑ i, ∑ j ∈ Finset.univ.filter (i < ·), P i j = 0
    have hTpos := equilibriumTemperature_time_pos hd hN hm hf_smooth ht_mem
    have h1 (i : Fin N) : u i = u_inf ∧ T i = T_inf := by
      have hm' := moments_maxwellian (ha i t ht_mem).numberDensity_pos (hm i).ne'
        (div_pos hTpos (hm i)) hd.ne' u_inf
      dsimp only [u, T]; rw [heq i]
      exact ⟨hm'.2.1, by rw [hm'.2.2.1, mul_div_cancel₀ _ (hm i).ne']⟩
    have hfi (i : Fin N) : f i t = maxwellian (n i) (u i) (T i / m i) := by
      rw [heq i, (h1 i).1, (h1 i).2]
    have hD_zero (i : Fin N) : D i = 0 := by
      rw [hD_eq i, integral_log_mul_pairwiseCollisionOp_eq_mul_fp (ha i t ht_mem)
        (ha i t ht_mem).numberDensity_pos (div_pos ((ha i t ht_mem).temperature_pos hd (hm i))
        (hm i)) (lam t i i) _,
        (integral_log_mul_linearFokkerPlanckOp_eq_zero_iff (ha i t ht_mem) hd (hm i)).mpr (hfi i),
        mul_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ hD_zero i, Finset.sum_eq_zero fun i _ ↦
      Finset.sum_eq_zero fun j hj ↦ let hij := (Finset.mem_filter.mp hj).2
      (pairwise_entropy_dissipation_eq_zero_iff (ha i t ht_mem) (ha j t ht_mem) hd (hm i) (hm j)
        (hcoupling i j hij.ne).1 (hcoupling j i hij.ne.symm).1 (hcoupling i j hij.ne).2.1
        (hcoupling i j hij.ne).2.2 hadm hsym).mpr ⟨hfi i, hfi j, (h1 i).1.trans (h1 j).1.symm,
        (h1 i).2.trans (h1 j).2.symm⟩, add_zero]
end PairwiseAndHTheorem
end Papers.arxiv_2404_11775
