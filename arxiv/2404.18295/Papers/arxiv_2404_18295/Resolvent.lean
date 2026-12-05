module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Rachid Assel, Mouez Dimassi,
   "Spectral analysis and best decay rate of the wave propagator on the tadpole graph",
   arXiv:2404.18295 (v1), https://arxiv.org/abs/2404.18295. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18295.Convolution
public import Papers.arxiv_2404_18295.LeftCoeffs
public import Papers.arxiv_2404_18295.PointSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Explicit Resolvent in the Left Half-Plane $\mathbb{C}^-_{p,\alpha}$
Sec. 3.4 (`main.tex` L741–956) of `arXiv:2404.18295v1`:
- Explicit resolvent construction $(\mathcal{A}_\alpha - z) U = F$ on $\mathbb{C}^-_{p,\alpha}$ via
  Helmholtz convolutions $K_z * h_k$, $K_z * f_k'$ and `computeLeftCoeffs`.
- Theorem 3.6 (`\label{resolv}`, `\label{Es1}`): $\mathbb{C}^-_{p,\alpha} \subset
  \rho(\mathcal{A}_\alpha)$ with uniform bound $\|(\mathcal{A}_\alpha - z)^{-1}\| \le
  C_{\alpha,M} \max(1, |z|^{-1}) / (|\mathrm{Re}\, z|\,\mathbb{H}_\alpha(z))$ on $|z| \le M$.
Uses standard Lean axioms. Source discrepancies: `main.tex` L822/845, L883–900, L931–937 contain
internal
proof typos in boundary signs/terms, while Theorem 3.6 itself holds unconditionally. -/

public noncomputable section
namespace Papers.arxiv_2404_18295
open MeasureTheory Set Filter TopologicalSpace intervalIntegral TauCeti
open scoped InnerProductSpace Distributions Topology

/-! ### 1. $H^1$ Exponential & Convolution Helpers on $R_1, R_2$ -/

private theorem hasDerivAt_ofReal_r (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)

private theorem hasDerivAt_cexp_r (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (w * s)) (w * Complex.exp (w * t)) t :=
  ((Complex.hasDerivAt_exp (w * t)).comp t ((hasDerivAt_ofReal_r t).const_mul w)).congr_deriv
    (by ring)

private theorem memLp_cont_Ioo {L : ℝ} {f : ℝ → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Ioo 0 L)) := by
  have : Fact (volume (Ioo (0 : ℝ) L) < ⊤) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hC _ (Ioo_subset_Icc_self hx))

private def h1r2OfDeriv {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) : H1R2 L :=
  DotH1R2.toH1R2 hL (DotH1R2.ofHasDerivAt hf hd hf')

private theorem h1r2OfDeriv_traceZero {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    (h1r2OfDeriv hL hf hd hf').traceZero = f 0 := by
  rw [H1R2.traceZero_eq_contRep_zero, h1r2OfDeriv, DotH1R2.toH1R2_contRep]
  exact DotH1R2.ofHasDerivAt_contRep hL hf hd hf' (left_mem_Icc.2 hL.le)

private theorem h1r2OfDeriv_traceL {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    (h1r2OfDeriv hL hf hd hf').traceL = f L := by
  rw [H1R2.traceL_eq_contRep_L, h1r2OfDeriv, DotH1R2.toH1R2_contRep]
  exact DotH1R2.ofHasDerivAt_contRep hL hf hd hf' (right_mem_Icc.2 hL.le)

private theorem h1r2OfDeriv_deriv {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    H1R2.derivL L (h1r2OfDeriv hL hf hd hf') = hf'.toLp f' := by
  rw [H1R2.derivL_apply, h1r2OfDeriv, DotH1R2.toH1R2_deriv, DotH1R2.ofHasDerivAt_deriv]

private theorem h1r2OfDeriv_coeFn_val {L : ℝ} (hL : 0 < L) {f f' : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 L)) (hd : ∀ x ∈ Ioo 0 L, HasDerivAt f (f' x) x)
    (hf' : MemLp f' 2 (volume.restrict (Ioo 0 L))) :
    ((H1R2.valL L (h1r2OfDeriv hL hf hd hf') : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      f := by
  rw [H1R2.valL_apply]
  refine ((h1r2OfDeriv hL hf hd hf').ae_eq_contRep hL).trans ?_
  filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with x hx
  rw [h1r2OfDeriv, DotH1R2.toH1R2_contRep]
  exact DotH1R2.ofHasDerivAt_contRep hL hf hd hf' (Ioo_subset_Icc_self hx)

private abbrev expCombo2Fun (z a b : ℂ) (x : ℝ) : ℂ :=
  a * Complex.exp (-z * x) + b * Complex.exp (z * x)

private abbrev expComboDeriv2Fun (z a b : ℂ) (x : ℝ) : ℂ :=
  z * (b * Complex.exp (z * x) - a * Complex.exp (-z * x))

private def expCombo2 {L : ℝ} (hL : 0 < L) (z a b : ℂ) : H1R2 L :=
  h1r2OfDeriv hL (f := expCombo2Fun z a b) (f' := expComboDeriv2Fun z a b)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ (((hasDerivAt_cexp_r (-z) x).const_mul a).fun_add
      ((hasDerivAt_cexp_r z x).const_mul b)).congr_deriv (by ring))
    (memLp_cont_Ioo (by fun_prop))

private def expComboDeriv2 {L : ℝ} (hL : 0 < L) (z a b : ℂ) : H1R2 L :=
  h1r2OfDeriv hL (f := expComboDeriv2Fun z a b)
    (f' := fun x ↦ (z ^ 2) * expCombo2Fun z a b x)
    (Continuous.continuousOn (by fun_prop))
    (fun x _ ↦ ((((hasDerivAt_cexp_r z x).const_mul b).fun_sub
      ((hasDerivAt_cexp_r (-z) x).const_mul a)).const_mul z).congr_deriv (by ring))
    (memLp_cont_Ioo (by fun_prop))

private theorem expCombo2_coeFn_val {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    ((H1R2.valL L (expCombo2 hL z a b) : L2R2 L) : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      expCombo2Fun z a b :=
  h1r2OfDeriv_coeFn_val hL _ _ _

private theorem expCombo2_traceZero {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expCombo2 hL z a b).traceZero = a + b := by
  rw [expCombo2, h1r2OfDeriv_traceZero]; dsimp only [expCombo2Fun]; simp

private theorem expCombo2_traceL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expCombo2 hL z a b).traceL = a * Complex.exp (-z * L) + b * Complex.exp (z * L) :=
  h1r2OfDeriv_traceL hL _ _ _

private theorem expCombo2_deriv {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expCombo2 hL z a b).deriv = (expComboDeriv2 hL z a b).val := by
  rw [← H1R2.derivL_apply, ← H1R2.valL_apply, expCombo2, h1r2OfDeriv_deriv, expComboDeriv2]
  exact Lp.ext <| (MemLp.coeFn_toLp _).trans (h1r2OfDeriv_coeFn_val ..).symm

private theorem expComboDeriv2_traceZero {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboDeriv2 hL z a b).traceZero = z * (b - a) := by
  rw [expComboDeriv2, h1r2OfDeriv_traceZero]; dsimp only [expComboDeriv2Fun]; simp

private theorem expComboDeriv2_traceL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboDeriv2 hL z a b).traceL =
      z * (b * Complex.exp (z * L) - a * Complex.exp (-z * L)) :=
  h1r2OfDeriv_traceL hL _ _ _

private theorem expComboDeriv2_deriv {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    (expComboDeriv2 hL z a b).deriv = (z ^ 2) • (expCombo2 hL z a b).val := by
  rw [← H1R2.derivL_apply, ← H1R2.valL_apply, expComboDeriv2, h1r2OfDeriv_deriv]
  have hae : (fun x ↦ z ^ 2 * expCombo2Fun z a b x) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ (z ^ 2 • (H1R2.valL L (expCombo2 hL z a b) : ℝ → ℂ)) x := by
    filter_upwards [expCombo2_coeFn_val hL z a b] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx]
  exact Lp.ext <| (MemLp.coeFn_toLp _).trans <|
    hae.trans (Lp.coeFn_smul (E := ℂ) (p := 2) (z ^ 2) _).symm

private theorem expCombo2_eq_add {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    expCombo2 hL z a b = a • expCombo2 hL z 1 0 + b • expCombo2 hL z 0 1 := by
  refine EdgeHm.ext_one <| Lp.ext ?_
  rw [EdgeHm.val_add, EdgeHm.val_smul, EdgeHm.val_smul, ← H1R2.valL_apply, ← H1R2.valL_apply,
    ← H1R2.valL_apply]
  refine (expCombo2_coeFn_val hL z a b).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_add (E := ℂ) (p := 2) _ _).symm
  refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) a _).add
    (Lp.coeFn_smul (E := ℂ) (p := 2) b _)).symm
  refine EventuallyEq.trans ?_ (((expCombo2_coeFn_val hL z 1 0).const_smul a).add
    ((expCombo2_coeFn_val hL z 0 1).const_smul b)).symm
  filter_upwards with x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem expComboDeriv2_eq_add {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    expComboDeriv2 hL z a b = (z * b) • expCombo2 hL z 0 1 - (z * a) • expCombo2 hL z 1 0 := by
  refine EdgeHm.ext_one <| Lp.ext ?_
  rw [EdgeHm.val_sub, EdgeHm.val_smul, EdgeHm.val_smul, ← H1R2.valL_apply, ← H1R2.valL_apply,
    ← H1R2.valL_apply]
  refine (h1r2OfDeriv_coeFn_val hL _ _ _).trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_sub (E := ℂ) (p := 2) _ _).symm
  refine EventuallyEq.trans ?_ ((Lp.coeFn_smul (E := ℂ) (p := 2) (z * b) _).sub
    (Lp.coeFn_smul (E := ℂ) (p := 2) (z * a) _)).symm
  refine EventuallyEq.trans ?_ (((expCombo2_coeFn_val hL z 0 1).const_smul (z * b)).sub
    ((expCombo2_coeFn_val hL z 1 0).const_smul (z * a))).symm
  filter_upwards with x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem norm_expR1_val {z : ℂ} (hz : z.re < 0) :
    ‖(H1R1.exp z hz).val‖ = 1 / Real.sqrt (2 * |z.re|) := by
  have hr : 0 < 2 * |z.re| := mul_pos two_pos (abs_pos.2 hz.ne)
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hI : ⟪(H1R1.exp z hz).val, (H1R1.exp z hz).val⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), ⟪((H1R1.exp z hz).val : ℝ → ℂ) x,
        ((H1R1.exp z hz).val : ℝ → ℂ) x⟫_ℂ := L2.inner_def _ _
  have hint_in : IntegrableOn (fun x ↦ ⟪((H1R1.exp z hz).val : ℝ → ℂ) x,
      ((H1R1.exp z hz).val : ℝ → ℂ) x⟫_ℂ) (Ioi (0 : ℝ)) :=
    L2.integrable_inner _ _
  rw [div_pow, one_pow, Real.sq_sqrt hr.le, norm_sq_eq_re_inner (𝕜 := ℂ), hI,
    ← integral_re hint_in]
  have hae : ((H1R1.exp z hz).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ Complex.exp (z * x) := H1R1.coeFn_exp_val z hz
  have hcongr : ∫ x in Ioi (0 : ℝ), RCLike.re ⟪((H1R1.exp z hz).val : ℝ → ℂ) x,
      ((H1R1.exp z hz).val : ℝ → ℂ) x⟫_ℂ =
      ∫ x in Ioi (0 : ℝ), Real.exp (2 * z.re * x) := by
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).1 hae] with x hx hmem
    rw [hx hmem, inner_self_eq_norm_sq, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_nat_mul]
    ring_nf
  rw [hcongr, integral_exp_mul_Ioi (by linarith : 2 * z.re < 0) 0, abs_of_neg hz]
  simp [div_eq_mul_inv]

private theorem norm_expPos2_val_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.re < 0) :
    ‖(expCombo2 hL z 0 1).val‖ ≤ 1 / Real.sqrt (2 * |z.re|) := by
  have hr : 0 < 2 * |z.re| := mul_pos two_pos (abs_pos.2 hz.ne)
  refine le_of_sq_le_sq ?_ (by positivity)
  have hI : ⟪(expCombo2 hL z 0 1).val, (expCombo2 hL z 0 1).val⟫_ℂ =
      ∫ x in Ioo (0 : ℝ) L, ⟪((expCombo2 hL z 0 1).val : ℝ → ℂ) x,
        ((expCombo2 hL z 0 1).val : ℝ → ℂ) x⟫_ℂ := L2.inner_def _ _
  have hint_in : IntegrableOn (fun x ↦ ⟪((expCombo2 hL z 0 1).val : ℝ → ℂ) x,
      ((expCombo2 hL z 0 1).val : ℝ → ℂ) x⟫_ℂ) (Ioo (0 : ℝ) L) :=
    L2.integrable_inner _ _
  rw [div_pow, one_pow, Real.sq_sqrt hr.le, norm_sq_eq_re_inner (𝕜 := ℂ), hI,
    ← integral_re hint_in]
  have hae : ((expCombo2 hL z 0 1).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Complex.exp (z * x) := by
    rw [← H1R2.valL_apply]
    exact (expCombo2_coeFn_val hL z 0 1).trans (.of_forall fun x ↦ by
      dsimp only [expCombo2Fun]; ring)
  have hcongr : ∫ x in Ioo (0 : ℝ) L, RCLike.re ⟪((expCombo2 hL z 0 1).val : ℝ → ℂ) x,
      ((expCombo2 hL z 0 1).val : ℝ → ℂ) x⟫_ℂ =
      ∫ x in Ioo (0 : ℝ) L, Real.exp (2 * z.re * x) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae] with x hx hmem
    rw [hx hmem, inner_self_eq_norm_sq, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Real.exp_nat_mul]
    ring_nf
  rw [hcongr]
  have hmono : ∫ x in Ioo (0 : ℝ) L, Real.exp (2 * z.re * x) ≤
      ∫ x in Ioi (0 : ℝ), Real.exp (2 * z.re * x) :=
    setIntegral_mono_set (integrableOn_exp_mul_Ioi (by linarith : 2 * z.re < 0) 0)
      (.of_forall fun _ ↦ (Real.exp_pos _).le) Ioo_subset_Ioi_self.eventuallySubset
  refine hmono.trans_eq ?_
  rw [integral_exp_mul_Ioi (by linarith : 2 * z.re < 0) 0, abs_of_neg hz]
  simp [div_eq_mul_inv]

private theorem norm_expNeg2_val_le {L : ℝ} (hL : 0 < L) {z : ℂ} (hz : z.re < 0) :
    ‖(expCombo2 hL z 1 0).val‖ ≤ Real.sqrt L * Real.exp (|z.re| * L) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have hI : ⟪(expCombo2 hL z 1 0).val, (expCombo2 hL z 1 0).val⟫_ℂ =
      ∫ x in Ioo (0 : ℝ) L, ⟪((expCombo2 hL z 1 0).val : ℝ → ℂ) x,
        ((expCombo2 hL z 1 0).val : ℝ → ℂ) x⟫_ℂ := L2.inner_def _ _
  have hint_in : IntegrableOn (fun x ↦ ⟪((expCombo2 hL z 1 0).val : ℝ → ℂ) x,
      ((expCombo2 hL z 1 0).val : ℝ → ℂ) x⟫_ℂ) (Ioo (0 : ℝ) L) :=
    L2.integrable_inner _ _
  rw [mul_pow, Real.sq_sqrt hL.le, ← Real.exp_nat_mul, norm_sq_eq_re_inner (𝕜 := ℂ), hI,
    ← integral_re hint_in]
  have hae : ((expCombo2 hL z 1 0).val : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)]
      fun x ↦ Complex.exp (-z * x) := by
    rw [← H1R2.valL_apply]
    exact (expCombo2_coeFn_val hL z 1 0).trans (.of_forall fun x ↦ by
      dsimp only [expCombo2Fun]; ring)
  have hcongr : ∫ x in Ioo (0 : ℝ) L, RCLike.re ⟪((expCombo2 hL z 1 0).val : ℝ → ℂ) x,
      ((expCombo2 hL z 1 0).val : ℝ → ℂ) x⟫_ℂ =
      ∫ x in Ioo (0 : ℝ) L, Real.exp (2 * |z.re| * x) := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hae] with x hx hmem
    rw [hx hmem, inner_self_eq_norm_sq, Complex.norm_exp, Complex.mul_re,
      Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← Real.exp_nat_mul, abs_of_neg hz]
    ring_nf
  rw [hcongr]
  have hle : ∫ x in Ioo (0 : ℝ) L, Real.exp (2 * |z.re| * x) ≤
      ∫ _ in Ioo (0 : ℝ) L, Real.exp (2 * (|z.re| * L)) := by
    refine setIntegral_mono_on
      ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (integrableOn_const (by simp)) measurableSet_Ioo fun x hx ↦ ?_
    exact Real.exp_le_exp.2 (by nlinarith [abs_nonneg z.re, hx.2])
  refine hle.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hL.le, sub_zero]
  ring_nf

private theorem h1r1_t0_add (a b : H1R1) : (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r1_t0_smul (c : ℂ) (a : H1R1) : (c • a).traceZero = c * a.traceZero := by
  change DotH1R1.traceZero (H1R1.toDotH1 (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_t0_add {L : ℝ} (a b : H1R2 L) :
    (a + b).traceZero = a.traceZero + b.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_t0_smul {L : ℝ} (c : ℂ) (a : H1R2 L) :
    (c • a).traceZero = c * a.traceZero := by
  change DotH1R2.traceZero L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl
private theorem h1r2_tL_add {L : ℝ} (a b : H1R2 L) : (a + b).traceL = a.traceL + b.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (a + b)) = _; rw [map_add, map_add]; rfl
private theorem h1r2_tL_smul {L : ℝ} (c : ℂ) (a : H1R2 L) : (c • a).traceL = c * a.traceL := by
  change DotH1R2.traceL L (H1R2.toDotH1 L (c • a)) = _; rw [map_smul, map_smul]; rfl

private theorem norm_convH2R1_deriv_le (z : ℂ) (hz : z.re < 0) (f₁ : L2R1) :
    ‖(convH2R1 z hz f₁).deriv‖ ≤ (2 / |z.re|) * ‖f₁‖ := by
  let t1 : L2R1 := (-z) • convKzR1L2 z hz f₁
  let t2 : L2R1 := (memLp_volterraExp_R1 z hz f₁).toLp (volterraExp z f₁)
  have heq : (convH2R1 z hz f₁).deriv = t1 + t2 := by
    refine Lp.ext ?_
    have hrep := H1R1.ae_eq_contRep (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f₁))
    rw [EdgeHm.derivHmOne_val] at hrep
    have ht1 : (t1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] fun x ↦ -z * convKzR1 z f₁ x :=
      (Lp.coeFn_smul (-z) (convKzR1L2 z hz f₁)).trans
        ((coeFn_convKzR1L2 z hz f₁).const_smul (-z))
    have ht2 : (t2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] volterraExp z f₁ :=
      (memLp_volterraExp_R1 z hz f₁).coeFn_toLp
    filter_upwards [hrep, ae_restrict_mem isOpen_Ioi.measurableSet,
      (Lp.coeFn_add t1 t2).trans (ht1.add ht2)] with x hr hx hadd
    have hcr := convH2R1_derivHmOne_contRep_left z hz f₁ hx.le
    rw [← volterraExp_apply] at hcr
    rw [hr, hcr]
    exact hadd.symm
  rw [heq]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 : ‖t1‖ ≤ (1 / |z.re|) * ‖f₁‖ := by
    dsimp only [t1]
    rw [norm_smul, norm_neg]
    refine (mul_le_mul_of_nonneg_left
      (norm_convKzR1L2_le z hz f₁) (norm_nonneg z)).trans_eq ?_
    field_simp [norm_ne_zero_iff.2 hz0]
  have h2 : ‖t2‖ ≤ (1 / |z.re|) * ‖f₁‖ := norm_volterraExp_R1_le z hz f₁
  calc
    ‖t1 + t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_add_le t1 t2
    _ ≤ (1 / |z.re|) * ‖f₁‖ + (1 / |z.re|) * ‖f₁‖ := add_le_add h1 h2
    _ = (2 / |z.re|) * ‖f₁‖ := by ring

private theorem norm_convH2R2_deriv_le {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f₂ : L2R2 L) :
    ‖(convH2R2 hL z hz f₂).deriv‖ ≤ (2 / |z.re|) * ‖f₂‖ := by
  let t1 : L2R2 L := (-z) • convKzR2L2 hL z hz f₂
  let t2 : L2R2 L := (memLp_volterraExp_R2 z hz f₂).toLp (volterraExp z f₂)
  have heq : (convH2R2 hL z hz f₂).deriv = t1 + t2 := by
    refine Lp.ext ?_
    have hrep := H1R2.ae_eq_contRep hL (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f₂))
    rw [EdgeHm.derivHmOne_val] at hrep
    have ht1 : (t1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] fun x ↦ -z * convKzR2 L z f₂ x :=
      (Lp.coeFn_smul (-z) (convKzR2L2 hL z hz f₂)).trans
        ((coeFn_convKzR2L2 hL z hz f₂).const_smul (-z))
    have ht2 : (t2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 L)] volterraExp z f₂ :=
      (memLp_volterraExp_R2 z hz f₂).coeFn_toLp
    filter_upwards [hrep, ae_restrict_mem isOpen_Ioo.measurableSet,
      (Lp.coeFn_add t1 t2).trans (ht1.add ht2)] with x hr hx hadd
    have hcr := convH2R2_derivHmOne_contRep_left hL z hz f₂ (Ioo_subset_Icc_self hx)
    rw [← volterraExp_apply] at hcr
    rw [hr, hcr]
    exact hadd.symm
  rw [heq]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have h1 : ‖t1‖ ≤ (1 / |z.re|) * ‖f₂‖ := by
    dsimp only [t1]
    rw [norm_smul, norm_neg]
    refine (mul_le_mul_of_nonneg_left
      (norm_convKzR2L2_le hL z hz f₂) (norm_nonneg z)).trans_eq ?_
    field_simp [norm_ne_zero_iff.2 hz0]
  have h2 : ‖t2‖ ≤ (1 / |z.re|) * ‖f₂‖ := norm_volterraExp_R2_le z hz f₂
  calc
    ‖t1 + t2‖ ≤ ‖t1‖ + ‖t2‖ := norm_add_le t1 t2
    _ ≤ (1 / |z.re|) * ‖f₂‖ + (1 / |z.re|) * ‖f₂‖ := add_le_add h1 h2
    _ = (2 / |z.re|) * ‖f₂‖ := by ring

/-! ### 2. Explicit Solution of $(\mathcal{A}_\alpha - z) U = F$ and Thm. 3.6 (`\label{resolv}`) -/

private def resolventLeftConst (α L M : ℝ) : ℝ :=
  2 * leftCoeffBoundConst α L M *
    (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) * (2 + Real.exp (M * L)) +
    12 * (8 + 4 * α)

private theorem resolventLeftConst_pos {α L M : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hM : 0 < M) :
    0 < resolventLeftConst α L M := by
  have hK := leftCoeffBoundConst_nonneg (L := L) (M := M) hα
  dsimp only [resolventLeftConst]
  have hpos1 : 0 ≤ 2 * leftCoeffBoundConst α L M *
      (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) * (2 + Real.exp (M * L)) := by
    positivity
  linarith

private theorem sq_sum4_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ (a + b + c + d) ^ 2 := by
  nlinarith

private structure LeftSolutionData (α L : ℝ) [Fact (0 < L)] (z : ℂ) (F : EnergySpace L) where
  u : HatH1Graph L
  vH : H1Graph L
  u1' : H1R1
  u2' : H1R2 L
  h1 : u1'.val = (HatH1Graph.derivLM L u).edge1
  h2 : u2'.val = (HatH1Graph.derivLM L u).edge2
  hTrans : TransmissionCond α u1' u2' vH
  eq_F : EnergySpace.mk (H1Graph.toHatH1 L vH)
    (L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2')) -
    z • EnergySpace.mk u (H1Graph.toL2L L vH) = F
  norm_le : ∀ {M : ℝ}, 0 < M → ‖z‖ ≤ M →
    ‖EnergySpace.mk u (H1Graph.toL2L L vH)‖ ≤
      (resolventLeftConst α L M / (|z.re| * mathbbH α L z)) * ‖F‖

private theorem toL2L_edge1_l {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge1 = H1R1.valL x.edge1 :=
  (H1Graph.toL2L_edge1 x).trans (H1R1.valL_apply x.edge1).symm

private theorem toL2L_edge2_l {L : ℝ} (x : H1Graph L) :
    (H1Graph.toL2L L x).edge2 = H1R2.valL L x.edge2 :=
  (H1Graph.toL2L_edge2 x).trans (H1R2.valL_apply x.edge2).symm

private theorem derivL2L_edge1_l {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge1 = H1R1.derivL x.edge1 :=
  (H1Graph.derivL2L_edge1 x).trans (H1R1.derivL_apply x.edge1).symm

private theorem derivL2L_edge2_l {L : ℝ} (x : H1Graph L) :
    (H1Graph.derivL2L L x).edge2 = H1R2.derivL L x.edge2 :=
  (H1Graph.derivL2L_edge2 x).trans (H1R2.derivL_apply x.edge2).symm

private theorem h1r1_exp_derivL_l (z : ℂ) (hz : z.re < 0) :
    H1R1.derivL (H1R1.exp z hz) = z • H1R1.valL (H1R1.exp z hz) :=
  (H1R1.derivL_apply _).trans <| (H1R1.exp_deriv z hz).trans <|
    congrArg (z • ·) (H1R1.valL_apply _).symm

private theorem expCombo2_derivL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    H1R2.derivL L (expCombo2 hL z a b) = H1R2.valL L (expComboDeriv2 hL z a b) :=
  (H1R2.derivL_apply _).trans <| (expCombo2_deriv hL z a b).trans (H1R2.valL_apply _).symm

private theorem expComboDeriv2_derivL {L : ℝ} (hL : 0 < L) (z a b : ℂ) :
    H1R2.derivL L (expComboDeriv2 hL z a b) = (z ^ 2) • H1R2.valL L (expCombo2 hL z a b) :=
  (H1R2.derivL_apply _).trans <| (expComboDeriv2_deriv hL z a b).trans <|
    congrArg (z ^ 2 • ·) (H1R2.valL_apply _).symm

private theorem convH2R1_toHmOne_derivL (z : ℂ) (hz : z.re < 0) (f : L2R1) :
    H1R1.derivL (EdgeHm.toHmOne edgeR1 (convH2R1 z hz f)) =
      H1R1.valL (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f)) :=
  (H1R1.derivL_apply _).trans <| (EdgeHm.toHmOne_deriv ..).trans <|
    (EdgeHm.derivHmOne_val ..).symm.trans (H1R1.valL_apply _).symm

private theorem convH2R1_derivHmOne_derivL (z : ℂ) (hz : z.re < 0) (f : L2R1) :
    H1R1.derivL (EdgeHm.derivHmOne edgeR1 (convH2R1 z hz f)) =
      (z ^ 2) • H1R1.valL (EdgeHm.toHmOne edgeR1 (convH2R1 z hz f)) + f := by
  rw [H1R1.derivL_apply, H1R1.valL_apply, EdgeHm.derivHmOne_deriv, EdgeHm.toHmOne_val]
  exact (convH2R1_iterDeriv_two z hz f).trans (by rw [convH2R1_val])

private theorem convH2R2_toHmOne_derivL {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0)
    (f : L2R2 L) :
    H1R2.derivL L (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f)) =
      H1R2.valL L (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f)) :=
  (H1R2.derivL_apply _).trans <| (EdgeHm.toHmOne_deriv ..).trans <|
    (EdgeHm.derivHmOne_val ..).symm.trans (H1R2.valL_apply _).symm

private theorem convH2R2_derivHmOne_derivL {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0)
    (f : L2R2 L) :
    H1R2.derivL L (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hz f)) =
      (z ^ 2) • H1R2.valL L (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f)) + f := by
  rw [H1R2.derivL_apply, H1R2.valL_apply, EdgeHm.derivHmOne_deriv, EdgeHm.toHmOne_val]
  exact (convH2R2_iterDeriv_two hL z hz f).trans (by rw [convH2R2_val])

private theorem norm_smul_convH2R1_le (z : ℂ) (hz : z.re < 0) (f : L2R1) :
    ‖z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hz f)).val‖ ≤ (1 / |z.re|) * ‖f‖ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [norm_smul, EdgeHm.toHmOne_val, convH2R1_val]
  exact (mul_le_mul_of_nonneg_left (norm_convKzR1L2_le z hz f) (norm_nonneg z)).trans_eq
    (by field_simp [norm_ne_zero_iff.2 hz0])

private theorem norm_smul_convH2R2_le {L : ℝ} (hL : 0 < L) (z : ℂ) (hz : z.re < 0) (f : L2R2 L) :
    ‖z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hz f)).val‖ ≤ (1 / |z.re|) * ‖f‖ := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  rw [norm_smul, EdgeHm.toHmOne_val, convH2R2_val]
  exact (mul_le_mul_of_nonneg_left (norm_convKzR2L2_le hL z hz f) (norm_nonneg z)).trans_eq
    (by field_simp [norm_ne_zero_iff.2 hz0])

private theorem norm_leftExpTerms_le {α L M : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hM : 0 < M)
    {z : ℂ} (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) (tb tgp tgm : ℂ) (fn : ℝ)
    (hfn : 0 ≤ fn) (htb : ‖tb‖ ≤ fn / (‖z‖ * Real.sqrt (2 * |z.re|)))
    (htgp : ‖tgp‖ ≤ fn / (‖z‖ * Real.sqrt (2 * |z.re|)))
    (htgm : ‖tgm‖ ≤ Real.exp (M * L) * fn / (‖z‖ * Real.sqrt (2 * |z.re|))) :
    let c := computeLeftCoeffs α L z tb tgp tgm
    ‖z‖ * ‖c.A‖ * ‖(H1R1.exp z (mem_leftHalfPlaneReg_iff.1 hz).1).val‖ +
      ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
      ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ ≤
      (leftCoeffBoundConst α L M * (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) *
        (2 + Real.exp (M * L)) / (|z.re| * mathbbH α L z)) * fn := by
  intro c
  have hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre
  have hzr_pos : 0 < |z.re| := abs_pos.2 hzre.ne
  have hzn_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hsqrt_pos : 0 < Real.sqrt (2 * |z.re|) := Real.sqrt_pos.2 (mul_pos two_pos hzr_pos)
  have hzr_le_M : |z.re| ≤ M := (Complex.abs_re_le_norm z).trans hzM
  have hexp_le : Real.exp (|z.re| * L) ≤ Real.exp (M * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hzr_le_M hL.le)
  have hHz_pos : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα hz
  have hK_nonneg : 0 ≤ leftCoeffBoundConst α L M := leftCoeffBoundConst_nonneg hα
  have hc_sum : ‖c.A‖ + ‖c.B‖ + ‖c.C‖ ≤ (leftCoeffBoundConst α L M / mathbbH α L z) *
      ((2 + Real.exp (M * L)) * fn / (‖z‖ * Real.sqrt (2 * |z.re|))) := by
    refine (norm_computeLeftCoeffs_le hL hα hM hz hzM tb tgp tgm).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hK_nonneg hHz_pos.le))
    have h1 : ‖tgp‖ + ‖tgm‖ + ‖tb‖ ≤ fn / (‖z‖ * Real.sqrt (2 * |z.re|)) +
        Real.exp (M * L) * fn / (‖z‖ * Real.sqrt (2 * |z.re|)) +
        fn / (‖z‖ * Real.sqrt (2 * |z.re|)) := add_le_add (add_le_add htgp htgm) htb
    exact h1.trans_eq (by ring)
  have hne1 : ‖(H1R1.exp z hzre).val‖ ≤ 1 / Real.sqrt (2 * |z.re|) := (norm_expR1_val hzre).le
  have hne2 : ‖(expCombo2 hL z 0 1).val‖ ≤ 1 / Real.sqrt (2 * |z.re|) :=
    norm_expPos2_val_le hL hzre
  have hne3 : ‖(expCombo2 hL z 1 0).val‖ ≤ Real.sqrt L * Real.exp (M * L) :=
    (norm_expNeg2_val_le hL hzre).trans (mul_le_mul_of_nonneg_left hexp_le (Real.sqrt_nonneg L))
  have h1s : ‖z‖ * (‖c.A‖ + ‖c.B‖) * (1 / Real.sqrt (2 * |z.re|)) ≤
      ‖z‖ * (‖c.A‖ + ‖c.B‖ + ‖c.C‖) * (1 / Real.sqrt (2 * |z.re|)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg c.C)) hzn_pos.le)
      (by positivity)
  have h2s : ‖z‖ * ‖c.C‖ * (Real.sqrt L * Real.exp (M * L)) ≤
      ‖z‖ * (‖c.A‖ + ‖c.B‖ + ‖c.C‖) * (Real.sqrt L * Real.exp (M * L)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg (norm_nonneg c.A) (norm_nonneg c.B))) hzn_pos.le)
      (by positivity)
  have hstep1 : ‖z‖ * (‖c.A‖ + ‖c.B‖) * (1 / Real.sqrt (2 * |z.re|)) +
      ‖z‖ * ‖c.C‖ * (Real.sqrt L * Real.exp (M * L)) ≤
      ‖z‖ * (‖c.A‖ + ‖c.B‖ + ‖c.C‖) *
        (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) :=
    (add_le_add h1s h2s).trans_eq (by ring)
  have ha1 : ‖z‖ * ‖c.A‖ * ‖(H1R1.exp z hzre).val‖ ≤
      ‖z‖ * ‖c.A‖ * (1 / Real.sqrt (2 * |z.re|)) := by gcongr
  have ha2 : ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ ≤
      ‖z‖ * ‖c.B‖ * (1 / Real.sqrt (2 * |z.re|)) := by gcongr
  have ha3 : ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ ≤
      ‖z‖ * ‖c.C‖ * (Real.sqrt L * Real.exp (M * L)) := by gcongr
  have hle1 : ‖z‖ * ‖c.A‖ * ‖(H1R1.exp z hzre).val‖ +
      ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
      ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ ≤
      ‖z‖ * (‖c.A‖ + ‖c.B‖ + ‖c.C‖) *
        (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) :=
    ((add_le_add (add_le_add ha1 ha2) ha3).trans_eq (by ring)).trans hstep1
  have hfac : (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) /
      (‖z‖ * Real.sqrt (2 * |z.re|)) ≤
      (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) / (‖z‖ * |z.re|) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) * (‖z‖ * |z.re|) =
        ‖z‖ * (|z.re| / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L) * |z.re|) := by
      ring
    have h2 : (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) *
        (‖z‖ * Real.sqrt (2 * |z.re|)) =
        ‖z‖ * (Real.sqrt (2 * |z.re|) +
          Real.sqrt L * Real.exp (M * L) * (Real.sqrt M * Real.sqrt (2 * |z.re|))) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg z)
    · rw [div_le_iff₀ hsqrt_pos, ← Real.sqrt_mul (by positivity),
        show 2 * |z.re| * (2 * |z.re|) = (2 * |z.re|) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      linarith
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.sqrt_mul hM.le]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hK_H : 0 ≤ leftCoeffBoundConst α L M / mathbbH α L z := div_nonneg hK_nonneg hHz_pos.le
  calc
    ‖z‖ * ‖c.A‖ * ‖(H1R1.exp z hzre).val‖ + ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
        ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖
        ≤ ‖z‖ * (‖c.A‖ + ‖c.B‖ + ‖c.C‖) *
            (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) := hle1
    _ ≤ ‖z‖ * ((leftCoeffBoundConst α L M / mathbbH α L z) *
            ((2 + Real.exp (M * L)) * fn / (‖z‖ * Real.sqrt (2 * |z.re|)))) *
            (1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) := by gcongr
    _ = (leftCoeffBoundConst α L M / mathbbH α L z) * (2 + Real.exp (M * L)) * fn * ‖z‖ *
          ((1 / Real.sqrt (2 * |z.re|) + Real.sqrt L * Real.exp (M * L)) /
            (‖z‖ * Real.sqrt (2 * |z.re|))) := by ring
    _ ≤ (leftCoeffBoundConst α L M / mathbbH α L z) * (2 + Real.exp (M * L)) * fn * ‖z‖ *
          ((1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) / (‖z‖ * |z.re|)) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (leftCoeffBoundConst α L M * (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) *
          (2 + Real.exp (M * L)) / (|z.re| * mathbbH α L z)) * fn := by
          field_simp [hzn_pos.ne', hzr_pos.ne', hHz_pos.ne']

private theorem buildLeftNormBound {α L M : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) (hM : 0 < M) {z : ℂ}
    (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) (F : EnergySpace L)
    (u : HatH1Graph L) (vH : H1Graph L) (v1 : H1R1) (v2 : H1R2 L) (u1' : H1R1) (u2' : H1R2 L)
    (hvH1 : vH.edge1 = v1) (hvH2 : vH.edge2 = v2)
    (h1eq : u1'.val = (HatH1Graph.derivLM L u).edge1)
    (h2eq : u2'.val = (HatH1Graph.derivLM L u).edge2)
    (hv1eq : let hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
      let f1' := (HatH1Graph.derivLM L F.first).edge1
      let f2' := (HatH1Graph.derivLM L F.first).edge2
      let h1 := F.second.edge1
      let h2 := F.second.edge2
      let tb := betaOp z h1 - betaOp z f1'
      let tgp := gammaPlus L z h2 - gammaPlus L z f2'
      let tgm := gammaMinus L z h2 + gammaMinus L z f2'
      let c := computeLeftCoeffs α L z tb tgp tgm
      v1 = (z * c.A) • H1R1.exp z hzre +
        z • EdgeHm.toHmOne edgeR1 (convH2R1 z hzre h1) +
        EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre f1'))
    (hv2eq : let hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
      let f1' := (HatH1Graph.derivLM L F.first).edge1
      let f2' := (HatH1Graph.derivLM L F.first).edge2
      let h1 := F.second.edge1
      let h2 := F.second.edge2
      let tb := betaOp z h1 - betaOp z f1'
      let tgp := gammaPlus L z h2 - gammaPlus L z f2'
      let tgm := gammaMinus L z h2 + gammaMinus L z f2'
      let c := computeLeftCoeffs α L z tb tgp tgm
      v2 = z • expCombo2 Fact.out z c.C c.B +
        z • EdgeHm.toHmOne (edgeR2 L) (convH2R2 Fact.out z hzre h2) +
        EdgeHm.derivHmOne (edgeR2 L) (convH2R2 Fact.out z hzre f2'))
    (hu1eq : let hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
      let f1' := (HatH1Graph.derivLM L F.first).edge1
      let f2' := (HatH1Graph.derivLM L F.first).edge2
      let h1 := F.second.edge1
      let h2 := F.second.edge2
      let tb := betaOp z h1 - betaOp z f1'
      let tgp := gammaPlus L z h2 - gammaPlus L z f2'
      let tgm := gammaMinus L z h2 + gammaMinus L z f2'
      let c := computeLeftCoeffs α L z tb tgp tgm
      u1' = (z * c.A) • H1R1.exp z hzre +
        EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre h1) +
        z • EdgeHm.toHmOne edgeR1 (convH2R1 z hzre f1'))
    (hu2eq : let hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
      let f1' := (HatH1Graph.derivLM L F.first).edge1
      let f2' := (HatH1Graph.derivLM L F.first).edge2
      let h1 := F.second.edge1
      let h2 := F.second.edge2
      let tb := betaOp z h1 - betaOp z f1'
      let tgp := gammaPlus L z h2 - gammaPlus L z f2'
      let tgm := gammaMinus L z h2 + gammaMinus L z f2'
      let c := computeLeftCoeffs α L z tb tgp tgm
      u2' = expComboDeriv2 Fact.out z c.C c.B +
        EdgeHm.derivHmOne (edgeR2 L) (convH2R2 Fact.out z hzre h2) +
        z • EdgeHm.toHmOne (edgeR2 L) (convH2R2 Fact.out z hzre f2')) :
    ‖EnergySpace.mk u (H1Graph.toL2L L vH)‖ ≤
      (resolventLeftConst α L M / (|z.re| * mathbbH α L z)) * ‖F‖ := by
  have hL : 0 < L := Fact.out
  have hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
  set f1' : L2R1 := (HatH1Graph.derivLM L F.first).edge1
  set f2' : L2R2 L := (HatH1Graph.derivLM L F.first).edge2
  set h1 : L2R1 := F.second.edge1
  set h2 : L2R2 L := F.second.edge2
  set tb : ℂ := betaOp z h1 - betaOp z f1'
  set tgp : ℂ := gammaPlus L z h2 - gammaPlus L z f2'
  set tgm : ℂ := gammaMinus L z h2 + gammaMinus L z f2'
  set c := computeLeftCoeffs α L z tb tgp tgm
  set eR1 : H1R1 := H1R1.exp z hzre
  have hnorm_f' : ‖HatH1Graph.derivLM L F.first‖ ≤ ‖F‖ := by
    rw [← HatH1Graph.derivLIE_apply L F.first]
    have h1n : ‖(HatH1Graph.derivLIE L F.first : zeroMeanL2GraphSubmodule L)‖ = ‖F.first‖ :=
      (HatH1Graph.derivLIE L).norm_map F.first
    change ‖((HatH1Graph.derivLIE L F.first : zeroMeanL2GraphSubmodule L) : L2Graph L)‖ ≤ ‖F‖
    rw [show ‖((HatH1Graph.derivLIE L F.first : zeroMeanL2GraphSubmodule L) : L2Graph L)‖ =
        ‖(HatH1Graph.derivLIE L F.first : zeroMeanL2GraphSubmodule L)‖ from rfl, h1n]
    exact le_of_sq_le_sq (by linarith [F.norm_sq_eq, sq_nonneg ‖F.second‖]) (norm_nonneg _)
  have hnorm_sec : ‖F.second‖ ≤ ‖F‖ :=
    le_of_sq_le_sq (by linarith [F.norm_sq_eq, sq_nonneg ‖F.first‖]) (norm_nonneg _)
  have hf1'_le : ‖f1'‖ ≤ ‖F‖ := (L2Graph.norm_edge1_le _).trans hnorm_f'
  have hf2'_le : ‖f2'‖ ≤ ‖F‖ := (L2Graph.norm_edge2_le _).trans hnorm_f'
  have hh1_le : ‖h1‖ ≤ ‖F‖ := (L2Graph.norm_edge1_le _).trans hnorm_sec
  have hh2_le : ‖h2‖ ≤ ‖F‖ := (L2Graph.norm_edge2_le _).trans hnorm_sec
  have hzr_pos : 0 < |z.re| := abs_pos.2 hzre.ne
  have htb_le : ‖tb‖ ≤ ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by
    have ha := (norm_betaOp_le z hzre h1).trans (div_le_div_of_nonneg_right hh1_le (by positivity))
    have hb := (norm_betaOp_le z hzre f1').trans
      (div_le_div_of_nonneg_right hf1'_le (by positivity))
    calc
      ‖tb‖ ≤ ‖betaOp z h1‖ + ‖betaOp z f1'‖ := norm_sub_le _ _
      _ ≤ ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) +
          ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := add_le_add ha hb
      _ = ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by ring
  have htgp_le : ‖tgp‖ ≤ ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by
    have ha := (norm_gammaPlus_le hL z hzre h2).trans
      (div_le_div_of_nonneg_right hh2_le (by positivity))
    have hb := (norm_gammaPlus_le hL z hzre f2').trans
      (div_le_div_of_nonneg_right hf2'_le (by positivity))
    calc
      ‖tgp‖ ≤ ‖gammaPlus L z h2‖ + ‖gammaPlus L z f2'‖ := norm_sub_le _ _
      _ ≤ ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) +
          ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := add_le_add ha hb
      _ = ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by ring
  have hexp_le : Real.exp (|z.re| * L) ≤ Real.exp (M * L) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm z).trans hzM) hL.le)
  have htgm_le : ‖tgm‖ ≤ Real.exp (M * L) * ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by
    have ha := (norm_gammaMinus_le hL z hzre h2).trans <|
      div_le_div_of_nonneg_right (mul_le_mul hexp_le hh2_le (norm_nonneg _) (by positivity))
        (by positivity)
    have hb := (norm_gammaMinus_le hL z hzre f2').trans <|
      div_le_div_of_nonneg_right (mul_le_mul hexp_le hf2'_le (norm_nonneg _) (by positivity))
        (by positivity)
    calc
      ‖tgm‖ ≤ ‖gammaMinus L z h2‖ + ‖gammaMinus L z f2'‖ := norm_add_le _ _
      _ ≤ Real.exp (M * L) * ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) +
          Real.exp (M * L) * ‖F‖ / (2 * ‖z‖ * Real.sqrt (2 * |z.re|)) := add_le_add ha hb
      _ = Real.exp (M * L) * ‖F‖ / (‖z‖ * Real.sqrt (2 * |z.re|)) := by ring
  have hzA_bd := norm_leftExpTerms_le hL hα hM hz hzM tb tgp tgm ‖F‖ (norm_nonneg F)
    htb_le htgp_le htgm_le
  have hH1_bd : ‖z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hzre h1)).val‖ ≤ (1 / |z.re|) * ‖F‖ :=
    (norm_smul_convH2R1_le z hzre h1).trans (mul_le_mul_of_nonneg_left hh1_le (by positivity))
  have hD1_bd : ‖z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hzre f1')).val‖ ≤ (1 / |z.re|) * ‖F‖ :=
    (norm_smul_convH2R1_le z hzre f1').trans (mul_le_mul_of_nonneg_left hf1'_le (by positivity))
  have hH2_bd : ‖z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val‖ ≤
      (1 / |z.re|) * ‖F‖ :=
    (norm_smul_convH2R2_le hL z hzre h2).trans (mul_le_mul_of_nonneg_left hh2_le (by positivity))
  have hD2_bd : ‖z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hzre f2')).val‖ ≤
      (1 / |z.re|) * ‖F‖ :=
    (norm_smul_convH2R2_le hL z hzre f2').trans (mul_le_mul_of_nonneg_left hf2'_le (by positivity))
  have hH1d_bd : ‖(EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre h1)).val‖ ≤ (2 / |z.re|) * ‖F‖ := by
    rw [EdgeHm.derivHmOne_val]
    exact (norm_convH2R1_deriv_le z hzre h1).trans
      (mul_le_mul_of_nonneg_left hh1_le (by positivity))
  have hD1d_bd : ‖(EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre f1')).val‖ ≤ (2 / |z.re|) * ‖F‖ := by
    rw [EdgeHm.derivHmOne_val]
    exact (norm_convH2R1_deriv_le z hzre f1').trans
      (mul_le_mul_of_nonneg_left hf1'_le (by positivity))
  have hH2d_bd : ‖(EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val‖ ≤
      (2 / |z.re|) * ‖F‖ := by
    rw [EdgeHm.derivHmOne_val]
    exact (norm_convH2R2_deriv_le hL z hzre h2).trans
      (mul_le_mul_of_nonneg_left hh2_le (by positivity))
  have hD2d_bd : ‖(EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hzre f2')).val‖ ≤
      (2 / |z.re|) * ‖F‖ := by
    rw [EdgeHm.derivHmOne_val]
    exact (norm_convH2R2_deriv_le hL z hzre f2').trans
      (mul_le_mul_of_nonneg_left hf2'_le (by positivity))
  have hv1_bd : ‖v1.val‖ ≤ ‖z‖ * ‖c.A‖ * ‖eR1.val‖ + (1 / |z.re|) * ‖F‖ + (2 / |z.re|) * ‖F‖ := by
    rw [hv1eq, EdgeHm.val_add, EdgeHm.val_add, EdgeHm.val_smul, EdgeHm.val_smul]
    have hn1 : ‖(z * c.A) • eR1.val‖ = ‖z‖ * ‖c.A‖ * ‖eR1.val‖ := by rw [norm_smul, norm_mul]
    linarith [norm_add_le ((z * c.A) • eR1.val +
        z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hzre h1)).val)
        (EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre f1')).val,
      norm_add_le ((z * c.A) • eR1.val) (z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hzre h1)).val)]
  have hu1_bd : ‖u1'.val‖ ≤ ‖z‖ * ‖c.A‖ * ‖eR1.val‖ + (2 / |z.re|) * ‖F‖ + (1 / |z.re|) * ‖F‖ := by
    rw [hu1eq, EdgeHm.val_add, EdgeHm.val_add, EdgeHm.val_smul, EdgeHm.val_smul]
    have hn1 : ‖(z * c.A) • eR1.val‖ = ‖z‖ * ‖c.A‖ * ‖eR1.val‖ := by rw [norm_smul, norm_mul]
    linarith [norm_add_le ((z * c.A) • eR1.val +
        (EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre h1)).val)
        (z • (EdgeHm.toHmOne edgeR1 (convH2R1 z hzre f1')).val),
      norm_add_le ((z * c.A) • eR1.val) (EdgeHm.derivHmOne edgeR1 (convH2R1 z hzre h1)).val]
  have hv2_bd : ‖v2.val‖ ≤ ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
      ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ + (1 / |z.re|) * ‖F‖ + (2 / |z.re|) * ‖F‖ := by
    rw [hv2eq, expCombo2_eq_add hL z c.C c.B, EdgeHm.val_add, EdgeHm.val_add, EdgeHm.val_smul,
      EdgeHm.val_add, EdgeHm.val_smul, EdgeHm.val_smul, EdgeHm.val_smul, smul_add, smul_smul,
      smul_smul]
    have hn1 : ‖(z * c.C) • (expCombo2 hL z 1 0).val‖ =
        ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ := by rw [norm_smul, norm_mul]
    have hn2 : ‖(z * c.B) • (expCombo2 hL z 0 1).val‖ =
        ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ := by rw [norm_smul, norm_mul]
    linarith [norm_add_le (((z * c.C) • (expCombo2 hL z 1 0).val +
        (z * c.B) • (expCombo2 hL z 0 1).val) +
        z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val)
        (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hzre f2')).val,
      norm_add_le ((z * c.C) • (expCombo2 hL z 1 0).val + (z * c.B) • (expCombo2 hL z 0 1).val)
        (z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val),
      norm_add_le ((z * c.C) • (expCombo2 hL z 1 0).val) ((z * c.B) • (expCombo2 hL z 0 1).val)]
  have hu2_bd : ‖u2'.val‖ ≤ ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
      ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ + (2 / |z.re|) * ‖F‖ + (1 / |z.re|) * ‖F‖ := by
    rw [hu2eq, expComboDeriv2_eq_add hL z c.C c.B, EdgeHm.val_add, EdgeHm.val_add, EdgeHm.val_sub,
      EdgeHm.val_smul, EdgeHm.val_smul, EdgeHm.val_smul]
    have hn1 : ‖(z * c.B) • (expCombo2 hL z 0 1).val‖ =
        ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ := by rw [norm_smul, norm_mul]
    have hn2 : ‖(z * c.C) • (expCombo2 hL z 1 0).val‖ =
        ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ := by rw [norm_smul, norm_mul]
    linarith [norm_add_le (((z * c.B) • (expCombo2 hL z 0 1).val -
        (z * c.C) • (expCombo2 hL z 1 0).val) +
        (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val)
        (z • (EdgeHm.toHmOne (edgeR2 L) (convH2R2 hL z hzre f2')).val),
      norm_add_le ((z * c.B) • (expCombo2 hL z 0 1).val - (z * c.C) • (expCombo2 hL z 1 0).val)
        (EdgeHm.derivHmOne (edgeR2 L) (convH2R2 hL z hzre h2)).val,
      norm_sub_le ((z * c.B) • (expCombo2 hL z 0 1).val) ((z * c.C) • (expCombo2 hL z 1 0).val)]
  have hsum4 : ‖u1'.val‖ + ‖u2'.val‖ + ‖v1.val‖ + ‖v2.val‖ ≤
      2 * (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
        ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖) + (12 / |z.re|) * ‖F‖ := by
    calc
      ‖u1'.val‖ + ‖u2'.val‖ + ‖v1.val‖ + ‖v2.val‖
          ≤ (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + (2 / |z.re|) * ‖F‖ + (1 / |z.re|) * ‖F‖) +
            (‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ + ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ +
              (2 / |z.re|) * ‖F‖ + (1 / |z.re|) * ‖F‖) +
            (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + (1 / |z.re|) * ‖F‖ + (2 / |z.re|) * ‖F‖) +
            (‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ + ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖ +
              (1 / |z.re|) * ‖F‖ + (2 / |z.re|) * ‖F‖) :=
            add_le_add (add_le_add (add_le_add hu1_bd hu2_bd) hv1_bd) hv2_bd
      _ = 2 * (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
            ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖) + (12 / |z.re|) * ‖F‖ := by ring
  have hU_le : ‖EnergySpace.mk u (H1Graph.toL2L L vH)‖ ≤
      ‖u1'.val‖ + ‖u2'.val‖ + ‖v1.val‖ + ‖v2.val‖ := by
    have h1sq : ‖u‖ ^ 2 = ‖u1'.val‖ ^ 2 + ‖u2'.val‖ ^ 2 := by
      rw [← (HatH1Graph.derivLIE L).norm_map u]
      have hde : ‖(HatH1Graph.derivLIE L u : zeroMeanL2GraphSubmodule L)‖ =
          ‖HatH1Graph.derivLM L u‖ := by
        change ‖((HatH1Graph.derivLIE L u : zeroMeanL2GraphSubmodule L) : L2Graph L)‖ = _
        rw [HatH1Graph.derivLIE_apply]
      rw [hde, L2Graph.norm_sq_eq, h1eq, h2eq]; rfl
    have h2sq : ‖H1Graph.toL2L L vH‖ ^ 2 = ‖v1.val‖ ^ 2 + ‖v2.val‖ ^ 2 := by
      rw [L2Graph.norm_sq_eq, H1Graph.toL2L_edge1, H1Graph.toL2L_edge2, hvH1, hvH2]; rfl
    have hUsq : ‖EnergySpace.mk u (H1Graph.toL2L L vH)‖ ^ 2 =
        ‖u1'.val‖ ^ 2 + ‖u2'.val‖ ^ 2 + ‖v1.val‖ ^ 2 + ‖v2.val‖ ^ 2 := by
      rw [EnergySpace.norm_sq_eq, EnergySpace.first_mk, EnergySpace.second_mk, h1sq, h2sq]; ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hUsq]
    exact sq_sum4_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hHz_pos : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα hz
  have hconv_bd : (12 / |z.re|) * ‖F‖ ≤ (12 * (8 + 4 * α) / (|z.re| * mathbbH α L z)) * ‖F‖ := by
    have hHb := mathbbH_le_bound hL hα hzre
    have h1 : 12 / |z.re| ≤ 12 * (8 + 4 * α) / (|z.re| * mathbbH α L z) := by
      rw [div_le_div_iff₀ hzr_pos (mul_pos hzr_pos hHz_pos)]
      have h2 := mul_le_mul_of_nonneg_left hHb (mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) hzr_pos.le)
      calc
        12 * (|z.re| * mathbbH α L z) = 12 * |z.re| * mathbbH α L z := by ring
        _ ≤ 12 * |z.re| * (8 + 4 * α) := h2
        _ = 12 * (8 + 4 * α) * |z.re| := by ring
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg F)
  have hbd2 : 2 * (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
      ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖) ≤
      ((2 * leftCoeffBoundConst α L M) * (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) *
        (2 + Real.exp (M * L)) / (|z.re| * mathbbH α L z)) * ‖F‖ :=
    (mul_le_mul_of_nonneg_left hzA_bd zero_le_two).trans_eq (by ring)
  calc
    ‖EnergySpace.mk u (H1Graph.toL2L L vH)‖
        ≤ ‖u1'.val‖ + ‖u2'.val‖ + ‖v1.val‖ + ‖v2.val‖ := hU_le
    _ ≤ 2 * (‖z‖ * ‖c.A‖ * ‖eR1.val‖ + ‖z‖ * ‖c.B‖ * ‖(expCombo2 hL z 0 1).val‖ +
          ‖z‖ * ‖c.C‖ * ‖(expCombo2 hL z 1 0).val‖) + (12 / |z.re|) * ‖F‖ := hsum4
    _ ≤ ((2 * leftCoeffBoundConst α L M) * (1 + Real.sqrt L * Real.exp (M * L) * Real.sqrt M) *
          (2 + Real.exp (M * L)) / (|z.re| * mathbbH α L z)) * ‖F‖ +
        (12 * (8 + 4 * α) / (|z.re| * mathbbH α L z)) * ‖F‖ := add_le_add hbd2 hconv_bd
    _ = (resolventLeftConst α L M / (|z.re| * mathbbH α L z)) * ‖F‖ := by
          rw [resolventLeftConst]; ring

private def buildLeftSolution {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ}
    (hz : z ∈ leftHalfPlaneReg α L) (F : EnergySpace L) : LeftSolutionData α L z F := by
  have hL : 0 < L := Fact.out
  have hzre : z.re < 0 := (mem_leftHalfPlaneReg_iff.1 hz).1
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzre
  set f1' : L2R1 := (HatH1Graph.derivLM L F.first).edge1
  set f2' : L2R2 L := (HatH1Graph.derivLM L F.first).edge2
  set h1 : L2R1 := F.second.edge1
  set h2 : L2R2 L := F.second.edge2
  set H1 : H2R1 := convH2R1 z hzre h1
  set D1 : H2R1 := convH2R1 z hzre f1'
  set H2 : H2R2 L := convH2R2 hL z hzre h2
  set D2 : H2R2 L := convH2R2 hL z hzre f2'
  set H1_0 : H1R1 := EdgeHm.toHmOne edgeR1 H1
  set H1_d : H1R1 := EdgeHm.derivHmOne edgeR1 H1
  set D1_0 : H1R1 := EdgeHm.toHmOne edgeR1 D1
  set D1_d : H1R1 := EdgeHm.derivHmOne edgeR1 D1
  set H2_0 : H1R2 L := EdgeHm.toHmOne (edgeR2 L) H2
  set H2_d : H1R2 L := EdgeHm.derivHmOne (edgeR2 L) H2
  set D2_0 : H1R2 L := EdgeHm.toHmOne (edgeR2 L) D2
  set D2_d : H1R2 L := EdgeHm.derivHmOne (edgeR2 L) D2
  set tb : ℂ := betaOp z h1 - betaOp z f1'
  set tgp : ℂ := gammaPlus L z h2 - gammaPlus L z f2'
  set tgm : ℂ := gammaMinus L z h2 + gammaMinus L z f2'
  set c := computeLeftCoeffs α L z tb tgp tgm
  set eR1 : H1R1 := H1R1.exp z hzre
  set v1 : H1R1 := (z * c.A) • eR1 + z • H1_0 + D1_d
  set v2 : H1R2 L := z • expCombo2 hL z c.C c.B + z • H2_0 + D2_d
  set u1' : H1R1 := (z * c.A) • eR1 + H1_d + z • D1_0
  set u2' : H1R2 L := expComboDeriv2 hL z c.C c.B + H2_d + z • D2_0
  have hsys := computeLeftCoeffs_system hL hα hz tb tgp tgm
  have hv1_t0 : v1.traceZero = z * (c.A + tb) := by
    dsimp only [v1, tb, H1_0, D1_d, eR1]
    rw [h1r1_t0_add, h1r1_t0_add, h1r1_t0_smul, h1r1_t0_smul, H1R1.exp_traceZero,
      convH2R1_toHmOne_traceZero, convH2R1_deriv_traceZero]; ring
  have hv2_t0 : v2.traceZero = z * (c.B + c.C + tgp) := by
    dsimp only [v2, tgp, H2_0, D2_d]
    rw [h1r2_t0_add, h1r2_t0_add, h1r2_t0_smul, h1r2_t0_smul, expCombo2_traceZero,
      convH2R2_toHmOne_traceZero, convH2R2_deriv_traceZero]; ring
  have hv2_tL : v2.traceL = z * (c.B * Complex.exp (z * L) + c.C * Complex.exp (-z * L) +
      Complex.exp (z * L) * tgm) := by
    dsimp only [v2, tgm, H2_0, D2_d]
    rw [h1r2_tL_add, h1r2_tL_add, h1r2_tL_smul, h1r2_tL_smul, expCombo2_traceL,
      convH2R2_toHmOne_traceL, convH2R2_deriv_traceL]; ring
  have hu1'_t0 : u1'.traceZero = z * (c.A - tb) := by
    dsimp only [u1', tb, H1_d, D1_0, eR1]
    rw [h1r1_t0_add, h1r1_t0_add, h1r1_t0_smul, h1r1_t0_smul, H1R1.exp_traceZero,
      convH2R1_deriv_traceZero, convH2R1_toHmOne_traceZero]; ring
  have hu2'_t0 : u2'.traceZero = z * (c.B - c.C - tgp) := by
    dsimp only [u2', tgp, H2_d, D2_0]
    rw [h1r2_t0_add, h1r2_t0_add, h1r2_t0_smul, expComboDeriv2_traceZero,
      convH2R2_deriv_traceZero, convH2R2_toHmOne_traceZero]; ring
  have hu2'_tL : u2'.traceL = z * (c.B * Complex.exp (z * L) - c.C * Complex.exp (-z * L) +
      Complex.exp (z * L) * tgm) := by
    dsimp only [u2', tgm, H2_d, D2_0]
    rw [h1r2_tL_add, h1r2_tL_add, h1r2_tL_smul, expComboDeriv2_traceL,
      convH2R2_deriv_traceL, convH2R2_toHmOne_traceL]; ring
  set vH : H1Graph L := H1Graph.mk v1 v2 (by rw [hv1_t0, hv2_t0, hsys.1])
    (by rw [hv1_t0, hv2_tL, hsys.2.1])
  set u : HatH1Graph L := z⁻¹ • (H1Graph.toHatH1 L vH - F.first)
  have hTrans : TransmissionCond α u1' u2' vH := by
    rw [transmissionCond_iff, hu1'_t0, hu2'_t0, hu2'_tL, H1Graph.trace_mk, hv1_t0]
    linear_combination z * hsys.2.2
  have hv1d : H1R1.derivL v1 = z • H1R1.valL u1' + f1' := by
    dsimp only [v1, u1', eR1, H1_0, D1_d, H1_d, D1_0, H1, D1]
    rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
      h1r1_exp_derivL_l, convH2R1_toHmOne_derivL, convH2R1_derivHmOne_derivL, pow_two]
    module
  have hv2d : H1R2.derivL L v2 = z • H1R2.valL L u2' + f2' := by
    dsimp only [v2, u2', H2_0, D2_d, H2_d, D2_0, H2, D2]
    rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul,
      expCombo2_derivL, convH2R2_toHmOne_derivL, convH2R2_derivHmOne_derivL, pow_two]
    module
  have hu1'd : H1R1.derivL u1' = z • H1R1.valL v1 + h1 := by
    dsimp only [u1', v1, eR1, H1_d, D1_0, H1_0, D1_d, H1, D1]
    rw [map_add, map_add, map_smul, map_smul, map_add, map_add, map_smul, map_smul,
      h1r1_exp_derivL_l, convH2R1_derivHmOne_derivL, convH2R1_toHmOne_derivL, pow_two]
    module
  have hu2'd : H1R2.derivL L u2' = z • H1R2.valL L v2 + h2 := by
    dsimp only [u2', v2, H2_d, D2_0, H2_0, D2_d, H2, D2]
    rw [map_add, map_add, map_smul, map_add, map_add, map_smul, map_smul,
      expComboDeriv2_derivL, convH2R2_derivHmOne_derivL, convH2R2_toHmOne_derivL, pow_two]
    module
  have h1eq : u1'.val = (HatH1Graph.derivLM L u).edge1 := by
    dsimp only [u]
    rw [← H1R1.valL_apply, map_smul, map_sub, H1Graph.derivLM_toHatH1, L2Graph.edge1_smul,
      L2Graph.edge1_sub, derivL2L_edge1_l, H1Graph.edge1_mk, hv1d, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ hz0, one_smul]
  have h2eq : u2'.val = (HatH1Graph.derivLM L u).edge2 := by
    dsimp only [u]
    rw [← H1R2.valL_apply, map_smul, map_sub, H1Graph.derivLM_toHatH1, L2Graph.edge2_smul,
      L2Graph.edge2_sub, derivL2L_edge2_l, H1Graph.edge2_mk, hv2d, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ hz0, one_smul]
  have heq_F : EnergySpace.mk (H1Graph.toHatH1 L vH)
      (L2Graph.mk (H1R1.derivL u1') (H1R2.derivL L u2')) -
      z • EnergySpace.mk u (H1Graph.toL2L L vH) = F := by
    refine EnergySpace.ext ?_ ?_
    · rw [EnergySpace.first_sub, EnergySpace.first_smul, EnergySpace.first_mk, EnergySpace.first_mk]
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hz0, one_smul]; abel
    · rw [EnergySpace.second_sub, EnergySpace.second_smul, EnergySpace.second_mk,
        EnergySpace.second_mk]
      refine L2Graph.ext ?_ ?_
      · rw [L2Graph.edge1_sub, L2Graph.edge1_smul, L2Graph.edge1_mk, toL2L_edge1_l,
          H1Graph.edge1_mk, hu1'd, add_sub_cancel_left]
      · rw [L2Graph.edge2_sub, L2Graph.edge2_smul, L2Graph.edge2_mk, toL2L_edge2_l,
          H1Graph.edge2_mk, hu2'd, add_sub_cancel_left]
  exact ⟨u, vH, u1', u2', h1eq, h2eq, hTrans, heq_F, fun hM hzM ↦
    buildLeftNormBound hα hM hz hzM F u vH v1 v2 u1' u2' (H1Graph.edge1_mk ..)
      (H1Graph.edge2_mk ..) h1eq h2eq rfl rfl rfl rfl⟩

private theorem exists_resolventLeft_with_bound {α L M : ℝ} [Fact (0 < L)] (hα : 0 ≤ α)
    (hM : 0 < M) {z : ℂ} (hz : z ∈ leftHalfPlaneReg α L) (hzM : ‖z‖ ≤ M) :
    ∃ R : EnergySpace L →L[ℂ] EnergySpace L, (tadpoleOp α L).IsResolventAt z R ∧
      ‖R‖ ≤ resolventLeftConst α L M / (|z.re| * mathbbH α L z) := by
  have hL : 0 < L := Fact.out
  obtain ⟨hzre, hznot⟩ := mem_leftHalfPlaneReg_iff.1 hz
  let T : (tadpoleOp α L).domain →ₗ[ℂ] EnergySpace L :=
    { toFun := fun U ↦ z • (U : EnergySpace L) - tadpoleOp α L U
      map_add' := fun U₁ U₂ ↦ by
        rw [Submodule.coe_add, (tadpoleOp α L).map_add, smul_add]; abel
      map_smul' := fun c U ↦ by
        rw [Submodule.coe_smul, (tadpoleOp α L).map_smul, RingHom.id_apply, smul_comm, smul_sub] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro U hU
    by_contra hUne
    have hUcoe : (U : EnergySpace L) ≠ 0 := fun h0 ↦ hUne (Subtype.ext h0)
    have hEig : tadpoleOp α L U = z • (U : EnergySpace L) :=
      (sub_eq_zero.1 (show z • (U : EnergySpace L) - tadpoleOp α L U = 0 from hU)).symm
    have hmem : z ∈ (tadpoleOp α L).pointSpectrum :=
      LinearPMap.mem_pointSpectrum_iff.2 ⟨U, hUcoe, hEig⟩
    rw [pointSpectrum_eq hα, Set.mem_union, mem_sigmaP_iff] at hmem
    rcases hmem with ⟨n, _, rfl⟩ | hpa
    · rw [zP_re] at hzre; exact lt_irrefl 0 hzre
    · exact hznot hpa
  have hsol : ∀ Y : EnergySpace L, ∃ U : (tadpoleOp α L).domain, T U = Y ∧
      ‖(U : EnergySpace L)‖ ≤ (resolventLeftConst α L M / (|z.re| * mathbbH α L z)) * ‖Y‖ := by
    intro Y
    let d := buildLeftSolution hα hz (-Y)
    let U₀ : EnergySpace L := EnergySpace.mk d.u (H1Graph.toL2L L d.vH)
    have hU₀ : U₀ ∈ (tadpoleOp α L).domain :=
      (mem_tadpoleOp_domain_iff).2 ⟨d.vH, d.u1', d.u2', rfl, d.h1, d.h2, d.hTrans⟩
    refine ⟨⟨U₀, hU₀⟩, ?_, by simpa only [norm_neg] using d.norm_le hM hzM⟩
    change z • U₀ - tadpoleOp α L ⟨U₀, hU₀⟩ = Y
    rw [tadpoleOp_apply_eq hU₀ rfl d.h1 d.h2]
    have hsub := congrArg Neg.neg d.eq_F
    rw [neg_sub, neg_neg] at hsub
    exact hsub
  let e := LinearEquiv.ofBijective T ⟨hT_inj, fun Y ↦ ⟨(hsol Y).choose, (hsol Y).choose_spec.1⟩⟩
  have hC_pos : 0 < resolventLeftConst α L M := resolventLeftConst_pos hL hα hM
  have hH_pos : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα hz
  have hzr_pos : 0 < |z.re| := abs_pos.2 hzre.ne
  have hbd_nonneg : 0 ≤ resolventLeftConst α L M / (|z.re| * mathbbH α L z) := by positivity
  let R : EnergySpace L →L[ℂ] EnergySpace L := LinearMap.mkContinuous
    ((tadpoleOp α L).domain.subtype.comp e.symm.toLinearMap)
    (resolventLeftConst α L M / (|z.re| * mathbbH α L z)) fun Y ↦ by
      dsimp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
        Submodule.coe_subtype]
      have heq : e.symm Y = (hsol Y).choose := e.symm_apply_eq.2 (hsol Y).choose_spec.1.symm
      rw [heq]; exact (hsol Y).choose_spec.2
  refine ⟨R, ⟨fun Y ↦ (e.symm Y).2, fun Y ↦ e.apply_symm_apply Y,
    fun U ↦ congrArg Subtype.val (e.symm_apply_apply U)⟩,
    LinearMap.mkContinuous_norm_le _ hbd_nonneg _⟩

/-- **Theorem 3.6 (`\label{resolv}`)**: For $\alpha \ge 0$, every $z \in \mathbb{C}^-_{p,\alpha}$
lies in the resolvent set $\rho(\mathcal{A}_\alpha)$. -/
theorem mem_resolventSet_left {α L : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) {z : ℂ}
    (hz : z ∈ leftHalfPlaneReg α L) : z ∈ (tadpoleOp α L).resolventSet := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 fun h0 ↦ by
    have hre := (mem_leftHalfPlaneReg_iff.1 hz).1; simp [h0] at hre
  obtain ⟨R, hR, _⟩ := exists_resolventLeft_with_bound hα hz_pos hz le_rfl
  exact hR.mem_resolventSet

/-- Sharp uniform resolvent bound without $\max(1, |z|^{-1})$ on $|z| \le M$ in
$\mathbb{C}^-_{p,\alpha}$. -/
theorem norm_resolvent_le_left_sharp {α L M : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) (hM : 0 < M) :
    ∃ C > 0, ∀ z ∈ leftHalfPlaneReg α L, ‖z‖ ≤ M →
      ‖(tadpoleOp α L).resolvent z‖ ≤ C / (|z.re| * mathbbH α L z) := by
  have hL : 0 < L := Fact.out
  refine ⟨resolventLeftConst α L M, resolventLeftConst_pos hL hα hM, fun z hz hzM ↦ ?_⟩
  obtain ⟨R, hR, hR_norm⟩ := exists_resolventLeft_with_bound hα hM hz hzM
  rw [LinearPMap.resolvent_eq_of_isResolventAt hR]
  exact hR_norm

/-- **Theorem 3.6 (`\label{Es1}`)**: For $\alpha \ge 0$ and $M > 0$, there exists a constant
$C_{\alpha, M} > 0$ such that for all $z \in \mathbb{C}^-_{p,\alpha}$ with $\|z\| \le M$,
$$\|(z - \mathcal{A}_\alpha)^{-1}\|_{\mathcal{L}(\mathcal{H})} \le
  \frac{C_{\alpha, M} \max(1, |z|^{-1})}{|\mathrm{Re}\, z|\, \mathbb{H}_\alpha(z)}.$$ -/
theorem norm_resolvent_le_left {α L M : ℝ} [Fact (0 < L)] (hα : 0 ≤ α) (hM : 0 < M) :
    ∃ C > 0, ∀ z ∈ leftHalfPlaneReg α L, ‖z‖ ≤ M →
      ‖(tadpoleOp α L).resolvent z‖ ≤
        C * max 1 ‖z‖⁻¹ / (|z.re| * mathbbH α L z) := by
  have hL : 0 < L := Fact.out
  obtain ⟨C, hC, hbd⟩ := norm_resolvent_le_left_sharp (α := α) (L := L) hα hM
  refine ⟨C, hC, fun z hz hzM ↦ ?_⟩
  have hH_pos : 0 < mathbbH α L z := mathbbH_pos_of_mem_leftHalfPlaneReg hL hα hz
  have hzr_pos : 0 < |z.re| := abs_pos.2 (mem_leftHalfPlaneReg_iff.1 hz).1.ne
  exact (hbd z hz hzM).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hC.le (le_max_left 1 ‖z‖⁻¹)) (by positivity))

end Papers.arxiv_2404_18295
