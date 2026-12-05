module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anis Allagui, Ahmed Elwakil, "Generalized
   Distribution Function of Relaxation Times with the Davidson-Cole Model as a Kernel",
   arXiv:2401.06490 (v1), https://arxiv.org/abs/2401.06490v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Papers.arxiv_2401_06490.Basic

import PaperLib.Analysis.LaplaceTransform.HalfPlaneInversion
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.MellinTransform.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Generalized DFRT, Generalized Stieltjes Transform & Iterated Laplace Recovery

Formalizes Section 2 (Eqs. (18)–(25)) of Allagui and Elwakil (`arXiv:2401.06490v1`):
1. **Generalized DFRT and Stieltjes transforms (Eqs. (18)–(20), (25))**: the Davidson–Cole
   kernel integral $Q(s) = \int_0^\infty g(\tau)(1 + s\tau)^{-p}\,\mathrm{d}\tau$, the
   reciprocal change of variables $\lambda = \tau^{-1}$ with dual distribution
   $D(\lambda) = \lambda^{p-2} g(\lambda^{-1})$, recovery $g(\tau) = \tau^{p-2} D(\tau^{-1})$,
   and equivalence with $Q(s) = \int_0^\infty D(\lambda)(s + \lambda)^{-p}\,\mathrm{d}\lambda$.
2. **Iterated Laplace transform representation & inversion (Eqs. (21)–(25))**: Gamma-integral
   kernel identity, Fubini factorization
   $Q(s) = \Gamma(p)^{-1} \mathcal{L}[x^{p-1}\mathcal{L}[D](x)](s)$, two-stage Bromwich
   inversion recovery of $D(\lambda)$ and $g(\tau)$, and the standard Debye specialization
   $p = 1$.

## Main declarations

- `Papers.arxiv_2401_06490.genDfrtTransform`, `dualDistribution`, `stieltjesTransformPos`,
  `recoverDfrt`
- `Papers.arxiv_2401_06490.recoverDfrt_dualDistribution`, `dualDistribution_recoverDfrt`,
  `genDfrtTransform_eq_stieltjesTransformPos`
- `Papers.arxiv_2401_06490.rpow_neg_eq_gamma_inv_laplace`,
  `stieltjesTransformPos_eq_iterated_laplace`,
  `iterated_laplace_inversion_recovery`, `iterated_laplace_inversion_recovery_one`,
  `iterated_laplace_inversion_recovery_witness`,
  `iterated_laplace_inversion_recovery_one_witness`

## Source correspondence

- `man-v0.tex`: Section 2, Eqs. (18)–(25) (`eq:Zf02`,
  `eq:Dlambda`, `eq:LTLT`, `eq:DlambdaLL`, `Eq:g`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2401_06490

/-! ### 1. Generalized DFRT & Generalized Stieltjes Transform (Eqs. (18)–(20), (25)) -/

/-- Generalized distribution function of relaxation times (DFRT) integral with the
Davidson–Cole kernel $(1 + s \tau)^{-p}$, Eq. (18):
$Q(s) = \int_0^\infty g(\tau) (1 + s \tau)^{-p}\,\mathrm{d}\tau$. -/
def genDfrtTransform (p : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) ^ p

lemma genDfrtTransform_def (p : ℝ) (g : ℝ → ℝ) :
    genDfrtTransform p g = fun s ↦ ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) ^ p := by rfl

lemma genDfrtTransform_apply (p : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    genDfrtTransform p g s = ∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) ^ p := by rfl

/-- Specialization of `genDfrtTransform` at $p = 1$ agrees with the Debye DFRT normalized
function `debyeDfrtNormalized`, Eq. (7). -/
theorem genDfrtTransform_one (g : ℝ → ℝ) (s : ℝ) :
    genDfrtTransform 1 g s = debyeDfrtNormalized g s := by
  simp [genDfrtTransform_apply, debyeDfrtNormalized_apply]

/-- Generalized Stieltjes transform on $(0, \infty)$, Eq. (20):
$Q(s) = \int_0^\infty D(\lambda) (s + \lambda)^{-p}\,\mathrm{d}\lambda$. -/
def stieltjesTransformPos (p : ℝ) (D : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ lam in Ioi (0 : ℝ), D lam / (s + lam) ^ p

lemma stieltjesTransformPos_def (p : ℝ) (D : ℝ → ℝ) :
    stieltjesTransformPos p D = fun s ↦ ∫ lam in Ioi (0 : ℝ), D lam / (s + lam) ^ p := by rfl

lemma stieltjesTransformPos_apply (p : ℝ) (D : ℝ → ℝ) (s : ℝ) :
    stieltjesTransformPos p D s = ∫ lam in Ioi (0 : ℝ), D lam / (s + lam) ^ p := by rfl

/-- Dual relaxation rate distribution $D(\lambda) = \lambda^{p - 2} g(\lambda^{-1})$ under
$\lambda = \tau^{-1}$, Eq. (19). -/
def dualDistribution (p : ℝ) (g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  lam ^ (p - 2) * g lam⁻¹

lemma dualDistribution_def (p : ℝ) (g : ℝ → ℝ) :
    dualDistribution p g = fun lam ↦ lam ^ (p - 2) * g lam⁻¹ := by rfl

lemma dualDistribution_apply (p : ℝ) (g : ℝ → ℝ) (lam : ℝ) :
    dualDistribution p g lam = lam ^ (p - 2) * g lam⁻¹ := by rfl

/-- Recovery of the DFRT $g(\tau) = \tau^{p - 2} D(\tau^{-1})$ from $D(\lambda)$, Eq. (25). -/
def recoverDfrt (p : ℝ) (D : ℝ → ℝ) (τ : ℝ) : ℝ :=
  τ ^ (p - 2) * D τ⁻¹

lemma recoverDfrt_def (p : ℝ) (D : ℝ → ℝ) :
    recoverDfrt p D = fun τ ↦ τ ^ (p - 2) * D τ⁻¹ := by rfl

lemma recoverDfrt_apply (p : ℝ) (D : ℝ → ℝ) (τ : ℝ) :
    recoverDfrt p D τ = τ ^ (p - 2) * D τ⁻¹ := by rfl

/-- Pointwise involution between `dualDistribution` and `recoverDfrt` on $(0, \infty)$. -/
theorem recoverDfrt_dualDistribution (p : ℝ) (g : ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    recoverDfrt p (dualDistribution p g) τ = g τ := by
  simp only [recoverDfrt_apply, dualDistribution_apply, inv_inv]
  rw [Real.inv_rpow hτ.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hτ _).ne', one_mul]

/-- Pointwise involution from `recoverDfrt` back to `dualDistribution` on $(0, \infty)$. -/
theorem dualDistribution_recoverDfrt (p : ℝ) (D : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    dualDistribution p (recoverDfrt p D) lam = D lam := by
  simp only [dualDistribution_apply, recoverDfrt_apply, inv_inv]
  rw [Real.inv_rpow hlam.le, ← mul_assoc,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam _).ne', one_mul]

/-- Change of variables $\lambda = \tau^{-1}$ transforming the generalized DFRT integral
Eq. (18) into the generalized Stieltjes transform Eq. (20). -/
theorem genDfrtTransform_eq_stieltjesTransformPos {p s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    genDfrtTransform p g s = stieltjesTransformPos p (dualDistribution p g) s := by
  rw [genDfrtTransform_apply, stieltjesTransformPos_apply]
  have hinv := MeasureTheory.integral_Ioi_inv_smul_comp_inv
    (fun τ : ℝ ↦ τ * (g τ / (1 + s * τ) ^ p))
  have h1 : (∫ τ in Ioi (0 : ℝ), g τ / (1 + s * τ) ^ p) =
      ∫ τ in Ioi (0 : ℝ), τ⁻¹ • (τ * (g τ / (1 + s * τ) ^ p)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun τ ht ↦ ?_
    have hτ : 0 < τ := ht
    rw [smul_eq_mul, inv_mul_cancel_left₀ hτ.ne']
  rw [h1, ← hinv]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
  have hlam0 : 0 < lam := hlam
  simp only [smul_eq_mul, dualDistribution_apply]
  have hden : (1 + s * lam⁻¹) ^ p = (s + lam) ^ p * lam ^ (-p) := by
    have hbase : 1 + s * lam⁻¹ = (s + lam) * lam⁻¹ := by
      field_simp [hlam0.ne']
      ring
    rw [hbase, Real.mul_rpow (by positivity) (inv_nonneg.mpr hlam0.le),
      Real.inv_rpow hlam0.le, ← Real.rpow_neg hlam0.le]
  rw [hden]
  have hpow : lam⁻¹ * (lam⁻¹ * (g lam⁻¹ / ((s + lam) ^ p * lam ^ (-p)))) =
      (lam ^ (-2 : ℝ) * lam ^ p) * g lam⁻¹ / (s + lam) ^ p := by
    have hinv1 : lam⁻¹ = lam ^ (-1 : ℝ) := (Real.rpow_neg_one lam).symm
    have hr1 : lam ^ (-1 : ℝ) * lam ^ (-1 : ℝ) = lam ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hlam0]; norm_num
    have hr2 : (lam ^ (-p))⁻¹ = lam ^ p := by
      rw [Real.rpow_neg hlam0.le, inv_inv]
    calc lam⁻¹ * (lam⁻¹ * (g lam⁻¹ / ((s + lam) ^ p * lam ^ (-p))))
        = (lam ^ (-1 : ℝ) * lam ^ (-1 : ℝ)) * g lam⁻¹ * (lam ^ (-p))⁻¹ / (s + lam) ^ p := by
          rw [← hinv1]; ring
      _ = (lam ^ (-2 : ℝ) * lam ^ p) * g lam⁻¹ / (s + lam) ^ p := by rw [hr1, hr2]; ring
  rw [hpow, ← Real.rpow_add hlam0]
  ring_nf

/-! ### 2. Iterated Laplace Transform Representation & Inversion (Eqs. (21)–(25)) -/

/-- Gamma-integral kernel identity Eq. (21):
$(s + \lambda)^{-p} = \frac{1}{\Gamma(p)} \int_0^\infty x^{p - 1} e^{-x(s + \lambda)}\,\mathrm{d}x$
for $p > 0$ and $s + \lambda > 0$. -/
theorem rpow_neg_eq_gamma_inv_laplace {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    a ^ (-p) = (Real.Gamma p)⁻¹ * ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-x * a) := by
  have hG := Real.Gamma_eq_integral hp
  have hscale := MeasureTheory.integral_Ioi_inv_smul_comp_mul_left ha
    (fun u : ℝ ↦ u ^ p * Real.exp (-u))
  have h1 : ∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-x * a) =
      a ^ (-p) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p - 1) := by
    have hrewrite : (∫ x in Ioi (0 : ℝ), x ^ (p - 1) * Real.exp (-x * a)) =
        a ^ (-p) * ∫ x in Ioi (0 : ℝ), x⁻¹ • ((a * x) ^ p * Real.exp (-(a * x))) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hx
      rw [smul_eq_mul, Real.mul_rpow ha.le hx0.le]
      have ha_c : a ^ (-p) * a ^ p = 1 := by
        rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
      have hx_c : x⁻¹ * x ^ p = x ^ (p - 1) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx0, add_comm, sub_eq_add_neg]
      calc x ^ (p - 1) * Real.exp (-x * a)
          = (a ^ (-p) * a ^ p) * (x⁻¹ * x ^ p) * Real.exp (-(a * x)) := by
            rw [ha_c, hx_c, one_mul]; ring_nf
        _ = a ^ (-p) * (x⁻¹ * (a ^ p * x ^ p * Real.exp (-(a * x)))) := by ring
    have h1' : (∫ u in Ioi (0 : ℝ), u⁻¹ • (u ^ p * Real.exp (-u))) =
        ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (p - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [smul_eq_mul, mul_comm (u ^ p), ← mul_assoc, mul_comm u⁻¹ (Real.exp (-u)),
        mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hu, add_comm, ← sub_eq_add_neg]
    rw [hrewrite, hscale, h1']
  rw [h1, ← hG, mul_left_comm, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hp).ne', mul_one]

private lemma integrableOn_rpow_mul_exp_neg_mul {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ (p - 1) * Real.exp (-x * a)) (Ioi 0) := by
  have hGamma : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent hp
  have hcomp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(a * x)) * (a * x) ^ (p - 1)) (Ioi 0) := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (p - 1)) 0 ha).mpr
    rw [mul_zero] at h
    exact h hGamma
  have hbase : IntegrableOn
      (fun x : ℝ ↦ a ^ (-(p - 1)) * (Real.exp (-(a * x)) * (a * x) ^ (p - 1))) (Ioi 0) :=
    hcomp.const_mul (a ^ (-(p - 1)))
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := hx
  dsimp only
  rw [Real.mul_rpow ha.le hx0.le]
  have ha_cancel : a ^ (-(p - 1)) * a ^ (p - 1) = 1 := by
    rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
  calc a ^ (-(p - 1)) * (Real.exp (-(a * x)) * (a ^ (p - 1) * x ^ (p - 1)))
      = (a ^ (-(p - 1)) * a ^ (p - 1)) * (x ^ (p - 1) * Real.exp (-x * a)) := by ring_nf
    _ = x ^ (p - 1) * Real.exp (-x * a) := by rw [ha_cancel, one_mul]

/-- Iterated Laplace transform factorization Eqs. (22)–(23):
$Q(s) = \frac{1}{\Gamma(p)} \mathcal{L}\bigl[x^{p-1} \mathcal{L}[D](x)\bigr](s)$
for nonnegative measurable $D$ on $(0, \infty)$ with $D(\lambda)(s + \lambda)^{-p}$ integrable
and $p > 0, s > 0$. -/
theorem stieltjesTransformPos_eq_iterated_laplace {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    {D : ℝ → ℝ} (hD_meas : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    (hD_nonneg : ∀ lam ∈ Ioi (0 : ℝ), 0 ≤ D lam)
    (hD_int : IntegrableOn (fun lam : ℝ ↦ D lam / (s + lam) ^ p) (Ioi 0)) :
    stieltjesTransformPos p D s =
      (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
        (fun x : ℝ ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x) s := by
  rw [stieltjesTransformPos_apply]
  have hk : ∀ lam ∈ Ioi (0 : ℝ),
      D lam / (s + lam) ^ p =
        (Real.Gamma p)⁻¹ * ∫ x in Ioi (0 : ℝ),
          x ^ (p - 1) * Real.exp (-s * x) * (Real.exp (-x * lam) * D lam) := by
    intro lam hlam
    have hsl : 0 < s + lam := add_pos hs hlam
    rw [div_eq_mul_inv, ← Real.rpow_neg hsl.le, rpow_neg_eq_gamma_inv_laplace hp hsl]
    rw [mul_left_comm, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp : Real.exp (-x * (s + lam)) = Real.exp (-s * x) * Real.exp (-x * lam) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hk, integral_const_mul]
  congr 1
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ × ℝ → ℝ := fun q ↦
    q.2 ^ (p - 1) * Real.exp (-s * q.2) * (Real.exp (-q.2 * q.1) * D q.1)
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := by
    have h1 : AEStronglyMeasurable
        (fun q : ℝ × ℝ ↦ q.2 ^ (p - 1) * Real.exp (-s * q.2)) (μ.prod μ) :=
      ((measurable_snd.pow_const (p - 1)).mul
        (measurable_const.mul measurable_snd).exp).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Real.exp (-q.2 * q.1)) (μ.prod μ) :=
      ((measurable_snd.neg.mul measurable_fst).exp).aestronglyMeasurable
    have h3 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ D q.1) (μ.prod μ) :=
      hD_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h1.mul (h2.mul h3)
  have hF_slice_int : ∀ lam ∈ Ioi (0 : ℝ), Integrable (fun x : ℝ ↦ F (lam, x)) μ := by
    intro lam hlam
    have hbase : IntegrableOn (fun x : ℝ ↦ D lam * (x ^ (p - 1) * Real.exp (-x * (s + lam))))
        (Ioi 0) :=
      (integrableOn_rpow_mul_exp_neg_mul hp (add_pos hs hlam)).const_mul (D lam)
    refine hbase.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [F]
    have hexp : Real.exp (-x * (s + lam)) = Real.exp (-s * x) * Real.exp (-x * lam) := by
      rw [← Real.exp_add]; ring_nf
    rw [hexp]; ring
  have hF_slice_val : ∀ lam ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, ‖F (lam, x)‖ ∂μ) = Real.Gamma p * (D lam / (s + lam) ^ p) := by
    intro lam hlam
    have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F (lam, x) := fun x hx ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))
        (mul_nonneg (Real.exp_nonneg _) (hD_nonneg lam hlam))
    have habs : (∫ x : ℝ, ‖F (lam, x)‖ ∂μ) = ∫ x : ℝ, F (lam, x) ∂μ :=
      integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        Real.norm_of_nonneg (hnn x hx))
    rw [habs, hk lam hlam, ← mul_assoc,
      mul_inv_cancel₀ (Real.Gamma_pos_of_pos hp).ne', one_mul]
  have hF_int : Integrable F (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
      exact hF_slice_int lam hlam
    · have hdom : IntegrableOn (fun lam : ℝ ↦ Real.Gamma p * (D lam / (s + lam) ^ p)) (Ioi 0) :=
        hD_int.const_mul (Real.Gamma p)
      refine hdom.congr_fun (fun lam hlam ↦ ?_) measurableSet_Ioi
      exact (hF_slice_val lam hlam).symm
  rw [← MeasureTheory.integral_prod F hF_int, MeasureTheory.integral_prod_symm F hF_int]
  rw [LaplaceTransform.realLaplaceTransform_def]
  change (∫ x in Ioi (0 : ℝ), ∫ lam in Ioi (0 : ℝ), F (lam, x)) = _
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
  dsimp only [F]; ring

/-- Two-stage Bromwich Laplace inversion recovery Eqs. (24)–(25):
if $Q_{\mathbb{C}}(z)$ satisfies `HasHalfPlaneDecay` on $\{\mathrm{Re}(z) > \sigma_0\}$
($\sigma_0 \ge 0$) with $\mathrm{Re}\,Q_{\mathbb{C}}(r) = \Gamma(p)^{-1}
\mathcal{L}[x \mapsto x^{p - 1} \mathcal{L}[D](x)](r)$ for $r > \sigma_0$, then the first
Bromwich inversion recovers
$\Gamma(p) x^{1 - p} \mathcal{B}_{\sigma_1}^{\mathbb{R}}(Q_{\mathbb{C}})(x) = \mathcal{L}[D](x)$,
and the second Bromwich inversion applied to $\mathcal{L}[D]$ recovers $D(\lambda)$ and
$g(\tau) = \tau^{p-2} D(\tau^{-1})$. -/
theorem iterated_laplace_inversion_recovery {p σ₀ σ₁ σ₂ : ℝ} (hp : 0 < p) (hσ₀ : 0 ≤ σ₀)
    (hσ₁ : σ₀ < σ₁) (hσ₂ : 0 < σ₂) {D g : ℝ → ℝ}
    {Q_c : ℂ → ℂ} (hQ_decay : HasHalfPlaneDecay σ₀ 0 Q_c)
    (hQ_eq : ∀ r : ℝ, σ₀ < r →
      (Q_c r).re = (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
        (fun x : ℝ ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x) r)
    (hQ_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-((σ₀ + 1) * x)) *
      ((Real.Gamma p)⁻¹ * x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x)) (Ioi 0))
    (hLD_decay : HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform D))
    (hD_cont : ContinuousOn D (Ioi 0))
    (hD_int : IntegrableOn (fun lam : ℝ ↦ Real.exp (-((σ₀ + 1) * lam)) * D lam) (Ioi 0))
    (hg_eq : ∀ τ : ℝ, 0 < τ → recoverDfrt p D τ = g τ) :
    (∀ x : ℝ, 0 < x →
      Real.Gamma p * (x ^ (1 - p) * bromwichHalfPlaneReal σ₁ Q_c x) =
        LaplaceTransform.realLaplaceTransform D x) ∧
    (∀ lam : ℝ, 0 < lam →
      bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D) lam = D lam) ∧
    (∀ τ : ℝ, 0 < τ →
      recoverDfrt p (bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D)) τ = g τ) := by
  have hG_ne : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hs₀ : σ₀ < σ₀ + 1 := by linarith
  have hs₀_pos : (0 : ℝ) < σ₀ + 1 := by linarith
  have hLD_cont : ContinuousOn (LaplaceTransform.realLaplaceTransform D) (Ioi 0) := by
    have hre_cont : ContinuousOn (fun x : ℝ ↦ (LaplaceTransform.laplaceTransform D (x : ℂ)).re)
        (Ioi 0) :=
      Complex.continuous_re.comp_continuousOn
        (hLD_decay.differentiableOn.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx ↦ by simpa using hx)
    refine hre_cont.congr fun x _ ↦ ?_
    dsimp only
    rw [LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re]
  let g₁ : ℝ → ℝ :=
    fun x ↦ (Real.Gamma p)⁻¹ * x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x
  have hg₁_cont : ContinuousOn g₁ (Ioi 0) :=
    (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
      fun x hx ↦ Or.inl (ne_of_gt hx))).mul hLD_cont
  have hf₁_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-((σ₀ + 1) * x)) *
      bromwichHalfPlaneReal σ₁ Q_c x) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hQ_decay hσ₁ hs₀).congr_fun
      (fun x _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hinner_eq : EqOn (bromwichHalfPlaneReal σ₁ Q_c) g₁ (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn
      (continuous_bromwichHalfPlaneReal hQ_decay hσ₁).continuousOn hg₁_cont hf₁_int hQ_int
      fun r hr ↦ ?_
    have hr₀ : σ₀ < r := lt_of_lt_of_le hs₀ hr
    have hlhs : (∫ x in Ioi (0 : ℝ), Real.exp (-(r * x)) * bromwichHalfPlaneReal σ₁ Q_c x) =
        (Q_c r).re := by
      have h := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hQ_decay hσ₁ hr₀
      refine (setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans h
      ring_nf
    rw [hlhs, hQ_eq r hr₀, LaplaceTransform.realLaplaceTransform_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [g₁]
    ring_nf
  have hscaled_eq : ∀ x : ℝ, 0 < x →
      Real.Gamma p * (x ^ (1 - p) * bromwichHalfPlaneReal σ₁ Q_c x) =
        LaplaceTransform.realLaplaceTransform D x := by
    intro x hx
    rw [hinner_eq hx]
    dsimp only [g₁]
    have hpow : x ^ (1 - p) * x ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hx]; ring_nf; exact Real.rpow_zero x
    calc Real.Gamma p * (x ^ (1 - p) * ((Real.Gamma p)⁻¹ * x ^ (p - 1) *
            LaplaceTransform.realLaplaceTransform D x))
        = (Real.Gamma p * (Real.Gamma p)⁻¹) * (x ^ (1 - p) * x ^ (p - 1)) *
            LaplaceTransform.realLaplaceTransform D x := by ring
      _ = LaplaceTransform.realLaplaceTransform D x := by
          rw [mul_inv_cancel₀ hG_ne, hpow, one_mul, one_mul]
  have hf₂_int : IntegrableOn (fun lam : ℝ ↦ Real.exp (-((σ₀ + 1) * lam)) *
      bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D) lam) (Ioi 0) := by
    refine (integrableOn_exp_neg_mul_bromwichHalfPlaneReal hLD_decay hσ₂ hs₀_pos).congr_fun
      (fun lam _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have houter_eq : EqOn (bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D)) D
      (Ioi 0) := by
    refine eq_of_laplace_eq_of_continuousOn
      (continuous_bromwichHalfPlaneReal hLD_decay hσ₂).continuousOn hD_cont hf₂_int hD_int
      fun r hr ↦ ?_
    have hr₀ : (0 : ℝ) < r := lt_of_lt_of_le hs₀_pos hr
    have hlhs : (∫ lam in Ioi (0 : ℝ), Real.exp (-(r * lam)) *
        bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D) lam) =
        (LaplaceTransform.laplaceTransform D r).re := by
      have h := integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hLD_decay hσ₂ hr₀
      refine (setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_).trans h
      ring_nf
    rw [hlhs, LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re,
      LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun lam _ ↦ ?_
    ring_nf
  refine ⟨hscaled_eq, fun lam hlam ↦ houter_eq hlam, fun τ hτ ↦ ?_⟩
  rw [recoverDfrt_apply, houter_eq (inv_pos.mpr hτ), ← recoverDfrt_apply, hg_eq τ hτ]

/-- Standard Debye specialization $p = 1$ of the iterated Laplace inversion recovery
(`man-v0.tex:260`, following Eq. (25)):
$D(\lambda) = \mathcal{L}^{-1}[\mathcal{L}^{-1}[Q(s); x]; \lambda]$ and
$g(\tau) = \tau^{-1} D(\tau^{-1})$. -/
theorem iterated_laplace_inversion_recovery_one {σ₀ σ₁ σ₂ : ℝ} (hσ₀ : 0 ≤ σ₀)
    (hσ₁ : σ₀ < σ₁) (hσ₂ : 0 < σ₂) {D g : ℝ → ℝ}
    {Q_c : ℂ → ℂ} (hQ_decay : HasHalfPlaneDecay σ₀ 0 Q_c)
    (hQ_eq : ∀ r : ℝ, σ₀ < r →
      (Q_c r).re = LaplaceTransform.realLaplaceTransform
        (LaplaceTransform.realLaplaceTransform D) r)
    (hQ_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-((σ₀ + 1) * x)) *
      LaplaceTransform.realLaplaceTransform D x) (Ioi 0))
    (hLD_decay : HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform D))
    (hD_cont : ContinuousOn D (Ioi 0))
    (hD_int : IntegrableOn (fun lam : ℝ ↦ Real.exp (-((σ₀ + 1) * lam)) * D lam) (Ioi 0))
    (hg_eq : ∀ τ : ℝ, 0 < τ → τ⁻¹ * D τ⁻¹ = g τ) :
    (∀ x : ℝ, 0 < x → bromwichHalfPlaneReal σ₁ Q_c x = LaplaceTransform.realLaplaceTransform D x) ∧
    (∀ lam : ℝ, 0 < lam →
      bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D) lam = D lam) ∧
    (∀ τ : ℝ, 0 < τ →
      τ⁻¹ * bromwichHalfPlaneReal σ₂ (LaplaceTransform.laplaceTransform D) τ⁻¹ = g τ) := by
  have h := iterated_laplace_inversion_recovery (p := 1) zero_lt_one hσ₀ hσ₁ hσ₂ hQ_decay
    (fun r hr ↦ by simpa using hQ_eq r hr)
    (by simpa using hQ_int) hLD_decay hD_cont hD_int
    (fun τ hτ ↦ by
      simpa [recoverDfrt_apply, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
        using hg_eq τ hτ)
  refine ⟨fun x hx ↦ by simpa using h.1 x hx, h.2.1, fun τ hτ ↦ ?_⟩
  simpa [recoverDfrt_apply, show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    using h.2.2 τ hτ

private def ratKernel (x : ℝ) : ℝ :=
  x / ((x + 1) * (x + 2) * (x + 3))

private def ratKernelDeriv (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((x + 1) ^ 2)⁻¹ - 2 * ((x + 2) ^ 2)⁻¹ + (3 / 2 : ℝ) * ((x + 3) ^ 2)⁻¹

private def ratKernelDeriv₂ (x : ℝ) : ℝ :=
  -((x + 1) ^ 3)⁻¹ + 4 * ((x + 2) ^ 3)⁻¹ - 3 * ((x + 3) ^ 3)⁻¹

private lemma integrableOn_add_one_inv_sq :
    IntegrableOn (fun t : ℝ ↦ (t + 1) ^ (-2 : ℝ)) (Ioi 0) := by
  have h := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one
  have hp := (measurePreserving_add_right volume (1 : ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_addRight (1 : ℝ)) (f := fun t : ℝ ↦ t ^ (-2 : ℝ)) (s := Ioi 1)
  have hpre : (fun t : ℝ ↦ t + 1) ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext t; simp
  rw [hpre] at hp
  exact hp.mpr h

private lemma inv_sq_le_add_one_inv_sq {t c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    ((t + c) ^ 2)⁻¹ ≤ (t + 1) ^ (-2 : ℝ) := by
  have h1 : 0 < t + 1 := by linarith
  have hpow : (t + 1) ^ (-2 : ℝ) = ((t + 1) ^ 2)⁻¹ := by
    rw [Real.rpow_neg h1.le]; norm_cast
  rw [hpow]
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma inv_cube_le_add_one_inv_sq {t c : ℝ} (ht : 0 ≤ t) (hc : 1 ≤ c) :
    ((t + c) ^ 3)⁻¹ ≤ (t + 1) ^ (-2 : ℝ) := by
  have h1 : 0 < t + 1 := by linarith
  have hpow : (t + 1) ^ (-2 : ℝ) = ((t + 1) ^ 2)⁻¹ := by
    rw [Real.rpow_neg h1.le]; norm_cast
  rw [hpow]
  refine inv_anti₀ (by positivity) ?_
  have h1le : 1 ≤ t + 1 := by linarith
  have hsq : (t + 1) ^ 2 ≤ (t + 1) ^ 3 := by nlinarith
  have hcube : (t + 1) ^ 3 ≤ (t + c) ^ 3 := by gcongr
  exact hsq.trans hcube

private lemma ratKernel_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ratKernel t := by
  dsimp only [ratKernel]
  positivity

private lemma ratKernel_le_add_one_inv_sq {t : ℝ} (ht : 0 ≤ t) :
    ratKernel t ≤ (t + 1) ^ (-2 : ℝ) := by
  have h1 : 0 < t + 1 := by linarith
  have hpow : (t + 1) ^ (-2 : ℝ) = 1 / (t + 1) ^ 2 := by
    rw [Real.rpow_neg h1.le, one_div]; norm_cast
  rw [hpow]
  dsimp only [ratKernel]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma mul_ratKernel_le_one {t : ℝ} (ht : 0 ≤ t) : t * ratKernel t ≤ 1 := by
  dsimp only [ratKernel]
  rw [← mul_div_assoc, div_le_one (by positivity)]
  nlinarith

private lemma ratKernel_le_one {t : ℝ} (ht : 0 ≤ t) : ratKernel t ≤ 1 := by
  dsimp only [ratKernel]
  rw [div_le_one (by positivity)]
  have h1 : 1 ≤ (t + 2) * (t + 3) := by nlinarith
  calc t ≤ t + 1 := by linarith
    _ ≤ (t + 1) * ((t + 2) * (t + 3)) := le_mul_of_one_le_right (by linarith) h1
    _ = (t + 1) * (t + 2) * (t + 3) := by ring

private lemma ratKernel_eq_partialFrac {x : ℝ} (hx : -1 < x) :
    ratKernel x = -(1 / 2 : ℝ) * (x + 1)⁻¹ + 2 * (x + 2)⁻¹ - (3 / 2 : ℝ) * (x + 3)⁻¹ := by
  have h1 : x + 1 ≠ 0 := by linarith
  have h2 : x + 2 ≠ 0 := by linarith
  have h3 : x + 3 ≠ 0 := by linarith
  dsimp only [ratKernel]
  field_simp [h1, h2, h3]
  ring

private lemma hasDerivAt_inv_add {c t : ℝ} (ht : t + c ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ (x + c)⁻¹) (-((t + c) ^ 2)⁻¹) t := by
  have h := ((hasDerivAt_id' t).add_const c).inv ht
  refine h.congr_deriv ?_
  field_simp [ht]

private lemma hasDerivAt_inv_sq_add {c t : ℝ} (ht : t + c ≠ 0) :
    HasDerivAt (fun x : ℝ ↦ ((x + c) ^ 2)⁻¹) (-2 * ((t + c) ^ 3)⁻¹) t := by
  have h := (((hasDerivAt_id' t).add_const c).pow 2).inv (pow_ne_zero 2 ht)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp [ht]
  ring

private lemma hasDerivAt_ratKernel {t : ℝ} (ht : 0 < t) :
    HasDerivAt ratKernel (ratKernelDeriv t) t := by
  have hd1 := (hasDerivAt_inv_add (c := (1 : ℝ)) (by linarith)).const_mul (-(1 / 2 : ℝ))
  have hd2 := (hasDerivAt_inv_add (c := (2 : ℝ)) (by linarith)).const_mul (2 : ℝ)
  have hd3 := (hasDerivAt_inv_add (c := (3 : ℝ)) (by linarith)).const_mul (3 / 2 : ℝ)
  have hd := (hd1.add hd2).sub hd3
  have hcongr : (fun x : ℝ ↦ -(1 / 2 : ℝ) * (x + 1)⁻¹ + 2 * (x + 2)⁻¹ -
      (3 / 2 : ℝ) * (x + 3)⁻¹) =ᶠ[𝓝 t] ratKernel :=
    eventually_nhds_iff.mpr ⟨Ioi (-1 : ℝ), fun x hx ↦ (ratKernel_eq_partialFrac hx).symm,
      isOpen_Ioi, mem_Ioi.mpr (by linarith)⟩
  refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  dsimp only [ratKernelDeriv]
  ring

private lemma hasDerivAt_ratKernelDeriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt ratKernelDeriv (ratKernelDeriv₂ t) t := by
  have hd1 := (hasDerivAt_inv_sq_add (c := (1 : ℝ)) (by linarith)).const_mul (1 / 2 : ℝ)
  have hd2 := (hasDerivAt_inv_sq_add (c := (2 : ℝ)) (by linarith)).const_mul (2 : ℝ)
  have hd3 := (hasDerivAt_inv_sq_add (c := (3 : ℝ)) (by linarith)).const_mul (3 / 2 : ℝ)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  dsimp only [ratKernelDeriv₂]
  ring

private lemma continuousOn_ratKernel : ContinuousOn ratKernel (Ici 0) := by
  refine continuousOn_id.div ?_ fun x hx ↦ ?_
  · exact ((continuousOn_id.add continuousOn_const).mul
      (continuousOn_id.add continuousOn_const)).mul (continuousOn_id.add continuousOn_const)
  · have hx0 : 0 ≤ x := hx
    positivity

private lemma continuousOn_inv_pow_add (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ContinuousOn (fun x : ℝ ↦ ((x + c) ^ n)⁻¹) (Ici 0) :=
  ((Continuous.continuousOn (by fun_prop) :
      ContinuousOn (fun x : ℝ ↦ (x + c) ^ n) (Ici 0)).inv₀
    fun x hx ↦ pow_ne_zero n (by have hx0 : 0 ≤ x := hx; linarith))

private lemma continuousOn_ratKernelDeriv : ContinuousOn ratKernelDeriv (Ici 0) :=
  ((continuousOn_const.mul (continuousOn_inv_pow_add 1 zero_lt_one 2)).sub
    (continuousOn_const.mul (continuousOn_inv_pow_add 2 zero_lt_two 2))).add
    (continuousOn_const.mul (continuousOn_inv_pow_add 3 (by norm_num) 2))

private lemma continuousOn_ratKernelDeriv₂ : ContinuousOn ratKernelDeriv₂ (Ici 0) :=
  ((continuousOn_inv_pow_add 1 zero_lt_one 3).neg.add
    (continuousOn_const.mul (continuousOn_inv_pow_add 2 zero_lt_two 3))).sub
    (continuousOn_const.mul (continuousOn_inv_pow_add 3 (by norm_num) 3))

private lemma norm_ratKernelDeriv_le {t : ℝ} (ht : 0 ≤ t) :
    ‖ratKernelDeriv t‖ ≤ 4 * (t + 1) ^ (-2 : ℝ) := by
  have h1 := inv_sq_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 1)
  have h2 := inv_sq_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := inv_sq_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 3)
  have h1p : 0 ≤ ((t + 1) ^ 2)⁻¹ := by positivity
  have h2p : 0 ≤ ((t + 2) ^ 2)⁻¹ := by positivity
  have h3p : 0 ≤ ((t + 3) ^ 2)⁻¹ := by positivity
  rw [Real.norm_eq_abs]
  dsimp only [ratKernelDeriv]
  calc |1 / 2 * ((t + 1) ^ 2)⁻¹ - 2 * ((t + 2) ^ 2)⁻¹ + 3 / 2 * ((t + 3) ^ 2)⁻¹|
      ≤ |1 / 2 * ((t + 1) ^ 2)⁻¹ - 2 * ((t + 2) ^ 2)⁻¹| + |3 / 2 * ((t + 3) ^ 2)⁻¹| :=
        abs_add_le _ _
    _ ≤ (|1 / 2 * ((t + 1) ^ 2)⁻¹| + |2 * ((t + 2) ^ 2)⁻¹|) + |3 / 2 * ((t + 3) ^ 2)⁻¹| := by
        gcongr; exact abs_sub _ _
    _ = 1 / 2 * ((t + 1) ^ 2)⁻¹ + 2 * ((t + 2) ^ 2)⁻¹ + 3 / 2 * ((t + 3) ^ 2)⁻¹ := by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
    _ ≤ 1 / 2 * (t + 1) ^ (-2 : ℝ) + 2 * (t + 1) ^ (-2 : ℝ) + 3 / 2 * (t + 1) ^ (-2 : ℝ) := by
        gcongr
    _ = 4 * (t + 1) ^ (-2 : ℝ) := by ring

private lemma norm_ratKernelDeriv₂_le {t : ℝ} (ht : 0 ≤ t) :
    ‖ratKernelDeriv₂ t‖ ≤ 8 * (t + 1) ^ (-2 : ℝ) := by
  have h1 := inv_cube_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 1)
  have h2 := inv_cube_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := inv_cube_le_add_one_inv_sq ht (by norm_num : (1 : ℝ) ≤ 3)
  have h1p : 0 ≤ ((t + 1) ^ 3)⁻¹ := by positivity
  have h2p : 0 ≤ ((t + 2) ^ 3)⁻¹ := by positivity
  have h3p : 0 ≤ ((t + 3) ^ 3)⁻¹ := by positivity
  rw [Real.norm_eq_abs]
  dsimp only [ratKernelDeriv₂]
  calc |-((t + 1) ^ 3)⁻¹ + 4 * ((t + 2) ^ 3)⁻¹ - 3 * ((t + 3) ^ 3)⁻¹|
      ≤ |-((t + 1) ^ 3)⁻¹ + 4 * ((t + 2) ^ 3)⁻¹| + |3 * ((t + 3) ^ 3)⁻¹| := abs_sub _ _
    _ ≤ (|-((t + 1) ^ 3)⁻¹| + |4 * ((t + 2) ^ 3)⁻¹|) + |3 * ((t + 3) ^ 3)⁻¹| := by
        gcongr; exact abs_add_le _ _
    _ = ((t + 1) ^ 3)⁻¹ + 4 * ((t + 2) ^ 3)⁻¹ + 3 * ((t + 3) ^ 3)⁻¹ := by
        rw [abs_neg, abs_of_nonneg h1p, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
    _ ≤ (t + 1) ^ (-2 : ℝ) + 4 * (t + 1) ^ (-2 : ℝ) + 3 * (t + 1) ^ (-2 : ℝ) := by gcongr
    _ = 8 * (t + 1) ^ (-2 : ℝ) := by ring

private lemma integrableOn_cexp_neg_mul_ofReal_of_le {f : ℝ → ℝ} {C : ℝ} {z : ℂ}
    (hz : 0 ≤ z.re) (hf_cont : ContinuousOn f (Ici 0))
    (hf_bd : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * (t + 1) ^ (-2 : ℝ)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ (f t : ℂ)) (Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn (hf_cont.mono Ioi_subset_Ici_self)
    exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hcont.aestronglyMeasurable measurableSet_Ioi)
  refine (integrableOn_add_one_inv_sq.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, show (-z * (t : ℂ)).re = -(z.re * t) by simp]
  have hexp : Real.exp (-(z.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc Real.exp (-(z.re * t)) * ‖f t‖
      ≤ 1 * ‖f t‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
    _ = ‖f t‖ := one_mul _
    _ ≤ C * (t + 1) ^ (-2 : ℝ) := hf_bd t ht0

private lemma hasHalfPlaneDecay_laplace_ratKernel :
    HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform ratKernel) := by
  refine LaplaceTransform.hasHalfPlaneDecay_of_asymptotic_sq ?_ ?_
  · intro z₀ hz₀
    have hz₀_pos : 0 < z₀.re := hz₀
    let δ : ℝ := z₀.re / 2
    have hδ : 0 < δ := half_pos hz₀_pos
    have hre_ball : ∀ z ∈ Metric.ball z₀ δ, δ ≤ z.re := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - z₀)).trans hz.le)).1
      rw [Complex.sub_re] at h1
      dsimp only [δ] at h1 ⊢
      linarith
    have hmeas_rat : AEStronglyMeasurable (fun t : ℝ ↦ (ratKernel t : ℂ))
        (volume.restrict (Ioi 0)) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_ratKernel.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
    have hF_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ)) * (ratKernel t : ℂ))
        (Ioi 0) :=
      integrableOn_cexp_neg_mul_ofReal_of_le hz₀_pos.le continuousOn_ratKernel fun t ht ↦ by
        rw [Real.norm_of_nonneg (ratKernel_nonneg ht), one_mul]
        exact ratKernel_le_add_one_inv_sq ht
    have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
      (F := fun (z : ℂ) (t : ℝ) ↦ Complex.exp (-z * (t : ℂ)) * (ratKernel t : ℂ))
      (F' := fun (z : ℂ) (t : ℝ) ↦
        -(t : ℂ) * (Complex.exp (-z * (t : ℂ)) * (ratKernel t : ℂ)))
      (bound := fun t : ℝ ↦ Real.exp (-δ * t)) (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall fun _ ↦ (Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas_rat)
      hF_int
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hmeas_rat))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht z hz ↦ by
        have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0, norm_mul,
          Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg (ratKernel_nonneg ht0),
          show (-z * (t : ℂ)).re = -(z.re * t) by simp]
        have hle1 : t * ratKernel t ≤ 1 := mul_ratKernel_le_one ht0
        have hexp : Real.exp (-(z.re * t)) ≤ Real.exp (-δ * t) :=
          Real.exp_le_exp.mpr (by nlinarith [hre_ball z hz])
        calc t * (Real.exp (-(z.re * t)) * ratKernel t)
            = Real.exp (-(z.re * t)) * (t * ratKernel t) := by ring
          _ ≤ Real.exp (-(z.re * t)) * 1 := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos _).le
          _ = Real.exp (-(z.re * t)) := mul_one _
          _ ≤ Real.exp (-δ * t) := hexp)
      (exp_neg_integrableOn_Ioi 0 hδ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ z _ ↦ by
        have hlin : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z :=
          (((hasDerivAt_id z).neg).mul_const (t : ℂ)).congr_deriv (by simp)
        exact (hlin.cexp.mul_const _).congr_deriv (by ring))
    have heq : (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * (ratKernel t : ℂ)) =
        LaplaceTransform.laplaceTransform ratKernel := by
      ext z; rw [LaplaceTransform.laplaceTransform_def]
    rw [heq] at hdiff
    exact hdiff.2.differentiableAt.differentiableWithinAt
  · intro σ₁ hσ₁
    let C : ℝ := (∫ t in Ioi (0 : ℝ), 8 * (t + 1) ^ (-2 : ℝ)) + 1 / 6
    refine ⟨C, 1, fun z hz hnorm ↦ ?_⟩
    have hz_pos : 0 < z.re := lt_of_lt_of_le hσ₁ hz
    have hf0_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (ratKernel t : ℂ))
        (Ioi 0) :=
      integrableOn_cexp_neg_mul_ofReal_of_le hz_pos.le continuousOn_ratKernel fun t ht ↦ by
        rw [Real.norm_of_nonneg (ratKernel_nonneg ht), one_mul]
        exact ratKernel_le_add_one_inv_sq ht
    have hf1_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (ratKernelDeriv t : ℂ)) (Ioi 0) :=
      integrableOn_cexp_neg_mul_ofReal_of_le hz_pos.le continuousOn_ratKernelDeriv
        fun _ ht ↦ norm_ratKernelDeriv_le ht
    have hf2_int : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (ratKernelDeriv₂ t : ℂ)) (Ioi 0) :=
      integrableOn_cexp_neg_mul_ofReal_of_le hz_pos.le continuousOn_ratKernelDeriv₂
        fun _ ht ↦ norm_ratKernelDeriv₂_le ht
    have hibp := LaplaceTransform.complexLaplace_second_deriv_eq
      (f := fun t : ℝ ↦ (ratKernel t : ℂ))
      (f' := fun t : ℝ ↦ (ratKernelDeriv t : ℂ))
      (f'' := fun t : ℝ ↦ (ratKernelDeriv₂ t : ℂ)) (s := z)
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_ratKernel)
      (Complex.continuous_ofReal.comp_continuousOn continuousOn_ratKernelDeriv)
      (fun t ht ↦ (hasDerivAt_ratKernel ht).ofReal_comp)
      (fun t ht ↦ (hasDerivAt_ratKernelDeriv ht).ofReal_comp)
      hf0_int hf1_int hf2_int
    have h0 : ratKernel 0 = 0 := by simp [ratKernel]
    have h'0 : ratKernelDeriv 0 = 1 / 6 := by simp [ratKernelDeriv]; norm_num
    rw [h0, h'0, Complex.ofReal_zero, mul_zero, sub_zero] at hibp
    conv_rhs at hibp => rw [LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
    have hzsq : z ^ 2 * LaplaceTransform.laplaceTransform ratKernel z =
        LaplaceTransform.complexLaplace (fun t : ℝ ↦ (ratKernelDeriv₂ t : ℂ)) z +
          ((1 / 6 : ℝ) : ℂ) := by
      linear_combination -hibp
    have hbd_int : ‖LaplaceTransform.complexLaplace (fun t : ℝ ↦ (ratKernelDeriv₂ t : ℂ)) z‖ ≤
        ∫ t in Ioi (0 : ℝ), 8 * (t + 1) ^ (-2 : ℝ) := by
      rw [LaplaceTransform.complexLaplace_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_ae hf2_int.norm (integrableOn_add_one_inv_sq.const_mul 8) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
      rw [norm_mul, Complex.norm_exp, Complex.norm_real,
        show (-z * (t : ℂ)).re = -(z.re * t) by simp]
      have hexp : Real.exp (-(z.re * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-(z.re * t)) * ‖ratKernelDeriv₂ t‖
          ≤ 1 * ‖ratKernelDeriv₂ t‖ := mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
        _ = ‖ratKernelDeriv₂ t‖ := one_mul _
        _ ≤ 8 * (t + 1) ^ (-2 : ℝ) := norm_ratKernelDeriv₂_le ht0
    have hnorm_sq : ‖z‖ ^ 2 * ‖LaplaceTransform.laplaceTransform ratKernel z‖ ≤ C := by
      rw [← norm_pow, ← norm_mul, hzsq]
      calc ‖LaplaceTransform.complexLaplace (fun t : ℝ ↦ (ratKernelDeriv₂ t : ℂ)) z +
              ((1 / 6 : ℝ) : ℂ)‖
          ≤ ‖LaplaceTransform.complexLaplace (fun t : ℝ ↦ (ratKernelDeriv₂ t : ℂ)) z‖ +
              ‖((1 / 6 : ℝ) : ℂ)‖ := norm_add_le _ _
        _ ≤ (∫ t in Ioi (0 : ℝ), 8 * (t + 1) ^ (-2 : ℝ)) + 1 / 6 := by
            gcongr; simp
    have hz_pos_norm : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hnorm
    exact (le_div_iff₀ (pow_pos hz_pos_norm 2)).mpr (by linarith)

private lemma hasHalfPlaneDecay_const_mul {σ₀ : ℝ} {m : ℕ} {F : ℂ → ℂ} (c : ℂ)
    (hF : HasHalfPlaneDecay σ₀ m F) : HasHalfPlaneDecay σ₀ m (fun z : ℂ ↦ c * F z) := by
  refine hasHalfPlaneDecay_iff.mpr ⟨(differentiableOn_const c).mul hF.1, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hF.2 σ₁ hσ₁
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun z hz ↦ ?_⟩
  rw [norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg c)

private lemma hasHalfPlaneDecay_of_eqOn_pos {F G : ℂ → ℂ}
    (hG : HasHalfPlaneDecay 0 0 G) (hEq : ∀ z : ℂ, 0 < z.re → F z = G z) :
    HasHalfPlaneDecay 0 0 F := by
  refine hasHalfPlaneDecay_iff.mpr ⟨hG.1.congr fun z hz ↦ hEq z hz, fun σ₁ hσ₁ ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := hG.2 σ₁ hσ₁
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  rw [hEq z (lt_of_lt_of_le hσ₁ hz)]
  exact hb z hz

private lemma hasHalfPlaneDecay_linear_div_cubic (a b : ℂ) :
    HasHalfPlaneDecay 0 0 (fun z : ℂ ↦ (a * z + b) / ((z + 1) * (z + 2) * (z + 3))) := by
  refine LaplaceTransform.hasHalfPlaneDecay_of_asymptotic_sq ?_ ?_
  · refine DifferentiableOn.div
      ((differentiableOn_const a).mul differentiableOn_id |>.add (differentiableOn_const b))
      (((differentiableOn_id.add (differentiableOn_const 1)).mul
        (differentiableOn_id.add (differentiableOn_const 2))).mul
        (differentiableOn_id.add (differentiableOn_const 3))) fun z hz ↦ ?_
    have hz_pos : 0 < z.re := hz
    have h1 : z + 1 ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have h2 : z + 2 ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    have h3 : z + 3 ≠ 0 := fun h ↦ by
      have := congr_arg Complex.re h; simp at this; linarith
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  · intro σ₁ _
    refine ⟨8 * (‖a‖ + ‖b‖), 6, fun z _ hnorm ↦ ?_⟩
    have hn1 : ‖z‖ / 2 ≤ ‖z + 1‖ := by
      have h := norm_sub_le (z + 1) (1 : ℂ)
      simp only [add_sub_cancel_right, norm_one] at h
      linarith
    have hn2 : ‖z‖ / 2 ≤ ‖z + 2‖ := by
      have h := norm_sub_le (z + 2) (2 : ℂ)
      simp only [add_sub_cancel_right, show ‖(2 : ℂ)‖ = 2 by simp] at h
      linarith
    have hn3 : ‖z‖ / 2 ≤ ‖z + 3‖ := by
      have h := norm_sub_le (z + 3) (3 : ℂ)
      simp only [add_sub_cancel_right, show ‖(3 : ℂ)‖ = 3 by simp] at h
      linarith
    have hden : ‖z‖ ^ 3 / 8 ≤ ‖(z + 1) * (z + 2) * (z + 3)‖ := by
      rw [norm_mul, norm_mul]
      calc ‖z‖ ^ 3 / 8 = (‖z‖ / 2) * (‖z‖ / 2) * (‖z‖ / 2) := by ring
        _ ≤ ‖z + 1‖ * ‖z + 2‖ * ‖z + 3‖ := by gcongr
    have hnum : ‖a * z + b‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
      calc ‖a * z + b‖ ≤ ‖a * z‖ + ‖b‖ := norm_add_le _ _
        _ = ‖a‖ * ‖z‖ + ‖b‖ := by rw [norm_mul]
        _ ≤ ‖a‖ * ‖z‖ + ‖b‖ * ‖z‖ := by
            gcongr; exact le_mul_of_one_le_right (norm_nonneg _) (by linarith)
        _ = (‖a‖ + ‖b‖) * ‖z‖ := by ring
    have hz_pos : 0 < ‖z‖ := by linarith
    rw [norm_div]
    calc ‖a * z + b‖ / ‖(z + 1) * (z + 2) * (z + 3)‖
        ≤ ((‖a‖ + ‖b‖) * ‖z‖) / (‖z‖ ^ 3 / 8) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * (‖a‖ + ‖b‖) / ‖z‖ ^ 2 := by
          field_simp [hz_pos.ne']

private lemma integrableOn_cexp_neg_mul_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) {z : ℂ}
    (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      ((Real.exp (-a * t) : ℝ) : ℂ)) (Ioi 0) := by
  refine LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound (M := 1) (σ := -a)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_ (by linarith)
  intro t _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]

private lemma laplaceTransform_exp_neg_mul {a : ℝ} (ha : 0 ≤ a) {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform (fun t : ℝ ↦ Real.exp (-a * t)) z =
      (z + (a : ℂ))⁻¹ := by
  rw [← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
  have hfn : (fun t : ℝ ↦ ((Real.exp (-a * t) : ℝ) : ℂ)) =
      fun t : ℝ ↦ Complex.exp (-(a : ℂ) * (t : ℂ)) := by
    ext t
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hfn]
  exact LaplaceTransform.complexLaplace_exp_neg_mul' (by simpa using by linarith)

private lemma laplaceTransform_exp_triple (c₁ c₂ c₃ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    LaplaceTransform.laplaceTransform
        (fun t : ℝ ↦ c₁ * Real.exp (-t) + c₂ * Real.exp (-2 * t) + c₃ * Real.exp (-3 * t)) z =
      (c₁ : ℂ) * (z + 1)⁻¹ + (c₂ : ℂ) * (z + 2)⁻¹ + (c₃ : ℂ) * (z + 3)⁻¹ := by
  rw [← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
  let f₁ : ℝ → ℂ := fun t ↦ (c₁ : ℂ) * ((Real.exp (-1 * t) : ℝ) : ℂ)
  let f₂ : ℝ → ℂ := fun t ↦ (c₂ : ℂ) * ((Real.exp (-2 * t) : ℝ) : ℂ)
  let f₃ : ℝ → ℂ := fun t ↦ (c₃ : ℂ) * ((Real.exp (-3 * t) : ℝ) : ℂ)
  have hfn : (fun t : ℝ ↦ ((c₁ * Real.exp (-t) + c₂ * Real.exp (-2 * t) +
      c₃ * Real.exp (-3 * t) : ℝ) : ℂ)) = (f₁ + f₂) + f₃ := by
    ext t
    dsimp only [f₁, f₂, f₃, Pi.add_apply]
    rw [show (-1 : ℝ) * t = -t by ring]
    push_cast
    rfl
  have hi1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f₁ t) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_cexp_neg_mul_exp_neg_mul (a := 1) zero_le_one hz).const_mul (c₁ : ℂ))
      (fun t _ ↦ by dsimp only [f₁]; ring) measurableSet_Ioi
  have hi2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f₂ t) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_cexp_neg_mul_exp_neg_mul (a := 2) (by norm_num) hz).const_mul (c₂ : ℂ))
      (fun t _ ↦ by dsimp only [f₂]; ring) measurableSet_Ioi
  have hi3 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f₃ t) (Ioi 0) :=
    IntegrableOn.congr_fun
      ((integrableOn_cexp_neg_mul_exp_neg_mul (a := 3) (by norm_num) hz).const_mul (c₃ : ℂ))
      (fun t _ ↦ by dsimp only [f₃]; ring) measurableSet_Ioi
  have hi12 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * (f₁ + f₂) t) (Ioi 0) :=
    (hi1.add hi2).congr_fun (fun t _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
  rw [hfn, LaplaceTransform.complexLaplace_add hi12 hi3,
    LaplaceTransform.complexLaplace_add hi1 hi2]
  simp only [f₁, f₂, f₃, LaplaceTransform.complexLaplace_const_mul,
    LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
  rw [laplaceTransform_exp_neg_mul zero_le_one hz,
    laplaceTransform_exp_neg_mul (by norm_num) hz,
    laplaceTransform_exp_neg_mul (by norm_num) hz]
  norm_num

/-- Non-degenerate joint-hypothesis non-vacuity witness for
`iterated_laplace_inversion_recovery` with $p = 2$, $\sigma_0 = 0$, $\sigma_1 = \sigma_2 = 1$,
$D(\lambda) = e^{-\lambda} - 2 e^{-2\lambda} + e^{-3\lambda} = e^{-\lambda}(1 - e^{-\lambda})^2 > 0$
on $(0, \infty)$, and $Q_{\mathbb{C}}(z) = \mathcal{L}[2x / ((x+1)(x+2)(x+3))](z)$. -/
theorem iterated_laplace_inversion_recovery_witness :
    ∃ (p σ₀ σ₁ σ₂ : ℝ) (D g : ℝ → ℝ) (Q_c : ℂ → ℂ),
      0 < p ∧ 0 ≤ σ₀ ∧ σ₀ < σ₁ ∧ 0 < σ₂ ∧
      (∃ lam ∈ Ioi (0 : ℝ), D lam ≠ 0) ∧
      (∀ lam ∈ Ioi (0 : ℝ), 0 < D lam) ∧
      HasHalfPlaneDecay σ₀ 0 Q_c ∧
      (∀ r : ℝ, σ₀ < r →
        (Q_c r).re = (Real.Gamma p)⁻¹ * LaplaceTransform.realLaplaceTransform
          (fun x : ℝ ↦ x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x) r) ∧
      IntegrableOn (fun x : ℝ ↦ Real.exp (-((σ₀ + 1) * x)) *
        ((Real.Gamma p)⁻¹ * x ^ (p - 1) * LaplaceTransform.realLaplaceTransform D x)) (Ioi 0) ∧
      HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform D) ∧
      ContinuousOn D (Ioi 0) ∧
      IntegrableOn (fun lam : ℝ ↦ Real.exp (-((σ₀ + 1) * lam)) * D lam) (Ioi 0) ∧
      (∀ τ : ℝ, 0 < τ → recoverDfrt p D τ = g τ) := by
  let D : ℝ → ℝ := fun lam ↦ Real.exp (-lam) - 2 * Real.exp (-2 * lam) + Real.exp (-3 * lam)
  let Q_c : ℂ → ℂ := LaplaceTransform.laplaceTransform (fun x : ℝ ↦ 2 * ratKernel x)
  have hD_pos : ∀ lam ∈ Ioi (0 : ℝ), 0 < D lam := fun lam hlam ↦ by
    have hlam_pos : 0 < lam := hlam
    have hexp_lt : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hfac : D lam = Real.exp (-lam) * (1 - Real.exp (-lam)) ^ 2 := by
      dsimp only [D]
      have h2 : Real.exp (-2 * lam) = Real.exp (-lam) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (-3 * lam) = Real.exp (-lam) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h2, h3]
      ring
    rw [hfac]
    exact mul_pos (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hexp_lt))
  have hLD_eq : ∀ z : ℂ, 0 < z.re →
      LaplaceTransform.laplaceTransform D z = 2 / ((z + 1) * (z + 2) * (z + 3)) := by
    intro z hz
    have hD_eq : D = fun t : ℝ ↦
        (1 : ℝ) * Real.exp (-t) + (-2 : ℝ) * Real.exp (-2 * t) + (1 : ℝ) * Real.exp (-3 * t) := by
      ext t; dsimp only [D]; ring
    rw [hD_eq, laplaceTransform_exp_triple 1 (-2) 1 hz]
    have h1 : z + 1 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    have h2 : z + 2 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    have h3 : z + 3 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    push_cast
    field_simp [h1, h2, h3]
    ring
  have hLD_real : ∀ x : ℝ, 0 < x →
      LaplaceTransform.realLaplaceTransform D x = 2 / ((x + 1) * (x + 2) * (x + 3)) := by
    intro x hx
    have h := congr_arg Complex.re (hLD_eq (x : ℂ) (by simpa using hx))
    rw [LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re] at h
    rw [h]
    norm_cast
  have hQ_eq_fn : Q_c = fun z : ℂ ↦ (2 : ℂ) * LaplaceTransform.laplaceTransform ratKernel z := by
    ext z
    dsimp only [Q_c]
    rw [← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform,
      ← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
    have hcast : (fun x : ℝ ↦ ((2 * ratKernel x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (2 : ℂ) * (ratKernel x : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, LaplaceTransform.complexLaplace_const_mul]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    simp
  refine ⟨2, 0, 1, 1, D, recoverDfrt 2 D, Q_c, by norm_num, le_rfl, zero_lt_one, zero_lt_one,
    ⟨1, zero_lt_one, (hD_pos 1 zero_lt_one).ne'⟩, hD_pos, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · rw [hQ_eq_fn]
    exact hasHalfPlaneDecay_const_mul 2 hasHalfPlaneDecay_laplace_ratKernel
  · intro r _
    dsimp only [Q_c]
    rw [LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re, hG2, inv_one, one_mul,
      LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hx
    rw [hLD_real x hx0, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    dsimp only [ratKernel]
    ring
  · have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-((0 + 1) * x)) *
        ((Real.Gamma 2)⁻¹ * x ^ ((2 : ℝ) - 1) * LaplaceTransform.realLaplaceTransform D x))
        (volume.restrict (Ioi 0)) := by
      have heq : EqOn (fun x : ℝ ↦ Real.exp (-x) * (2 * ratKernel x))
          (fun x : ℝ ↦ Real.exp (-((0 + 1) * x)) *
            ((Real.Gamma 2)⁻¹ * x ^ ((2 : ℝ) - 1) * LaplaceTransform.realLaplaceTransform D x))
          (Ioi 0) := fun x hx ↦ by
        have hx0 : 0 < x := hx
        dsimp only
        rw [hG2, inv_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
          hLD_real x hx0, zero_add, one_mul]
        dsimp only [ratKernel]
        ring
      have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x) * (2 * ratKernel x)) (Ioi 0) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.mul (continuousOn_ratKernel.mono Ioi_subset_Ici_self))
      exact (hcont.congr fun x hx ↦ (heq hx).symm).aestronglyMeasurable measurableSet_Ioi
    refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [hG2, inv_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      hLD_real x hx0, zero_add, one_mul, Real.norm_of_nonneg (by positivity)]
    have hbd : x * (2 / ((x + 1) * (x + 2) * (x + 3))) ≤ 2 := by
      have hk := ratKernel_le_one hx0.le
      dsimp only [ratKernel] at hk
      calc x * (2 / ((x + 1) * (x + 2) * (x + 3)))
          = 2 * (x / ((x + 1) * (x + 2) * (x + 3))) := by ring
        _ ≤ 2 * 1 := by linarith
        _ = 2 := by norm_num
    calc Real.exp (-x) * (x * (2 / ((x + 1) * (x + 2) * (x + 3))))
        ≤ Real.exp (-x) * 2 := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      _ = 2 * Real.exp (-1 * x) := by ring
  · refine hasHalfPlaneDecay_of_eqOn_pos (hasHalfPlaneDecay_linear_div_cubic 0 2) fun z hz ↦ ?_
    rw [hLD_eq z hz, zero_mul, zero_add]
  · dsimp only [D]; fun_prop
  · have hcont : ContinuousOn (fun lam : ℝ ↦ Real.exp (-((0 + 1) * lam)) * D lam) (Ioi 0) := by
      dsimp only [D]; fun_prop
    refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 4).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hlam0 : 0 ≤ lam := (mem_Ioi.mp hlam).le
    have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (-2 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he3 : Real.exp (-3 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hD_bd : ‖D lam‖ ≤ 4 := by
      rw [Real.norm_eq_abs]
      dsimp only [D]
      calc |Real.exp (-lam) - 2 * Real.exp (-2 * lam) + Real.exp (-3 * lam)|
          ≤ |Real.exp (-lam) - 2 * Real.exp (-2 * lam)| + |Real.exp (-3 * lam)| := abs_add_le _ _
        _ ≤ (|Real.exp (-lam)| + |2 * Real.exp (-2 * lam)|) + |Real.exp (-3 * lam)| := by
            gcongr; exact abs_sub _ _
        _ = Real.exp (-lam) + 2 * Real.exp (-2 * lam) + Real.exp (-3 * lam) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity)]
        _ ≤ 1 + 2 * 1 + 1 := by gcongr
        _ = 4 := by norm_num
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, zero_add, one_mul]
    calc Real.exp (-lam) * ‖D lam‖ ≤ Real.exp (-lam) * 4 :=
          mul_le_mul_of_nonneg_left hD_bd (Real.exp_pos _).le
      _ = 4 * Real.exp (-1 * lam) := by ring

/-- Non-degenerate joint-hypothesis non-vacuity witness for
`iterated_laplace_inversion_recovery_one` with $\sigma_0 = 0$, $\sigma_1 = \sigma_2 = 1$,
$D(\lambda) = e^{-\lambda} - 4 e^{-2\lambda} + 3 e^{-3\lambda}$, and
$Q_{\mathbb{C}}(z) = \mathcal{L}[-2x / ((x+1)(x+2)(x+3))](z)$. -/
theorem iterated_laplace_inversion_recovery_one_witness :
    ∃ (σ₀ σ₁ σ₂ : ℝ) (D g : ℝ → ℝ) (Q_c : ℂ → ℂ),
      0 ≤ σ₀ ∧ σ₀ < σ₁ ∧ 0 < σ₂ ∧
      (∃ lam ∈ Ioi (0 : ℝ), D lam ≠ 0) ∧
      HasHalfPlaneDecay σ₀ 0 Q_c ∧
      (∀ r : ℝ, σ₀ < r →
        (Q_c r).re = LaplaceTransform.realLaplaceTransform
          (LaplaceTransform.realLaplaceTransform D) r) ∧
      IntegrableOn (fun x : ℝ ↦ Real.exp (-((σ₀ + 1) * x)) *
        LaplaceTransform.realLaplaceTransform D x) (Ioi 0) ∧
      HasHalfPlaneDecay 0 0 (LaplaceTransform.laplaceTransform D) ∧
      ContinuousOn D (Ioi 0) ∧
      IntegrableOn (fun lam : ℝ ↦ Real.exp (-((σ₀ + 1) * lam)) * D lam) (Ioi 0) ∧
      (∀ τ : ℝ, 0 < τ → τ⁻¹ * D τ⁻¹ = g τ) := by
  let D : ℝ → ℝ := fun lam ↦ Real.exp (-lam) - 4 * Real.exp (-2 * lam) + 3 * Real.exp (-3 * lam)
  let Q_c : ℂ → ℂ := LaplaceTransform.laplaceTransform (fun x : ℝ ↦ -2 * ratKernel x)
  have hD_ne : D 2 ≠ 0 := by
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp2 : 4 < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [hsq]
      nlinarith
    have hexp_neg2 : Real.exp (-2 : ℝ) < 1 / 4 := by
      rw [Real.exp_neg]
      exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    have hfac : D 2 = Real.exp (-2 : ℝ) * (1 - Real.exp (-2 : ℝ)) *
        (1 - 3 * Real.exp (-2 : ℝ)) := by
      dsimp only [D]
      have h2 : Real.exp (-2 * (2 : ℝ)) = Real.exp (-2 : ℝ) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have h3 : Real.exp (-3 * (2 : ℝ)) = Real.exp (-2 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [h2, h3]
      ring
    have hpos : 0 < D 2 := by
      rw [hfac]
      exact mul_pos (mul_pos (Real.exp_pos _) (by linarith)) (by linarith)
    exact hpos.ne'
  have hLD_eq : ∀ z : ℂ, 0 < z.re →
      LaplaceTransform.laplaceTransform D z = -2 * z / ((z + 1) * (z + 2) * (z + 3)) := by
    intro z hz
    have hD_eq : D = fun t : ℝ ↦
        (1 : ℝ) * Real.exp (-t) + (-4 : ℝ) * Real.exp (-2 * t) + (3 : ℝ) * Real.exp (-3 * t) := by
      ext t; dsimp only [D]; ring
    rw [hD_eq, laplaceTransform_exp_triple 1 (-4) 3 hz]
    have h1 : z + 1 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    have h2 : z + 2 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    have h3 : z + 3 ≠ 0 := fun h ↦ by have := congr_arg Complex.re h; simp at this; linarith
    push_cast
    field_simp [h1, h2, h3]
    ring
  have hLD_real : ∀ x : ℝ, 0 < x →
      LaplaceTransform.realLaplaceTransform D x = -2 * ratKernel x := by
    intro x hx
    have h := congr_arg Complex.re (hLD_eq (x : ℂ) (by simpa using hx))
    rw [LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re] at h
    rw [h]
    dsimp only [ratKernel]
    norm_cast
    ring
  have hQ_eq_fn : Q_c = fun z : ℂ ↦ (-2 : ℂ) * LaplaceTransform.laplaceTransform ratKernel z := by
    ext z
    dsimp only [Q_c]
    rw [← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform,
      ← LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform]
    have hcast : (fun x : ℝ ↦ ((-2 * ratKernel x : ℝ) : ℂ)) =
        fun x : ℝ ↦ (-2 : ℂ) * (ratKernel x : ℂ) := by
      ext x; push_cast; rfl
    rw [hcast, LaplaceTransform.complexLaplace_const_mul]
  refine ⟨0, 1, 1, D, fun τ ↦ τ⁻¹ * D τ⁻¹, Q_c, le_rfl, zero_lt_one, zero_lt_one,
    ⟨2, by norm_num, hD_ne⟩, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · rw [hQ_eq_fn]
    exact hasHalfPlaneDecay_const_mul (-2) hasHalfPlaneDecay_laplace_ratKernel
  · intro r _
    dsimp only [Q_c]
    rw [LaplaceTransform.laplaceTransform_ofReal, Complex.ofReal_re,
      LaplaceTransform.realLaplaceTransform_def, LaplaceTransform.realLaplaceTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [hLD_real x hx]
  · have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-((0 + 1) * x)) *
        LaplaceTransform.realLaplaceTransform D x) (volume.restrict (Ioi 0)) := by
      have heq : EqOn (fun x : ℝ ↦ Real.exp (-x) * (-2 * ratKernel x))
          (fun x : ℝ ↦ Real.exp (-((0 + 1) * x)) *
            LaplaceTransform.realLaplaceTransform D x) (Ioi 0) := fun x hx ↦ by
        dsimp only
        rw [hLD_real x hx, zero_add, one_mul]
      have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x) * (-2 * ratKernel x)) (Ioi 0) :=
        (Continuous.continuousOn (by fun_prop)).mul
          (continuousOn_const.mul (continuousOn_ratKernel.mono Ioi_subset_Ici_self))
      exact (hcont.congr fun x hx ↦ (heq hx).symm).aestronglyMeasurable measurableSet_Ioi
    refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 2).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    rw [hLD_real x hx0, zero_add, one_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      norm_mul, show ‖(-2 : ℝ)‖ = 2 by norm_num, Real.norm_of_nonneg (ratKernel_nonneg hx0.le)]
    have hk := ratKernel_le_one hx0.le
    calc Real.exp (-x) * (2 * ratKernel x)
        ≤ Real.exp (-x) * (2 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hk zero_le_two) (Real.exp_pos _).le
      _ = 2 * Real.exp (-1 * x) := by ring
  · refine hasHalfPlaneDecay_of_eqOn_pos (hasHalfPlaneDecay_linear_div_cubic (-2) 0)
      fun z hz ↦ ?_
    rw [hLD_eq z hz, add_zero]
  · dsimp only [D]; fun_prop
  · have hcont : ContinuousOn (fun lam : ℝ ↦ Real.exp (-((0 + 1) * lam)) * D lam) (Ioi 0) := by
      dsimp only [D]; fun_prop
    refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul 8).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam hlam
    have hlam0 : 0 ≤ lam := (mem_Ioi.mp hlam).le
    have he1 : Real.exp (-lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he2 : Real.exp (-2 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he3 : Real.exp (-3 * lam) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hD_bd : ‖D lam‖ ≤ 8 := by
      rw [Real.norm_eq_abs]
      dsimp only [D]
      calc |Real.exp (-lam) - 4 * Real.exp (-2 * lam) + 3 * Real.exp (-3 * lam)|
          ≤ |Real.exp (-lam) - 4 * Real.exp (-2 * lam)| + |3 * Real.exp (-3 * lam)| :=
            abs_add_le _ _
        _ ≤ (|Real.exp (-lam)| + |4 * Real.exp (-2 * lam)|) + |3 * Real.exp (-3 * lam)| := by
            gcongr; exact abs_sub _ _
        _ = Real.exp (-lam) + 4 * Real.exp (-2 * lam) + 3 * Real.exp (-3 * lam) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by positivity)]
        _ ≤ 1 + 4 * 1 + 3 * 1 := by gcongr
        _ = 8 := by norm_num
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, zero_add, one_mul]
    calc Real.exp (-lam) * ‖D lam‖ ≤ Real.exp (-lam) * 8 :=
          mul_le_mul_of_nonneg_left hD_bd (Real.exp_pos _).le
      _ = 8 * Real.exp (-1 * lam) := by ring

end Papers.arxiv_2401_06490

end
