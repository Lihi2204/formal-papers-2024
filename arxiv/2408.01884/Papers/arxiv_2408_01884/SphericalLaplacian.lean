module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Michael M. H. Pang,
   "Optimal power‐weighted Birman–Hardy–Rellich‐type inequalities on finite intervals and
   annuli", arXiv:2408.01884, https://arxiv.org/abs/2408.01884, DOI:
   https://doi.org/10.1112/blms.70063. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2408_01884.RadialBesselRellich
public import Papers.arxiv_2408_01884.SphericalHarmonics

import PaperLib.Analysis.Harmonic.Polyharmonic
import PaperLib.Analysis.PDE.PolyharmonicGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Radial Bessel Mode Identity for the Laplacian on Multi-Dimensional Annuli

This module formalizes the radial Bessel mode identity for `-Δf` on spherical-harmonic projections
from Section 4 (Lemma 4.2, `\lb{l4.2}`) of Fritz Gesztesy and Michael M. H. Pang, *Optimal
Power-Weighted Birman--Hardy--Rellich-type Inequalities on Finite Intervals and Annuli*
(`arXiv:2408.01884`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2408.01884».sphericalMode_neg_laplacian_eq_radialBesselOp`:
  real radial Bessel mode equation `sphericalMode (-Δ f) j ℓ r = radialBesselOp n λ_j ...`.
* `Papers.«arxiv-2408.01884».radialBesselOpScalar`,
  `Papers.«arxiv-2408.01884».radialBesselOpScalar_real`,
  `Papers.«arxiv-2408.01884».re_radialBesselOpScalar`,
  `Papers.«arxiv-2408.01884».im_radialBesselOpScalar`,
  `Papers.«arxiv-2408.01884».sphericalMode_neg_laplacian_eq_radialBesselOpScalar`:
  `[RCLike 𝕜]` scalar-polymorphic radial Bessel operator and mode identity for `-Δf`.

## Source correspondence

Formalizes the radial Bessel mode equation underlying Lemma 4.2 `(ii)` (`\lb{l4.2}`, eq.
`\lb{4.10}`) of `main.tex` (`arXiv:2408.01884`):
* `sphericalMode_neg_laplacian_eq_radialBesselOp`,
  `sphericalMode_neg_laplacian_eq_radialBesselOpScalar`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_01884

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

/-! ### Radial Bessel mode identity for `-Δf` -/

private lemma norm_smul_sphere_pos {n : ℕ} {r : ℝ} (hr : 0 < r)
    (θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
  rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr.le]

private lemma hasCompactSupport_fderiv_apply {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : HasCompactSupport u) (v : EuclideanSpace ℝ (Fin n)) :
    HasCompactSupport (fun x ↦ fderiv ℝ u x v) := by
  refine HasCompactSupport.of_support_subset_isCompact hu fun x hx ↦
    Classical.byContradiction fun hnot ↦ ?_
  have hev : u =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by dsimp only; rw [hev.fderiv_eq]; simp)

private lemma contDiffAt_deriv_of_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) : ContDiffAt ℝ 1 (deriv g) r := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hcd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
  exact ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp r
    hcd).congr_of_eventuallyEq (by
      filter_upwards [hu] with s hs; exact (hf' s hs).hasDerivAt.deriv)

private lemma deriv_deriv_mul_of_hasDerivAt {u u' v v' : ℝ → ℝ} {r u'' v'' : ℝ}
    (hu : ∀ s, HasDerivAt u (u' s) s) (hv : ∀ s, HasDerivAt v (v' s) s)
    (hu' : HasDerivAt u' u'' r) (hv' : HasDerivAt v' v'' r) :
    deriv (deriv (fun s ↦ u s * v s)) r = u'' * v r + 2 * u' r * v' r + u r * v'' := by
  have hd : deriv (fun s ↦ u s * v s) = fun s ↦ u' s * v s + u s * v' s :=
    funext fun s ↦ ((hu s).fun_mul (hv s)).deriv
  have hdd : HasDerivAt (fun s ↦ u' s * v s + u s * v' s)
      ((u'' * v r + u' r * v' r) + (u' r * v' r + u r * v'')) r :=
    (hu'.fun_mul (hv r)).add ((hu r).fun_mul hv')
  rw [hd, hdd.deriv]; ring

private lemma green_second_identity_compactSupport {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiff ℝ 2 u) (hu_supp : HasCompactSupport u) (hv : ContDiff ℝ 2 v) :
    ∫ x, u x * (-Δ v x) = ∫ x, (-Δ u x) * v x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdu := hu.fderiv_right (m := 1) (by norm_num)
  have hdv := hv.fderiv_right (m := 1) (by norm_num)
  let du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ fderiv ℝ u y (b i)
  let dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i y ↦ fderiv ℝ v y (b i)
  have hdu_i : ∀ i, ContDiff ℝ 1 (du i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hdu
  have hdv_i : ∀ i, ContDiff ℝ 1 (dv i) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).contDiff.comp hdv
  have hddu_c : ∀ i, Continuous (fun x ↦ fderiv ℝ (du i) x (b i)) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      ((hdu_i i).fderiv_right (m := 0) (by norm_num)).continuous
  have hddv_c : ∀ i, Continuous (fun x ↦ fderiv ℝ (dv i) x (b i)) := fun i ↦
    (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
      ((hdv_i i).fderiv_right (m := 0) (by norm_num)).continuous
  have hdu_s : ∀ i, HasCompactSupport (du i) :=
    fun i ↦ hasCompactSupport_fderiv_apply hu_supp (b i)
  have hddu_s : ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ (du i) x (b i)) :=
    fun i ↦ hasCompactSupport_fderiv_apply (hdu_s i) (b i)
  have hlhs : ∫ x, u x * (-Δ v x) = -∑ i : Fin n, ∫ x, u x * fderiv ℝ (dv i) x (b i) := by
    have hΔv : ∀ x, Δ v x = ∑ i : Fin n, fderiv ℝ (dv i) x (b i) :=
      fun x ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hdv.differentiable one_ne_zero x)
    simp_rw [mul_neg, integral_neg, hΔv, Finset.mul_sum]
    exact congrArg Neg.neg (integral_sum_univ fun i ↦
      (hu.continuous.mul (hddv_c i)).integrable_of_hasCompactSupport hu_supp.mul_right)
  have hrhs : ∫ x, (-Δ u x) * v x = -∑ i : Fin n, ∫ x, fderiv ℝ (du i) x (b i) * v x := by
    have hΔu : ∀ x, Δ u x = ∑ i : Fin n, fderiv ℝ (du i) x (b i) :=
      fun x ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hdu.differentiable one_ne_zero x)
    simp_rw [neg_mul, integral_neg, hΔu, Finset.sum_mul]
    exact congrArg Neg.neg (integral_sum_univ fun i ↦
      ((hddu_c i).mul hv.continuous).integrable_of_hasCompactSupport (hddu_s i).mul_right)
  rw [hlhs, hrhs]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hibp1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := u) (g := dv i) (v := b i)
    (((hdu_i i).continuous.mul (hdv_i i).continuous).integrable_of_hasCompactSupport
      (hdu_s i).mul_right)
    ((hu.continuous.mul (hddv_c i)).integrable_of_hasCompactSupport hu_supp.mul_right)
    ((hu.continuous.mul (hdv_i i).continuous).integrable_of_hasCompactSupport hu_supp.mul_right)
    (fun x _ ↦ hu.differentiable (by norm_num) x)
    (fun x _ ↦ (hdv_i i).differentiable one_ne_zero x)
  have hibp2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := du i) (g := v) (v := b i)
    (((hddu_c i).mul hv.continuous).integrable_of_hasCompactSupport (hddu_s i).mul_right)
    (((hdu_i i).continuous.mul (hdv_i i).continuous).integrable_of_hasCompactSupport
      (hdu_s i).mul_right)
    (((hdu_i i).continuous.mul hv.continuous).integrable_of_hasCompactSupport (hdu_s i).mul_right)
    (fun x _ ↦ (hdu_i i).differentiable one_ne_zero x)
    (fun x _ ↦ hv.differentiable (by norm_num) x)
  dsimp only [du, dv] at hibp1 hibp2; linarith

private lemma neg_laplacian_normSq_bump_mul_harmonic {n : ℕ} [NeZero n] (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hts : tsupport χ ⊆ Set.Ioo (a ^ 2) (b ^ 2)) :
    ∃ Ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 2 Ψ ∧ HasCompactSupport Ψ ∧
      (∀ {r : ℝ}, 0 < r → ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        Ψ (r • (θ : EuclideanSpace ℝ (Fin n))) =
          (χ (r ^ 2) * r ^ j) * sphericalHarmonicBasisFun n j ℓ θ) ∧
      (∀ {r : ℝ}, 0 < r → ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (-Δ Ψ) (r • (θ : EuclideanSpace ℝ (Fin n))) =
          radialBesselOp n (sphereLaplacePosEig n j) (fun s ↦ χ (s ^ 2) * s ^ j) r *
            sphericalHarmonicBasisFun n j ℓ θ) := by
  obtain ⟨p, hp_mem, hp_eval⟩ :=
    MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp (sphericalHarmonicBasisFun_mem n j ℓ)
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp_mem
  let P : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ MvPolynomial.eval y p
  have hP_cd : ContDiff ℝ 2 P := (contDiff_eval_euclidean p).of_le (by simp)
  have hP_lap : ∀ x : EuclideanSpace ℝ (Fin n), Δ P x = 0 := fun x ↦ by
    have h := congr_fun (MvPolynomial.laplacian_eval_euclidean p) x; simp [P, hp_lap] at h ⊢
  let Ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ χ (‖y‖ ^ 2) * P y
  have hΨ_supp : HasCompactSupport Ψ :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) b) fun x hx ↦ by
    have hmem_ts : ‖x‖ ^ 2 ∈ tsupport χ := subset_tsupport χ fun h0 ↦ hx (by simp [Ψ, h0])
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x, (hts hmem_ts).2, ha.trans hab]
  have hP_smul : ∀ {r : ℝ}, 0 < r → ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      P (r • (θ : EuclideanSpace ℝ (Fin n))) = r ^ j * sphericalHarmonicBasisFun n j ℓ θ :=
    fun _ θ ↦ by
      dsimp only [P]
      rw [show ((_ • (θ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
          _ • ((θ : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) from rfl,
        hp_hom.eval_smul, ← MvPolynomial.sphereEval_apply, hp_eval]
  refine ⟨Ψ, (hχ.comp (contDiff_norm_sq ℝ)).mul hP_cd, hΨ_supp, fun {r} hr θ ↦ ?_,
    fun {r} hr θ ↦ ?_⟩
  · dsimp only [Ψ]; rw [norm_smul_sphere_pos hr θ, hP_smul hr θ, mul_assoc]
  · let ψ : ℝ → ℝ := fun s ↦ χ (s ^ 2) * s ^ j
    have hψ_cd : ContDiff ℝ 2 ψ := (hχ.comp (contDiff_id.pow 2)).mul (contDiff_id.pow j)
    have hp2 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * s) s := fun s ↦ by
      simpa [mul_comm] using hasDerivAt_pow 2 s
    have hχ1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ χ (t ^ 2)) (deriv χ (s ^ 2) * (2 * s)) s :=
      fun s ↦ (hχ.differentiable (by norm_num) (s ^ 2)).hasDerivAt.comp s (hp2 s)
    have hχ2 : HasDerivAt (fun s : ℝ ↦ deriv χ (s ^ 2) * (2 * s))
        ((deriv (deriv χ) (r ^ 2) * (2 * r)) * (2 * r) + deriv χ (r ^ 2) * 2) r :=
      (((contDiffAt_deriv_of_two (hχ.contDiffAt (x := r ^ 2))).differentiableAt
        one_ne_zero).hasDerivAt.comp_of_eq r (hp2 r) rfl).fun_mul
        (by simpa using (hasDerivAt_id r).const_mul (2 : ℝ))
    have hpow1 : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ j) ((j : ℝ) * s ^ (j - 1)) s :=
      fun s ↦ by simpa using hasDerivAt_pow j s
    have hpow2 : HasDerivAt (fun s : ℝ ↦ (j : ℝ) * s ^ (j - 1))
        ((j : ℝ) * ((j - 1 : ℕ) : ℝ) * r ^ (j - 2)) r := by
      cases j with
      | zero => simp [hasDerivAt_const]
      | succ m =>
        simpa [Nat.cast_succ, mul_assoc] using ((hasDerivAt_pow m r).const_mul ((m + 1 : ℕ) : ℝ))
    have hhom_ray : ∀ t : ℝ, 0 < t → P (t • (r • (θ : EuclideanSpace ℝ (Fin n)))) =
        t ^ j * P (r • (θ : EuclideanSpace ℝ (Fin n))) := fun t _ ↦ by
      dsimp only [P]
      let u := r • (θ : EuclideanSpace ℝ (Fin n))
      rw [show ((t • u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) =
          t • ((u : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) from rfl,
        hp_hom.eval_smul]
    rw [Pi.neg_apply, TauCeti.PDE.laplacian_radial_mul_harmonic
        hχ.contDiffAt hP_cd.contDiffAt hhom_ray (hP_lap _),
      norm_smul_sphere_pos hr θ, hP_smul hr θ,
      radialBesselOp_eq_of_contDiffAt hψ_cd.contDiffAt hr, sphereLaplacePosEig_def,
      show r ^ (-2 : ℝ) = (r⁻¹) ^ 2 by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hr.le, Real.rpow_natCast,
          inv_pow],
      deriv_deriv_mul_of_hasDerivAt hχ1 hpow1 hχ2 hpow2, ((hχ1 r).fun_mul (hpow1 r)).deriv]
    rcases j with _ | _ | k
    · simp; field_simp [hr.ne']; ring
    · simp; field_simp [hr.ne']; ring
    · rw [show r ^ (k + 2) = r ^ k * r ^ 2 by ring,
        show r ^ (k + 2 - 1) = r ^ k * r by rw [show k + 2 - 1 = k + 1 by omega]; ring]
      simp only [show k + 2 - 2 = k by omega]; push_cast; field_simp [hr.ne']; ring

private lemma continuousOn_radialBessel_formula (n : ℕ) (lam : ℝ) {H : ℝ → ℝ} {s : Set ℝ}
    (hs : ∀ r ∈ s, r ≠ 0) (hH : ContinuousOn H s) (hdH : ContinuousOn (deriv H) s)
    (hddH : ContinuousOn (deriv (deriv H)) s) :
    ContinuousOn (fun r ↦ -deriv (deriv H) r - ((n : ℝ) - 1) * r⁻¹ * deriv H r +
      lam * r ^ (-2 : ℝ) * H r) s :=
  ((hddH.neg.sub ((continuousOn_const.mul (continuousOn_id.inv₀ hs)).mul hdH)).add
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun r hr ↦ Or.inl (hs r hr))).mul hH))

private lemma radialBesselOp_self_adjoint_interval {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (lam : ℝ) {ψ F : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψa : ψ =ᶠ[𝓝 a] 0) (hψb : ψ =ᶠ[𝓝 b] 0) (hF : ContDiffOn ℝ 2 F (Set.Ioi 0)) :
    ∫ r in a..b, r ^ (n - 1) * radialBesselOp n lam ψ r * F r =
      ∫ r in a..b, r ^ (n - 1) * ψ r * radialBesselOp n lam F r := by
  have hn1 : 1 ≤ n := NeZero.pos n
  have hF_at : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 2 F r := fun r hr ↦
    hF.contDiffAt (isOpen_Ioi.mem_nhds hr)
  have hdF_at : ∀ r : ℝ, 0 < r → ContDiffAt ℝ 1 (deriv F) r := fun r hr ↦
    contDiffAt_deriv_of_two (hF_at r hr)
  have hdψ : ContDiff ℝ 1 (deriv ψ) := by
    simpa only [iteratedDeriv_one] using
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1).mp hψ).2
  let W : ℝ → ℝ := fun r ↦ r ^ (n - 1) * (ψ r * deriv F r - deriv ψ r * F r)
  let W' : ℝ → ℝ := fun r ↦
    r ^ (n - 1) * (radialBesselOp n lam ψ r * F r - ψ r * radialBesselOp n lam F r)
  have hW_deriv : ∀ r ∈ Set.uIcc a b, HasDerivAt W (W' r) r := fun r hr ↦ by
    rw [Set.uIcc_of_le hab.le] at hr; have hrpos : 0 < r := ha.trans_le hr.1
    refine ((hasDerivAt_pow (n - 1) r).fun_mul
      (((hψ.differentiable (by norm_num) r).hasDerivAt.fun_mul
          (((hdF_at r hrpos).differentiableAt one_ne_zero).hasDerivAt)).sub
        ((hdψ.differentiable one_ne_zero r).hasDerivAt.fun_mul
          (((hF_at r hrpos).differentiableAt (by norm_num)).hasDerivAt)))).congr_deriv ?_
    dsimp only [W', Pi.sub_apply]
    rw [radialBesselOp_eq_of_contDiffAt hψ.contDiffAt hrpos,
      radialBesselOp_eq_of_contDiffAt (hF_at r hrpos) hrpos]
    rcases eq_or_lt_of_le hn1 with rfl | _
    · simp; ring
    · rw [Nat.cast_pred hn1, show r ^ (n - 1) = r ^ (n - 1 - 1) * r by
        rw [← pow_succ, show n - 1 - 1 + 1 = n - 1 by omega]]
      field_simp [hrpos.ne']; ring
  have hF_c : ContinuousOn F (Set.Icc a b) := fun r hr ↦
    (hF_at r (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hdF_c : ContinuousOn (deriv F) (Set.Icc a b) := fun r hr ↦
    (hdF_at r (ha.trans_le hr.1)).continuousAt.continuousWithinAt
  have hddF_c : ContinuousOn (deriv (deriv F)) (Set.Icc a b) := fun r hr ↦ by
    obtain ⟨f', ⟨u, hu, hf'⟩, hcd⟩ := contDiffAt_succ_iff_hasFDerivAt.mp
      (hdF_at r (ha.trans_le hr.1))
    have hev : deriv (deriv F) =ᶠ[𝓝 r] fun s ↦ f' s 1 := by
      filter_upwards [hu] with s hs; exact (hf' s hs).hasDerivAt.deriv
    exact (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
      hcd.continuousAt).congr hev.symm).continuousWithinAt
  have h_ne : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun _ hr ↦ (ha.trans_le hr.1).ne'
  have hI1 : IntervalIntegrable (fun r ↦ r ^ (n - 1) * radialBesselOp n lam ψ r * F r)
      volume a b :=
    (((continuousOn_id.pow (n - 1)).mul
      ((continuousOn_radialBessel_formula n lam h_ne hψ.continuous.continuousOn
        hdψ.continuous.continuousOn (hdψ.continuous_deriv le_rfl).continuousOn).congr
        fun _ hr ↦ radialBesselOp_eq_of_contDiffAt hψ.contDiffAt (ha.trans_le hr.1))).mul
      hF_c).intervalIntegrable_of_Icc hab.le
  have hI2 : IntervalIntegrable (fun r ↦ r ^ (n - 1) * ψ r * radialBesselOp n lam F r)
      volume a b :=
    (((continuousOn_id.pow (n - 1)).mul hψ.continuous.continuousOn).mul
      ((continuousOn_radialBessel_formula n lam h_ne hF_c hdF_c hddF_c).congr
        fun r hr ↦ radialBesselOp_eq_of_contDiffAt (hF_at r (ha.trans_le hr.1))
          (ha.trans_le hr.1))).intervalIntegrable_of_Icc hab.le
  have hW_int : ∫ r in a..b, W' r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
      ((show W' = fun r ↦ r ^ (n - 1) * radialBesselOp n lam ψ r * F r -
          r ^ (n - 1) * ψ r * radialBesselOp n lam F r from funext fun r ↦ by dsimp [W']; ring) ▸
        hI1.sub hI2)]
    simp [W, hψa.self_of_nhds, hψb.self_of_nhds,
      show deriv ψ a = 0 by simpa using hψa.deriv_eq,
      show deriv ψ b = 0 by simpa using hψb.deriv_eq]
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub hI1 hI2]
  simpa [W', mul_sub, mul_assoc] using hW_int

private lemma integral_mul_eq_intervalIntegral_sphericalMode {n : ℕ} [NeZero n] {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    {Φ h : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ → ℝ}
    (hint : Integrable (fun x ↦ Φ x * h x) volume)
    (hΦ : ∀ {s : ℝ}, 0 < s → ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      Φ (s • (θ : EuclideanSpace ℝ (Fin n))) = q s * sphericalHarmonicBasisFun n j ℓ θ)
    (hq0 : ∀ {s : ℝ}, 0 < s → s ∉ Set.Ioo a b → q s = 0) :
    ∫ x, Φ x * h x = ∫ s in a..b, s ^ (n - 1) * q s * sphericalMode h j ℓ s := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n); infer_instance
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hint, finrank_euclideanSpace_fin]
  have hcongr : ∀ s ∈ Set.Ioi (0 : ℝ),
      s ^ (n - 1) • ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, Φ (s • ↑θ) * h (s • ↑θ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
        (Set.Ioo a b).indicator (fun s ↦ s ^ (n - 1) * q s * sphericalMode h j ℓ s) s := by
    intro s (hs : 0 < s); simp only [hΦ hs, smul_eq_mul]
    have hpull : (∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        q s * sphericalHarmonicBasisFun n j ℓ θ * h (s • ↑θ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) =
        q s * sphericalMode h j ℓ s := by
      rw [sphericalMode_of_pos_real h j ℓ hs, ← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [hpull]
    by_cases hmem : s ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hmem]; ring
    · simp [Set.indicator_of_notMem hmem, hq0 hs hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (fun _ (hs : _ ∈ Set.Ioo a b) ↦ ha.trans hs.1),
    intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- For any `C²` function `f : ℝ^n → ℝ` (`n ≠ 0`) and `0 < r`, the `(j, ℓ)`-th radial
spherical-harmonic mode of `-Δf` equals `radialBesselOp n (sphereLaplacePosEig n j)` applied to
`sphericalMode f j ℓ`. -/
theorem sphericalMode_neg_laplacian_eq_radialBesselOp {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ} (hr : 0 < r) :
    sphericalMode (-Δ f) j ℓ r =
      radialBesselOp n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) r := by
  let F := sphericalMode f j ℓ
  let H : ℝ → ℝ := fun s ↦ ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    sphericalHarmonicBasisFun n j ℓ θ * f (s • (θ : EuclideanSpace ℝ (Fin n)))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  have hH_cd : ContDiff ℝ 2 H := by
    simpa [H] using contDiff_parametric_toSphere 2 (sphericalHarmonicBasisFun n j ℓ) hf
  have hF_on : ContDiffOn ℝ 2 F (Set.Ioi 0) :=
    hH_cd.contDiffOn.congr fun s hs ↦ sphericalMode_of_pos_real f j ℓ hs
  have hdH : ContDiff ℝ 1 (deriv H) := by
    simpa only [iteratedDeriv_one] using
      (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv (n := 1).mp hH_cd).2
  let G : ℝ → ℝ := sphericalMode (-Δ f) j ℓ
  have hG_on : ContinuousOn G (Set.Ioi 0) :=
    (contDiff_zero.mp (contDiff_parametric_toSphere 0 (sphericalHarmonicBasisFun n j ℓ)
      (contDiff_zero.mpr hf.continuous_laplacian.neg))).continuousOn.congr
      fun s hs ↦ sphericalMode_of_pos (-Δ f) j ℓ hs
  let D : ℝ → ℝ := fun s ↦ G s - radialBesselOp n (sphereLaplacePosEig n j) F s
  have hD_cont : ContinuousOn D (Set.Ioi 0) := by
    refine hG_on.sub ((continuousOn_radialBessel_formula n (sphereLaplacePosEig n j)
      (fun _ (hs : 0 < _) ↦ hs.ne') hH_cd.continuous.continuousOn hdH.continuous.continuousOn
      (hdH.continuous_deriv le_rfl).continuousOn).congr fun s (hs : 0 < s) ↦ ?_)
    have hev : F =ᶠ[𝓝 s] H := by
      filter_upwards [Ioi_mem_nhds hs] with t ht; exact sphericalMode_of_pos_real f j ℓ ht
    have hev' : deriv F =ᶠ[𝓝 s] deriv H := by
      filter_upwards [Ioi_mem_nhds hs] with t ht
      exact Filter.EventuallyEq.deriv_eq
        (by filter_upwards [Ioi_mem_nhds ht] with u hu; exact sphericalMode_of_pos_real f j ℓ hu)
    rw [radialBesselOp_eq_of_contDiffAt (hF_on.contDiffAt (isOpen_Ioi.mem_nhds hs)) hs,
      hev.deriv_eq, hev'.deriv_eq, show F s = H s from sphericalMode_of_pos_real f j ℓ hs]
  have htest : ∀ {a b : ℝ}, 0 < a → a < b → ∀ {χ : ℝ → ℝ},
      ContDiff ℝ 2 χ → tsupport χ ⊆ Set.Ioo (a ^ 2) (b ^ 2) →
      ∫ s in a..b, s ^ (n - 1) * (χ (s ^ 2) * s ^ j) * D s = 0 := by
    intro a b ha hab χ hχ hts_χ
    let ψ : ℝ → ℝ := fun s ↦ χ (s ^ 2) * s ^ j
    have hψ : ContDiff ℝ 2 ψ := (hχ.comp (contDiff_id.pow 2)).mul (contDiff_id.pow j)
    have hψ_z : ∀ {s : ℝ}, 0 < s → s ∉ Set.Ioo a b → ψ =ᶠ[𝓝 s] 0 := fun {s} hs hnot ↦ by
      have hsq : s ^ 2 ∉ tsupport χ := fun h ↦ by
        obtain ⟨h1, h2⟩ := hts_χ h; exact hnot ⟨by nlinarith, by nlinarith [ha.trans hab]⟩
      filter_upwards [((isClosed_tsupport χ).isOpen_compl.preimage
        (continuous_id.pow 2)).mem_nhds hsq] with t ht
      have hχ0 : χ (t ^ 2) = 0 := image_eq_zero_of_notMem_tsupport ht
      simp [ψ, hχ0]
    obtain ⟨Ψ, hΨ_cd, hΨ_supp, hΨ_val, hΨ_lap⟩ :=
      neg_laplacian_normSq_bump_mul_harmonic j ℓ ha hab hχ hts_χ
    have hgreen := green_second_identity_compactSupport hΨ_cd hΨ_supp hf
    have hlhs := integral_mul_eq_intervalIntegral_sphericalMode ha hab j ℓ
      ((hΨ_cd.continuous.mul hf.continuous_laplacian.neg).integrable_of_hasCompactSupport
        hΨ_supp.mul_right)
      hΨ_val fun hs hmem ↦ (hψ_z hs hmem).self_of_nhds
    have hrhs := integral_mul_eq_intervalIntegral_sphericalMode ha hab j ℓ
      ((hΨ_cd.continuous_laplacian.neg.mul hf.continuous).integrable_of_hasCompactSupport
        hΨ_supp.laplacian.neg.mul_right)
      hΨ_lap fun {s} hs hmem ↦ by
        have hev0 := hψ_z hs hmem
        have hev_d : deriv ψ =ᶠ[𝓝 s] 0 := by
          filter_upwards [hev0.eventually_nhds] with t ht
          simpa using Filter.EventuallyEq.deriv_eq ht
        rw [radialBesselOp_eq_of_contDiffAt hψ.contDiffAt hs, hev0.deriv_eq, hev_d.deriv_eq,
          hev0.self_of_nhds]; simp
    change ∫ x, Ψ x * ((-Δ f) x) = ∫ x, ((-Δ Ψ) x) * f x at hgreen
    rw [hlhs, hrhs, radialBesselOp_self_adjoint_interval ha hab (sphereLaplacePosEig n j) hψ
      (hψ_z ha (by simp)) (hψ_z (ha.trans hab) (by simp)) hF_on] at hgreen
    have hsub_Ioi : Set.Icc a b ⊆ Set.Ioi 0 := fun _ hs ↦ ha.trans_le hs.1
    have hIG : IntervalIntegrable (fun s ↦ s ^ (n - 1) * ψ s * G s) volume a b :=
      (((continuousOn_id.pow (n - 1)).mul hψ.continuous.continuousOn).mul
        (hG_on.mono hsub_Ioi)).intervalIntegrable_of_Icc hab.le
    have hIF : IntervalIntegrable
        (fun s ↦ s ^ (n - 1) * ψ s * radialBesselOp n (sphereLaplacePosEig n j) F s)
        volume a b :=
      (((continuousOn_id.pow (n - 1)).mul hψ.continuous.continuousOn).mul
        (((hG_on.sub hD_cont).mono hsub_Ioi).congr fun s _ ↦ by
          dsimp [D]; ring)).intervalIntegrable_of_Icc hab.le
    have hsub := sub_eq_zero.mpr hgreen
    rw [← intervalIntegral.integral_sub hIG hIF] at hsub
    simpa [D, ψ, mul_sub] using hsub
  suffices hD0 : D r = 0 by exact sub_eq_zero.mp hD0
  have hbump_contra : ∀ {E : ℝ → ℝ}, ContinuousOn E (Set.Ioi 0) →
      (∀ {a b : ℝ}, 0 < a → a < b → ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
        tsupport χ ⊆ Set.Ioo (a ^ 2) (b ^ 2) →
        ∫ s in a..b, s ^ (n - 1) * (χ (s ^ 2) * s ^ j) * E s = 0) →
      0 < E r → False := fun {E} hE_c hE_i hE_p ↦ by
    obtain ⟨δ₀, hδ₀, hball⟩ :=
      Metric.nhdsWithin_basis_ball.mem_iff.mp ((hE_c r hr).eventually (Ioi_mem_nhds hE_p))
    let δ : ℝ := min (δ₀ / 2) (r / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hr)
    have hδ_lt : δ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
    let a : ℝ := r - δ; let b : ℝ := r + δ
    have ha_pos : 0 < a := by have : δ ≤ r / 2 := min_le_right _ _; dsimp [a]; linarith
    have hab : a < b := by dsimp [a, b]; linarith
    let η : ℝ := min (r ^ 2 - a ^ 2) (b ^ 2 - r ^ 2) / 2
    have hη_pos : 0 < η := half_pos (lt_min (by dsimp [a]; nlinarith) (by dsimp [b]; nlinarith))
    let χb : ContDiffBump (r ^ 2) := ⟨η / 2, η, by positivity, by linarith⟩
    have hχb_cd : ContDiff ℝ 2 χb := χb.contDiff (n := 2)
    have hχb_ts : tsupport (χb : ℝ → ℝ) ⊆ Set.Ioo (a ^ 2) (b ^ 2) := by
      rw [χb.tsupport_eq, Real.closedBall_eq_Icc]; intro t ht
      have h1 : η ≤ (r ^ 2 - a ^ 2) / 2 :=
        (div_le_div_iff_of_pos_right two_pos).mpr (min_le_left _ _)
      have h2 : η ≤ (b ^ 2 - r ^ 2) / 2 :=
        (div_le_div_iff_of_pos_right two_pos).mpr (min_le_right _ _)
      have hsq1 : a ^ 2 < r ^ 2 := by dsimp [a]; nlinarith
      have hsq2 : r ^ 2 < b ^ 2 := by dsimp [b]; nlinarith
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hzero := hE_i ha_pos hab hχb_cd hχb_ts
    have hint_pos : 0 < ∫ s in a..b, s ^ (n - 1) * (χb (s ^ 2) * s ^ j) * E s :=
      intervalIntegral.integral_pos hab
        (((continuousOn_id.pow (n - 1)).mul
          ((hχb_cd.comp (contDiff_id.pow 2)).mul (contDiff_id.pow j)).continuous.continuousOn).mul
          (hE_c.mono fun _ hs ↦ ha_pos.trans_le hs.1))
        (fun s hs ↦ mul_nonneg (mul_nonneg (pow_nonneg (ha_pos.trans hs.1).le _)
          (mul_nonneg χb.nonneg (pow_nonneg (ha_pos.trans hs.1).le _)))
          (hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp [a, b] at hs
                     exact ⟨by linarith [hs.1], by linarith [hs.2]⟩,
            ha_pos.trans hs.1⟩).le)
        ⟨r, ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩,
          mul_pos (mul_pos (pow_pos hr _)
            (mul_pos (χb.pos_of_mem_ball (Metric.mem_ball_self hη_pos)) (pow_pos hr _))) hE_p⟩
    linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hbump_contra hD_cont.neg (fun {a b} ha hab {χ} hχ hts ↦ by
      simpa only [Pi.neg_apply, mul_neg, intervalIntegral.integral_neg, neg_eq_zero] using
        htest ha hab hχ hts) (neg_pos.mpr hlt)
  · exact hbump_contra hD_cont htest hgt

/-- Scalar-polymorphic radial Bessel differential expression
`-r^(1 - n) • (r^(n - 1) • g')' + (lam * r^(-2)) • g` for `g : ℝ → 𝕜` (`[RCLike 𝕜]`). -/
noncomputable def radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (lam : ℝ)
    (g : ℝ → 𝕜) (r : ℝ) : 𝕜 :=
  -(r ^ (1 - (n : ℝ))) • deriv (fun s : ℝ ↦ (s ^ ((n : ℝ) - 1)) • deriv g s) r +
    (lam * r ^ (-2 : ℝ)) • g r

/-- Definitional unfolding of `radialBesselOpScalar`. -/
theorem radialBesselOpScalar_def {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (lam : ℝ) (g : ℝ → 𝕜) (r : ℝ) :
    radialBesselOpScalar n lam g r =
      -(r ^ (1 - (n : ℝ))) • deriv (fun s : ℝ ↦ (s ^ ((n : ℝ) - 1)) • deriv g s) r +
        (lam * r ^ (-2 : ℝ)) • g r := by rw [radialBesselOpScalar]

/-- Over `ℝ`, `radialBesselOpScalar` coincides with `radialBesselOp`. -/
@[simp]
theorem radialBesselOpScalar_real (n : ℕ) (lam : ℝ) (g : ℝ → ℝ) (r : ℝ) :
    radialBesselOpScalar n lam g r = radialBesselOp n lam g r := by
  simp [radialBesselOpScalar_def, radialBesselOp_def, smul_eq_mul, neg_mul]

private lemma clm_radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜] (L : 𝕜 →L[ℝ] ℝ) (n : ℕ) (lam : ℝ)
    {g : ℝ → 𝕜} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) (hr : 0 < r) :
    L (radialBesselOpScalar n lam g r) = radialBesselOp n lam (fun s ↦ L (g s)) r := by
  obtain ⟨f', ⟨u, hu, hf'⟩, _⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hg
  have hprod_diff : DifferentiableAt ℝ (fun s : ℝ ↦ (s ^ ((n : ℝ) - 1)) • deriv g s) r :=
    ((Real.hasDerivAt_rpow_const (x := r) (p := (n : ℝ) - 1)
      (Or.inl hr.ne')).differentiableAt).smul
      ((contDiffAt_deriv_of_two hg).differentiableAt one_ne_zero)
  have hev_Ldg : (fun s ↦ L (deriv g s)) =ᶠ[𝓝 r] deriv (fun s ↦ L (g s)) := by
    filter_upwards [hu] with s hs
    rw [(hf' s hs).hasDerivAt.deriv]
    exact (((L.hasFDerivAt.comp s (hf' s hs)).hasDerivAt).deriv).symm
  have hd_comp : HasDerivAt (fun s : ℝ ↦ L ((s ^ ((n : ℝ) - 1)) • deriv g s))
      (L (deriv (fun s : ℝ ↦ (s ^ ((n : ℝ) - 1)) • deriv g s) r)) r :=
    (L.hasFDerivAt.comp_hasDerivAt r hprod_diff.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  rw [radialBesselOpScalar_def, map_add, neg_smul, map_neg, L.map_smul, L.map_smul,
    ← hd_comp.deriv]
  have hev_prod : (fun s : ℝ ↦ L ((s ^ ((n : ℝ) - 1)) • deriv g s)) =ᶠ[𝓝 r]
      fun s ↦ s ^ ((n : ℝ) - 1) * deriv (fun t ↦ L (g t)) s := by
    filter_upwards [hev_Ldg] with s hs; rw [L.map_smul, smul_eq_mul, hs]
  rw [hev_prod.deriv_eq, radialBesselOp_def]; simp [smul_eq_mul, neg_mul]

/-- Real part of `radialBesselOpScalar` for `C²` functions at `0 < r`. -/
theorem re_radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (lam : ℝ) {g : ℝ → 𝕜} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) (hr : 0 < r) :
    RCLike.re (radialBesselOpScalar n lam g r) =
      radialBesselOp n lam (fun s ↦ RCLike.re (g s)) r :=
  clm_radialBesselOpScalar RCLike.reCLM n lam hg hr

/-- Imaginary part of `radialBesselOpScalar` for `C²` functions at `0 < r`. -/
theorem im_radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜] (n : ℕ) (lam : ℝ) {g : ℝ → 𝕜} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) (hr : 0 < r) :
    RCLike.im (radialBesselOpScalar n lam g r) =
      radialBesselOp n lam (fun s ↦ RCLike.im (g s)) r :=
  clm_radialBesselOpScalar RCLike.imCLM n lam hg hr

private lemma clm_comp_laplacian {𝕜 : Type*} [RCLike 𝕜] (L : 𝕜 →L[ℝ] ℝ) {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin n)) :
    L (Δ f x) = Δ (fun y ↦ L (f y)) x := by
  have h := (InnerProductSpace.iteratedLaplacian_comp_CLM_nhds (m := 1) L
    (hf.contDiffAt (x := x))).self_of_nhds
  simpa only [InnerProductSpace.iteratedLaplacian_one, Function.comp_def] using h.symm

/-- Scalar-polymorphic radial Bessel mode identity for `sphericalMode (-Δ f) j ℓ r` (`0 < r`). -/
theorem sphericalMode_neg_laplacian_eq_radialBesselOpScalar {𝕜 : Type*} [RCLike 𝕜]
    {n : ℕ} [NeZero n] {f : EuclideanSpace ℝ (Fin n) → 𝕜} (hf : ContDiff ℝ 2 f) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ} (hr : 0 < r) :
    sphericalMode (-Δ f) j ℓ r =
      radialBesselOpScalar n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) r := by
  have hH_cd : ContDiffAt ℝ 2 (sphericalMode f j ℓ) r :=
    ((contDiff_parametric_toSphere 2 (sphericalHarmonicBasisFun n j ℓ)
      hf).contDiffAt).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hr] with s hs; exact sphericalMode_of_pos f j ℓ hs)
  have hclm : ∀ L : 𝕜 →L[ℝ] ℝ, L (sphericalMode (-Δ f) j ℓ r) =
      L (radialBesselOpScalar n (sphereLaplacePosEig n j) (sphericalMode f j ℓ) r) := fun L ↦ by
    rw [clm_comp_sphericalMode L (hf.continuous_laplacian.neg.comp (continuous_ray_sphere r)),
      clm_radialBesselOpScalar L n _ hH_cd hr]
    have hmode_L : ∀ᶠ s in 𝓝 r,
        L (sphericalMode f j ℓ s) = sphericalMode (fun x ↦ L (f x)) j ℓ s := by
      filter_upwards [Ioi_mem_nhds hr] with s _
      exact clm_comp_sphericalMode L (hf.continuous.comp (continuous_ray_sphere s)) j ℓ
    have hev : (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) *
          deriv (fun t ↦ L (sphericalMode f j ℓ t)) s) =ᶠ[𝓝 r]
        fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * deriv (sphericalMode (fun x ↦ L (f x)) j ℓ) s := by
      filter_upwards [hmode_L.eventually_nhds] with s hs; rw [Filter.EventuallyEq.deriv_eq hs]
    rw [show (fun x ↦ L ((-Δ f) x)) = -Δ (fun x ↦ L (f x)) from
        funext fun x ↦ by simp [clm_comp_laplacian L hf x],
      radialBesselOp_def, hev.deriv_eq, hmode_L.self_of_nhds, ← radialBesselOp_def]
    exact sphericalMode_neg_laplacian_eq_radialBesselOp (L.contDiff.comp hf) j ℓ hr
  exact RCLike.ext (hclm RCLike.reCLM) (hclm RCLike.imCLM)

end Papers.arxiv_2408_01884
