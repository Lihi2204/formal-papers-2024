module

public import Papers.arxiv_2409_10817.LPBesovEquivalence
public import Papers.arxiv_2409_10817.MultiIndexTaylor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Distribution.TemperedDistribution.Bernstein
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth Band-Limited Representatives and Dyadic Block Sequences

This module builds smooth band-limited $L^\infty$ representatives, Bernstein derivative
inequalities, and the dyadic block sequence space $\mathbb{B}^\alpha_{p, q}$ (Definition 2.3,
`dfn:simpleparaproduct` of Masato Hoshino's *"A note on the Taylor estimates of iterated
paraproducts"*, `arXiv:2409.10817v1`):

* `smoothBandRep`, `norm_smoothBandRep_le`, `norm_partialDeriv_smoothBandRep_le`: canonical smooth
  representative `(𝓕⁻ χ_R) ⋆ f` of an $L^\infty$ band-limited function and its Bernstein
  derivative bound `‖∂^k (smoothBandRep hR f) x‖ ≤ bernsteinConst d k * R ^ |k| * ‖f‖`.
* `norm_partialDeriv_le_of_isVanishingOn_fourier`: Bernstein inequality for any bounded $C^\infty$
  band-limited function.
* `IsDyadicBlockSeq`, `MemDyadicBlock`, `dyadicNorm`: $\mathbb{B}^\alpha_{p, q}$ sequences with
  closed-ball spectral radii `R * 2^j`, addition and scalar closure.
* `partialDerivSeq`, `isDyadicBlockSeq_partialDerivSeq`: Bernstein derivative map
  $\partial^k \boldsymbol{f} \in \mathbb{B}^{\alpha - |k|}$.
-/

public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section BernsteinLinfty

variable {d : ℕ}

private def bernsteinBump (d : ℕ) : ContDiffBump (0 : CoordinateSpace d) :=
  ⟨3 / 2, 2, by norm_num, by norm_num⟩

private def bernsteinCutoff {R : ℝ} (hR : 0 < R) : 𝓢(CoordinateSpace d, ℂ) :=
  HasCompactSupport.toSchwartzMap
    (f := fun ξ : CoordinateSpace d ↦ ((bernsteinBump d (R⁻¹ • ξ) : ℝ) : ℂ))
    (((bernsteinBump d).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')).comp_left
      Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp
      ((bernsteinBump d).contDiff.comp (contDiff_const_smul _)))

private theorem coe_bernsteinCutoff {R : ℝ} (hR : 0 < R) (ξ : CoordinateSpace d) :
    bernsteinCutoff (d := d) hR ξ = ((bernsteinBump d (R⁻¹ • ξ) : ℝ) : ℂ) :=
  rfl

private theorem bernsteinCutoff_eq_comp {R : ℝ} (hR : 0 < R) :
    (bernsteinCutoff (d := d) hR : CoordinateSpace d → ℂ) =
      fun ξ ↦ bernsteinCutoff (d := d) one_pos (R⁻¹ • ξ) := by
  ext ξ
  simp [coe_bernsteinCutoff]

private theorem tsupport_bernsteinCutoff_sub_one_subset {R : ℝ} (hR : 0 < R) :
    tsupport ((bernsteinCutoff (d := d) hR : CoordinateSpace d → ℂ) - 1) ⊆
      (closedBall (0 : CoordinateSpace d) R)ᶜ := by
  have hsupp : Function.support ((bernsteinCutoff (d := d) hR : CoordinateSpace d → ℂ) - 1) ⊆
      (ball (0 : CoordinateSpace d) ((3 / 2 : ℝ) * R))ᶜ := by
    intro ξ hξ hball
    apply hξ
    have hmem : R⁻¹ • ξ ∈ closedBall (0 : CoordinateSpace d) (3 / 2) := by
      rw [mem_ball_zero_iff] at hball
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR,
        inv_mul_le_iff₀ hR]
      linarith
    simp [coe_bernsteinCutoff, (bernsteinBump d).one_of_mem_closedBall hmem]
  refine (closure_minimal hsupp isOpen_ball.isClosed_compl).trans ?_
  exact Set.compl_subset_compl.2 (closedBall_subset_ball (by linarith))

/-- Canonical smooth representative `(𝓕⁻ χ_R) ⋆ f` of an `L^∞` function `f` whose Fourier
transform vanishes outside `closedBall 0 R`. -/
def smoothBandRep {R : ℝ} (hR : 0 < R) (f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    CoordinateSpace d → ℂ :=
  ((𝓕⁻ (bernsteinCutoff (d := d) hR) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) ⋆[
    ContinuousLinearMap.lsmul ℂ ℂ, volume] (f : CoordinateSpace d → ℂ)

/-- `smoothBandRep` is `C^∞` for any `f : Lp ℂ ∞ volume`. -/
theorem contDiff_smoothBandRep {R : ℝ} (hR : 0 < R)
    (f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) :
    ContDiff ℝ ∞ (smoothBandRep hR f) :=
  contDiff_schwartz_convolution (𝓕⁻ (bernsteinCutoff (d := d) hR))
    (Lp.aestronglyMeasurable f) (Lp.ae_norm_le_norm_top f)

/-- `smoothBandRep hR f` agrees almost everywhere with `f` when `𝓕 f` vanishes outside
`closedBall 0 R`. -/
theorem smoothBandRep_ae_eq {R : ℝ} (hR : 0 < R)
    {f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) R)ᶜ) :
    smoothBandRep hR f =ᵐ[volume] (f : CoordinateSpace d → ℂ) := by
  obtain ⟨g, hg_dist, hg_ae, -⟩ :=
    exists_fourierMultiplierCLM_toTemperedDistribution_eq (bernsteinCutoff (d := d) hR) f
      (q := ∞) (r := 1) le_rfl (by simp)
  have hgf : g = f := LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
    rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
      Lp.toTemperedDistributionCLM_apply, ← hg_dist,
      fourierMultiplierCLM_eq_self_of_isVanishingOn hf (bernsteinCutoff hR).hasTemperateGrowth
        (tsupport_bernsteinCutoff_sub_one_subset hR)]
  subst hgf
  have hcoe : (𝓕⁻ (bernsteinCutoff (d := d) hR : CoordinateSpace d → ℂ)) =
      (𝓕⁻ (bernsteinCutoff (d := d) hR) : 𝓢(CoordinateSpace d, ℂ)) :=
    (SchwartzMap.fourierInv_coe (bernsteinCutoff (d := d) hR)).symm
  simpa only [smoothBandRep, hcoe] using hg_ae.symm

/-- Pointwise `L^∞` bound `‖smoothBandRep hR f x‖ ≤ ‖f‖` when `𝓕 f` vanishes outside
`closedBall 0 R`. -/
theorem norm_smoothBandRep_le {R : ℝ} (hR : 0 < R)
    {f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) R)ᶜ) (x : CoordinateSpace d) :
    ‖smoothBandRep hR f x‖ ≤ ‖f‖ := by
  have hae : ∀ᵐ y ∂volume, ‖smoothBandRep hR f y‖ ≤ ‖f‖ := by
    filter_upwards [smoothBandRep_ae_eq hR hf, Lp.ae_norm_le_norm_top f] with y hy₁ hy₂
    exact hy₁ ▸ hy₂
  have hcl : IsClosed {y : CoordinateSpace d | ‖smoothBandRep hR f y‖ ≤ ‖f‖} :=
    isClosed_le ((contDiff_smoothBandRep hR f).continuous.norm) continuous_const
  exact Set.eq_univ_iff_forall.1 (hcl.ae_eq_univ_iff_eq.1 (ae_eq_univ.2 hae)) x

/-- Any continuous function `g =ᵐ[volume] f` with `𝓕 f` vanishing outside `closedBall 0 R`
coincides pointwise everywhere with `smoothBandRep hR f`. -/
theorem eq_smoothBandRep_of_continuous_ae_eq {R : ℝ} (hR : 0 < R)
    {f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (hf : IsVanishingOn (𝓕 (f : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) R)ᶜ) {g : CoordinateSpace d → ℂ}
    (hg_cont : Continuous g) (hg_ae : g =ᵐ[volume] (f : CoordinateSpace d → ℂ)) :
    g = smoothBandRep hR f :=
  (hg_cont.ae_eq_iff_eq volume (contDiff_smoothBandRep hR f).continuous).1
    (hg_ae.trans (smoothBandRep_ae_eq hR hf).symm)

private theorem coordinateDeriv_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : List (Fin d)) (c : ℝ) {h : CoordinateSpace d → F} (hh : ContDiff ℝ L.length h)
    (t : CoordinateSpace d) :
    TauCeti.coordinateDeriv L (fun x ↦ h (c • x)) t =
      (c ^ L.length) • TauCeti.coordinateDeriv L h (c • t) := by
  induction L generalizing t with
  | nil => simp [TauCeti.coordinateDeriv_nil]
  | cons i is ih =>
    have hhi : ContDiff ℝ is.length h := hh.of_le (by exact_mod_cast Nat.le_succ is.length)
    have hfun : TauCeti.coordinateDeriv is (fun x ↦ h (c • x)) =
        fun x ↦ (c ^ is.length) • TauCeti.coordinateDeriv is h (c • x) :=
      funext fun x ↦ ih hhi x
    have hdiff_is : DifferentiableAt ℝ (TauCeti.coordinateDeriv is h) (c • t) :=
      ((hh.coordinateDeriv_of_le is (by rw [add_comm]; exact_mod_cast le_rfl)).differentiable
        one_ne_zero) (c • t)
    have hhas1 : HasFDerivAt (fun x ↦ TauCeti.coordinateDeriv is h (c • x))
        ((fderiv ℝ (TauCeti.coordinateDeriv is h) (c • t)).comp
          (c • ContinuousLinearMap.id ℝ (CoordinateSpace d))) t :=
      hdiff_is.hasFDerivAt.comp t
        ((ContinuousLinearMap.id ℝ (CoordinateSpace d)).hasFDerivAt.const_smul c)
    have hhas2 : HasFDerivAt (fun x ↦ (c ^ is.length) • TauCeti.coordinateDeriv is h (c • x))
        ((c ^ is.length) • ((fderiv ℝ (TauCeti.coordinateDeriv is h) (c • t)).comp
          (c • ContinuousLinearMap.id ℝ (CoordinateSpace d)))) t :=
      hhas1.const_smul (c ^ is.length)
    rw [TauCeti.coordinateDeriv_cons, hfun, hhas2.fderiv, List.length_cons, pow_succ]
    simp [TauCeti.coordinateDeriv_cons, smul_smul]

/-- Dilation scaling law for `partialDeriv k`:
`partialDeriv k (fun x ↦ h (c • x)) t = c ^ |k| • partialDeriv k h (c • t)`. -/
theorem partialDeriv_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : MultiIndex d) (c : ℝ) {h : CoordinateSpace d → F} (hh : ContDiff ℝ k.degree h)
    (t : CoordinateSpace d) :
    partialDeriv k (fun x ↦ h (c • x)) t = (c ^ k.degree) • partialDeriv k h (c • t) := by
  rw [partialDeriv_def, partialDeriv_def, ← length_multiIndexToWord k]
  exact coordinateDeriv_comp_smul (multiIndexToWord k) c (by simpa using hh) t

/-- Universal Bernstein constant `∫ ‖∂^k 𝓕⁻(χ₁)‖` for `k : MultiIndex d` on `CoordinateSpace d`. -/
def bernsteinConst (d : ℕ) (k : MultiIndex d) : ℝ :=
  ∫ u : CoordinateSpace d,
    ‖partialDeriv k ((𝓕⁻ (bernsteinCutoff (d := d) one_pos) : 𝓢(CoordinateSpace d, ℂ)) :
      CoordinateSpace d → ℂ) u‖

/-- Nonnegativity of `bernsteinConst d k`. -/
theorem bernsteinConst_nonneg (d : ℕ) (k : MultiIndex d) : 0 ≤ bernsteinConst d k :=
  integral_nonneg fun _ ↦ norm_nonneg _

/-- **Bernstein's derivative inequality** for `smoothBandRep`:
`‖∂^k (smoothBandRep hR f)(x)‖ ≤ bernsteinConst d k * R ^ |k| * ‖f‖`. -/
theorem norm_partialDeriv_smoothBandRep_le {R : ℝ} (hR : 0 < R)
    (f : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))) (k : MultiIndex d)
    (x : CoordinateSpace d) :
    ‖partialDeriv k (smoothBandRep hR f) x‖ ≤ bernsteinConst d k * R ^ k.degree * ‖f‖ := by
  let K : 𝓢(CoordinateSpace d, ℂ) := 𝓕⁻ (bernsteinCutoff (d := d) hR)
  let K₁ : 𝓢(CoordinateSpace d, ℂ) := 𝓕⁻ (bernsteinCutoff (d := d) one_pos)
  have hnorm := norm_partialDeriv_schwartz_convolution_le K (Lp.aestronglyMeasurable f)
    (Lp.ae_norm_le_norm_top f) k x
  rw [max_eq_left (norm_nonneg f)] at hnorm
  have hK_scale : (K : CoordinateSpace d → ℂ) =
      fun t ↦ (R ^ d : ℝ) • (K₁ : CoordinateSpace d → ℂ) (R • t) := by
    ext t
    dsimp only [K, K₁]
    rw [SchwartzMap.fourierInv_coe, bernsteinCutoff_eq_comp hR, TauCeti.fourierInv_comp_smul,
      finrank_euclideanSpace_fin, inv_pow, abs_inv, abs_of_pos (pow_pos hR d), inv_inv,
      inv_inv, SchwartzMap.fourierInv_coe]
  have hderiv_scale : ∀ t : CoordinateSpace d,
      partialDeriv k (K : CoordinateSpace d → ℂ) t =
        (R ^ d * R ^ k.degree) • partialDeriv k (K₁ : CoordinateSpace d → ℂ) (R • t) := by
    intro t
    have hlin : partialDeriv k (fun y ↦ (R ^ d : ℝ) • (K₁ : CoordinateSpace d → ℂ) (R • y)) t =
        (R ^ d : ℝ) • partialDeriv k (fun y ↦ (K₁ : CoordinateSpace d → ℂ) (R • y)) t := by
      have := partialDeriv_const_smul k (fun y ↦ (K₁ : CoordinateSpace d → ℂ) (R • y)) (R ^ d : ℝ)
      exact congrFun this t
    rw [hK_scale, hlin, partialDeriv_comp_smul k R
      ((K₁.smooth ⊤).of_le (by exact_mod_cast le_top)) t, smul_smul]
  have hint_eq : ∫ t : CoordinateSpace d, ‖partialDeriv k (K : CoordinateSpace d → ℂ) t‖ ∂volume =
      bernsteinConst d k * R ^ k.degree := by
    calc ∫ t : CoordinateSpace d, ‖partialDeriv k (K : CoordinateSpace d → ℂ) t‖ ∂volume
        = ∫ t : CoordinateSpace d,
            (R ^ d * R ^ k.degree) * ‖partialDeriv k (K₁ : CoordinateSpace d → ℂ) (R • t)‖
              ∂volume := by
          refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only
          rw [hderiv_scale t, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ = (R ^ d * R ^ k.degree) *
            ∫ t : CoordinateSpace d, ‖partialDeriv k (K₁ : CoordinateSpace d → ℂ) (R • t)‖
              ∂volume := integral_const_mul _ _
      _ = (R ^ d * R ^ k.degree) * (|(R⁻¹ : ℝ)| ^ d * bernsteinConst d k) := by
          rw [Measure.integral_comp_smul volume
            (fun u ↦ ‖partialDeriv k (K₁ : CoordinateSpace d → ℂ) u‖) R,
            finrank_euclideanSpace_fin, smul_eq_mul, abs_of_pos (inv_pos.2 (pow_pos hR d)),
            abs_of_pos (inv_pos.2 hR), inv_pow]
          rfl
      _ = bernsteinConst d k * R ^ k.degree := by
          rw [abs_inv, abs_of_pos hR, inv_pow]
          have hRd : (R ^ d : ℝ) ≠ 0 := pow_ne_zero d hR.ne'
          field_simp
  refine hnorm.trans_eq ?_
  rw [hint_eq]

/-- Pointwise Bernstein derivative inequality for any bounded `C^∞` function `g` whose
Fourier transform vanishes outside `closedBall 0 R`. -/
theorem norm_partialDeriv_le_of_isVanishingOn_fourier {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {g : CoordinateSpace d → ℂ} (hg_cd : ContDiff ℝ ∞ g) (hg_bd : ∀ x, ‖g x‖ ≤ M)
    (hg_van : ∀ u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)),
      (u : CoordinateSpace d → ℂ) =ᵐ[volume] g →
      IsVanishingOn (𝓕 (u : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) R)ᶜ)
    (k : MultiIndex d) (x : CoordinateSpace d) :
    ‖partialDeriv k g x‖ ≤ bernsteinConst d k * R ^ k.degree * M := by
  have hmem : MemLp g ∞ volume :=
    memLp_top_of_bound hg_cd.continuous.aestronglyMeasurable M (.of_forall hg_bd)
  let u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := hmem.toLp g
  have hu_ae : (u : CoordinateSpace d → ℂ) =ᵐ[volume] g := hmem.coeFn_toLp
  have hu_van := hg_van u hu_ae
  have hg_rep : g = smoothBandRep hR u :=
    eq_smoothBandRep_of_continuous_ae_eq hR hu_van hg_cd.continuous hu_ae.symm
  have hu_norm : ‖u‖ ≤ M := Lp.norm_top_le_of_ae_bound hM (hu_ae.mono fun z hz ↦ by
    rw [hz]; exact hg_bd z)
  rw [hg_rep]
  exact (norm_partialDeriv_smoothBandRep_le hR u k x).trans
    (mul_le_mul_of_nonneg_left hu_norm (mul_nonneg (bernsteinConst_nonneg d k) (by positivity)))

end BernsteinLinfty

section DyadicBlockSequences

variable {d : ℕ}

/-- Dyadic band-limited smooth sequence space $\mathbb{B}_{p, q}^\alpha$:
`f : ℕ → CoordinateSpace d → ℂ` consists of smooth functions whose distributional Fourier
transforms vanish outside `closedBall 0 (R * 2 ^ j)` with `{2^{jα} ‖f^j‖_{L^p}}_{j=0}^∞ ∈ ℓ^q`. -/
@[expose]
def IsDyadicBlockSeq (R α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℕ → CoordinateSpace d → ℂ) : Prop :=
  0 < R ∧
    (∀ j : ℕ, ContDiff ℝ ∞ (f j)) ∧
    ∃ u : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)),
      (∀ j : ℕ, (u j : CoordinateSpace d → ℂ) =ᵐ[volume] f j) ∧
      (∀ j : ℕ, IsVanishingOn (𝓕 (u j : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ) ∧
      Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) q

/-- Unfolding characterization of `IsDyadicBlockSeq`. -/
@[simp, grind =]
theorem isDyadicBlockSeq_iff (R α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℕ → CoordinateSpace d → ℂ) :
    IsDyadicBlockSeq R α p q f ↔
      0 < R ∧
        (∀ j : ℕ, ContDiff ℝ ∞ (f j)) ∧
        ∃ u : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)),
          (∀ j : ℕ, (u j : CoordinateSpace d → ℂ) =ᵐ[volume] f j) ∧
          (∀ j : ℕ, IsVanishingOn
            (𝓕 (u j : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
            (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ) ∧
          Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) q :=
  Iff.rfl

/-- Membership in $\mathbb{B}^\alpha_{p, q}$ for some closed-ball spectral radius `R > 0`. -/
@[expose]
def MemDyadicBlock (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℕ → CoordinateSpace d → ℂ) : Prop :=
  ∃ R : ℝ, IsDyadicBlockSeq R α p q f

/-- Enlarging the closed-ball spectral radius preserves `IsDyadicBlockSeq`. -/
theorem IsDyadicBlockSeq.mono_radius {R R' α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → CoordinateSpace d → ℂ} (h : IsDyadicBlockSeq R α p q f) (hRR' : R ≤ R') :
    IsDyadicBlockSeq R' α p q f := by
  obtain ⟨hR, hcd, u, hae, hvan, hmem⟩ := h
  refine ⟨lt_of_lt_of_le hR hRR', hcd, u, hae, fun j ↦ ?_, hmem⟩
  exact (hvan j).mono (Set.compl_subset_compl.2 (closedBall_subset_closedBall
    (mul_le_mul_of_nonneg_right hRR' (by positivity))))

/-- Norm $\|\boldsymbol{f}\|_{\mathbb{B}^\alpha_{p, q}} := \|\{2^{j\alpha} \|f^j\|_{L^p}
\}_{j=0}^\infty\|_{\ell^q}$ guarded by `MemDyadicBlock`. -/
def dyadicNorm (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℕ → CoordinateSpace d → ℂ) : ℝ := by
  classical
  exact if h : MemDyadicBlock α p q f then
    ‖(⟨fun j ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖h.choose_spec.2.2.choose j‖,
      h.choose_spec.2.2.choose_spec.2.2⟩ : lp (fun _ : ℕ ↦ ℝ) q)‖
  else 0

/-- Nonnegativity of `dyadicNorm`. -/
theorem dyadicNorm_nonneg (α : ℝ) (p q : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : ℕ → CoordinateSpace d → ℂ) : 0 ≤ dyadicNorm α p q f := by
  dsimp only [dyadicNorm]
  split_ifs
  · exact lp.norm_nonneg' _
  · exact le_rfl

/-- Evaluation of `dyadicNorm` from any `Lp` representative sequence `u`. -/
theorem dyadicNorm_eq_of_witness {R α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α p q f)
    (u : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d)))
    (hu : ∀ j : ℕ, (u j : CoordinateSpace d → ℂ) =ᵐ[volume] f j)
    (hmem : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) q) :
    dyadicNorm α p q f = ‖(⟨fun j ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖, hmem⟩ :
      lp (fun _ : ℕ ↦ ℝ) q)‖ := by
  have hm : MemDyadicBlock α p q f := ⟨R, hf⟩
  dsimp only [dyadicNorm]
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  refine congrArg (norm : lp (fun _ : ℕ ↦ ℝ) q → ℝ) (Subtype.ext (funext fun j ↦ ?_))
  have huj : hm.choose_spec.2.2.choose j = u j :=
    Lp.ext ((hm.choose_spec.2.2.choose_spec.1 j).trans (hu j).symm)
  change (2 : ℝ) ^ ((j : ℝ) * α) * ‖hm.choose_spec.2.2.choose j‖ =
    (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖
  rw [huj]

/-- Evaluation of `dyadicNorm α p ∞ f` as `⨆ j, 2^{jα} ‖u j‖`. -/
theorem dyadicNorm_eq_ciSup {R α : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α p ∞ f)
    {u : ℕ → Lp ℂ p (volume : Measure (CoordinateSpace d))}
    (hu : ∀ j : ℕ, (u j : CoordinateSpace d → ℂ) =ᵐ[volume] f j) :
    dyadicNorm α p ∞ f = ⨆ j : ℕ, (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖ := by
  have hmem : Memℓp (fun j : ℕ ↦ (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) ∞ := by
    refine hf.2.2.choose_spec.2.2.mono fun j ↦ le_of_eq ?_
    have huj : hf.2.2.choose j = u j := Lp.ext ((hf.2.2.choose_spec.1 j).trans (hu j).symm)
    rw [huj, Real.norm_of_nonneg (by positivity)]
  rw [dyadicNorm_eq_of_witness hf u hu hmem, lp.norm_eq_ciSup]
  refine iSup_congr fun j ↦ ?_
  change ‖(2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖‖ = _
  rw [Real.norm_of_nonneg (by positivity)]

/-- Uniform `L^∞` pointwise bound for every component `f j` of an `IsDyadicBlockSeq R α ∞ ∞ f`. -/
theorem norm_dyadicBlock_le {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) (x : CoordinateSpace d) :
    ‖f j x‖ ≤ (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f := by
  have hseq := hf
  obtain ⟨hR, hcd, u, hae, hvan, hmem_u⟩ := hseq
  have hR_pos : 0 < R * (2 : ℝ) ^ j := by positivity
  have hrep : f j = smoothBandRep hR_pos (u j) :=
    eq_smoothBandRep_of_continuous_ae_eq hR_pos (hvan j) (hcd j).continuous (hae j).symm
  have hle_uj : ‖f j x‖ ≤ ‖u j‖ := by
    rw [hrep]
    exact norm_smoothBandRep_le hR_pos (hvan j) x
  have hsup : (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖ ≤ dyadicNorm α ∞ ∞ f := by
    rw [dyadicNorm_eq_ciSup hf hae]
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hmem_u
    exact le_ciSup ⟨C, Set.forall_mem_range.2 fun i ↦ by
      have hi := hC (Set.mem_range_self i)
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ ((i : ℝ) * α) * ‖u i‖)]
        using hi⟩ j
  calc ‖f j x‖ ≤ ‖u j‖ := hle_uj
    _ = (2 : ℝ) ^ (-((j : ℝ) * α)) * ((2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos]; simp
    _ ≤ (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f :=
        mul_le_mul_of_nonneg_left hsup (by positivity)

/-- Componentwise `MemLp (f j) ∞ volume` for `IsDyadicBlockSeq R α ∞ ∞ f`. -/
theorem memLp_dyadicBlock {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) :
    MemLp (f j) ∞ (volume : Measure (CoordinateSpace d)) :=
  memLp_top_of_bound (hf.2.1 j).continuous.aestronglyMeasurable
    ((2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f) (.of_forall (norm_dyadicBlock_le hf j))

/-- Canonical `Lp ℂ ∞` element of block `f j` for `IsDyadicBlockSeq R α ∞ ∞ f`. -/
def dyadicBlockLp {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) : Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) :=
  (memLp_dyadicBlock hf j).toLp (f j)

/-- Almost-everywhere agreement `(dyadicBlockLp hf j : CoordinateSpace d → ℂ) =ᵐ[volume] f j`. -/
theorem dyadicBlockLp_ae_eq {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) :
    (dyadicBlockLp hf j : CoordinateSpace d → ℂ) =ᵐ[volume] f j :=
  (memLp_dyadicBlock hf j).coeFn_toLp

/-- Identification of `dyadicBlockLp hf j` with any explicit `MemLp.toLp` witness. -/
theorem dyadicBlockLp_eq_toLp {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) (hmem : MemLp (f j) ∞ volume) :
    dyadicBlockLp hf j = hmem.toLp (f j) :=
  Lp.ext ((dyadicBlockLp_ae_eq hf j).trans hmem.coeFn_toLp.symm)

/-- `Lp` norm bound `‖dyadicBlockLp hf j‖ ≤ 2 ^ (-(j * α)) * dyadicNorm α ∞ ∞ f`. -/
theorem norm_dyadicBlockLp_le {R α : ℝ} {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) (j : ℕ) :
    ‖dyadicBlockLp hf j‖ ≤ (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f := by
  refine Lp.norm_top_le_of_ae_bound
    (mul_nonneg (by positivity) (dyadicNorm_nonneg _ _ _ _))
    ((dyadicBlockLp_ae_eq hf j).mono fun x hx ↦ ?_)
  rw [hx]
  exact norm_dyadicBlock_le hf j x

/-- Zero sequence lies in `IsDyadicBlockSeq R α ∞ ∞` with zero `dyadicNorm`. -/
theorem isDyadicBlockSeq_zero {R : ℝ} (hR : 0 < R) (α : ℝ) :
    IsDyadicBlockSeq R α ∞ ∞ (0 : ℕ → CoordinateSpace d → ℂ) := by
  refine ⟨hR, fun _ ↦ contDiff_zero_fun, fun _ ↦ 0, fun _ ↦ Lp.coeFn_zero ℂ ∞ volume,
    fun j ↦ ?_, memℓp_infty ⟨0, Set.forall_mem_range.2 fun j ↦ by simp⟩⟩
  rw [Lp.toTemperedDistribution_zero, FourierTransform.fourier_zero]
  intro ψ _
  rfl

/-- `dyadicNorm` of the zero sequence vanishes. -/
@[simp]
theorem dyadicNorm_zero (α : ℝ) :
    dyadicNorm α ∞ ∞ (0 : ℕ → CoordinateSpace d → ℂ) = 0 := by
  have hz := isDyadicBlockSeq_zero (d := d) one_pos α
  rw [dyadicNorm_eq_ciSup hz (fun _ ↦ Lp.coeFn_zero ℂ ∞ volume)]
  simp

/-- Majorization constructor for `IsDyadicBlockSeq R α ∞ ∞` and `dyadicNorm α ∞ ∞` from pointwise
bounds and spectral vanishing. -/
theorem isDyadicBlockSeq_and_dyadicNorm_le_of_top {R α M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {f : ℕ → CoordinateSpace d → ℂ} (hcd : ∀ j : ℕ, ContDiff ℝ ∞ (f j))
    (hbd : ∀ (j : ℕ) (x : CoordinateSpace d), ‖f j x‖ ≤ M * (2 : ℝ) ^ (-((j : ℝ) * α)))
    (hvan : ∀ (j : ℕ) (u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (u : CoordinateSpace d → ℂ) =ᵐ[volume] f j →
      IsVanishingOn (𝓕 (u : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ) :
    IsDyadicBlockSeq R α ∞ ∞ f ∧ dyadicNorm α ∞ ∞ f ≤ M := by
  have hmem (j : ℕ) : MemLp (f j) ∞ volume :=
    memLp_top_of_bound (hcd j).continuous.aestronglyMeasurable (M * (2 : ℝ) ^ (-((j : ℝ) * α)))
      (.of_forall (hbd j))
  let u : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun j ↦ (hmem j).toLp (f j)
  have hu (j : ℕ) : (u j : CoordinateSpace d → ℂ) =ᵐ[volume] f j := (hmem j).coeFn_toLp
  have hu_le (j : ℕ) : (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖ ≤ M := by
    have hnu : ‖u j‖ ≤ M * (2 : ℝ) ^ (-((j : ℝ) * α)) :=
      Lp.norm_top_le_of_ae_bound (by positivity)
        ((hu j).mono fun x hx ↦ by rw [hx]; exact hbd j x)
    calc (2 : ℝ) ^ ((j : ℝ) * α) * ‖u j‖
        ≤ (2 : ℝ) ^ ((j : ℝ) * α) * (M * (2 : ℝ) ^ (-((j : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left hnu (by positivity)
      _ = M * ((2 : ℝ) ^ ((j : ℝ) * α) * (2 : ℝ) ^ (-((j : ℝ) * α))) := by ring
      _ = M := by rw [← Real.rpow_add two_pos]; simp
  have hseq : IsDyadicBlockSeq R α ∞ ∞ f :=
    ⟨hR, hcd, u, hu, fun j ↦ hvan j (u j) (hu j),
      memℓp_infty ⟨M, Set.forall_mem_range.2 fun j ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hu_le j⟩⟩
  refine ⟨hseq, ?_⟩
  rw [dyadicNorm_eq_ciSup hseq hu]
  exact ciSup_le hu_le

/-- Sum closure for `IsDyadicBlockSeq R α ∞ ∞` and triangle inequality for `dyadicNorm`. -/
theorem isDyadicBlockSeq_add {R₁ R₂ α : ℝ} {f g : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R₁ α ∞ ∞ f) (hg : IsDyadicBlockSeq R₂ α ∞ ∞ g) :
    IsDyadicBlockSeq (max R₁ R₂) α ∞ ∞ (f + g) ∧
      dyadicNorm α ∞ ∞ (f + g) ≤ dyadicNorm α ∞ ∞ f + dyadicNorm α ∞ ∞ g := by
  have hR : 0 < max R₁ R₂ := lt_max_of_lt_left hf.1
  have hM : 0 ≤ dyadicNorm α ∞ ∞ f + dyadicNorm α ∞ ∞ g :=
    add_nonneg (dyadicNorm_nonneg α ∞ ∞ f) (dyadicNorm_nonneg α ∞ ∞ g)
  have hvan : ∀ (j : ℕ) (u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (u : CoordinateSpace d → ℂ) =ᵐ[volume] (f + g) j →
      IsVanishingOn (𝓕 (u : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (max R₁ R₂ * 2 ^ j))ᶜ := by
    intro j u hu
    obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hf.mono_radius (le_max_left R₁ R₂)
    obtain ⟨_, _, ug, hae_g, hvan_g, _⟩ := hg.mono_radius (le_max_right R₁ R₂)
    have hueq : u = uf j + ug j := Lp.ext <| hu.trans <| by
      filter_upwards [Lp.coeFn_add (uf j) (ug j), hae_f j, hae_g j] with x hadd hf' hg'
      rw [hadd]
      change f j x + g j x = (uf j : CoordinateSpace d → ℂ) x + (ug j : CoordinateSpace d → ℂ) x
      rw [hf', hg']
    rw [hueq, Lp.toTemperedDistribution_add, FourierTransform.fourier_add]
    intro ψ hψ
    rw [_root_.add_apply, hvan_f j ψ hψ, hvan_g j ψ hψ, add_zero]
  refine isDyadicBlockSeq_and_dyadicNorm_le_of_top hR hM
    (fun j ↦ (hf.2.1 j).add (hg.2.1 j)) (fun j x ↦ ?_) hvan
  calc ‖(f + g) j x‖ = ‖f j x + g j x‖ := rfl
    _ ≤ ‖f j x‖ + ‖g j x‖ := norm_add_le _ _
    _ ≤ (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f +
          (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ g :=
        add_le_add (norm_dyadicBlock_le hf j x) (norm_dyadicBlock_le hg j x)
    _ = (dyadicNorm α ∞ ∞ f + dyadicNorm α ∞ ∞ g) * (2 : ℝ) ^ (-((j : ℝ) * α)) := by ring

/-- Scalar multiplication closure for `IsDyadicBlockSeq R α ∞ ∞`. -/
theorem isDyadicBlockSeq_smul {R α : ℝ} (c : ℂ) {f : ℕ → CoordinateSpace d → ℂ}
    (hf : IsDyadicBlockSeq R α ∞ ∞ f) :
    IsDyadicBlockSeq R α ∞ ∞ (fun j x ↦ c * f j x) ∧
      dyadicNorm α ∞ ∞ (fun j x ↦ c * f j x) ≤ ‖c‖ * dyadicNorm α ∞ ∞ f := by
  have hM : 0 ≤ ‖c‖ * dyadicNorm α ∞ ∞ f :=
    mul_nonneg (norm_nonneg c) (dyadicNorm_nonneg α ∞ ∞ f)
  have hvan : ∀ (j : ℕ) (u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (u : CoordinateSpace d → ℂ) =ᵐ[volume] (fun x ↦ c * f j x) →
      IsVanishingOn (𝓕 (u : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ := by
    intro j u hu
    obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hf
    have hueq : u = c • uf j := Lp.ext <| hu.trans <| by
      filter_upwards [Lp.coeFn_smul c (uf j), hae_f j] with x hsmul hf'
      rw [hsmul, Pi.smul_apply, smul_eq_mul, hf']
    rw [hueq, Lp.toTemperedDistribution_smul, FourierTransform.fourier_smul]
    intro ψ hψ
    rw [_root_.smul_apply, hvan_f j ψ hψ, smul_zero]
  refine isDyadicBlockSeq_and_dyadicNorm_le_of_top hf.1 hM
    (fun j ↦ contDiff_const.mul (hf.2.1 j)) (fun j x ↦ ?_) hvan
  calc ‖c * f j x‖ = ‖c‖ * ‖f j x‖ := norm_mul _ _
    _ ≤ ‖c‖ * ((2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f) :=
        mul_le_mul_of_nonneg_left (norm_dyadicBlock_le hf j x) (norm_nonneg c)
    _ = (‖c‖ * dyadicNorm α ∞ ∞ f) * (2 : ℝ) ^ (-((j : ℝ) * α)) := by ring

end DyadicBlockSequences

section DyadicDerivatives

variable {d : ℕ}

/-- Componentwise multi-index derivative sequence `∂^k f := {∂^k f^j}_{j=0}^∞`. -/
@[expose]
def partialDerivSeq (k : MultiIndex d) (f : ℕ → CoordinateSpace d → ℂ) :
    ℕ → CoordinateSpace d → ℂ :=
  fun j ↦ partialDeriv k (f j)

/-- Pointwise evaluation of `partialDerivSeq`. -/
@[simp]
theorem partialDerivSeq_apply (k : MultiIndex d) (f : ℕ → CoordinateSpace d → ℂ) (j : ℕ) :
    partialDerivSeq k f j = partialDeriv k (f j) :=
  rfl

private theorem isVanishingOn_fourier_partialDerivWordDistr (L : List (Fin d))
    {T : 𝓢'(CoordinateSpace d, ℂ)} {s : Set (CoordinateSpace d)}
    (hT : IsVanishingOn (𝓕 T : 𝓢'(CoordinateSpace d, ℂ)) s) :
    IsVanishingOn (𝓕 (partialDerivWordDistr ℂ L T) : 𝓢'(CoordinateSpace d, ℂ)) s := by
  induction L with
  | nil => exact hT
  | cons i is ih =>
    rw [partialDerivWordDistr_cons, ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply]
    exact isVanishingOn_fourier_lineDerivOp ih _

/-- Distributional partial differentiation preserves Fourier vanishing on any open set `s`. -/
theorem isVanishingOn_fourier_partialDerivDistr (k : MultiIndex d)
    {T : 𝓢'(CoordinateSpace d, ℂ)} {s : Set (CoordinateSpace d)}
    (hT : IsVanishingOn (𝓕 T : 𝓢'(CoordinateSpace d, ℂ)) s) :
    IsVanishingOn (𝓕 (partialDerivDistr k T) : 𝓢'(CoordinateSpace d, ℂ)) s :=
  isVanishingOn_fourier_partialDerivWordDistr (multiIndexToWord k) hT

/-- Any coordinate derivative along a word `M` agrees with `partialDeriv` at the coordinate-count
multi-index `fun i ↦ M.count i`. -/
theorem coordinateDeriv_eq_partialDeriv_count (M : List (Fin d))
    {g : CoordinateSpace d → ℂ} (hg : ContDiff ℝ M.length g) :
    TauCeti.coordinateDeriv M g = partialDeriv (fun i ↦ M.count i) g := by
  have hperm : M.Perm (multiIndexToWord (fun i ↦ M.count i)) := by
    rw [List.perm_iff_count]
    intro i; simp
  ext x
  rw [partialDeriv_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
    TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
  exact congrFun ((hperm.map _).iteratedFDerivAlong_eq (by simpa using hg) (by simp)) x

/-- Bernstein derivative estimate on $\mathbb{B}^\alpha$:
`‖∂^k f‖_{α - |k|} ≤ bernsteinConst d k * R ^ |k| * ‖f‖_α`. -/
theorem isDyadicBlockSeq_partialDerivSeq {R α : ℝ} (k : MultiIndex d)
    {f : ℕ → CoordinateSpace d → ℂ} (hf : IsDyadicBlockSeq R α ∞ ∞ f) :
    IsDyadicBlockSeq R (α - k.degree) ∞ ∞ (partialDerivSeq k f) ∧
      dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k f) ≤
        bernsteinConst d k * R ^ k.degree * dyadicNorm α ∞ ∞ f := by
  have hR : 0 < R := hf.1
  have hC0 : 0 ≤ bernsteinConst d k * R ^ k.degree * dyadicNorm α ∞ ∞ f :=
    mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
      (dyadicNorm_nonneg α ∞ ∞ f)
  have hvan_all : ∀ (j : ℕ) (u : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (u : CoordinateSpace d → ℂ) =ᵐ[volume] f j →
      IsVanishingOn (𝓕 (u : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) (R * 2 ^ j))ᶜ := by
    intro j u hu
    obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hf
    have hueq : u = uf j := Lp.ext (hu.trans (hae_f j).symm)
    exact hueq ▸ hvan_f j
  have hpt : ∀ (j : ℕ) (k' : MultiIndex d) (x : CoordinateSpace d),
      ‖partialDeriv k' (f j) x‖ ≤
        bernsteinConst d k' * R ^ k'.degree * dyadicNorm α ∞ ∞ f *
          (2 : ℝ) ^ (-((j : ℝ) * (α - k'.degree))) := by
    intro j k' x
    have hRj : 0 < R * 2 ^ j := by positivity
    have hbd_j : ∀ z : CoordinateSpace d,
        ‖f j z‖ ≤ (2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f :=
      norm_dyadicBlock_le hf j
    have hderiv := norm_partialDeriv_le_of_isVanishingOn_fourier hRj
      (mul_nonneg (by positivity) (dyadicNorm_nonneg _ _ _ _))
      (hf.2.1 j) hbd_j (fun u hu ↦ hvan_all j u hu) k' x
    calc ‖partialDeriv k' (f j) x‖
        ≤ bernsteinConst d k' * (R * 2 ^ j) ^ k'.degree *
            ((2 : ℝ) ^ (-((j : ℝ) * α)) * dyadicNorm α ∞ ∞ f) := hderiv
      _ = bernsteinConst d k' * R ^ k'.degree * dyadicNorm α ∞ ∞ f *
            ((2 : ℝ) ^ ((j : ℝ) * (k'.degree : ℝ)) * (2 : ℝ) ^ (-((j : ℝ) * α))) := by
          rw [mul_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * k'.degree), Nat.cast_mul]
          ring
      _ = bernsteinConst d k' * R ^ k'.degree * dyadicNorm α ∞ ∞ f *
            (2 : ℝ) ^ (-((j : ℝ) * (α - k'.degree))) := by
          rw [← Real.rpow_add two_pos]
          congr 2; ring
  refine isDyadicBlockSeq_and_dyadicNorm_le_of_top hR hC0
    (fun j ↦ contDiff_partialDeriv (hf.2.1 j) k) (fun j x ↦ hpt j k x) ?_
  intro j w hw
  have hseq := hf
  obtain ⟨_, _, uf, hae_f, hvan_f, _⟩ := hseq
  have hmem_f : MemLp (f j) ∞ volume := memLp_dyadicBlock hf j
  have hmem_df : MemLp (partialDeriv k (f j)) ∞ volume :=
    memLp_top_of_bound (contDiff_partialDeriv (hf.2.1 j) k).continuous.aestronglyMeasurable
      (bernsteinConst d k * R ^ k.degree * dyadicNorm α ∞ ∞ f *
        (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))))
      (.of_forall (hpt j k))
  have huf_eq : uf j = hmem_f.toLp (f j) := Lp.ext ((hae_f j).trans hmem_f.coeFn_toLp.symm)
  have hw_eq : w = hmem_df.toLp (partialDeriv k (f j)) := Lp.ext (hw.trans hmem_df.coeFn_toLp.symm)
  have hb_list : ∀ M : List (Fin d), M.length ≤ k.degree →
      ∃ C : ℝ, ∀ x : CoordinateSpace d, ‖TauCeti.coordinateDeriv M (f j) x‖ ≤ C := by
    intro M _
    let kM : MultiIndex d := fun i ↦ M.count i
    refine ⟨bernsteinConst d kM * R ^ kM.degree * dyadicNorm α ∞ ∞ f *
      (2 : ℝ) ^ (-((j : ℝ) * (α - kM.degree))), fun x ↦ ?_⟩
    rw [coordinateDeriv_eq_partialDeriv_count M ((hf.2.1 j).of_le (by exact_mod_cast le_top))]
    exact hpt j kM x
  have hpd := partialDerivDistr_toDistr_eq_partialDeriv k
    ((hf.2.1 j).of_le (by exact_mod_cast le_top)) hb_list hmem_f hmem_df
  rw [← huf_eq] at hpd
  rw [hw_eq, ← hpd]
  exact isVanishingOn_fourier_partialDerivDistr k (hvan_f j)

end DyadicDerivatives

end Papers.arxiv_2409_10817
