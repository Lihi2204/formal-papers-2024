module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "On quantum Floquet
   theorem", arXiv:2404.06999, https://arxiv.org/abs/2404.06999. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06999.SchrodingerPropagator
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spatial-Mean Gauge Reductions and Conjugacy Invariance

This module formalizes Remarks 3 and 4 from the introduction of Treschev (2024):

1. **Spatial-mean gauge transformation (Remark 3)**: removing the time-dependent spatial average
   $v_0(t) = \frac{1}{2\pi}\int_0^{2\pi} V(x, t)\,dx$ or replacing it by its space-time average
   $v_{00} = \frac{1}{2\pi}\int_0^{2\pi} v_0(t)\,dt$ multiplies the Schrödinger propagator $W(t)$
   by a unimodular scalar phase factor $\exp\left(\frac{1}{ih}\int_0^t \mu(\tau)\,d\tau\right)$,
   reducing the Floquet monodromy problem without loss of generality to $v_0(t) \equiv 0$.
2. **Coordinate conjugation invariance (Remark 4)**: for a time-independent invertible (or
   unitary) operator $U$ on $L^2(\mathbb{T})$ or $\ell^2(\mathbb{Z})$, the conjugated propagator
   $\tilde W(t) = U^{-1} W(t) U$ satisfies $\tilde W(t + 2\pi) = \tilde W(t) \tilde{\mathcal{M}}$
   with conjugated monodromy $\tilde{\mathcal{M}} = U^{-1} \mathcal{M} U$.

## Main declarations

* `Papers.arxiv_2404_06999.spatialMean`, `spaceTimeMean`: instantaneous spatial average
  $v_0(t)$ and space-time average $v_{00}$.
* `Papers.arxiv_2404_06999.zeroMeanPotential`, `constMeanPotential`: gauge-reduced potentials
  $V(x, t) - v_0(t)$ and $V(x, t) - (v_0(t) - v_{00})$.
* `Papers.arxiv_2404_06999.schrodingerPropagatorSeq_sub_scalar_gauge`: scalar phase relation
  between propagators whose potentials differ by a continuous time-dependent scalar $\mu(t)$.
* `Papers.arxiv_2404_06999.schrodingerPropagatorSeq_constMeanPotential`,
  `monodromySeq_constMeanPotential`, `schrodingerPropagatorSeq_zeroMeanPotential`,
  `monodromySeq_zeroMeanPotential`: Remark 3 gauge-reduction theorems.
* `Papers.arxiv_2404_06999.conjPropagatorTorus`, `conjMonodromyTorus`,
  `conjPropagatorSeq`, `conjMonodromySeq`: Remark 4 conjugated propagators and monodromy
  operators.

## Source correspondence

* Spatial-mean gauge reduction (Remark 3): `spatialMean`, `spaceTimeMean`,
  `zeroMeanPotential`, `constMeanPotential`, `schrodingerPropagatorSeq_sub_scalar_gauge`,
  `schrodingerPropagatorSeq_sub_const`, `schrodingerPropagatorSeq_constMeanPotential`,
  `monodromySeq_constMeanPotential`, `schrodingerPropagatorSeq_zeroMeanPotential`,
  `monodromySeq_zeroMeanPotential`.
* Conjugacy invariance (Remark 4): `conjPropagatorTorus`, `conjMonodromyTorus`,
  `conjPropagatorSeq`, `conjMonodromySeq`, `conjPropagatorTorus_add_two_pi`,
  `conjPropagatorTorus_mem_unitary`, `conjMonodromyTorus_mem_unitary`,
  `conjPropagatorSeq_mem_unitary`, `conjMonodromySeq_mem_unitary`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Topology
open scoped ComplexConjugate InnerProductSpace
open scoped Papers.arxiv_2404_06999

namespace Papers.arxiv_2404_06999

/-! ### 1. Spatial-mean gauge reduction (Remark 3) -/

/-- Instantaneous spatial mean $v_0(t) = \frac{1}{2\pi} \int_0^{2\pi} V(x, t)\,dx \in \mathbb{R}$.
-/
noncomputable def spatialMean (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (t : ℝ) : ℝ :=
  (spatialFourierCoeff V 0 t).re

@[simp] lemma spatialMean_ofReal (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (t : ℝ) :
    (spatialMean V t : ℂ) = spatialFourierCoeff V 0 t := by
  have him : (spatialFourierCoeff V 0 t).im = 0 := by
    have hconj := spatialFourierCoeff_neg V 0 t
    rw [neg_zero, RCLike.star_def] at hconj
    have him' := congr_arg Complex.im hconj.symm
    simp only [Complex.conj_im] at him'
    linarith
  exact Complex.ext rfl (by simp [him])

lemma spatialMean_eq_intervalIntegral (V : AddCircle (2 * Real.pi) → ℝ → ℝ) (t : ℝ) :
    spatialMean V t = (1 / (2 * Real.pi)) * ∫ x in (0 : ℝ)..(2 * Real.pi), V x t := by
  apply Complex.ofReal_injective
  rw [spatialMean_ofReal, spatialFourierCoeff_eq_intervalIntegral]
  simp [Complex.real_smul, intervalIntegral.integral_ofReal]

/-- Space-time average $v_{00} = \frac{1}{2\pi} \int_0^{2\pi} v_0(t)\,dt$ of the potential. -/
noncomputable def spaceTimeMean (V : AddCircle (2 * Real.pi) → ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (0 : ℝ)..(2 * Real.pi), spatialMean V t

/-- Zero-spatial-mean potential $\tilde V(x, t) = V(x, t) - v_0(t)$. -/
noncomputable def zeroMeanPotential (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ := V x t - spatialMean V t

/-- Constant-spatial-mean potential $V_1(x, t) = V(x, t) - (v_0(t) - v_{00})$. -/
noncomputable def constMeanPotential (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    (x : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ := V x t - (spatialMean V t - spaceTimeMean V)

private lemma spatialFourierCoeff_sub_timeFunc (V : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {μ : ℝ → ℝ} (k : ℤ) (t : ℝ) (hcont : Continuous (fun x ↦ V x t)) :
    spatialFourierCoeff (fun x s ↦ V x s - μ s) k t =
      spatialFourierCoeff V k t - if k = 0 then (μ t : ℂ) else 0 := by
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ ((V x t - μ t : ℝ) : ℂ)) =
      (fun x : AddCircle (2 * Real.pi) ↦ (V x t : ℂ)) +
        (fun _ : AddCircle (2 * Real.pi) ↦ (-(μ t : ℂ))) := by ext x; simp [sub_eq_add_neg]
  have h1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦ (V x t : ℂ))
      AddCircle.haarAddCircle :=
    (Complex.continuous_ofReal.comp hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [spatialFourierCoeff_def, hfun, congr_fun (fourierCoeff.add h1 (integrable_const _)) k,
    Pi.add_apply, fourierCoeff_const, Pi.single_apply, spatialFourierCoeff_def]
  split_ifs with hk <;> simp [hk, sub_eq_add_neg]

section GaugeReduction

variable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
  (hV : IsSmoothPotential V α γ β c_v)
include hV

theorem hasZeroSpatialMean_zeroMeanPotential : HasZeroSpatialMean (zeroMeanPotential V) := by
  rw [hasZeroSpatialMean_iff]; intro t
  change spatialFourierCoeff (fun x s ↦ V x s - spatialMean V s) 0 t = 0
  rw [spatialFourierCoeff_sub_timeFunc V 0 t (hV.continuous_space t)]; simp

theorem isSmoothPotential_zeroMeanPotential :
    IsSmoothPotential (zeroMeanPotential V) α γ β c_v := by
  have hfn (k : ℤ) : spatialFourierCoeff (zeroMeanPotential V) k =
      if k = 0 then 0 else spatialFourierCoeff V k := by
    ext t
    change spatialFourierCoeff (fun x s ↦ V x s - spatialMean V s) k t = _
    rw [spatialFourierCoeff_sub_timeFunc V k t (hV.continuous_space t)]
    split_ifs with hk <;> simp [hk]
  refine ⟨hV.beta_nonneg, hV.cv_nonneg, fun t ↦ (hV.continuous_space t).sub continuous_const,
    fun x t ↦ by simp [zeroMeanPotential, hV.periodic_time x t, spatialMean,
      periodic_spatialFourierCoeff hV.periodic_time 0 t],
    fun k ↦ by rw [hfn k]; split_ifs; exacts [contDiff_const, hV.contDiff_fourier k],
    fun k ↦ ?_⟩
  rw [hfn k]; split_ifs
  · rw [periodicCGammaNorm_zero]
    exact div_nonneg (mul_nonneg hV.cv_nonneg (Real.exp_pos _).le) (japaneseBracket_pow_pos k α).le
  · exact hV.fourier_bound k

private lemma abs_spaceTimeMean_le : |spaceTimeMean V| ≤ c_v := by
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi), ‖spatialMean V t‖ ≤ c_v := fun t _ ↦ by
    rw [Real.norm_eq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, spatialMean_ofReal]
    simpa using hV.norm_spatialFourierCoeff_le 0 t
  have hint : |∫ t in (0 : ℝ)..(2 * Real.pi), spatialMean V t| ≤ c_v * (2 * Real.pi) := by
    simpa [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [spaceTimeMean, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc
    1 / (2 * Real.pi) * |∫ t in (0 : ℝ)..(2 * Real.pi), spatialMean V t| ≤
        1 / (2 * Real.pi) * (c_v * (2 * Real.pi)) := by gcongr
    _ = c_v := by field_simp [Real.two_pi_pos.ne']

omit hV in
private lemma periodicCGammaNorm_const_le (γ : ℕ) (c : ℂ) :
    periodicCGammaNorm γ (fun _ : ℝ ↦ c) ≤ ‖c‖ := by
  refine periodicCGammaNorm_le_of_forall_le fun r _ t _ ↦ ?_
  cases r with
  | zero => simp [iteratedDeriv_zero]
  | succ m =>
    rw [iteratedDeriv_succ']
    have hzero : deriv (fun _ : ℝ ↦ c) = 0 := by ext s; simp
    rw [hzero]; simp

theorem isSmoothPotential_constMeanPotential :
    IsSmoothPotential (constMeanPotential V) α γ β c_v := by
  have hfn (k : ℤ) : spatialFourierCoeff (constMeanPotential V) k =
      if k = 0 then (fun _ : ℝ ↦ (spaceTimeMean V : ℂ)) else spatialFourierCoeff V k := by
    ext t
    change spatialFourierCoeff (fun x s ↦ V x s - (spatialMean V s - spaceTimeMean V)) k t = _
    rw [spatialFourierCoeff_sub_timeFunc V k t (hV.continuous_space t)]
    split_ifs with hk <;> simp [hk]
  refine ⟨hV.beta_nonneg, hV.cv_nonneg, fun t ↦ (hV.continuous_space t).sub continuous_const,
    fun x t ↦ by simp [constMeanPotential, hV.periodic_time x t, spatialMean,
      periodic_spatialFourierCoeff hV.periodic_time 0 t],
    fun k ↦ by rw [hfn k]; split_ifs; exacts [contDiff_const, hV.contDiff_fourier k],
    fun k ↦ ?_⟩
  rw [hfn k]; split_ifs with hk
  · subst hk
    simpa using (periodicCGammaNorm_const_le γ (spaceTimeMean V : ℂ)).trans
      (by simpa using abs_spaceTimeMean_le V hV)
  · exact hV.fourier_bound k

theorem isSmoothPotential_sub_const (c : ℝ) :
    IsSmoothPotential (fun x t ↦ V x t - c) α γ β (c_v + |c|) := by
  have hfn (k : ℤ) : spatialFourierCoeff (fun x t ↦ V x t - c) k =
      if k = 0 then (fun t : ℝ ↦ spatialFourierCoeff V 0 t - (c : ℂ)) else
        spatialFourierCoeff V k := by
    ext t
    rw [spatialFourierCoeff_sub_timeFunc V (μ := fun _ ↦ c) k t (hV.continuous_space t)]
    split_ifs with hk
    · subst hk; rfl
    · simp
  refine ⟨hV.beta_nonneg, add_nonneg hV.cv_nonneg (abs_nonneg c),
    fun t ↦ (hV.continuous_space t).sub continuous_const,
    fun x t ↦ by simp [hV.periodic_time x t],
    fun k ↦ by
      rw [hfn k]; split_ifs
      · exact (hV.contDiff_fourier 0).sub contDiff_const
      · exact hV.contDiff_fourier k,
    fun k ↦ ?_⟩
  rw [hfn k]; split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, abs_zero, mul_zero, Real.exp_zero, mul_one, japaneseBracket_zero,
      one_pow, div_one]
    refine periodicCGammaNorm_le_of_forall_le fun r hr t _ ↦ ?_
    have h0 : ‖iteratedDeriv r (spatialFourierCoeff V 0) t‖ ≤ c_v := by
      simpa using hV.norm_iteratedDeriv_spatialFourierCoeff_le hr 0 t
    cases r with
    | zero =>
      rw [iteratedDeriv_zero] at h0 ⊢
      exact (norm_sub_le _ _).trans (add_le_add h0 (by simp))
    | succ m =>
      have hdiff : ContDiff ℝ (m + 1) (spatialFourierCoeff V 0) :=
        (hV.contDiff_fourier 0).of_le (by exact_mod_cast hr)
      rw [show (fun s : ℝ ↦ spatialFourierCoeff V 0 s - (c : ℂ)) =
          spatialFourierCoeff V 0 - (fun _ : ℝ ↦ (c : ℂ)) from rfl,
        iteratedDeriv_sub (hdiff.contDiffAt.of_le le_rfl) contDiffAt_const]
      have hc0 : iteratedDeriv (m + 1) (fun _ : ℝ ↦ (c : ℂ)) t = 0 := by
        rw [iteratedDeriv_succ']
        have hdz : deriv (fun _ : ℝ ↦ (c : ℂ)) = 0 := by ext s; simp
        rw [hdz]; simp
      rw [hc0, sub_zero]
      exact h0.trans (le_add_of_nonneg_right (abs_nonneg c))
  · exact (hV.fourier_bound k).trans <| div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg c)) (Real.exp_pos _).le)
      (japaneseBracket_pow_pos k α).le

end GaugeReduction

private lemma hasDerivAt_gaugePhase {μ : ℝ → ℝ} (hμ : Continuous μ) (h t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦ Complex.exp ((1 / (Complex.I * (h : ℂ))) * ∫ σ in (0 : ℝ)..τ, (μ σ : ℂ)))
      (((μ t : ℂ) / (Complex.I * (h : ℂ))) *
        Complex.exp ((1 / (Complex.I * (h : ℂ))) * ∫ σ in (0 : ℝ)..t, (μ σ : ℂ))) t := by
  have hc : Continuous (fun σ : ℝ ↦ (μ σ : ℂ)) := Complex.continuous_ofReal.comp hμ
  have hint := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine (hint.const_mul (1 / (Complex.I * (h : ℂ)))).cexp.congr_deriv ?_; ring

/-- Scalar gauge transformation: if the spatial Fourier modes of $V$ and $\tilde V$ differ by a
continuous scalar $\mu(t)$ at mode $0$, then
$W_V(t) = \exp\!\left(\frac{1}{ih} \int_0^t \mu(\tau)\,d\tau\right) W_{\tilde V}(t)$. -/
theorem schrodingerPropagatorSeq_sub_scalar_gauge
    (V V' : AddCircle (2 * Real.pi) → ℝ → ℝ)
    {α α' γ γ' : ℕ} {β β' c_v c_v' : ℝ}
    (hV : IsSmoothPotential V α γ β c_v) (hV' : IsSmoothPotential V' α' γ' β' c_v')
    (hα : 2 ≤ α) (hα' : 2 ≤ α') (h t : ℝ)
    {μ : ℝ → ℝ} (hμ : Continuous μ)
    (hcoeff : ∀ (k : ℤ) (τ : ℝ),
      spatialFourierCoeff V k τ = spatialFourierCoeff V' k τ + if k = 0 then (μ τ : ℂ) else 0) :
    schrodingerPropagatorSeq V hV hα h t =
      Complex.exp ((1 / (Complex.I * (h : ℂ))) * ∫ σ in (0 : ℝ)..t, (μ σ : ℂ)) •
        schrodingerPropagatorSeq V' hV' hα' h t := by
  let Φ : ℝ → ℂ := fun τ ↦
    Complex.exp ((1 / (Complex.I * (h : ℂ))) * ∫ σ in (0 : ℝ)..τ, (μ σ : ℂ))
  have hΦ_cont : Continuous Φ := by
    have hc : Continuous (fun σ : ℝ ↦ (μ σ : ℂ)) := Complex.continuous_ofReal.comp hμ
    exact (continuous_const.mul (continuous_iff_continuousAt.mpr fun τ ↦
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 τ)
        hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt)).cexp
  ext x₀ : 1; rw [smul_apply]
  let u : ℝ → SeqL2 := fun τ ↦ Φ τ • schrodingerPropagatorSeq V' hV' hα' h τ x₀
  have hu_cont : Continuous u :=
    hΦ_cont.smul (continuous_schrodingerPropagatorSeq_apply V' hV' hα' h x₀)
  have hu_ode : ∀ (k : ℤ) (τ : ℝ),
      HasDerivAt (fun σ : ℝ ↦ (u σ) k)
        (((k : ℂ) ^ 2 * (u τ) k +
            ∑' j : ℤ, spatialFourierCoeff V (k - j) τ * (u τ) j) /
          (Complex.I * (h : ℂ))) τ := fun k τ ↦ by
    have hfun : (fun σ : ℝ ↦ (u σ) k) =
        fun σ : ℝ ↦ Φ σ * (schrodingerPropagatorSeq V' hV' hα' h σ x₀) k := by ext σ; simp [u]
    rw [hfun]
    refine ((hasDerivAt_gaugePhase hμ h τ).fun_mul
      (schrodingerPropagatorSeq_hasDerivAt_coord V' hV' hα' h τ x₀ k)).congr_deriv ?_
    have hsum' : Summable (fun j : ℤ ↦
        spatialFourierCoeff V' (k - j) τ * (schrodingerPropagatorSeq V' hV' hα' h τ x₀) j) := by
      simpa [seqMatrixEntry_potentialToeplitzSeq] using
        summable_seqMatrixEntry_mul (potentialToeplitzSeq V' hV' hα' τ)
          (schrodingerPropagatorSeq V' hV' hα' h τ x₀) k
    have hu_j (j : ℤ) : (u τ) j = Φ τ * (schrodingerPropagatorSeq V' hV' hα' h τ x₀) j := by
      simp [u]
    have hsum_phi :
        (∑' j : ℤ, spatialFourierCoeff V (k - j) τ * (u τ) j) =
          (μ τ : ℂ) * (u τ) k +
            Φ τ * ∑' j : ℤ, spatialFourierCoeff V' (k - j) τ *
              (schrodingerPropagatorSeq V' hV' hα' h τ x₀) j := by
      have hterm : (fun j : ℤ ↦ spatialFourierCoeff V (k - j) τ * (u τ) j) =
          fun j : ℤ ↦ Φ τ * (spatialFourierCoeff V' (k - j) τ *
              (schrodingerPropagatorSeq V' hV' hα' h τ x₀) j) +
            (if j = k then (μ τ : ℂ) * (u τ) k else 0) := by
        ext j; rw [hcoeff (k - j) τ]
        by_cases hjk : j = k
        · subst hjk; simp [hu_j j]; ring
        · have hk : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
          simp [hjk, hk, hu_j j]; ring
      rw [hterm, Summable.tsum_add (hsum'.mul_left (Φ τ))
        (hasSum_ite_eq k ((μ τ : ℂ) * (u τ) k)).summable,
        hsum'.tsum_mul_left, tsum_ite_eq, add_comm]
    rw [hsum_phi, hu_j k]; ring
  exact (eq_schrodingerPropagatorSeq_of_hasDerivAt_coord V hV hα h hu_cont hu_ode
    (by simp [u, Φ]) t).symm

/-! ### 2. Corollaries for spatial-mean and conjugacy reductions (Remarks 3 and 4) -/

section GaugeCorollaries

variable (V : AddCircle (2 * Real.pi) → ℝ → ℝ) {α γ : ℕ} {β c_v : ℝ}
  (hV : IsSmoothPotential V α γ β c_v) (hα : 2 ≤ α)

theorem schrodingerPropagatorSeq_sub_const (h t c : ℝ) :
    schrodingerPropagatorSeq (fun x s ↦ V x s - c)
        (isSmoothPotential_sub_const V hV c) hα h t =
      Complex.exp (-((c : ℂ) * (t : ℂ)) / (Complex.I * (h : ℂ))) •
        schrodingerPropagatorSeq V hV hα h t := by
  have hgauge := schrodingerPropagatorSeq_sub_scalar_gauge V (fun x s ↦ V x s - c) hV
    (isSmoothPotential_sub_const V hV c) hα hα h t (μ := fun _ ↦ c) continuous_const
    fun k τ ↦ by
      rw [spatialFourierCoeff_sub_timeFunc V (μ := fun _ ↦ c) k τ (hV.continuous_space τ)]; ring
  have hint : (1 / (Complex.I * (h : ℂ))) * ∫ _ in (0 : ℝ)..t, (c : ℂ) =
      ((c : ℂ) * (t : ℂ)) / (Complex.I * (h : ℂ)) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; ring
  rw [hint] at hgauge
  rw [hgauge, smul_smul, ← Complex.exp_add]
  have hzero : -((c : ℂ) * (t : ℂ)) / (Complex.I * (h : ℂ)) +
      ((c : ℂ) * (t : ℂ)) / (Complex.I * (h : ℂ)) = 0 := by ring
  rw [hzero, Complex.exp_zero, one_smul]

theorem schrodingerPropagatorSeq_constMeanPotential (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h t =
      Complex.exp ((1 / (Complex.I * (h : ℂ))) *
          ∫ σ in (0 : ℝ)..t, ((spatialMean V σ - spaceTimeMean V : ℝ) : ℂ)) •
        schrodingerPropagatorSeq (constMeanPotential V)
          (isSmoothPotential_constMeanPotential V hV) hα h t := by
  have hμ : Continuous (fun σ : ℝ ↦ spatialMean V σ - spaceTimeMean V) :=
    (Complex.continuous_re.comp (hV.contDiff_fourier 0).continuous).sub continuous_const
  refine schrodingerPropagatorSeq_sub_scalar_gauge V (constMeanPotential V) hV
    (isSmoothPotential_constMeanPotential V hV) hα hα h t hμ fun k τ ↦ ?_
  change spatialFourierCoeff V k τ =
    spatialFourierCoeff (fun x s ↦ V x s - (spatialMean V s - spaceTimeMean V)) k τ + _
  rw [spatialFourierCoeff_sub_timeFunc V k τ (hV.continuous_space τ)]; ring

theorem monodromySeq_constMeanPotential (h : ℝ) :
    monodromySeq V hV hα h =
      monodromySeq (constMeanPotential V) (isSmoothPotential_constMeanPotential V hV) hα h := by
  rw [monodromySeq_def, monodromySeq_def,
    schrodingerPropagatorSeq_constMeanPotential V hV hα h (2 * Real.pi)]
  have hint_real :
      ∫ σ in (0 : ℝ)..(2 * Real.pi), (spatialMean V σ - spaceTimeMean V) = 0 := by
    have hcont : Continuous (spatialMean V) :=
      Complex.continuous_re.comp (hV.contDiff_fourier 0).continuous
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, spaceTimeMean]
    field_simp [Real.two_pi_pos.ne']; ring
  have hint_c :
      ∫ σ in (0 : ℝ)..(2 * Real.pi), ((spatialMean V σ - spaceTimeMean V : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, hint_real, Complex.ofReal_zero]
  rw [hint_c, mul_zero, Complex.exp_zero, one_smul]

theorem schrodingerPropagatorSeq_zeroMeanPotential (h t : ℝ) :
    schrodingerPropagatorSeq V hV hα h t =
      Complex.exp ((1 / (Complex.I * (h : ℂ))) *
          ∫ σ in (0 : ℝ)..t, (spatialMean V σ : ℂ)) •
        schrodingerPropagatorSeq (zeroMeanPotential V)
          (isSmoothPotential_zeroMeanPotential V hV) hα h t := by
  refine schrodingerPropagatorSeq_sub_scalar_gauge V (zeroMeanPotential V) hV
    (isSmoothPotential_zeroMeanPotential V hV) hα hα h t
    (Complex.continuous_re.comp (hV.contDiff_fourier 0).continuous) fun k τ ↦ ?_
  change spatialFourierCoeff V k τ =
    spatialFourierCoeff (fun x s ↦ V x s - spatialMean V s) k τ + _
  rw [spatialFourierCoeff_sub_timeFunc V k τ (hV.continuous_space τ)]; ring

theorem monodromySeq_zeroMeanPotential (h : ℝ) :
    monodromySeq V hV hα h =
      Complex.exp ((2 * Real.pi * spaceTimeMean V : ℂ) / (Complex.I * (h : ℂ))) •
        monodromySeq (zeroMeanPotential V) (isSmoothPotential_zeroMeanPotential V hV) hα h := by
  rw [monodromySeq_def, monodromySeq_def,
    schrodingerPropagatorSeq_zeroMeanPotential V hV hα h (2 * Real.pi),
    intervalIntegral.integral_ofReal, spaceTimeMean]
  congr 2; push_cast; field_simp [Real.two_pi_pos.ne']

/-- Conjugated propagator $\tilde W(t) = U^{-1} W(t) U$ on $L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def conjPropagatorTorus (U : TorusL2 ≃L[ℂ] TorusL2) (h t : ℝ) :
    TorusL2 →L[ℂ] TorusL2 :=
  (U.symm : TorusL2 →L[ℂ] TorusL2).comp
    ((schrodingerPropagatorTorus V hV hα h t).comp (U : TorusL2 →L[ℂ] TorusL2))

/-- Conjugated monodromy operator $\tilde{\mathcal{M}} = U^{-1} \mathcal{M} U$ on
$L^2(\mathbb{R}/2\pi\mathbb{Z})$. -/
noncomputable def conjMonodromyTorus (U : TorusL2 ≃L[ℂ] TorusL2) (h : ℝ) :
    TorusL2 →L[ℂ] TorusL2 :=
  conjPropagatorTorus V hV hα U h (2 * Real.pi)

/-- Conjugated propagator $\tilde W(t) = U^{-1} W(t) U$ on $\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def conjPropagatorSeq (U : SeqL2 ≃L[ℂ] SeqL2) (h t : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  (U.symm : SeqL2 →L[ℂ] SeqL2).comp
    ((schrodingerPropagatorSeq V hV hα h t).comp (U : SeqL2 →L[ℂ] SeqL2))

/-- Conjugated monodromy operator $\tilde{\mathcal{M}} = U^{-1} \mathcal{M} U$ on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def conjMonodromySeq (U : SeqL2 ≃L[ℂ] SeqL2) (h : ℝ) : SeqL2 →L[ℂ] SeqL2 :=
  conjPropagatorSeq V hV hα U h (2 * Real.pi)

@[simp] theorem conjPropagatorTorus_zero (U : TorusL2 ≃L[ℂ] TorusL2) (h : ℝ) :
    conjPropagatorTorus V hV hα U h 0 = ContinuousLinearMap.id ℂ TorusL2 := by
  ext f : 1
  simp [conjPropagatorTorus, ContinuousLinearMap.id_apply]

theorem conjPropagatorTorus_add_two_pi (U : TorusL2 ≃L[ℂ] TorusL2) (h t : ℝ) :
    conjPropagatorTorus V hV hα U h (t + 2 * Real.pi) =
      (conjPropagatorTorus V hV hα U h t).comp (conjMonodromyTorus V hV hα U h) := by
  ext f : 1
  simp only [conjPropagatorTorus, conjMonodromyTorus, schrodingerPropagatorTorus_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [schrodingerPropagatorSeq_add_two_pi, ← ContinuousLinearMap.mul_def,
    map_mul, _root_.mul_apply_eq_comp, monodromySeq_def]

theorem conjPropagatorTorus_mem_unitary (U : TorusL2 ≃ₗᵢ[ℂ] TorusL2) (h t : ℝ) :
    conjPropagatorTorus V hV hα U.toContinuousLinearEquiv h t ∈
      unitary (TorusL2 →L[ℂ] TorusL2) := by
  have heq : conjPropagatorTorus V hV hα U.toContinuousLinearEquiv h t =
      U.symm.conjStarAlgEquiv (schrodingerPropagatorTorus V hV hα h t) := by ext f : 1; rfl
  rw [heq, Unitary.mem_iff]
  have hU := Unitary.mem_iff.mp (schrodingerPropagatorTorus_mem_unitary V hV hα h t)
  exact ⟨by simpa [← map_star, ← map_mul] using congr_arg U.symm.conjStarAlgEquiv hU.1,
    by simpa [← map_star, ← map_mul] using congr_arg U.symm.conjStarAlgEquiv hU.2⟩

theorem conjMonodromyTorus_mem_unitary (U : TorusL2 ≃ₗᵢ[ℂ] TorusL2) (h : ℝ) :
    conjMonodromyTorus V hV hα U.toContinuousLinearEquiv h ∈ unitary (TorusL2 →L[ℂ] TorusL2) :=
  conjPropagatorTorus_mem_unitary V hV hα U h (2 * Real.pi)

theorem conjPropagatorSeq_mem_unitary (U : SeqL2 ≃ₗᵢ[ℂ] SeqL2) (h t : ℝ) :
    conjPropagatorSeq V hV hα U.toContinuousLinearEquiv h t ∈ unitary (SeqL2 →L[ℂ] SeqL2) := by
  have heq : conjPropagatorSeq V hV hα U.toContinuousLinearEquiv h t =
      U.symm.conjStarAlgEquiv (schrodingerPropagatorSeq V hV hα h t) := by ext x : 1; rfl
  rw [heq, Unitary.mem_iff]
  have hU := Unitary.mem_iff.mp (schrodingerPropagatorSeq_mem_unitary V hV hα h t)
  exact ⟨by simpa [← map_star, ← map_mul] using congr_arg U.symm.conjStarAlgEquiv hU.1,
    by simpa [← map_star, ← map_mul] using congr_arg U.symm.conjStarAlgEquiv hU.2⟩

theorem conjMonodromySeq_mem_unitary (U : SeqL2 ≃ₗᵢ[ℂ] SeqL2) (h : ℝ) :
    conjMonodromySeq V hV hα U.toContinuousLinearEquiv h ∈ unitary (SeqL2 →L[ℂ] SeqL2) :=
  conjPropagatorSeq_mem_unitary V hV hα U h (2 * Real.pi)

end GaugeCorollaries

end Papers.arxiv_2404_06999
