module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei A Mailybaev, "RG approach to the
   inviscid limit for shell models of turbulence", arXiv:2408.04659,
   https://arxiv.org/abs/2408.04659v2, DOI: https://doi.org/10.1088/1361-6544/adf407. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2408_04659.DyadicBasic

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Fixed-Point RG Attractor, Viscous Matching, and the RG Eigenvalue $\rho = -1/2$

This module formalizes under standard Lean axioms the fixed-point renormalization group (RG)
attractor theory, the auxiliary and viscous inviscid-limit matching analysis, and the exact
analytical derivation of the leading RG eigenvalue $\rho = -1/2$ for the Desnyansky--Novikov dyadic
shell model of turbulence from Alexei A. Mailybaev, *RG approach to the inviscid limit for shell
models of turbulence* (`arXiv:2408.04659`).

## Main declarations

* **Fixed-point RG convergence, universality, and ideal-solution / fixed-point consequences**:
  `ConvergesUniformlyOnCompactTime`, `ConvergesBoundaryContinuouslyOnCompactTime`,
  `IsRGFixedPointRelation`, `isIdealDyadicSolution_of_convergesUniformlyOnCompactTime`,
  `universality_of_basin`, `isTimeScaleInvariant_of_convergesUniformlyOnCompactTime`,
  `isRGFixedPointRelation_of_tendsto_rgIter`, `isRGFixedPointRelation_iff_rgOp_eq`,
  `isIdealDyadicSolution_of_isRGFixedPointRelation`, `DyadicRGFixedPointConjecture`,
  `DyadicRGEigenmodeAsymptotic`, `tendstoUniformlyOn_rescaled_deviation_iff`,
  `universality_of_rescaled_deviation`.
* **Auxiliary $(N, \beta)$ regularization, Kolmogorov decay rate, and viscous matching**:
  `auxDyadicShellField`, `IsAuxDyadicSolution`, `IsAuxDyadicSolution.timeScale`,
  `kolmogorovPerturbationRate`, `dyadicRGEigenvalue`,
  `kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue`,
  `tendsto_kolmogorovPerturbationRate_div_rgEigenvalue_pow`, `viscousMatchedBeta`,
  `viscousDyadicShellField_eq_auxDyadicShellField`, `hasDerivWithinAt_viscous_eq_aux`,
  `viscousCutoffSet`, `viscousCutoffShell`, `bddAbove_viscousCutoffSet`,
  `tendsto_viscousCutoffShell_atTop`, `viscousScaleSeq`, `viscousMatchedBeta_viscousScaleSeq`.
* **Exact stationary attractors of $(N, 1)$ and analytical derivation of $\rho = -1/2$**:
  `stationaryTruncatedExpOfRho`, `stationaryTruncatedExp`, `stationaryTruncatedSeq`,
  `IsTruncatedDyadicStationary`, `isTruncatedDyadicStationary_stationaryTruncatedSeq`,
  `eq_stationaryTruncatedSeq_of_isTruncatedDyadicStationary`,
  `eq_dyadicRGEigenvalue_of_stationary_ansatz`, `scaleUp_stationaryTruncatedSeq_succ`,
  `stationaryEigenmodeTruncVec`, `stationaryEigenmodeProfile`,
  `tendsto_stationaryTruncatedSeq_k41Seq`, `tendsto_rescaled_stationaryTruncatedSeq`,
  `abs_stationaryTruncatedSeq_sub_firstOrder_le`,
  `exists_abs_stationaryTruncatedSeq_sub_firstOrder_le`.

## Source correspondence

* Section 4, Eqs. (4.1)--(4.8):
  shellwise uniform convergence on compact time intervals (`ConvergesUniformlyOnCompactTime`),
  unconditional passage to the limit yielding solutions of the ideal dyadic IBVP
  (`isIdealDyadicSolution_of_convergesUniformlyOnCompactTime`), universality across the basin of
  attraction (`universality_of_basin`), RG fixed-point relation (`IsRGFixedPointRelation`,
  `isRGFixedPointRelation_of_tendsto_rgIter`), and the RG fixed-point and eigenmode asymptotic
  predicates (`DyadicRGFixedPointConjecture`, `DyadicRGEigenmodeAsymptotic`).
* Section 5, Eqs. (5.1)--(5.14):
  auxiliary regularized model (`auxDyadicShellField`, `IsAuxDyadicSolution`) and its time-scale
  invariance, Kolmogorov perturbation rate $\rho_* = 2^{-4/3} < |\rho| = 1/2$
  (`kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue`), instantaneous velocity-field and
  derivative matching between the viscous and auxiliary models (`viscousMatchedBeta`,
  `viscousDyadicShellField_eq_auxDyadicShellField`, `hasDerivWithinAt_viscous_eq_aux`), divergence
  of the viscous cutoff shell $N_t^{(\nu)} \to \infty$ as $\nu \to 0^+$
  (`bddAbove_viscousCutoffSet`, `tendsto_viscousCutoffShell_atTop`), and viscosity-sequence
  parameter cancellation (`viscousScaleSeq`, `viscousMatchedBeta_viscousScaleSeq`).
* Appendix (Section 9.3), Eqs. (9.5)--(9.9):
  unique global stationary equilibrium $\hat{u}^{(N)}$ of the $(N, 1)$ truncated dyadic model with
  unit boundary forcing, algebraic forcing of $\rho = -1/2$, exact RG spatial-rescaling recursion
  across $N \mapsto N + 1$, convergence to the Kolmogorov profile $\hat{u}^\infty = (2^{-n/3})$, and
  first-order Taylor eigenmode asymptotics with explicit $O(\rho^{2N})$ error bound.

## Formalization Notes

`ConvergesUniformlyOnCompactTime`, `ConvergesBoundaryContinuouslyOnCompactTime`,
`IsRGFixedPointRelation`, `DyadicRGFixedPointConjecture`, and `DyadicRGEigenmodeAsymptotic` are
defined on finite-energy initial sequences `HasFiniteShellEnergy a` ($\ell^2$) and $C^1$ boundary
functions `ContDiffOn ℝ 1 b (Ici 0)`. `DyadicRGFixedPointConjecture` requires `Basin.Nontrivial`,
and `DyadicRGEigenmodeAsymptotic` includes `ρ ≠ 0`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2408_04659

/-! ## Private Uniform-Convergence, Base-2 Power, and Integral-Limit Helpers -/

private lemma Icc_mem_nhdsWithin_Ici_lt {T t : ℝ} (ht : t < T) : Icc 0 T ∈ 𝓝[Ici 0] t :=
  mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht)) fun _ hs ↦ ⟨hs.1, hs.2.le⟩

private lemma continuousOn_const_mul_Ici (c : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun s ↦ c * f s) (Ici 0) :=
  continuousOn_const.mul hf

private lemma tendstoUniformlyOn_iff_abs {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {K : Set ℝ} :
    TendstoUniformlyOn F f atTop K ↔
      ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ K, |F N t - f t| < ε := by
  simp_rw [Metric.tendstoUniformlyOn_iff, dist_comm, Real.dist_eq]

private lemma tendstoUniformlyOn_refl (f : ℝ → ℝ) (K : Set ℝ) :
    TendstoUniformlyOn (fun (_ : ℕ) ↦ f) f atTop K := by
  rw [tendstoUniformlyOn_iff_abs]
  exact fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa using hε

private lemma tendstoUniformlyOn_const_mul (c : ℝ) {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {K : Set ℝ}
    (hF : TendstoUniformlyOn F f atTop K) :
    TendstoUniformlyOn (fun N t ↦ c * F N t) (fun t ↦ c * f t) atTop K := by
  rw [tendstoUniformlyOn_iff_abs] at hF ⊢
  intro ε hε
  by_cases hc : c = 0
  · subst hc; exact Eventually.of_forall fun _ _ _ ↦ by simpa using hε
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    filter_upwards [hF (ε / |c|) (div_pos hε hc_pos)] with N hN t ht
    rw [← mul_sub, abs_mul]
    exact (mul_lt_mul_of_pos_left (hN t ht) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

private lemma tendstoUniformlyOn_sub_of {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {K : Set ℝ}
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G g atTop K) :
    TendstoUniformlyOn (fun N t ↦ F N t - G N t) (fun t ↦ f t - g t) atTop K := by
  rw [tendstoUniformlyOn_iff_abs] at hF hG ⊢
  intro ε hε
  filter_upwards [hF (ε / 2) (half_pos hε), hG (ε / 2) (half_pos hε)] with N hFN hGN t ht
  calc |(F N t - G N t) - (f t - g t)|
      = |(F N t - f t) - (G N t - g t)| := by ring_nf
    _ ≤ |F N t - f t| + |G N t - g t| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hFN t ht) (hGN t ht)
    _ = ε := add_halves ε

private lemma tendstoUniformlyOn_sub_self_zero {F G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {K : Set ℝ}
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G f atTop K) :
    TendstoUniformlyOn (fun N t ↦ F N t - G N t) 0 atTop K := by
  have h := tendstoUniformlyOn_sub_of hF hG
  rw [tendstoUniformlyOn_iff_abs] at h ⊢
  intro ε hε
  filter_upwards [h ε hε] with N hN t ht
  simpa [sub_self] using hN t ht

private lemma tendstoUniformlyOn_mul_of_isCompact {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hF : TendstoUniformlyOn F f atTop K) (hG : TendstoUniformlyOn G g atTop K) :
    TendstoUniformlyOn (fun N t ↦ F N t * G N t) (fun t ↦ f t * g t) atTop K := by
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hg
  let M : ℝ := max 1 (max Mf Mg)
  have hM_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos hM_one
  have hf_le : ∀ t ∈ K, |f t| ≤ M := by
    intro t ht
    have hb : |f t| ≤ Mf := by simpa [Real.norm_eq_abs] using hMf t ht
    exact hb.trans ((le_max_left Mf Mg).trans (le_max_right 1 _))
  have hg_le : ∀ t ∈ K, |g t| ≤ M := by
    intro t ht
    have hb : |g t| ≤ Mg := by simpa [Real.norm_eq_abs] using hMg t ht
    exact hb.trans ((le_max_right Mf Mg).trans (le_max_right 1 _))
  rw [tendstoUniformlyOn_iff_abs] at hF hG ⊢
  intro ε hε
  let δ : ℝ := min 1 (ε / (3 * M))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (mul_pos (by norm_num) hM_pos))
  have hδ_bound : δ * (1 + 2 * M) ≤ ε := by
    calc δ * (1 + 2 * M) ≤ (ε / (3 * M)) * (3 * M) :=
          mul_le_mul (min_le_right _ _) (by linarith) (by positivity)
            (div_nonneg hε.le (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  filter_upwards [hF δ hδ_pos, hG δ hδ_pos] with N hFN hGN t ht
  have dF := hFN t ht
  have dG := hGN t ht
  have hdecomp : F N t * G N t - f t * g t =
      (F N t - f t) * (G N t - g t) + (F N t - f t) * g t + f t * (G N t - g t) := by ring
  rw [hdecomp]
  have htri :
      |(F N t - f t) * (G N t - g t) + (F N t - f t) * g t + f t * (G N t - g t)| ≤
        |F N t - f t| * |G N t - g t| + |F N t - f t| * |g t| + |f t| * |G N t - g t| := by
    have ht1 := abs_add_le
      ((F N t - f t) * (G N t - g t) + (F N t - f t) * g t) (f t * (G N t - g t))
    have ht2 := abs_add_le ((F N t - f t) * (G N t - g t)) ((F N t - f t) * g t)
    rw [abs_mul] at ht1
    rw [abs_mul, abs_mul] at ht2
    linarith
  have h1 : |F N t - f t| * |G N t - g t| < δ * 1 :=
    (mul_lt_mul'' dF dG (abs_nonneg _) (abs_nonneg _)).trans_le
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ_pos.le)
  have h2 : |F N t - f t| * |g t| ≤ δ * M :=
    mul_le_mul dF.le (hg_le t ht) (abs_nonneg _) hδ_pos.le
  have h3 : |f t| * |G N t - g t| ≤ M * δ :=
    mul_le_mul (hf_le t ht) dG.le (abs_nonneg _) hM_pos.le
  exact htri.trans_lt ((by linarith : _ < δ * (1 + 2 * M)).trans_le hδ_bound)

private lemma tendsto_intervalIntegral_of_tendstoUniformlyOn {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hF_cont : ∀ᶠ N in atTop, ContinuousOn (F N) (Icc 0 t))
    (hf_cont : ContinuousOn f (Icc 0 t)) (hunif : TendstoUniformlyOn F f atTop (Icc 0 t)) :
    Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, F N s) atTop (𝓝 (∫ s in (0 : ℝ)..t, f s)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (t + 1)
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  rw [tendstoUniformlyOn_iff_abs] at hunif
  filter_upwards [hF_cont, hunif δ hδ_pos] with N hcontN hN
  have huIcc : uIcc 0 t = Icc 0 t := uIcc_of_le ht
  have hintN : IntervalIntegrable (F N) volume 0 t := (huIcc.symm ▸ hcontN).intervalIntegrable
  have hintf : IntervalIntegrable f volume 0 t := (huIcc.symm ▸ hf_cont).intervalIntegrable
  rw [Real.dist_eq, ← integral_sub hintN hintf, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ uIoc 0 t, ‖F N s - f s‖ ≤ δ := fun s hs ↦ by
    simpa [Real.norm_eq_abs] using (hN s (huIcc ▸ Ioc_subset_Icc_self hs)).le
  calc ‖∫ s in (0 : ℝ)..t, (F N s - f s)‖
      ≤ δ * |t - 0| := norm_integral_le_of_norm_le_const hbound
    _ = δ * t := by rw [sub_zero, abs_of_nonneg ht]
    _ < δ * (t + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    _ = ε := div_mul_cancel₀ ε (by linarith)

private lemma two_rpow_sq (x : ℝ) : ((2 : ℝ) ^ x) ^ 2 = (2 : ℝ) ^ (2 * x) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]; congr 1; push_cast; ring

private lemma two_mul_two_rpow (x : ℝ) : 2 * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
  calc (2 : ℝ) * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ x := by rw [Real.rpow_one]
    _ = (2 : ℝ) ^ (1 + x) := by rw [← Real.rpow_add two_pos]

private lemma two_mul_two_rpow_mul (x y : ℝ) :
    2 * (2 : ℝ) ^ x * (2 : ℝ) ^ y = (2 : ℝ) ^ (1 + x + y) := by
  rw [two_mul_two_rpow, ← Real.rpow_add two_pos]

private lemma eq_of_two_rpow_eq {x y : ℝ} (h : (2 : ℝ) ^ x = (2 : ℝ) ^ y) : x = y := by
  have hlog := congr_arg Real.log h
  rw [Real.log_rpow two_pos, Real.log_rpow two_pos] at hlog
  exact mul_right_cancel₀ (Real.log_pos one_lt_two).ne' hlog

/-! ## Section 4: Fixed-Point RG Attractor, Compact-Time Convergence, and Universality -/

/-- Shellwise uniform convergence on compact time intervals `[0, T]` (`T ≥ 0`) of a sequence of
regularized flow maps `Φ_seq : ℕ → ShellFlowMap` to a limiting flow map `Φ_inf : ShellFlowMap` for
every finite-energy initial sequence `a ∈ ℓ^2` and $C^1$ boundary function `b` on `[0, ∞)`. -/
@[expose] def ConvergesUniformlyOnCompactTime (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap) :
    Prop :=
  ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
      TendstoUniformlyOn (fun N t ↦ (Φ_seq N).flow t a b k)
        (fun t ↦ Φ_inf.flow t a b k) atTop (Icc 0 T)
theorem convergesUniformlyOnCompactTime_def (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap) :
    ConvergesUniformlyOnCompactTime Φ_seq Φ_inf =
      (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
          TendstoUniformlyOn (fun N t ↦ (Φ_seq N).flow t a b k)
            (fun t ↦ Φ_inf.flow t a b k) atTop (Icc 0 T)) := rfl
@[grind =] theorem convergesUniformlyOnCompactTime_iff {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} :
    ConvergesUniformlyOnCompactTime Φ_seq Φ_inf ↔
      ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
          TendstoUniformlyOn (fun N t ↦ (Φ_seq N).flow t a b k)
            (fun t ↦ Φ_inf.flow t a b k) atTop (Icc 0 T) := Iff.rfl

/-- Reflexivity of `ConvergesUniformlyOnCompactTime` on a constant flow-map sequence. -/
theorem convergesUniformlyOnCompactTime_const (Φ : ShellFlowMap) :
    ConvergesUniformlyOnCompactTime (fun _ ↦ Φ) Φ :=
  fun {_} _ {_} _ k _ _ ↦ tendstoUniformlyOn_refl (fun t ↦ Φ.flow t _ _ k) _

/-- Pointwise convergence at any nonnegative time `t ≥ 0` extracted from
`ConvergesUniformlyOnCompactTime`. -/
theorem ConvergesUniformlyOnCompactTime.tendsto_flow {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} (hConv : ConvergesUniformlyOnCompactTime Φ_seq Φ_inf)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N ↦ (Φ_seq N).flow t a b k) atTop (𝓝 (Φ_inf.flow t a b k)) :=
  (hConv ha hb k ht).tendsto_at ⟨ht, le_rfl⟩

/-- Shift invariance of `ConvergesUniformlyOnCompactTime` under `N ↦ N + 1`. -/
theorem ConvergesUniformlyOnCompactTime.shift_one {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} (hConv : ConvergesUniformlyOnCompactTime Φ_seq Φ_inf) :
    ConvergesUniformlyOnCompactTime (fun N ↦ Φ_seq (N + 1)) Φ_inf := by
  intro a ha b hb k T hT
  rw [tendstoUniformlyOn_iff_abs]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendstoUniformlyOn_iff_abs.mp (hConv ha hb k hT)) ε hε)
  exact eventually_atTop.mpr ⟨N₀, fun N hN t ht ↦ hN₀ (N + 1) (by omega) t ht⟩

/-- Uniqueness of the limiting `ShellFlowMap` under `ConvergesUniformlyOnCompactTime`. -/
theorem eq_of_convergesUniformlyOnCompactTime {Φ_seq : ℕ → ShellFlowMap}
    {Φ₁ Φ₂ : ShellFlowMap} (h₁ : ConvergesUniformlyOnCompactTime Φ_seq Φ₁)
    (h₂ : ConvergesUniformlyOnCompactTime Φ_seq Φ₂) : Φ₁ = Φ₂ :=
  ShellFlowMap.ext_on fun {_} ht {_} ha {_} hb ↦ funext fun k ↦
    tendsto_nhds_unique (h₁.tendsto_flow ha hb k ht) (h₂.tendsto_flow ha hb k ht)

/-- **Universality across the basin of attraction**: any two regularization sequences converging to
`Φ_inf` share the identical limiting trajectories and have uniformly vanishing shellwise difference
on every compact time interval `[0, T]`. -/
theorem universality_of_basin {Φ_seq₁ Φ_seq₂ : ℕ → ShellFlowMap} {Φ_inf : ShellFlowMap}
    (h₁ : ConvergesUniformlyOnCompactTime Φ_seq₁ Φ_inf)
    (h₂ : ConvergesUniformlyOnCompactTime Φ_seq₂ Φ_inf) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (k : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn (fun N t ↦ (Φ_seq₁ N).flow t a b k - (Φ_seq₂ N).flow t a b k)
      0 atTop (Icc 0 T) :=
  tendstoUniformlyOn_sub_self_zero (h₁ ha hb k hT) (h₂ ha hb k hT)

/-- Continuity on `[0, ∞)` of every shell trajectory `t ↦ Φ_inf.flow t a b k` of the uniform limit
of a sequence of `$N$-level` regularizations. -/
theorem continuousOn_flow_of_convergesUniformlyOnCompactTime {lam : ℝ} {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} (hReg : ∀ N : ℕ, IsNLevelRegularization lam N (Φ_seq N))
    (hConv : ConvergesUniformlyOnCompactTime Φ_seq Φ_inf) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) (k : ℕ) :
    ContinuousOn (fun t ↦ Φ_inf.flow t a b k) (Ici 0) := by
  intro t ht
  let T : ℝ := t + 1
  have hT : 0 ≤ T := by linarith [mem_Ici.mp ht]
  have hev : ∀ᶠ N in atTop, ContinuousOn (fun s ↦ (Φ_seq N).flow s a b k) (Icc 0 T) :=
    eventually_atTop.mpr ⟨k + 1, fun N hN ↦
      ((isNLevelRegularization_iff.mp (hReg N)) ha hb k (by omega)).continuousOn_shell.mono
        Icc_subset_Ici_self⟩
  exact (((hConv ha hb k hT).continuousOn hev.frequently) t
    ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsWithin_Ici_lt (by linarith))

/-- **Ideal-solution theorem for RG limits**: if each `Φ_seq N` is an `$N$-level` regularization
and `Φ_seq` converges shellwise uniformly on compact time intervals to `Φ_inf`, then for every
finite-energy initial sequence `a` and $C^1$ boundary function `b` on `[0, ∞)`, the limiting
trajectory `Φ_inf.traj a b` solves the ideal dyadic initial-boundary value problem on `[0, ∞)`. -/
theorem isIdealDyadicSolution_of_convergesUniformlyOnCompactTime {lam : ℝ}
    {Φ_seq : ℕ → ShellFlowMap} {Φ_inf : ShellFlowMap}
    (hReg : ∀ N : ℕ, IsNLevelRegularization lam N (Φ_seq N))
    (hConv : ConvergesUniformlyOnCompactTime Φ_seq Φ_inf) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsIdealDyadicSolution lam a b (Φ_inf.traj a b) := by
  rw [isIdealDyadicSolution_iff]
  refine ⟨fun k ↦ by simp, fun k ↦ ?_⟩
  have hcont_inf : ∀ j : ℕ, ContinuousOn (fun s ↦ Φ_inf.flow s a b j) (Ici 0) :=
    continuousOn_flow_of_convergesUniformlyOnCompactTime hReg hConv ha hb
  have hprev_cont_inf : ContinuousOn (fun s ↦ shellPrev (b s) (Φ_inf.flow s a b) k) (Ici 0) := by
    cases k with | zero => simpa using hb.continuousOn | succ m => simpa using hcont_inf m
  let rhs_inf : ℝ → ℝ := fun s ↦ dyadicShellField lam (b s) (Φ_inf.flow s a b) k
  have hrhs_inf_cont : ContinuousOn rhs_inf (Ici 0) := by
    have h1 : ContinuousOn (fun s ↦ (shellPrev (b s) (Φ_inf.flow s a b) k) ^ 2) (Ici 0) :=
      hprev_cont_inf.pow 2
    have h2 : ContinuousOn
        (fun s ↦ lam * Φ_inf.flow s a b k * Φ_inf.flow s a b (k + 1)) (Ici 0) :=
      (continuousOn_const_mul_Ici lam (hcont_inf k)).mul (hcont_inf (k + 1))
    exact (continuousOn_const_mul_Ici (wavenumber lam k) (h1.sub h2)).congr fun s _ ↦ by
      simp only [rhs_inf, dyadicShellField_def, dyadicCoupling_def, Pi.sub_apply]
  have hint_eq : ∀ t ∈ Ici (0 : ℝ), Φ_inf.flow t a b k = a k + ∫ s in (0 : ℝ)..t, rhs_inf s := by
    intro t (ht : 0 ≤ t)
    let rhs_seq : ℕ → ℝ → ℝ := fun N s ↦ dyadicShellField lam (b s) ((Φ_seq N).flow s a b) k
    have hprev_unif : TendstoUniformlyOn
        (fun N s ↦ shellPrev (b s) ((Φ_seq N).flow s a b) k)
        (fun s ↦ shellPrev (b s) (Φ_inf.flow s a b) k) atTop (Icc 0 t) := by
      cases k with
      | zero => simpa using tendstoUniformlyOn_refl b (Icc 0 t)
      | succ m => simpa using hConv ha hb m ht
    have hsq_unif : TendstoUniformlyOn
        (fun N s ↦ (shellPrev (b s) ((Φ_seq N).flow s a b) k) ^ 2)
        (fun s ↦ (shellPrev (b s) (Φ_inf.flow s a b) k) ^ 2) atTop (Icc 0 t) := by
      simpa [sq] using tendstoUniformlyOn_mul_of_isCompact isCompact_Icc
        (hprev_cont_inf.mono Icc_subset_Ici_self) (hprev_cont_inf.mono Icc_subset_Ici_self)
        hprev_unif hprev_unif
    have hprod_unif : TendstoUniformlyOn
        (fun N s ↦ lam * (Φ_seq N).flow s a b k * (Φ_seq N).flow s a b (k + 1))
        (fun s ↦ lam * Φ_inf.flow s a b k * Φ_inf.flow s a b (k + 1)) atTop (Icc 0 t) :=
      tendstoUniformlyOn_mul_of_isCompact isCompact_Icc
        ((continuousOn_const_mul_Ici lam (hcont_inf k)).mono Icc_subset_Ici_self)
        ((hcont_inf (k + 1)).mono Icc_subset_Ici_self)
        (tendstoUniformlyOn_const_mul lam (hConv ha hb k ht)) (hConv ha hb (k + 1) ht)
    have hrhs_unif : TendstoUniformlyOn rhs_seq rhs_inf atTop (Icc 0 t) := by
      simpa only [rhs_seq, rhs_inf, dyadicShellField_def, dyadicCoupling_def] using
        tendstoUniformlyOn_const_mul (wavenumber lam k)
          (tendstoUniformlyOn_sub_of hsq_unif hprod_unif)
    have hrhs_seq_cont_Ici : ∀ N ≥ k + 2, ContinuousOn (rhs_seq N) (Ici 0) := by
      intro N hN
      have hN_shell : ∀ j < N, ContinuousOn (fun s ↦ (Φ_seq N).flow s a b j) (Ici 0) :=
        fun j hj ↦ ((isNLevelRegularization_iff.mp (hReg N)) ha hb j hj).continuousOn_shell
      have hp : ContinuousOn (fun s ↦ shellPrev (b s) ((Φ_seq N).flow s a b) k) (Ici 0) := by
        cases k with
        | zero => simpa using hb.continuousOn
        | succ m => simpa using hN_shell m (by omega)
      have h1 : ContinuousOn (fun s ↦ (shellPrev (b s) ((Φ_seq N).flow s a b) k) ^ 2) (Ici 0) :=
        hp.pow 2
      have h2 : ContinuousOn
          (fun s ↦ lam * (Φ_seq N).flow s a b k * (Φ_seq N).flow s a b (k + 1)) (Ici 0) :=
        (continuousOn_const_mul_Ici lam (hN_shell k (by omega))).mul (hN_shell (k + 1) (by omega))
      exact (continuousOn_const_mul_Ici (wavenumber lam k) (h1.sub h2)).congr fun s _ ↦ by
        simp only [rhs_seq, dyadicShellField_def, dyadicCoupling_def, Pi.sub_apply]
    have hev_cont : ∀ᶠ N in atTop, ContinuousOn (rhs_seq N) (Icc 0 t) :=
      eventually_atTop.mpr ⟨k + 2, fun N hN ↦ (hrhs_seq_cont_Ici N hN).mono Icc_subset_Ici_self⟩
    have hint_tendsto :
        Tendsto (fun N ↦ a k + ∫ s in (0 : ℝ)..t, rhs_seq N s) atTop
          (𝓝 (a k + ∫ s in (0 : ℝ)..t, rhs_inf s)) :=
      tendsto_const_nhds.add (tendsto_intervalIntegral_of_tendstoUniformlyOn ht hev_cont
        (hrhs_inf_cont.mono Icc_subset_Ici_self) hrhs_unif)
    have hev_ftc : (fun N ↦ (Φ_seq N).flow t a b k) =ᶠ[atTop]
        (fun N ↦ a k + ∫ s in (0 : ℝ)..t, rhs_seq N s) :=
      eventually_atTop.mpr ⟨k + 2, fun N hN ↦ by
        have hkN : IsIdealDyadicShellAt lam b ((Φ_seq N).traj a b) k :=
          (isNLevelRegularization_iff.mp (hReg N)) ha hb k (by omega)
        have hode : ODE.IsGlobalODESolutionIci (fun s _ ↦ rhs_seq N s) (a k)
            (fun s ↦ (Φ_seq N).flow s a b k) :=
          ⟨hkN.continuousOn_shell, by simp, fun s hs ↦ by
            simpa [rhs_seq] using (isIdealDyadicShellAt_iff.mp hkN) s hs⟩
        exact hode.eq_add_intervalIntegral (hrhs_seq_cont_Ici N hN) ht⟩
    exact tendsto_nhds_unique (hConv.tendsto_flow ha hb k ht) (hint_tendsto.congr' hev_ftc.symm)
  have hode_inf : ODE.IsGlobalODESolutionIci (fun s _ ↦ rhs_inf s) (a k)
      (fun s ↦ Φ_inf.flow s a b k) :=
    ODE.isGlobalODESolutionIci_of_eq_add_intervalIntegral (hcont_inf k) hrhs_inf_cont hint_eq
  exact isIdealDyadicShellAt_iff.mpr fun t ht ↦ by
    simpa [rhs_inf] using hode_inf.hasDerivWithinAt ht

/-- Specialization of `isIdealDyadicSolution_of_convergesUniformlyOnCompactTime` to the RG orbit
`rgIter lam hlam hInf` starting from any infinitely renormalizable `ShellFlowMap`. -/
theorem isIdealDyadicSolution_of_tendsto_rgIter {lam : ℝ} (hlam : lam ≠ 0) {Φ₀ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ₀) {Φ_inf : ShellFlowMap}
    (hConv : ConvergesUniformlyOnCompactTime (rgIter lam hlam hInf) Φ_inf) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsIdealDyadicSolution lam a b (Φ_inf.traj a b) :=
  isIdealDyadicSolution_of_convergesUniformlyOnCompactTime
    (isNLevelRegularization_rgIter lam hlam hInf) hConv ha hb

/-- Inheritance of time-scale invariance under `ConvergesUniformlyOnCompactTime`. -/
theorem isTimeScaleInvariant_of_convergesUniformlyOnCompactTime {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} (hTS : ∀ N : ℕ, IsTimeScaleInvariant (Φ_seq N))
    (hConv : ConvergesUniformlyOnCompactTime Φ_seq Φ_inf) :
    IsTimeScaleInvariant Φ_inf := by
  rw [isTimeScaleInvariant_def]
  intro α hα t ht a ha b hb
  ext k
  have hts : 0 ≤ t / α := div_nonneg ht hα.le
  have hb_α := contDiffOn_timeScaleBoundary hα.le hb
  have hlhs := hConv.tendsto_flow ha hb k ht
  have hrhs : Tendsto (fun N ↦ (1 / α) * (Φ_seq N).flow (t / α) (α • a) (timeScaleBoundary α b) k)
      atTop (𝓝 ((1 / α) * Φ_inf.flow (t / α) (α • a) (timeScaleBoundary α b) k)) :=
    tendsto_const_nhds.mul (hConv.tendsto_flow (ha.smul α) hb_α k hts)
  have heq : (fun N ↦ (Φ_seq N).flow t a b k) =
      (fun N ↦ (1 / α) * (Φ_seq N).flow (t / α) (α • a) (timeScaleBoundary α b) k) := by
    ext N
    have hN := hTS N; rw [isTimeScaleInvariant_def] at hN
    exact congr_fun (hN hα ht ha hb) k
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

/-- Boundary-continuous shellwise uniform convergence on compact time intervals `[0, T]`, allowing
the $C^1$ boundary function `b_seq N` to converge uniformly on `[0, T]` to `b`. -/
@[expose] def ConvergesBoundaryContinuouslyOnCompactTime
    (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap) : Prop :=
  ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b_seq : ℕ → ℝ → ℝ} {b : ℝ → ℝ},
    (∀ N : ℕ, ContDiffOn ℝ 1 (b_seq N) (Ici 0)) → ContDiffOn ℝ 1 b (Ici 0) →
    ∀ {T : ℝ}, 0 ≤ T → TendstoUniformlyOn b_seq b atTop (Icc 0 T) →
    ∀ (k : ℕ), TendstoUniformlyOn (fun N t ↦ (Φ_seq N).flow t a (b_seq N) k)
      (fun t ↦ Φ_inf.flow t a b k) atTop (Icc 0 T)
theorem convergesBoundaryContinuouslyOnCompactTime_def
    (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap) :
    ConvergesBoundaryContinuouslyOnCompactTime Φ_seq Φ_inf =
      (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b_seq : ℕ → ℝ → ℝ} {b : ℝ → ℝ},
        (∀ N : ℕ, ContDiffOn ℝ 1 (b_seq N) (Ici 0)) → ContDiffOn ℝ 1 b (Ici 0) →
        ∀ {T : ℝ}, 0 ≤ T → TendstoUniformlyOn b_seq b atTop (Icc 0 T) →
        ∀ (k : ℕ), TendstoUniformlyOn (fun N t ↦ (Φ_seq N).flow t a (b_seq N) k)
          (fun t ↦ Φ_inf.flow t a b k) atTop (Icc 0 T)) := rfl

/-- `ConvergesBoundaryContinuouslyOnCompactTime` implies `ConvergesUniformlyOnCompactTime` by
taking a constant boundary sequence. -/
theorem ConvergesBoundaryContinuouslyOnCompactTime.toConvergesUniformlyOnCompactTime
    {Φ_seq : ℕ → ShellFlowMap} {Φ_inf : ShellFlowMap}
    (hBConv : ConvergesBoundaryContinuouslyOnCompactTime Φ_seq Φ_inf) :
    ConvergesUniformlyOnCompactTime Φ_seq Φ_inf :=
  fun {_} ha {_} hb k _ hT ↦ hBConv ha (fun _ ↦ hb) hb hT (tendstoUniformlyOn_refl _ (Icc 0 _)) k

/-- Concrete witness: `staticFlowMap` satisfies `ConvergesBoundaryContinuouslyOnCompactTime` as a
constant sequence. -/
theorem convergesBoundaryContinuouslyOnCompactTime_staticFlowMap :
    ConvergesBoundaryContinuouslyOnCompactTime (fun _ ↦ staticFlowMap) staticFlowMap :=
  fun {_} _ _ _ _ _ _ _ _ _ ↦ tendstoUniformlyOn_refl _ _

/-- The **RG fixed-point relation** `Φ_inf = R[Φ_inf]` in the sense that both the first-shell
functional differential equation and the spatial-reconstruction identity hold with `Φ = Φ_inf` and
`R[Φ] = Φ_inf`, without requiring global uniqueness in `IsRenormalizable`. -/
@[expose] def IsRGFixedPointRelation (lam : ℝ) (Φ_inf : ShellFlowMap) : Prop :=
  (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    IsRGShellOneSol lam Φ_inf a b (fun t ↦ Φ_inf.flow t a b 0)) ∧
  (∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
    ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    Φ_inf.flow t a b =
      prependShell (Φ_inf.flow t a b 0)
        (Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0)) lam)
theorem isRGFixedPointRelation_def (lam : ℝ) (Φ_inf : ShellFlowMap) :
    IsRGFixedPointRelation lam Φ_inf =
      ((∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        IsRGShellOneSol lam Φ_inf a b (fun t ↦ Φ_inf.flow t a b 0)) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
        ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        Φ_inf.flow t a b =
          prependShell (Φ_inf.flow t a b 0)
            (Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0)) lam)) := rfl
@[grind =] theorem isRGFixedPointRelation_iff {lam : ℝ} {Φ_inf : ShellFlowMap} :
    IsRGFixedPointRelation lam Φ_inf ↔
      (∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        IsRGShellOneSol lam Φ_inf a b (fun t ↦ Φ_inf.flow t a b 0)) ∧
      (∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
        ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        Φ_inf.flow t a b =
          prependShell (Φ_inf.flow t a b 0)
            (Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0)) lam) := Iff.rfl

/-- For a renormalizable flow map `Φ_inf`, `IsRGFixedPointRelation lam Φ_inf` is equivalent to the
exact operator fixed-point equation `rgOp lam hlam Φ_inf hRen = Φ_inf`. -/
theorem isRGFixedPointRelation_iff_rgOp_eq {lam : ℝ} (hlam : lam ≠ 0) {Φ_inf : ShellFlowMap}
    (hRen : IsRenormalizable lam Φ_inf) :
    IsRGFixedPointRelation lam Φ_inf ↔ rgOp lam hlam Φ_inf hRen = Φ_inf := by
  refine ⟨fun ⟨hsol, hrec⟩ ↦ ShellFlowMap.ext_on fun {t} ht {a} ha {b} hb ↦ ?_, fun heq ↦ ?_⟩
  · have huniq := rgShellOneSol_unique hRen ha hb (hsol ha hb)
    have hu_cd₁ := contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hRen a b)
    have hu_cd₂ := contDiffOn_one_const_mul lam (hsol ha hb).contDiffOn
    have hflow_eq :
        Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * rgShellOneSol lam Φ_inf hRen a b s) =
          Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0) :=
      Φ_inf.causal ht (ha.scaleUp lam) hu_cd₁ hu_cd₂
        fun s hs ↦ congr_arg (lam * ·) (huniq hs.1).symm
    rw [rgOp_apply hlam Φ_inf hRen ht ha hb, ← (huniq ht : Φ_inf.flow t a b 0 = _), hflow_eq,
      ← hrec ht ha hb]
  · have hu_eq : ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        EqOn (fun s ↦ Φ_inf.flow s a b 0) (rgShellOneSol lam Φ_inf hRen a b) (Ici 0) := by
      intro a ha b hb s hs
      conv_lhs => rw [← heq]
      simp [rgOp_apply hlam Φ_inf hRen hs ha hb]
    refine ⟨fun {a} ha {b} hb ↦ (rgShellOneSol_spec hRen ha hb).congr ha (hu_eq ha hb),
      fun {t} ht {a} ha {b} hb ↦ ?_⟩
    have hu_cd₁ := contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn hRen a b)
    have hu_cd₂ := contDiffOn_one_const_mul lam
      ((rgShellOneSol_spec hRen ha hb).congr ha (hu_eq ha hb)).contDiffOn
    have hflow_eq :
        Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * rgShellOneSol lam Φ_inf hRen a b s) =
          Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0) :=
      Φ_inf.causal ht (ha.scaleUp lam) hu_cd₁ hu_cd₂
        fun s hs ↦ congr_arg (lam * ·) (hu_eq ha hb hs.1).symm
    conv_lhs => rw [← heq]
    rw [rgOp_apply hlam Φ_inf hRen ht ha hb, ← (hu_eq ha hb ht : Φ_inf.flow t a b 0 = _), hflow_eq]

/-- Any `ShellFlowMap` satisfying `IsRGFixedPointRelation lam Φ_inf` (`lam ≠ 0`) generates global
solutions of the ideal dyadic initial-boundary value problem at all shells. -/
theorem isIdealDyadicSolution_of_isRGFixedPointRelation {lam : ℝ} (hlam : lam ≠ 0)
    {Φ_inf : ShellFlowMap} (hFP : IsRGFixedPointRelation lam Φ_inf) {a : ℕ → ℝ}
    (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0)) :
    IsIdealDyadicSolution lam a b (Φ_inf.traj a b) := by
  rw [isIdealDyadicSolution_iff]
  refine ⟨fun k ↦ by simp, ?_⟩
  have hshell : ∀ (k : ℕ) {a' : ℕ → ℝ}, HasFiniteShellEnergy a' →
      ∀ {b' : ℝ → ℝ}, ContDiffOn ℝ 1 b' (Ici 0) →
        IsIdealDyadicShellAt lam b' (Φ_inf.traj a' b') k := by
    intro k
    induction k with
    | zero =>
      intro a' ha' b' hb'
      rw [isIdealDyadicShellAt_iff]
      intro t ht
      have hd := (isRGShellOneSol_iff.mp (hFP.1 ha' hb')).2.2 t ht
      have h1 : Φ_inf.flow t a' b' 1 =
          Φ_inf.flow t (scaleUp lam a') (fun s ↦ lam * Φ_inf.flow s a' b' 0) 0 / lam := by
        simpa using congr_fun (hFP.2 ht ha' hb') 1
      simpa [dyadicShellField_zero, h1] using hd
    | succ m ih =>
      intro a' ha' b' hb'
      let u₁ : ℝ → ℝ := fun s ↦ Φ_inf.flow s a' b' 0
      let uTilde : ℝ → ℕ → ℝ := Φ_inf.traj (scaleUp lam a') (fun s ↦ lam * u₁ s)
      have hu₁_cd := contDiffOn_one_const_mul lam (hFP.1 ha' hb').contDiffOn
      have hprep : IsIdealDyadicShellAt lam b' (fun t ↦ prependShell (u₁ t) (uTilde t) lam)
          (m + 1) :=
        (isIdealDyadicShellAt_prependShell_succ_iff hlam).mpr (ih (ha'.scaleUp lam) hu₁_cd)
      rw [isIdealDyadicShellAt_iff] at hprep ⊢
      intro t ht
      have hd := hprep t ht
      have hpt : prependShell (u₁ t) (uTilde t) lam = Φ_inf.traj a' b' t := (hFP.2 ht ha' hb').symm
      rw [hpt] at hd
      exact hd.congr (fun s hs ↦ congr_fun (hFP.2 hs ha' hb') (m + 1))
        (congr_fun (hFP.2 ht ha' hb') (m + 1))
  exact fun k ↦ hshell k ha hb

/-- **Passage to the RG fixed-point relation**: if `rgIter lam hlam hInf` converges to `Φ_inf` in
`ConvergesBoundaryContinuouslyOnCompactTime`, then `Φ_inf` satisfies `IsRGFixedPointRelation lam
Φ_inf`. -/
theorem isRGFixedPointRelation_of_tendsto_rgIter {lam : ℝ} (hlam : lam ≠ 0) {Φ₀ : ShellFlowMap}
    (hInf : IsInfinitelyRenormalizable lam hlam Φ₀) {Φ_inf : ShellFlowMap}
    (hBConv : ConvergesBoundaryContinuouslyOnCompactTime (rgIter lam hlam hInf) Φ_inf) :
    IsRGFixedPointRelation lam Φ_inf := by
  have hConv : ConvergesUniformlyOnCompactTime (rgIter lam hlam hInf) Φ_inf :=
    hBConv.toConvergesUniformlyOnCompactTime
  have hflow0_cd : ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
      ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
      ContDiffOn ℝ 1 (fun s ↦ Φ_inf.flow s a b 0) (Ici 0) := by
    intro a ha b hb
    have hideal := isIdealDyadicSolution_of_tendsto_rgIter hlam hInf hConv ha hb
    have hcont := continuousOn_flow_of_convergesUniformlyOnCompactTime
      (isNLevelRegularization_rgIter lam hlam hInf) hConv ha hb
    have hd := (isIdealDyadicShellAt_iff.mp ((isIdealDyadicSolution_iff.mp hideal).2 0))
    refine contDiffOn_one_of_hasDerivWithinAt hd ?_
    have hrhs_cont : ContinuousOn (fun t ↦ dyadicShellField lam (b t) (Φ_inf.flow t a b) 0)
        (Ici 0) := by
      simp_rw [dyadicShellField_zero, dyadicCoupling_def]
      exact continuousOn_const.mul ((hb.continuousOn.pow 2).sub
        ((continuousOn_const_mul_Ici lam (hcont 0)).mul (hcont 1)))
    exact hrhs_cont
  have hrec : ∀ {t : ℝ}, 0 ≤ t → ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a →
      ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
      Φ_inf.flow t a b =
        prependShell (Φ_inf.flow t a b 0)
          (Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0)) lam := by
    intro t ht a ha b hb
    ext (_ | k)
    · simp
    · simp only [prependShell_succ]
      let hRen := isRenormalizable_rgIter lam hlam hInf
      let u₁_seq : ℕ → ℝ → ℝ := fun N ↦ rgShellOneSol lam (rgIter lam hlam hInf N) (hRen N) a b
      let b_seq : ℕ → ℝ → ℝ := fun N s ↦ lam * u₁_seq N s
      let b_lim : ℝ → ℝ := fun s ↦ lam * Φ_inf.flow s a b 0
      have hb_seq_cd : ∀ N : ℕ, ContDiffOn ℝ 1 (b_seq N) (Ici 0) := fun N ↦
        contDiffOn_one_const_mul lam (rgShellOneSol_contDiffOn (hRen N) a b)
      have hb_lim_cd : ContDiffOn ℝ 1 b_lim (Ici 0) :=
        contDiffOn_one_const_mul lam (hflow0_cd ha hb)
      have hu₁_unif : TendstoUniformlyOn u₁_seq (fun s ↦ Φ_inf.flow s a b 0) atTop (Icc 0 t) := by
        have hshift := hConv.shift_one ha hb 0 ht
        rw [tendstoUniformlyOn_iff_abs] at hshift ⊢
        intro ε hε
        filter_upwards [hshift ε hε] with N hN s hs
        have heq : u₁_seq N s = (rgIter lam hlam hInf (N + 1)).flow s a b 0 := by
          rw [rgIter_succ, rgOp_apply hlam _ (hRen N) hs.1 ha hb, prependShell_zero]
        rw [heq]; exact hN s hs
      have hb_unif : TendstoUniformlyOn b_seq b_lim atTop (Icc 0 t) :=
        tendstoUniformlyOn_const_mul lam hu₁_unif
      have htail_pt := ((hBConv (ha.scaleUp lam) hb_seq_cd hb_lim_cd ht hb_unif k).tendsto_at
        ⟨ht, le_rfl⟩).div_const lam
      have hConv1 : ConvergesUniformlyOnCompactTime (fun N ↦ rgIter lam hlam hInf (N + 1)) Φ_inf :=
        hConv.shift_one
      have hlhs_pt := hConv1.tendsto_flow ha hb (k + 1) ht
      have hstep_eq : (fun N ↦ (rgIter lam hlam hInf (N + 1)).flow t a b (k + 1)) =
          (fun N ↦ (rgIter lam hlam hInf N).flow t (scaleUp lam a) (b_seq N) k / lam) := by
        ext N; rw [rgIter_succ, rgOp_apply hlam _ (hRen N) ht ha hb, prependShell_succ]
      rw [hstep_eq] at hlhs_pt
      exact tendsto_nhds_unique hlhs_pt htail_pt
  refine ⟨fun {a} ha {b} hb ↦ ?_, hrec⟩
  have hideal := isIdealDyadicSolution_of_tendsto_rgIter hlam hInf hConv ha hb
  rw [isRGShellOneSol_iff]
  refine ⟨hflow0_cd ha hb, by simp, fun t ht ↦ ?_⟩
  have hd0 := (isIdealDyadicShellAt_iff.mp ((isIdealDyadicSolution_iff.mp hideal).2 0)) t ht
  have h1 : Φ_inf.flow t a b 1 =
      Φ_inf.flow t (scaleUp lam a) (fun s ↦ lam * Φ_inf.flow s a b 0) 0 / lam := by
    simpa using congr_fun (hrec ht ha hb) 1
  simpa [dyadicShellField_zero, h1] using hd0

/-- Statement of the **fixed-point RG attractor conjecture** for the dyadic shell model (`lam = 2`):
there exists a time-scale invariant `ShellFlowMap` `Φ_inf` satisfying `IsRGFixedPointRelation 2
Φ_inf` with a nontrivial basin of canonical regularizations whose RG iterates converge to `Φ_inf`
shellwise uniformly on compact time intervals. -/
@[expose] def DyadicRGFixedPointConjecture : Prop :=
  ∃ (Φ_inf : ShellFlowMap) (Basin : Set ShellFlowMap),
    IsTimeScaleInvariant Φ_inf ∧
    IsRGFixedPointRelation 2 Φ_inf ∧
    Basin.Nontrivial ∧
    ∀ Φ₀ ∈ Basin, ∃ hCan : IsCanonicalRegularization 2 two_ne_zero Φ₀,
      ConvergesUniformlyOnCompactTime
        (rgIter 2 two_ne_zero hCan.isInfinitelyRenormalizable) Φ_inf

theorem dyadicRGFixedPointConjecture_def :
    DyadicRGFixedPointConjecture =
      (∃ (Φ_inf : ShellFlowMap) (Basin : Set ShellFlowMap),
        IsTimeScaleInvariant Φ_inf ∧
        IsRGFixedPointRelation 2 Φ_inf ∧
        Basin.Nontrivial ∧
        ∀ Φ₀ ∈ Basin, ∃ hCan : IsCanonicalRegularization 2 two_ne_zero Φ₀,
          ConvergesUniformlyOnCompactTime
            (rgIter 2 two_ne_zero hCan.isInfinitelyRenormalizable) Φ_inf) := rfl

@[grind =]
theorem dyadicRGFixedPointConjecture_iff :
    DyadicRGFixedPointConjecture ↔
      ∃ (Φ_inf : ShellFlowMap) (Basin : Set ShellFlowMap),
        IsTimeScaleInvariant Φ_inf ∧
        IsRGFixedPointRelation 2 Φ_inf ∧
        Basin.Nontrivial ∧
        ∀ Φ₀ ∈ Basin, ∃ hCan : IsCanonicalRegularization 2 two_ne_zero Φ₀,
          ConvergesUniformlyOnCompactTime
            (rgIter 2 two_ne_zero hCan.isInfinitelyRenormalizable) Φ_inf := Iff.rfl

/-- Leading-eigenmode RG asymptotic relation with nonzero eigenvalue `ρ ≠ 0`:
$\Phi^{(N)}_t(a, b)_k - \Phi^\infty_t(a, b)_k = c \rho^N \Omega_t(a, b)_k + o(|\rho|^N)$
uniformly on every compact time interval `[0, T]` (`T ≥ 0`) for finite-energy `a` and $C^1$ `b`. -/
@[expose] def DyadicRGEigenmodeAsymptotic (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap)
    (ρ : ℝ) (Ω : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ)) (c : ℝ) : Prop :=
  ρ ≠ 0 ∧
  ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
    ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
      TendstoUniformlyOn
        (fun N t ↦ ((Φ_seq N).flow t a b k - Φ_inf.flow t a b k -
          c * ρ ^ N * Ω t a b k) / |ρ| ^ N)
        0 atTop (Icc 0 T)

theorem dyadicRGEigenmodeAsymptotic_def (Φ_seq : ℕ → ShellFlowMap) (Φ_inf : ShellFlowMap)
    (ρ : ℝ) (Ω : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ)) (c : ℝ) :
    DyadicRGEigenmodeAsymptotic Φ_seq Φ_inf ρ Ω c =
      (ρ ≠ 0 ∧
      ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
          TendstoUniformlyOn
            (fun N t ↦ ((Φ_seq N).flow t a b k - Φ_inf.flow t a b k -
              c * ρ ^ N * Ω t a b k) / |ρ| ^ N)
            0 atTop (Icc 0 T)) := rfl

/-- When `c ≠ 0` and `ρ ≠ 0`, `DyadicRGEigenmodeAsymptotic Φ_seq Φ_inf ρ Ω c` is equivalent to
uniform convergence on compact intervals of the normalized deviations
`((Φ_seq N).flow t a b k - Φ_inf.flow t a b k) / (c * ρ ^ N)` to the eigenmode `Ω t a b k`. -/
theorem tendstoUniformlyOn_rescaled_deviation_iff {Φ_seq : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} {ρ c : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0)
    {Ω : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ)} :
    DyadicRGEigenmodeAsymptotic Φ_seq Φ_inf ρ Ω c ↔
      ∀ {a : ℕ → ℝ}, HasFiniteShellEnergy a → ∀ {b : ℝ → ℝ}, ContDiffOn ℝ 1 b (Ici 0) →
        ∀ (k : ℕ) {T : ℝ}, 0 ≤ T →
          TendstoUniformlyOn
            (fun N t ↦ ((Φ_seq N).flow t a b k - Φ_inf.flow t a b k) / (c * ρ ^ N))
            (fun t ↦ Ω t a b k) atTop (Icc 0 T) := by
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hnorm_ident : ∀ (N : ℕ) (x y z : ℝ),
      |(x - y) / (c * ρ ^ N) - z| = |c|⁻¹ * |(x - y - c * ρ ^ N * z) / |ρ| ^ N| := fun N x y z ↦ by
    have hcρN : c * ρ ^ N ≠ 0 := mul_ne_zero hc (pow_ne_zero N hρ)
    rw [show (x - y) / (c * ρ ^ N) - z = (x - y - c * ρ ^ N * z) / (c * ρ ^ N) by
      field_simp [hcρN], abs_div, abs_div, abs_mul, abs_pow,
      abs_of_pos (pow_pos (abs_pos.mpr hρ) N), div_mul_eq_div_div_swap, div_eq_inv_mul]
  refine ⟨fun hAsymp a ha b hb k T hT ↦ ?_, fun hResc ↦ ⟨hρ, fun {a} ha {b} hb k {T} hT ↦ ?_⟩⟩
  · have h := tendstoUniformlyOn_iff_abs.mp (hAsymp.2 ha hb k hT)
    rw [tendstoUniformlyOn_iff_abs]; intro ε hε
    filter_upwards [h (|c| * ε) (mul_pos hc_abs hε)] with N hN t ht
    rw [hnorm_ident, abs_div, abs_of_pos (pow_pos (abs_pos.mpr hρ) N)]
    have hNt := hN t ht
    rw [Pi.zero_apply, sub_zero, abs_div, abs_of_pos (pow_pos (abs_pos.mpr hρ) N)] at hNt
    exact (inv_mul_lt_iff₀ hc_abs).mpr hNt
  · have h := tendstoUniformlyOn_iff_abs.mp (hResc ha hb k hT)
    rw [tendstoUniformlyOn_iff_abs]; intro ε hε
    filter_upwards [h (ε / |c|) (div_pos hε hc_abs)] with N hN t ht
    have hNt := hN t ht
    rw [hnorm_ident] at hNt; rw [Pi.zero_apply, sub_zero]
    have hlt := (inv_mul_lt_iff₀ hc_abs).mp hNt
    rwa [mul_div_cancel₀ ε hc_abs.ne'] at hlt

/-- **Universality of rescaled deviations**: for any two regularization sequences `Φ_seq₁` and
`Φ_seq₂` satisfying `DyadicRGEigenmodeAsymptotic` with prefactors `c₁ ≠ 0` and `c₂ ≠ 0` (`ρ ≠ 0`),
the difference of their rescaled deviations converges uniformly to `0` on every `[0, T]`. -/
theorem universality_of_rescaled_deviation {Φ_seq₁ Φ_seq₂ : ℕ → ShellFlowMap}
    {Φ_inf : ShellFlowMap} {ρ c₁ c₂ : ℝ} (hρ : ρ ≠ 0) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    {Ω : ℝ → (ℕ → ℝ) → (ℝ → ℝ) → (ℕ → ℝ)}
    (h₁ : DyadicRGEigenmodeAsymptotic Φ_seq₁ Φ_inf ρ Ω c₁)
    (h₂ : DyadicRGEigenmodeAsymptotic Φ_seq₂ Φ_inf ρ Ω c₂)
    {a : ℕ → ℝ} (ha : HasFiniteShellEnergy a) {b : ℝ → ℝ} (hb : ContDiffOn ℝ 1 b (Ici 0))
    (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    TendstoUniformlyOn
      (fun N t ↦ ((Φ_seq₁ N).flow t a b k - Φ_inf.flow t a b k) / (c₁ * ρ ^ N) -
        ((Φ_seq₂ N).flow t a b k - Φ_inf.flow t a b k) / (c₂ * ρ ^ N))
      0 atTop (Icc 0 T) :=
  tendstoUniformlyOn_sub_self_zero
    ((tendstoUniformlyOn_rescaled_deviation_iff hρ hc₁).mp h₁ ha hb k hT)
    ((tendstoUniformlyOn_rescaled_deviation_iff hρ hc₂).mp h₂ ha hb k hT)

/-! ## Section 5: Auxiliary Regularized Model $(N, \beta)$ and Viscous Matching -/

/-- Auxiliary regularized dyadic right-hand side
$k_{k+1} f_{k+1} - \beta \frac{|u_{N+1}|}{k_{N+1}} k_{k+1}^2 u_{k+1}$ at `0`-indexed shell `k` with
reference shell `N`, parameter `β`, and boundary value `b₀`. -/
@[expose] noncomputable def auxDyadicShellField (lam β : ℝ) (N : ℕ) (b₀ : ℝ) (u : ℕ → ℝ)
    (k : ℕ) : ℝ :=
  dyadicShellField lam b₀ u k - β * (|u N| / wavenumber lam N) * (wavenumber lam k) ^ 2 * u k
theorem auxDyadicShellField_def (lam β : ℝ) (N : ℕ) (b₀ : ℝ) (u : ℕ → ℝ) (k : ℕ) :
    auxDyadicShellField lam β N b₀ u k =
      dyadicShellField lam b₀ u k -
        β * (|u N| / wavenumber lam N) * (wavenumber lam k) ^ 2 * u k := rfl
@[simp, grind =] theorem auxDyadicShellField_zero_beta (lam : ℝ) (N : ℕ) (b₀ : ℝ) (u : ℕ → ℝ)
    (k : ℕ) : auxDyadicShellField lam 0 N b₀ u k = dyadicShellField lam b₀ u k := by
  simp [auxDyadicShellField]

/-- Quadratic homogeneity of `auxDyadicShellField` under amplitude rescaling by `α ≥ 0` at **fixed**
parameter `β`. -/
theorem auxDyadicShellField_smul {α : ℝ} (hα : 0 ≤ α) (lam β : ℝ) (N : ℕ) (b₀ : ℝ)
    (u : ℕ → ℝ) (k : ℕ) :
    auxDyadicShellField lam β N (α * b₀) (α • u) k =
      α ^ 2 * auxDyadicShellField lam β N b₀ u k := by
  simp only [auxDyadicShellField, dyadicShellField_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg hα]
  ring

/-- Predicate that `u : ℝ → ℕ → ℝ` solves the auxiliary regularized dyadic IBVP `(N, β)` on
`[0, ∞)` with initial sequence `a` and boundary function `b`. -/
@[expose] def IsAuxDyadicSolution (lam β : ℝ) (N : ℕ) (a : ℕ → ℝ) (b : ℝ → ℝ)
    (u : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, u 0 k = a k) ∧
    ∀ k, ∀ t ∈ Ici 0,
      HasDerivWithinAt (fun s ↦ u s k) (auxDyadicShellField lam β N (b t) (u t) k) (Ici 0) t
theorem isAuxDyadicSolution_def (lam β : ℝ) (N : ℕ) (a : ℕ → ℝ) (b : ℝ → ℝ) (u : ℝ → ℕ → ℝ) :
    IsAuxDyadicSolution lam β N a b u =
      ((∀ k, u 0 k = a k) ∧
        ∀ k, ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ u s k) (auxDyadicShellField lam β N (b t) (u t) k)
            (Ici 0) t) := rfl
@[grind =] theorem isAuxDyadicSolution_iff {lam β : ℝ} {N : ℕ} {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} :
    IsAuxDyadicSolution lam β N a b u ↔
      (∀ k, u 0 k = a k) ∧
        ∀ k, ∀ t ∈ Ici 0,
          HasDerivWithinAt (fun s ↦ u s k) (auxDyadicShellField lam β N (b t) (u t) k)
            (Ici 0) t := Iff.rfl
@[simp] theorem isAuxDyadicSolution_zero_beta_iff {lam : ℝ} {N : ℕ} {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} :
    IsAuxDyadicSolution lam 0 N a b u ↔ IsIdealDyadicSolution lam a b u := by
  simp [IsAuxDyadicSolution, isIdealDyadicSolution_iff, isIdealDyadicShellAt_iff]

/-- **Time-scale invariance of the auxiliary regularized model**: for `α > 0`, `timeScaleTraj α u`
solves the auxiliary `(N, β)` IBVP with the **unrescaled** parameter `β` (in sharp contrast to the
viscous model, which requires rescaling viscosity `ν ↦ α * ν`). -/
theorem IsAuxDyadicSolution.timeScale {lam β α : ℝ} (hα : 0 < α) {N : ℕ} {a : ℕ → ℝ}
    {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} (hu : IsAuxDyadicSolution lam β N a b u) :
    IsAuxDyadicSolution lam β N (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) := by
  refine ⟨fun k ↦ by simp [hu.1 k], fun k t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s ↦ α * s) (Ici 0) (Ici 0) := fun s hs ↦ mul_nonneg hα.le hs
  have hinner : HasDerivWithinAt (fun s ↦ α * s) α (Ici 0) t := by
    simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul α
  have hcomp : HasDerivWithinAt (fun s ↦ u (α * s) k)
      (α * auxDyadicShellField lam β N (b (α * t)) (u (α * t)) k) (Ici 0) t := by
    simpa [Function.comp_def, smul_eq_mul] using
      (hu.2 k (α * t) (mul_nonneg hα.le ht)).scomp t hinner hmaps
  have hd : HasDerivWithinAt (fun s ↦ α * u (α * s) k)
      (α ^ 2 * auxDyadicShellField lam β N (b (α * t)) (u (α * t)) k) (Ici 0) t := by
    convert hcomp.const_mul α using 1; ring
  rwa [← auxDyadicShellField_smul hα.le lam β N (b (α * t)) (u (α * t)) k] at hd

/-- Exact equivalence of `IsAuxDyadicSolution` under time rescaling by `α > 0`. -/
theorem isAuxDyadicSolution_timeScale_iff {lam β α : ℝ} (hα : 0 < α) {N : ℕ} {a : ℕ → ℝ}
    {b : ℝ → ℝ} {u : ℝ → ℕ → ℝ} :
    IsAuxDyadicSolution lam β N (α • a) (timeScaleBoundary α b) (timeScaleTraj α u) ↔
      IsAuxDyadicSolution lam β N a b u := by
  refine ⟨fun h ↦ ?_, IsAuxDyadicSolution.timeScale hα⟩
  have hinv := h.timeScale (inv_pos.mpr hα)
  have ha : α⁻¹ • (α • a) = a := by rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hb : timeScaleBoundary α⁻¹ (timeScaleBoundary α b) = b := by
    rw [timeScaleBoundary_mul, inv_mul_cancel₀ hα.ne', timeScaleBoundary_one]
  have hu : timeScaleTraj α⁻¹ (timeScaleTraj α u) = u := by
    ext t j; simp [inv_mul_cancel_left₀ hα.ne', mul_inv_cancel_left₀ hα.ne']
  rwa [ha, hb, hu] at hinv

/-- Kolmogorov perturbation decay rate $\rho_* = 2^{-4/3}$ governing the large-$N$ decay of the
first-shell damping term in the auxiliary regularized model. -/
@[expose] noncomputable def kolmogorovPerturbationRate : ℝ := (2 : ℝ) ^ (-(4 / 3 : ℝ))
theorem kolmogorovPerturbationRate_def : kolmogorovPerturbationRate = (2 : ℝ) ^ (-(4 / 3 : ℝ)) :=
  rfl
theorem kolmogorovPerturbationRate_pos : 0 < kolmogorovPerturbationRate :=
  Real.rpow_pos_of_pos two_pos _

/-- Leading RG eigenvalue $\rho = -1/2$ of the dyadic shell model. -/
@[expose] noncomputable def dyadicRGEigenvalue : ℝ := -(1 / 2 : ℝ)
theorem dyadicRGEigenvalue_def : dyadicRGEigenvalue = -(1 / 2 : ℝ) := rfl
@[simp] theorem dyadicRGEigenvalue_ne_zero : dyadicRGEigenvalue ≠ 0 := by
  norm_num [dyadicRGEigenvalue]
@[simp, grind =] theorem abs_dyadicRGEigenvalue : |dyadicRGEigenvalue| = 1 / 2 := by
  norm_num [dyadicRGEigenvalue]
theorem abs_dyadicRGEigenvalue_lt_one : |dyadicRGEigenvalue| < 1 := by
  rw [abs_dyadicRGEigenvalue]; norm_num

/-- Exact first-shell perturbation identity under a Kolmogorov shell amplitude
$u_{N+1} = \gamma k_{N+1}^{-1/3}$: the first-shell auxiliary damping term equals
$4 \beta |\gamma| u_1 \rho_*^{N+1}$. -/
theorem auxFirstShellDamping_of_kolmogorov {β γ : ℝ} {N : ℕ} {u : ℕ → ℝ}
    (huN : u N = γ * (dyadicWavenumber N) ^ (-(1 / 3 : ℝ))) :
    β * (|u N| / dyadicWavenumber N) * (dyadicWavenumber 0) ^ 2 * u 0 =
      4 * β * |γ| * u 0 * kolmogorovPerturbationRate ^ (N + 1) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hkN_eq : dyadicWavenumber N = (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ) := by
    rw [dyadicWavenumber_eq, Real.rpow_natCast]
  have hratio : |u N| / dyadicWavenumber N = |γ| * kolmogorovPerturbationRate ^ (N + 1) := by
    rw [huN, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (dyadicWavenumber_pos N) _),
      mul_div_assoc, hkN_eq]
    congr 1
    calc ((2 : ℝ) ^ ((N + 1 : ℕ) : ℝ)) ^ (-(1 / 3 : ℝ)) / (2 : ℝ) ^ ((N + 1 : ℕ) : ℝ)
        = (2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) * (-(1 / 3 : ℝ))) *
            (2 : ℝ) ^ (-((N + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul h2.le, div_eq_mul_inv, ← Real.rpow_neg h2.le]
      _ = (2 : ℝ) ^ (-(4 / 3 : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_add h2]; congr 1; ring
      _ = kolmogorovPerturbationRate ^ (N + 1) := by
          rw [kolmogorovPerturbationRate, ← Real.rpow_natCast _ (N + 1), ← Real.rpow_mul h2.le]
  rw [hratio, dyadicWavenumber_zero]; ring

/-- Numerical upper bound $\rho_* = 2^{-4/3} < 2/5$. -/
theorem kolmogorovPerturbationRate_lt_two_fifths : kolmogorovPerturbationRate < 2 / 5 := by
  have hcube : kolmogorovPerturbationRate ^ 3 = 1 / 16 := by
    rw [kolmogorovPerturbationRate, ← Real.rpow_natCast _ 3, ← Real.rpow_mul two_pos.le]; norm_num
  by_contra hge; push Not at hge
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 / 5) hge 3
  rw [hcube] at hpow; norm_num at hpow

/-- **Key RG perturbation inequality**: $\rho_* = 2^{-4/3} < |\rho| = 1/2$, ensuring that the
large-$N$ first-shell regularization error in the auxiliary model decays strictly faster than the
leading RG eigenmode correction $\rho^N$. -/
theorem kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue :
    kolmogorovPerturbationRate < |dyadicRGEigenvalue| := by
  rw [kolmogorovPerturbationRate, abs_dyadicRGEigenvalue]
  have hinv : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num [Real.rpow_neg_one]
  rw [hinv]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)

/-- Vanishing of the first-shell Kolmogorov perturbation term as $N \to \infty$. -/
theorem tendsto_auxFirstShellDamping_zero (β γ u₁ : ℝ) :
    Tendsto (fun N : ℕ ↦ 4 * β * |γ| * u₁ * kolmogorovPerturbationRate ^ (N + 1))
      atTop (𝓝 0) := by
  have hlt1 :=
    kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue.trans abs_dyadicRGEigenvalue_lt_one
  have hpow : Tendsto (fun N : ℕ ↦ kolmogorovPerturbationRate ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one kolmogorovPerturbationRate_pos.le hlt1).comp
      (tendsto_add_atTop_nat 1)
  simpa using tendsto_const_nhds.mul hpow

/-- Asymptotic negligibility $\rho_*^N / |\rho|^N \to 0$ as $N \to \infty$. -/
theorem tendsto_kolmogorovPerturbationRate_div_rgEigenvalue_pow :
    Tendsto (fun N : ℕ ↦ kolmogorovPerturbationRate ^ N / |dyadicRGEigenvalue| ^ N)
      atTop (𝓝 0) := by
  have hpos : 0 < |dyadicRGEigenvalue| := by rw [abs_dyadicRGEigenvalue]; norm_num
  have hlt : kolmogorovPerturbationRate / |dyadicRGEigenvalue| < 1 :=
    (div_lt_one hpos).mpr kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg kolmogorovPerturbationRate_pos.le hpos.le) hlt).congr fun N ↦ by rw [div_pow]

/-- Instantaneously matched auxiliary parameter $\beta = \nu k_{N+1} / |u_{N+1}|$ aligning the
auxiliary `(N, β)` damping term with linear viscosity `ν`. -/
@[expose] noncomputable def viscousMatchedBeta (lam ν : ℝ) (N : ℕ) (u : ℕ → ℝ) : ℝ :=
  ν * wavenumber lam N / |u N|
theorem viscousMatchedBeta_def (lam ν : ℝ) (N : ℕ) (u : ℕ → ℝ) :
    viscousMatchedBeta lam ν N u = ν * wavenumber lam N / |u N| := rfl

/-- **Exact instantaneous vector-field matching**: whenever `lam ≠ 0` and `u N ≠ 0`, the viscous
dyadic shell vector field with viscosity `ν` coincides at **every** shell `k : ℕ` with the auxiliary
shell vector field at `β = viscousMatchedBeta lam ν N u`. -/
theorem viscousDyadicShellField_eq_auxDyadicShellField {lam : ℝ} (hlam : lam ≠ 0) (ν : ℝ)
    (N : ℕ) (b₀ : ℝ) {u : ℕ → ℝ} (huN : u N ≠ 0) (k : ℕ) :
    viscousDyadicShellField lam ν b₀ u k =
      auxDyadicShellField lam (viscousMatchedBeta lam ν N u) N b₀ u k := by
  have habs : |u N| ≠ 0 := abs_ne_zero.mpr huN
  have hwn : wavenumber lam N ≠ 0 := wavenumber_ne_zero hlam N
  rw [viscousDyadicShellField_def, auxDyadicShellField_def, viscousMatchedBeta_def]
  have hcancel : ν * wavenumber lam N / |u N| * (|u N| / wavenumber lam N) = ν := by
    field_simp [habs, hwn]
  rw [hcancel]

/-- **Instantaneous time-derivative matching along viscous solutions**: at any time `t ≥ 0` where a
viscous solution `u` has `u t N ≠ 0`, the right-hand time derivative of `u` at every shell `k`
coincides with the auxiliary `(N, β)` right-hand side for `β = viscousMatchedBeta lam ν N (u t)`. -/
theorem hasDerivWithinAt_viscous_eq_aux {lam ν : ℝ} (hlam : lam ≠ 0) {a : ℕ → ℝ} {b : ℝ → ℝ}
    {u : ℝ → ℕ → ℝ} (hu : IsViscousDyadicSolution lam ν a b u) {t : ℝ} (ht : t ∈ Ici 0)
    {N : ℕ} (huN : u t N ≠ 0) (k : ℕ) :
    HasDerivWithinAt (fun s ↦ u s k)
      (auxDyadicShellField lam (viscousMatchedBeta lam ν N (u t)) N (b t) (u t) k) (Ici 0) t := by
  rw [← viscousDyadicShellField_eq_auxDyadicShellField hlam ν N (b t) huN k]
  exact (isViscousDyadicSolution_iff.mp hu).2 k t ht

/-- Concrete all-shells-nonzero stationary witness for `IsAuxDyadicSolution`: for any `ν > 0` and
any reference shell `N : ℕ`, `viscousStationarySeq ν` solves `IsAuxDyadicSolution 2 (15 / 4) N`
with constant boundary `-(4 / 15) * ν`. -/
theorem isAuxDyadicSolution_viscousStationarySeq {ν : ℝ} (hν : 0 < ν) (N : ℕ) :
    IsAuxDyadicSolution 2 (15 / 4) N (viscousStationarySeq ν) (fun _ ↦ -(4 / 15 : ℝ) * ν)
      (fun _ ↦ viscousStationarySeq ν) := by
  have hvisc := isViscousDyadicSolution_viscousStationarySeq ν
  have huN : viscousStationarySeq ν N ≠ 0 := by
    rw [viscousStationarySeq_def]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hν.ne') (pow_ne_zero (N + 1) two_ne_zero)
  have hbeta : viscousMatchedBeta 2 ν N (viscousStationarySeq ν) = 15 / 4 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := pow_pos two_pos (N + 1)
    have habs : |viscousStationarySeq ν N| = (4 / 15 : ℝ) * ν * (2 : ℝ) ^ (N + 1) := by
      rw [viscousStationarySeq_def, abs_mul, abs_mul, abs_of_pos hν, abs_of_pos hpow_pos]; norm_num
    rw [viscousMatchedBeta_def, wavenumber_def, habs]
    have hν_ne := hν.ne'; have hp_ne := hpow_pos.ne'
    field_simp [hν_ne, hp_ne]
  refine ⟨fun _ ↦ rfl, fun k t ht ↦ ?_⟩
  rw [← hbeta]; exact hasDerivWithinAt_viscous_eq_aux two_ne_zero hvisc ht huN k

/-- Set of active `0`-indexed shells `N` for which the matched auxiliary parameter satisfies
`viscousMatchedBeta 2 ν N u ≤ 1`. -/
@[expose] def viscousCutoffSet (ν : ℝ) (u : ℕ → ℝ) : Set ℕ :=
  { N : ℕ | u N ≠ 0 ∧ viscousMatchedBeta 2 ν N u ≤ 1 }
theorem viscousCutoffSet_def (ν : ℝ) (u : ℕ → ℝ) :
    viscousCutoffSet ν u = { N : ℕ | u N ≠ 0 ∧ viscousMatchedBeta 2 ν N u ≤ 1 } := rfl
@[simp, grind =] theorem mem_viscousCutoffSet_iff {ν : ℝ} {u : ℕ → ℝ} {N : ℕ} :
    N ∈ viscousCutoffSet ν u ↔ u N ≠ 0 ∧ viscousMatchedBeta 2 ν N u ≤ 1 := Iff.rfl

/-- Largest active shell `N_t^{(ν)}` satisfying `viscousMatchedBeta 2 ν N u ≤ 1`. -/
@[expose] noncomputable def viscousCutoffShell (ν : ℝ) (u : ℕ → ℝ) : ℕ :=
  sSup (viscousCutoffSet ν u)
theorem viscousCutoffShell_def (ν : ℝ) (u : ℕ → ℝ) :
    viscousCutoffShell ν u = sSup (viscousCutoffSet ν u) := rfl

/-- For every finite-energy shell state `u` and strictly positive viscosity `ν > 0`, the admissible
cutoff set `viscousCutoffSet ν u` is bounded above. -/
theorem bddAbove_viscousCutoffSet {ν : ℝ} (hν : 0 < ν) {u : ℕ → ℝ} (hu : HasFiniteShellEnergy u) :
    BddAbove (viscousCutoffSet ν u) := by
  refine ⟨⌊Real.sqrt (shellEnergy u) / ν⌋₊, fun N hN ↦ ?_⟩
  obtain ⟨huN, hle⟩ := mem_viscousCutoffSet_iff.mp hN
  rw [viscousMatchedBeta_def, div_le_one (abs_pos.mpr huN)] at hle
  have hu_le_sqrt : |u N| ≤ Real.sqrt (shellEnergy u) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (sq_le_shellEnergy hu N)
  have hN_real : (N : ℝ) ≤ wavenumber 2 N := by
    rw [wavenumber_def]
    exact_mod_cast (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ N))
  refine Nat.le_floor ((le_div_iff₀ hν).mpr ?_)
  calc (N : ℝ) * ν = ν * (N : ℝ) := mul_comm _ _
    _ ≤ ν * wavenumber 2 N := mul_le_mul_of_nonneg_left hN_real hν.le
    _ ≤ Real.sqrt (shellEnergy u) := hle.trans hu_le_sqrt

/-- When `viscousCutoffSet ν u` is nonempty (`ν > 0`, finite energy `u`), `viscousCutoffShell ν u`
attains the maximum shell index satisfying `u N ≠ 0` and `viscousMatchedBeta 2 ν N u ≤ 1`. -/
theorem viscousCutoffShell_mem {ν : ℝ} (hν : 0 < ν) {u : ℕ → ℝ} (hu : HasFiniteShellEnergy u)
    (hne : (viscousCutoffSet ν u).Nonempty) :
    viscousCutoffShell ν u ∈ viscousCutoffSet ν u ∧
      ∀ M ∈ viscousCutoffSet ν u, M ≤ viscousCutoffShell ν u :=
  ⟨Nat.sSup_mem hne (bddAbove_viscousCutoffSet hν hu),
    fun _ hM ↦ le_csSup (bddAbove_viscousCutoffSet hν hu) hM⟩

/-- **Inviscid divergence of the viscous cutoff shell ($N^{(\nu)} \to \infty$ as $\nu \to 0^+$)**:
for any finite-energy state `u` with infinitely many nonzero shells, `viscousCutoffShell ν u` tends
to `∞` as `ν → 0^+`. -/
theorem tendsto_viscousCutoffShell_atTop {u : ℕ → ℝ} (hu : HasFiniteShellEnergy u)
    (hactive : ∀ M : ℕ, ∃ N ≥ M, u N ≠ 0) :
    Tendsto (fun ν ↦ viscousCutoffShell ν u) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hNM, huN⟩ := hactive M
  let ν₀ : ℝ := |u N| / wavenumber 2 N
  have hν₀_pos : 0 < ν₀ := div_pos (abs_pos.mpr huN) (wavenumber_pos two_pos N)
  filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hν₀_pos)] with ν hν
  have hN_in : N ∈ viscousCutoffSet ν u := by
    rw [mem_viscousCutoffSet_iff, viscousMatchedBeta_def, div_le_one (abs_pos.mpr huN)]
    exact ⟨huN, (le_div_iff₀ (wavenumber_pos two_pos N)).mp hν.2.le⟩
  exact hNM.trans (le_csSup (bddAbove_viscousCutoffSet hν.1 hu) hN_in)

/-- Concrete instance of `tendsto_viscousCutoffShell_atTop` on the Kolmogorov profile `k41Seq`. -/
theorem tendsto_viscousCutoffShell_k41Seq :
    Tendsto (fun ν ↦ viscousCutoffShell ν k41Seq) (𝓝[>] 0) atTop :=
  tendsto_viscousCutoffShell_atTop hasFiniteShellEnergy_k41Seq
    fun M ↦ ⟨M, le_rfl, by rw [k41Seq_def]; exact (Real.rpow_pos_of_pos two_pos _).ne'⟩

/-- Vanishing viscosity sequence $\nu_N = k_{N+1}^{-4/3} = 2^{-4(N+1)/3}$ (`0`-indexed `N`). -/
@[expose] noncomputable def viscousScaleSeq (N : ℕ) : ℝ := (dyadicWavenumber N) ^ (-(4 / 3 : ℝ))
theorem viscousScaleSeq_def (N : ℕ) : viscousScaleSeq N = (dyadicWavenumber N) ^ (-(4 / 3 : ℝ)) :=
  rfl
theorem viscousScaleSeq_eq_pow (N : ℕ) :
    viscousScaleSeq N = kolmogorovPerturbationRate ^ (N + 1) := by
  rw [viscousScaleSeq, dyadicWavenumber_eq, ← Real.rpow_natCast (2 : ℝ) (N + 1),
    ← Real.rpow_mul two_pos.le, kolmogorovPerturbationRate, ← Real.rpow_natCast _ (N + 1),
    ← Real.rpow_mul two_pos.le]
  congr 1; ring
theorem tendsto_viscousScaleSeq_zero : Tendsto viscousScaleSeq atTop (𝓝 0) := by
  have hlt1 := kolmogorovPerturbationRate_lt_abs_dyadicRGEigenvalue.trans
    abs_dyadicRGEigenvalue_lt_one
  exact ((tendsto_pow_atTop_nhds_zero_of_lt_one kolmogorovPerturbationRate_pos.le hlt1).comp
    (tendsto_add_atTop_nat 1)).congr fun N ↦ (viscousScaleSeq_eq_pow N).symm

/-- **Exact viscosity-sequence cancellation**: along $\nu_N = k_{N+1}^{-4/3}$ and a Kolmogorov
shell amplitude $u_{N+1} = \gamma k_{N+1}^{-1/3}$ with $\gamma \ne 0$, the matched auxiliary
parameter equals $1 / |\gamma|$ (and $1 / \gamma$ for $\gamma > 0$), completely independent of $N$.
-/
theorem viscousMatchedBeta_viscousScaleSeq {γ : ℝ} (hγ : γ ≠ 0) {N : ℕ} {u : ℕ → ℝ}
    (huN : u N = γ * (dyadicWavenumber N) ^ (-(1 / 3 : ℝ))) :
    viscousMatchedBeta 2 (viscousScaleSeq N) N u = 1 / |γ| := by
  have hk : 0 < dyadicWavenumber N := dyadicWavenumber_pos N
  rw [viscousMatchedBeta_def, ← dyadicWavenumber_def, viscousScaleSeq_def, huN, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hk _)]
  have hnum : (dyadicWavenumber N) ^ (-(4 / 3 : ℝ)) * dyadicWavenumber N =
      (dyadicWavenumber N) ^ (-(1 / 3 : ℝ)) := by
    calc (dyadicWavenumber N) ^ (-(4 / 3 : ℝ)) * dyadicWavenumber N
        = (dyadicWavenumber N) ^ (-(4 / 3 : ℝ)) * (dyadicWavenumber N) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
      _ = (dyadicWavenumber N) ^ (-(1 / 3 : ℝ)) := by rw [← Real.rpow_add hk]; norm_num
  rw [hnum]
  have hp_ne : (dyadicWavenumber N) ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hk _).ne'
  have hγ_abs : |γ| ≠ 0 := abs_ne_zero.mpr hγ
  field_simp [hp_ne, hγ_abs]

/-! ## Appendix (Section 9.3): Analytical Derivation of the RG Eigenvalue $\rho = -1/2$ -/

/-- General `ρ`-parameterized stationary exponent
$-\frac{n}{3} - \frac{1}{9} \rho^N \big((-1)^n 2^n - 1\big)$ at `1`-based shell $n \ge 0$. -/
@[expose] noncomputable def stationaryTruncatedExpOfRho (ρ : ℝ) (N n : ℕ) : ℝ :=
  -(n : ℝ) / 3 - (1 / 9 : ℝ) * ρ ^ N * ((-1 : ℝ) ^ n * (2 : ℝ) ^ n - 1)
theorem stationaryTruncatedExpOfRho_def (ρ : ℝ) (N n : ℕ) :
    stationaryTruncatedExpOfRho ρ N n =
      -(n : ℝ) / 3 - (1 / 9 : ℝ) * ρ ^ N * ((-1 : ℝ) ^ n * (2 : ℝ) ^ n - 1) := rfl
@[simp, grind =] theorem stationaryTruncatedExpOfRho_zero (ρ : ℝ) (N : ℕ) :
    stationaryTruncatedExpOfRho ρ N 0 = 0 := by simp [stationaryTruncatedExpOfRho]

/-- Exact interior linear recurrence $2 e_k = 1 + e_{k+1} + e_{k+2}$ satisfied by
`stationaryTruncatedExpOfRho ρ N` for **every** real parameter `ρ : ℝ`. -/
theorem two_mul_stationaryTruncatedExpOfRho (ρ : ℝ) (N k : ℕ) :
    2 * stationaryTruncatedExpOfRho ρ N k =
      1 + stationaryTruncatedExpOfRho ρ N (k + 1) +
        stationaryTruncatedExpOfRho ρ N (k + 2) := by
  simp only [stationaryTruncatedExpOfRho, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Exact dissipative boundary defect at shell $n = N + 1$:
$e_N - e_{N+1} = \frac{1}{3} \big(1 - (-2 \rho)^N\big)$, vanishing for $N \ge 1$ iff $\rho = -1/2$.
-/
theorem stationaryTruncatedExpOfRho_boundary_diff (ρ : ℝ) (N : ℕ) :
    stationaryTruncatedExpOfRho ρ N N - stationaryTruncatedExpOfRho ρ N (N + 1) =
      (1 / 3 : ℝ) * (1 - (-2 * ρ) ^ N) := by
  have hpow : ρ ^ N * ((-1 : ℝ) ^ N * (2 : ℝ) ^ N) = (-2 * ρ) ^ N := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  calc stationaryTruncatedExpOfRho ρ N N - stationaryTruncatedExpOfRho ρ N (N + 1)
      = (1 / 3 : ℝ) * (1 - ρ ^ N * ((-1 : ℝ) ^ N * (2 : ℝ) ^ N)) := by
        simp only [stationaryTruncatedExpOfRho, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    _ = (1 / 3 : ℝ) * (1 - (-2 * ρ) ^ N) := by rw [hpow]

/-- Stationary exponent $-\frac{n}{3} - \frac{1}{9} (-1/2)^N \big((-1)^n 2^n - 1\big)$ of the
$(N, 1)$ truncated dyadic model at $\rho = -1/2$. -/
@[expose] noncomputable def stationaryTruncatedExp (N n : ℕ) : ℝ :=
  stationaryTruncatedExpOfRho dyadicRGEigenvalue N n
theorem stationaryTruncatedExp_def (N n : ℕ) :
    stationaryTruncatedExp N n =
      -(n : ℝ) / 3 -
        (1 / 9 : ℝ) * dyadicRGEigenvalue ^ N * ((-1 : ℝ) ^ n * (2 : ℝ) ^ n - 1) := rfl
@[simp, grind =] theorem stationaryTruncatedExp_zero (N : ℕ) : stationaryTruncatedExp N 0 = 0 :=
  stationaryTruncatedExpOfRho_zero dyadicRGEigenvalue N
theorem two_mul_stationaryTruncatedExp (N k : ℕ) :
    2 * stationaryTruncatedExp N k =
      1 + stationaryTruncatedExp N (k + 1) + stationaryTruncatedExp N (k + 2) :=
  two_mul_stationaryTruncatedExpOfRho dyadicRGEigenvalue N k

theorem stationaryTruncatedExp_boundary_eq (N : ℕ) :
    stationaryTruncatedExp N N = stationaryTruncatedExp N (N + 1) := by
  have h := stationaryTruncatedExpOfRho_boundary_diff dyadicRGEigenvalue N
  have h1 : -2 * dyadicRGEigenvalue = 1 := by norm_num [dyadicRGEigenvalue]
  rw [h1, one_pow, sub_self, mul_zero] at h; exact sub_eq_zero.mp h

/-- Closed-form stationary sequence $\hat{u}^{(N)}$ (`0`-indexed `k` corresponding to `1`-based
shell $n = k + 1$) of the $(N, 1)$ truncated dyadic model with constant boundary $b_0 = 1$. -/
@[expose] noncomputable def stationaryTruncatedSeq (N : ℕ) (k : ℕ) : ℝ :=
  if k ≤ N then (2 : ℝ) ^ stationaryTruncatedExp N (k + 1) else 0
theorem stationaryTruncatedSeq_def (N k : ℕ) :
    stationaryTruncatedSeq N k =
      if k ≤ N then (2 : ℝ) ^ stationaryTruncatedExp N (k + 1) else 0 := rfl
theorem stationaryTruncatedSeq_of_le {N k : ℕ} (hk : k ≤ N) :
    stationaryTruncatedSeq N k = (2 : ℝ) ^ stationaryTruncatedExp N (k + 1) := ite_eq_left hk
theorem stationaryTruncatedSeq_of_gt {N k : ℕ} (hk : N < k) :
    stationaryTruncatedSeq N k = 0 := ite_eq_right (not_le.mpr hk)
theorem stationaryTruncatedSeq_pos {N k : ℕ} (hk : k ≤ N) :
    0 < stationaryTruncatedSeq N k := by
  rw [stationaryTruncatedSeq_of_le hk]; exact Real.rpow_pos_of_pos two_pos _

/-- Predicate that a shell sequence `u : ℕ → ℝ` is a stationary equilibrium of the `(N, J)`
truncated regularized dyadic system with inter-shell ratio `lam` and boundary value `b₀`. -/
@[expose] def IsTruncatedDyadicStationary (lam b₀ : ℝ) (N J : ℕ) (u : ℕ → ℝ) : Prop :=
  (∀ k < N, wavenumber lam k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) = 0) ∧
  (∀ k, N ≤ k → k < N + J →
    wavenumber lam k * (dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) - |u k| * u k) =
      0) ∧
  (∀ k, N + J ≤ k → u k = 0)
theorem isTruncatedDyadicStationary_def (lam b₀ : ℝ) (N J : ℕ) (u : ℕ → ℝ) :
    IsTruncatedDyadicStationary lam b₀ N J u =
      ((∀ k < N, wavenumber lam k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) = 0) ∧
      (∀ k, N ≤ k → k < N + J →
        wavenumber lam k *
          (dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) - |u k| * u k) = 0) ∧
      (∀ k, N + J ≤ k → u k = 0)) := rfl
@[grind =] theorem isTruncatedDyadicStationary_iff {lam b₀ : ℝ} {N J : ℕ} {u : ℕ → ℝ} :
    IsTruncatedDyadicStationary lam b₀ N J u ↔
      (∀ k < N, wavenumber lam k * dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) = 0) ∧
      (∀ k, N ≤ k → k < N + J →
        wavenumber lam k *
          (dyadicCoupling lam (shellPrev b₀ u k) (u k) (u (k + 1)) - |u k| * u k) = 0) ∧
      (∀ k, N + J ≤ k → u k = 0) := Iff.rfl

private lemma shellPrev_stationaryTruncatedSeq {N k : ℕ} (hk : k ≤ N) :
    shellPrev 1 (stationaryTruncatedSeq N) k = (2 : ℝ) ^ stationaryTruncatedExp N k := by
  cases k with
  | zero => simp
  | succ m => rw [shellPrev_succ, stationaryTruncatedSeq_of_le (Nat.le_of_succ_le hk)]

/-- **Existence of the closed-form stationary attractor**: for every `N : ℕ`,
`stationaryTruncatedSeq N` satisfies the `(N, 1)` truncated dyadic stationary equations with
boundary forcing `b₀ = 1`. -/
theorem isTruncatedDyadicStationary_stationaryTruncatedSeq (N : ℕ) :
    IsTruncatedDyadicStationary 2 1 N 1 (stationaryTruncatedSeq N) := by
  refine ⟨fun k hk ↦ ?_, fun k hNk hkN1 ↦ ?_, fun k hk ↦ stationaryTruncatedSeq_of_gt hk⟩
  · rw [shellPrev_stationaryTruncatedSeq hk.le, stationaryTruncatedSeq_of_le hk.le,
      stationaryTruncatedSeq_of_le hk, dyadicCoupling_def, two_rpow_sq, two_mul_two_rpow_mul,
      two_mul_stationaryTruncatedExp N k, sub_self, mul_zero]
  · obtain rfl : k = N := by omega
    rw [shellPrev_stationaryTruncatedSeq le_rfl, stationaryTruncatedSeq_of_le le_rfl,
      stationaryTruncatedSeq_of_gt (Nat.lt_succ_self k), dyadicCoupling_def,
      abs_of_pos (Real.rpow_pos_of_pos two_pos _), stationaryTruncatedExp_boundary_eq k]
    ring_nf

/-- **Global uniqueness of the stationary equilibrium**: `stationaryTruncatedSeq N` is the **only**
stationary equilibrium of the `(N, 1)` truncated dyadic system with unit boundary `b₀ = 1` (with no
a priori sign or positivity restriction on `u`). -/
theorem eq_stationaryTruncatedSeq_of_isTruncatedDyadicStationary {N : ℕ} {u : ℕ → ℝ}
    (hu : IsTruncatedDyadicStationary 2 1 N 1 u) :
    u = stationaryTruncatedSeq N := by
  obtain ⟨hideal, hdiss, hzero⟩ := isTruncatedDyadicStationary_iff.mp hu
  let U : ℕ → ℝ := fun n ↦ match n with | 0 => 1 | m + 1 => u m
  let V : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ stationaryTruncatedExp N n
  have hprevU : ∀ k : ℕ, shellPrev 1 u k = U k := fun k ↦ by cases k <;> rfl
  have hU_rec : ∀ k < N, (U k) ^ 2 = 2 * U (k + 1) * U (k + 2) := by
    intro k hk
    have h := (mul_eq_zero.mp (hideal k hk)).resolve_left (wavenumber_ne_zero two_ne_zero k)
    rw [hprevU k, dyadicCoupling_def] at h; linarith
  have hU_bdry : (U N) ^ 2 = |U (N + 1)| * U (N + 1) := by
    have h := (mul_eq_zero.mp (hdiss N le_rfl (Nat.lt_succ_self N))).resolve_left
      (wavenumber_ne_zero two_ne_zero N)
    rw [hprevU N, hzero (N + 1) le_rfl, dyadicCoupling_def] at h; linarith
  have hU_ne : ∀ n ≤ N, U n ≠ 0 := by
    intro n
    induction n with
    | zero => intro _; norm_num [U]
    | succ m ih =>
      intro hm
      have hsq_pos : 0 < (U m) ^ 2 := sq_pos_of_ne_zero (ih (Nat.le_of_succ_le hm))
      rw [hU_rec m hm] at hsq_pos
      intro h0; rw [h0] at hsq_pos; norm_num at hsq_pos
  have hUN1_pos : 0 < U (N + 1) := by
    have hsq_pos : 0 < (U N) ^ 2 := sq_pos_of_ne_zero (hU_ne N le_rfl)
    rw [hU_bdry] at hsq_pos
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (abs_nonneg (U (N + 1))) hle]
  have hU_pos : ∀ n ≤ N + 1, 0 < U n := by
    intro n hn
    obtain ⟨d, rfl⟩ : ∃ d, n = N + 1 - d := ⟨N + 1 - n, by omega⟩
    induction d with
    | zero => simpa using hUN1_pos
    | succ d ih =>
      by_cases hd_ge : N ≤ d
      · have h0 : N + 1 - (d + 1) = 0 := by omega
        rw [h0]; norm_num [U]
      · push Not at hd_ge
        have hk_lt : N - (d + 1) < N := by omega
        have hk1 : N + 1 - (d + 1) = (N - (d + 1)) + 1 := by omega
        have hk2 : N + 1 - d = (N - (d + 1)) + 2 := by omega
        have hnext_pos : 0 < U ((N - (d + 1)) + 2) := hk2 ▸ ih (by omega)
        have hsq_pos : 0 < (U (N - (d + 1))) ^ 2 := sq_pos_of_ne_zero (hU_ne _ hk_lt.le)
        rw [hU_rec _ hk_lt] at hsq_pos; rw [hk1]
        by_contra hle; push Not at hle
        linarith [mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2) hle) hnext_pos.le]
  have hUN_eq : U (N + 1) = U N := by
    have hUN_pos := hU_pos N (Nat.le_succ N)
    rw [abs_of_pos hUN1_pos] at hU_bdry; nlinarith
  have hV_pos : ∀ n : ℕ, 0 < V n := fun n ↦ Real.rpow_pos_of_pos two_pos _
  have hV_rec : ∀ k < N, (V k) ^ 2 = 2 * V (k + 1) * V (k + 2) := fun k _ ↦ by
    dsimp only [V]
    rw [two_rpow_sq, two_mul_two_rpow_mul, two_mul_stationaryTruncatedExp N k]
  have hVN_eq : V (N + 1) = V N := by dsimp only [V]; rw [stationaryTruncatedExp_boundary_eq N]
  let L : ℕ → ℝ := fun n ↦ Real.log (U n / V n)
  have hL0 : L 0 = 0 := by simp [L, U, V]
  have hL_step : ∀ k < N, L (k + 2) - L (k + 1) = -2 * (L (k + 1) - L k) := by
    intro k hk
    have hrk1 : 0 < U (k + 1) / V (k + 1) := div_pos (hU_pos (k + 1) (by omega)) (hV_pos (k + 1))
    have hrk2 : 0 < U (k + 2) / V (k + 2) := div_pos (hU_pos (k + 2) (by omega)) (hV_pos (k + 2))
    have hratio : (U k / V k) ^ 2 = (U (k + 1) / V (k + 1)) * (U (k + 2) / V (k + 2)) := by
      have hVk1 := (hV_pos (k + 1)).ne'; have hVk2 := (hV_pos (k + 2)).ne'
      rw [div_pow, div_mul_div_comm, hU_rec k hk, hV_rec k hk]; field_simp [hVk1, hVk2]
    have hlog := congr_arg Real.log hratio
    rw [Real.log_pow, Real.log_mul hrk1.ne' hrk2.ne'] at hlog
    dsimp only [L]; push_cast at hlog; linarith
  have hL_diff : ∀ k ≤ N, L (k + 1) - L k = (-2 : ℝ) ^ k * (L 1 - L 0) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih => intro hk; rw [hL_step k hk, ih (Nat.le_of_succ_le hk), pow_succ']; ring
  have hL1_zero : L 1 - L 0 = 0 := by
    have h := hL_diff N le_rfl
    have hLN : L (N + 1) - L N = 0 := by dsimp only [L]; rw [hUN_eq, hVN_eq, sub_self]
    rw [hLN] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero N (by norm_num))
  have hL_all_zero : ∀ n ≤ N + 1, L n = 0 := by
    intro n; induction n with
    | zero => intro _; exact hL0
    | succ n ih =>
      intro hn; have hd := hL_diff n (by omega)
      rw [hL1_zero, mul_zero] at hd; linarith [ih (by omega)]
  ext k
  by_cases hk : k ≤ N
  · rw [stationaryTruncatedSeq_of_le hk]
    have hLk := hL_all_zero (k + 1) (by omega)
    have hr_pos := div_pos (hU_pos (k + 1) (by omega)) (hV_pos (k + 1))
    have hexp := congr_arg Real.exp hLk
    rw [Real.exp_log hr_pos, Real.exp_zero] at hexp
    exact (div_eq_one_iff_eq (hV_pos (k + 1)).ne').mp hexp
  · push Not at hk; rw [stationaryTruncatedSeq_of_gt hk, hzero k hk]

/-- **Uniqueness of the RG eigenvalue $\rho = -1/2$**: if `ρ : ℝ` is any real number for which the
closed-form ansatz $k \mapsto 2^{\hat{e}^{(N)}_{k+1}(\rho)}$ satisfies the `(N, 1)` stationary
equations at $N = 1$, then necessarily $\rho = -1/2$. -/
theorem eq_dyadicRGEigenvalue_of_stationary_ansatz {ρ : ℝ}
    (hstat : IsTruncatedDyadicStationary 2 1 1 1
      (fun k ↦ if k ≤ 1 then (2 : ℝ) ^ stationaryTruncatedExpOfRho ρ 1 (k + 1) else 0)) :
    ρ = dyadicRGEigenvalue := by
  obtain ⟨_, hdiss, _⟩ := isTruncatedDyadicStationary_iff.mp hstat
  have h := (mul_eq_zero.mp (hdiss 1 le_rfl (by omega))).resolve_left
    (wavenumber_ne_zero two_ne_zero 1)
  simp only [shellPrev_succ, dyadicCoupling_def, ite_eq_left (le_refl 1),
    ite_eq_left (Nat.zero_le 1), ite_eq_right (show ¬ (2 ≤ 1) by omega),
    abs_of_pos (Real.rpow_pos_of_pos two_pos _)] at h
  have heq_rpow : (2 : ℝ) ^ (2 * stationaryTruncatedExpOfRho ρ 1 1) =
      (2 : ℝ) ^ (2 * stationaryTruncatedExpOfRho ρ 1 2) := by
    rw [← two_rpow_sq, ← two_rpow_sq]; linarith
  have hinj := eq_of_two_rpow_eq heq_rpow
  have hdiff_zero : stationaryTruncatedExpOfRho ρ 1 1 - stationaryTruncatedExpOfRho ρ 1 2 = 0 := by
    linarith
  rw [stationaryTruncatedExpOfRho_boundary_diff ρ 1, pow_one] at hdiff_zero
  rw [dyadicRGEigenvalue_def]; linarith

/-- **Exact RG spatial-rescaling recursion on stationary attractors**: for every `N : ℕ`,
`scaleUp 2 (stationaryTruncatedSeq (N + 1))` equals `(2 * stationaryTruncatedSeq (N + 1) 0)` times
`stationaryTruncatedSeq N`, directly reflecting $\Phi^{(N+1,1)} = \mathcal{R}[\Phi^{(N,1)}]$ and
time-scale invariance on stationary states. -/
theorem scaleUp_stationaryTruncatedSeq_succ (N : ℕ) :
    scaleUp 2 (stationaryTruncatedSeq (N + 1)) =
      (2 * stationaryTruncatedSeq (N + 1) 0) • stationaryTruncatedSeq N := by
  ext k
  simp only [scaleUp_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k ≤ N
  · rw [stationaryTruncatedSeq_of_le (Nat.succ_le_succ hk),
      stationaryTruncatedSeq_of_le (Nat.zero_le (N + 1)), stationaryTruncatedSeq_of_le hk,
      two_mul_two_rpow, two_mul_two_rpow_mul]
    congr 1
    simp only [stationaryTruncatedExp, stationaryTruncatedExpOfRho, dyadicRGEigenvalue, pow_succ]
    push_cast; ring
  · push Not at hk
    rw [stationaryTruncatedSeq_of_gt (Nat.succ_lt_succ hk), stationaryTruncatedSeq_of_gt hk]; ring

/-- Truncated stationary eigenmode vector $v^{(N)}_k$ supported on `0 ≤ k ≤ N` (`1 ≤ n ≤ N + 1`).
-/
@[expose] noncomputable def stationaryEigenmodeTruncVec (N k : ℕ) : ℝ :=
  if k ≤ N then
    -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * k41Seq k * Real.log 2
  else 0
theorem stationaryEigenmodeTruncVec_def (N k : ℕ) :
    stationaryEigenmodeTruncVec N k =
      if k ≤ N then
        -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * k41Seq k * Real.log 2
      else 0 := rfl

/-- Asymptotic $N$-independent stationary eigenmode profile
$v_n = -\frac{1}{9}\big((-1)^n 2^n - 1\big) 2^{-n/3} \log 2$ ($n = k + 1$). -/
@[expose] noncomputable def stationaryEigenmodeProfile (k : ℕ) : ℝ :=
  -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * k41Seq k * Real.log 2
theorem stationaryEigenmodeProfile_def (k : ℕ) :
    stationaryEigenmodeProfile k =
      -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * k41Seq k * Real.log 2 := rfl
@[simp] theorem stationaryEigenmodeTruncVec_of_le {N k : ℕ} (hk : k ≤ N) :
    stationaryEigenmodeTruncVec N k = stationaryEigenmodeProfile k := ite_eq_left hk

/-- Every shell component of `stationaryEigenmodeProfile` is strictly nonzero. -/
theorem stationaryEigenmodeProfile_ne_zero (k : ℕ) : stationaryEigenmodeProfile k ≠ 0 := by
  rw [stationaryEigenmodeProfile_def]
  have hfactor : (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1 ≠ 0 := by
    intro h
    have habs : |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)| = 1 := by
      rw [sub_eq_zero.mp h, abs_one]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (pow_pos two_pos _)]
      at habs
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast Nat.pow_le_pow_right two_pos (Nat.succ_le_succ (Nat.zero_le k))
    linarith
  have hk41 : k41Seq k ≠ 0 := by rw [k41Seq_def]; exact (Real.rpow_pos_of_pos two_pos _).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hfactor) hk41)
    (Real.log_pos one_lt_two).ne'

private lemma stationaryTruncatedSeq_eq_k41_mul_exp {N k : ℕ} (hk : k ≤ N) :
    stationaryTruncatedSeq N k =
      k41Seq k * Real.exp
        ((-(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * Real.log 2) *
          dyadicRGEigenvalue ^ N) := by
  let ck : ℝ := -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1)
  have hexp_split :
      stationaryTruncatedExp N (k + 1) = -((k + 1 : ℝ) / 3) + ck * dyadicRGEigenvalue ^ N := by
    simp only [stationaryTruncatedExp, stationaryTruncatedExpOfRho, ck, Nat.cast_add, Nat.cast_one]
    ring
  rw [stationaryTruncatedSeq_of_le hk, hexp_split, Real.rpow_add two_pos, ← k41Seq_def,
    Real.rpow_def_of_pos two_pos]
  congr 2; ring

/-- **Convergence of `(N, 1)` stationary attractors to the Kolmogorov state**: for every shell
`k : ℕ`, `stationaryTruncatedSeq N k → k41Seq k` as `N → ∞`. -/
theorem tendsto_stationaryTruncatedSeq_k41Seq (k : ℕ) :
    Tendsto (fun N ↦ stationaryTruncatedSeq N k) atTop (𝓝 (k41Seq k)) := by
  let α : ℝ := -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * Real.log 2
  have hαpow : Tendsto (fun N : ℕ ↦ α * dyadicRGEigenvalue ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_dyadicRGEigenvalue_lt_one)
  have hexp : Tendsto (fun N ↦ k41Seq k * Real.exp (α * dyadicRGEigenvalue ^ N)) atTop
      (𝓝 (k41Seq k)) := by
    simpa only [Real.exp_zero, mul_one, Function.comp_apply] using
      tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp hαpow)
  exact hexp.congr'
    (eventually_atTop.mpr ⟨k, fun _ hN ↦ (stationaryTruncatedSeq_eq_k41_mul_exp hN).symm⟩)

/-- **Exact rescaled RG eigenmode limit**: for every shell `k : ℕ`,
$(\hat{u}^{(N)}_{k+1} - \hat{u}^\infty_{k+1}) / (-1/2)^N \to v_{k+1}$ as $N \to \infty$. -/
theorem tendsto_rescaled_stationaryTruncatedSeq (k : ℕ) :
    Tendsto (fun N ↦ (stationaryTruncatedSeq N k - k41Seq k) / dyadicRGEigenvalue ^ N)
      atTop (𝓝 (stationaryEigenmodeProfile k)) := by
  let α : ℝ := -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * Real.log 2
  let g : ℝ → ℝ := fun x ↦ k41Seq k * Real.exp (α * x)
  have hg_deriv : HasDerivAt g (stationaryEigenmodeProfile k) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ α * x) α 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
    convert (h1.exp).const_mul (k41Seq k) using 1
    simp only [α, stationaryEigenmodeProfile_def, mul_zero, Real.exp_zero, one_mul]; ring
  have hslope : Tendsto (fun x ↦ (g x - g 0) / x) (𝓝[≠] 0) (𝓝 (stationaryEigenmodeProfile k)) :=
    hg_deriv.tendsto_slope_zero.congr fun x ↦ by rw [smul_eq_mul, zero_add, div_eq_inv_mul]
  have hpow_nhds : Tendsto (fun N : ℕ ↦ dyadicRGEigenvalue ^ N) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_dyadicRGEigenvalue_lt_one)
      (Eventually.of_forall fun N ↦ pow_ne_zero N dyadicRGEigenvalue_ne_zero)
  refine (hslope.comp hpow_nhds).congr' (eventually_atTop.mpr ⟨k, fun N hN ↦ ?_⟩)
  dsimp only [Function.comp_def, g]
  rw [stationaryTruncatedSeq_eq_k41_mul_exp hN, mul_zero, Real.exp_zero, mul_one]

/-- **Explicit quadratic $O(\rho^{2N})$ Taylor error bound** for the stationary eigenmode expansion
at every shell `k` and every truncation level `N ≥ k`. -/
theorem abs_stationaryTruncatedSeq_sub_firstOrder_le {N k : ℕ} (hk : k ≤ N) :
    |stationaryTruncatedSeq N k -
        (k41Seq k + dyadicRGEigenvalue ^ N * stationaryEigenmodeTruncVec N k)| ≤
      (k41Seq k *
        ((-(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * Real.log 2) ^ 2)) *
        (dyadicRGEigenvalue ^ 2) ^ N := by
  let ck : ℝ := -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1)
  let α : ℝ := ck * Real.log 2
  let y : ℝ := α * dyadicRGEigenvalue ^ N
  have hk41_pos : 0 < k41Seq k := by rw [k41Seq_def]; exact Real.rpow_pos_of_pos two_pos _
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      simpa [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    exact (Real.log_lt_log two_pos h2_lt_e).trans_eq (Real.log_exp 1)
  have hy_le_one : |y| ≤ 1 := by
    have hterm_le : |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1| ≤ 3 * (2 : ℝ) ^ k := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_lt_two.le
      calc |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1|
          ≤ |(-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)| + |(-1 : ℝ)| := by
            simpa [sub_eq_add_neg] using
              abs_add_le ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1)) (-1)
        _ = 2 * (2 : ℝ) ^ k + 1 := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_pos (pow_pos two_pos _), pow_succ']
        _ ≤ 3 * (2 : ℝ) ^ k := by linarith
    have hck_le : |ck| ≤ (1 / 3 : ℝ) * (2 : ℝ) ^ k := by
      dsimp only [ck]; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)]; linarith
    have hρ_le : |dyadicRGEigenvalue ^ N| ≤ (1 / 2 : ℝ) ^ k := by
      rw [abs_pow, abs_dyadicRGEigenvalue]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    dsimp only [y, α]; rw [abs_mul, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    calc |ck| * Real.log 2 * |dyadicRGEigenvalue ^ N|
        ≤ |ck| * 1 * |dyadicRGEigenvalue ^ N| := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlog2_lt_one.le (abs_nonneg _)) (abs_nonneg _)
      _ ≤ ((1 / 3 : ℝ) * (2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k := by
          rw [mul_one]; exact mul_le_mul hck_le hρ_le (abs_nonneg _) (by positivity)
      _ = 1 / 3 := by rw [mul_assoc, ← mul_pow]; norm_num
      _ ≤ 1 := by norm_num
  have hrewrite : stationaryTruncatedSeq N k -
      (k41Seq k + dyadicRGEigenvalue ^ N * stationaryEigenmodeTruncVec N k) =
        k41Seq k * (Real.exp y - 1 - y) := by
    rw [stationaryTruncatedSeq_eq_k41_mul_exp hk, stationaryEigenmodeTruncVec_of_le hk,
      stationaryEigenmodeProfile_def]; dsimp only [y, α, ck]; ring
  calc |stationaryTruncatedSeq N k -
          (k41Seq k + dyadicRGEigenvalue ^ N * stationaryEigenmodeTruncVec N k)|
      = k41Seq k * |Real.exp y - 1 - y| := by rw [hrewrite, abs_mul, abs_of_pos hk41_pos]
    _ ≤ k41Seq k * y ^ 2 :=
        mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hy_le_one) hk41_pos.le
    _ = (k41Seq k * α ^ 2) * (dyadicRGEigenvalue ^ 2) ^ N := by
        dsimp only [y]; rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, mul_assoc]

/-- Existential $O(\rho^{2N})$ Taylor remainder theorem with strictly positive constant $C > 0$ for
every shell `k : ℕ`. -/
theorem exists_abs_stationaryTruncatedSeq_sub_firstOrder_le (k : ℕ) :
    ∃ C > 0, ∀ N ≥ k,
      |stationaryTruncatedSeq N k -
          (k41Seq k + dyadicRGEigenvalue ^ N * stationaryEigenmodeTruncVec N k)| ≤
        C * (dyadicRGEigenvalue ^ 2) ^ N := by
  let α : ℝ := -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * Real.log 2
  have hk41_pos : 0 < k41Seq k := by rw [k41Seq_def]; exact Real.rpow_pos_of_pos two_pos _
  have hα_ne : α ≠ 0 := fun h0 ↦ stationaryEigenmodeProfile_ne_zero k <| by
    rw [stationaryEigenmodeProfile_def]
    calc -(1 / 9 : ℝ) * ((-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) - 1) * k41Seq k * Real.log 2
        = α * k41Seq k := by dsimp only [α]; ring
      _ = 0 := by rw [h0, zero_mul]
  exact ⟨k41Seq k * α ^ 2, mul_pos hk41_pos (sq_pos_of_ne_zero hα_ne),
    fun _ hN ↦ abs_stationaryTruncatedSeq_sub_firstOrder_le hN⟩

end Papers.arxiv_2408_04659
