module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muideen Adegoke, Lateef O. Jolaoso,
   Mardiyyah Oduwole, "A robust regularized extreme learning machine for regression problems
   based on self-adaptive accelerated extra-gradient algorithm", arXiv:2401.15425 (v1),
   https://arxiv.org/abs/2401.15425. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15425.Algorithm
public import PaperLib.Analysis.NormedSpace.Opial

import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Convergence Analysis of GAME: Weak, Strong, and R-Linear Rates

Formalization of Section 3.3 of Adegoke, Jolaoso, and Oduwole (`arXiv:2401.15425v1`):

- **Repaired Theorem 3.5 (`\label{thmres}`, lines 439–455)**: convergence of squared and Euclidean
  distances `‖sₙ - s*‖²` and `‖sₙ - s*‖` to any variational inequality solution `s* ∈ VI(K, F)`
  (`tendsto_norm_gameS_sub_sq`, `tendsto_norm_gameS_sub`), membership of every weak subsequential
  limit in `VI(K, F)` via Minty's lemma (`viSol_of_tendsto_toWeakSpace_subseq`), weak convergence
  of the full sequence `{sₙ}` in any real Hilbert space via Opial's property
  (`tendsto_toWeakSpace_gameS`), and strong convergence in finite dimensions
  (`tendsto_gameS_of_finiteDimensional`).
- **Repaired Theorem 3.6 (lines 461–525)**: R-linear and strong convergence of `{sₙ}` under
  `κ`-strong pseudomonotonicity and `L`-Lipschitz continuity (`linearRateEps`,
  `norm_gameE_sub_sq_le_one_sub_mul_norm_gameB`, `norm_gameS_succ_sub_sq_add_le`,
  `convergesRLinearlyToPaper_gameS`, `tendsto_gameS_of_isStronglyPseudomonotoneOn`).
- **Remark 3.2 (`\label{fig_trade}`, lines 527–538)**: analysis of the inertial upper bound
  function `inertialUpperBound` (`inertialUpperBound_zero_left`, `inertialUpperBound_half`,
  `inertialUpperBound_pos`, `inertialUpperBound_lt_one`).

## Main declarations

- `Papers.«arxiv-2401.15425».tendsto_norm_gameS_sub_sq`,
  `Papers.«arxiv-2401.15425».tendsto_norm_gameS_sub`: existence of limits for `‖sₙ - s*‖²` and
  `‖sₙ - s*‖`.
- `Papers.«arxiv-2401.15425».viSol_of_tendsto_toWeakSpace_subseq`: weak accumulation points of
  `{sₙ}` solve `VI(K, F)`.
- `Papers.«arxiv-2401.15425».tendsto_toWeakSpace_gameS`,
  `Papers.«arxiv-2401.15425».tendsto_gameS_of_finiteDimensional`: Repaired Theorem 3.5 (weak
  convergence in Hilbert spaces and strong convergence in finite-dimensional spaces).
- `Papers.«arxiv-2401.15425».linearRateEps`,
  `Papers.«arxiv-2401.15425».norm_gameE_sub_sq_le_one_sub_mul_norm_gameB`,
  `Papers.«arxiv-2401.15425».norm_gameS_succ_sub_sq_add_le`,
  `Papers.«arxiv-2401.15425».convergesRLinearlyToPaper_gameS`,
  `Papers.«arxiv-2401.15425».tendsto_gameS_of_isStronglyPseudomonotoneOn`: Repaired Theorem 3.6
  (R-linear and strong convergence under strong pseudomonotonicity).
- `Papers.«arxiv-2401.15425».inertialUpperBound`,
  `Papers.«arxiv-2401.15425».inertialUpperBound_zero_left`,
  `Papers.«arxiv-2401.15425».inertialUpperBound_half`,
  `Papers.«arxiv-2401.15425».inertialUpperBound_pos`,
  `Papers.«arxiv-2401.15425».inertialUpperBound_lt_one`: Remark 3.2 inertial-relaxation bound.

## Source correspondence

Anchored to `New_article.tex` (`arXiv:2401.15425v1`):
- Theorem 3.5 (`\label{thmres}`, lines 439–455): `tendsto_norm_gameS_sub_sq`,
  `tendsto_norm_gameS_sub`, `viSol_of_tendsto_toWeakSpace_subseq`, `tendsto_toWeakSpace_gameS`,
  `tendsto_gameS_of_finiteDimensional`.
- Theorem 3.6 (lines 461–525): `linearRateEps`, `norm_gameE_sub_sq_le_one_sub_mul_norm_gameB`,
  `norm_gameS_succ_sub_sq_add_le`, `convergesRLinearlyToPaper_gameS`,
  `tendsto_gameS_of_isStronglyPseudomonotoneOn`.
- Remark 3.2 (`\label{fig_trade}`, lines 527–538): `inertialUpperBound`,
  `inertialUpperBound_zero_left`, `inertialUpperBound_half`, `inertialUpperBound_pos`,
  `inertialUpperBound_lt_one`.

## Formalization notes

- Theorem 3.5 (`\label{thmres}`, lines 439–455) omits the step-size and inertial parameter
  hypotheses of Repaired Lemma 3.4 needed to ensure boundedness of `{sₙ}` and vanishing of
  `‖bₙ - cₙ‖` and `‖sₙ₊₁ - sₙ‖`; formalized under the full Repaired Lemma 3.4 parameter regime.
- Theorem 3.6 (lines 461–525) allows endpoints `ρ ∈ {0, 1/2}` (where the inertial bound
  collapses to `0` and `(1 - ρ)/ρ = 1` at `ρ = 1/2`), drops the factor `1/2` in
  `‖bₙ - s*‖² ≤ 2(‖bₙ - cₙ‖² + ‖cₙ - s*‖²)` (Eq. (478)) and the `λ₀` branch of
  `λ ≥ min {λ₀, μ/L}` (Eq. (475)), and writes `γₙ` instead of `max ξₙ γₙ = ξₙ` in Eq. (514);
  repaired with `0 < ρ < 1/2`, effective rate `min (linearRateEps μ κ L / 2) (κ * λ₀ / 2)`, and
  contraction constant `q = (1 - ρ * ε) * (1 + αBar) < 1`.
-/

public section

open scoped Topology InnerProductSpace

namespace Papers.arxiv_2401_15425

/-! ### Auxiliary Scalar Perturbed Contraction and Weak-Norm Helpers -/

section PrivateHelpers

private lemma tendsto_zero_of_abs_le_mul_add {d e : ℕ → ℝ} {c : ℝ}
    (hc_nn : 0 ≤ c) (hc_lt : c < 1)
    (hstep : ∀ k : ℕ, |d (k + 1)| ≤ c * |d k| + |e k|)
    (he : Filter.Tendsto e Filter.atTop (𝓝 0)) :
    Filter.Tendsto d Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢
  intro η hη
  have h1c : 0 < 1 - c := sub_pos.mpr hc_lt
  obtain ⟨N, hN⟩ := he (η * (1 - c) / 2) (by positivity)
  have hdecay : ∀ m : ℕ, |d (N + m)| ≤ c ^ m * |d N| + η / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      have hk_e : |e (N + k)| < η * (1 - c) / 2 := by
        simpa [Real.dist_eq] using hN (N + k) (Nat.le_add_right N k)
      have h1 := hstep (N + k)
      have h2 := mul_le_mul_of_nonneg_left ih hc_nn
      have hpow : c * (c ^ k * |d N|) = c ^ (k + 1) * |d N| := by ring
      have hrem : c * (η / 2) + η * (1 - c) / 2 = η / 2 := by ring
      rw [Nat.add_succ]
      linarith
  have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ c ^ m * |d N|) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nn hc_lt).mul_const |d N|
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow_lim) (η / 2) (half_pos hη)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpow_M : c ^ M * |d N| < η / 2 := by
    have hnonneg : 0 ≤ c ^ M * |d N| := mul_nonneg (pow_nonneg hc_nn M) (abs_nonneg _)
    have hdist := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hdist
    exact hdist
  have hpow_le : c ^ (M + m) * |d N| ≤ c ^ M * |d N| := by
    rw [pow_add, mul_assoc]
    have hcm : c ^ m * |d N| ≤ |d N| :=
      mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hc_nn hc_lt.le)
    exact mul_le_mul_of_nonneg_left hcm (pow_nonneg hc_nn M)
  have hdec := hdecay (M + m)
  rw [← Nat.add_assoc] at hdec
  rw [Real.dist_eq, sub_zero]
  linarith

private lemma tendsto_toWeakSpace_zero_of_tendsto_norm_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : ℕ → E} (hu : Filter.Tendsto (fun k ↦ ‖u k‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E 0)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  rw [map_zero]
  refine squeeze_zero_norm (a := fun k ↦ ‖f‖ * ‖u k‖) (fun k ↦ f.le_opNorm (u k)) ?_
  simpa only [mul_zero] using tendsto_const_nhds.mul hu

private lemma tendsto_toWeakSpace_of_sub_norm_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : ℕ → E} {z : E}
    (hu : Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (u k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E z)))
    (hdiff : Filter.Tendsto (fun k ↦ ‖v k - u k‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (v k)) Filter.atTop
      (𝓝 (toWeakSpace ℝ E z)) := by
  have hweak_diff := tendsto_toWeakSpace_zero_of_tendsto_norm_zero hdiff
  have hsum := hu.add hweak_diff
  rw [← map_add, add_zero] at hsum
  refine hsum.congr fun k ↦ ?_
  rw [← map_add, add_sub_cancel]

end PrivateHelpers

/-! ### Repaired Theorem 3.5: Weak and Strong Convergence -/

section WeakAndStrongConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired Theorem 3.5 (distance-squared convergence)**: under the parameter hypotheses of
Repaired Lemma 3.4, for any solution `sStar ∈ VI(K, F)`, the sequence `{‖sₙ - sStar‖²}`
converges to a nonnegative real limit. -/
theorem tendsto_norm_gameS_sub_sq {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ∃ l : ℝ, 0 ≤ l ∧
      Filter.Tendsto (fun n ↦ ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2)
        Filter.atTop (𝓝 l) := by
  have hδ_pos : 0 < δ := by linarith
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hρ_lt_one : cfg.ρ < 1 :=
    lt_of_lt_of_le hρ_lt ((div_le_one h1δ_pos).mpr (by linarith))
  have h1ρ_nn : 0 ≤ 1 - cfg.ρ := sub_nonneg.mpr hρ_lt_one.le
  have hαBar_lt_one : αBar < 1 := by linarith [Real.sqrt_nonneg (2 / δ)]
  obtain ⟨hLim, _, hH_lim⟩ := exists_tendsto_lyapunovH hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  obtain ⟨M, hM⟩ := (bddAbove_range_norm_gameS_sub_sq hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol)
  have hstep0 := tendsto_norm_gameS_succ_sub_zero hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  have hα_bdd : BddAbove (Set.range cfg.α) := ⟨αBar, by rintro _ ⟨n, rfl⟩; exact (hαβ n).2.2⟩
  have hβ_bdd : BddAbove (Set.range cfg.β) :=
    ⟨αBar, by rintro _ ⟨n, rfl⟩; exact (hαβ n).2.1.trans (hαβ n).2.2⟩
  set αLim : ℝ := ⨆ n, cfg.α n
  set βLim : ℝ := ⨆ n, cfg.β n
  have hα_lim : Filter.Tendsto cfg.α Filter.atTop (𝓝 αLim) :=
    tendsto_atTop_ciSup hα_mono hα_bdd
  have hβ_lim : Filter.Tendsto cfg.β Filter.atTop (𝓝 βLim) :=
    tendsto_atTop_ciSup hβ_mono hβ_bdd
  let γ : ℕ → ℝ := fun n ↦ (1 - cfg.ρ) * cfg.α n + cfg.ρ * cfg.β n
  set γLim : ℝ := (1 - cfg.ρ) * αLim + cfg.ρ * βLim
  have hγ_lim : Filter.Tendsto γ Filter.atTop (𝓝 γLim) :=
    (tendsto_const_nhds.mul hα_lim).add (tendsto_const_nhds.mul hβ_lim)
  have hγ_nn : ∀ n : ℕ, 0 ≤ γ n := fun n ↦ by
    have hβ_nn := (hαβ n).1
    have hα_nn := hβ_nn.trans (hαβ n).2.1
    exact add_nonneg (mul_nonneg h1ρ_nn hα_nn) (mul_nonneg hρ_pos.le hβ_nn)
  have hγ_le : ∀ n : ℕ, γ n ≤ αBar := fun n ↦ by
    have h1 := mul_le_mul_of_nonneg_left ((hαβ n).2.1.trans (hαβ n).2.2) hρ_pos.le
    have h2 := mul_le_mul_of_nonneg_left (hαβ n).2.2 h1ρ_nn
    dsimp only [γ]; linarith
  have hγLim_nn : 0 ≤ γLim := ge_of_tendsto' hγ_lim hγ_nn
  have hγLim_lt : γLim < 1 := lt_of_le_of_lt (le_of_tendsto' hγ_lim hγ_le) hαBar_lt_one
  let u : ℕ → ℝ := fun n ↦ ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2
  let r : ℕ → ℝ := fun k ↦ u (k + 1) - γ (k + 1) * u k
  have hr_eq : r = fun k ↦ lyapunovH hne hcomp hconv F cfg sStar (k + 1) -
      ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α (k + 1)) *
        ‖gameS hne hcomp hconv F cfg (k + 1) - gameS hne hcomp hconv F cfg k‖ ^ 2 := by
    ext k
    dsimp only [r, u, γ]
    rw [lyapunovH_apply, gameSPrev_succ]
    ring
  have hr_lim : Filter.Tendsto r Filter.atTop (𝓝 hLim) := by
    rw [hr_eq]
    have hH1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hH_lim
    have hα1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hα_lim
    have hstep_sq : Filter.Tendsto
        (fun k ↦ ‖gameS hne hcomp hconv F cfg (k + 1) - gameS hne hcomp hconv F cfg k‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ 0)] using hstep0.pow 2
    have htail : Filter.Tendsto
        (fun k ↦ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α (k + 1)) *
          ‖gameS hne hcomp hconv F cfg (k + 1) - gameS hne hcomp hconv F cfg k‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub hα1)).mul hstep_sq
    simpa only [sub_zero] using hH1.sub htail
  set l : ℝ := hLim / (1 - γLim)
  have h1γ_ne : 1 - γLim ≠ 0 := (sub_pos.mpr hγLim_lt).ne'
  let d : ℕ → ℝ := fun n ↦ u n - l
  let e : ℕ → ℝ := fun k ↦ (r k - hLim) + (γ (k + 1) - γLim) * u k
  have hd_step : ∀ k : ℕ, |d (k + 1)| ≤ γLim * |d k| + |e k| := by
    intro k
    have hid : d (k + 1) = γLim * d k + e k := by
      have hl : l - γLim * l = hLim := by dsimp only [l]; field_simp [h1γ_ne]
      dsimp only [d, e, r]; linarith
    rw [hid]
    calc |γLim * d k + e k|
        ≤ |γLim * d k| + |e k| := abs_add_le _ _
      _ = γLim * |d k| + |e k| := by rw [abs_mul, abs_of_nonneg hγLim_nn]
  have he_lim : Filter.Tendsto e Filter.atTop (𝓝 0) := by
    have hγ1_sub : Filter.Tendsto (fun k ↦ γ (k + 1) - γLim) Filter.atTop (𝓝 0) := by
      simpa only [sub_self] using ((Filter.tendsto_add_atTop_iff_nat 1).mpr hγ_lim).sub_const γLim
    have hprod0 : Filter.Tendsto (fun k ↦ (γ (k + 1) - γLim) * u k) Filter.atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ |γ (k + 1) - γLim| * max M 0) (fun k ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul]
        have hu_nn : 0 ≤ u k := sq_nonneg _
        have hu_le : u k ≤ max M 0 := (hM ⟨k, rfl⟩).trans (le_max_left M 0)
        rw [abs_of_nonneg hu_nn]
        exact mul_le_mul_of_nonneg_left hu_le (abs_nonneg _)
      · simpa only [abs_zero, zero_mul] using hγ1_sub.abs.mul_const (max M 0)
    simpa only [sub_self, zero_add] using (hr_lim.sub_const hLim).add hprod0
  have hd_lim : Filter.Tendsto d Filter.atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_mul_add hγLim_nn hγLim_lt hd_step he_lim
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 l) := by
    have hadd := hd_lim.add_const l
    rw [zero_add] at hadd
    simpa only [d, sub_add_cancel] using hadd
  exact ⟨l, ge_of_tendsto' hu_lim (fun _ ↦ sq_nonneg _), hu_lim⟩

/-- **Repaired Theorem 3.5 (distance convergence)**: under the parameter hypotheses of
Repaired Lemma 3.4, `{‖sₙ - sStar‖}` converges to a nonnegative real limit for every
`sStar ∈ VI(K, F)`. -/
theorem tendsto_norm_gameS_sub {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ∃ r : ℝ, 0 ≤ r ∧
      Filter.Tendsto (fun n ↦ ‖gameS hne hcomp hconv F cfg n - sStar‖)
        Filter.atTop (𝓝 r) := by
  obtain ⟨l, _, hsq⟩ := tendsto_norm_gameS_sub_sq hne hcomp hconv hF hμ_pos hμ_lt hlam₀
    hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsol
  have hsqrt := (Real.continuous_sqrt.tendsto l).comp hsq
  have hrew : (fun n ↦ Real.sqrt (‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2)) =
      fun n ↦ ‖gameS hne hcomp hconv F cfg n - sStar‖ := by
    ext n; exact Real.sqrt_sq (norm_nonneg _)
  rw [Function.comp_def, hrew] at hsqrt
  exact ⟨Real.sqrt l, Real.sqrt_nonneg l, hsqrt⟩

/-- **Repaired Theorem 3.5 (variational inequality optimality of weak cluster points)**: if a
subsequence `{s_{φ(k)}}` converges weakly to `sTilde`, `{βₙ}` is bounded, `‖bₙ - cₙ‖ → 0`, and
`‖sₙ₊₁ - sₙ‖ → 0`, then `sTilde ∈ VI(K, F)`. -/
theorem viSol_of_tendsto_toWeakSpace_subseq {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L)
    {cfg : GameInput E} (hμ : 0 < cfg.μ) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hβ_bdd : ∃ B : ℝ, ∀ n : ℕ, |cfg.β n| ≤ B)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {sTilde : E}
    (hweak : Filter.Tendsto (fun k ↦ toWeakSpace ℝ E (gameS hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 (toWeakSpace ℝ E sTilde)))
    (hbc : Filter.Tendsto
      (fun n ↦ ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖)
      Filter.atTop (𝓝 0))
    (hstep : Filter.Tendsto
      (fun n ↦ ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖)
      Filter.atTop (𝓝 0)) :
    GameTheory.IsVariationalInequalitySol K F sTilde := by
  obtain ⟨B, hB⟩ := hβ_bdd
  have hB_nn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hbc_φ : Filter.Tendsto
      (fun k ↦ ‖gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)‖)
      Filter.atTop (𝓝 0) := hbc.comp hφ.tendsto_atTop
  have hbs_φ : Filter.Tendsto
      (fun k ↦ ‖gameB hne hcomp hconv F cfg (φ k) - gameS hne hcomp hconv F cfg (φ k)‖)
      Filter.atTop (𝓝 0) := by
    have hshift : Filter.Tendsto
        (fun k ↦ B * ‖gameS hne hcomp hconv F cfg (φ (k + 1)) -
          gameSPrev hne hcomp hconv F cfg (φ (k + 1))‖)
        Filter.atTop (𝓝 0) := by
      have hpos : ∀ k : ℕ, 1 ≤ φ (k + 1) := fun k ↦
        Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le (φ 0)) (hφ (Nat.succ_pos k)))
      have hφ_sub : Filter.Tendsto (fun k ↦ φ (k + 1) - 1) Filter.atTop Filter.atTop :=
        (Filter.tendsto_sub_atTop_nat 1).comp
          (hφ.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hlim := tendsto_const_nhds (x := B).mul (hstep.comp hφ_sub)
      rw [mul_zero] at hlim
      refine hlim.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      set m := φ (k + 1) - 1
      have hm : m + 1 = φ (k + 1) := Nat.sub_add_cancel (hpos k)
      rw [← hm, gameSPrev_succ]
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp (squeeze_zero (fun _ ↦ norm_nonneg _) ?_ hshift)
    intro k
    rw [gameB_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB (φ (k + 1))) (norm_nonneg _)
  have hcs_φ : Filter.Tendsto
      (fun k ↦ ‖gameC hne hcomp hconv F cfg (φ k) - gameS hne hcomp hconv F cfg (φ k)‖)
      Filter.atTop (𝓝 0) := by
    have hsum := hbc_φ.add hbs_φ
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
    calc ‖gameC hne hcomp hconv F cfg (φ k) - gameS hne hcomp hconv F cfg (φ k)‖
        ≤ ‖gameC hne hcomp hconv F cfg (φ k) - gameB hne hcomp hconv F cfg (φ k)‖ +
            ‖gameB hne hcomp hconv F cfg (φ k) - gameS hne hcomp hconv F cfg (φ k)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)‖ +
            ‖gameB hne hcomp hconv F cfg (φ k) - gameS hne hcomp hconv F cfg (φ k)‖ := by
          rw [norm_sub_rev]
  have hweak_b : Filter.Tendsto
      (fun k ↦ toWeakSpace ℝ E (gameB hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 (toWeakSpace ℝ E sTilde)) :=
    tendsto_toWeakSpace_of_sub_norm_zero hweak hbs_φ
  have hweak_c : Filter.Tendsto
      (fun k ↦ toWeakSpace ℝ E (gameC hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 (toWeakSpace ℝ E sTilde)) :=
    tendsto_toWeakSpace_of_sub_norm_zero hweak hcs_φ
  -- Step 1: `sTilde ∈ K` using metric projection onto `K`.
  have hsTilde_mem : sTilde ∈ K := by
    set p := GameTheory.hilbertProjection K hne hcomp hconv sTilde
    have hp_mem : p ∈ K := GameTheory.hilbertProjection_mem K hne hcomp hconv sTilde
    have hproj_ge : ∀ k : ℕ, 0 ≤ inner ℝ (sTilde - p) (p - gameC hne hcomp hconv F cfg (φ k)) :=
      fun k ↦ ((eq_hilbertProjection_iff_ge hne hcomp hconv).mp rfl).2 _
        (gameC_mem hne hcomp hconv F cfg (φ k))
    have hinner_c := tendsto_inner_of_tendsto_toWeakSpace hweak_c (sTilde - p)
    have hlim_proj : Filter.Tendsto
        (fun k ↦ inner ℝ (sTilde - p) (p - gameC hne hcomp hconv F cfg (φ k)))
        Filter.atTop (𝓝 (inner ℝ (sTilde - p) (p - sTilde))) := by
      have h1 := tendsto_const_nhds (x := inner ℝ (sTilde - p) p).sub hinner_c
      rw [← inner_sub_right] at h1
      refine h1.congr fun k ↦ ?_
      rw [inner_sub_right]
    have hle0 : 0 ≤ inner ℝ (sTilde - p) (p - sTilde) := ge_of_tendsto' hlim_proj hproj_ge
    have hneg : p - sTilde = -(sTilde - p) := by abel
    rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at hle0
    have hnorm0 : ‖sTilde - p‖ = 0 := by nlinarith [norm_nonneg (sTilde - p)]
    have heq : sTilde = p := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rwa [heq]
  -- Step 2: Minty condition `∀ x ∈ K, 0 ≤ inner ℝ (F x) (x - sTilde)` (Eqs. (445)–(451)).
  refine (isVariationalInequalitySol_iff_minty hconv
    (hF.isMonotoneOperatorOn_subset K) hF.continuous.continuousOn hsTilde_mem).mpr ?_
  intro x hx
  obtain ⟨Cb, hCb⟩ := isBounded_iff_forall_norm_le.mp
    hweak_b.isBounded_range_of_toWeakSpace
  obtain ⟨Cc, hCc⟩ := isBounded_iff_forall_norm_le.mp
    hweak_c.isBounded_range_of_toWeakSpace
  set lamMin : ℝ := min cfg.lam₀ (cfg.μ / L)
  have hlamMin_pos : 0 < lamMin := lt_min hlam₀ (div_pos hμ hF.pos)
  have hterm1_lim : Filter.Tendsto
      (fun k ↦ (gameLam hne hcomp hconv F cfg (φ k))⁻¹ *
        inner ℝ (gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k))
          (gameC hne hcomp hconv F cfg (φ k) - x))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ lamMin⁻¹ *
        (‖gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)‖ *
          (max Cc 0 + ‖x‖))) (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      have hlam_k := min_le_gameLam hne hcomp hconv hF.pos hF.norm_sub_le hμ hζ_nn (φ k)
      have hinv_nn : 0 ≤ (gameLam hne hcomp hconv F cfg (φ k))⁻¹ :=
        inv_nonneg.mpr (hlamMin_pos.trans_le hlam_k).le
      have hinv_le : (gameLam hne hcomp hconv F cfg (φ k))⁻¹ ≤ lamMin⁻¹ :=
        inv_anti₀ hlamMin_pos hlam_k
      rw [abs_of_nonneg hinv_nn]
      have hcx : ‖gameC hne hcomp hconv F cfg (φ k) - x‖ ≤ max Cc 0 + ‖x‖ :=
        (norm_sub_le _ _).trans
          (add_le_add ((hCc _ ⟨k, rfl⟩).trans (le_max_left Cc 0)) le_rfl)
      have hinner_le : |inner ℝ (gameB hne hcomp hconv F cfg (φ k) -
          gameC hne hcomp hconv F cfg (φ k)) (gameC hne hcomp hconv F cfg (φ k) - x)| ≤
          ‖gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)‖ *
            (max Cc 0 + ‖x‖) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hcx (norm_nonneg _))
      exact mul_le_mul hinv_le hinner_le (abs_nonneg _) (inv_nonneg.mpr hlamMin_pos.le)
    · simpa only [zero_mul, mul_zero] using
        tendsto_const_nhds.mul (hbc_φ.mul_const (max Cc 0 + ‖x‖))
  have hterm2_lim : Filter.Tendsto
      (fun k ↦ inner ℝ (F (gameB hne hcomp hconv F cfg (φ k)))
        (gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k ↦ (‖F 0‖ + L * max Cb 0) *
        ‖gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)‖)
      (fun k ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      have hFb : ‖F (gameB hne hcomp hconv F cfg (φ k))‖ ≤ ‖F 0‖ + L * max Cb 0 := by
        have h1 : ‖F (gameB hne hcomp hconv F cfg (φ k))‖ ≤
            ‖F 0‖ + ‖F (gameB hne hcomp hconv F cfg (φ k)) - F 0‖ := by
          simpa using norm_add_le (F 0) (F (gameB hne hcomp hconv F cfg (φ k)) - F 0)
        have h2 := hF.norm_sub_le (gameB hne hcomp hconv F cfg (φ k)) 0
        rw [sub_zero] at h2
        have h3 := mul_le_mul_of_nonneg_left
          ((hCb _ ⟨k, rfl⟩).trans (le_max_left Cb 0)) hF.pos.le
        linarith
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hFb (norm_nonneg _))
    · simpa only [mul_zero] using tendsto_const_nhds.mul hbc_φ
  have hterm3_lim : Filter.Tendsto
      (fun k ↦ inner ℝ (F x) (x - gameB hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 (inner ℝ (F x) (x - sTilde))) := by
    have h1 := tendsto_const_nhds (x := inner ℝ (F x) x).sub
      (tendsto_inner_of_tendsto_toWeakSpace hweak_b (F x))
    rw [← inner_sub_right] at h1
    refine h1.congr fun k ↦ ?_
    rw [inner_sub_right]
  have hsum_lim : Filter.Tendsto
      (fun k ↦ (gameLam hne hcomp hconv F cfg (φ k))⁻¹ *
        inner ℝ (gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k))
          (gameC hne hcomp hconv F cfg (φ k) - x) +
        inner ℝ (F (gameB hne hcomp hconv F cfg (φ k)))
          (gameB hne hcomp hconv F cfg (φ k) - gameC hne hcomp hconv F cfg (φ k)) +
        inner ℝ (F x) (x - gameB hne hcomp hconv F cfg (φ k)))
      Filter.atTop (𝓝 (inner ℝ (F x) (x - sTilde))) := by
    simpa only [zero_add] using (hterm1_lim.add hterm2_lim).add hterm3_lim
  refine ge_of_tendsto' hsum_lim fun k ↦ ?_
  set n := φ k
  set b := gameB hne hcomp hconv F cfg n
  set c := gameC hne hcomp hconv F cfg n
  set lam := gameLam hne hcomp hconv F cfg n
  have hlam_pos : 0 < lam := gameLam_pos hne hcomp hconv hF.pos hF.norm_sub_le hlam₀ hμ hζ_nn n
  have hproj : 0 ≤ inner ℝ (b - lam • F b - c) (c - x) :=
    ((eq_hilbertProjection_iff_ge hne hcomp hconv).mp rfl).2 x hx
  have hmono : inner ℝ (F b) (x - b) ≤ inner ℝ (F x) (x - b) := by
    have hm := hF.isMonotoneOperatorOn x trivial b trivial
    rw [inner_sub_left] at hm
    linarith
  have hsplit : inner ℝ (b - lam • F b - c) (c - x) =
      inner ℝ (b - c) (c - x) + lam * inner ℝ (F b) (b - c) + lam * inner ℝ (F b) (x - b) := by
    have hv1 : b - lam • F b - c = (b - c) - lam • F b := by abel
    have hv2 : c - x = (c - b) + (b - x) := by abel
    have hv3 : c - b = -(b - c) := by abel
    have hv4 : b - x = -(x - b) := by abel
    simp only [hv1, inner_sub_left, real_inner_smul_left, hv2, inner_add_right,
      hv3, hv4, inner_neg_right]
    ring
  have hbound : 0 ≤ inner ℝ (b - c) (c - x) + lam * inner ℝ (F b) (b - c) +
      lam * inner ℝ (F x) (x - b) := by
    have hmul := mul_le_mul_of_nonneg_left hmono hlam_pos.le
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hlam_pos.le)
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hrew_div : lam⁻¹ * (inner ℝ (b - c) (c - x) + lam * inner ℝ (F b) (b - c) +
      lam * inner ℝ (F x) (x - b)) =
      lam⁻¹ * inner ℝ (b - c) (c - x) + inner ℝ (F b) (b - c) + inner ℝ (F x) (x - b) := by
    field_simp [hlam_ne]
  linarith

/-- **Repaired Theorem 3.5 (`\label{thmres}`, weak convergence in Hilbert spaces)**: in any real
Hilbert space `E`, under Assumptions 1 and 2 and the parameter conditions of Repaired Lemma 3.4,
the sequence `{sₙ}` generated by Algorithm 1 (GAME) converges weakly to a solution
`sTilde ∈ VI(K, F)`. -/
theorem tendsto_toWeakSpace_gameS [CompleteSpace E] {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : E → E} {L : ℝ} (hF : Assumption1 F L)
    (hVI : Assumption2 K F) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ)) :
    ∃ sTilde : E, GameTheory.IsVariationalInequalitySol K F sTilde ∧
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ E (gameS hne hcomp hconv F cfg n))
        Filter.atTop (𝓝 (toWeakSpace ℝ E sTilde)) := by
  obtain ⟨s₀Star, hs₀Star⟩ := hVI
  obtain ⟨M, hM⟩ := bddAbove_range_norm_gameS_sub_sq hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hs₀Star
  have hbdd : Bornology.IsBounded (Set.range (gameS hne hcomp hconv F cfg)) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨‖s₀Star‖ + Real.sqrt (max M 0), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsq : ‖gameS hne hcomp hconv F cfg n - s₀Star‖ ≤ Real.sqrt (max M 0) := by
      have h1 : ‖gameS hne hcomp hconv F cfg n - s₀Star‖ ^ 2 ≤ max M 0 :=
        (hM ⟨n, rfl⟩).trans (le_max_left M 0)
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt h1
    calc ‖gameS hne hcomp hconv F cfg n‖
        ≤ ‖s₀Star‖ + ‖gameS hne hcomp hconv F cfg n - s₀Star‖ := by
          simpa using norm_add_le s₀Star (gameS hne hcomp hconv F cfg n - s₀Star)
      _ ≤ ‖s₀Star‖ + Real.sqrt (max M 0) := add_le_add le_rfl hsq
  have hβ_bdd : ∃ B : ℝ, ∀ n : ℕ, |cfg.β n| ≤ B := by
    refine ⟨αBar, fun n ↦ ?_⟩
    rw [abs_of_nonneg (hαβ n).1]
    exact (hαβ n).2.1.trans (hαβ n).2.2
  have hbc := tendsto_norm_gameB_sub_gameC_zero hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hs₀Star
  have hstep := tendsto_norm_gameS_succ_sub_zero hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hs₀Star
  obtain ⟨sTilde, φ, hφ, hweak_φ⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hbdd
  have hsTilde : GameTheory.IsVariationalInequalitySol K F sTilde :=
    viSol_of_tendsto_toWeakSpace_subseq hne hcomp hconv hF hμ_pos hlam₀ hζ_nn hβ_bdd
      hφ hweak_φ hbc hstep
  refine ⟨sTilde, hsTilde, tendsto_toWeakSpace_of_isBounded_of_subseq_eq hbdd ?_⟩
  intro ψ hψ z hweak_ψ
  have hz : GameTheory.IsVariationalInequalitySol K F z :=
    viSol_of_tendsto_toWeakSpace_subseq hne hcomp hconv hF hμ_pos hlam₀ hζ_nn hβ_bdd
      hψ hweak_ψ hbc hstep
  by_contra hne_z
  obtain ⟨r₁, _, hr₁⟩ := tendsto_norm_gameS_sub hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hsTilde
  obtain ⟨r₂, _, hr₂⟩ := tendsto_norm_gameS_sub hne hcomp hconv hF hμ_pos hμ_lt
    hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar hz
  have hopial : NormedSpace.HasOpialShifted ℝ E :=
    NormedSpace.HasUniformOpial.toHasOpialShifted
  have hlt1 : Filter.liminf ((fun n ↦ ‖gameS hne hcomp hconv F cfg n - sTilde‖) ∘ φ) Filter.atTop <
      Filter.liminf ((fun n ↦ ‖gameS hne hcomp hconv F cfg n - z‖) ∘ φ) Filter.atTop :=
    hopial.liminf_sub_lt_liminf_sub hweak_φ hne_z
  have hlt2 : Filter.liminf ((fun n ↦ ‖gameS hne hcomp hconv F cfg n - z‖) ∘ ψ) Filter.atTop <
      Filter.liminf ((fun n ↦ ‖gameS hne hcomp hconv F cfg n - sTilde‖) ∘ ψ) Filter.atTop :=
    hopial.liminf_sub_lt_liminf_sub hweak_ψ (Ne.symm hne_z)
  rw [(hr₁.comp hφ.tendsto_atTop).liminf_eq, (hr₂.comp hφ.tendsto_atTop).liminf_eq] at hlt1
  rw [(hr₂.comp hψ.tendsto_atTop).liminf_eq, (hr₁.comp hψ.tendsto_atTop).liminf_eq] at hlt2
  linarith

/-- **Repaired Theorem 3.5 (strong convergence in finite dimensions)**: when `E` is
finite-dimensional over `ℝ` (such as `ℝⁿ`), the sequence `{sₙ}` generated by Algorithm 1 (GAME)
converges strongly to a variational inequality solution `sTilde ∈ VI(K, F)`. -/
theorem tendsto_gameS_of_finiteDimensional [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {F : E → E} {L : ℝ} (hF : Assumption1 F L) (hVI : Assumption2 K F)
    {cfg : GameInput E} (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {δ αBar : ℝ} (hδ : 2 < δ) (hρ_pos : 0 < cfg.ρ) (hρ_lt : cfg.ρ < 1 / (1 + δ))
    (hα_mono : Monotone cfg.α) (hβ_mono : Monotone cfg.β)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < 1 - Real.sqrt (2 / δ)) :
    ∃ sTilde : E, GameTheory.IsVariationalInequalitySol K F sTilde ∧
      Filter.Tendsto (gameS hne hcomp hconv F cfg) Filter.atTop (𝓝 sTilde) := by
  obtain ⟨sTilde, hsTilde, hweak⟩ := tendsto_toWeakSpace_gameS hne hcomp hconv hF hVI
    hμ_pos hμ_lt hlam₀ hζ_nn hζ_sum hδ hρ_pos hρ_lt hα_mono hβ_mono hαβ hαBar
  exact ⟨sTilde, hsTilde,
    MonotoneOperator.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hweak⟩

end WeakAndStrongConvergence

/-! ### Repaired Theorem 3.6: R-Linear Convergence under Strong Pseudomonotonicity -/

section RLinearConvergence

/-- Rate constant `ε = min ((1 - μ ^ 2) / 2) (μ * κ / L)` in Theorem 3.6 (line 462). -/
@[expose] noncomputable def linearRateEps (μ κ L : ℝ) : ℝ :=
  min ((1 - μ ^ 2) / 2) (μ * κ / L)

/-- Definitional unfolding of `linearRateEps`. -/
lemma linearRateEps_def (μ κ L : ℝ) :
    linearRateEps μ κ L = min ((1 - μ ^ 2) / 2) (μ * κ / L) := rfl

/-- Pointwise evaluation formula for `linearRateEps`. -/
@[simp, grind =]
lemma linearRateEps_apply (μ κ L : ℝ) :
    linearRateEps μ κ L = min ((1 - μ ^ 2) / 2) (μ * κ / L) := rfl

private lemma linearRateEps_pos {μ κ L : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1)
    (hκ : 0 < κ) (hL : 0 < L) : 0 < linearRateEps μ κ L := by
  rw [linearRateEps_apply]
  refine lt_min ?_ (div_pos (mul_pos hμ_pos hκ) hL)
  have h1 : 0 < 1 - μ ^ 2 := by nlinarith
  linarith

private lemma linearRateEps_lt_one {μ κ L : ℝ} (hμ_pos : 0 < μ) (hμ_lt : μ < 1) :
    linearRateEps μ κ L < 1 := by
  have hmin : linearRateEps μ κ L ≤ (1 - μ ^ 2) / 2 := by
    rw [linearRateEps_apply]; exact min_le_left _ _
  have h1 : 0 < 1 - μ ^ 2 := by nlinarith
  linarith [sq_nonneg μ]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Repaired Theorem 3.6 (extragradient contraction under strong pseudomonotonicity, Eq. (478))**:
when `F` is `κ`-strongly pseudomonotone and `L`-Lipschitz (`0 < L`), with
`ε = min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)` (which equals
`linearRateEps cfg.μ κ L / 2` whenever `cfg.μ / L ≤ cfg.lam₀`), there exists `N₁ : ℕ` such
that for all `n ≥ N₁`, `‖eₙ - sStar‖² ≤ (1 - ε) * ‖bₙ - sStar‖²`. -/
theorem norm_gameE_sub_sq_le_one_sub_mul_norm_gameB {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : E → E} {κ L : ℝ}
    (hsp : IsStronglyPseudomonotoneOn Set.univ κ F) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁,
      ‖gameE hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
        (1 - min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)) *
          ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 := by
  have hκ : 0 < κ := hsp.1
  have hε0_pos : 0 < linearRateEps cfg.μ κ L := linearRateEps_pos hμ_pos hμ_lt hκ hL
  set ε : ℝ := min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hε0_pos) (by positivity)
  obtain ⟨lam, hlam_mem, hlam_lim⟩ :=
    exists_tendsto_gameLam hne hcomp hconv hL hlip hμ_pos hζ_nn hζ_sum
  have hlam_pos : 0 < lam := lt_of_lt_of_le (lt_min hlam₀ (div_pos hμ_pos hL)) hlam_mem.1
  have h1μ_pos : 0 < 1 - cfg.μ ^ 2 := by nlinarith
  have hcoef1_lim : Filter.Tendsto
      (fun n ↦ 1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
        gameLam hne hcomp hconv F cfg (n + 1) ^ 2)
      Filter.atTop (𝓝 (1 - cfg.μ ^ 2)) := by
    have hdiv := (hlam_lim.pow 2).div (((Filter.tendsto_add_atTop_iff_nat 1).mpr hlam_lim).pow 2)
      (pow_ne_zero 2 hlam_pos.ne')
    have hlim_eq : 1 - cfg.μ ^ 2 * (lam ^ 2 / lam ^ 2) = 1 - cfg.μ ^ 2 := by
      have hne2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam_pos.ne'; field_simp [hne2]
    simp_rw [mul_div_assoc, ← hlim_eq]
    exact tendsto_const_nhds.sub (hdiv.const_mul _)
  have hcoef2_lim : Filter.Tendsto (fun n ↦ 2 * κ * gameLam hne hcomp hconv F cfg n)
      Filter.atTop (𝓝 (2 * κ * lam)) := by
    simpa only [mul_assoc] using (tendsto_const_nhds (x := 2 * κ)).mul hlam_lim
  have h2ε_lt1 : 2 * ε < 1 - cfg.μ ^ 2 := by
    have h1 : 2 * ε ≤ linearRateEps cfg.μ κ L := by
      linarith [min_le_left (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)]
    have h2 : linearRateEps cfg.μ κ L ≤ (1 - cfg.μ ^ 2) / 2 := min_le_left _ _
    linarith
  have h2ε_lt2 : 2 * ε < 2 * κ * lam := by
    have h1 : 2 * ε ≤ linearRateEps cfg.μ κ L := by
      linarith [min_le_left (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)]
    have h2 : 2 * ε ≤ κ * cfg.lam₀ := by
      linarith [min_le_right (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)]
    have h3 : linearRateEps cfg.μ κ L ≤ cfg.μ * κ / L := min_le_right _ _
    rcases le_total cfg.lam₀ (cfg.μ / L) with hle | hle
    · have hmin_eq : min cfg.lam₀ (cfg.μ / L) = cfg.lam₀ := min_eq_left hle
      have hlam_ge : cfg.lam₀ ≤ lam := by simpa [hmin_eq] using hlam_mem.1
      nlinarith
    · have hmin_eq : min cfg.lam₀ (cfg.μ / L) = cfg.μ / L := min_eq_right hle
      have hlam_ge : cfg.μ / L ≤ lam := by simpa [hmin_eq] using hlam_mem.1
      have hprod : cfg.μ * κ / L ≤ κ * lam := by
        rw [div_le_iff₀ hL]
        have hmul := mul_le_mul_of_nonneg_left hlam_ge hL.le
        have hL_ne : L ≠ 0 := hL.ne'
        have hrew : L * (cfg.μ / L) = cfg.μ := by field_simp [hL_ne]
        nlinarith
      nlinarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.1 hcoef1_lim).1 (2 * ε) h2ε_lt1).and
      ((tendsto_order.1 hcoef2_lim).1 (2 * ε) h2ε_lt2))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  obtain ⟨hc1, hc2⟩ := hN₁ n hn
  have hbase := norm_gameE_sub_sq_le_sub_two_inner hne hcomp hconv hL hlip hlam₀ hμ_pos hζ_nn
    hsol.mem n
  have hlam_n := gameLam_pos hne hcomp hconv hL hlip hlam₀ hμ_pos hζ_nn n
  have hsp_n : κ * ‖sStar - gameC hne hcomp hconv F cfg n‖ ^ 2 ≤
      inner ℝ (F (gameC hne hcomp hconv F cfg n)) (gameC hne hcomp hconv F cfg n - sStar) :=
    hsp.2 sStar trivial (gameC hne hcomp hconv F cfg n) trivial
      (hsol.inner_nonneg (gameC_mem hne hcomp hconv F cfg n))
  rw [norm_sub_rev sStar] at hsp_n
  have htri_sq : ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      2 * ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 +
        2 * ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 :=
    norm_sub_sq_le_two_mul_add _ (gameC hne hcomp hconv F cfg n) _
  have h1 : 2 * ε * ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 ≤
      (1 - cfg.μ ^ 2 * gameLam hne hcomp hconv F cfg n ^ 2 /
        gameLam hne hcomp hconv F cfg (n + 1) ^ 2) *
        ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hc1.le (sq_nonneg _)
  have h2 : 2 * ε * ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      2 * gameLam hne hcomp hconv F cfg n *
        inner ℝ (F (gameC hne hcomp hconv F cfg n)) (gameC hne hcomp hconv F cfg n - sStar) := by
    have ha : 2 * ε * ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
        2 * κ * gameLam hne hcomp hconv F cfg n *
          ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc2.le (sq_nonneg _)
    have hb : 2 * κ * gameLam hne hcomp hconv F cfg n *
        ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
        2 * gameLam hne hcomp hconv F cfg n *
          inner ℝ (F (gameC hne hcomp hconv F cfg n)) (gameC hne hcomp hconv F cfg n - sStar) := by
      have hm := mul_le_mul_of_nonneg_left hsp_n
        (by positivity : 0 ≤ 2 * gameLam hne hcomp hconv F cfg n)
      linarith [show 2 * gameLam hne hcomp hconv F cfg n *
          (κ * ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2) =
          2 * κ * gameLam hne hcomp hconv F cfg n *
            ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 by ring]
    linarith
  have hmul_ε : ε * ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      2 * ε * ‖gameB hne hcomp hconv F cfg n - gameC hne hcomp hconv F cfg n‖ ^ 2 +
        2 * ε * ‖gameC hne hcomp hconv F cfg n - sStar‖ ^ 2 := by
    nlinarith [hε_pos]
  linarith [show (1 - ε) * ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 =
    ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 -
      ε * ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2 by ring]

/-- **Repaired Theorem 3.6 (coupled Lyapunov Q-linear contraction, Eqs. (482)–(514))**:
whenever `0 < ρ < 1 / 2`, `0 ≤ βₙ ≤ αₙ ≤ αBar < min ((1 - 2 * ρ) / (1 - ρ)) (min (ρ / (1 - ρ))
(ρ * ε / (1 - ρ * ε)))`, and `‖eₙ - sStar‖² ≤ (1 - ε) * ‖bₙ - sStar‖²` for `n ≥ N₁`, there
exists `q ∈ (0, 1)` such that for all `n ≥ N₁`,
`‖sₙ₊₁ - sStar‖² + ‖sₙ₊₁ - sₙ‖² ≤ q * (‖sₙ - sStar‖² + ‖sₙ - sₙ₋₁‖²)`. -/
theorem norm_gameS_succ_sub_sq_add_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (F : E → E) {cfg : GameInput E}
    (hρ_pos : 0 < cfg.ρ) (hρ_half : cfg.ρ < 1 / 2)
    {ε αBar : ℝ} (hε_lt : ε < 1)
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < min ((1 - 2 * cfg.ρ) / (1 - cfg.ρ))
      (min (cfg.ρ / (1 - cfg.ρ)) (cfg.ρ * ε / (1 - cfg.ρ * ε))))
    {sStar : E} {N₁ : ℕ}
    (he_contr : ∀ n ≥ N₁, ‖gameE hne hcomp hconv F cfg n - sStar‖ ^ 2 ≤
      (1 - ε) * ‖gameB hne hcomp hconv F cfg n - sStar‖ ^ 2) :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ n ≥ N₁,
      ‖gameS hne hcomp hconv F cfg (n + 1) - sStar‖ ^ 2 +
          ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖ ^ 2 ≤
        q * (‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 +
          ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2) := by
  have h1ρ_pos : 0 < 1 - cfg.ρ := by linarith
  have h1ρε_pos : 0 < 1 - cfg.ρ * ε := by nlinarith
  have hαBar_b1 : αBar < (1 - 2 * cfg.ρ) / (1 - cfg.ρ) :=
    lt_of_lt_of_le hαBar (min_le_left _ _)
  have hαBar_b2 : αBar < cfg.ρ / (1 - cfg.ρ) :=
    lt_of_lt_of_le hαBar ((min_le_right _ _).trans (min_le_left _ _))
  have hαBar_b3 : αBar < cfg.ρ * ε / (1 - cfg.ρ * ε) :=
    lt_of_lt_of_le hαBar ((min_le_right _ _).trans (min_le_right _ _))
  have hαBar_nn : 0 ≤ αBar := le_trans (hαβ 0).1 ((hαβ 0).2.1.trans (hαβ 0).2.2)
  have hαBar_lt_one : αBar < 1 := by
    have hmul := (lt_div_iff₀ h1ρ_pos).mp hαBar_b2
    nlinarith
  set q : ℝ := (1 - cfg.ρ * ε) * (1 + αBar)
  have hq_pos : 0 < q := mul_pos h1ρε_pos (by linarith)
  have hq_lt_one : q < 1 := by
    have hmul := (lt_div_iff₀ h1ρε_pos).mp hαBar_b3
    dsimp only [q]; linarith
  refine ⟨q, ⟨hq_pos, hq_lt_one⟩, fun n hn ↦ ?_⟩
  obtain ⟨hb_nn, hba, ha_le⟩ := hαβ n
  have ha_nn : 0 ≤ cfg.α n := hb_nn.trans hba
  have ha_lt_one : cfg.α n < 1 := lt_of_le_of_lt ha_le hαBar_lt_one
  have hb_lt_one : cfg.β n < 1 := lt_of_le_of_lt (hba.trans ha_le) hαBar_lt_one
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hcoef_d1 : 1 ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) := by
    have h1 : 1 - αBar ≤ 1 - cfg.α n := sub_le_sub_left ha_le 1
    have h2 : cfg.ρ < (1 - cfg.ρ) * (1 - αBar) := by
      have hmul := (lt_div_iff₀ h1ρ_pos).mp hαBar_b1
      linarith
    have h3 : 1 ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - αBar) := by
      rw [div_mul_eq_mul_div, one_le_div hρ_pos]; linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h1 (div_nonneg h1ρ_pos.le hρ_pos.le))
  set D0 := ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2
  set Dm := ‖gameSPrev hne hcomp hconv F cfg n - sStar‖ ^ 2
  set d0 := ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2
  set d1 := ‖gameS hne hcomp hconv F cfg (n + 1) - gameS hne hcomp hconv F cfg n‖ ^ 2
  have hs_eq := norm_gameS_succ_sub_sq_eq hne hcomp hconv F hρ_pos sStar n
  have ha_eq := norm_gameA_sub_sq hne hcomp hconv F cfg sStar n
  have hb_eq := norm_gameB_sub_sq hne hcomp hconv F cfg sStar n
  have hstep_ge := norm_gameS_succ_sub_gameA_sq_ge hne hcomp hconv F ha_nn
  have he_n := he_contr n hn
  set ξn : ℝ := (1 - cfg.ρ) * (1 + cfg.α n) + cfg.ρ * (1 - ε) * (1 + cfg.β n)
  set γn : ℝ := (1 - cfg.ρ) * (1 + cfg.α n) * cfg.α n +
    cfg.ρ * (1 - ε) * (1 + cfg.β n) * cfg.β n -
    (cfg.α n ^ 2 - cfg.α n) * ((1 - cfg.ρ) / cfg.ρ)
  have hξ_le_q : ξn ≤ q := by
    have h1 : cfg.ρ * (1 - ε) * (1 + cfg.β n) ≤ cfg.ρ * (1 - ε) * (1 + cfg.α n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 - cfg.ρ * ε) * (1 + cfg.α n) ≤ q :=
      mul_le_mul_of_nonneg_left (by linarith) h1ρε_pos.le
    dsimp only [ξn] at h1 ⊢; linarith
  have hγ_le_ξ : γn ≤ ξn := by
    have hdiff : ξn - γn =
        (1 - cfg.α n) * (1 - cfg.ρ) * (1 - ((1 - cfg.ρ) / cfg.ρ) * cfg.α n) +
          cfg.ρ * (1 - ε) * (1 - cfg.β n ^ 2) := by
      have hρ_ne : cfg.ρ ≠ 0 := hρ_pos.ne'
      dsimp only [ξn, γn]; field_simp [hρ_ne]; ring
    have hbr : 0 ≤ 1 - ((1 - cfg.ρ) / cfg.ρ) * cfg.α n := by
      have h1 : ((1 - cfg.ρ) / cfg.ρ) * cfg.α n ≤ ((1 - cfg.ρ) / cfg.ρ) * αBar :=
        mul_le_mul_of_nonneg_left ha_le (div_nonneg h1ρ_pos.le hρ_pos.le)
      have h2 : ((1 - cfg.ρ) / cfg.ρ) * αBar < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hρ_pos]
        have hmul := (lt_div_iff₀ h1ρ_pos).mp hαBar_b2
        linarith
      linarith
    have ht1 : 0 ≤ (1 - cfg.α n) * (1 - cfg.ρ) * (1 - ((1 - cfg.ρ) / cfg.ρ) * cfg.α n) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ha_lt_one.le) h1ρ_pos.le) hbr
    have ht2 : 0 ≤ cfg.ρ * (1 - ε) * (1 - cfg.β n ^ 2) :=
      mul_nonneg (mul_nonneg hρ_pos.le h1ε_pos.le) (by nlinarith)
    linarith
  have h_s5 : ‖gameS hne hcomp hconv F cfg (n + 1) - sStar‖ ^ 2 +
      ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d1 ≤ ξn * D0 + γn * d0 := by
    have he_mul := mul_le_mul_of_nonneg_left he_n hρ_pos.le
    have hstep_mul := mul_le_mul_of_nonneg_left hstep_ge (div_nonneg h1ρ_pos.le hρ_pos.le)
    have hDm_nn : 0 ≤ ((1 - cfg.ρ) * cfg.α n + cfg.ρ * (1 - ε) * cfg.β n) * Dm := by
      have hc : 0 ≤ (1 - cfg.ρ) * cfg.α n + cfg.ρ * (1 - ε) * cfg.β n :=
        add_nonneg (mul_nonneg h1ρ_pos.le ha_nn)
          (mul_nonneg (mul_nonneg hρ_pos.le h1ε_pos.le) hb_nn)
      exact mul_nonneg hc (sq_nonneg _)
    have hid :
        (1 - cfg.ρ) * ((1 + cfg.α n) * D0 - cfg.α n * Dm + cfg.α n * (1 + cfg.α n) * d0) +
            cfg.ρ * (1 - ε) *
              ((1 + cfg.β n) * D0 - cfg.β n * Dm + cfg.β n * (1 + cfg.β n) * d0) -
            ((1 - cfg.ρ) / cfg.ρ) * ((1 - cfg.α n) * d1 + (cfg.α n ^ 2 - cfg.α n) * d0) +
            ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d1 +
            ((1 - cfg.ρ) * cfg.α n + cfg.ρ * (1 - ε) * cfg.β n) * Dm =
          ξn * D0 + γn * d0 := by
      dsimp only [ξn, γn]; ring
    dsimp only [D0, Dm, d0, d1] at *
    rw [ha_eq] at hs_eq
    rw [hb_eq] at he_mul
    linarith
  have h1 : d1 ≤ ((1 - cfg.ρ) / cfg.ρ) * (1 - cfg.α n) * d1 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef_d1 (sq_nonneg _)
  have h2 : ξn * D0 + γn * d0 ≤ q * (D0 + d0) := by
    have hD0 : ξn * D0 ≤ q * D0 := mul_le_mul_of_nonneg_right hξ_le_q (sq_nonneg _)
    have hd0 : γn * d0 ≤ q * d0 := mul_le_mul_of_nonneg_right (hγ_le_ξ.trans hξ_le_q) (sq_nonneg _)
    linarith
  dsimp only [D0, d0, d1] at *
  linarith

/-- **Repaired Theorem 3.6 (R-linear convergence)**: when `F` is `κ`-strongly pseudomonotone and
`L`-Lipschitz (`0 < L`), `0 < ρ < 1 / 2`, and `0 ≤ βₙ ≤ αₙ ≤ αBar < min ((1 - 2 * ρ) / (1 - ρ))
(min (ρ / (1 - ρ)) (ρ * ε / (1 - ρ * ε)))` with
`ε = min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)`, the sequence `{sₙ}` generated by
Algorithm 1 (GAME) converges R-linearly to `sStar ∈ VI(K, F)`. -/
theorem convergesRLinearlyToPaper_gameS {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {F : E → E} {κ L : ℝ}
    (hsp : IsStronglyPseudomonotoneOn Set.univ κ F) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    (hρ_pos : 0 < cfg.ρ) (hρ_half : cfg.ρ < 1 / 2) {αBar : ℝ}
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < min ((1 - 2 * cfg.ρ) / (1 - cfg.ρ))
      (min (cfg.ρ / (1 - cfg.ρ))
        (cfg.ρ * min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2) /
          (1 - cfg.ρ * min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)))))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    ConvergesRLinearlyToPaper (gameS hne hcomp hconv F cfg) sStar := by
  have hκ : 0 < κ := hsp.1
  have hε0_pos : 0 < linearRateEps cfg.μ κ L := linearRateEps_pos hμ_pos hμ_lt hκ hL
  have hε0_lt : linearRateEps cfg.μ κ L < 1 := linearRateEps_lt_one hμ_pos hμ_lt
  set ε : ℝ := min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨N₁, he_contr⟩ := norm_gameE_sub_sq_le_one_sub_mul_norm_gameB hne hcomp hconv
    hsp hL hlip hμ_pos hμ_lt hlam₀ hζ_nn hζ_sum hsol
  obtain ⟨q, hq, hstep_q⟩ := norm_gameS_succ_sub_sq_add_le hne hcomp hconv F
    hρ_pos hρ_half hε_lt hαβ hαBar he_contr
  let Φ : ℕ → ℝ := fun n ↦
    ‖gameS hne hcomp hconv F cfg n - sStar‖ ^ 2 +
      ‖gameS hne hcomp hconv F cfg n - gameSPrev hne hcomp hconv F cfg n‖ ^ 2
  have hΦ_decay : ∀ k : ℕ, Φ (N₁ + k) ≤ q ^ k * Φ N₁ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have h1 := hstep_q (N₁ + m) (Nat.le_add_right N₁ m)
      have h2 := mul_le_mul_of_nonneg_left ih hq.1.le
      have hrew : Φ (N₁ + m + 1) ≤ q * Φ (N₁ + m) := by
        dsimp only [Φ]; rw [gameSPrev_succ]; exact h1
      rw [Nat.add_succ, pow_succ']
      linarith [show q * (q ^ m * Φ N₁) = q * q ^ m * Φ N₁ by ring]
  set α : ℝ := Real.sqrt q
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hq.1
  have hα_lt_one : α < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq.1.le hq.2
  have hΦN₁_nn : 0 ≤ Φ N₁ := by dsimp only [Φ]; positivity
  set C : ℝ := Real.sqrt (Φ N₁) + 1
  have hC_pos : 0 < C := by linarith [Real.sqrt_nonneg (Φ N₁)]
  set ρConst : ℝ := C / α ^ N₁
  have hρConst_pos : 0 < ρConst := div_pos hC_pos (pow_pos hα_pos N₁)
  refine ⟨α, ⟨hα_pos, hα_lt_one⟩, ρConst, hρConst_pos, max (N₁ + 1) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn ↦ ?_⟩
  have hn_ge : N₁ ≤ n := le_trans (Nat.le_succ N₁) ((le_max_left (N₁ + 1) 1).trans hn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn_ge
  have hsq_le : ‖gameS hne hcomp hconv F cfg (N₁ + k) - sStar‖ ^ 2 ≤ (C * α ^ k) ^ 2 := by
    have h1 : ‖gameS hne hcomp hconv F cfg (N₁ + k) - sStar‖ ^ 2 ≤ Φ (N₁ + k) :=
      le_add_of_nonneg_right (sq_nonneg _)
    have h2 : Φ (N₁ + k) ≤ q ^ k * Φ N₁ := hΦ_decay k
    have h3 : q ^ k * Φ N₁ = (Real.sqrt (Φ N₁) * α ^ k) ^ 2 := by
      have hq_eq : α ^ 2 = q := Real.sq_sqrt hq.1.le
      have hΦ_eq : Real.sqrt (Φ N₁) ^ 2 = Φ N₁ := Real.sq_sqrt hΦN₁_nn
      calc q ^ k * Φ N₁
          = (α ^ 2) ^ k * Real.sqrt (Φ N₁) ^ 2 := by rw [hq_eq, hΦ_eq]
        _ = (Real.sqrt (Φ N₁) * α ^ k) ^ 2 := by ring
    have h4 : Real.sqrt (Φ N₁) * α ^ k ≤ C * α ^ k :=
      mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (pow_nonneg hα_pos.le k)
    have h5 : (Real.sqrt (Φ N₁) * α ^ k) ^ 2 ≤ (C * α ^ k) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hα_pos.le k)) h4 2
    linarith
  have hnorm_le : ‖gameS hne hcomp hconv F cfg (N₁ + k) - sStar‖ ≤ C * α ^ k := by
    have h := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg hC_pos.le (pow_nonneg hα_pos.le k))] at h
  have hrew_pow : ρConst * α ^ (N₁ + k) = C * α ^ k := by
    have hαN_ne : α ^ N₁ ≠ 0 := (pow_pos hα_pos N₁).ne'
    dsimp only [ρConst]
    rw [pow_add]
    field_simp [hαN_ne]
  linarith

/-- **Repaired Theorem 3.6 (strong convergence)**: under the hypotheses of
`convergesRLinearlyToPaper_gameS`, `{sₙ}` converges strongly to `sStar`. -/
theorem tendsto_gameS_of_isStronglyPseudomonotoneOn {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {F : E → E} {κ L : ℝ}
    (hsp : IsStronglyPseudomonotoneOn Set.univ κ F) (hL : 0 < L)
    (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) {cfg : GameInput E}
    (hμ_pos : 0 < cfg.μ) (hμ_lt : cfg.μ < 1) (hlam₀ : 0 < cfg.lam₀)
    (hζ_nn : ∀ n : ℕ, 0 ≤ cfg.ζ n) (hζ_sum : Summable cfg.ζ)
    (hρ_pos : 0 < cfg.ρ) (hρ_half : cfg.ρ < 1 / 2) {αBar : ℝ}
    (hαβ : ∀ n : ℕ, 0 ≤ cfg.β n ∧ cfg.β n ≤ cfg.α n ∧ cfg.α n ≤ αBar)
    (hαBar : αBar < min ((1 - 2 * cfg.ρ) / (1 - cfg.ρ))
      (min (cfg.ρ / (1 - cfg.ρ))
        (cfg.ρ * min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2) /
          (1 - cfg.ρ * min (linearRateEps cfg.μ κ L / 2) (κ * cfg.lam₀ / 2)))))
    {sStar : E} (hsol : GameTheory.IsVariationalInequalitySol K F sStar) :
    Filter.Tendsto (gameS hne hcomp hconv F cfg) Filter.atTop (𝓝 sStar) :=
  (convergesRLinearlyToPaper_gameS hne hcomp hconv hsp hL hlip hμ_pos hμ_lt hlam₀
    hζ_nn hζ_sum hρ_pos hρ_half hαβ hαBar hsol).tendsto

end RLinearConvergence

/-! ### Remark 3.2: Inertial–Relaxation Trade-Off Bound -/

section Remark32

/-- Inertial upper bound function
`inertialUpperBound ρ ε = min ((1 - 2 * ρ) / (1 - ρ)) (min (ρ / (1 - ρ)) (ρ * ε / (1 - ρ * ε)))`
in Remark 3.2 (line 528). -/
@[expose] noncomputable def inertialUpperBound (ρ ε : ℝ) : ℝ :=
  min ((1 - 2 * ρ) / (1 - ρ)) (min (ρ / (1 - ρ)) (ρ * ε / (1 - ρ * ε)))

/-- Definitional unfolding of `inertialUpperBound`. -/
lemma inertialUpperBound_def (ρ ε : ℝ) :
    inertialUpperBound ρ ε =
      min ((1 - 2 * ρ) / (1 - ρ)) (min (ρ / (1 - ρ)) (ρ * ε / (1 - ρ * ε))) := rfl

/-- Pointwise evaluation formula for `inertialUpperBound`. -/
@[simp, grind =]
lemma inertialUpperBound_apply (ρ ε : ℝ) :
    inertialUpperBound ρ ε =
      min ((1 - 2 * ρ) / (1 - ρ)) (min (ρ / (1 - ρ)) (ρ * ε / (1 - ρ * ε))) := rfl

/-- **Remark 3.2 (left boundary `ρ = 0`)**: `inertialUpperBound 0 ε = 0`. -/
theorem inertialUpperBound_zero_left (ε : ℝ) : inertialUpperBound 0 ε = 0 := by
  simp

/-- **Remark 3.2 (right boundary `ρ = 1 / 2`)**: for `0 ≤ ε < 2`,
`inertialUpperBound (1 / 2) ε = 0`. -/
theorem inertialUpperBound_half {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_lt : ε < 2) :
    inertialUpperBound (1 / 2) ε = 0 := by
  rw [inertialUpperBound_apply]
  have h1 : (1 - 2 * ((1 : ℝ) / 2)) / (1 - (1 : ℝ) / 2) = 0 := by norm_num
  have h2 : (1 : ℝ) / 2 / (1 - (1 : ℝ) / 2) = 1 := by norm_num
  have h3 : 0 ≤ (1 : ℝ) / 2 * ε / (1 - (1 : ℝ) / 2 * ε) :=
    div_nonneg (by positivity) (by linarith)
  rw [h1, h2]
  exact min_eq_left (le_min zero_le_one h3)

/-- **Remark 3.2 (positivity in the interior)**: for `0 < ρ < 1 / 2` and `0 < ε < 1`,
`0 < inertialUpperBound ρ ε`. -/
theorem inertialUpperBound_pos {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) : 0 < inertialUpperBound ρ ε := by
  rw [inertialUpperBound_apply]
  have h1ρ : 0 < 1 - ρ := by linarith
  have h1ρε : 0 < 1 - ρ * ε := by nlinarith
  exact lt_min (div_pos (by linarith) h1ρ)
    (lt_min (div_pos hρ_pos h1ρ) (div_pos (mul_pos hρ_pos hε_pos) h1ρε))

/-- **Remark 3.2 (strict upper bound `< 1`)**: for `0 < ρ < 1 / 2`,
`inertialUpperBound ρ ε < 1`. -/
theorem inertialUpperBound_lt_one {ρ ε : ℝ} (hρ_pos : 0 < ρ) (hρ_half : ρ < 1 / 2) :
    inertialUpperBound ρ ε < 1 := by
  rw [inertialUpperBound_apply]
  refine lt_of_le_of_lt (min_le_left _ _) ?_
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [div_lt_one h1ρ]
  linarith

end Remark32

end Papers.arxiv_2401_15425
