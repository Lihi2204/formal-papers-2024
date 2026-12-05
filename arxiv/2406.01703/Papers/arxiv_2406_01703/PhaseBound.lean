module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.EnsembleAlg
public import Papers.arxiv_2406_01703.MonotoneInteraction
public import Papers.arxiv_2406_01703.PhaseBoundVel
public import Papers.arxiv_2406_01703.System

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-!
# Uniform-in-Time Phase Diameter Bound for Delayed Kuramoto Oscillators

This module formalizes the uniform-in-time phase-diameter bound on strongly connected digraphs
(Carty, Choi, Cicolani, and Pignotti, `arXiv:2406.01703v1`, Section 2: Lemma 2.3, Remark 2.2,
and Lemma 2.4). It builds on the structural constants and ensemble velocity estimates in
`Papers.«arxiv-2406.01703».PhaseBoundVel`.

## Main declarations

* `Papers.«arxiv-2406.01703».phaseDiam_lt_of_lemma23`: unconditional global phase-diameter
  bound $d_\theta(t) < \xi$ on $[0, \infty)$.
* `Papers.«arxiv-2406.01703».lipschitzOnWith_qTheta`, `mainStrong_ae_Ici_tau`,
  `mainStrong_ae_Ici_zero`, `rmk_main_strong_Ici_tau`, `rmk_main_strong_Ici_zero`,
  `diam_phase_small`: Rademacher almost-everywhere differential inequalities, exponential Grönwall
  bounds, and eventual quarter-circle confinement $d_\theta(t) \le d_\infty$.

## Source correspondence

* Section 2, Lemma 2.3 (`\label{Main_Strong}`): `phaseDiam_lt_of_lemma23`,
  `mainStrong_ae_Ici_tau`, `mainStrong_ae_Ici_zero`.
* Section 2, Remark 2.2 (`\label{rmk_main_strong}`): `rmk_main_strong_Ici_tau`,
  `rmk_main_strong_Ici_zero`.
* Section 2, Lemma 2.4 (`\label{diam_phase_small}`): `diam_phase_small`.
  (See `README.md`, `## Formalization Notes`, for the $[\tau, \infty)$ vs. $[0, \infty)$
  initial-interval
  distinction in Lemma 2.3.)
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset MeasureTheory Metric Real Set
open scoped NNReal Topology

section GlobalPhaseBound

private lemma cos_Rωτ_pos {Rωτ : ℝ} (hRωτ_nn : 0 ≤ Rωτ) (hRωτ_lt : Rωτ < Real.pi / 4) :
    0 < Real.cos Rωτ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma initPhaseDiam_congr {N : ℕ} {f g : Fin N → ℝ → ℝ} {τ : ℝ}
    (h : ∀ k, Set.EqOn (f k) (g k) (Set.Icc (-τ) 0)) :
    initPhaseDiam f τ = initPhaseDiam g τ := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    rw [initPhaseDiam_def, initPhaseDiam_def]
    apply le_antisymm <;> refine Finset.sup'_le _ _ fun q hq => ?_
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ hq)
      exact congrArg sSup (Set.image_congr fun ⟨s, t⟩ ⟨hs, ht⟩ => by rw [h q.1 hs, h q.2 ht])
    · refine le_trans (le_of_eq ?_) (Finset.le_sup' _ hq)
      exact congrArg sSup (Set.image_congr fun ⟨s, t⟩ ⟨hs, ht⟩ => by rw [h q.1 hs, h q.2 ht])
  · have hN0 : N = 0 := by omega
    subst hN0
    rw [initPhaseDiam_zero_dim, initPhaseDiam_zero_dim]

private lemma qTheta_le_gronwallBound_on_Icc {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ξ η a b : ℝ} (ha : 0 ≤ a)
    (hphase : ∀ t ∈ Set.Ico a b, phaseDiam θ t < ξ)
    (hdelay_sub : ∀ t ∈ Set.Ico a b, ∀ i j,
      |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat)
    (hξ_pos : 0 < ξ) (hξ : ξ < Real.pi) (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4) :
    ∀ t ∈ Set.Icc a b,
      qFunc η (fun i => θ i t) ≤
        qFunc η (fun i => θ i a) *
            Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - a)) +
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat))) *
            (1 - Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - a))) := by
  let Rω := velBound Ω κ
  let τ := maxDelay τMat
  let A := natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ)
  let B := 2 * κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)
  let qTheta : ℝ → ℝ := fun t => qFunc η (fun i => θ i t)
  have hcont : ContinuousOn qTheta (Set.Icc a b) :=
    (continuousOn_qTheta η hsol.continuousOn).mono fun t ht => by
      simp only [Set.mem_Icc, Set.mem_Ici] at ht ⊢
      linarith [maxDelay_nonneg hτ]
  have hdini :
      ∀ x ∈ Set.Ico a b, ∀ r, A - B * qTheta x < r →
        ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (qTheta z - qTheta x) < r := by
    intro x hx r hr
    let zSeq : ℕ → ℝ := fun n => x + 1 / ((n : ℝ) + 1)
    choose σSeq hσSeq using fun n => exists_perm_monotone (fun i => θ i (zSeq n))
    obtain ⟨σ, hσ_inf⟩ := Finite.exists_infinite_fiber σSeq
    have hfreq : ∃ᶠ n in atTop, σSeq n = σ := by
      refine Filter.frequently_atTop.mpr fun M => ?_
      by_contra! hno
      have hfin : (σSeq ⁻¹' {σ}).Finite :=
        (Set.finite_lt_nat M).subset fun n hn => by
          change n < M
          by_contra hlt
          exact hno n (Nat.le_of_not_lt hlt) hn
      have _ : Infinite (σSeq ⁻¹' {σ}) := hσ_inf
      exact (Set.finite_coe_iff.mpr hfin).false
    have hz_nhds : Tendsto zSeq atTop (𝓝 x) := by
      have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [zSeq] using tendsto_const_nhds.add hzero
    have hz_tend : Tendsto zSeq atTop (𝓝[>] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_nhds
        (Eventually.of_forall fun n => by
          change x < x + 1 / ((n : ℝ) + 1)
          exact lt_add_of_pos_right x (div_pos zero_lt_one (by positivity)))
    have hz_Ici : Tendsto zSeq atTop (𝓝[Set.Ici (-τ)] x) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_nhds
        (Eventually.of_forall fun n => by
          simp only [Set.mem_Ici]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one (by positivity)
          linarith [hx.1, maxDelay_nonneg hτ])
    have hmono_x : Monotone (fun k => θ (σ k) x) := by
      intro k₁ k₂ hk
      have hx_mem : x ∈ Set.Ici (-τ) := by
        simp only [Set.mem_Ici]
        linarith [hx.1, maxDelay_nonneg hτ]
      have h1 := (hsol.continuousOn (σ k₁) x hx_mem).tendsto.comp hz_Ici
      have h2 := (hsol.continuousOn (σ k₂) x hx_mem).tendsto.comp hz_Ici
      by_contra! hlt
      obtain ⟨n, hn_eq, hn_lt⟩ := (hfreq.and_eventually (h2.eventually_lt h1 hlt)).exists
      exact absurd (hσSeq n hk) (by rw [hn_eq]; exact not_le.mpr hn_lt)
    have hpt := pointwise_permQ_rightVel_le hN hG Ω hκ.le τMat θ σ x hmono_x
      (hphase x hx) hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt (hdelay_sub x hx)
    have hderiv_σ :
        HasDerivWithinAt (fun u => permQ η σ (fun i => θ i u))
          (permQ η σ (fun i => kuramotoRightVel G Ω κ τMat θ i x)) (Set.Ici 0) x :=
      hasDerivWithinAt_permQ η σ fun i => hasDerivWithinAt_rightVel hsol i (ha.trans hx.1)
    have hslope_tend :
        Tendsto (fun z => (z - x)⁻¹ *
            (permQ η σ (fun i => θ i z) - permQ η σ (fun i => θ i x)))
          (𝓝[>] x) (𝓝 (permQ η σ (fun i => kuramotoRightVel G Ω κ τMat θ i x))) := by
      have hsub : Set.Ioi x ⊆ Set.Ici (0 : ℝ) := fun z hz => by
        simp only [Set.mem_Ioi, Set.mem_Ici] at hz ⊢
        linarith [ha, hx.1]
      have hts := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv_σ.mono hsub)
      rw [Set.sdiff_singleton_eq_self (Set.notMem_Ioi.mpr le_rfl), slope_fun_def_field] at hts
      simp_rw [div_eq_inv_mul] at hts
      exact hts
    have hev_lt : ∀ᶠ z in 𝓝[>] x,
        (z - x)⁻¹ * (permQ η σ (fun i => θ i z) - permQ η σ (fun i => θ i x)) < r :=
      hslope_tend.eventually_lt_const (lt_of_le_of_lt hpt hr)
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨n, ⟨hnU, hn_ev⟩, hnσ⟩ :=
      ((hz_tend.eventually (Filter.inter_mem hU hev_lt)).and_frequently hfreq).exists
    refine ⟨zSeq n, hnU, ?_⟩
    have hq_z : qTheta (zSeq n) = permQ η σ (fun i => θ i (zSeq n)) := by
      have hmn := hσSeq n
      rw [hnσ] at hmn
      exact qFunc_eq_permQ_of_monotone (by linarith) (fun i => θ i (zSeq n)) hmn
    have hq_x : permQ η σ (fun i => θ i x) ≤ qTheta x := by
      change permQ η σ (fun i => θ i x) ≤ qFunc η (fun i => θ i x)
      rw [qFunc_def]
      exact Finset.le_sup' (fun p => permQ η p (fun i => θ i x))
        (Finset.mem_univ σ)
    have hz_pos : 0 < zSeq n - x := by
      change 0 < (x + 1 / ((n : ℝ) + 1)) - x
      ring_nf
      positivity
    have hnum_le :
        qTheta (zSeq n) - qTheta x ≤
          permQ η σ (fun i => θ i (zSeq n)) - permQ η σ (fun i => θ i x) := by
      linarith
    exact (mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr hz_pos.le)).trans_lt hn_ev
  have hgron := le_gronwallBound_of_liminf_deriv_right_le (K := -B) (ε := A)
    hcont hdini (le_rfl : qTheta a ≤ qTheta a) (fun x _ => by ring_nf; exact le_rfl)
  have hcos_pos : 0 < Real.cos (Rω * τ) := cos_Rωτ_pos hRωτ_nn hRωτ_lt
  have hc_pos : 0 < kuramotoC N η ξ := kuramotoC_pos N (by linarith) hξ_pos hξ
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hB_pos : 0 < B := by positivity
  have hnegB_ne : -B ≠ 0 := by linarith
  intro t ht
  have hgt := hgron t ht
  rw [gronwallBound_of_K_ne_0 hnegB_ne] at hgt
  have heq_rhs :
      qTheta a * Real.exp (-B * (t - a)) + A / (-B) * (Real.exp (-B * (t - a)) - 1) =
        qTheta a * Real.exp (-B * (t - a)) +
          ((natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ)) * ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (Rω * τ))) *
            (1 - Real.exp (-B * (t - a))) := by
    dsimp only [B, A]; field_simp; ring
  exact hgt.trans_eq heq_rhs

private lemma lemma23_derived {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)} (Ω : Fin N → ℝ)
    {κ : ℝ} (hκ : 0 < κ) {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    0 < ξ ∧ 1 / Real.sin ξ < η ∧
      1 / Real.cos (velBound Ω κ * maxDelay τMat) < η ∧ 2 < η ∧
      0 ≤ velBound Ω κ * maxDelay τMat ∧
      velBound Ω κ * maxDelay τMat < Real.pi / 4 ∧
      (natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
        ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
        (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat)) < (1 - 2 / η) * dInf := by
  let Rω := velBound Ω κ
  let τ := maxDelay τMat
  let D0 := initPhaseDiam θ₀ τ
  have hτ_nn : 0 ≤ τ := maxDelay_nonneg hτ
  have hRωτ_nn : 0 ≤ Rω * τ := mul_nonneg (velBound_nonneg Ω hκ.le) hτ_nn
  have hD0_nn : 0 ≤ D0 := initPhaseDiam_nonneg θ₀ τ
  have hζ_pos : 0 < ζ := lt_of_le_of_lt hD0_nn hD0ζ
  have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
  have hη_gt2 : 2 < η := two_lt_eta_of_max hζ_pos.le hζξ hη
  have hdInf_pi : dInf < Real.pi / 2 := lt_of_lt_of_le hdInf_lt (min_le_left _ _)
  have hD0_eq : initPhaseDiam θ τ = D0 := initPhaseDiam_congr fun k => hsol.eqOn k
  have hdInf_D0 : dInf < D0 :=
    (lt_of_lt_of_le (lt_of_lt_of_le hdInf_lt (min_le_right _ _))
      (phaseDiam_zero_le_initPhaseDiam hτ_nn fun k =>
        (hsol.continuousOn k).mono Icc_subset_Ici_self)).trans_eq hD0_eq
  have hsin_nn : 0 ≤ Real.sin (Rω * τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_pos])
  have hA_nn : 0 ≤ natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ) := by
    positivity [natFreqDiam_nonneg Ω]
  obtain ⟨_, hRωτ_pi4, _, hL_lt, _, _⟩ :=
    lemma23_params hN hD0_nn hD0ζ hζξ hξ hdInf_pos hdInf_pi hdInf_D0 hκ hA_nn hRωτ_nn
      hdelay hη htan hκ_low
  have hη_split := hη
  rw [max_lt_iff, max_lt_iff] at hη_split
  exact ⟨hξ_pos, hη_split.1, hη_split.2.1, hη_gt2, hRωτ_nn, hRωτ_pi4, hL_lt⟩

/-- Unconditional global phase-diameter bound on a strongly connected digraph: under the
initial-diameter, small-delay, and large-coupling hypotheses, `phaseDiam θ t < ξ` holds for all
`t ≥ 0` without requiring an initial-velocity bound on `(-maxDelay τMat, 0)`. -/
theorem phaseDiam_lt_of_lemma23 {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∀ t ≥ 0, phaseDiam θ t < ξ := by
  let Rω := velBound Ω κ
  let τ := maxDelay τMat
  let D0 := initPhaseDiam θ₀ τ
  have hτ_nn : 0 ≤ τ := maxDelay_nonneg hτ
  have hRω_nn : 0 ≤ Rω := velBound_nonneg Ω hκ.le
  have hRωτ_nn : 0 ≤ Rω * τ := mul_nonneg hRω_nn hτ_nn
  have hD0_nn : 0 ≤ D0 := initPhaseDiam_nonneg θ₀ τ
  have hζ_pos : 0 < ζ := lt_of_le_of_lt hD0_nn hD0ζ
  have hξ_pos : 0 < ξ := lt_trans hζ_pos hζξ
  have hη_gt2 : 2 < η := two_lt_eta_of_max hζ_pos.le hζξ hη
  have hη_gt1 : 1 < η := by linarith
  have hdInf_pi : dInf < Real.pi / 2 := lt_of_lt_of_le hdInf_lt (min_le_left _ _)
  have hD0_eq : initPhaseDiam θ τ = D0 := initPhaseDiam_congr fun k => hsol.eqOn k
  have hp0_le_D0 : phaseDiam θ 0 ≤ D0 :=
    (phaseDiam_zero_le_initPhaseDiam hτ_nn fun k =>
      (hsol.continuousOn k).mono Icc_subset_Ici_self).trans_eq hD0_eq
  have hdInf_D0 : dInf < D0 := lt_of_lt_of_le (lt_of_lt_of_le hdInf_lt (min_le_right _ _)) hp0_le_D0
  have hsin_nn : 0 ≤ Real.sin (Rω * τ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hRωτ_nn (by linarith [Real.pi_pos])
  have hA_nn : 0 ≤ natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ) := by
    positivity [natFreqDiam_nonneg Ω]
  obtain ⟨hRωτ_zeta, hRωτ_pi4, hcos_gt, hL_lt, hβdInf_lt_ζ, hζ_div_lt_ξ⟩ :=
    lemma23_params hN hD0_nn hD0ζ hζξ hξ hdInf_pos hdInf_pi hdInf_D0 hκ hA_nn hRωτ_nn
      hdelay hη htan hκ_low
  have hIcc_tau : ∀ t ∈ Set.Icc 0 τ, phaseDiam θ t < ζ := by
    intro t ht
    let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    obtain ⟨i, j, hij⟩ := exists_eq_phaseDiam θ t
    have hi : |θ i t - θ i 0| ≤ Rω * τ := by
      have h1 := abs_phase_sub_le hτ hsol hκ.le i ht.1 le_rfl
      rw [abs_sub_comm (θ i 0) (θ i t), abs_sub_comm 0 t, sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hRω_nn)
    have hj : |θ j 0 - θ j t| ≤ Rω * τ := by
      have h1 := abs_phase_sub_le hτ hsol hκ.le j le_rfl ht.1
      rw [abs_sub_comm (θ j t) (θ j 0), sub_zero, abs_of_nonneg ht.1] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hRω_nn)
    have h0 : |θ i 0 - θ j 0| ≤ D0 := (abs_sub_le_phaseDiam θ 0 i j).trans hp0_le_D0
    have htri : |θ i t - θ j t| ≤ D0 + 2 * (Rω * τ) := by
      calc
        |θ i t - θ j t| = |(θ i t - θ i 0) + (θ i 0 - θ j 0) + (θ j 0 - θ j t)| := by
          congr 1; ring
        _ ≤ |(θ i t - θ i 0) + (θ i 0 - θ j 0)| + |θ j 0 - θ j t| := abs_add_le _ _
        _ ≤ |θ i t - θ i 0| + |θ i 0 - θ j 0| + |θ j 0 - θ j t| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ D0 + 2 * (Rω * τ) := by linarith
    rw [hij]
    exact htri.trans_lt (by linarith [hRωτ_zeta])
  have htau_diam : phaseDiam θ τ < ζ := hIcc_tau τ ⟨hτ_nn, le_rfl⟩
  have hq_tau : qFunc η (fun i => θ i τ) < ζ :=
    (qFunc_le_vecDiam hN hη_gt1 (fun i => θ i τ)).trans_lt htau_diam
  let S : Set ℝ := {T | τ < T ∧ ∀ t ∈ Set.Ico τ T, phaseDiam θ t < ξ}
  have hS_ne : S.Nonempty := by
    have hcont_tau : ContinuousWithinAt (phaseDiam θ) (Set.Ici τ) τ :=
      ((continuousOn_phaseDiam hsol.continuousOn).mono
        (Set.Ici_subset_Ici.mpr (by linarith : -τ ≤ τ))).continuousWithinAt
        (Set.mem_Ici.mpr le_rfl)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp hcont_tau (ξ - phaseDiam θ τ) (by linarith)
    refine ⟨τ + δ, by linarith, fun t ht => ?_⟩
    have hdist : dist t τ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have hlt := hδ ht.1 hdist
    rw [Real.dist_eq] at hlt
    linarith [le_abs_self (phaseDiam θ t - phaseDiam θ τ)]
  have hIci_tau : ∀ t ≥ τ, phaseDiam θ t < ξ := by
    by_cases hBdd : BddAbove S
    · exfalso
      let Tstar := sSup S
      have ⟨T₀, hT₀⟩ := hS_ne
      have hτ_lt_Tstar : τ < Tstar := lt_of_lt_of_le hT₀.1 (le_csSup hBdd hT₀)
      have hIco_lt : ∀ t ∈ Set.Ico τ Tstar, phaseDiam θ t < ξ := by
        intro t ht
        obtain ⟨T, hT, htT⟩ := (lt_csSup_iff hBdd hS_ne).mp ht.2
        exact hT.2 t ⟨ht.1, htT⟩
      have hdelay_Ico : ∀ t ∈ Set.Ico τ Tstar, ∀ i j,
          |θ j (t - τMat i j) - θ j t| ≤ Rω * τ :=
        fun t ht i j =>
          abs_delayed_phase_sub_le_of_le hτ hsol hκ.le i j ((le_maxDelay τMat i j).trans ht.1)
      have hη_split := hη
      rw [max_lt_iff, max_lt_iff] at hη_split
      have hgron := qTheta_le_gronwallBound_on_Icc hN hG Ω hκ hτ hsol hτ_nn hIco_lt
        hdelay_Ico hξ_pos hξ hη_split.1 hη_split.2.1 hη_gt2 hRωτ_nn hRωτ_pi4
        Tstar ⟨hτ_lt_Tstar.le, le_rfl⟩
      have hcos_pos : 0 < Real.cos (Rω * τ) := by linarith
      have hc_pos : 0 < kuramotoC N η ξ := kuramotoC_pos N (by linarith) hξ_pos hξ
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      let B := 2 * κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)
      let L := (natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ)) * ((N - 1 : ℕ) : ℝ) *
        kuramotoC N η ξ / (2 * κ * Real.cos (Rω * τ))
      have hB_pos : 0 < B := by positivity
      have hexp_le : Real.exp (-B * (Tstar - τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
      have hexp_pos : 0 < Real.exp (-B * (Tstar - τ)) := Real.exp_pos _
      let qτ := qFunc η (fun i => θ i τ)
      let M := max qτ L
      have hM_lt : M < ζ := max_lt hq_tau (lt_trans hL_lt hβdInf_lt_ζ)
      have hconv :
          qτ * Real.exp (-B * (Tstar - τ)) + L * (1 - Real.exp (-B * (Tstar - τ))) ≤ M := by
        have h1 := mul_le_mul_of_nonneg_right (le_max_left qτ L) hexp_pos.le
        have h2 := mul_le_mul_of_nonneg_right (le_max_right qτ L) (sub_nonneg.mpr hexp_le)
        linarith
      have hq_Tstar : qFunc η (fun i => θ i Tstar) < ζ := by
        dsimp only [B, L, Rω, τ] at hgron hconv ⊢
        linarith
      have hβ_pos : 0 < 1 - 2 / η := sub_pos.mpr ((div_lt_one (by linarith)).mpr hη_gt2)
      have hdiam_Tstar : phaseDiam θ Tstar < ξ := by
        have hmul := mul_vecDiam_le_qFunc hN hη_gt1 (fun i => θ i Tstar)
        rw [← phaseDiam_def] at hmul
        exact lt_trans ((lt_div_iff₀' hβ_pos).mpr (lt_of_le_of_lt hmul hq_Tstar)) hζ_div_lt_ξ
      have hcont_at : ContinuousAt (phaseDiam θ) Tstar :=
        (continuousOn_phaseDiam hsol.continuousOn).continuousAt
          (Ici_mem_nhds (by linarith : -τ < Tstar))
      obtain ⟨ε, hε_pos, hε⟩ :=
        Metric.continuousAt_iff.mp hcont_at (ξ - phaseDiam θ Tstar) (by linarith)
      have hmem : Tstar + ε ∈ S := by
        refine ⟨by linarith, fun t ht => ?_⟩
        rcases lt_or_ge t Tstar with ht_lt | ht_ge
        · exact hIco_lt t ⟨ht.1, ht_lt⟩
        · have hdist : dist t Tstar < ε := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_ge)]; linarith [ht.2]
          have hlt := hε hdist
          rw [Real.dist_eq] at hlt
          linarith [le_abs_self (phaseDiam θ t - phaseDiam θ Tstar)]
      linarith [le_csSup hBdd hmem]
    · intro t ht
      rw [not_bddAbove_iff] at hBdd
      obtain ⟨T, hT, htT⟩ := hBdd t
      exact hT.2 t ⟨ht, htT⟩
  intro t ht
  rcases le_total t τ with ht_le | ht_ge
  · exact lt_trans (hIcc_tau t ⟨ht, ht_le⟩) hζξ
  · exact hIci_tau t ht_ge

end GlobalPhaseBound

section MainStrongAndCorollaries

private lemma abs_upperEnsemble_sub_le {N : ℕ} {η R : ℝ} (hη : 0 ≤ η) (hR : 0 ≤ R)
    (x y : Fin N → ℝ) (hxy : ∀ i, |x i - y i| ≤ R) :
    ∀ d : ℕ, ∀ m : ℕ, N - m = d → m < N →
      |upperEnsemble N η x m - upperEnsemble N η y m| ≤ R
  | 0, m, hd, hm => by omega
  | d + 1, m, hd, hm => by
    by_cases hm1 : m + 1 < N
    · have ih := abs_upperEnsemble_sub_le hη hR x y hxy d (m + 1) (by omega) hm1
      rw [upperEnsemble_of_lt hm1, upperEnsemble_of_lt hm1]
      let am := upperCoeff N η m
      have ham_nn : 0 ≤ am := upperCoeff_nonneg N hη m
      have ham_pos : 0 < am + 1 := by linarith
      have heq :
          (am * upperEnsemble N η x (m + 1) + x ⟨m, Nat.lt_of_succ_lt hm1⟩) / (am + 1) -
            (am * upperEnsemble N η y (m + 1) + y ⟨m, Nat.lt_of_succ_lt hm1⟩) / (am + 1) =
          (am * (upperEnsemble N η x (m + 1) - upperEnsemble N η y (m + 1)) +
            (x ⟨m, Nat.lt_of_succ_lt hm1⟩ - y ⟨m, Nat.lt_of_succ_lt hm1⟩)) / (am + 1) := by
        ring
      rw [heq, abs_div, abs_of_pos ham_pos, div_le_iff₀ ham_pos]
      calc
        |am * (upperEnsemble N η x (m + 1) - upperEnsemble N η y (m + 1)) +
            (x ⟨m, Nat.lt_of_succ_lt hm1⟩ - y ⟨m, Nat.lt_of_succ_lt hm1⟩)|
            ≤ |am * (upperEnsemble N η x (m + 1) - upperEnsemble N η y (m + 1))| +
                |x ⟨m, Nat.lt_of_succ_lt hm1⟩ - y ⟨m, Nat.lt_of_succ_lt hm1⟩| := abs_add_le _ _
        _ = am * |upperEnsemble N η x (m + 1) - upperEnsemble N η y (m + 1)| +
              |x ⟨m, Nat.lt_of_succ_lt hm1⟩ - y ⟨m, Nat.lt_of_succ_lt hm1⟩| := by
            rw [abs_mul, abs_of_nonneg ham_nn]
        _ ≤ am * R + R := add_le_add (mul_le_mul_of_nonneg_left ih ham_nn) (hxy _)
        _ = R * (am + 1) := by ring
    · have hN : 0 < N := by omega
      have hm_eq : m = N - 1 := by omega
      subst hm_eq
      rw [upperEnsemble_last hN, upperEnsemble_last hN]
      exact hxy _

/-- Global Lipschitz continuity on `[0, ∞)` of `t ↦ qFunc η (fun i => θ i t)` along any Kuramoto
solution with a nonnegative delay matrix, `0 ≤ κ`, and `0 ≤ η`. -/
theorem lipschitzOnWith_qTheta {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ) {η : ℝ} (hη : 0 ≤ η) :
    LipschitzOnWith
      ⟨2 * velBound Ω κ, mul_nonneg zero_le_two (velBound_nonneg Ω hκ)⟩
      (fun t => qFunc η (fun i => θ i t)) (Set.Ici 0) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr ?_
  have hperm_diff :
      ∀ u v : ℝ, u ∈ Set.Ici 0 → v ∈ Set.Ici 0 → ∀ σ : Equiv.Perm (Fin N),
        |permQ η σ (fun i => θ i u) - permQ η σ (fun i => θ i v)| ≤
          (2 * velBound Ω κ) * |u - v| := by
    intro u v hu hv σ
    have hR : 0 ≤ velBound Ω κ * |u - v| := mul_nonneg (velBound_nonneg Ω hκ) (abs_nonneg _)
    by_cases hN : 0 < N
    · have hup := abs_upperEnsemble_sub_le hη hR (fun k => θ (σ k) u) (fun k => θ (σ k) v)
        (fun k => abs_phase_sub_le hτ hsol hκ (σ k) hv hu) N 0 (Nat.sub_zero N) hN
      have hlt : N - 1 < N := Nat.sub_lt hN zero_lt_one
      have hlow_eq :
          lowerEnsemble N η (fun k => θ (σ k) u) (N - 1) -
            lowerEnsemble N η (fun k => θ (σ k) v) (N - 1) =
          upperEnsemble N η (fun k => θ (σ (Fin.rev k)) u) (N - 1 - (N - 1)) -
            upperEnsemble N η (fun k => θ (σ (Fin.rev k)) v) (N - 1 - (N - 1)) := by
        rw [lowerEnsemble_eq_upperEnsemble_rev η (fun k => θ (σ k) u) hlt,
          lowerEnsemble_eq_upperEnsemble_rev η (fun k => θ (σ k) v) hlt]
        rfl
      have hlow :
          |lowerEnsemble N η (fun k => θ (σ k) u) (N - 1) -
            lowerEnsemble N η (fun k => θ (σ k) v) (N - 1)| ≤ velBound Ω κ * |u - v| := by
        rw [hlow_eq]
        exact abs_upperEnsemble_sub_le hη hR
          (fun k => θ (σ (Fin.rev k)) u) (fun k => θ (σ (Fin.rev k)) v)
          (fun k => abs_phase_sub_le hτ hsol hκ (σ (Fin.rev k)) hv hu)
          (N - (N - 1 - (N - 1))) (N - 1 - (N - 1)) rfl (by omega)
      calc
        |permQ η σ (fun i => θ i u) - permQ η σ (fun i => θ i v)|
            = |(upperEnsemble N η (fun k => θ (σ k) u) 0 -
                  lowerEnsemble N η (fun k => θ (σ k) u) (N - 1)) -
                (upperEnsemble N η (fun k => θ (σ k) v) 0 -
                  lowerEnsemble N η (fun k => θ (σ k) v) (N - 1))| := by
              rw [permQ_def, permQ_def]
              rfl
        _ = |(upperEnsemble N η (fun k => θ (σ k) u) 0 -
                  upperEnsemble N η (fun k => θ (σ k) v) 0) -
                (lowerEnsemble N η (fun k => θ (σ k) u) (N - 1) -
                  lowerEnsemble N η (fun k => θ (σ k) v) (N - 1))| := by
              congr 1; ring
        _ ≤ |upperEnsemble N η (fun k => θ (σ k) u) 0 -
                upperEnsemble N η (fun k => θ (σ k) v) 0| +
              |lowerEnsemble N η (fun k => θ (σ k) u) (N - 1) -
                lowerEnsemble N η (fun k => θ (σ k) v) (N - 1)| := abs_sub _ _
        _ ≤ velBound Ω κ * |u - v| + velBound Ω κ * |u - v| := add_le_add hup hlow
        _ = (2 * velBound Ω κ) * |u - v| := by ring
    · have hN0 : N = 0 := by omega
      subst hN0
      simp_rw [permQ_zero_dim]
      rw [sub_self, abs_zero]
      linarith
  have hhalf : ∀ u v : ℝ, u ∈ Set.Ici 0 → v ∈ Set.Ici 0 →
      qFunc η (fun i => θ i u) - qFunc η (fun i => θ i v) ≤ (2 * velBound Ω κ) * |u - v| := by
    intro u v hu hv
    rw [qFunc_def, qFunc_def]
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty (α := Equiv.Perm (Fin N)))
      (fun p => permQ η p (fun i => θ i u))
    rw [hσ]
    have hle_v := Finset.le_sup' (fun p => permQ η p (fun i => θ i v))
      (Finset.mem_univ σ)
    linarith [(le_abs_self _).trans (hperm_diff u v hu hv σ)]
  intro s hs t ht
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hhalf s t hs ht, by rw [abs_sub_comm s t]; exact hhalf t s ht hs⟩

private lemma ae_deriv_qTheta_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 ≤ κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ξ η a : ℝ} (ha : 0 ≤ a)
    (hphase : ∀ t ≥ a, phaseDiam θ t < ξ)
    (hdelay_sub : ∀ t ≥ a, ∀ i j, |θ j (t - τMat i j) - θ j t| ≤ velBound Ω κ * maxDelay τMat)
    (hξ : ξ < Real.pi) (hη_sin : 1 / Real.sin ξ < η)
    (hη_cos : 1 / Real.cos (velBound Ω κ * maxDelay τMat) < η) (hη_two : 2 < η)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici a)),
      deriv (fun s => qFunc η (fun i => θ i s)) t ≤
        natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
          (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) *
            qFunc η (fun i => θ i t) := by
  let qTheta : ℝ → ℝ := fun s => qFunc η (fun i => θ i s)
  have hae_diff : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.Ici (0 : ℝ) → DifferentiableWithinAt ℝ qTheta (Set.Ici 0) t :=
    (lipschitzOnWith_qTheta hτ hsol hκ (by linarith)).ae_differentiableWithinAt_of_mem_of_real
  have hae_ne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ a := ae_iff.mpr (by simp)
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hae_diff, hae_ne] with t ht_diff ht_ne ht_mem
  have hat : a < t := lt_of_le_of_ne ht_mem ht_ne.symm
  have ht_pos : 0 < t := lt_of_le_of_lt ha hat
  have hdiff_at : DifferentiableAt ℝ qTheta t :=
    (ht_diff ht_pos.le).differentiableAt (Ici_mem_nhds ht_pos)
  have hq_deriv : HasDerivAt qTheta (deriv qTheta t) t := hdiff_at.hasDerivAt
  obtain ⟨σ, hmono⟩ := exists_perm_monotone (fun i => θ i t)
  have hpt := pointwise_permQ_vel_le hN hG Ω hκ τMat hsol σ ht_pos hmono
    (hphase t ht_mem) hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt (hdelay_sub t ht_mem)
  have hperm_deriv := hasDerivAt_permQ hsol η σ ht_pos
  have hslope_q :
      Tendsto (fun s => (s - t)⁻¹ * (qTheta s - qTheta t)) (𝓝[<] t) (𝓝 (deriv qTheta t)) := by
    have h1 := hq_deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
    rw [slope_fun_def_field] at h1
    simp_rw [div_eq_inv_mul] at h1
    exact h1
  have hslope_p :
      Tendsto (fun s => (s - t)⁻¹ * (permQ η σ (fun i => θ i s) - permQ η σ (fun i => θ i t)))
        (𝓝[<] t) (𝓝 (permQ η σ (fun i => kuramotoVel θ i t))) := by
    have h1 := hperm_deriv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
    rw [slope_fun_def_field] at h1
    simp_rw [div_eq_inv_mul] at h1
    exact h1
  have hle_slope :
      ∀ᶠ s in 𝓝[<] t,
        (s - t)⁻¹ * (qTheta s - qTheta t) ≤
          (s - t)⁻¹ * (permQ η σ (fun i => θ i s) - permQ η σ (fun i => θ i t)) := by
    refine eventually_nhdsWithin_of_forall fun s hs => ?_
    have hts_pos : 0 < t - s := sub_pos.mpr hs
    have hqt : qTheta t = permQ η σ (fun i => θ i t) :=
      qFunc_eq_permQ_of_monotone (by linarith) (fun i => θ i t) hmono
    have hqs : permQ η σ (fun i => θ i s) ≤ qTheta s := by
      change permQ η σ (fun i => θ i s) ≤ qFunc η (fun i => θ i s)
      rw [qFunc_def]
      exact Finset.le_sup' (fun p => permQ η p (fun i => θ i s))
        (Finset.mem_univ σ)
    have hscaled := mul_le_mul_of_nonneg_left (by linarith :
      qTheta t - qTheta s ≤ permQ η σ (fun i => θ i t) - permQ η σ (fun i => θ i s))
      (inv_nonneg.mpr hts_pos.le)
    have heq1 : (s - t)⁻¹ * (qTheta s - qTheta t) = (t - s)⁻¹ * (qTheta t - qTheta s) := by
      rw [← neg_sub t s, ← neg_sub (qTheta t) (qTheta s), inv_neg, neg_mul_neg]
    have heq2 :
        (s - t)⁻¹ * (permQ η σ (fun i => θ i s) - permQ η σ (fun i => θ i t)) =
          (t - s)⁻¹ * (permQ η σ (fun i => θ i t) - permQ η σ (fun i => θ i s)) := by
      rw [← neg_sub t s, ← neg_sub (permQ η σ (fun i => θ i t)) (permQ η σ (fun i => θ i s)),
        inv_neg, neg_mul_neg]
    rw [heq1, heq2]; exact hscaled
  exact (le_of_tendsto_of_tendsto hslope_q hslope_p hle_slope).trans hpt

/-- Unconditional almost-everywhere linear differential inequality for
`qFunc η (fun i => θ i t)` on `[maxDelay τMat, ∞)` on a strongly connected digraph under the
initial-diameter, small-delay, and large-coupling hypotheses. -/
theorem mainStrong_ae_Ici_tau {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici (maxDelay τMat))),
      deriv (fun s => qFunc η (fun i => θ i s)) t ≤
        natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
          (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) *
            qFunc η (fun i => θ i t) := by
  have hphase_all := phaseDiam_lt_of_lemma23 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt
    hη htan hdelay hκ_low
  obtain ⟨_, hη_sin, hη_cos, hη_two, hRωτ_nn, hRωτ_lt, _⟩ :=
    lemma23_derived hN Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  exact ae_deriv_qTheta_le hN hG Ω hκ.le hτ hsol (maxDelay_nonneg hτ)
    (fun t ht => hphase_all t ((maxDelay_nonneg hτ).trans ht))
    (fun t ht i j =>
      abs_delayed_phase_sub_le_of_le hτ hsol hκ.le i j ((le_maxDelay τMat i j).trans ht))
    hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt

/-- Almost-everywhere linear differential inequality for `qFunc η (fun i => θ i t)` on `[0, ∞)`
on a strongly connected digraph under the initial-diameter, small-delay, and large-coupling
hypotheses together with initial-history differentiability and velocity bound
`|deriv (θ₀ k) s| ≤ velBound Ω κ` on `(-maxDelay τMat, 0)`. -/
theorem mainStrong_ae_Ici_zero {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hdiff : ∀ k, DifferentiableOn ℝ (θ₀ k) (Set.Ioo (-maxDelay τMat) 0))
    (hinit : ∀ k, ∀ s ∈ Set.Ioo (-maxDelay τMat) 0, |deriv (θ₀ k) s| ≤ velBound Ω κ)
    {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ici 0)),
      deriv (fun s => qFunc η (fun i => θ i s)) t ≤
        natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat) -
          (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
            (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) *
            qFunc η (fun i => θ i t) := by
  have hphase_all := phaseDiam_lt_of_lemma23 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt
    hη htan hdelay hκ_low
  obtain ⟨_, hη_sin, hη_cos, hη_two, hRωτ_nn, hRωτ_lt, _⟩ :=
    lemma23_derived hN Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  exact ae_deriv_qTheta_le hN hG Ω hκ.le hτ hsol le_rfl hphase_all
    (fun t ht i j => abs_delayed_phase_sub_le_of_init hτ hsol hκ.le hdiff hinit i j ht)
    hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt

private lemma max_bound_of_exp_bound {N : ℕ} (hN : 2 ≤ N) {Ω : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} {θ : Fin N → ℝ → ℝ} {η ξ a t : ℝ}
    (hat : a ≤ t) (hη_gt1 : 1 < η) (hξ_pos : 0 < ξ) (hξ : ξ < Real.pi)
    (hRωτ_nn : 0 ≤ velBound Ω κ * maxDelay τMat)
    (hRωτ_lt : velBound Ω κ * maxDelay τMat < Real.pi / 4)
    (hexp :
      qFunc η (fun i => θ i t) ≤
        qFunc η (fun i => θ i a) *
            Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - a)) +
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat))) *
            (1 - Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - a)))) :
    qFunc η (fun i => θ i t) ≤
      max (phaseDiam θ a)
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat))) := by
  let Rω := velBound Ω κ
  let τ := maxDelay τMat
  let B := 2 * κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)
  let L := (natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ)) * ((N - 1 : ℕ) : ℝ) *
    kuramotoC N η ξ / (2 * κ * Real.cos (Rω * τ))
  have hcos_pos : 0 < Real.cos (Rω * τ) := cos_Rωτ_pos hRωτ_nn hRωτ_lt
  have hc_pos : 0 < kuramotoC N η ξ := kuramotoC_pos N (by linarith) hξ_pos hξ
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hB_pos : 0 < B := by positivity
  have hexp_le : Real.exp (-B * (t - a)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hexp_pos : 0 < Real.exp (-B * (t - a)) := Real.exp_pos _
  have hqa : qFunc η (fun i => θ i a) ≤ phaseDiam θ a :=
    qFunc_le_vecDiam hN hη_gt1 (fun i => θ i a)
  let M := max (phaseDiam θ a) L
  have h1 : qFunc η (fun i => θ i a) * Real.exp (-B * (t - a)) ≤ M * Real.exp (-B * (t - a)) :=
    mul_le_mul_of_nonneg_right (hqa.trans (le_max_left _ _)) hexp_pos.le
  have h2 : L * (1 - Real.exp (-B * (t - a))) ≤ M * (1 - Real.exp (-B * (t - a))) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp_le)
  dsimp only [B, L, Rω, τ] at hexp h1 h2 ⊢
  linarith

/-- Unconditional exponential Grönwall bound and uniform `max` bound for
`qFunc η (fun i => θ i t)` on `[maxDelay τMat, ∞)` on a strongly connected digraph under the
initial-diameter, small-delay, and large-coupling hypotheses. -/
theorem rmk_main_strong_Ici_tau {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    (∀ t ≥ maxDelay τMat,
      qFunc η (fun i => θ i t) ≤
        qFunc η (fun i => θ i (maxDelay τMat)) *
            Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - maxDelay τMat)) +
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat))) *
            (1 - Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * (t - maxDelay τMat)))) ∧
    (∀ t ≥ maxDelay τMat,
      qFunc η (fun i => θ i t) ≤
        max (phaseDiam θ (maxDelay τMat))
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat)))) := by
  have hphase_all := phaseDiam_lt_of_lemma23 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt
    hη htan hdelay hκ_low
  obtain ⟨hξ_pos, hη_sin, hη_cos, hη_two, hRωτ_nn, hRωτ_lt, _⟩ :=
    lemma23_derived hN Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  have hexp : ∀ t ≥ maxDelay τMat, _ := fun t ht =>
    qTheta_le_gronwallBound_on_Icc hN hG Ω hκ hτ hsol (maxDelay_nonneg hτ)
      (fun s hs => hphase_all s ((maxDelay_nonneg hτ).trans hs.1))
      (fun s hs i j =>
        abs_delayed_phase_sub_le_of_le hτ hsol hκ.le i j ((le_maxDelay τMat i j).trans hs.1))
      hξ_pos hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt t ⟨ht, le_rfl⟩
  exact ⟨hexp, fun t ht => max_bound_of_exp_bound hN hκ ht (by linarith) hξ_pos hξ
    hRωτ_nn hRωτ_lt (hexp t ht)⟩

/-- Exponential Grönwall bound and uniform `max` bound for `qFunc η (fun i => θ i t)` on
`[0, ∞)` on a strongly connected digraph under the initial-diameter, small-delay, and
large-coupling hypotheses together with initial-history differentiability and velocity bound
`|deriv (θ₀ k) s| ≤ velBound Ω κ` on `(-maxDelay τMat, 0)`. -/
theorem rmk_main_strong_Ici_zero {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    (hdiff : ∀ k, DifferentiableOn ℝ (θ₀ k) (Set.Ioo (-maxDelay τMat) 0))
    (hinit : ∀ k, ∀ s ∈ Set.Ioo (-maxDelay τMat) 0, |deriv (θ₀ k) s| ≤ velBound Ω κ)
    {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    (∀ t ≥ 0,
      qFunc η (fun i => θ i t) ≤
        qFunc η (fun i => θ i 0) *
            Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * t) +
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat))) *
            (1 - Real.exp (-(2 * κ * Real.cos (velBound Ω κ * maxDelay τMat) /
              (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)) * t))) ∧
    (∀ t ≥ 0,
      qFunc η (fun i => θ i t) ≤
        max (phaseDiam θ 0)
          ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
            (2 * κ * Real.cos (velBound Ω κ * maxDelay τMat)))) := by
  have hphase_all := phaseDiam_lt_of_lemma23 hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt
    hη htan hdelay hκ_low
  obtain ⟨hξ_pos, hη_sin, hη_cos, hη_two, hRωτ_nn, hRωτ_lt, _⟩ :=
    lemma23_derived hN Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  have hexp : ∀ t ≥ (0 : ℝ), _ := fun t ht => by
    have h := qTheta_le_gronwallBound_on_Icc hN hG Ω hκ hτ hsol le_rfl
      (fun s hs => hphase_all s hs.1)
      (fun s hs i j => abs_delayed_phase_sub_le_of_init hτ hsol hκ.le hdiff hinit i j hs.1)
      hξ_pos hξ hη_sin hη_cos hη_two hRωτ_nn hRωτ_lt t ⟨ht, le_rfl⟩
    rw [sub_zero] at h
    exact h
  refine ⟨hexp, fun t ht => ?_⟩
  have hmax_b := max_bound_of_exp_bound hN hκ (η := η) (a := (0 : ℝ)) (t := t) ht
    (by linarith) hξ_pos hξ hRωτ_nn hRωτ_lt (by simpa only [sub_zero] using hexp t ht)
  simpa only [sub_zero] using hmax_b

/-- Eventual phase-diameter confinement on a strongly connected digraph: under the
initial-diameter, small-delay, and large-coupling hypotheses, there exists
`tStar > max 1 (2 * maxDelay τMat)` such that `phaseDiam θ t ≤ dInf` for all `t ≥ tStar`. -/
theorem diam_phase_small {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : G.IsStronglyConnected) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∃ tStar : ℝ, max 1 (2 * maxDelay τMat) < tStar ∧ ∀ t ≥ tStar, phaseDiam θ t ≤ dInf := by
  let Rω := velBound Ω κ
  let τ := maxDelay τMat
  obtain ⟨hξ_pos, _, _, hη_two, hRωτ_nn, hRωτ_lt, hL_lt⟩ :=
    lemma23_derived hN Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  have hexp := (rmk_main_strong_Ici_tau hN hG Ω hκ hτ hsol hD0ζ hζξ hξ hdInf_pos hdInf_lt
    hη htan hdelay hκ_low).1
  let B := 2 * κ * Real.cos (Rω * τ) / (((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ)
  let L := (natFreqDiam Ω + 2 * κ * Real.sin (Rω * τ)) * ((N - 1 : ℕ) : ℝ) *
    kuramotoC N η ξ / (2 * κ * Real.cos (Rω * τ))
  have hcos_pos : 0 < Real.cos (Rω * τ) := cos_Rωτ_pos hRωτ_nn hRωτ_lt
  have hc_pos : 0 < kuramotoC N η ξ := kuramotoC_pos N (by linarith) hξ_pos hξ
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hB_pos : 0 < B := by positivity
  have hβ_pos : 0 < 1 - 2 / η := sub_pos.mpr ((div_lt_one (by linarith)).mpr hη_two)
  have hε_pos : 0 < (1 - 2 / η) * dInf - L := sub_pos.mpr hL_lt
  let M : ℝ := |qFunc η (fun i => θ i τ) - L| + 1
  have hM_pos : 0 < M := by positivity
  have hlim : Tendsto (fun t : ℝ => M * Real.exp (-B * (t - τ))) atTop (𝓝 0) := by
    have harg : Tendsto (fun t : ℝ => -B * t + B * τ) atTop atBot :=
      (Tendsto.const_mul_atTop_of_neg (by linarith : -B < 0) tendsto_id).atBot_add
        (tendsto_const_nhds (x := B * τ))
    have hexp0 : Tendsto (fun t : ℝ => Real.exp (-B * (t - τ))) atTop (𝓝 0) := by
      have heq : (fun t : ℝ => Real.exp (-B * (t - τ))) = fun t : ℝ => Real.exp (-B * t + B * τ) :=
        funext fun t => by ring_nf
      rw [heq]
      exact Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hlim ((1 - 2 / η) * dInf - L) hε_pos
  refine ⟨max T₀ (max 1 (2 * τ) + 1), ?_, fun t ht => ?_⟩
  · exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  · have hτ_nn : 0 ≤ τ := maxDelay_nonneg hτ
    have ht_tau : τ ≤ t := by
      have : max 1 (2 * τ) + 1 ≤ t := (le_max_right _ _).trans ht
      linarith [le_max_right (1 : ℝ) (2 * τ)]
    have hq_t := hexp t ht_tau
    have hexp_pos : 0 < Real.exp (-B * (t - τ)) := Real.exp_pos _
    have hdiff_le : qFunc η (fun i => θ i τ) - L ≤ M :=
      (le_abs_self _).trans (lt_add_one _).le
    have hT₀_le : M * Real.exp (-B * (t - τ)) ≤ (1 - 2 / η) * dInf - L := by
      have hdist := hT₀ t ((le_max_left _ _).trans ht)
      rw [Real.dist_eq, sub_zero, abs_of_pos (mul_pos hM_pos hexp_pos)] at hdist
      exact hdist.le
    have hq_le : qFunc η (fun i => θ i t) ≤ (1 - 2 / η) * dInf := by
      have hmul : (qFunc η (fun i => θ i τ) - L) * Real.exp (-B * (t - τ)) ≤
          M * Real.exp (-B * (t - τ)) :=
        mul_le_mul_of_nonneg_right hdiff_le hexp_pos.le
      dsimp only [B, L, Rω, τ] at hq_t hmul hT₀_le ⊢
      linarith
    have hdiam_mul := mul_vecDiam_le_qFunc hN (by linarith : 1 < η) (fun i => θ i t)
    rw [← phaseDiam_def] at hdiam_mul
    exact (mul_le_mul_iff_right₀ hβ_pos).mp (hdiam_mul.trans hq_le)

end MainStrongAndCorollaries

end Papers.arxiv_2406_01703
