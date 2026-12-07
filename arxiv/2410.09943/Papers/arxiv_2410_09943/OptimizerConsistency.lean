module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Okhrati, "Dynamic Estimation of
   Learning Rates Using a Non-Linear Autoregressive Model", arXiv:2410.09943 (v2),
   https://arxiv.org/abs/2410.09943. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2410_09943.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2410_09943.Algorithms
import Papers.arxiv_2410_09943.Convergence

/-!
# Strong Consistency of Nlarcm, Nlarsm, Nlarc, and Nlars Optimizers

Verifies that the adaptive clipping and dynamic momentum schedules of Definition 6 (`Nlarcm`),
Definition 8 (`Nlarsm`), the alternative
minimum-velocity schedule of Section 3.2, and the zero-momentum specializations `Nlarc` and `Nlars`
(Remark 9(a)) satisfy the hypotheses of Theorem 5 and Proposition 7 and achieve almost-sure
learning-rate consistency in Ramin Okhrati's *Dynamic Estimation of Learning Rates Using a
Non-Linear Autoregressive Model* (`arXiv:2410.09943v2`).

## Main declarations

* `Papers.arxiv_2410_09943.nlarMomentumRateSeq`,
  `Papers.arxiv_2410_09943.nlarSimpleMomentumRateSeq`: adaptive learning-rate trajectories
  `\hat\zeta_t(d)` and `\hat\zeta^\star_t(d)` initialized at `lam₀`.
* `Papers.arxiv_2410_09943.nlarMinMomentumWeight`,
  `Papers.arxiv_2410_09943.hasMomentumDecay_of_min_schedule`: Section 3.2's alternative
  dynamic momentum weight `ρ * min(|v|, m) / |v|` and its `\eqref{eq:cbd}` decay verification.
* `Papers.arxiv_2410_09943.nlarcm_hasNoiseScaleSummable`,
  `Papers.arxiv_2410_09943.nlarcm_hasMomentumDecay`,
  `Papers.arxiv_2410_09943.nlarcm_converges`: Definition 6 verification
  and almost-sure convergence under Theorem 5.
* `Papers.arxiv_2410_09943.nlarsm_clip_bounds`,
  `Papers.arxiv_2410_09943.nlarsm_hasSimpleMomentumDecay`,
  `Papers.arxiv_2410_09943.nlarsm_converges`: Definition 8 verification
  and almost-sure convergence under Proposition 7.
* `Papers.arxiv_2410_09943.nlarc_converges`, `Papers.arxiv_2410_09943.nlars_converges`:
  zero-momentum `Nlarc` and `Nlars` consistency (Remark 9(a)).

## Source correspondence

* `sections/nlar_aglorithms.tex`:
  - Section 3.2 discussion (`ρ * min(|v_t|, m_t) / |v_t|`, `\eqref{eq:rho_t}`) ->
    `nlarMinMomentumWeight`, `hasMomentumDecay_of_min_schedule`, `nlarcm_hasMomentumDecay`.
  - Definition 6 -> `nlarMomentumRateSeq`, `nlarcm_hasNoiseScaleSummable`,
    `nlarcm_converges`.
  - Definition 8 -> `nlarSimpleMomentumRateSeq`, `nlarsm_clip_bounds`,
    `nlarsm_hasSimpleMomentumDecay`, `nlarsm_converges`.
  - Remark 9(a) -> `nlarc_converges`, `nlars_converges`.

## Formalization Notes

* `nlarcm_converges` and `nlarc_converges` require `b ≠ 0` (see
  `README.md#formalization-notes` item 2(b)).
* `nlarsm_clip_bounds`, `nlarsm_converges`, and `nlars_converges` use `lowerClip` (preserving
  `B' ≤ |lowerClip B' x|` when `|x| = B'`; see `README.md#formalization-notes` item 3).
* Convergence theorems require `ε_{t+1}` independent of `ℱ t` rather than all `ℱ s` (see
  `README.md#formalization-notes` item 4).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_09943

/-! ### Adaptive Rate Trajectories and Momentum Weight Surrogates -/

section MomentumWeightHelpers

private lemma stronglyMeasurable_nlarMomentumWeight {Ω : Type*} {m : MeasurableSpace Ω}
    {ρ : ℝ} {ζ mProc v : Ω → ℝ}
    (hζ : StronglyMeasurable[m] ζ)
    (hm : StronglyMeasurable[m] mProc)
    (hv : StronglyMeasurable[m] v) :
    StronglyMeasurable[m] (fun ω ↦ nlarMomentumWeight ρ (ζ ω) (mProc ω) (v ω)) := by
  have hm1 : Measurable[m] (fun ω ↦ ρ / (1 + |ζ ω|)) :=
    measurable_const.div (measurable_const.add (continuous_abs.measurable.comp hζ.measurable))
  have hm2 : Measurable[m] (fun ω ↦ mProc ω / (mProc ω + |v ω|)) :=
    hm.measurable.div (hm.measurable.add (continuous_abs.measurable.comp hv.measurable))
  have h_eq : (fun ω ↦ nlarMomentumWeight ρ (ζ ω) (mProc ω) (v ω)) =
      fun ω ↦ (ρ / (1 + |ζ ω|)) * (mProc ω / (mProc ω + |v ω|)) := by
    ext ω
    rw [nlarMomentumWeight_def]
  rw [h_eq]
  exact (hm1.mul hm2).stronglyMeasurable

private noncomputable def momVelRhoPair {Ω : Type*} (v₀ : Ω → ℝ)
    (ζ mProc F : ℕ → Ω → ℝ) (ρ γ : ℝ) : ℕ → Ω → ℝ × ℝ
  | 0 => fun ω ↦ (v₀ ω, nlarMomentumWeight ρ (ζ 0 ω) (mProc 0 ω) (v₀ ω))
  | t + 1 => fun ω ↦
      let prev := momVelRhoPair v₀ ζ mProc F ρ γ t ω
      let vNext := prev.2 * prev.1 - γ * F t ω
      (vNext, nlarMomentumWeight ρ (ζ (t + 1) ω) (mProc (t + 1) ω) vNext)

private lemma stronglyAdapted_momVelRhoPair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {v₀ : Ω → ℝ} {ζ mProc F : ℕ → Ω → ℝ} {ρ γ : ℝ}
    (hv₀ : StronglyMeasurable[ℱ 0] v₀)
    (hζ : StronglyAdapted ℱ ζ)
    (hm : StronglyAdapted ℱ mProc)
    (hF : StronglyAdapted ℱ F) :
    (∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ t ω).1)) ∧
      (∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ t ω).2)) := by
  have hpair : ∀ t,
      StronglyMeasurable[ℱ t] (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ t ω).1) ∧
        StronglyMeasurable[ℱ t] (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ t ω).2) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hv₀, ?_⟩
      simpa [momVelRhoPair] using stronglyMeasurable_nlarMomentumWeight (hζ 0) (hm 0) hv₀
    | succ s ih =>
      rcases ih with ⟨ihv, ihρ⟩
      have hv_next : StronglyMeasurable[ℱ (s + 1)]
          (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ (s + 1) ω).1) := by
        have h1 : Measurable[ℱ (s + 1)]
            (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ s ω).2 *
              (momVelRhoPair v₀ ζ mProc F ρ γ s ω).1) :=
          ((ihρ.mono (ℱ.mono (Nat.le_succ s))).measurable).mul
            ((ihv.mono (ℱ.mono (Nat.le_succ s))).measurable)
        have h2 : Measurable[ℱ (s + 1)] (fun ω ↦ γ * F s ω) :=
          (measurable_const (a := γ)).mul ((hF s).mono (ℱ.mono (Nat.le_succ s))).measurable
        have hsub : Measurable[ℱ (s + 1)]
            (fun ω ↦ (momVelRhoPair v₀ ζ mProc F ρ γ (s + 1) ω).1) :=
          h1.sub h2
        exact hsub.stronglyMeasurable
      refine ⟨hv_next, ?_⟩
      simpa [momVelRhoPair] using
        stronglyMeasurable_nlarMomentumWeight (hζ (s + 1)) (hm (s + 1)) hv_next
  exact ⟨fun t ↦ (hpair t).1, fun t ↦ (hpair t).2⟩

private lemma ae_eq_momVelRhoPair {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {v ρ_proc F : ℕ → Ω → 𝒟 → ℝ} {ζ mProc : ℕ → Ω → ℝ} {ρ : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hv_rec : HasNlarVelocityRecurrence μ v ρ_proc F γ d)
    (hρ_eq : ∀ t, ∀ᵐ ω ∂μ,
      ρ_proc t ω d = nlarMomentumWeight ρ (ζ t ω) (mProc t ω) (v t ω d)) :
    (∀ t, (fun ω ↦ v t ω d) =ᵐ[μ] fun ω ↦ (momVelRhoPair (fun ω ↦ v 0 ω d) ζ mProc
      (fun s ω ↦ F s ω d) ρ (γ d) t ω).1) ∧
      (∀ t, (fun ω ↦ ρ_proc t ω d) =ᵐ[μ] fun ω ↦ (momVelRhoPair (fun ω ↦ v 0 ω d) ζ mProc
        (fun s ω ↦ F s ω d) ρ (γ d) t ω).2) := by
  have hall : ∀ t,
      ((fun ω ↦ v t ω d) =ᵐ[μ] fun ω ↦ (momVelRhoPair (fun ω ↦ v 0 ω d) ζ mProc
        (fun s ω ↦ F s ω d) ρ (γ d) t ω).1) ∧
        ((fun ω ↦ ρ_proc t ω d) =ᵐ[μ] fun ω ↦ (momVelRhoPair (fun ω ↦ v 0 ω d) ζ mProc
          (fun s ω ↦ F s ω d) ρ (γ d) t ω).2) := by
    intro t
    induction t with
    | zero =>
      refine ⟨EventuallyEq.rfl, ?_⟩
      filter_upwards [hρ_eq 0] with ω hω
      simpa [momVelRhoPair] using hω
    | succ s ih =>
      rcases ih with ⟨ihv, ihρ⟩
      have hv_next : (fun ω ↦ v (s + 1) ω d) =ᵐ[μ] fun ω ↦ (momVelRhoPair (fun ω ↦ v 0 ω d) ζ
          mProc (fun j ω ↦ F j ω d) ρ (γ d) (s + 1) ω).1 := by
        filter_upwards [(hasNlarVelocityRecurrence_iff ..).mp hv_rec s, ihv, ihρ]
          with ω hrec hv_eq hρ_eq_s
        simp only [momVelRhoPair] at hv_eq hρ_eq_s ⊢
        rw [hrec, hv_eq, hρ_eq_s]
      refine ⟨hv_next, ?_⟩
      filter_upwards [hρ_eq (s + 1), hv_next] with ω hω_ρ hω_v
      simp only [momVelRhoPair] at hω_v ⊢
      rw [hω_ρ, hω_v]
  exact ⟨fun t ↦ (hall t).1, fun t ↦ (hall t).2⟩

/-- Adaptive learning-rate sequence equal to `lam₀` at `t = 0` and
`nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ F θ t d ω` at step `t + 1`. -/
noncomputable def nlarMomentumRateSeq {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (σ F θ : ℕ → Ω → 𝒟 → ℝ) : ℕ → Ω → 𝒟 → ℝ
  | 0 => fun _ _ ↦ lam₀
  | t + 1 => fun ω d ↦ nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ F θ t d ω

@[simp, grind =] theorem nlarMomentumRateSeq_zero {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (σ F θ : ℕ → Ω → 𝒟 → ℝ) :
    nlarMomentumRateSeq k lam₀ σ F θ 0 = fun _ _ ↦ lam₀ := by rfl

@[simp, grind =] theorem nlarMomentumRateSeq_succ {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (σ F θ : ℕ → Ω → 𝒟 → ℝ) (t : ℕ) (ω : Ω) (d : 𝒟) :
    nlarMomentumRateSeq k lam₀ σ F θ (t + 1) ω d =
      nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ F θ t d ω := by rfl

/-- Simplified adaptive learning-rate sequence equal to `lam₀` at `t = 0` and
`nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀) F θ t d ω` at step `t + 1`. -/
noncomputable def nlarSimpleMomentumRateSeq {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (F θ : ℕ → Ω → 𝒟 → ℝ) : ℕ → Ω → 𝒟 → ℝ
  | 0 => fun _ _ ↦ lam₀
  | t + 1 => fun ω d ↦ nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀) F θ t d ω

@[simp, grind =] theorem nlarSimpleMomentumRateSeq_zero {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (F θ : ℕ → Ω → 𝒟 → ℝ) :
    nlarSimpleMomentumRateSeq k lam₀ F θ 0 = fun _ _ ↦ lam₀ := by rfl

@[simp, grind =] theorem nlarSimpleMomentumRateSeq_succ {Ω 𝒟 : Type*}
    (k lam₀ : ℝ) (F θ : ℕ → Ω → 𝒟 → ℝ) (t : ℕ) (ω : Ω) (d : 𝒟) :
    nlarSimpleMomentumRateSeq k lam₀ F θ (t + 1) ω d =
      nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀) F θ t d ω := by rfl

private lemma stronglyAdapted_nlarMomentumRateSeq {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {k lam₀ : ℝ} {σ F θ : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hσ : StronglyAdapted ℱ (fun t ω ↦ σ t ω d))
    (hF : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hθ : StronglyAdapted ℱ (fun t ω ↦ θ t ω d)) :
    StronglyAdapted ℱ (fun t ω ↦ nlarMomentumRateSeq k lam₀ σ F θ t ω d) := by
  intro t
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ r =>
    have hnum : Measurable[ℱ (r + 1)] (fun ω ↦
        ∑ s ∈ Finset.range (r + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω) := by
      simp_rw [stepDiff_apply]
      refine Finset.measurable_sum _ fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hσs : Measurable[ℱ (r + 1)] (fun ω ↦ (σ s ω d)⁻¹ ^ 2) :=
        ((hσ s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable.inv.pow_const 2
      have hFs : Measurable[ℱ (r + 1)] (fun ω ↦ F s ω d) :=
        ((hF s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable
      have hθ1 : Measurable[ℱ (r + 1)] (fun ω ↦ θ (s + 1) ω d) :=
        ((hθ (s + 1)).mono (ℱ.mono (Nat.add_le_add_right hsr 1))).measurable
      have hθ0 : Measurable[ℱ (r + 1)] (fun ω ↦ θ s ω d) :=
        ((hθ s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable
      exact (hσs.mul hFs).mul (hθ1.sub hθ0)
    have hden : Measurable[ℱ (r + 1)] (fun ω ↦
        ∑ s ∈ Finset.range (r + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) :=
      Finset.measurable_sum _ fun s hs ↦ by
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hσs := ((hσ s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable.inv
        have hFs := ((hF s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable
        exact (hσs.mul hFs).pow_const 2
    have hq : Measurable[ℱ (r + 1)] (fun ω ↦
        nlarMomentumRateSeq k lam₀ σ F θ (r + 1) ω d) := by
      have heq : (fun ω ↦ nlarMomentumRateSeq k lam₀ σ F θ (r + 1) ω d) = fun ω ↦
          (k * lam₀ - ∑ s ∈ Finset.range (r + 1), (σ s ω d)⁻¹ ^ 2 * F s ω d * stepDiff θ s d ω) /
            (k + ∑ s ∈ Finset.range (r + 1), ((σ s ω d)⁻¹ * F s ω d) ^ 2) := by
        ext ω; rw [nlarMomentumRateSeq_succ, nlarMomentumEstimator_def]
      rw [heq]
      exact (measurable_const.sub hnum).div (measurable_const.add hden)
    exact hq.stronglyMeasurable

private lemma stronglyAdapted_nlarSimpleMomentumRateSeq {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {k lam₀ : ℝ} {F θ : ℕ → Ω → 𝒟 → ℝ} {d : 𝒟}
    (hF : StronglyAdapted ℱ (fun t ω ↦ F t ω d))
    (hθ : StronglyAdapted ℱ (fun t ω ↦ θ t ω d)) :
    StronglyAdapted ℱ (fun t ω ↦ nlarSimpleMomentumRateSeq k lam₀ F θ t ω d) := by
  intro t
  cases t with
  | zero => exact stronglyMeasurable_const
  | succ r =>
    have hnum : Measurable[ℱ (r + 1)] (fun ω ↦
        ∑ s ∈ Finset.range (r + 1), F s ω d * stepDiff θ s d ω) := by
      simp_rw [stepDiff_apply]
      refine Finset.measurable_sum _ fun s hs ↦ ?_
      have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hFs : Measurable[ℱ (r + 1)] (fun ω ↦ F s ω d) :=
        ((hF s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable
      have hθ1 : Measurable[ℱ (r + 1)] (fun ω ↦ θ (s + 1) ω d) :=
        ((hθ (s + 1)).mono (ℱ.mono (Nat.add_le_add_right hsr 1))).measurable
      have hθ0 : Measurable[ℱ (r + 1)] (fun ω ↦ θ s ω d) :=
        ((hθ s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable
      exact hFs.mul (hθ1.sub hθ0)
    have hden : Measurable[ℱ (r + 1)] (fun ω ↦
        ∑ s ∈ Finset.range (r + 1), (F s ω d) ^ 2) :=
      Finset.measurable_sum _ fun s hs ↦ by
        have hsr : s ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact (((hF s).mono (ℱ.mono (Nat.le_succ_of_le hsr))).measurable).pow_const 2
    have hq : Measurable[ℱ (r + 1)] (fun ω ↦
        nlarSimpleMomentumRateSeq k lam₀ F θ (r + 1) ω d) := by
      have heq : (fun ω ↦ nlarSimpleMomentumRateSeq k lam₀ F θ (r + 1) ω d) = fun ω ↦
          (k * lam₀ - ∑ s ∈ Finset.range (r + 1), F s ω d * stepDiff θ s d ω) /
            (k + ∑ s ∈ Finset.range (r + 1), (F s ω d) ^ 2) := by
        ext ω; rw [nlarSimpleMomentumRateSeq_succ, nlarSimpleMomentumEstimator_def]
      rw [heq]
      exact (measurable_const.sub hnum).div (measurable_const.add hden)
    exact hq.stronglyMeasurable

end MomentumWeightHelpers

/-! ### Definition 6 (`Nlarcm`), Definition 8 (`Nlarsm`), and Remark 9(a) (`Nlarc`, `Nlars`) -/

section NlarcmNlarsmAndZeroMomentum

private lemma summable_one_div_succ_mul_add_two :
    Summable (fun s : ℕ ↦ (1 : ℝ) / (((s : ℝ) + 1) * ((s : ℝ) + 2))) := by
  have hsum_sq : Summable (fun s : ℕ ↦ (1 : ℝ) / ((s : ℝ) + 1) ^ 2) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun s ↦ by push_cast; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_) hsum_sq
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Minimum-velocity dynamic momentum weight `ρ * min |v| m / |v|` (evaluating to `0` at `v = 0`).
-/
noncomputable def nlarMinMomentumWeight (ρ m v : ℝ) : ℝ :=
  ρ * min |v| m / |v|

theorem nlarMinMomentumWeight_def (ρ m v : ℝ) :
    nlarMinMomentumWeight ρ m v = ρ * min |v| m / |v| := by rfl

/-- The minimum-velocity momentum schedule
`ρ_proc t ω d = nlarMinMomentumWeight ρ (nlarMomentumAux c (σ t ω d) t) (v t ω d)` satisfies
`HasMomentumDecay` for any constant `ρ : ℝ` whenever `0 < c` and `b ≠ 0`. -/
theorem hasMomentumDecay_of_min_schedule
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {L : (𝒟 → ℝ) → ℝ} {θ v ρ_proc σ : ℕ → Ω → 𝒟 → ℝ}
    {c b ρ : ℝ} (hc : 0 < c) (hb : b ≠ 0) {d : 𝒟}
    (hσ : ∀ t, ∀ᵐ ω ∂μ, σ t ω d =
      noiseMag c (partialDeriv L d (θ t ω))
        (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d))
    (hρ : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMinMomentumWeight ρ (nlarMomentumAux c (σ t ω d) t) (v t ω d)) :
    HasMomentumDecay μ σ ρ_proc v (fun _ _ _ ↦ b) d := by
  rw [hasMomentumDecay_iff]
  filter_upwards [ae_all_iff.mpr hσ, ae_all_iff.mpr hρ] with ω hω_σ hω_ρ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    (summable_one_div_succ_mul_add_two.mul_left (|ρ| * c⁻¹ ^ 2 * |b|))
  have hσ_pos : 0 < σ (s + 1) ω d := by
    rw [hω_σ (s + 1)]
    exact noiseMag_pos hc fun hg ↦ globalClip_ne_zero hb hg
  have hm_nn : 0 ≤ nlarMomentumAux c (σ (s + 1) ω d) (s + 1) :=
    nlarMomentumAux_nonneg _ _ _
  have hbd : |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| ≤
      |ρ| * nlarMomentumAux c (σ (s + 1) ω d) (s + 1) := by
    rw [hω_ρ (s + 1), nlarMinMomentumWeight_def]
    rcases eq_or_ne (v (s + 1) ω d) 0 with hv0 | hv_ne
    · rw [hv0, abs_zero, mul_zero]
      exact mul_nonneg (abs_nonneg ρ) hm_nn
    · have hv_pos : 0 < |v (s + 1) ω d| := abs_pos.mpr hv_ne
      have hmin_nn : 0 ≤ min |v (s + 1) ω d| (nlarMomentumAux c (σ (s + 1) ω d) (s + 1)) :=
        le_min hv_pos.le hm_nn
      rw [abs_div, abs_mul, abs_abs, abs_of_nonneg hmin_nn, div_mul_cancel₀ _ hv_pos.ne']
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg ρ)
  have hmul : (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| ≤
      |ρ| * c⁻¹ ^ 2 / ((s : ℝ) + 2) := by
    calc (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d|
        = (σ (s + 1) ω d)⁻¹ ^ 2 * (|ρ_proc (s + 1) ω d| * |v (s + 1) ω d|) := by ring
      _ ≤ (σ (s + 1) ω d)⁻¹ ^ 2 * (|ρ| * nlarMomentumAux c (σ (s + 1) ω d) (s + 1)) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = |ρ| * c⁻¹ ^ 2 / ((s : ℝ) + 2) := by
          rw [nlarMomentumAux_def]
          have hσ_ne : σ (s + 1) ω d ≠ 0 := hσ_pos.ne'
          push_cast
          field_simp [hσ_ne]
          ring
  have hdiv : (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| * |b| /
      ((s : ℝ) + 1) ≤ (|ρ| * c⁻¹ ^ 2 / ((s : ℝ) + 2)) * |b| / ((s : ℝ) + 1) := by
    gcongr
  exact hdiv.trans_eq (by field_simp)

/-- Global norm clipping `globalClip b` with constant positive `c` and constant `b` satisfies
`HasNoiseScaleSummable`. -/
theorem nlarcm_hasNoiseScaleSummable
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ} {θ : ℕ → Ω → 𝒟 → ℝ}
    {c b : ℝ} (hc : 0 < c) {d : 𝒟} :
    HasNoiseScaleSummable μ ℱ (fun _ _ _ ↦ c) (fun _ _ _ ↦ b)
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') d := by
  rw [hasNoiseScaleSummable_iff]
  refine ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ stronglyMeasurable_const,
    fun _ ↦ Eventually.of_forall fun _ ↦ hc,
    fun _ ↦ Eventually.of_forall fun _ ↦ abs_globalClip_le b _ d,
    Eventually.of_forall fun _ ↦ ?_⟩
  have hsum : Summable (fun s : ℕ ↦ (c⁻¹ * b) ^ 2 * (1 / ((s : ℝ) + 1) ^ 2)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun s ↦ by push_cast; ring).mul_left ((c⁻¹ * b) ^ 2)
  exact hsum.congr fun s ↦ by rw [div_pow]; ring

/-- The reciprocal-rate dynamic momentum schedule `nlarMomentumWeight` with `nlarMomentumAux` and
`0 ≤ ρ ≤ 1` satisfies `HasMomentumDecay` for any velocity process `v` and rate process `ζ` whenever
`0 < c` and `b ≠ 0`. -/
theorem nlarcm_hasMomentumDecay
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {L : (𝒟 → ℝ) → ℝ} {θ v ζ ρ_proc σ : ℕ → Ω → 𝒟 → ℝ}
    {c b ρ : ℝ} (hc : 0 < c) (hb : b ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {d : 𝒟}
    (hσ : ∀ t, ∀ᵐ ω ∂μ, σ t ω d =
      noiseMag c (partialDeriv L d (θ t ω))
        (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d))
    (hρ : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMomentumWeight ρ (ζ t ω d) (nlarMomentumAux c (σ t ω d) t) (v t ω d)) :
    HasMomentumDecay μ σ ρ_proc v (fun _ _ _ ↦ b) d := by
  rw [hasMomentumDecay_iff]
  filter_upwards [ae_all_iff.mpr hσ, ae_all_iff.mpr hρ] with ω hω_σ hω_ρ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
    (summable_one_div_succ_mul_add_two.mul_left (c⁻¹ ^ 2 * |b|))
  have hσ_pos : 0 < σ (s + 1) ω d := by
    rw [hω_σ (s + 1)]
    exact noiseMag_pos hc fun hg ↦ globalClip_ne_zero hb hg
  have hbd : |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| ≤
      nlarMomentumAux c (σ (s + 1) ω d) (s + 1) := by
    rw [hω_ρ (s + 1)]
    exact abs_nlarMomentumWeight_mul_le hρ0 hρ1 (nlarMomentumAux_nonneg _ _ _)
  have hmul : (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| ≤
      c⁻¹ ^ 2 / ((s : ℝ) + 2) := by
    calc (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d|
        = (σ (s + 1) ω d)⁻¹ ^ 2 * (|ρ_proc (s + 1) ω d| * |v (s + 1) ω d|) := by ring
      _ ≤ (σ (s + 1) ω d)⁻¹ ^ 2 * nlarMomentumAux c (σ (s + 1) ω d) (s + 1) :=
          mul_le_mul_of_nonneg_left hbd (sq_nonneg _)
      _ = c⁻¹ ^ 2 / ((s : ℝ) + 2) := by
          rw [nlarMomentumAux_def]
          have hσ_ne : σ (s + 1) ω d ≠ 0 := hσ_pos.ne'
          push_cast
          field_simp [hσ_ne]
          ring
  have hdiv : (σ (s + 1) ω d)⁻¹ ^ 2 * |ρ_proc (s + 1) ω d| * |v (s + 1) ω d| * |b| /
      ((s : ℝ) + 1) ≤ (c⁻¹ ^ 2 / ((s : ℝ) + 2)) * |b| / ((s : ℝ) + 1) := by
    gcongr
  exact hdiv.trans_eq (by field_simp)

/-- Almost-sure convergence of `nlarMomentumEstimator` for `Nlarcm` under `uniformMeasure (-√3) √3`
noise, `0 < k`, `0 < c`, `b ≠ 0`, and `0 ≤ ρ ≤ 1`. -/
theorem nlarcm_converges
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ ρ_proc v σ ε : ℕ → Ω → 𝒟 → ℝ} {k b c ρ lam₀ : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k) (hc : 0 < c) (hb : b ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL_meas : Measurable L)
    (hL_diff : ∀ d' : 𝒟, ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d' u)) (x d'))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hmom_upd : HasNlarMomentumUpdate μ θ ρ_proc v
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') σ ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ_proc
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') γ d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hε_meas : ∀ t, Measurable (fun ω ↦ ε (t + 1) ω d))
    (hε_law : ∀ t,
      HasLaw (fun ω ↦ ε (t + 1) ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_indep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ)
    (hσ : ∀ t, ∀ᵐ ω ∂μ, σ t ω d =
      noiseMag c (partialDeriv L d (θ t ω))
        (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d))
    (hρ_eq : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMomentumWeight ρ
        (nlarMomentumRateSeq k lam₀ σ
          (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d)
        (nlarMomentumAux c (σ t ω d) t) (v t ω d)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') θ t d ω)
      atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ
      (fun t ω ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d) := fun t ↦
    stronglyMeasurable_globalClip (fun j ↦
      stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas (hL_diff j) t) d
  have hσ'_adp : StronglyAdapted ℱ (fun t ω ↦ noiseMag c (partialDeriv L d (θ t ω))
      (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) := fun t ↦
    stronglyMeasurable_noiseMag stronglyMeasurable_const
      (stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas (hL_diff d) t)
      (hF_adp t)
  have hζ'_adp : StronglyAdapted ℱ (fun t ω ↦ nlarMomentumRateSeq k lam₀
      (fun s ω' d' ↦ noiseMag c (partialDeriv L d' (θ s ω'))
        (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
      (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d) :=
    stronglyAdapted_nlarMomentumRateSeq hσ'_adp hF_adp (hθ_adp d)
  have hm'_adp : StronglyAdapted ℱ (fun t ω ↦ nlarMomentumAux c
      (noiseMag c (partialDeriv L d (θ t ω))
        (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) t) := fun t ↦ by
    have hm : Measurable[ℱ t] (fun ω ↦ c⁻¹ ^ 2 *
        (noiseMag c (partialDeriv L d (θ t ω))
          (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) ^ 2 / ((t : ℝ) + 1)) :=
      (measurable_const.mul ((hσ'_adp t).measurable.pow_const 2)).div_const _
    simpa only [nlarMomentumAux_def] using hm.stronglyMeasurable
  have hζ_ae : ∀ t, ∀ᵐ ω ∂μ,
      nlarMomentumRateSeq k lam₀ σ
        (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d =
      nlarMomentumRateSeq k lam₀
        (fun s ω' d' ↦ noiseMag c (partialDeriv L d' (θ s ω'))
          (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
        (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d := by
    intro t
    cases t with
    | zero => exact Eventually.of_forall fun _ ↦ rfl
    | succ r =>
      filter_upwards [ae_all_iff.mpr hσ] with ω hω_σ
      simp only [nlarMomentumRateSeq_succ, nlarMomentumEstimator_def, hω_σ]
  have hm_ae : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMomentumWeight ρ
        (nlarMomentumRateSeq k lam₀
          (fun s ω' d' ↦ noiseMag c (partialDeriv L d' (θ s ω'))
            (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
          (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d)
        (nlarMomentumAux c (noiseMag c (partialDeriv L d (θ t ω))
          (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) t)
        (v t ω d) := fun t ↦ by
    filter_upwards [hρ_eq t, hσ t, hζ_ae t] with ω hω_ρ hω_σ hω_ζ
    rw [hω_ρ, hω_σ, hω_ζ]
  have hpair_adp := stronglyAdapted_momVelRhoPair (ρ := ρ) (γ := γ d) hv₀ hζ'_adp hm'_adp hF_adp
  have hpair_ae := ae_eq_momVelRhoPair hv_rec hm_ae
  let vSurr : ℕ → Ω → 𝒟 → ℝ := fun t ω _ ↦
    (momVelRhoPair (fun ω' ↦ v 0 ω' d)
      (fun s ω' ↦ nlarMomentumRateSeq k lam₀
        (fun u ω'' d' ↦ noiseMag c (partialDeriv L d' (θ u ω''))
          (globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d'))
        (fun u ω'' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d') θ s ω' d)
      (fun s ω' ↦ nlarMomentumAux c (noiseMag c (partialDeriv L d (θ s ω'))
        (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d)) s)
      (fun s ω' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d) ρ (γ d) t ω).1
  let ρSurr : ℕ → Ω → 𝒟 → ℝ := fun t ω _ ↦
    (momVelRhoPair (fun ω' ↦ v 0 ω' d)
      (fun s ω' ↦ nlarMomentumRateSeq k lam₀
        (fun u ω'' d' ↦ noiseMag c (partialDeriv L d' (θ u ω''))
          (globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d'))
        (fun u ω'' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d') θ s ω' d)
      (fun s ω' ↦ nlarMomentumAux c (noiseMag c (partialDeriv L d (θ s ω'))
        (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d)) s)
      (fun s ω' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d) ρ (γ d) t ω).2
  have hmom_upd' : HasNlarMomentumUpdate μ θ ρSurr vSurr
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') σ ε γ d := by
    rw [hasNlarMomentumUpdate_iff]
    intro t
    filter_upwards [(hasNlarMomentumUpdate_iff ..).mp hmom_upd t,
      hpair_ae.1 t, hpair_ae.2 t] with ω hω hv_eq hρ_eq_t
    dsimp only [vSurr, ρSurr]
    rw [← hv_eq, ← hρ_eq_t, hω]
  have hv_rec' : HasNlarVelocityRecurrence μ vSurr ρSurr
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') γ d := by
    rw [hasNlarVelocityRecurrence_iff]
    exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hρ_surr_eq : ∀ t, ∀ᵐ ω ∂μ, ρSurr t ω d =
      nlarMomentumWeight ρ
        (nlarMomentumRateSeq k lam₀ σ
          (fun s ω' d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d') θ t ω d)
        (nlarMomentumAux c (σ t ω d) t) (vSurr t ω d) := fun t ↦ by
    filter_upwards [hρ_eq t, hpair_ae.1 t, hpair_ae.2 t] with ω hω_ρ hv_eq hρ_eq_t
    dsimp only [vSurr, ρSurr]
    rw [← hρ_eq_t, ← hv_eq, hω_ρ]
  have hres := th_momentum (ρ := ρSurr) (v := vSurr) (ζ₀ := fun _ _ ↦ lam₀)
    (F := fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')
    hk hL_meas (hL_diff d) hθ_adp hF_adp hpair_adp.2 hv₀ hmom_upd' hv_rec'
    (isNlarNoise_of_hasLaw_uniform hε_meas hε_law hε_indep) hgrad_nz
    (nlarcm_hasNoiseScaleSummable hc)
    (nlarcm_hasMomentumDecay (v := vSurr) (ρ_proc := ρSurr) hc hb hρ0 hρ1 hσ hρ_surr_eq)
    hσ (fun _ ↦ Eventually.of_forall fun _ hg ↦ globalClip_ne_zero hb hg)
  exact hres.mono fun _ h ↦ h.2

/-- Uniform two-sided bounds `B' ≤ |lowerClip B' (globalClip b g d)| ≤ |b|` whenever
`0 ≤ B' ≤ |b|`. -/
theorem nlarsm_clip_bounds {𝒟 : Type*} [Fintype 𝒟] {B' b : ℝ}
    (hB' : 0 ≤ B') (hBb' : B' ≤ |b|) (g : 𝒟 → ℝ) (d : 𝒟) :
    B' ≤ |lowerClip B' (globalClip b g d)| ∧ |lowerClip B' (globalClip b g d)| ≤ |b| :=
  ⟨le_abs_lowerClip hB' _,
    (abs_lowerClip_le hB' _).trans (max_le (abs_globalClip_le b g d) hBb')⟩

/-- The simplified dynamic momentum schedule with `nlarSimpleMomentumAux`, constant noise scale
`c'`, and `0 ≤ ρ ≤ 1` satisfies `HasSimpleMomentumDecay`. -/
theorem nlarsm_hasSimpleMomentumDecay
    {Ω 𝒟 : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {σ' ρ_proc ζ v : ℕ → Ω → 𝒟 → ℝ} {c' ρ : ℝ} {d : 𝒟}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hσ' : ∀ t, ∀ᵐ ω ∂μ, σ' t ω d = c')
    (hρ : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMomentumWeight ρ (ζ t ω d) (nlarSimpleMomentumAux t) (v t ω d)) :
    HasSimpleMomentumDecay μ σ' ρ_proc v d := by
  rw [hasSimpleMomentumDecay_iff]
  refine ⟨fun s ↦ (memLp_const c').ae_eq (EventuallyEq.symm (hσ' (s + 1))), ?_, ?_⟩
  · have hsum : Summable (fun s : ℕ ↦ c' ^ 2 * (1 / ((s : ℝ) + 1) ^ 2)) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
        fun s ↦ by push_cast; ring).mul_left (c' ^ 2)
    refine hsum.congr fun s ↦ ?_
    have hint : ∫ ω, (σ' (s + 1) ω d) ^ 2 ∂μ = c' ^ 2 := by
      have hae : (fun ω ↦ (σ' (s + 1) ω d) ^ 2) =ᵐ[μ] fun _ ↦ c' ^ 2 :=
        (hσ' (s + 1)).mono fun _ hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae hae, integral_const]
      simp
    rw [hint]
    ring
  · filter_upwards [ae_all_iff.mpr hρ] with ω hω_ρ
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun s ↦ ?_)
      summable_one_div_succ_mul_add_two
    have hbd : |ρ_proc (s + 1) ω d * v (s + 1) ω d| ≤ nlarSimpleMomentumAux (s + 1) := by
      rw [abs_mul, hω_ρ (s + 1)]
      exact abs_nlarMomentumWeight_mul_le hρ0 hρ1 (nlarSimpleMomentumAux_pos (s + 1)).le
    calc |ρ_proc (s + 1) ω d * v (s + 1) ω d| / ((s : ℝ) + 1)
        ≤ nlarSimpleMomentumAux (s + 1) / ((s : ℝ) + 1) := by gcongr
      _ = 1 / (((s : ℝ) + 1) * ((s : ℝ) + 2)) := by
          rw [nlarSimpleMomentumAux_def]
          push_cast
          field_simp
          ring

/-- Almost-sure convergence of `nlarSimpleMomentumEstimator` for `Nlarsm` under
`uniformMeasure (-√3) √3` noise, `0 < k`, `0 < B' ≤ |b|`, `0 < c'`, and `0 ≤ ρ ≤ 1`. -/
theorem nlarsm_converges
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ ρ_proc v σ' ε : ℕ → Ω → 𝒟 → ℝ} {k b ρ B' c' lam₀ : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k) (hB' : 0 < B') (hBb' : B' ≤ |b|) (hc' : 0 < c')
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hL_meas : Measurable L)
    (hL_diff : ∀ d' : 𝒟, ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d' u)) (x d'))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hv₀ : StronglyMeasurable[ℱ 0] (fun ω ↦ v 0 ω d))
    (hsimp_upd : HasNlarSimpleMomentumUpdate μ θ ρ_proc v
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) σ' ε γ d)
    (hv_rec : HasNlarVelocityRecurrence μ v ρ_proc
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) γ d)
    (hε_meas : ∀ t, Measurable (fun ω ↦ ε (t + 1) ω d))
    (hε_law : ∀ t,
      HasLaw (fun ω ↦ ε (t + 1) ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_indep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ)
    (hσ' : ∀ t, ∀ᵐ ω ∂μ, σ' t ω d = c')
    (hρ_eq : ∀ t, ∀ᵐ ω ∂μ, ρ_proc t ω d =
      nlarMomentumWeight ρ
        (nlarSimpleMomentumRateSeq k lam₀
          (fun s ω' d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
          θ t ω d)
        (nlarSimpleMomentumAux t) (v t ω d)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀)
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) θ t d ω)
      atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ
      (fun t ω ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) := fun t ↦
    stronglyMeasurable_lowerClip_comp (stronglyMeasurable_globalClip (fun j ↦
      stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas (hL_diff j) t) d)
  have hζ_adp : StronglyAdapted ℱ (fun t ω ↦ nlarSimpleMomentumRateSeq k lam₀
      (fun s ω' d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
      θ t ω d) :=
    stronglyAdapted_nlarSimpleMomentumRateSeq hF_adp (hθ_adp d)
  have hm_adp : StronglyAdapted ℱ (fun t _ ↦ nlarSimpleMomentumAux t) :=
    fun _ ↦ stronglyMeasurable_const
  have hpair_adp := stronglyAdapted_momVelRhoPair (ρ := ρ) (γ := γ d) hv₀ hζ_adp hm_adp hF_adp
  have hpair_ae := ae_eq_momVelRhoPair hv_rec hρ_eq
  let vSurr : ℕ → Ω → 𝒟 → ℝ := fun t ω _ ↦
    (momVelRhoPair (fun ω' ↦ v 0 ω' d)
      (fun s ω' ↦ nlarSimpleMomentumRateSeq k lam₀
        (fun u ω'' d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d'))
        θ s ω' d)
      (fun s _ ↦ nlarSimpleMomentumAux s)
      (fun s ω' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d))
      ρ (γ d) t ω).1
  let ρSurr : ℕ → Ω → 𝒟 → ℝ := fun t ω _ ↦
    (momVelRhoPair (fun ω' ↦ v 0 ω' d)
      (fun s ω' ↦ nlarSimpleMomentumRateSeq k lam₀
        (fun u ω'' d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ u ω'')) d'))
        θ s ω' d)
      (fun s _ ↦ nlarSimpleMomentumAux s)
      (fun s ω' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d))
      ρ (γ d) t ω).2
  have hsimp_upd' : HasNlarSimpleMomentumUpdate μ θ ρSurr vSurr
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d'))
      (fun _ _ _ ↦ c') ε γ d := by
    rw [hasNlarSimpleMomentumUpdate_iff]
    intro t
    filter_upwards [(hasNlarSimpleMomentumUpdate_iff ..).mp hsimp_upd t,
      hpair_ae.1 t, hpair_ae.2 t, hσ' t] with ω hω hv_eq hρ_eq_t hσ'_t
    dsimp only [vSurr, ρSurr]
    rw [← hv_eq, ← hρ_eq_t, ← hσ'_t, hω]
  have hv_rec' : HasNlarVelocityRecurrence μ vSurr ρSurr
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) γ d := by
    rw [hasNlarVelocityRecurrence_iff]
    exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hρ_surr_eq : ∀ t, ∀ᵐ ω ∂μ, ρSurr t ω d =
      nlarMomentumWeight ρ
        (nlarSimpleMomentumRateSeq k lam₀
          (fun s ω' d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω')) d'))
           θ t ω d)
        (nlarSimpleMomentumAux t) (vSurr t ω d) := fun t ↦ by
    filter_upwards [hρ_eq t, hpair_ae.1 t, hpair_ae.2 t] with ω hω_ρ hv_eq hρ_eq_t
    dsimp only [vSurr, ρSurr]
    rw [← hρ_eq_t, ← hv_eq, hω_ρ]
  have hres := prop_nlarsm (ρ := ρSurr) (v := vSurr) (ζ₀ := fun _ _ ↦ lam₀)
    (B' := B') (B := |b|)
    (F := fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d'))
    (σ' := fun _ _ _ ↦ c')
    hk hB' (hθ_adp d) hF_adp (fun _ ↦ stronglyMeasurable_const) hpair_adp.2 hv₀
    (fun t ↦ Eventually.of_forall fun ω ↦ nlarsm_clip_bounds hB'.le hBb' _ d)
    (fun _ ↦ Eventually.of_forall fun _ ↦ hc')
    hsimp_upd' hv_rec'
    (isNlarNoise_of_hasLaw_uniform hε_meas hε_law hε_indep)
    (nlarsm_hasSimpleMomentumDecay (ρ_proc := ρSurr) (v := vSurr) hρ0 hρ1
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hρ_surr_eq)
  exact hres.mono fun _ h ↦ h.2

/-- Almost-sure convergence of `nlarMomentumEstimator` for the zero-momentum `Nlarc` optimizer
under `HasNlarBasicUpdate` and `uniformMeasure (-√3) √3` noise. -/
theorem nlarc_converges
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ σ ε : ℕ → Ω → 𝒟 → ℝ} {k b c lam₀ : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k) (hc : 0 < c) (hb : b ≠ 0)
    (hL_meas : Measurable L)
    (hL_diff : ∀ d' : 𝒟, ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d' u)) (x d'))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hbasic : HasNlarBasicUpdate μ θ
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') σ ε γ d)
    (hgrad_nz : IsEventuallyNonzeroGrad μ L θ d)
    (hε_meas : ∀ t, Measurable (fun ω ↦ ε (t + 1) ω d))
    (hε_law : ∀ t,
      HasLaw (fun ω ↦ ε (t + 1) ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_indep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ)
    (hσ : ∀ t, ∀ᵐ ω ∂μ, σ t ω d =
      noiseMag c (partialDeriv L d (θ t ω))
        (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ nlarMomentumEstimator k (fun _ _ ↦ lam₀) σ
      (fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d') θ t d ω)
      atTop (𝓝 (γ d)) := by
  have hF_adp : StronglyAdapted ℱ
      (fun t ω ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d) := fun t ↦
    stronglyMeasurable_globalClip (fun j ↦
      stronglyMeasurable_partialDeriv_comp (fun s d' ↦ hθ_adp d' s) hL_meas (hL_diff j) t) d
  have hres := th_main (k' := fun _ _ _ ↦ k * lam₀) (k := fun _ _ _ ↦ k)
    (F := fun t ω d' ↦ globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')
    hL_meas (hL_diff d) hθ_adp hF_adp hbasic
    (isNlarNoise_of_hasLaw_uniform hε_meas hε_law hε_indep) hgrad_nz
    (nlarcm_hasNoiseScaleSummable hc)
    (hasEstimatorRegularity_of_const μ ℱ hk (ζ₀ := fun _ _ ↦ lam₀) σ _ stronglyMeasurable_const)
    hσ (fun _ ↦ Eventually.of_forall fun _ hg ↦ globalClip_ne_zero hb hg)
  exact hres.mono fun _ h ↦ h.congr fun _ ↦ by
    rw [nlarBasicEstimator_def, nlarMomentumEstimator_def]

/-- Almost-sure convergence of `nlarSimpleMomentumEstimator` for the zero-momentum `Nlars`
optimizer under `HasNlarBasicUpdate` and `uniformMeasure (-√3) √3` noise. -/
theorem nlars_converges
    {Ω 𝒟 : Type*} [Fintype 𝒟] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {L : (𝒟 → ℝ) → ℝ}
    {θ σ' ε : ℕ → Ω → 𝒟 → ℝ} {k b B' c' lam₀ : ℝ} {γ : 𝒟 → ℝ} {d : 𝒟}
    (hk : 0 < k) (hB' : 0 < B') (hBb' : B' ≤ |b|) (hc' : 0 < c')
    (hL_meas : Measurable L)
    (hL_diff : ∀ d' : 𝒟, ∀ x : 𝒟 → ℝ, DifferentiableAt ℝ
      (fun u : ℝ ↦ let _ := Classical.decEq 𝒟; L (Function.update x d' u)) (x d'))
    (hθ_adp : ∀ d', StronglyAdapted ℱ (fun t ω ↦ θ t ω d'))
    (hbasic : HasNlarBasicUpdate μ θ
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) σ' ε γ d)
    (hε_meas : ∀ t, Measurable (fun ω ↦ ε (t + 1) ω d))
    (hε_law : ∀ t,
      HasLaw (fun ω ↦ ε (t + 1) ω d) (uniformMeasure (-Real.sqrt 3) (Real.sqrt 3)) μ)
    (hε_indep : ∀ t,
      Indep (MeasurableSpace.comap (fun ω ↦ ε (t + 1) ω d) inferInstance) (ℱ t) μ)
    (hσ' : ∀ t, ∀ᵐ ω ∂μ, σ' t ω d = c') :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ nlarSimpleMomentumEstimator k (fun _ _ ↦ lam₀)
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) θ t d ω)
      atTop (𝓝 (γ d)) := by
  let vZero : ℕ → Ω → 𝒟 → ℝ := fun t ω d' ↦
    match t with
    | 0 => 0
    | s + 1 => -γ d' * lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ s ω)) d')
  have hsimp_upd : HasNlarSimpleMomentumUpdate μ θ (fun _ _ _ ↦ 0) vZero
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d'))
      σ' ε γ d := by
    rw [hasNlarSimpleMomentumUpdate_iff]
    intro t
    filter_upwards [(hasNlarBasicUpdate_iff ..).mp hbasic t] with ω hω
    simpa [zero_mul, zero_sub] using hω
  have hv_rec : HasNlarVelocityRecurrence μ vZero (fun _ _ _ ↦ 0)
      (fun t ω d' ↦ lowerClip B' (globalClip b (fun j ↦ partialDeriv L j (θ t ω)) d')) γ d := by
    rw [hasNlarVelocityRecurrence_iff]
    intro t
    exact Eventually.of_forall fun ω ↦ by simp [vZero]
  exact nlarsm_converges (ρ := 0) hk hB' hBb' hc' le_rfl zero_le_one
    hL_meas hL_diff hθ_adp stronglyMeasurable_const hsimp_upd hv_rec
    hε_meas hε_law hε_indep hσ'
    (fun _ ↦ Eventually.of_forall fun _ ↦ by simp [nlarMomentumWeight_def])

end NlarcmNlarsmAndZeroMomentum

end Papers.arxiv_2410_09943
