module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Papoutsellis, Zeljko Kereta, and
   Kostas Papafitsoros, "Why do we regularise in every iteration for imaging inverse problems?",
   arXiv:2411.00688 (staged 2024-11-01), https://arxiv.org/abs/2411.00688. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   algorithms, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Process.Adapted

import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The ProxSkip Algorithm: Stochastic Formulation, PGD Equivalence, and Linear Convergence

Formalization of Algorithm 4 and Subsection "The ProxSkip algorithm" from Evangelos
Papoutsellis, Zeljko Kereta, and Kostas Papafitsoros,
*Why do we regularise in every iteration for imaging inverse problems?* (`arXiv:2411.00688`).

Given an `L`-smooth `μ`-strongly convex objective `f : X → ℝ` with gradient `gradF : X → X` and a
proper convex lower semicontinuous regularizer `ψ : X → EReal` on a Hilbert space `X`, ProxSkip
evaluates the proximal operator `prox_{(γ / p) ψ}` only when an adapted Bernoulli coin `θ k` with
conditional success probability `p ∈ (0, 1]` lands `true`, maintaining a control variate `h k` that
absorbs skipped proximal updates.

## Main declarations

* `ImagingInverse.IsBernoulliLaw`, `ImagingInverse.IsBernoulliLaw.condExp_coin_false_eq`:
  adapted conditional Bernoulli(`p`) law for `θ : ℕ → Ω₀ → Bool`.
* `ImagingInverse.ProxSkipTrajectory`, `ImagingInverse.ProxSkipTrajectory.xHat`,
  `stronglyMeasurable_comp_state`, `finite_range_x`, `finite_range_h`, `stronglyAdapted_x`,
  `stronglyAdapted_h`, `integrable_comp_state`, `condExp_comp_succ`: stochastic trajectory of
  ProxSkip (Algorithm 4), finite-state adaptedness/integrability, and one-step conditional
  expectation formula.
* `ImagingInverse.exists_proxSkipTrajectory`: canonical construction via `PMF.ofFintype` on `Bool`
  and `Measure.infinitePi`.
* `ImagingInverse.ProxSkipTrajectory.ae_coin_true_of_p_eq_one`,
  `ImagingInverse.ProxSkipTrajectory.x_eq_proxGradIter_of_forall_true`,
  `ImagingInverse.ProxSkipTrajectory.ae_eq_proxGradIter_of_p_eq_one`: exact reduction to
  deterministic PGD (`TauCeti.proxGradIter`) when `p = 1`.
* `ImagingInverse.proxSkipLyapunov`,
  `ImagingInverse.ProxSkipTrajectory.condExp_proxSkipLyapunov_succ_le`,
  `ImagingInverse.ProxSkipTrajectory.integral_proxSkipLyapunov_le`,
  `ImagingInverse.proxSkip_rate_le_one_sub_div`,
  `ImagingInverse.ProxSkipTrajectory.integral_proxSkipLyapunov_le_optimal_prob`,
  `ImagingInverse.ProxSkipTrajectory.integral_proxSkipLyapunov_le_eps_of_log`,
  `ImagingInverse.ProxSkipTrajectory.expected_proxCalls_eq`,
  `ImagingInverse.expected_proxCalls_optimal_prob`,
  `ImagingInverse.ProxSkipTrajectory.ae_tendsto_x_proxSkip`,
  `ImagingInverse.ProxSkipTrajectory.ae_tendsto_h_proxSkip`: Mishchenko et al. (2022) linear
  convergence, optimal probability `p ≥ √(μ / L)`, complexity bounds, and a.s. convergence.
* `ImagingInverse.exists_nontrivial_proxSkipTrajectory`, `ImagingInverse.exists_not_isBernoulliLaw`:
  nontrivial intended-domain inhabitation and negative benchmark witnesses.

## Source correspondence

From `arxiv_version.tex` (`arXiv:2411.00688`):
* `\label{alg:ProxSkip}` (lines 221–242): `ImagingInverse.IsBernoulliLaw`,
  `ImagingInverse.ProxSkipTrajectory`, `ImagingInverse.ProxSkipTrajectory.xHat`,
  `ImagingInverse.exists_proxSkipTrajectory`.
* Subsection "The ProxSkip algorithm" (`\label{eq:optimal_prob}`, lines 244–256, and line 360):
  `ImagingInverse.ProxSkipTrajectory.ae_eq_proxGradIter_of_p_eq_one`,
  `ImagingInverse.proxSkipLyapunov`,
  `ImagingInverse.ProxSkipTrajectory.condExp_proxSkipLyapunov_succ_le`,
  `ImagingInverse.ProxSkipTrajectory.integral_proxSkipLyapunov_le`,
  `ImagingInverse.proxSkip_rate_le_one_sub_div`,
  `ImagingInverse.ProxSkipTrajectory.integral_proxSkipLyapunov_le_eps_of_log`,
  `ImagingInverse.ProxSkipTrajectory.expected_proxCalls_eq`,
  `ImagingInverse.expected_proxCalls_optimal_prob`,
  `ImagingInverse.ProxSkipTrajectory.ae_tendsto_x_proxSkip`,
  `ImagingInverse.ProxSkipTrajectory.ae_tendsto_h_proxSkip`.

## Formalization Notes

* Line 255 of `arxiv_version.tex` (`arXiv:2411.00688`) states
  that for `p = √(μ / L)` and iteration complexity `O((L / μ) log(1 / ε))`, the expected total
  number of proximal evaluations is `O((1 / √p) log(1 / ε))`. Multiplying `(L / μ) log(1 / ε)`
  by `p = √(μ / L)` yields `√(L / μ) log(1 / ε) = (1 / p) log(1 / ε)` (see
  `ImagingInverse.expected_proxCalls_optimal_prob`), rather than `(1 / √p) log(1 / ε)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ImagingInverse

/-! ### Bernoulli coin process and ProxSkip trajectory (Algorithm 4) -/

/-- Conditional Bernoulli(`p`) law for a coin-flip process `θ : ℕ → Ω₀ → Bool` adapted to a
filtration `ℱ`: at every step `k`, `ℙ(θ k = true | ℱ k) = p` almost surely. -/
structure IsBernoulliLaw {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (ℱ : Filtration ℕ mΩ₀) (θ : ℕ → Ω₀ → Bool) (p : ℝ) : Prop where
  /-- Conditional expectation of the `true`-coin indicator given `ℱ k` is `p` a.e. -/
  condExp_coin_eq : ∀ k : ℕ,
    μ₀[Set.indicator {ω : Ω₀ | θ k ω = true} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ₀] fun _ ↦ p

/-- Characterization of `ImagingInverse.IsBernoulliLaw` by conditional coin expectations. -/
@[simp, grind =]
theorem isBernoulliLaw_iff {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool} {p : ℝ} :
    IsBernoulliLaw μ₀ ℱ θ p ↔
      ∀ k : ℕ, μ₀[Set.indicator {ω : Ω₀ | θ k ω = true} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ₀]
        fun _ ↦ p :=
  ⟨fun h ↦ h.condExp_coin_eq, fun h ↦ ⟨h⟩⟩

/-- Defining condition for `ImagingInverse.IsBernoulliLaw`. -/
theorem isBernoulliLaw_def {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] (μ₀ : Measure Ω₀)
    (ℱ : Filtration ℕ mΩ₀) (θ : ℕ → Ω₀ → Bool) (p : ℝ) :
    IsBernoulliLaw μ₀ ℱ θ p = (∀ k : ℕ,
      μ₀[Set.indicator {ω : Ω₀ | θ k ω = true} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ₀] fun _ ↦ p) :=
  propext isBernoulliLaw_iff

namespace IsBernoulliLaw

/-- Under `IsBernoulliLaw μ₀ ℱ θ p` on a finite measure space, if `{ω | θ k ω = true}` is
measurable, then `𝔼[1_{θ k = false} | ℱ k] = 1 - p` almost surely. -/
theorem condExp_coin_false_eq {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsFiniteMeasure μ₀] {ℱ : Filtration ℕ mΩ₀} {θ : ℕ → Ω₀ → Bool} {p : ℝ}
    (h : IsBernoulliLaw μ₀ ℱ θ p) {k : ℕ} (hmeas : MeasurableSet {ω : Ω₀ | θ k ω = true}) :
    μ₀[Set.indicator {ω : Ω₀ | θ k ω = false} (fun _ ↦ (1 : ℝ)) | ℱ k] =ᵐ[μ₀]
      fun _ ↦ 1 - p := by
  have hind_eq : Set.indicator {ω : Ω₀ | θ k ω = false} (fun _ ↦ (1 : ℝ)) =
      (fun _ ↦ (1 : ℝ)) - Set.indicator {ω : Ω₀ | θ k ω = true} (fun _ ↦ (1 : ℝ)) := by
    ext ω; by_cases hθ : θ k ω = true <;> simp [hθ]
  have hint1 : Integrable (fun _ : Ω₀ ↦ (1 : ℝ)) μ₀ := integrable_const 1
  rw [hind_eq]
  refine (condExp_sub hint1 (hint1.indicator hmeas) (ℱ k)).trans ?_
  rw [condExp_const (ℱ.le k) (1 : ℝ)]
  filter_upwards [h.condExp_coin_eq k] with ω hω
  simpa [Pi.sub_apply] using congrArg (fun t ↦ (1 : ℝ) - t) hω

end IsBernoulliLaw

/-- Stochastic trajectory of the ProxSkip algorithm on a filtered measure space. -/
structure ProxSkipTrajectory {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    (gradF : X → X) (ψ : X → EReal) (γ p : ℝ) (μ₀ : Measure Ω₀) where
  /-- Underlying filtration tracking the Bernoulli coin history -/
  ℱ : Filtration ℕ mΩ₀
  /-- Initial primal iterate -/
  x₀ : X
  /-- Initial control variate -/
  h₀ : X
  /-- Primal iterate process -/
  x : ℕ → Ω₀ → X
  /-- Control variate process -/
  h : ℕ → Ω₀ → X
  /-- Bernoulli coin process controlling proximal evaluations -/
  θ : ℕ → Ω₀ → Bool
  /-- Positivity of the step size `γ` -/
  γ_pos : 0 < γ
  /-- Positivity of the proximal probability `p` -/
  p_pos : 0 < p
  /-- Upper bound `p ≤ 1` on the proximal probability -/
  p_le_one : p ≤ 1
  /-- Initial primal value -/
  x_zero : ∀ ω, x 0 ω = x₀
  /-- Initial control variate value -/
  h_zero : ∀ ω, h 0 ω = h₀
  /-- Primal update: gradient step with control variate, followed by conditional proximal map -/
  x_succ : ∀ k ω, let xHat := x k ω - γ • (gradF (x k ω) - h k ω); x (k + 1) ω =
    if θ k ω then TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (xHat - (γ / p) • h k ω)
    else xHat
  /-- Control variate update -/
  h_succ : ∀ k ω, let xHat := x k ω - γ • (gradF (x k ω) - h k ω);
    h (k + 1) ω = h k ω + (p / γ) • (x (k + 1) ω - xHat)
  /-- Measurability of the `k`-th coin outcome with respect to `ℱ (k + 1)` -/
  measurableSet_coin_eq : ∀ k b, MeasurableSet[ℱ (k + 1)] {ω : Ω₀ | θ k ω = b}
  /-- Conditional Bernoulli(`p`) distribution of the coin process -/
  coinLaw : IsBernoulliLaw μ₀ ℱ θ p

namespace ProxSkipTrajectory

section TrajectoryAPI

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {gradF : X → X} {ψ : X → EReal} {γ p : ℝ}
  {μ₀ : Measure Ω₀} (R : ProxSkipTrajectory gradF ψ γ p μ₀)

/-- Intermediate shifted gradient step `x̂_{k+1} = x_k - γ (∇f(x_k) - h_k)` in ProxSkip. -/
noncomputable def xHat (k : ℕ) (ω : Ω₀) : X := R.x k ω - γ • (gradF (R.x k ω) - R.h k ω)

/-- Defining formula for `ProxSkipTrajectory.xHat`. -/
theorem xHat_def (k : ℕ) (ω : Ω₀) :
    R.xHat k ω = R.x k ω - γ • (gradF (R.x k ω) - R.h k ω) := rfl

/-- Primal value taken along the proximal branch (`θ k ω = true`). -/
noncomputable def proxBranch (k : ℕ) (ω : Ω₀) : X :=
  TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (R.xHat k ω - (γ / p) • R.h k ω)

/-- Defining formula for `ProxSkipTrajectory.proxBranch`. -/
theorem proxBranch_def (k : ℕ) (ω : Ω₀) : R.proxBranch k ω =
    TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (R.xHat k ω - (γ / p) • R.h k ω) := rfl

/-- Control variate value taken along the proximal branch (`θ k ω = true`). -/
noncomputable def hProxBranch (k : ℕ) (ω : Ω₀) : X :=
  R.h k ω + (p / γ) • (R.proxBranch k ω - R.xHat k ω)

/-- Defining formula for `ProxSkipTrajectory.hProxBranch`. -/
theorem hProxBranch_def (k : ℕ) (ω : Ω₀) :
    R.hProxBranch k ω = R.h k ω + (p / γ) • (R.proxBranch k ω - R.xHat k ω) := rfl

/-- Branch form of the primal update `R.x (k + 1) ω`. -/
theorem x_succ_eq_ite (k : ℕ) (ω : Ω₀) :
    R.x (k + 1) ω = if R.θ k ω then R.proxBranch k ω else R.xHat k ω := by
  simpa [proxBranch_def, xHat_def] using R.x_succ k ω

/-- Branch form of the control variate update `R.h (k + 1) ω`. -/
theorem h_succ_eq_ite (k : ℕ) (ω : Ω₀) :
    R.h (k + 1) ω = if R.θ k ω then R.hProxBranch k ω else R.h k ω := by
  have hrec := R.h_succ k ω
  dsimp only at hrec
  rw [← R.xHat_def k ω, R.x_succ_eq_ite k ω] at hrec
  rw [hrec]; cases R.θ k ω <;> simp [hProxBranch_def]

/-- Complementary conditional expectation `𝔼[1_{θ k = false} | ℱ k] = 1 - p` a.e. -/
theorem condExp_coin_false_eq [IsFiniteMeasure μ₀] (k : ℕ) :
    μ₀[Set.indicator {ω : Ω₀ | R.θ k ω = false} (fun _ ↦ (1 : ℝ)) | R.ℱ k] =ᵐ[μ₀]
      fun _ ↦ 1 - p :=
  R.coinLaw.condExp_coin_false_eq (R.ℱ.le (k + 1) _ (R.measurableSet_coin_eq k true))

/-! ### Finite-state adaptedness, integrability, and one-step conditional expectation -/

private noncomputable def detState : (k : ℕ) → (Fin k → Bool) → X × X
  | 0, _ => (R.x₀, R.h₀)
  | k + 1, b =>
    let st := detState k (fun i : Fin k ↦ b i.castSucc)
    let xHat := st.1 - γ • (gradF st.1 - st.2)
    let xNext :=
      if b (Fin.last k) then
        TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (xHat - (γ / p) • st.2)
      else xHat
    (xNext, st.2 + (p / γ) • (xNext - xHat))

private def coinPrefix (k : ℕ) (ω : Ω₀) : Fin k → Bool :=
  fun i ↦ R.θ i.1 ω

private lemma state_eq_detState (k : ℕ) (ω : Ω₀) :
    (R.x k ω, R.h k ω) = R.detState k (R.coinPrefix k ω) := by
  induction k with
  | zero => simp [detState, R.x_zero, R.h_zero]
  | succ k ih =>
    have hpref : (fun i : Fin k ↦ R.coinPrefix (k + 1) ω i.castSucc) = R.coinPrefix k ω := rfl
    have hlast : R.coinPrefix (k + 1) ω (Fin.last k) = R.θ k ω := rfl
    have hx := congrArg Prod.fst ih
    have hh := congrArg Prod.snd ih
    dsimp only at hx hh
    ext
    · rw [R.x_succ k ω]; simp [detState, hpref, hlast, ← hx, ← hh]
    · rw [R.h_succ k ω]; simp [detState, hpref, hlast, ← hx, ← hh, ← R.x_succ k ω]

private lemma measurable_coinPrefix (k : ℕ) : Measurable[R.ℱ k] (R.coinPrefix k) := by
  rw [@measurable_pi_iff _ _ _ (R.ℱ k)]
  intro i s _
  have hpre : (fun ω ↦ R.coinPrefix k ω i) ⁻¹' s = ⋃ b ∈ s, {ω : Ω₀ | R.θ i.1 ω = b} := by
    ext ω; simp [coinPrefix]
  rw [hpre]
  exact MeasurableSet.biUnion s.to_countable fun b _ ↦
    R.ℱ.mono (Nat.succ_le_of_lt i.2) _ (R.measurableSet_coin_eq i.1 b)

/-- Any function of `(R.x k, R.h k)` is `R.ℱ k`-strongly measurable (regardless of regularity
of `gradF`, `ψ`, or `φ`), because the state depends only on finitely many prior coin flips. -/
theorem stronglyMeasurable_comp_state {E : Type*} [TopologicalSpace E]
    (φ : X → X → E) (k : ℕ) :
    StronglyMeasurable[R.ℱ k] (fun ω ↦ φ (R.x k ω) (R.h k ω)) := by
  let g : (Fin k → Bool) → E := fun b ↦ φ (R.detState k b).1 (R.detState k b).2
  have hcomp : (fun ω ↦ φ (R.x k ω) (R.h k ω)) = g ∘ R.coinPrefix k := by
    ext ω
    have hx := congrArg Prod.fst (R.state_eq_detState k ω)
    have hh := congrArg Prod.snd (R.state_eq_detState k ω)
    dsimp only at hx hh; simp [g, hx, hh]
  rw [hcomp]
  exact StronglyMeasurable.of_discrete.comp_measurable (R.measurable_coinPrefix k)

/-- At each step `k`, `R.x k` has finite range. -/
theorem finite_range_x (k : ℕ) : (Set.range (R.x k)).Finite := by
  refine (Set.finite_range (fun b : Fin k → Bool ↦ (R.detState k b).1)).subset ?_
  rintro y ⟨ω, rfl⟩
  exact ⟨R.coinPrefix k ω, (congrArg Prod.fst (R.state_eq_detState k ω)).symm⟩

/-- At each step `k`, `R.h k` has finite range. -/
theorem finite_range_h (k : ℕ) : (Set.range (R.h k)).Finite := by
  refine (Set.finite_range (fun b : Fin k → Bool ↦ (R.detState k b).2)).subset ?_
  rintro y ⟨ω, rfl⟩
  exact ⟨R.coinPrefix k ω, (congrArg Prod.snd (R.state_eq_detState k ω)).symm⟩

/-- The primal iterate process `R.x` is strongly adapted to `R.ℱ`. -/
theorem stronglyAdapted_x : StronglyAdapted R.ℱ R.x :=
  fun k ↦ R.stronglyMeasurable_comp_state (fun x _ ↦ x) k

/-- The control variate process `R.h` is strongly adapted to `R.ℱ`. -/
theorem stronglyAdapted_h : StronglyAdapted R.ℱ R.h :=
  fun k ↦ R.stronglyMeasurable_comp_state (fun _ h ↦ h) k

/-- On a finite measure space, any function of `(R.x k, R.h k)` is integrable. -/
theorem integrable_comp_state {E : Type*} [NormedAddCommGroup E] [IsFiniteMeasure μ₀]
    (φ : X → X → E) (k : ℕ) :
    Integrable (fun ω ↦ φ (R.x k ω) (R.h k ω)) μ₀ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ φ (R.x k ω) (R.h k ω)) μ₀ :=
    ((R.stronglyMeasurable_comp_state φ k).mono (R.ℱ.le k)).aestronglyMeasurable
  let C : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty
    (fun b : Fin k → Bool ↦ ‖φ (R.detState k b).1 (R.detState k b).2‖₊)
  refine Integrable.of_bound hmeas C (Eventually.of_forall fun ω ↦ ?_)
  have hx := congrArg Prod.fst (R.state_eq_detState k ω)
  have hh := congrArg Prod.snd (R.state_eq_detState k ω)
  dsimp only at hx hh; rw [hx, hh]
  exact NNReal.coe_le_coe.2
    (Finset.le_sup' (f := fun b : Fin k → Bool ↦ ‖φ (R.detState k b).1 (R.detState k b).2‖₊)
      (Finset.mem_univ (R.coinPrefix k ω)))

/-- One-step conditional expectation identity for any observable `φ (R.x (k + 1)) (R.h (k + 1))`
conditioned on `R.ℱ k`. -/
theorem condExp_comp_succ [IsFiniteMeasure μ₀] (φ : X → X → ℝ) (k : ℕ) :
    μ₀[fun ω ↦ φ (R.x (k + 1) ω) (R.h (k + 1) ω) | R.ℱ k] =ᵐ[μ₀]
      fun ω ↦ p * φ (R.proxBranch k ω) (R.hProxBranch k ω) +
        (1 - p) * φ (R.xHat k ω) (R.h k ω) := by
  let φ₁ : X → X → ℝ := fun u v ↦
    let xH := u - γ • (gradF u - v)
    let xP := TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (xH - (γ / p) • v)
    φ xP (v + (p / γ) • (xP - xH))
  let φ₂ : X → X → ℝ := fun u v ↦ φ (u - γ • (gradF u - v)) v
  let f₁ : Ω₀ → ℝ := fun ω ↦ φ₁ (R.x k ω) (R.h k ω)
  let f₂ : Ω₀ → ℝ := fun ω ↦ φ₂ (R.x k ω) (R.h k ω)
  let indT : Ω₀ → ℝ := {ω : Ω₀ | R.θ k ω = true}.indicator (fun _ ↦ (1 : ℝ))
  let indF : Ω₀ → ℝ := {ω : Ω₀ | R.θ k ω = false}.indicator (fun _ ↦ (1 : ℝ))
  have hmT : MeasurableSet {ω : Ω₀ | R.θ k ω = true} :=
    R.ℱ.le (k + 1) _ (R.measurableSet_coin_eq k true)
  have hmF : MeasurableSet {ω : Ω₀ | R.θ k ω = false} :=
    R.ℱ.le (k + 1) _ (R.measurableSet_coin_eq k false)
  have hprod₁_int : Integrable (f₁ * indT) μ₀ := by
    have h_eq : f₁ * indT = {ω : Ω₀ | R.θ k ω = true}.indicator f₁ := by
      ext ω; by_cases h : R.θ k ω = true <;> simp [indT, h]
    rw [h_eq]; exact (R.integrable_comp_state φ₁ k).indicator hmT
  have hprod₂_int : Integrable (f₂ * indF) μ₀ := by
    have h_eq : f₂ * indF = {ω : Ω₀ | R.θ k ω = false}.indicator f₂ := by
      ext ω; by_cases h : R.θ k ω = false <;> simp [indF, h]
    rw [h_eq]; exact (R.integrable_comp_state φ₂ k).indicator hmF
  have hdecomp : (fun ω ↦ φ (R.x (k + 1) ω) (R.h (k + 1) ω)) = f₁ * indT + f₂ * indF := by
    ext ω; rw [R.x_succ_eq_ite k ω, R.h_succ_eq_ite k ω]
    cases hθ : R.θ k ω <;>
      simp [f₁, f₂, φ₁, φ₂, indT, indF, hθ, proxBranch_def, hProxBranch_def, xHat_def]
  rw [hdecomp]
  refine (condExp_add hprod₁_int hprod₂_int (R.ℱ k)).trans ?_
  have h1 := condExp_mul_of_stronglyMeasurable_left (R.stronglyMeasurable_comp_state φ₁ k)
    hprod₁_int ((integrable_const (1 : ℝ)).indicator hmT)
  have h2 := condExp_mul_of_stronglyMeasurable_left (R.stronglyMeasurable_comp_state φ₂ k)
    hprod₂_int ((integrable_const (1 : ℝ)).indicator hmF)
  filter_upwards [h1, h2, R.coinLaw.condExp_coin_eq k, R.condExp_coin_false_eq k] with
    ω hω1 hω2 hωT hωF
  simp only [Pi.add_apply, Pi.mul_apply] at hω1 hω2 ⊢
  rw [hω1, hω2, hωT, hωF]
  simp only [φ₁, φ₂, proxBranch_def, hProxBranch_def, xHat_def]
  ring

end TrajectoryAPI

end ProxSkipTrajectory

/-! ### Canonical `Measure.infinitePi` construction of a ProxSkip trajectory -/

section InfinitePiConstruction

private noncomputable def coinPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]; simp [← ENNReal.ofReal_add hp0 (sub_nonneg.2 hp1)])

private noncomputable def canonicalCoinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ (coinPMF p hp0 hp1).toMeasure)

private instance instIsProbabilityMeasureCanonicalCoinMeasure
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (canonicalCoinMeasure p hp0 hp1) := by
  unfold canonicalCoinMeasure; infer_instance

private def canonicalCoinFiltration :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) where
  seq k := Filtration.piFinset (Finset.range k)
  mono' _ _ hij := Filtration.piFinset.mono (Finset.range_mono hij)
  le' k := Filtration.piFinset.le (Finset.range k)

private lemma isBernoulliLaw_canonicalCoinMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsBernoulliLaw (canonicalCoinMeasure p hp0 hp1) canonicalCoinFiltration
      (fun k ω ↦ ω k) p := by
  refine ⟨fun k ↦ ?_⟩
  let μ₀ := canonicalCoinMeasure p hp0 hp1
  have hindep_all : iIndepFun (fun (i : ℕ) (ω : ℕ → Bool) ↦ ω i) μ₀ :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  have hindep_fin := hindep_all.indepFun_finset {k} (Finset.range k) (by simp)
    (fun _ ↦ measurable_pi_apply _)
  have hindep_eval :
      IndepFun (fun ω : ℕ → Bool ↦ ω k) ((Finset.range k).restrict : (ℕ → Bool) → _) μ₀ :=
    hindep_fin.comp (measurable_pi_apply (⟨k, Finset.mem_singleton_self k⟩ : ({k} : Finset ℕ)))
      measurable_id
  have hsm : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → Bool ↦ ω k) inferInstance]
      (Set.indicator {ω : ℕ → Bool | ω k = true} (fun _ ↦ (1 : ℝ))) := by
    have heq : Set.indicator {ω : ℕ → Bool | ω k = true} (fun _ ↦ (1 : ℝ)) =
        (Set.indicator ({true} : Set Bool) (fun _ ↦ (1 : ℝ))) ∘ (fun ω : ℕ → Bool ↦ ω k) := by
      ext ω; by_cases h : ω k = true <;> simp [h]
    rw [heq]
    exact (stronglyMeasurable_const.indicator (measurableSet_singleton true)).comp_measurable
      (comap_measurable _)
  have hcond := condExp_indep_eq (measurable_pi_apply k).comap_le (canonicalCoinFiltration.le k)
    hsm ((IndepFun_iff_Indep _ _ _).1 hindep_eval)
  have hint_val :
      ∫ ω : ℕ → Bool, Set.indicator {ω : ℕ → Bool | ω k = true} (fun _ ↦ (1 : ℝ)) ω ∂μ₀ = p := by
    have hpre : {ω : ℕ → Bool | ω k = true} = (fun ω : ℕ → Bool ↦ ω k) ⁻¹' {true} := rfl
    rw [hpre, integral_indicator_const _
      ((measurableSet_singleton true).preimage (measurable_pi_apply k)), smul_eq_mul, mul_one,
      Measure.real, ← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton true)]
    change ((Measure.infinitePi (fun _ : ℕ ↦ (coinPMF p hp0 hp1).toMeasure)).map
      (fun ω ↦ ω k) {true}).toReal = p
    rw [Measure.infinitePi_map_eval,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
    simp [coinPMF, ENNReal.toReal_ofReal hp0]
  exact hcond.trans (Eventually.of_forall fun _ ↦ hint_val)

private noncomputable def canonicalProxSkipState {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (gradF : X → X) (ψ : X → EReal)
    (γ p : ℝ) (x₀ h₀ : X) : ℕ → (ℕ → Bool) → X × X
  | 0, _ => (x₀, h₀)
  | k + 1, ω =>
    let st := canonicalProxSkipState gradF ψ γ p x₀ h₀ k ω
    let xHat := st.1 - γ • (gradF st.1 - st.2)
    let xNext :=
      if ω k then TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (xHat - (γ / p) • st.2)
      else xHat
    (xNext, st.2 + (p / γ) • (xNext - xHat))

private noncomputable def canonicalProxSkipTrajectory {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (gradF : X → X) (ψ : X → EReal)
    {γ p : ℝ} (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p ≤ 1) (x₀ h₀ : X) :
    ProxSkipTrajectory gradF ψ γ p (canonicalCoinMeasure p hp0.le hp1) where
  ℱ := canonicalCoinFiltration
  x₀ := x₀
  h₀ := h₀
  x := fun k ω ↦ (canonicalProxSkipState gradF ψ γ p x₀ h₀ k ω).1
  h := fun k ω ↦ (canonicalProxSkipState gradF ψ γ p x₀ h₀ k ω).2
  θ := fun k ω ↦ ω k
  γ_pos := hγ
  p_pos := hp0
  p_le_one := hp1
  x_zero := fun _ ↦ rfl
  h_zero := fun _ ↦ rfl
  x_succ := fun _ _ ↦ rfl
  h_succ := fun _ _ ↦ rfl
  measurableSet_coin_eq := fun k b ↦ by
    let hk : k ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_self k)
    refine ⟨(fun g : (∀ i : Finset.range (k + 1), Bool) ↦ g ⟨k, hk⟩) ⁻¹' {b}, ?_, ?_⟩
    · exact (measurableSet_singleton b).preimage
        (measurable_pi_apply (⟨k, hk⟩ : Finset.range (k + 1)))
    · ext ω; simp
  coinLaw := isBernoulliLaw_canonicalCoinMeasure p hp0.le hp1

/-- **Canonical existence of a ProxSkip trajectory:** for any Hilbert space `X`, gradient map
`gradF`, regularizer `ψ`, stepsize `γ > 0`, probability `p ∈ (0, 1]`, and initialization
`(x₀, h₀)`, there exist a probability space `(Ω₀, μ₀)` and a `ProxSkipTrajectory` starting from
`(x₀, h₀)`. -/
theorem exists_proxSkipTrajectory {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (gradF : X → X) (ψ : X → EReal) {γ p : ℝ}
    (hγ : 0 < γ) (hp0 : 0 < p) (hp1 : p ≤ 1) (x₀ h₀ : X) :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
      @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧
      ∃ R : @ProxSkipTrajectory X _ _ _ Ω₀ mΩ₀ gradF ψ γ p μ₀,
        R.x₀ = x₀ ∧ R.h₀ = h₀ :=
  ⟨ℕ → Bool, inferInstance, canonicalCoinMeasure p hp0.le hp1, inferInstance,
    canonicalProxSkipTrajectory gradF ψ hγ hp0 hp1 x₀ h₀, rfl, rfl⟩

end InfinitePiConstruction

/-! ### Exact `p = 1` equivalence with Proximal Gradient Descent -/

namespace ProxSkipTrajectory

section PGDCoincidence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {gradF : X → X} {ψ : X → EReal} {γ p : ℝ}
  {μ₀ : Measure Ω₀} (R : ProxSkipTrajectory gradF ψ γ p μ₀)

/-- When `p = 1`, each Bernoulli coin `R.θ k` equals `true` almost surely. -/
theorem ae_coin_true_of_p_eq_one [IsFiniteMeasure μ₀] (hp : p = 1) (k : ℕ) :
    ∀ᵐ ω ∂μ₀, R.θ k ω = true := by
  have hmF := R.ℱ.le (k + 1) _ (R.measurableSet_coin_eq k false)
  have hint_eq : ∫ ω, Set.indicator {ω : Ω₀ | R.θ k ω = false} (fun _ ↦ (1 : ℝ)) ω ∂μ₀ = 0 := by
    rw [← integral_condExp (R.ℱ.le k)]
    have hcond : μ₀[Set.indicator {ω : Ω₀ | R.θ k ω = false} (fun _ ↦ (1 : ℝ)) | R.ℱ k] =ᵐ[μ₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [R.condExp_coin_false_eq k] with ω hω; simpa [hp] using hω
    rw [integral_congr_ae hcond, integral_zero]
  rw [integral_indicator_const _ hmF, smul_eq_mul, mul_one, Measure.real,
    ENNReal.toReal_eq_zero_iff] at hint_eq
  have hzero : μ₀ {ω : Ω₀ | R.θ k ω = false} = 0 := hint_eq.resolve_right (measure_ne_top μ₀ _)
  rw [ae_iff]
  have hset : {ω : Ω₀ | ¬ R.θ k ω = true} = {ω : Ω₀ | R.θ k ω = false} := by
    ext ω; cases R.θ k ω <;> simp
  rwa [hset]

/-- Whenever `p = 1` and all coin flips at sample point `ω` equal `true`, the ProxSkip primal
iterates coincide identically with deterministic proximal gradient descent (`TauCeti.proxGradIter`)
from `R.x₀` regardless of the initial control variate `R.h₀`. -/
theorem x_eq_proxGradIter_of_forall_true (hp : p = 1) {ω : Ω₀} (hω : ∀ k, R.θ k ω = true)
    (k : ℕ) : R.x k ω = TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k := by
  induction k with
  | zero => rw [R.x_zero ω, TauCeti.proxGradIter_zero]
  | succ k ih =>
    have hp1 : γ / p = γ := by rw [hp, div_one]
    rw [R.x_succ_eq_ite k ω, hω k]; simp only [↓reduceIte]
    rw [R.proxBranch_def, R.xHat_def, hp1, TauCeti.proxGradIter_succ, TauCeti.proxGradStep_def, ih,
      Real.coe_toNNReal γ R.γ_pos.le]
    have harg : (TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k -
          γ • (gradF (TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k) - R.h k ω)) -
        γ • R.h k ω = TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k -
          γ • gradF (TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k) := by
      rw [smul_sub]; abel
    rw [harg]

/-- When `p = 1`, the entire ProxSkip primal sequence coincides almost surely with deterministic
proximal gradient descent (`TauCeti.proxGradIter`) from `R.x₀`. -/
theorem ae_eq_proxGradIter_of_p_eq_one [IsFiniteMeasure μ₀] (hp : p = 1) :
    ∀ᵐ ω ∂μ₀, ∀ k, R.x k ω = TauCeti.proxGradIter gradF ψ (Real.toNNReal γ) R.x₀ k := by
  filter_upwards [ae_all_iff.2 (R.ae_coin_true_of_p_eq_one hp)] with ω hω k
  exact R.x_eq_proxGradIter_of_forall_true hp hω k

end PGDCoincidence

end ProxSkipTrajectory

/-! ### Mishchenko et al. (2022) Linear Convergence and Complexity Bounds -/

section LyapunovConvergence

/-- Lyapunov potential `‖x - xStar‖^2 + (γ / p)^2 * ‖h - hStar‖^2` for ProxSkip. -/
noncomputable def proxSkipLyapunov {X : Type*} [NormedAddCommGroup X]
    (γ p : ℝ) (xStar hStar x h : X) : ℝ :=
  ‖x - xStar‖ ^ 2 + (γ / p) ^ 2 * ‖h - hStar‖ ^ 2

/-- Defining formula for `ImagingInverse.proxSkipLyapunov`. -/
theorem proxSkipLyapunov_def {X : Type*} [NormedAddCommGroup X] (γ p : ℝ) (xStar hStar x h : X) :
    proxSkipLyapunov γ p xStar hStar x h = ‖x - xStar‖ ^ 2 + (γ / p) ^ 2 * ‖h - hStar‖ ^ 2 := rfl

/-- `proxSkipLyapunov` is everywhere nonnegative. -/
theorem proxSkipLyapunov_nonneg {X : Type*} [NormedAddCommGroup X] (γ p : ℝ) (xStar hStar x h : X) :
    0 ≤ proxSkipLyapunov γ p xStar hStar x h := by rw [proxSkipLyapunov_def]; positivity

private lemma norm_sub_sq_le_proxSkipLyapunov {X : Type*} [NormedAddCommGroup X]
    (γ p : ℝ) (xStar hStar x h : X) : ‖x - xStar‖ ^ 2 ≤ proxSkipLyapunov γ p xStar hStar x h := by
  rw [proxSkipLyapunov_def]; linarith [mul_nonneg (sq_nonneg (γ / p)) (sq_nonneg ‖h - hStar‖)]

private lemma mul_norm_sub_sq_le_proxSkipLyapunov {X : Type*} [NormedAddCommGroup X]
    (γ p : ℝ) (xStar hStar x h : X) :
    (γ / p) ^ 2 * ‖h - hStar‖ ^ 2 ≤ proxSkipLyapunov γ p xStar hStar x h := by
  rw [proxSkipLyapunov_def]; linarith [sq_nonneg ‖x - xStar‖]

private lemma tendsto_of_tendsto_norm_sub_sq {X : Type*} [NormedAddCommGroup X]
    {v : ℕ → X} {xLim : X} (hsq : Tendsto (fun k ↦ ‖v k - xLim‖ ^ 2) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 xLim) := by
  rw [Metric.tendsto_atTop] at hsq ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
  rw [dist_eq_norm]; nlinarith [norm_nonneg (v k - xLim)]

private lemma proximalMap_fixed_at_min {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {gradF : X → X} {ψ : X → EReal}
    {μ L τ : ℝ} {xStar : X} (hμ : 0 < μ) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hψ : TauCeti.IsProper ψ)
    (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous ψ)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar) (hτ : 0 < τ) :
    xStar = TauCeti.proximalMap ψ (Real.toNNReal τ) (xStar - τ • gradF xStar) := by
  have hf_conv : ConvexOn ℝ Set.univ f := strongConvexOn_zero.1 (hf.mono hμ.le)
  have hsub : -gradF xStar ∈ TauCeti.subdifferential (innerₗ X) ψ xStar :=
    (TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hψ hconv hf_conv
      hsmooth.hasFDerivAt xStar).2 (isMinOn_univ_iff.1 hmin)
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  have hτ_coe : ((Real.toNNReal τ : ℝ≥0) : ℝ) = τ := Real.coe_toNNReal τ hτ.le
  refine (TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hψ hconv hlsc hτ_nn).2 ?_
  rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hψ hconv hτ_nn, hτ_coe]
  have hvec : τ⁻¹ • ((xStar - τ • gradF xStar) - xStar) = -gradF xStar := by
    rw [sub_sub_cancel_left, smul_neg, inv_smul_smul₀ hτ.ne']
  rwa [hvec]

private lemma expected_proxSkip_algebraic_identity {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] (p : ℝ) (w b : X) :
    p * ‖w - (1 - p) • b‖ ^ 2 + (1 - p) * ‖w + p • b‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 =
      ‖w‖ ^ 2 + (1 - p ^ 2) * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    real_inner_smul_right, real_inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]; ring

private lemma deterministic_proxSkipLyapunov_step_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {f : X → ℝ} {gradF : X → X} {ψ : X → EReal}
    {μ L γ p : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L) (hf : StrongConvexOn Set.univ μ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f gradF) (hψ : TauCeti.IsProper ψ)
    (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous ψ)
    (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar) (hγ0 : 0 < γ)
    (hγ : γ ≤ 2 / (μ + L)) (hp0 : 0 < p) (x h : X) :
    let xHat := x - γ • (gradF x - h)
    let xProx := TauCeti.proximalMap ψ (Real.toNNReal (γ / p)) (xHat - (γ / p) • h)
    let hProx := h + (p / γ) • (xProx - xHat)
    p * proxSkipLyapunov γ p xStar (gradF xStar) xProx hProx +
        (1 - p) * proxSkipLyapunov γ p xStar (gradF xStar) xHat h ≤
      max ((1 - γ * μ) ^ 2) (1 - p ^ 2) * proxSkipLyapunov γ p xStar (gradF xStar) x h := by
  intro xHat xProx hProx
  set τ : ℝ := γ / p
  have hτ : 0 < τ := div_pos hγ0 hp0
  have hτ_nn : 0 < Real.toNNReal τ := Real.toNNReal_pos.2 hτ
  set u : X := xHat - τ • h
  set uStar : X := xStar - τ • gradF xStar
  have hxStar_fix : xStar = TauCeti.proximalMap ψ (Real.toNNReal τ) uStar :=
    proximalMap_fixed_at_min hμ hf hsmooth hψ hconv hlsc hmin hτ
  have hfirm := TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hψ hconv hlsc hτ_nn u uStar
  have hx_eq : xProx - xStar =
      TauCeti.proximalMap ψ (Real.toNNReal τ) u -
        TauCeti.proximalMap ψ (Real.toNNReal τ) uStar := by rw [← hxStar_fix]
  have hh_diff :
      (u - TauCeti.proximalMap ψ (Real.toNNReal τ) u) -
          (uStar - TauCeti.proximalMap ψ (Real.toNNReal τ) uStar) =
        -(τ • (hProx - gradF xStar)) := by
    rw [← hxStar_fix]
    have hτhProx : τ • hProx = xProx - u := by
      have hscale : τ * (p / γ) = 1 := by simp only [τ]; field_simp [hγ0.ne', hp0.ne']
      simp only [hProx, u, smul_add, smul_smul, hscale, one_smul]; abel
    have hτhStar : τ • gradF xStar = xStar - uStar := by simp [uStar]
    rw [smul_sub, hτhProx, hτhStar]; abel
  have hprox_lyap :
      proxSkipLyapunov γ p xStar (gradF xStar) xProx hProx ≤ ‖u - uStar‖ ^ 2 := by
    have hh_norm : ‖(u - TauCeti.proximalMap ψ (Real.toNNReal τ) u) -
          (uStar - TauCeti.proximalMap ψ (Real.toNNReal τ) uStar)‖ ^ 2 =
        (γ / p) ^ 2 * ‖hProx - gradF xStar‖ ^ 2 := by
      rw [hh_diff, norm_neg, norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
    rw [proxSkipLyapunov_def, hx_eq, ← hh_norm]; exact hfirm
  set w : X := (x - γ • gradF x) - (xStar - γ • gradF xStar)
  set b : X := (γ / p) • (h - gradF xStar)
  have ha_eq : xHat - xStar = w + p • b := by
    rw [smul_smul, mul_div_cancel₀ _ hp0.ne']; simp only [xHat, w, smul_sub]; abel
  have hu_eq : u - uStar = w - (1 - p) • b := by
    have hbu : u - uStar = (xHat - xStar) - b := by simp only [u, uStar, b, τ, smul_sub]; abel
    rw [hbu, ha_eq, sub_smul, one_smul]; abel
  have hb_norm : ‖b‖ ^ 2 = (γ / p) ^ 2 * ‖h - gradF xStar‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hτ.le, mul_pow]
  have hstep1 : p * proxSkipLyapunov γ p xStar (gradF xStar) xProx hProx +
        (1 - p) * proxSkipLyapunov γ p xStar (gradF xStar) xHat h ≤
      p * ‖w - (1 - p) • b‖ ^ 2 + (1 - p) * ‖w + p • b‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hprox_lyap hp0.le
    rw [hu_eq] at h1
    have h2 : (1 - p) * proxSkipLyapunov γ p xStar (gradF xStar) xHat h =
        (1 - p) * ‖w + p • b‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 := by
      rw [proxSkipLyapunov_def, ha_eq, hb_norm]; ring
    linarith
  have hw_le : ‖w‖ ^ 2 ≤ (1 - γ * μ) ^ 2 * ‖x - xStar‖ ^ 2 := by
    simpa only [w, mul_comm μ γ] using
      TauCeti.norm_gradStep_sub_sq_le_of_strongConvexOn_of_hasLipschitzGrad
        hμ hL hf hsmooth hγ0.le hγ x xStar
  set ρ : ℝ := max ((1 - γ * μ) ^ 2) (1 - p ^ 2)
  have h3 : ‖w‖ ^ 2 + (1 - p ^ 2) * ‖b‖ ^ 2 ≤
      ρ * ‖x - xStar‖ ^ 2 + ρ * ((γ / p) ^ 2 * ‖h - gradF xStar‖ ^ 2) := by
    have ha_le := mul_le_mul_of_nonneg_right (le_max_left ((1 - γ * μ) ^ 2) (1 - p ^ 2))
      (sq_nonneg ‖x - xStar‖)
    have hb_le := mul_le_mul_of_nonneg_right (le_max_right ((1 - γ * μ) ^ 2) (1 - p ^ 2))
      (sq_nonneg ‖b‖)
    rw [hb_norm] at hb_le ⊢; linarith
  calc p * proxSkipLyapunov γ p xStar (gradF xStar) xProx hProx +
        (1 - p) * proxSkipLyapunov γ p xStar (gradF xStar) xHat h
      ≤ p * ‖w - (1 - p) • b‖ ^ 2 + (1 - p) * ‖w + p • b‖ ^ 2 + (1 - p) * ‖b‖ ^ 2 := hstep1
    _ = ‖w‖ ^ 2 + (1 - p ^ 2) * ‖b‖ ^ 2 := expected_proxSkip_algebraic_identity p w b
    _ ≤ ρ * ‖x - xStar‖ ^ 2 + ρ * ((γ / p) ^ 2 * ‖h - gradF xStar‖ ^ 2) := h3
    _ = ρ * proxSkipLyapunov γ p xStar (gradF xStar) x h := by rw [proxSkipLyapunov_def]; ring

/-- Contraction rate bound: for any `0 < μ`, `0 < L`, `0 < γ ≤ 2 / (μ + L)`, and `0 < p`,
`max ((1 - γ * μ) ^ 2) (1 - p ^ 2) < 1`. -/
theorem proxSkip_rate_lt_one {μ L γ p : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hγ0 : 0 < γ) (hγ : γ ≤ 2 / (μ + L)) (hp0 : 0 < p) :
    max ((1 - γ * μ) ^ 2) (1 - p ^ 2) < 1 := by
  have hmul : γ * (μ + L) ≤ 2 := (le_div_iff₀ (add_pos hμ hL)).1 hγ
  have hγμ_lt : γ * μ < 2 := by linarith [mul_pos hγ0 hL]
  exact max_lt (by nlinarith [mul_pos hγ0 hμ]) (by nlinarith [sq_pos_of_pos hp0])

/-- Optimal probability bound: when `0 < μ ≤ L` and `Real.sqrt (μ / L) ≤ p`, the ProxSkip
contraction factor at stepsize `γ = 1 / L` satisfies
`max ((1 - (1 / L) * μ) ^ 2) (1 - p ^ 2) ≤ 1 - μ / L` and `1 - μ / L < 1`. -/
theorem proxSkip_rate_le_one_sub_div {μ L p : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hμL : μ ≤ L) (hp : Real.sqrt (μ / L) ≤ p) :
    max ((1 - (1 / L) * μ) ^ 2) (1 - p ^ 2) ≤ 1 - μ / L ∧ 1 - μ / L < 1 := by
  have hdiv_pos : 0 < μ / L := div_pos hμ hL
  have hdiv_le : μ / L ≤ 1 := (div_le_one hL).2 hμL
  have h1 : (1 - (1 / L) * μ) ^ 2 ≤ 1 - μ / L := by rw [one_div_mul_eq_div]; nlinarith
  have hsq : μ / L ≤ p ^ 2 := (Real.sq_sqrt hdiv_pos.le).symm.trans_le
    ((sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hp)).2 hp)
  exact ⟨max_le h1 (by linarith), by linarith⟩

namespace ProxSkipTrajectory

section Convergence

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {gradF : X → X} {ψ : X → EReal} {γ p : ℝ}
  {μ₀ : Measure Ω₀} (R : ProxSkipTrajectory gradF ψ γ p μ₀)

/-- **One-step conditional Lyapunov contraction:** under `0 < μ`, `0 < L`,
`StrongConvexOn Set.univ μ f`, `TauCeti.HasLipschitzGrad L f gradF`, proper convex lsc `ψ`,
minimizer `xStar` of `f + ψ`, and stepsize `γ ≤ 2 / (μ + L)`, the conditional expectation of the
Lyapunov potential at step `k + 1` contracts by `max ((1 - γ * μ) ^ 2) (1 - p ^ 2)`. -/
theorem condExp_proxSkipLyapunov_succ_le [IsFiniteMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ : γ ≤ 2 / (μ + L)) (k : ℕ) :
    μ₀[fun ω ↦ proxSkipLyapunov γ p xStar (gradF xStar) (R.x (k + 1) ω) (R.h (k + 1) ω) |
        R.ℱ k] ≤ᵐ[μ₀]
      fun ω ↦ max ((1 - γ * μ) ^ 2) (1 - p ^ 2) *
        proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω) := by
  filter_upwards [R.condExp_comp_succ (proxSkipLyapunov γ p xStar (gradF xStar)) k] with ω hω
  rw [hω]
  exact deterministic_proxSkipLyapunov_step_le hμ hL hf hsmooth hψ hconv hlsc hmin
    R.γ_pos hγ R.p_pos (R.x k ω) (R.h k ω)

/-- **Expected Lyapunov geometric decay:** for every `k : ℕ`,
`𝔼[Ψ_k] ≤ max ((1 - γ * μ) ^ 2) (1 - p ^ 2) ^ k * Ψ_0`. -/
theorem integral_proxSkipLyapunov_le [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ : γ ≤ 2 / (μ + L)) (k : ℕ) :
    ∫ ω, proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω) ∂μ₀ ≤
      (max ((1 - γ * μ) ^ 2) (1 - p ^ 2)) ^ k *
        proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀ := by
  let Ψ : ℕ → Ω₀ → ℝ :=
    fun j ω ↦ proxSkipLyapunov γ p xStar (gradF xStar) (R.x j ω) (R.h j ω)
  let ρ : ℝ := max ((1 - γ * μ) ^ 2) (1 - p ^ 2)
  let Δ : ℕ → ℝ := fun j ↦ ∫ ω, Ψ j ω ∂μ₀
  have hΔ_nonneg : ∀ j ≥ 0, 0 ≤ Δ j :=
    fun j _ ↦ integral_nonneg fun ω ↦ proxSkipLyapunov_nonneg _ _ _ _ _ _
  have hΔ_step : ∀ j ≥ 0, (1 - ρ) * Δ j ≤ Δ j - Δ (j + 1) := by
    intro j _
    have hcond := R.condExp_proxSkipLyapunov_succ_le hμ hL hf hsmooth hψ hconv hlsc hmin hγ j
    have hint_rhs : Integrable (fun ω ↦ ρ * Ψ j ω) μ₀ :=
      (R.integrable_comp_state (proxSkipLyapunov γ p xStar (gradF xStar)) j).const_mul ρ
    have hmono := integral_mono_ae integrable_condExp hint_rhs hcond
    rw [integral_condExp (R.ℱ.le j), integral_const_mul] at hmono
    change Δ (j + 1) ≤ ρ * Δ j at hmono; linarith
  have hpow := Optimization.linear_descent_le_pow hΔ_nonneg hΔ_step (Nat.zero_le k)
  rw [Nat.sub_zero, sub_sub_cancel] at hpow
  have hΔ0 : Δ 0 = proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀ := by
    change ∫ ω, proxSkipLyapunov γ p xStar (gradF xStar) (R.x 0 ω) (R.h 0 ω) ∂μ₀ = _
    simp_rw [R.x_zero, R.h_zero]; rw [integral_const, probReal_univ, one_smul]
  rwa [hΔ0] at hpow

/-- **Linear convergence at optimal probability `p ≥ √(μ / L)`:** with `γ = 1 / L`, `μ ≤ L`,
and `√(μ / L) ≤ p`, the expected Lyapunov potential decays at rate
`(1 - μ / L) ^ k`. -/
theorem integral_proxSkipLyapunov_le_optimal_prob [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ_eq : γ = 1 / L) (hp_opt : Real.sqrt (μ / L) ≤ p) (k : ℕ) :
    ∫ ω, proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω) ∂μ₀ ≤
      (1 - μ / L) ^ k * proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀ := by
  have hγ_le : γ ≤ 2 / (μ + L) := by rw [hγ_eq, div_le_div_iff₀ hL (add_pos hμ hL)]; linarith
  have hrate := R.integral_proxSkipLyapunov_le hμ hL hf hsmooth hψ hconv hlsc hmin hγ_le k
  have hρ_le : max ((1 - γ * μ) ^ 2) (1 - p ^ 2) ≤ 1 - μ / L := by
    rw [hγ_eq]; exact (proxSkip_rate_le_one_sub_div hμ hL hμL hp_opt).1
  have hpow : (max ((1 - γ * μ) ^ 2) (1 - p ^ 2)) ^ k ≤ (1 - μ / L) ^ k :=
    pow_le_pow_left₀ (le_max_of_le_left (sq_nonneg _)) hρ_le k
  exact hrate.trans (mul_le_mul_of_nonneg_right hpow (proxSkipLyapunov_nonneg _ _ _ _ _ _))

/-- **Iteration complexity bound:** with `γ = 1 / L`, `μ ≤ L`,
`√(μ / L) ≤ p`, `ε > 0`, and `Ψ₀ ≥ Ψ_0` (`Ψ₀ > 0`), any `k ≥ (L / μ) * log(Ψ₀ / ε)` guarantees
`𝔼[Ψ_k] ≤ ε`. -/
theorem integral_proxSkipLyapunov_le_eps_of_log [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ_eq : γ = 1 / L) (hp_opt : Real.sqrt (μ / L) ≤ p)
    {ε Ψ₀ : ℝ} (hε : 0 < ε) (hΨ₀_pos : 0 < Ψ₀)
    (hΨ₀ : proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀ ≤ Ψ₀)
    {k : ℕ} (hk : (L / μ) * Real.log (Ψ₀ / ε) ≤ k) :
    ∫ ω, proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω) ∂μ₀ ≤ ε := by
  have hopt := R.integral_proxSkipLyapunov_le_optimal_prob
    hμ hL hμL hf hsmooth hψ hconv hlsc hmin hγ_eq hp_opt k
  have hpow_exp : (1 - μ / L) ^ k ≤ Real.exp (-(μ / L) * k) := by
    calc (1 - μ / L) ^ k ≤ (Real.exp (-(μ / L))) ^ k :=
          pow_le_pow_left₀ (sub_nonneg.2 ((div_le_one hL).2 hμL))
            (by linarith [Real.add_one_le_exp (-(μ / L))]) k
      _ = Real.exp (-(μ / L) * k) := by rw [← Real.exp_nat_mul]; ring_nf
  have hmul_log : Real.log (Ψ₀ / ε) ≤ (μ / L) * k := by
    have hmul := mul_le_mul_of_nonneg_left hk (div_pos hμ hL).le
    have hcancel : (μ / L) * (L / μ) = 1 := by field_simp [hμ.ne', hL.ne']
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hexp_le : Real.exp (-(μ / L) * k) ≤ ε / Ψ₀ := by
    have hneg : -(μ / L) * k ≤ Real.log (ε / Ψ₀) := by
      rw [Real.log_div hε.ne' hΨ₀_pos.ne', ← neg_sub, ← Real.log_div hΨ₀_pos.ne' hε.ne']; linarith
    exact (Real.exp_le_exp.2 hneg).trans_eq (Real.exp_log (div_pos hε hΨ₀_pos))
  calc ∫ ω, proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω) ∂μ₀
      ≤ (1 - μ / L) ^ k * proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀ := hopt
    _ ≤ Real.exp (-(μ / L) * k) * Ψ₀ :=
        mul_le_mul hpow_exp hΨ₀ (proxSkipLyapunov_nonneg _ _ _ _ _ _) (Real.exp_pos _).le
    _ ≤ (ε / Ψ₀) * Ψ₀ := mul_le_mul_of_nonneg_right hexp_le hΨ₀_pos.le
    _ = ε := div_mul_cancel₀ ε hΨ₀_pos.ne'

/-- **Expected number of proximal evaluations:** in `K` iterations of ProxSkip, the expected number
of proximal operator calls equals `K * p`. -/
theorem expected_proxCalls_eq [IsProbabilityMeasure μ₀] (K : ℕ) :
    ∫ ω, (∑ k ∈ Finset.range K, if R.θ k ω then (1 : ℝ) else 0) ∂μ₀ = K * p := by
  have hterm_eq : ∀ k : ℕ, (fun ω ↦ if R.θ k ω then (1 : ℝ) else 0) =
      {ω : Ω₀ | R.θ k ω = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    intro k; ext ω; by_cases h : R.θ k ω = true <;> simp [h]
  have hint : ∀ k ∈ Finset.range K,
      Integrable (fun ω ↦ if R.θ k ω then (1 : ℝ) else 0) μ₀ := fun k _ ↦ by
    rw [hterm_eq k]
    exact (integrable_const (1 : ℝ)).indicator (R.ℱ.le (k + 1) _ (R.measurableSet_coin_eq k true))
  rw [integral_finsetSum (Finset.range K) hint]
  have heach : ∀ k : ℕ, ∫ ω, (if R.θ k ω then (1 : ℝ) else 0) ∂μ₀ = p := fun k ↦ by
    rw [hterm_eq k, ← integral_condExp (R.ℱ.le k),
      integral_congr_ae (R.coinLaw.condExp_coin_eq k), integral_const, probReal_univ, one_smul]
  simp [heach]

private lemma ae_summable_proxSkipLyapunov [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ : γ ≤ 2 / (μ + L)) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun k ↦ proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω))
      atTop (𝓝 0) := by
  let Ψ : ℕ → Ω₀ → ℝ := fun k ω ↦ proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω)
  let ρ : ℝ := max ((1 - γ * μ) ^ 2) (1 - p ^ 2)
  let Ψ₀ : ℝ := proxSkipLyapunov γ p xStar (gradF xStar) R.x₀ R.h₀
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (sq_nonneg _)
  have hρ1 : ρ < 1 := proxSkip_rate_lt_one hμ hL R.γ_pos hγ R.p_pos
  have hmeas : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (Ψ k ω)) μ₀ := fun k ↦
    ((R.stronglyMeasurable_comp_state (proxSkipLyapunov γ p xStar (gradF xStar)) k).mono
      (R.ℱ.le k)).measurable.ennreal_ofReal.aemeasurable
  have hlin_bound : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (Ψ k ω)) ∂μ₀ < ∞ := by
    rw [lintegral_tsum hmeas]
    have hterm : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal (Ψ k ω) ∂μ₀ ≤ ENNReal.ofReal (ρ ^ k * Ψ₀) := by
      intro k
      have hint := R.integrable_comp_state (proxSkipLyapunov γ p xStar (gradF xStar)) k
      have hnn : 0 ≤ᵐ[μ₀] Ψ k := Eventually.of_forall fun ω ↦ proxSkipLyapunov_nonneg _ _ _ _ _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
      exact ENNReal.ofReal_le_ofReal
        (R.integral_proxSkipLyapunov_le hμ hL hf hsmooth hψ hconv hlsc hmin hγ k)
    exact (tsum_le_tsum hterm).trans_lt
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_right Ψ₀).tsum_ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hlin_bound.ne] with ω hω
  have htend_real :
      Tendsto (fun k ↦ (ENNReal.ofReal (Ψ k ω)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)
  refine htend_real.congr' ?_
  filter_upwards with k; rw [ENNReal.toReal_ofReal (proxSkipLyapunov_nonneg _ _ _ _ _ _)]

/-- **Almost-sure primal convergence of ProxSkip:** under the standing strong-convexity,
`L`-smoothness, and stepsize hypotheses, `R.x k ω → xStar` almost surely. -/
theorem ae_tendsto_x_proxSkip [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ : γ ≤ 2 / (μ + L)) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun k ↦ R.x k ω) atTop (𝓝 xStar) := by
  filter_upwards [R.ae_summable_proxSkipLyapunov hμ hL hf hsmooth hψ hconv hlsc hmin hγ] with ω hω
  exact tendsto_of_tendsto_norm_sub_sq (squeeze_zero (fun _ ↦ sq_nonneg _)
    (fun k ↦ norm_sub_sq_le_proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω)) hω)

/-- **Almost-sure dual / control-variate convergence of ProxSkip:** under the standing
strong-convexity, `L`-smoothness, and stepsize hypotheses, `R.h k ω → gradF xStar` almost surely.
-/
theorem ae_tendsto_h_proxSkip [IsProbabilityMeasure μ₀]
    {f : X → ℝ} {μ L : ℝ} {xStar : X} (hμ : 0 < μ) (hL : 0 < L)
    (hf : StrongConvexOn Set.univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f gradF)
    (hψ : TauCeti.IsProper ψ) (hconv : Convex ℝ {q : X × ℝ | ψ q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous ψ) (hmin : IsMinOn (TauCeti.erealCompositeObj f ψ) Set.univ xStar)
    (hγ : γ ≤ 2 / (μ + L)) :
    ∀ᵐ ω ∂μ₀, Tendsto (fun k ↦ R.h k ω) atTop (𝓝 (gradF xStar)) := by
  have hc_pos : 0 < (γ / p) ^ 2 := sq_pos_of_pos (div_pos R.γ_pos R.p_pos)
  filter_upwards [R.ae_summable_proxSkipLyapunov hμ hL hf hsmooth hψ hconv hlsc hmin hγ] with ω hω
  refine tendsto_of_tendsto_norm_sub_sq ?_
  have hmul : Tendsto (fun k ↦ (γ / p) ^ 2 * ‖R.h k ω - gradF xStar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ mul_nonneg hc_pos.le (sq_nonneg _))
      (fun k ↦ mul_norm_sub_sq_le_proxSkipLyapunov γ p xStar (gradF xStar) (R.x k ω) (R.h k ω)) hω
  have hsq := hmul.const_mul ((γ / p) ^ 2)⁻¹
  simp only [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul, mul_zero] at hsq
  exact hsq

end Convergence

end ProxSkipTrajectory

/-- **Expected proximal-call complexity at optimal probability** (`p = √(μ / L)`): multiplying
the iteration complexity `(L / μ) * log (Ψ₀ / ε)` by `p` yields
`(1 / p) * log (Ψ₀ / ε) = √(L / μ) * log (Ψ₀ / ε)`. -/
theorem expected_proxCalls_optimal_prob {μ L p Ψ₀ ε : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hp : p = Real.sqrt (μ / L)) :
    p * ((L / μ) * Real.log (Ψ₀ / ε)) = (1 / p) * Real.log (Ψ₀ / ε) ∧
      p * ((L / μ) * Real.log (Ψ₀ / ε)) = Real.sqrt (L / μ) * Real.log (Ψ₀ / ε) := by
  have hp_pos : 0 < p := hp ▸ Real.sqrt_pos.2 (div_pos hμ hL)
  have h1 : p * (L / μ) = 1 / p := by
    rw [show L / μ = 1 / p ^ 2 by rw [hp, Real.sq_sqrt (div_pos hμ hL).le, one_div_div]]
    field_simp [hp_pos.ne']
  have h2 : 1 / p = Real.sqrt (L / μ) := by rw [hp, one_div, ← Real.sqrt_inv, inv_div]
  exact ⟨by rw [← mul_assoc, h1], by rw [← mul_assoc, h1, h2]⟩

end LyapunovConvergence

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Intended-domain non-vacuity witness:** on any nontrivial Hilbert space `X`, there exists a
canonical `Measure.infinitePi` ProxSkip trajectory with `p = 1 / 2`, quadratic `f x = ‖x‖^2 / 2`,
and `ψ = 0` that jointly satisfies every convergence hypothesis, has non-constant coin flips and
distinct one-step iterates, and starts at strictly positive Lyapunov distance. -/
theorem exists_nontrivial_proxSkipTrajectory {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
      @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧
      ∃ R : @ProxSkipTrajectory X _ _ _ Ω₀ mΩ₀ id (0 : X → EReal) 1 (1 / 2) μ₀,
        StrongConvexOn Set.univ (1 : ℝ) (fun x : X ↦ ‖x‖ ^ 2 / 2) ∧
        TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : X ↦ ‖x‖ ^ 2 / 2) id ∧
        TauCeti.IsProper (0 : X → EReal) ∧
        Convex ℝ {q : X × ℝ | (0 : X → EReal) q.1 ≤ q.2} ∧
        LowerSemicontinuous (0 : X → EReal) ∧
        IsMinOn (TauCeti.erealCompositeObj (fun x : X ↦ ‖x‖ ^ 2 / 2) 0) Set.univ (0 : X) ∧
        (1 : ℝ) ≤ 2 / ((1 : ℝ) + 1) ∧
        max ((1 - (1 : ℝ) * 1) ^ 2) (1 - (1 / 2 : ℝ) ^ 2) < 1 ∧
        R.x₀ ≠ 0 ∧ 0 < proxSkipLyapunov 1 (1 / 2) 0 (id 0) R.x₀ R.h₀ ∧
        (∃ ω₁ ω₂ : Ω₀, R.θ 0 ω₁ ≠ R.θ 0 ω₂ ∧ R.x 1 ω₁ ≠ R.x 1 ω₂) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  let R := canonicalProxSkipTrajectory (X := X) id (0 : X → EReal)
    one_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) x₀ x₀
  have hsc : StrongConvexOn Set.univ (1 : ℝ) (fun x : X ↦ ‖x‖ ^ 2 / 2) := by
    simpa [div_eq_inv_mul, mul_comm] using TauCeti.strongConvexOn_half_mul_norm_sq (E := X) 1
  have hconv_ψ : Convex ℝ {q : X × ℝ | (0 : X → EReal) q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb _
    simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hq₁ hq₂ ⊢
    norm_cast at hq₁ hq₂ ⊢; exact add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)
  have hmin : IsMinOn (TauCeti.erealCompositeObj (fun x : X ↦ ‖x‖ ^ 2 / 2) 0) Set.univ (0 : X) := by
    rw [isMinOn_univ_iff]; intro x
    rw [TauCeti.erealCompositeObj_zero_right, TauCeti.erealCompositeObj_zero_right,
      EReal.coe_le_coe_iff]
    simp only [norm_zero, zero_pow two_ne_zero, zero_div]; positivity
  have hlyap : 0 < proxSkipLyapunov 1 (1 / 2) 0 (id 0) R.x₀ R.h₀ := by
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    rw [proxSkipLyapunov_def]; simp only [R, canonicalProxSkipTrajectory, id_eq, sub_zero]
    positivity
  have hsplit : R.x 1 (fun _ ↦ true) ≠ R.x 1 (fun _ ↦ false) := by
    rw [R.x_succ_eq_ite 0 (fun _ ↦ true), R.x_succ_eq_ite 0 (fun _ ↦ false)]
    change TauCeti.proximalMap (0 : X → EReal) (Real.toNNReal (1 / (1 / 2)))
        (R.xHat 0 (fun _ ↦ true) - (1 / (1 / 2) : ℝ) • R.h 0 (fun _ ↦ true)) ≠
      R.xHat 0 (fun _ ↦ false)
    simp only [R.xHat_def, R.x_zero, R.h_zero]
    rw [← TauCeti.proxGradStep_zero_grad, TauCeti.proxGradStep_zero_regularizer]
    simp only [Pi.zero_apply, smul_zero, sub_zero]
    intro heq
    have hsub : (x₀ - (1 : ℝ) • (id x₀ - x₀) - (1 / (1 / 2 : ℝ)) • x₀) -
        (x₀ - (1 : ℝ) • (id x₀ - x₀)) = -((2 : ℝ) • x₀) := by
      rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num]; module
    change x₀ - (1 : ℝ) • (id x₀ - x₀) - (1 / (1 / 2 : ℝ)) • x₀ =
      x₀ - (1 : ℝ) • (id x₀ - x₀) at heq
    rw [heq, sub_self, eq_comm, neg_eq_zero] at hsub
    exact hx₀ ((smul_eq_zero.1 hsub).resolve_left (by norm_num))
  exact ⟨ℕ → Bool, inferInstance, canonicalCoinMeasure (1 / 2) (by norm_num) (by norm_num),
    inferInstance, R, hsc, TauCeti.hasLipschitzGrad_half_norm_sq, TauCeti.isProper_coe (0 : X → ℝ),
    hconv_ψ, lowerSemicontinuous_const, hmin, by norm_num, by norm_num, hx₀, hlyap,
    ⟨fun _ ↦ true, fun _ ↦ false, by simp [R, canonicalProxSkipTrajectory], hsplit⟩⟩

/-- **Sharpness witness:** a deterministic always-`false` coin sequence on a probability space
violates `IsBernoulliLaw` for `p = 1 / 2`. -/
theorem exists_not_isBernoulliLaw :
    ∃ (Ω₀ : Type) (mΩ₀ : MeasurableSpace Ω₀) (μ₀ : @Measure Ω₀ mΩ₀),
      @IsProbabilityMeasure Ω₀ mΩ₀ μ₀ ∧ ∃ (ℱ : Filtration ℕ mΩ₀) (θ : ℕ → Ω₀ → Bool),
        (∀ k ω, θ k ω = false) ∧ ¬ @IsBernoulliLaw Ω₀ mΩ₀ μ₀ ℱ θ (1 / 2) := by
  refine ⟨Unit, ⊤, Measure.dirac (), inferInstance, Filtration.const ℕ ⊤ le_rfl,
    fun _ _ ↦ false, fun _ _ ↦ rfl, fun hlaw ↦ ?_⟩
  have hcoin := hlaw.condExp_coin_eq 0
  have hind : Set.indicator {ω : Unit | false = true} (fun _ ↦ (1 : ℝ)) = 0 := by ext _; simp
  rw [hind, condExp_zero] at hcoin
  have hne : (ae (Measure.dirac ())).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero _)
  have h0 : (0 : ℝ) = 1 / 2 := hcoin.exists.choose_spec; norm_num at h0

end Witnesses
end ImagingInverse
