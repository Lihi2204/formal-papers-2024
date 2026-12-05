module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Schuett, "Application of
   Stochastic Control Algorithms for the Improvement of the Electron Injection Efficiency of
   BESSY II", arXiv:2405.08824 (v1), https://arxiv.org/abs/2405.08824v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Papers.arxiv_2405_08824.MarkovDecisionProcess
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases

/-!
# Partially Observable MDPs, BESSY II Kicker Physics, and Truncated 2D Normal Distributions

This module formalizes the partially observable Markov decision model framework (Section 2.5), the
electromagnetic and beam-optics derivations of the BESSY II non-linear injection kicker (Chapter 3),
the iterated half-space truncated 2D normal distributions (Section 4.2), and the shared kicker
action and septum-collision building blocks used across the BESSY II stochastic control models in
`arXiv:2405.08824v1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_08824.PartiallyObservableMDP`, `Papers.arxiv_2405_08824.obsProj`,
  `Papers.arxiv_2405_08824.hidProj`, `Papers.arxiv_2405_08824.ObsPolicy`,
  `Papers.arxiv_2405_08824.PartiallyObservableMDP.toMDP`,
  `Papers.arxiv_2405_08824.DecisionRule.liftObs`,
  `Papers.arxiv_2405_08824.ObsPolicy.toFullPolicy`,
  `Papers.arxiv_2405_08824.PartiallyObservableMDP.obsPathMeasure`: partially observable Markov
  decision models, observation-only policies, trajectory measures, and coordinate laws.
* `Papers.arxiv_2405_08824.lorentzForce`, `Papers.arxiv_2405_08824.lorentzForce_orthogonal`,
  `Papers.arxiv_2405_08824.thinLensKick`, `Papers.arxiv_2405_08824.wire_circulation_integral`,
  `Papers.arxiv_2405_08824.wire_ampere_flux_iff`,
  `Papers.arxiv_2405_08824.wire_ampere_flux_length`,
  `Papers.arxiv_2405_08824.wire_ampere_flux_literal_counterexample`,
  `Papers.arxiv_2405_08824.eddy_perfect_conductor_tendsto`,
  `Papers.arxiv_2405_08824.wireNormalField`, `Papers.arxiv_2405_08824.wireTangentialField`,
  `Papers.arxiv_2405_08824.mirror_wire_normalField_cancel`,
  `Papers.arxiv_2405_08824.optimalKickerStrength`,
  `Papers.arxiv_2405_08824.postKick_px_eq_zero_iff_optimalKickerStrength`,
  `Papers.arxiv_2405_08824.optimalKickerStrength_mem_Icc_iff`: kicker magnetostatics, eddy
  current boundary cancellation, and optimal kicker strength realizability.
* `Papers.arxiv_2405_08824.PhasePoint`, `Papers.arxiv_2405_08824.phaseVec`,
  `Papers.arxiv_2405_08824.truncNormal1`, `Papers.arxiv_2405_08824.truncNormalIter`,
  `Papers.arxiv_2405_08824.truncNormalIter_eq_ite_forall`,
  `Papers.arxiv_2405_08824.integrable_truncNormalIter`,
  `Papers.arxiv_2405_08824.integral_truncNormalIter_mem_Icc`,
  `Papers.arxiv_2405_08824.integral_truncNormal1_lt_one`: iterated half-space truncated 2D
  normal densities, integrability, survival mass bounds, and strict sub-normalization.
* `Papers.arxiv_2405_08824.ActionInterval`, `Papers.arxiv_2405_08824.zeroAction`,
  `Papers.arxiv_2405_08824.nonempty_actionInterval`,
  `Papers.arxiv_2405_08824.noisyKickAction`, `Papers.arxiv_2405_08824.effectiveKick`,
  `Papers.arxiv_2405_08824.nextKickerUsed`, `Papers.arxiv_2405_08824.septumPositionMm`,
  `Papers.arxiv_2405_08824.septumHitNext`: normalized kicker action space `[-1, 1]`, single-use
  kicker activation latch, and `15 mm` septum-sheet collision predicate.

## Source correspondence

* Section 2.5 (`main.tex` lines 932–963): partially observable Markov decision models and policies.
* Chapter 3 (`main.tex` lines 1205–1553, `\label{physik_1}`–`\label{physik_7}`): Lorentz force,
  magnetoquasistatic wire fields, eddy
  current perfect-conductor limit, mirror line currents, thin-lens kicks, and optimal kicker use.
* Section 4.2 (`main.tex` lines 1668–1811): iterated half-space truncated 2D normal
  distributions and shared
  kicker/septum dynamics.

## Formalization Notes

* In `main.tex` lines 1322–1328, the stated equivalence between
  `I = (1 / μ₀) B_{φ₀} 2π r` and `B_{φ₀} = μ₀ (I / (2π r)) l` includes an extraneous factor `l`
  and fails whenever `I ≠ 0` and `l ≠ 1` (counterexample in
  `wire_ampere_flux_literal_counterexample`; repaired equivalence in `wire_ampere_flux_iff`).
-/

public section

namespace Papers.arxiv_2405_08824

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace

/-! ### 1. Partially Observable Markov Decision Models -/

/-- A finite-horizon partially observable Markov decision model `(EX × EY, A, p, p₀, r, β, g)`. -/
structure PartiallyObservableMDP (EX EY A : Type*)
    [MeasurableSpace EX] [MeasurableSpace EY] [MeasurableSpace A] where
  /-- Planning horizon `N ∈ ℕ`. -/ N : ℕ
  /-- Stochastic transition kernel from `(EX × EY) × A` to `EX × EY`. -/
  p : Kernel ((EX × EY) × A) (EX × EY)
  /-- The transition kernel `p` is a Markov kernel. -/ isMarkov_p : IsMarkovKernel p
  /-- Initial probability distribution on the hidden state space `EY`. -/ p₀ : Measure EY
  /-- The initial hidden distribution `p₀` is a probability measure. -/
  isProb_p₀ : IsProbabilityMeasure p₀
  /-- Measurable running reward function `r : (EX × EY) × A → ℝ`. -/ r : (EX × EY) × A → ℝ
  /-- Measurability of `r`. -/ measurable_r : Measurable r
  /-- Discount factor `β ∈ (0, 1]`. -/ β : ℝ
  /-- Strict positivity `0 < β`. -/ β_pos : 0 < β
  /-- Upper bound `β ≤ 1`. -/ β_le_one : β ≤ 1
  /-- Measurable terminal reward function `g : EX × EY → ℝ`. -/ g : EX × EY → ℝ
  /-- Measurability of `g`. -/ measurable_g : Measurable g

/-- Observable coordinate random variable `X_n(ω) = x_n` at epoch `n`. -/
def obsProj {N : ℕ} {EX EY : Type*} (n : Fin (N + 1)) (ω : Trajectory N (EX × EY)) : EX :=
  (ω n).1

theorem obsProj_def {N : ℕ} {EX EY : Type*} (n : Fin (N + 1)) :
    obsProj (N := N) (EX := EX) (EY := EY) n = fun ω ↦ (ω n).1 := by rfl

@[simp] theorem obsProj_apply {N : ℕ} {EX EY : Type*} (n : Fin (N + 1))
    (ω : Trajectory N (EX × EY)) : obsProj n ω = (ω n).1 := by rfl

/-- Hidden coordinate random variable `Y_n(ω) = y_n` at epoch `n`. -/
def hidProj {N : ℕ} {EX EY : Type*} (n : Fin (N + 1)) (ω : Trajectory N (EX × EY)) : EY :=
  (ω n).2

theorem hidProj_def {N : ℕ} {EX EY : Type*} (n : Fin (N + 1)) :
    hidProj (N := N) (EX := EX) (EY := EY) n = fun ω ↦ (ω n).2 := by rfl

@[simp] theorem hidProj_apply {N : ℕ} {EX EY : Type*} (n : Fin (N + 1))
    (ω : Trajectory N (EX × EY)) : hidProj n ω = (ω n).2 := by rfl

/-- Observation-only finite-horizon policy `π = (f_0, …, f_{N-1})` with rules `f_n : EX → A`. -/
abbrev ObsPolicy (N : ℕ) (EX A : Type*) [MeasurableSpace EX] [MeasurableSpace A] : Type _ :=
  Policy N EX A

section POMDP
variable {EX EY A : Type*} [MeasurableSpace EX] [MeasurableSpace EY] [MeasurableSpace A]

/-- Typeclass instance registering `M.p` as a Markov kernel. -/
instance instIsMarkovKernelPOMDPP (M : PartiallyObservableMDP EX EY A) :
    IsMarkovKernel M.p := M.isMarkov_p

/-- Typeclass instance registering `M.p₀` as a probability measure on `EY`. -/
instance instIsProbabilityMeasurePOMDPP₀ (M : PartiallyObservableMDP EX EY A) :
    IsProbabilityMeasure M.p₀ := M.isProb_p₀

/-- Canonical underlying `FiniteHorizonMDP (EX × EY) A` with initial law `δ_{x₀} ⊗ p₀`. -/
noncomputable abbrev PartiallyObservableMDP.toMDP (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    FiniteHorizonMDP (EX × EY) A :=
  ⟨M.N, M.p, M.isMarkov_p, (Measure.dirac x₀).prod M.p₀, inferInstance,
    M.r, M.measurable_r, M.β, M.β_pos, M.β_le_one, M.g, M.measurable_g⟩

theorem PartiallyObservableMDP.toMDP_def (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    M.toMDP x₀ = ⟨M.N, M.p, M.isMarkov_p, (Measure.dirac x₀).prod M.p₀, inferInstance,
      M.r, M.measurable_r, M.β, M.β_pos, M.β_le_one, M.g, M.measurable_g⟩ := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_N (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).N = M.N := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_p (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).p = M.p := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_p₀ (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).p₀ = (Measure.dirac x₀).prod M.p₀ := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_r (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).r = M.r := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_β (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).β = M.β := by rfl

@[simp] theorem PartiallyObservableMDP.toMDP_g (M : PartiallyObservableMDP EX EY A) (x₀ : EX) :
    (M.toMDP x₀).g = M.g := by rfl

/-- Lift of an observation-only measurable decision rule `f : EX → A` to `EX × EY → A`. -/
def DecisionRule.liftObs (f : DecisionRule EX A) : DecisionRule (EX × EY) A :=
  ⟨fun xy ↦ f xy.1, f.measurable.comp measurable_fst⟩

theorem DecisionRule.liftObs_def (f : DecisionRule EX A) :
    ⇑(f.liftObs (EY := EY)) = fun xy ↦ f xy.1 := by rfl

@[simp] theorem DecisionRule.liftObs_apply (f : DecisionRule EX A) (xy : EX × EY) :
    f.liftObs xy = f xy.1 := by rfl

/-- Canonical lift of an observation-only policy `ObsPolicy N EX A` to `Policy N (EX × EY) A`. -/
def ObsPolicy.toFullPolicy {N : ℕ} (π : ObsPolicy N EX A) : Policy N (EX × EY) A :=
  fun n ↦ (π n).liftObs

theorem ObsPolicy.toFullPolicy_def {N : ℕ} (π : ObsPolicy N EX A) :
    π.toFullPolicy (EY := EY) = fun n ↦ (π n).liftObs := by rfl

@[simp] theorem ObsPolicy.toFullPolicy_apply {N : ℕ} (π : ObsPolicy N EX A) (n : Fin N)
    (xy : EX × EY) : (π.toFullPolicy (EY := EY) n) xy = π n xy.1 := by rfl

/-- Trajectory probability measure `ℙ_{x₀}^π` on `(EX × EY)^{N+1}` induced by `π` and `x₀ : EX`. -/
noncomputable def PartiallyObservableMDP.obsPathMeasure (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) : Measure (Trajectory M.N (EX × EY)) :=
  (M.toMDP x₀).condPathKernel (π.toFullPolicy (EY := EY)) 0 ∘ₘ (M.toMDP x₀).p₀

theorem PartiallyObservableMDP.obsPathMeasure_def (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) : M.obsPathMeasure π x₀ =
      (M.toMDP x₀).condPathKernel (π.toFullPolicy (EY := EY)) 0 ∘ₘ (M.toMDP x₀).p₀ := by rfl

/-- The POMDP trajectory measure `ℙ_{x₀}^π` is a probability measure on `(EX × EY)^{N+1}`. -/
instance instIsProbabilityMeasureObsPathMeasure (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) : IsProbabilityMeasure (M.obsPathMeasure π x₀) :=
  (PartiallyObservableMDP.obsPathMeasure_def M π x₀) ▸ inferInstance

/-- Disintegration of `obsPathMeasure` over the initial hidden state `y₀ ~ M.p₀`. -/
theorem PartiallyObservableMDP.obsPathMeasure_apply (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) {s : Set (Trajectory M.N (EX × EY))} (hs : MeasurableSet s) :
    M.obsPathMeasure π x₀ s =
      ∫⁻ y₀, (M.toMDP x₀).pathMeasure (π.toFullPolicy (EY := EY)) (x₀, y₀) s ∂M.p₀ := by
  let κ := (M.toMDP x₀).condPathKernel (π.toFullPolicy (EY := EY)) 0
  rw [PartiallyObservableMDP.obsPathMeasure_def, Measure.bind_apply hs κ.aemeasurable,
    PartiallyObservableMDP.toMDP_p₀, Measure.dirac_prod,
    lintegral_map (κ.measurable_coe hs) measurable_prodMk_left]
  simp_rw [pathMeasure_apply]; rfl

/-- Measurability of the observable coordinate projection `X_n`. -/
theorem measurable_obsProj {N : ℕ} (n : Fin (N + 1)) :
    Measurable (obsProj (N := N) (EX := EX) (EY := EY) n) :=
  obsProj_def n ▸ measurable_fst.comp (measurable_pi_apply n)

/-- Measurability of the hidden coordinate projection `Y_n`. -/
theorem measurable_hidProj {N : ℕ} (n : Fin (N + 1)) :
    Measurable (hidProj (N := N) (EX := EX) (EY := EY) n) :=
  hidProj_def n ▸ measurable_snd.comp (measurable_pi_apply n)

private lemma map_stateProj_zero_obsPathMeasure (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) :
    (M.obsPathMeasure π x₀).map (stateProj 0) = (Measure.dirac x₀).prod M.p₀ := by
  rw [PartiallyObservableMDP.obsPathMeasure_def, Measure.map_comp _ _ (measurable_stateProj 0)]
  have hmap_id : ((M.toMDP x₀).condPathKernel (π.toFullPolicy (EY := EY)) 0).map (stateProj 0) =
      Kernel.id := by
    ext xy : 1
    rw [Kernel.map_apply _ (measurable_stateProj 0), map_stateProj_condPathKernel, Kernel.id_apply]
  rw [hmap_id, Measure.id_comp, PartiallyObservableMDP.toMDP_p₀]

/-- Under `ℙ_{x₀}^π`, the initial observable coordinate `X_0` has law `δ_{x₀}`. -/
@[simp] theorem map_obsProj_zero_obsPathMeasure (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) : (M.obsPathMeasure π x₀).map (obsProj 0) = .dirac x₀ := by
  rw [show obsProj (N := M.N) (EX := EX) (EY := EY) 0 = Prod.fst ∘ stateProj 0 by ext ω; simp,
    ← Measure.map_map measurable_fst (measurable_stateProj 0), map_stateProj_zero_obsPathMeasure]
  exact Measure.fst_prod

/-- Under `ℙ_{x₀}^π`, the initial hidden coordinate `Y_0` has law `M.p₀`. -/
@[simp] theorem map_hidProj_zero_obsPathMeasure (M : PartiallyObservableMDP EX EY A)
    (π : ObsPolicy M.N EX A) (x₀ : EX) : (M.obsPathMeasure π x₀).map (hidProj 0) = M.p₀ := by
  rw [show hidProj (N := M.N) (EX := EX) (EY := EY) 0 = Prod.snd ∘ stateProj 0 by ext ω; simp,
    ← Measure.map_map measurable_snd (measurable_stateProj 0), map_stateProj_zero_obsPathMeasure]
  exact Measure.snd_prod

end POMDP

/-! ### 2. BESSY II Kicker Physics and Optimal Kicker Strength -/

/-- Magnetic Lorentz force `F_L = q (v × B)` on charge `q` with velocity `v` in field `B`. -/
def lorentzForce (q : ℝ) (v B : Fin 3 → ℝ) : Fin 3 → ℝ := q • crossProduct v B

theorem lorentzForce_def (q : ℝ) (v B : Fin 3 → ℝ) :
    lorentzForce q v B = q • crossProduct v B := by rfl

@[simp] theorem lorentzForce_apply (q : ℝ) (v B : Fin 3 → ℝ) (i : Fin 3) :
    lorentzForce q v B i = q * crossProduct v B i := by rfl

/-- The magnetic Lorentz force is orthogonal to both `v` and `B`. -/
theorem lorentzForce_orthogonal (q : ℝ) (v B : Fin 3 → ℝ) :
    v ⬝ᵥ lorentzForce q v B = 0 ∧ B ⬝ᵥ lorentzForce q v B = 0 := by
  simp [lorentzForce_def, dot_self_cross, dot_cross_self]

/-- Thin-lens transverse impulse kick `(Δp_x, Δp_y) = (-L · B_y, -L · B_x)`. -/
def thinLensKick (L Bx By : ℝ) : ℝ × ℝ := (-L * By, -L * Bx)

theorem thinLensKick_def (L Bx By : ℝ) : thinLensKick L Bx By = (-L * By, -L * Bx) := by rfl

@[simp] theorem thinLensKick_fst (L Bx By : ℝ) : (thinLensKick L Bx By).1 = -L * By := by rfl

@[simp] theorem thinLensKick_snd (L Bx By : ℝ) : (thinLensKick L Bx By).2 = -L * Bx := by rfl

/-- Axisymmetric circular circulation identity `∫_0^{2π} H_φ r dφ = H_φ (2π r)`. -/
theorem wire_circulation_integral (Hφ r : ℝ) :
    (∫ _φ in (0 : ℝ)..(2 * Real.pi), Hφ * r) = Hφ * (2 * Real.pi * r) := by
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Magnetoquasistatic Ampere equivalence around a line wire (`μ₀ ≠ 0`, `0 < r`). -/
theorem wire_ampere_flux_iff {μ₀ r I Bφ : ℝ} (hμ₀ : μ₀ ≠ 0) (hr : 0 < r) :
    I = (1 / μ₀) * Bφ * (2 * Real.pi * r) ↔ Bφ = μ₀ * I / (2 * Real.pi * r) := by
  have h2πr : 2 * Real.pi * r ≠ 0 := by positivity
  exact ⟨fun h ↦ by field_simp [hμ₀, h2πr] at h ⊢; linarith, fun h ↦ by rw [h]; field_simp [hμ₀]⟩

/-- Length-scaled form of the repaired Ampère flux law (`Bφ * l = μ₀ (I / (2π r)) l`); unlike
the literal `\label{physik_6}` relation (`main.tex` line 1326) which omits `l` on the left-hand
side, both sides are multiplied consistently by `l`. -/
theorem wire_ampere_flux_length {μ₀ r I Bφ : ℝ} (hμ₀ : μ₀ ≠ 0) (hr : 0 < r) (l : ℝ)
    (hI : I = (1 / μ₀) * Bφ * (2 * Real.pi * r)) : Bφ * l = μ₀ * (I / (2 * Real.pi * r)) * l := by
  rw [(wire_ampere_flux_iff hμ₀ hr).mp hI]; ring

/-- Counterexample to the literal equivalence in `\label{physik_6}` (`main.tex` lines 1322–1328):
when `l ≠ 1` and `I ≠ 0`, `I = (1 / μ₀) * Bφ * (2 * π * r)` does not imply
`Bφ = μ₀ * (I / (2 * π * r)) * l`. -/
theorem wire_ampere_flux_literal_counterexample :
    ∃ μ₀ r I Bφ l : ℝ, μ₀ ≠ 0 ∧ 0 < r ∧ I ≠ 0 ∧
      I = (1 / μ₀) * Bφ * (2 * Real.pi * r) ∧ Bφ ≠ μ₀ * (I / (2 * Real.pi * r)) * l := by
  refine ⟨1, 1, 2 * Real.pi, 1, 2, one_ne_zero, zero_lt_one, by positivity, ?_, ?_⟩
  · ring
  · have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; norm_num

/-- Sheet eddy-current relation `K = Δm σ E ↔ E = K / (Δm σ)` and perfect-conductor limit. -/
theorem eddy_perfect_conductor_tendsto (K P : ℝ) {Δm : ℝ} (hΔm : Δm ≠ 0) :
    (∀ {σ E : ℝ}, σ ≠ 0 → (K = Δm * σ * E ↔ E = K / (Δm * σ))) ∧
    Filter.Tendsto (fun σ : ℝ ↦ K * P / (Δm * σ)) Filter.atTop (nhds 0) := by
  refine ⟨fun {σ E} hσ ↦ ?_, ?_⟩
  · have hprod : Δm * σ ≠ 0 := mul_ne_zero hΔm hσ
    exact ⟨fun h ↦ (eq_div_iff hprod).mpr (by linarith), fun h ↦ by rw [h, mul_div_cancel₀ _ hprod]⟩
  · have heq : (fun σ : ℝ ↦ K * P / (Δm * σ)) = fun σ ↦ (K * P / Δm) * σ⁻¹ := by
      ext σ; rw [div_mul_eq_div_div, div_eq_mul_inv]
    rw [heq, ← mul_zero (K * P / Δm)]
    exact Filter.Tendsto.const_mul (K * P / Δm) tendsto_inv_atTop_zero

/-- Normal (`y`-)component of the 2D magnetic field `H` at `p` from a line wire `(w, I)`. -/
noncomputable def wireNormalField (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) : ℝ :=
  (I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.1 - w.1)

theorem wireNormalField_def (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) : wireNormalField w I p =
    (I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.1 - w.1) := by rfl

@[simp] theorem wireNormalField_apply (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) : wireNormalField w I p =
    (I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.1 - w.1) := by rfl

/-- Tangential (`x`-)component of the 2D magnetic field `H` at `p` from a line wire `(w, I)`. -/
noncomputable def wireTangentialField (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) : ℝ :=
  -(I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.2 - w.2)

theorem wireTangentialField_def (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) : wireTangentialField w I p =
    -(I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.2 - w.2) := by rfl

@[simp] theorem wireTangentialField_apply (w : ℝ × ℝ) (I : ℝ) (p : ℝ × ℝ) :
    wireTangentialField w I p =
      -(I / (2 * Real.pi * ((p.1 - w.1) ^ 2 + (p.2 - w.2) ^ 2))) * (p.2 - w.2) := by rfl

/-- Positivity of the Biot–Savart denominator along `y = 0` when `y₀ ≠ 0`. -/
theorem wireDenom_pos_on_plane (x₀ : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) (x : ℝ) :
    0 < 2 * Real.pi * ((x - x₀) ^ 2 + (0 - y₀) ^ 2) :=
  mul_pos (by positivity)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (by simpa using sq_pos_of_ne_zero hy₀))

/-- Mirror line-current boundary condition on `y = 0`: normal fields cancel, tangential double. -/
theorem mirror_wire_normalField_cancel (x₀ y₀ I x : ℝ) :
    wireNormalField (x₀, y₀) I (x, 0) + wireNormalField (x₀, -y₀) (-I) (x, 0) = 0 ∧
    wireTangentialField (x₀, y₀) I (x, 0) + wireTangentialField (x₀, -y₀) (-I) (x, 0) =
      2 * wireTangentialField (x₀, y₀) I (x, 0) := by
  simp only [wireNormalField_apply, wireTangentialField_apply]; constructor <;> ring

/-- Optimal kicker strength `α* = -p_x / B(1, x)` zeroing the post-kick angle `p_x + B(α, x)`. -/
noncomputable def optimalKickerStrength (B_kick : ℝ → ℝ → ℝ) (x px : ℝ) : ℝ := -px / B_kick 1 x

theorem optimalKickerStrength_def (B_kick : ℝ → ℝ → ℝ) (x px : ℝ) :
    optimalKickerStrength B_kick x px = -px / B_kick 1 x := by rfl

@[simp] theorem optimalKickerStrength_apply (B_kick : ℝ → ℝ → ℝ) (x px : ℝ) :
    optimalKickerStrength B_kick x px = -px / B_kick 1 x := by rfl

/-- Zero post-kick angle equivalence for linear kicker response `B_kick α x = α * B_kick 1 x`. -/
theorem postKick_px_eq_zero_iff_optimalKickerStrength {B_kick : ℝ → ℝ → ℝ} {x : ℝ}
    (hlin : ∀ α : ℝ, B_kick α x = α * B_kick 1 x) (hB : B_kick 1 x ≠ 0) (px α : ℝ) :
    px + B_kick α x = 0 ↔ α = optimalKickerStrength B_kick x px := by
  rw [hlin α, optimalKickerStrength_apply]
  exact ⟨fun h ↦ eq_div_of_mul_eq hB (by linarith), fun h ↦ by rw [h, div_mul_cancel₀ _ hB]; ring⟩

/-- Realizability `optimalKickerStrength B_kick x px ∈ [-1, 1] ↔ |px| ≤ |B_kick 1 x|`. -/
theorem optimalKickerStrength_mem_Icc_iff {B_kick : ℝ → ℝ → ℝ} {x : ℝ}
    (hB : B_kick 1 x ≠ 0) (px : ℝ) :
    optimalKickerStrength B_kick x px ∈ Set.Icc (-1 : ℝ) 1 ↔ |px| ≤ |B_kick 1 x| := by
  rw [optimalKickerStrength_apply, Set.mem_Icc, ← abs_le, abs_div, abs_neg,
    div_le_one (abs_pos.mpr hB)]

/-! ### 3. Iterated Half-Space Truncated 2D Normal Distributions -/

/-- Transverse electron phase-space carrier `(x, p_x) ∈ ℝ²`. -/
abbrev PhasePoint : Type := EuclideanSpace ℝ (Fin 2)

/-- Constructor pairing horizontal position `x` and flight angle `px` into `PhasePoint`. -/
noncomputable def phaseVec (x px : ℝ) : PhasePoint := WithLp.toLp 2 ![x, px]

theorem phaseVec_def (x px : ℝ) : phaseVec x px = WithLp.toLp 2 ![x, px] := by rfl

@[simp] theorem phaseVec_zero (x px : ℝ) : phaseVec x px 0 = x := by rfl

@[simp] theorem phaseVec_one (x px : ℝ) : phaseVec x px 1 = px := by rfl

/-- Continuity of `phaseVec` in `(x, px) : ℝ × ℝ`. -/
theorem continuous_phaseVec : Continuous (Function.uncurry phaseVec) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_fst, continuous_snd])

/-- Measurability of `phaseVec` in `(x, px) : ℝ × ℝ`. -/
theorem measurable_phaseVec : Measurable (Function.uncurry phaseVec) :=
  continuous_phaseVec.measurable

/-- Single half-space truncated 2D normal density `f¹(x; μ, S, y, z)`. -/
noncomputable def truncNormal1 (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z x : PhasePoint) : ℝ := if 0 < ⟪x - y, z⟫ then multivariateGaussianPDFReal μ S x else 0

theorem truncNormal1_def (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ) (y z x : PhasePoint) :
    truncNormal1 μ S y z x =
      if 0 < ⟪x - y, z⟫ then multivariateGaussianPDFReal μ S x else 0 := by rfl

@[simp] theorem truncNormal1_apply (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z x : PhasePoint) : truncNormal1 μ S y z x =
      if 0 < ⟪x - y, z⟫ then multivariateGaussianPDFReal μ S x else 0 := by rfl

/-- Iterated `m`-fold half-space truncated 2D normal density `f^m(x; μ, S, (y_k), (z_k))`. -/
noncomputable def truncNormalIter : (m : ℕ) → PhasePoint → Matrix (Fin 2) (Fin 2) ℝ →
    (Fin m → PhasePoint) → (Fin m → PhasePoint) → PhasePoint → ℝ
  | 0, μ, S, _, _, x => multivariateGaussianPDFReal μ S x
  | m + 1, μ, S, y, z, x =>
      if 0 < ⟪x - y (Fin.last m), z (Fin.last m)⟫ then
        truncNormalIter m μ S (y ∘ Fin.castSucc) (z ∘ Fin.castSucc) x else 0

@[simp] theorem truncNormalIter_zero (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin 0 → PhasePoint) (x : PhasePoint) :
    truncNormalIter 0 μ S y z x = multivariateGaussianPDFReal μ S x := by rfl

@[simp] theorem truncNormalIter_succ (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin (m + 1) → PhasePoint) (x : PhasePoint) : truncNormalIter (m + 1) μ S y z x =
      if 0 < ⟪x - y (Fin.last m), z (Fin.last m)⟫ then
        truncNormalIter m μ S (y ∘ Fin.castSucc) (z ∘ Fin.castSucc) x else 0 := by rfl

/-- For `m = 1`, `truncNormalIter` coincides with `truncNormal1`. -/
theorem truncNormalIter_one (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin 1 → PhasePoint) (x : PhasePoint) :
    truncNormalIter 1 μ S y z x = truncNormal1 μ S (y 0) (z 0) x := by rfl

/-- Conjunctive closed-form characterization of `truncNormalIter`. -/
theorem truncNormalIter_eq_ite_forall (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin m → PhasePoint) (x : PhasePoint) [Decidable (∀ k : Fin m, 0 < ⟪x - y k, z k⟫)] :
    truncNormalIter m μ S y z x =
      if (∀ k : Fin m, 0 < ⟪x - y k, z k⟫) then multivariateGaussianPDFReal μ S x else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    classical rw [truncNormalIter_succ, ih (y ∘ Fin.castSucc) (z ∘ Fin.castSucc)]
    by_cases hlast : 0 < ⟪x - y (Fin.last m), z (Fin.last m)⟫
    · by_cases hinit : ∀ k : Fin m, 0 < ⟪x - y k.castSucc, z k.castSucc⟫
      · have hall : ∀ k : Fin (m + 1), 0 < ⟪x - y k, z k⟫ := Fin.forall_fin_succ'.mpr ⟨hinit, hlast⟩
        simp [hlast, hinit, hall]
      · have hall : ¬ ∀ k : Fin (m + 1), 0 < ⟪x - y k, z k⟫ := fun h ↦ hinit fun k ↦ h k.castSucc
        simp [hlast, hinit, hall]
    · have hall : ¬ ∀ k : Fin (m + 1), 0 < ⟪x - y k, z k⟫ := fun h ↦ hlast (h (Fin.last m))
      simp [hlast, hall]

private lemma truncNormalIter_eq_indicator (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin m → PhasePoint) : truncNormalIter m μ S y z =
      {x : PhasePoint | ∀ k : Fin m, 0 < ⟪x - y k, z k⟫}.indicator
        (multivariateGaussianPDFReal μ S) := by
  ext x; classical rw [truncNormalIter_eq_ite_forall, Set.indicator_apply]; simp

private lemma isOpen_truncHalfSpaceInter (m : ℕ) (y z : Fin m → PhasePoint) :
    IsOpen {x : PhasePoint | ∀ k : Fin m, 0 < ⟪x - y k, z k⟫} := by
  rw [show {x : PhasePoint | ∀ k : Fin m, 0 < ⟪x - y k, z k⟫} =
      ⋂ k : Fin m, {x : PhasePoint | 0 < ⟪x - y k, z k⟫} by ext x; simp]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)

/-- Pointwise nonnegativity of `truncNormalIter`. -/
theorem truncNormalIter_nonneg (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin m → PhasePoint) (x : PhasePoint) : 0 ≤ truncNormalIter m μ S y z x := by
  classical rw [truncNormalIter_eq_ite_forall]; split_ifs
  exacts [multivariateGaussianPDFReal_nonneg μ S x, le_rfl]

/-- Pointwise dominance of `truncNormalIter` by `multivariateGaussianPDFReal μ S`. -/
theorem truncNormalIter_le_pdf (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin m → PhasePoint) (x : PhasePoint) :
    truncNormalIter m μ S y z x ≤ multivariateGaussianPDFReal μ S x := by
  classical rw [truncNormalIter_eq_ite_forall]; split_ifs
  exacts [le_rfl, multivariateGaussianPDFReal_nonneg μ S x]

/-- Measurability of `truncNormalIter m μ S y z` on `PhasePoint`. -/
theorem measurable_truncNormalIter (m : ℕ) (μ : PhasePoint) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (y z : Fin m → PhasePoint) : Measurable (truncNormalIter m μ S y z) :=
  truncNormalIter_eq_indicator m μ S y z ▸ (measurable_multivariateGaussianPDFReal μ S).indicator
    (isOpen_truncHalfSpaceInter m y z).measurableSet

private lemma integrable_pdf_and_integral_eq_measure (μ : PhasePoint) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) : Integrable (multivariateGaussianPDFReal μ S) volume ∧
    ∀ {s : Set PhasePoint}, MeasurableSet s →
      ∫ x, s.indicator (multivariateGaussianPDFReal μ S) x =
        (multivariateGaussian μ S s).toReal := by
  have hwd := multivariateGaussian_eq_withDensity hS μ
  have hlt_top : (∫⁻ x, multivariateGaussianPDF μ S x ∂volume) < ⊤ := by
    have huniv : volume.withDensity (multivariateGaussianPDF μ S) Set.univ = 1 :=
      hwd ▸ measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv; simp [huniv]
  have hint_pdf : Integrable (multivariateGaussianPDFReal μ S) volume := by
    refine ⟨(measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, ?_⟩
    have heq : (fun x ↦ ‖multivariateGaussianPDFReal μ S x‖ₑ) = multivariateGaussianPDF μ S := by
      ext x; rw [Real.eNorm_eq_ofReal (multivariateGaussianPDFReal_nonneg μ S x),
        multivariateGaussianPDF_def]
    rwa [HasFiniteIntegral, heq]
  refine ⟨hint_pdf, fun {s} hs ↦ ?_⟩
  rw [integral_indicator hs, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ multivariateGaussianPDFReal_nonneg μ S x)
    (measurable_multivariateGaussianPDFReal μ S).aestronglyMeasurable, hwd, withDensity_apply _ hs]
  simp_rw [multivariateGaussianPDF_def]

/-- For positive-definite `S`, `truncNormalIter m μ S y z` is Bochner integrable over `ℝ²`. -/
theorem integrable_truncNormalIter (m : ℕ) (μ : PhasePoint) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (y z : Fin m → PhasePoint) :
    Integrable (truncNormalIter m μ S y z) volume :=
  (integrable_pdf_and_integral_eq_measure μ hS).1.mono'
    (measurable_truncNormalIter m μ S y z).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦
      (Real.norm_of_nonneg (truncNormalIter_nonneg m μ S y z x)).trans_le
        (truncNormalIter_le_pdf m μ S y z x))

/-- Survival mass `∫ x, truncNormalIter m μ S y z x ∈ [0, 1]` for positive-definite `S`. -/
theorem integral_truncNormalIter_mem_Icc (m : ℕ) (μ : PhasePoint) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (y z : Fin m → PhasePoint) :
    (∫ x, truncNormalIter m μ S y z x) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [truncNormalIter_eq_indicator, (integrable_pdf_and_integral_eq_measure μ hS).2
    (isOpen_truncHalfSpaceInter m y z).measurableSet]
  exact ⟨ENNReal.toReal_nonneg,
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

/-- Strict sub-normalization of `truncNormal1` when `S.PosDef` and `z ≠ 0`. -/
theorem integral_truncNormal1_lt_one (μ : PhasePoint) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosDef) (y : PhasePoint) {z : PhasePoint} (hz : z ≠ 0) :
    0 < (∫ x, truncNormal1 μ S y z x) ∧ (∫ x, truncNormal1 μ S y z x) < 1 := by
  let Hpos : Set PhasePoint := {x | 0 < ⟪x - y, z⟫}
  let Hneg : Set PhasePoint := {x | ⟪x - y, z⟫ < 0}
  have hHpos : IsOpen Hpos :=
    isOpen_lt continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hHneg : IsOpen Hneg :=
    isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  rw [show truncNormal1 μ S y z = Hpos.indicator (multivariateGaussianPDFReal μ S) by
      ext x; classical rw [truncNormal1_apply, Set.indicator_apply]; simp [Hpos],
    (integrable_pdf_and_integral_eq_measure μ hS).2 hHpos.measurableSet]
  have hsupp : Function.support (multivariateGaussianPDF μ S) = Set.univ := by
    ext x; simp [(multivariateGaussianPDF_pos hS.det_pos μ x).ne']
  have hmass : ∀ {U : Set PhasePoint}, IsOpen U → U.Nonempty → 0 < multivariateGaussian μ S U :=
    fun {U} hU hUne ↦ by
      rw [multivariateGaussian_eq_withDensity hS μ, withDensity_apply _ hU.measurableSet,
        lintegral_pos_iff_support (measurable_multivariateGaussianPDF μ S),
        Measure.restrict_apply (measurableSet_support (measurable_multivariateGaussianPDF μ S)),
        hsupp, Set.univ_inter]
      exact hU.measure_pos volume hUne
  have hn2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hpos : 0 < multivariateGaussian μ S Hpos := hmass hHpos ⟨y + z, by
    simpa [Hpos, add_sub_cancel_left, real_inner_self_eq_norm_sq] using hn2⟩
  have hneg : 0 < multivariateGaussian μ S Hneg := hmass hHneg ⟨y - z, by
    simpa [Hneg, sub_sub_cancel_left, inner_neg_left, real_inner_self_eq_norm_sq] using hn2⟩
  have hd : Disjoint Hpos Hneg :=
    Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ < 0) ↦ lt_asymm h1 h2
  have hsum : multivariateGaussian μ S Hpos + multivariateGaussian μ S Hneg ≤ 1 := by
    rw [← measure_union hd hHneg.measurableSet]; exact prob_le_one
  have hlt1 : multivariateGaussian μ S Hpos < 1 := lt_of_le_of_ne prob_le_one fun heq ↦ by
    rw [heq] at hsum; exact (not_lt_of_ge hsum) (ENNReal.lt_add_right ENNReal.one_ne_top hneg.ne')
  exact ⟨ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _),
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hlt1⟩

/-! ### 4. Shared Kicker Action Space, Activation Latch, and Septum-Sheet Predicate -/

/-- Normalized kicker action interval `A = [-1, 1]`. -/
abbrev ActionInterval : Type := Set.Icc (-1 : ℝ) 1

/-- Zero kicker action `0 ∈ [-1, 1]`. -/
def zeroAction : ActionInterval := ⟨0, by norm_num⟩

theorem zeroAction_def : (zeroAction : ℝ) = 0 := by rfl

@[simp] theorem coe_zeroAction : (zeroAction : ℝ) = 0 := by rfl

/-- The action interval `[-1, 1]` is nonempty. -/
theorem nonempty_actionInterval : Nonempty ActionInterval := ⟨zeroAction⟩

/-- Scoped nonemptiness instance for `ActionInterval` (keeps `Set.Icc` free of global orphans). -/
scoped instance instNonemptyActionInterval : Nonempty ActionInterval := nonempty_actionInterval

/-- Noisy kicker strength `\tilde{a}_t = (a_t + ε_t^a) 1_{a_t ≠ 0}`. -/
noncomputable def noisyKickAction (a εa : ℝ) : ℝ := if a ≠ 0 then a + εa else 0

theorem noisyKickAction_def (a εa : ℝ) :
    noisyKickAction a εa = if a ≠ 0 then a + εa else 0 := by rfl

@[simp] theorem noisyKickAction_zero (εa : ℝ) : noisyKickAction 0 εa = 0 := by
  simp [noisyKickAction_def]

/-- Effective single-use kicker impulse `\tilde{a}_t (1 - k_t)`. -/
noncomputable def effectiveKick (a εa : ℝ) (k : Bool) : ℝ :=
  if k then 0 else noisyKickAction a εa

theorem effectiveKick_def (a εa : ℝ) (k : Bool) :
    effectiveKick a εa k = if k then 0 else noisyKickAction a εa := by rfl

@[simp] theorem effectiveKick_true (a εa : ℝ) : effectiveKick a εa true = 0 := by rfl

@[simp] theorem effectiveKick_false (a εa : ℝ) :
    effectiveKick a εa false = noisyKickAction a εa := by rfl

/-- Kicker activation latch `k_{t+1} = max{k_t, 1_{a_t ≠ 0}}`. -/
noncomputable def nextKickerUsed (k : Bool) (a : ℝ) : Bool := k || decide (a ≠ 0)

theorem nextKickerUsed_def (k : Bool) (a : ℝ) :
    nextKickerUsed k a = (k || decide (a ≠ 0)) := by rfl

@[simp] theorem nextKickerUsed_true_left (a : ℝ) : nextKickerUsed true a = true := by rfl

@[simp] theorem nextKickerUsed_zero_right (k : Bool) : nextKickerUsed k 0 = k := by
  simp [nextKickerUsed_def]

@[simp] theorem nextKickerUsed_of_ne_zero (k : Bool) {a : ℝ} (ha : a ≠ 0) :
    nextKickerUsed k a = true := by
  simp [nextKickerUsed_def, ha]

/-- Horizontal position `15 mm` of the BESSY II septum-sheet barrier. -/
def septumPositionMm : ℝ := 15

theorem septumPositionMm_def : septumPositionMm = 15 := by rfl

/-- Septum-sheet collision latch `i_{t+1} = max{i_t, 1_{x_{t+1} ≥ 15}}`. -/
noncomputable def septumHitNext (i : Bool) (xNext : ℝ) : Bool :=
  i || decide (septumPositionMm ≤ xNext)

theorem septumHitNext_def (i : Bool) (xNext : ℝ) :
    septumHitNext i xNext = (i || decide (septumPositionMm ≤ xNext)) := by rfl

@[simp] theorem septumHitNext_true_left (xNext : ℝ) : septumHitNext true xNext = true := by rfl

end Papers.arxiv_2405_08824
