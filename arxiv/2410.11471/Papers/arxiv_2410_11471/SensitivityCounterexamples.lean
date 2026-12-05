module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Ankit Gupta, Mustafa
   Khammash, "Unbiased Estimation of Second-Order Parameter Sensitivities for Stochastic
   Reaction Networks", arXiv:2410.11471, https://arxiv.org/abs/2410.11471, DOI:
   https://doi.org/10.1137/24m1710097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11471.Defs

import PaperLib.Probability.PureJumpProcess.JumpSemigroup
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Divergent Second-Order Path Functional Under Literal Sensitivity Regularity

Genuine-carrier counterexample on `ReactionNetwork` for Badolle–Gupta–Khammash
(`arXiv:2410.11471`, `main.tex`, Section 3) under standard Lean
axioms:

1. **Invariant-set intertwining for pure-jump path laws**: Markov-chain pushforward and
   restriction lemmas relating `jumpChainLaw` on invariant state-space subsets to finite
   quotients.
2. **Divergent trajectory integral under literal Assumption 3.2**: `unboundedFirstPartialNet`
   satisfies `SatisfiesPropensityDynkinOn` on all of $\mathbb{R}^2$, is globally non-explosive at
   every parameter and initial state, and satisfies `SatisfiesPropensityRegularityLiteral` for
   $(0, 1)$, yet `secondOrderPathFunctional` fails to be integrable for the polynomial-growth
   linear observable `ce2Obs`.

## Main declarations

* `Papers.arxiv_2410_11471.fastGrowthSeq`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet`
* `Papers.arxiv_2410_11471.ce2Param`
* `Papers.arxiv_2410_11471.ce2Init`
* `Papers.arxiv_2410_11471.ce2Obs`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet_satisfiesPropensityDynkinOn_univ`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet_satisfiesPropensityDynkinAt`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet_ae_tendsto_jumpTime`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet_satisfiesPropensityRegularityLiteral`
* `Papers.arxiv_2410_11471.hasPolyGrowth_ce2Obs`
* `Papers.arxiv_2410_11471.unboundedFirstPartialNet_not_integrable_secondOrderPathFunctional`

## Source correspondence

* `main.tex`:
  * `\label{assumption:propensity_regularity}` and `\label{eq:thm}` (lines 227–258):
    `unboundedFirstPartialNet` shows omitting polynomial growth of $\partial_i \lambda_k$ allows
    $\mathbb{E}_{x_0}[\lvert s_\theta^{(i,j)}(f, T)\rvert] = +\infty$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval Matrix NNReal Topology

namespace Papers.arxiv_2410_11471

/-! ### 1. Invariant-Set Intertwining for Pure-Jump Path Laws -/

section IntertwineHelpers

private def mapJumpPath {S S' : Type*} (π : S → S') (ω : ℕ → S × ℝ≥0∞) : ℕ → S' × ℝ≥0∞ :=
  fun n ↦ (π (ω n).1, (ω n).2)

private lemma measurable_mapJumpPath {S S' : Type*} [MeasurableSpace S] [MeasurableSpace S']
    {π : S → S'} (hπ : Measurable π) : Measurable (mapJumpPath π) :=
  measurable_pi_iff.mpr fun n ↦
    (hπ.comp (measurable_fst.comp (measurable_pi_apply n))).prodMk
      (measurable_snd.comp (measurable_pi_apply n))

private lemma jumpTime_mapJumpPath {S S' : Type*} (π : S → S') (ω : ℕ → S × ℝ≥0∞) (l : ℕ) :
    ProbabilityTheory.jumpTime (mapJumpPath π ω) l = ProbabilityTheory.jumpTime ω l := by
  simp [ProbabilityTheory.jumpTime_def, mapJumpPath]

private lemma jumpCountAt_mapJumpPath {S S' : Type*} (π : S → S') (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) :
    ProbabilityTheory.jumpCountAt (mapJumpPath π ω) t = ProbabilityTheory.jumpCountAt ω t := by
  simp [ProbabilityTheory.jumpCountAt_def, jumpTime_mapJumpPath]

private lemma jumpProcess_mapJumpPath {S S' : Type*} (π : S → S') (ω : ℕ → S × ℝ≥0∞) (t : ℝ≥0) :
    ProbabilityTheory.jumpProcess (mapJumpPath π ω) t =
      π (ProbabilityTheory.jumpProcess ω t) := by
  simp [ProbabilityTheory.jumpProcess_def, jumpCountAt_mapJumpPath, mapJumpPath]

private lemma ae_mem_invariant_jumpChainLaw {S ι : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] [Fintype ι] (Δ : ι → S → S) (Φ : ι → S → ℝ)
    {D : Set S} {x₀ : S} (hx₀ : x₀ ∈ D) (hinv : ∀ i, ∀ x ∈ D, Δ i x ∈ D)
    (hΦ : ∀ i, ∀ x ∈ D, 0 ≤ Φ i x) :
    ∀ᵐ ω ∂ProbabilityTheory.jumpChainLaw Δ Φ x₀, ∀ n : ℕ, (ω n).1 ∈ D := by
  classical
  refine ae_all_iff.mpr fun n ↦ ?_
  induction n with
  | zero =>
    filter_upwards [ProbabilityTheory.jumpChainLaw_ae_eval_zero Δ Φ x₀] with ω h0
    simpa [h0] using hx₀
  | succ n ih =>
    rw [ae_iff]
    have hmD : MeasurableSet D := D.to_countable.measurableSet
    have hm_set : MeasurableSet {q : (S × ℝ≥0∞) × (S × ℝ≥0∞) | q.2.1 ∉ D} :=
      (hmD.preimage (measurable_fst.comp measurable_snd)).compl
    rw [show {ω : ℕ → S × ℝ≥0∞ | ¬ (ω (n + 1)).1 ∈ D} =
        (fun ω : ℕ → S × ℝ≥0∞ ↦ (ω n, ω (n + 1))) ⁻¹' {q | q.2.1 ∉ D} from rfl,
      ← Measure.map_apply ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hm_set,
      ProbabilityTheory.jumpChainLaw_def, TauCeti.Probability.markovChainLaw_map_pair_succ,
      Measure.compProd_apply hm_set]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hm_set)).mpr ?_
    filter_upwards [(ae_iff.mpr (by
      rw [Measure.map_apply (measurable_pi_apply n) (hmD.preimage measurable_fst).compl]
      exact ae_iff.mp ih))] with p (hp : p.1 ∈ D)
    have hstep0 : ProbabilityTheory.jumpStepKernel Δ Φ p.1 Dᶜ = 0 := by
      have hind := ProbabilityTheory.integral_jumpStepKernel (Δ := Δ) (hΦ · p.1 hp)
        (Dᶜ.indicator (1 : S → ℝ))
      rw [integral_indicator_one hmD.compl] at hind
      have hreal0 : (ProbabilityTheory.jumpStepKernel Δ Φ p.1).real Dᶜ = 0 := by
        rw [hind]; split_ifs with hpos
        · exact Finset.sum_eq_zero fun i _ ↦ by simp [hinv i p.1 hp]
        · simp [hp]
      have hfin := ENNReal.ofReal_toReal
        (measure_ne_top (ProbabilityTheory.jumpStepKernel Δ Φ p.1) Dᶜ)
      rw [← hfin, ← measureReal_def, hreal0, ENNReal.ofReal_zero]
    rw [show Prod.mk p ⁻¹' {q : (S × ℝ≥0∞) × (S × ℝ≥0∞) | q.2.1 ∉ D} =
        Dᶜ ×ˢ Set.univ from by ext; simp,
      ProbabilityTheory.jumpChainKernel_apply, Measure.prod_prod, hstep0, zero_mul]
    rfl

private lemma map_jumpChainKernel_of_intertwine {S S' ι : Type*}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace S'] [Countable S'] [MeasurableSingletonClass S'] [Fintype ι]
    (Δ : ι → S → S) (Φ : ι → S → ℝ) (Δ' : ι → S' → S') (Φ' : ι → S' → ℝ)
    (π : S → S') {p : S × ℝ≥0∞}
    (hΦ : ∀ i, 0 ≤ Φ i p.1) (hΔ : ∀ i, π (Δ i p.1) = Δ' i (π p.1))
    (hrate : ∀ i, Φ i p.1 = Φ' i (π p.1)) :
    (ProbabilityTheory.jumpChainKernel Δ Φ p).map (Prod.map π id) =
      ProbabilityTheory.jumpChainKernel Δ' Φ' (π p.1, p.2) := by
  classical
  have hπ : Measurable π := measurable_of_countable π
  have hΦ' : ∀ i, 0 ≤ Φ' i (π p.1) := fun i ↦ hrate i ▸ hΦ i
  have htot : ProbabilityTheory.totalJumpRate Φ p.1 =
      ProbabilityTheory.totalJumpRate Φ' (π p.1) := by
    simp [ProbabilityTheory.totalJumpRate_apply, hrate]
  have hstep : (ProbabilityTheory.jumpStepKernel Δ Φ p.1).map π =
      ProbabilityTheory.jumpStepKernel Δ' Φ' (π p.1) := by
    refine Measure.ext_of_singleton fun y' ↦ ?_
    have hLHS : ((ProbabilityTheory.jumpStepKernel Δ Φ p.1).map π).real {y'} =
        ∫ z, ({y'} : Set S').indicator (fun _ ↦ (1 : ℝ)) (π z)
          ∂ProbabilityTheory.jumpStepKernel Δ Φ p.1 := by
      rw [measureReal_def, Measure.map_apply hπ (measurableSet_singleton y'),
        ← measureReal_def, ← integral_indicator_one ((measurableSet_singleton y').preimage hπ)]
      rfl
    have hRHS : (ProbabilityTheory.jumpStepKernel Δ' Φ' (π p.1)).real {y'} =
        ∫ z', ({y'} : Set S').indicator (fun _ ↦ (1 : ℝ)) z'
          ∂ProbabilityTheory.jumpStepKernel Δ' Φ' (π p.1) := by
      rw [← integral_indicator_one (measurableSet_singleton y')]; rfl
    have hreal_eq : ((ProbabilityTheory.jumpStepKernel Δ Φ p.1).map π).real {y'} =
        (ProbabilityTheory.jumpStepKernel Δ' Φ' (π p.1)).real {y'} := by
      rw [hLHS, hRHS, ProbabilityTheory.integral_jumpStepKernel hΦ,
        ProbabilityTheory.integral_jumpStepKernel hΦ', htot]
      split_ifs
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hrate i, hΔ i]
      · rfl
    have h1 := ENNReal.ofReal_toReal (measure_ne_top
      ((ProbabilityTheory.jumpStepKernel Δ Φ p.1).map π) {y'})
    have h2 := ENNReal.ofReal_toReal (measure_ne_top
      (ProbabilityTheory.jumpStepKernel Δ' Φ' (π p.1)) {y'})
    rw [← h1, ← h2, ← measureReal_def, ← measureReal_def, hreal_eq]
  have hwait : ProbabilityTheory.waitingKernel Φ p.1 =
      ProbabilityTheory.waitingKernel Φ' (π p.1) := by
    rw [ProbabilityTheory.waitingKernel_def, ProbabilityTheory.waitingKernel_def, htot]
  rw [ProbabilityTheory.jumpChainKernel_apply, ProbabilityTheory.jumpChainKernel_apply,
    ← Measure.map_prod_map _ _ hπ measurable_id, hstep, hwait, Measure.map_id]

private lemma map_jumpChainLaw_of_intertwine {S S' ι : Type*}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    [MeasurableSpace S'] [Countable S'] [MeasurableSingletonClass S'] [Fintype ι]
    (Δ : ι → S → S) (Φ : ι → S → ℝ) (Δ' : ι → S' → S') (Φ' : ι → S' → ℝ)
    (π : S → S') {D : Set S} {x₀ : S} (hx₀ : x₀ ∈ D)
    (hinv : ∀ i, ∀ x ∈ D, Δ i x ∈ D) (hΦ : ∀ i, ∀ x ∈ D, 0 ≤ Φ i x)
    (hΔ : ∀ i, ∀ x ∈ D, π (Δ i x) = Δ' i (π x))
    (hrate : ∀ i, ∀ x ∈ D, Φ i x = Φ' i (π x)) :
    (ProbabilityTheory.jumpChainLaw Δ Φ x₀).map (mapJumpPath π) =
      ProbabilityTheory.jumpChainLaw Δ' Φ' (π x₀) := by
  have hπ : Measurable π := measurable_of_countable π
  have hmPath : Measurable (mapJumpPath π) := measurable_mapJumpPath hπ
  let g : S × ℝ≥0∞ → S' × ℝ≥0∞ := Prod.map π id
  have hg : Measurable g := hπ.prodMap measurable_id
  rw [ProbabilityTheory.jumpChainLaw_def (Δ := Δ')]
  refine Measure.eq_markovChainLaw _ (ProbabilityTheory.jumpChainKernel Δ' Φ') ?_ fun m ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hmPath,
      show ((fun f : ℕ → S' × ℝ≥0∞ ↦ f 0) ∘ mapJumpPath π) = g ∘ (· 0) from funext fun _ ↦ rfl,
      ← Measure.map_map hg (measurable_pi_apply 0),
      ProbabilityTheory.jumpChainLaw_eval_zero, Measure.map_dirac' hg]
    rfl
  · let fPref : (Fin (m + 1) → S × ℝ≥0∞) → (Fin (m + 1) → S' × ℝ≥0∞) := fun w i ↦ g (w i)
    have hfPref : Measurable fPref :=
      measurable_pi_iff.mpr fun i ↦ hg.comp (measurable_pi_apply i)
    have hm1 : Measurable fun y : ℕ → S × ℝ≥0∞ ↦
        ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1)) := by fun_prop
    have hm1' : Measurable fun y : ℕ → S' × ℝ≥0∞ ↦
        ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1)) := by fun_prop
    have hm2 : Measurable fun y : ℕ → S × ℝ≥0∞ ↦ fun i : Fin (m + 1) ↦ y i.1 := by fun_prop
    have hm2' : Measurable fun y : ℕ → S' × ℝ≥0∞ ↦ fun i : Fin (m + 1) ↦ y i.1 := by fun_prop
    let P := ProbabilityTheory.jumpChainLaw Δ Φ x₀
    let μ_m := P.map fun y (i : Fin (m + 1)) ↦ y i.1
    let κ := (ProbabilityTheory.jumpChainKernel Δ Φ).comap
      (fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ w (Fin.last m)) (measurable_pi_apply _)
    let κ' := (ProbabilityTheory.jumpChainKernel Δ' Φ').comap
      (fun w' : Fin (m + 1) → S' × ℝ≥0∞ ↦ w' (Fin.last m)) (measurable_pi_apply _)
    have haeD : ∀ᵐ w ∂μ_m, (w (Fin.last m)).1 ∈ D := by
      have hmD : MeasurableSet D := D.to_countable.measurableSet
      have hmLast : Measurable fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ (w (Fin.last m)).1 := by fun_prop
      rw [ae_iff, show {w : Fin (m + 1) → S × ℝ≥0∞ | ¬ (w (Fin.last m)).1 ∈ D} =
          ((fun w : Fin (m + 1) → S × ℝ≥0∞ ↦ (w (Fin.last m)).1) ⁻¹' D)ᶜ from rfl]
      dsimp only [μ_m]; rw [Measure.map_apply hm2 (hmD.preimage hmLast).compl]
      exact ae_iff.mp ((ae_mem_invariant_jumpChainLaw Δ Φ hx₀ hinv hΦ).mono fun ω hω ↦ hω m)
    have hκ_ae : κ.map g =ᵐ[μ_m] κ'.comap fPref hfPref := by
      filter_upwards [haeD] with w hw
      rw [Kernel.map_apply _ hg, Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply]
      exact map_jumpChainKernel_of_intertwine Δ Φ Δ' Φ' π (hΦ · _ hw) (hΔ · _ hw) (hrate · _ hw)
    rw [Measure.map_map hm1' hmPath, Measure.map_map hm2' hmPath,
      show ((fun y : ℕ → S' × ℝ≥0∞ ↦
          ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1))) ∘ mapJumpPath π) =
        Prod.map fPref g ∘ fun y ↦ ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1)) from rfl,
      show ((fun y : ℕ → S' × ℝ≥0∞ ↦ fun i : Fin (m + 1) ↦ y i.1) ∘ mapJumpPath π) =
        fPref ∘ fun y (i : Fin (m + 1)) ↦ y i.1 from rfl,
      ← Measure.map_map (hfPref.prodMap hg) hm1, ← Measure.map_map hfPref hm2,
      show P.map (fun y ↦ ((fun i : Fin (m + 1) ↦ y i.1), y (m + 1))) = μ_m ⊗ₘ κ from by
        dsimp only [P, μ_m, κ]; rw [ProbabilityTheory.jumpChainLaw_def,
          TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd],
      show Prod.map fPref g = Prod.map fPref id ∘ Prod.map id g from funext fun ⟨_, _⟩ ↦ rfl,
      ← Measure.map_map (hfPref.prodMap measurable_id) (measurable_id.prodMap hg),
      ← Measure.compProd_map hg, Measure.compProd_congr hκ_ae,
      Measure.map_prodMap_compProd_comap _ _ hfPref]

private lemma jumpChainLaw_congr_of_invariant {S ι : Type*}
    [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]
    (Δ : ι → S → S) (Φ Φ' : ι → S → ℝ) {D : Set S} {x₀ : S} (hx₀ : x₀ ∈ D)
    (hinv : ∀ i, ∀ x ∈ D, Δ i x ∈ D) (hΦ : ∀ i, ∀ x ∈ D, 0 ≤ Φ i x)
    (hrate : ∀ i, ∀ x ∈ D, Φ i x = Φ' i x) :
    ProbabilityTheory.jumpChainLaw Δ Φ x₀ = ProbabilityTheory.jumpChainLaw Δ Φ' x₀ := by
  have h := map_jumpChainLaw_of_intertwine Δ Φ Δ Φ' id hx₀ hinv hΦ (fun _ _ _ ↦ rfl) hrate
  have hid : mapJumpPath (id : S → S) = id := funext fun _ ↦ funext fun _ ↦ rfl
  rwa [hid, Measure.map_id] at h

end IntertwineHelpers

/-! ### 2. Divergent Second-Order Path Functional Under Unbounded First Partials -/

/-- Super-exponential positive frequency sequence $a(n) = (32 (n + 1))^{n + 1}$. -/
def fastGrowthSeq (n : ℕ) : ℝ := (32 * ((n : ℝ) + 1)) ^ (n + 1)

theorem fastGrowthSeq_def (n : ℕ) : fastGrowthSeq n = (32 * ((n : ℝ) + 1)) ^ (n + 1) := by rfl

@[simp, grind =]
theorem fastGrowthSeq_apply (n : ℕ) : fastGrowthSeq n = (32 * ((n : ℝ) + 1)) ^ (n + 1) := by rfl

theorem fastGrowthSeq_pos (n : ℕ) : 0 < fastGrowthSeq n := by
  rw [fastGrowthSeq_apply]; positivity

/-- Four-species, four-reaction, two-parameter reaction network whose propensities satisfy
`SatisfiesPropensityDynkinOn` on all of $\mathbb{R}^2$, global non-explosion, and
`SatisfiesPropensityRegularityLiteral` for $(0, 1)$, while $\partial_0 \lambda_1, \partial_0
\lambda_2$ grow as `fastGrowthSeq (x 0)`. -/
def unboundedFirstPartialNet : ReactionNetwork 4 4 2 where
  stoich
    | 0 => ![1, 0, 0, 0]
    | 1 => ![0, -1, 1, 0]
    | 2 => ![0, -1, 0, 1]
    | 3 => ![0, 0, -1, 0]
  propensity
    | 0, _, _ => 1
    | 1, x, ξ => (x 1 : ℝ) * (1 + (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0)))
    | 2, x, ξ => (x 1 : ℝ) * (1 - (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0)))
    | 3, x, ξ => (x 2 : ℝ) * (ξ 1) ^ 2

@[simp, grind =] theorem unboundedFirstPartialNet_stoich_zero :
    unboundedFirstPartialNet.stoich 0 = ![1, 0, 0, 0] := by rfl

@[simp, grind =] theorem unboundedFirstPartialNet_stoich_one :
    unboundedFirstPartialNet.stoich 1 = ![0, -1, 1, 0] := by rfl

@[simp, grind =] theorem unboundedFirstPartialNet_stoich_two :
    unboundedFirstPartialNet.stoich 2 = ![0, -1, 0, 1] := by rfl

@[simp, grind =] theorem unboundedFirstPartialNet_stoich_three :
    unboundedFirstPartialNet.stoich 3 = ![0, 0, -1, 0] := by rfl

@[simp, grind =]
theorem unboundedFirstPartialNet_propensity_zero (x : Fin 4 → ℕ) (ξ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.propensity 0 x ξ = 1 := by rfl

@[simp, grind =]
theorem unboundedFirstPartialNet_propensity_one (x : Fin 4 → ℕ) (ξ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.propensity 1 x ξ =
      (x 1 : ℝ) * (1 + (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0))) := by rfl

@[simp, grind =]
theorem unboundedFirstPartialNet_propensity_two (x : Fin 4 → ℕ) (ξ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.propensity 2 x ξ =
      (x 1 : ℝ) * (1 - (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0))) := by rfl

@[simp, grind =]
theorem unboundedFirstPartialNet_propensity_three (x : Fin 4 → ℕ) (ξ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.propensity 3 x ξ = (x 2 : ℝ) * (ξ 1) ^ 2 := by rfl

/-- Nominal parameter $\theta = (0, 1) \in \mathbb{R}^2$ for `unboundedFirstPartialNet`. -/
def ce2Param : Fin 2 → ℝ := ![0, 1]

theorem ce2Param_def : ce2Param = ![0, 1] := by rfl
@[simp, grind =] theorem ce2Param_zero : ce2Param 0 = 0 := by rfl
@[simp, grind =] theorem ce2Param_one : ce2Param 1 = 1 := by rfl

/-- Initial molecular state $x_0 = (0, 1, 0, 0) \in \mathbb{N}^4$ for `unboundedFirstPartialNet`. -/
def ce2Init : Fin 4 → ℕ := ![0, 1, 0, 0]

theorem ce2Init_def : ce2Init = ![0, 1, 0, 0] := by rfl
@[simp, grind =] theorem ce2Init_zero : ce2Init 0 = 0 := by rfl
@[simp, grind =] theorem ce2Init_one : ce2Init 1 = 1 := by rfl
@[simp, grind =] theorem ce2Init_two : ce2Init 2 = 0 := by rfl
@[simp, grind =] theorem ce2Init_three : ce2Init 3 = 0 := by rfl

/-- Species-3 copy-number observable $f(x) = x_2$ for `unboundedFirstPartialNet`. -/
def ce2Obs (x : Fin 4 → ℕ) : ℝ := (x 2 : ℝ)

theorem ce2Obs_def : ce2Obs = fun x ↦ (x 2 : ℝ) := by rfl
@[simp, grind =] theorem ce2Obs_apply (x : Fin 4 → ℕ) : ce2Obs x = (x 2 : ℝ) := by rfl

private lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
private lemma fin3_cases (s : Fin 3) : s = 0 ∨ s = 1 ∨ s = 2 := by fin_cases s <;> simp

/-- Nonnegativity of `unboundedFirstPartialNet` propensities at all channels, states, and
parameters. -/
theorem unboundedFirstPartialNet_propensity_nonneg (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) : 0 ≤ unboundedFirstPartialNet.propensity k x ξ := by
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp
  · rw [unboundedFirstPartialNet_propensity_one]
    have hs := Real.neg_one_le_sin (ξ 0 * fastGrowthSeq (x 0))
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · rw [unboundedFirstPartialNet_propensity_two]
    have hs := Real.sin_le_one (ξ 0 * fastGrowthSeq (x 0))
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · rw [unboundedFirstPartialNet_propensity_three]; positivity

/-- Stoichiometric admissibility of `unboundedFirstPartialNet` at all channels, states, and
parameters. -/
theorem unboundedFirstPartialNet_admissible_of_pos (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) (hpos : 0 < unboundedFirstPartialNet.propensity k x ξ) :
    IsAdmissibleStep (unboundedFirstPartialNet.stoich k) x := by
  rw [isAdmissibleStep_iff]
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · intro c; fin_cases c <;> simp; omega
  · rw [unboundedFirstPartialNet_propensity_one] at hpos
    have hx1 : x 1 ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    intro c; fin_cases c <;> simp <;> omega
  · rw [unboundedFirstPartialNet_propensity_two] at hpos
    have hx1 : x 1 ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    intro c; fin_cases c <;> simp <;> omega
  · rw [unboundedFirstPartialNet_propensity_three] at hpos
    have hx2 : x 2 ≠ 0 := fun h0 ↦ by simp [h0] at hpos
    intro c; fin_cases c <;> simp; omega

/-- Only reaction `0` ($\emptyset \to \mathbf{S_1}$) increases the total molecular population in
`unboundedFirstPartialNet`. -/
theorem unboundedFirstPartialNet_positiveDriftSet :
    positiveDriftSet unboundedFirstPartialNet.stoich = {0} := by
  ext k; rw [mem_positiveDriftSet_iff]
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [Fin.sum_univ_four]

/-- `unboundedFirstPartialNet` satisfies the uniform neighborhood propensity condition globally on
all of $\mathbb{R}^2$. -/
theorem unboundedFirstPartialNet_satisfiesPropensityDynkinOn_univ :
    unboundedFirstPartialNet.SatisfiesPropensityDynkinOn Set.univ := by
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def]
  refine ⟨fun k x ξ _ ↦ unboundedFirstPartialNet_propensity_nonneg k x ξ,
    fun k x ξ _ hpos ↦ unboundedFirstPartialNet_admissible_of_pos k x ξ hpos,
    1, one_pos, fun x ξ _ ↦ ?_⟩
  rw [unboundedFirstPartialNet_positiveDriftSet, Finset.sum_singleton,
    unboundedFirstPartialNet_propensity_zero]
  linarith [Nat.cast_nonneg (α := ℝ) (stateNorm x)]

/-- `unboundedFirstPartialNet` satisfies the literal pointwise propensity condition at every
parameter $\xi \in \mathbb{R}^2$. -/
theorem unboundedFirstPartialNet_satisfiesPropensityDynkinAt (ξ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.SatisfiesPropensityDynkinAt ξ := by
  rw [ReactionNetwork.satisfiesPropensityDynkinAt_def]
  have hu := unboundedFirstPartialNet_satisfiesPropensityDynkinOn_univ
  rw [ReactionNetwork.satisfiesPropensityDynkinOn_def] at hu
  rcases hu with ⟨_, hadm, C, hC, hgrow⟩
  exact ⟨fun k x hpos ↦ hadm k x ξ trivial hpos, C, hC, fun x ↦ hgrow x ξ trivial⟩

private lemma tailMass_srnJumpMap_le (k : Fin 4) (x : Fin 4 → ℕ) :
    let y := unboundedFirstPartialNet.srnJumpMap k x
    y 1 + y 2 + y 3 ≤ x 1 + x 2 + x 3 := by
  intro y; dsimp only [y]; rw [ReactionNetwork.srnJumpMap_apply]
  by_cases hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich k) x
  · zify
    rw [displaceState_apply_of_admissible hadm 1, displaceState_apply_of_admissible hadm 2,
      displaceState_apply_of_admissible hadm 3]
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp <;> omega
  · rw [displaceState_of_not_admissible hadm]

/-- Global non-explosion of `unboundedFirstPartialNet` at every parameter $\xi \in \mathbb{R}^2$
and every initial state $y \in \mathbb{N}^4$. -/
theorem unboundedFirstPartialNet_ae_tendsto_jumpTime (ξ : Fin 2 → ℝ) (y : Fin 4 → ℕ) :
    ∀ᵐ ω ∂unboundedFirstPartialNet.srnLaw ξ y,
      Tendsto (ProbabilityTheory.jumpTime ω) atTop (𝓝 ⊤) := by
  let B : ℕ := y 1 + y 2 + y 3
  let D : Set (Fin 4 → ℕ) := {x | x 1 + x 2 + x 3 ≤ B}
  let Δ := unboundedFirstPartialNet.srnJumpMap
  let Φ := unboundedFirstPartialNet.srnRate ξ
  let Φ' : Fin 4 → (Fin 4 → ℕ) → ℝ := fun k x ↦ if x 1 + x 2 + x 3 ≤ B then Φ k x else 0
  have hlaw : ProbabilityTheory.jumpChainLaw Δ Φ y = ProbabilityTheory.jumpChainLaw Δ Φ' y :=
    jumpChainLaw_congr_of_invariant Δ Φ Φ' (D := D) (le_refl B)
      (fun k x hx ↦ (tailMass_srnJumpMap_le k x).trans hx)
      (fun k x _ ↦ by
        dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
        exact unboundedFirstPartialNet_propensity_nonneg k x ξ)
      (fun k x hx ↦ by have hx' : x 1 + x 2 + x 3 ≤ B := hx; simp [Φ', hx'])
  rw [ReactionNetwork.srnLaw_def, hlaw]
  let Λ : ℝ := 1 + 4 * (B : ℝ) + (B : ℝ) * (ξ 1) ^ 2
  refine ProbabilityTheory.ae_tendsto_jumpTime_nhds_top Δ Φ' y (Λ := Λ) fun x ↦ ?_
  rw [ProbabilityTheory.totalJumpRate_apply]
  by_cases hx : x 1 + x 2 + x 3 ≤ B
  · have hx1 : (x 1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : x 1 ≤ B)
    have hx2 : (x 2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : x 2 ≤ B)
    simp only [Φ', Φ, hx, ↓reduceIte, Fin.sum_univ_four, ReactionNetwork.srnRate_apply,
      unboundedFirstPartialNet_propensity_zero, unboundedFirstPartialNet_propensity_one,
      unboundedFirstPartialNet_propensity_two, unboundedFirstPartialNet_propensity_three]
    have hmul : (x 2 : ℝ) * (ξ 1) ^ 2 ≤ (B : ℝ) * (ξ 1) ^ 2 :=
      mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
    dsimp only [Λ]; linarith
  · simp only [Φ', hx, ↓reduceIte, Finset.sum_const_zero]; dsimp only [Λ]; positivity

private lemma partialDeriv_one_unboundedFirstPartialNet (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) :
    partialDeriv 1 (unboundedFirstPartialNet.propensity k x) ξ =
      if k = 3 then 2 * (x 2 : ℝ) * ξ 1 else 0 := by
  rw [partialDeriv_apply]
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 1 x
        (ξ + s • Pi.single 1 (1 : ℝ))) = fun _ ↦ unboundedFirstPartialNet.propensity 1 x ξ := by
      ext s; simp [unboundedFirstPartialNet_propensity_one]
    rw [heq, deriv_const]; simp
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 2 x
        (ξ + s • Pi.single 1 (1 : ℝ))) = fun _ ↦ unboundedFirstPartialNet.propensity 2 x ξ := by
      ext s; simp [unboundedFirstPartialNet_propensity_two]
    rw [heq, deriv_const]; simp
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 3 x
        (ξ + s • Pi.single 1 (1 : ℝ))) = fun s : ℝ ↦ (x 2 : ℝ) * (ξ 1 + s) ^ 2 := by
      ext s; simp [unboundedFirstPartialNet_propensity_three]
    have hd : HasDerivAt (fun s : ℝ ↦ (x 2 : ℝ) * (ξ 1 + s) ^ 2)
        ((x 2 : ℝ) * ((2 : ℕ) * (ξ 1 + 0) ^ (2 - 1) * 1)) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_add (ξ 1)).pow 2).const_mul (x 2 : ℝ)
    rw [heq, hd.deriv]; simp; ring

private lemma partialDeriv2_zero_one_unboundedFirstPartialNet (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) :
    partialDeriv2 0 1 (unboundedFirstPartialNet.propensity k x) ξ = 0 := by
  rw [partialDeriv2_apply, partialDeriv_apply]
  have heq : (fun s : ℝ ↦ partialDeriv 1 (unboundedFirstPartialNet.propensity k x)
      (ξ + s • Pi.single 0 (1 : ℝ))) = fun _ ↦ if k = 3 then 2 * (x 2 : ℝ) * ξ 1 else 0 := by
    ext s; rw [partialDeriv_one_unboundedFirstPartialNet]; simp
  rw [heq, deriv_const]

private lemma partialDeriv3_zero_zero_one_unboundedFirstPartialNet (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) :
    partialDeriv3 0 0 1 (unboundedFirstPartialNet.propensity k x) ξ = 0 := by
  rw [partialDeriv3_apply, partialDeriv_apply]
  have heq : (fun s : ℝ ↦ partialDeriv2 0 1 (unboundedFirstPartialNet.propensity k x)
      (ξ + s • Pi.single 0 (1 : ℝ))) = fun _ : ℝ ↦ 0 :=
    funext fun _ ↦ partialDeriv2_zero_one_unboundedFirstPartialNet k x _
  rw [heq, deriv_const]

private lemma partialDeriv2_one_one_unboundedFirstPartialNet (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) :
    partialDeriv2 1 1 (unboundedFirstPartialNet.propensity k x) ξ =
      if k = 3 then 2 * (x 2 : ℝ) else 0 := by
  rw [partialDeriv2_apply, partialDeriv_apply]
  by_cases hk : k = 3
  · subst hk
    have heq : (fun s : ℝ ↦ partialDeriv 1 (unboundedFirstPartialNet.propensity 3 x)
        (ξ + s • Pi.single 1 (1 : ℝ))) = fun s : ℝ ↦ 2 * (x 2 : ℝ) * (ξ 1 + s) := by
      ext s; rw [partialDeriv_one_unboundedFirstPartialNet]; simp
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * (x 2 : ℝ) * (ξ 1 + s)) (2 * (x 2 : ℝ) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_add (ξ 1)).const_mul _
    rw [heq, hd.deriv]; simp
  · have heq : (fun s : ℝ ↦ partialDeriv 1 (unboundedFirstPartialNet.propensity k x)
        (ξ + s • Pi.single 1 (1 : ℝ))) = fun _ : ℝ ↦ 0 := by
      ext s
      rw [partialDeriv_one_unboundedFirstPartialNet, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [heq, deriv_const, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

private lemma partialDeriv3_zero_one_one_unboundedFirstPartialNet (k : Fin 4) (x : Fin 4 → ℕ)
    (ξ : Fin 2 → ℝ) :
    partialDeriv3 0 1 1 (unboundedFirstPartialNet.propensity k x) ξ = 0 := by
  rw [partialDeriv3_apply, partialDeriv_apply]
  have heq : (fun s : ℝ ↦ partialDeriv2 1 1 (unboundedFirstPartialNet.propensity k x)
      (ξ + s • Pi.single 0 (1 : ℝ))) = fun _ ↦ if k = 3 then 2 * (x 2 : ℝ) else 0 :=
    funext fun _ ↦ partialDeriv2_one_one_unboundedFirstPartialNet k x _
  rw [heq, deriv_const]

private lemma partialDeriv_zero_unboundedFirstPartialNet_ce2Param (k : Fin 4) (x : Fin 4 → ℕ) :
    partialDeriv 0 (unboundedFirstPartialNet.propensity k x) ce2Param =
      if k = 1 then (1 / 2 : ℝ) * (x 1 : ℝ) * fastGrowthSeq (x 0)
      else if k = 2 then -(1 / 2 : ℝ) * (x 1 : ℝ) * fastGrowthSeq (x 0)
      else 0 := by
  rw [partialDeriv_apply]
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * fastGrowthSeq (x 0)))
      (Real.cos (0 * fastGrowthSeq (x 0)) * (1 * fastGrowthSeq (x 0))) 0 :=
    (Real.hasDerivAt_sin _).comp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const _)
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · simp
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 1 x
        (ce2Param + s • Pi.single 0 (1 : ℝ))) =
        fun s : ℝ ↦ (x 1 : ℝ) * (1 + (1 / 2 : ℝ) * Real.sin (s * fastGrowthSeq (x 0))) := by
      ext s; simp [unboundedFirstPartialNet_propensity_one]
    have hd : HasDerivAt
        (fun s : ℝ ↦ (x 1 : ℝ) * (1 + (1 / 2 : ℝ) * Real.sin (s * fastGrowthSeq (x 0))))
        _ 0 := (((hsin.const_mul (1 / 2 : ℝ)).const_add 1).const_mul (x 1 : ℝ))
    rw [heq, hd.deriv]; simp; ring
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 2 x
        (ce2Param + s • Pi.single 0 (1 : ℝ))) =
        fun s : ℝ ↦ (x 1 : ℝ) * (1 - (1 / 2 : ℝ) * Real.sin (s * fastGrowthSeq (x 0))) := by
      ext s; simp [unboundedFirstPartialNet_propensity_two]
    have hd : HasDerivAt
        (fun s : ℝ ↦ (x 1 : ℝ) * (1 - (1 / 2 : ℝ) * Real.sin (s * fastGrowthSeq (x 0))))
        _ 0 := (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
          (hsin.const_mul (1 / 2 : ℝ))).const_mul (x 1 : ℝ))
    rw [heq, hd.deriv]; simp; ring
  · have heq : (fun s : ℝ ↦ unboundedFirstPartialNet.propensity 3 x
        (ce2Param + s • Pi.single 0 (1 : ℝ))) = fun _ : ℝ ↦ (x 2 : ℝ) * 1 ^ 2 := by
      ext s; simp [unboundedFirstPartialNet_propensity_three]
    rw [heq, deriv_const]; simp

/-- `unboundedFirstPartialNet` satisfies the literal regularity condition for $(0, 1)$ at every
parameter $\theta \in \mathbb{R}^2$. -/
theorem unboundedFirstPartialNet_satisfiesPropensityRegularityLiteral (θ : Fin 2 → ℝ) :
    unboundedFirstPartialNet.SatisfiesPropensityRegularityLiteral θ 0 1 := by
  rw [ReactionNetwork.satisfiesPropensityRegularityLiteral_def]
  refine ⟨fun k x ↦ ?_, fun k ↦ ?_, fun k ↦ ⟨1, one_pos, 0, le_rfl, 0, le_rfl, fun x ξ _ ↦ ?_⟩⟩
  · rcases fin4_cases k with rfl | rfl | rfl | rfl
    · change ContDiff ℝ 3 (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)); fun_prop
    · change ContDiff ℝ 3 (fun ξ : Fin 2 → ℝ ↦
        (x 1 : ℝ) * (1 + (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0)))); fun_prop
    · change ContDiff ℝ 3 (fun ξ : Fin 2 → ℝ ↦
        (x 1 : ℝ) * (1 - (1 / 2 : ℝ) * Real.sin (ξ 0 * fastGrowthSeq (x 0)))); fun_prop
    · change ContDiff ℝ 3 (fun ξ : Fin 2 → ℝ ↦ (x 2 : ℝ) * (ξ 1) ^ 2); fun_prop
  · rw [hasPolyGrowth_iff]
    exact ⟨0, le_rfl, 0, le_rfl, fun x ↦ by
      rw [partialDeriv2_zero_one_unboundedFirstPartialNet]; simp⟩
  · rw [partialDeriv3_zero_zero_one_unboundedFirstPartialNet,
      partialDeriv3_zero_one_one_unboundedFirstPartialNet]; simp

/-- The species-3 copy-number observable `ce2Obs` has polynomial growth ($C = 1, r = 1$). -/
theorem hasPolyGrowth_ce2Obs : HasPolyGrowth ce2Obs := by
  rw [hasPolyGrowth_iff_nat_pow]
  refine ⟨1, zero_le_one, 1, fun x ↦ ?_⟩
  rw [ce2Obs_apply, abs_of_nonneg (Nat.cast_nonneg _), pow_one, one_mul]
  have hle : x 2 ≤ stateNorm x := by
    rw [stateNorm_apply]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 2)
  have hle' : (x 2 : ℝ) ≤ (stateNorm x : ℝ) := by exact_mod_cast hle
  linarith

section Ce2Sensitivities

private lemma srnJumpMap_ce2_coords (k : Fin 4) (x : Fin 4 → ℕ) :
    (unboundedFirstPartialNet.srnJumpMap k x 1, unboundedFirstPartialNet.srnJumpMap k x 2) =
      if k = 1 ∧ 0 < x 1 then (x 1 - 1, x 2 + 1)
      else if k = 2 ∧ 0 < x 1 then (x 1 - 1, x 2)
      else if k = 3 ∧ 0 < x 2 then (x 1, x 2 - 1)
      else (x 1, x 2) := by
  rw [ReactionNetwork.srnJumpMap_apply]
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · have hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich 0) x := by
      rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp; omega
    have h1 := displaceState_apply_of_admissible hadm 1
    have h2 := displaceState_apply_of_admissible hadm 2
    rw [unboundedFirstPartialNet_stoich_zero] at h1 h2 ⊢; simp at h1 h2; simp [h1, h2]
  · by_cases hx1 : 0 < x 1
    · have hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich 1) x := by
        rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp <;> omega
      have h1 := displaceState_apply_of_admissible hadm 1
      have h2 := displaceState_apply_of_admissible hadm 2
      rw [unboundedFirstPartialNet_stoich_one] at h1 h2 ⊢; simp at h1 h2; simp [hx1]; omega
    · have hinadm : ¬ IsAdmissibleStep (unboundedFirstPartialNet.stoich 1) x := by
        rw [isAdmissibleStep_iff]; intro h; have h1 := h 1; simp [show x 1 = 0 by omega] at h1
      rw [displaceState_of_not_admissible hinadm]; simp [hx1]
  · by_cases hx1 : 0 < x 1
    · have hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich 2) x := by
        rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp <;> omega
      have h1 := displaceState_apply_of_admissible hadm 1
      have h2 := displaceState_apply_of_admissible hadm 2
      rw [unboundedFirstPartialNet_stoich_two] at h1 h2 ⊢; simp at h1 h2; simp [hx1, h2]; omega
    · have hinadm : ¬ IsAdmissibleStep (unboundedFirstPartialNet.stoich 2) x := by
        rw [isAdmissibleStep_iff]; intro h; have h1 := h 1; simp [show x 1 = 0 by omega] at h1
      rw [displaceState_of_not_admissible hinadm]; simp [hx1]
  · by_cases hx2 : 0 < x 2
    · have hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich 3) x := by
        rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp; omega
      have h1 := displaceState_apply_of_admissible hadm 1
      have h2 := displaceState_apply_of_admissible hadm 2
      rw [unboundedFirstPartialNet_stoich_three] at h1 h2 ⊢; simp at h1 h2; simp [hx2, h1]; omega
    · have hinadm : ¬ IsAdmissibleStep (unboundedFirstPartialNet.stoich 3) x := by
        rw [isAdmissibleStep_iff]; intro h; have h2 := h 2; simp [show x 2 = 0 by omega] at h2
      rw [displaceState_of_not_admissible hinadm]; simp [hx2]

private lemma firstOrderSensitivity_zero_of_x1_eq_zero {y : Fin 4 → ℕ} (hy1 : y 1 = 0)
    (θ : Fin 2 → ℝ) (f : (Fin 4 → ℕ) → ℝ) (t : ℝ≥0) :
    unboundedFirstPartialNet.firstOrderSensitivity 0 θ y f t = 0 := by
  rw [ReactionNetwork.firstOrderSensitivity_def, partialDeriv_apply]
  have hlaw : ∀ s : ℝ,
      unboundedFirstPartialNet.srnLaw (θ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) y =
        unboundedFirstPartialNet.srnLaw θ y := fun s ↦ by
    let D₀ : Set (Fin 4 → ℕ) := {x | x 1 = 0}
    have hinv : ∀ k, ∀ x ∈ D₀, unboundedFirstPartialNet.srnJumpMap k x ∈ D₀ := fun k x hx ↦ by
      have hx' : x 1 = 0 := hx
      have hc := congrArg Prod.fst (srnJumpMap_ce2_coords k x)
      simp only [hx', lt_self_iff_false, and_false, ↓reduceIte] at hc
      change unboundedFirstPartialNet.srnJumpMap k x 1 = 0
      split_ifs at hc <;> exact hc
    have hrate_eq : ∀ k, ∀ x ∈ D₀,
        unboundedFirstPartialNet.srnRate (θ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)) k x =
          unboundedFirstPartialNet.srnRate θ k x := fun k x hx ↦ by
      have hx' : x 1 = 0 := hx
      rw [ReactionNetwork.srnRate_apply, ReactionNetwork.srnRate_apply]
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · simp
      · rw [unboundedFirstPartialNet_propensity_one, unboundedFirstPartialNet_propensity_one,
          hx', Nat.cast_zero, zero_mul, zero_mul]
      · rw [unboundedFirstPartialNet_propensity_two, unboundedFirstPartialNet_propensity_two,
          hx', Nat.cast_zero, zero_mul, zero_mul]
      · rw [unboundedFirstPartialNet_propensity_three, unboundedFirstPartialNet_propensity_three]
        simp
    rw [ReactionNetwork.srnLaw_def, ReactionNetwork.srnLaw_def]
    exact jumpChainLaw_congr_of_invariant unboundedFirstPartialNet.srnJumpMap
      (unboundedFirstPartialNet.srnRate (θ + s • (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ)))
      (unboundedFirstPartialNet.srnRate θ) (D := D₀) hy1 hinv
      (fun k x _ ↦ by
        rw [ReactionNetwork.srnRate_apply]; exact unboundedFirstPartialNet_propensity_nonneg k x _)
      hrate_eq
  have heq : (fun s : ℝ ↦
      unboundedFirstPartialNet.expectedOutput (θ + s • Pi.single 0 (1 : ℝ)) y f t) =
      fun _ : ℝ ↦ unboundedFirstPartialNet.expectedOutput θ y f t :=
    funext fun s ↦ by
      rw [ReactionNetwork.expectedOutput_def, ReactionNetwork.expectedOutput_def, hlaw s]
  rw [heq, deriv_const]

private def proj3 (x : Fin 4 → ℕ) : Fin 3 :=
  if x 1 = 1 then 0 else if x 2 = 1 then 1 else 2

private def jump3 : Fin 4 → Fin 3 → Fin 3
  | 0, s => s
  | 1, s => if s = 0 then 1 else s
  | 2, s => if s = 0 then 2 else s
  | 3, s => if s = 1 then 2 else s

private def rate3 (ξ₁ : ℝ) : Fin 4 → Fin 3 → ℝ
  | 0, _ => 1
  | 1, s => if s = 0 then 1 else 0
  | 2, s => if s = 0 then 1 else 0
  | 3, s => if s = 1 then ξ₁ ^ 2 else 0

private def obs3 : Fin 3 → ℝ := ![0, 1, 0]

private lemma proj3_srnJumpMap_eq {x : Fin 4 → ℕ} (hx : x 1 + x 2 + x 3 ≤ 1) (k : Fin 4) :
    proj3 (unboundedFirstPartialNet.srnJumpMap k x) = jump3 k (proj3 x) := by
  have hc1 := congrArg Prod.fst (srnJumpMap_ce2_coords k x)
  have hc2 := congrArg Prod.snd (srnJumpMap_ce2_coords k x)
  dsimp only [proj3] at hc1 hc2 ⊢; rw [hc1, hc2]
  rcases (by omega : (x 1 = 1 ∧ x 2 = 0) ∨ (x 1 = 0 ∧ x 2 = 1) ∨ (x 1 = 0 ∧ x 2 = 0)) with
    ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
    (rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [jump3, hx1, hx2])

private lemma expectedOutput_ce2_axis_eq {y : Fin 4 → ℕ} (hy : y 1 + y 2 + y 3 ≤ 1)
    {ξ₁ : ℝ} (hξ₁ : ξ₁ ^ 2 ≠ 2) (t : ℝ≥0) :
    unboundedFirstPartialNet.expectedOutput ![0, ξ₁] y ce2Obs t =
      if proj3 y = 0 then
        (Real.exp (-ξ₁ ^ 2 * (t : ℝ)) - Real.exp (-2 * (t : ℝ))) / (2 - ξ₁ ^ 2)
      else if proj3 y = 1 then Real.exp (-ξ₁ ^ 2 * (t : ℝ))
      else 0 := by
  let D : Set (Fin 4 → ℕ) := {x | x 1 + x 2 + x 3 ≤ 1}
  let Δ := unboundedFirstPartialNet.srnJumpMap
  let Φ := unboundedFirstPartialNet.srnRate ![0, ξ₁]
  have hinv : ∀ k, ∀ x ∈ D, Δ k x ∈ D := fun k x hx ↦ (tailMass_srnJumpMap_le k x).trans hx
  have hΦ : ∀ k, ∀ x ∈ D, 0 ≤ Φ k x := fun k x _ ↦ by
    dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
    exact unboundedFirstPartialNet_propensity_nonneg k x _
  have hΔ : ∀ k, ∀ x ∈ D, proj3 (Δ k x) = jump3 k (proj3 x) :=
    fun k _ hx ↦ proj3_srnJumpMap_eq hx k
  have hrate : ∀ k, ∀ x ∈ D, Φ k x = rate3 ξ₁ k (proj3 x) := fun k x hx ↦ by
    have hx_le : x 1 + x 2 + x 3 ≤ 1 := hx
    dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
    rcases (by omega : (x 1 = 1 ∧ x 2 = 0) ∨ (x 1 = 0 ∧ x 2 = 1) ∨ (x 1 = 0 ∧ x 2 = 0)) with
      ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      (rcases fin4_cases k with rfl | rfl | rfl | rfl <;> simp [proj3, rate3, hx1, hx2])
  have hobs : ∀ x ∈ D, ce2Obs x = obs3 (proj3 x) := fun x hx ↦ by
    have hx_le : x 1 + x 2 + x 3 ≤ 1 := hx
    rw [ce2Obs_apply]
    rcases (by omega : (x 1 = 1 ∧ x 2 = 0) ∨ (x 1 = 0 ∧ x 2 = 1) ∨ (x 1 = 0 ∧ x 2 = 0)) with
      ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> simp [proj3, obs3, hx1, hx2]
  have hae_obs : ∀ᵐ ω ∂ProbabilityTheory.jumpChainLaw Δ Φ y,
      ce2Obs (ProbabilityTheory.jumpProcess ω t) =
        obs3 (ProbabilityTheory.jumpProcess (mapJumpPath proj3 ω) t) := by
    filter_upwards [ae_mem_invariant_jumpChainLaw Δ Φ hy hinv hΦ] with ω hω
    rw [jumpProcess_mapJumpPath, ProbabilityTheory.jumpProcess_def]; exact hobs _ (hω _)
  have hmap := map_jumpChainLaw_of_intertwine Δ Φ jump3 (rate3 ξ₁) proj3 hy hinv hΦ hΔ hrate
  have hrate3_nn : ∀ k s, 0 ≤ rate3 ξ₁ k s := fun k s ↦ by
    rcases fin4_cases k with rfl | rfl | rfl | rfl <;>
      rcases fin3_cases s with rfl | rfl | rfl <;>
      simp only [rate3, ↓reduceIte] <;> positivity
  have hmPath : Measurable (mapJumpPath proj3) :=
    measurable_mapJumpPath (measurable_of_countable proj3)
  have hmObs3 : Measurable fun ω' : ℕ → Fin 3 × ℝ≥0∞ ↦
      obs3 (ProbabilityTheory.jumpProcess ω' t) :=
    (measurable_of_countable obs3).comp (ProbabilityTheory.measurable_jumpProcess t)
  rw [ReactionNetwork.expectedOutput_def, ReactionNetwork.srnLaw_def, integral_congr_ae hae_obs,
    ← integral_map hmPath.aemeasurable hmObs3.aestronglyMeasurable, hmap,
    ProbabilityTheory.integral_jumpProcess_eq_exp_smul_mulVec jump3 hrate3_nn obs3 t (proj3 y)]
  let q : Fin 3 → Fin 3 → ℝ := ProbabilityTheory.jumpOpMatrix jump3 (rate3 ξ₁)
  let u₁ : Fin 3 → ℝ := ![1, 0, 0]
  let u₂ : Fin 3 → ℝ := ![1, 2 - ξ₁ ^ 2, 0]
  have hQu₁ : ProbabilityTheory.jumpGeneratorCLM q u₁ = (-2 : ℝ) • u₁ := by
    rw [ProbabilityTheory.jumpGeneratorCLM_apply, ← ProbabilityTheory.jumpRateMatrix_mulVec,
      (ProbabilityTheory.isMarkovGenerator_jumpOpMatrix jump3 hrate3_nn).jumpRateMatrix_eq,
      ProbabilityTheory.jumpOpMatrix_mulVec]
    ext s; rw [ProbabilityTheory.jumpOp_apply]
    rcases fin3_cases s with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, jump3, rate3, u₁]; norm_num
  have hQu₂ : ProbabilityTheory.jumpGeneratorCLM q u₂ = (-ξ₁ ^ 2) • u₂ := by
    rw [ProbabilityTheory.jumpGeneratorCLM_apply, ← ProbabilityTheory.jumpRateMatrix_mulVec,
      (ProbabilityTheory.isMarkovGenerator_jumpOpMatrix jump3 hrate3_nn).jumpRateMatrix_eq,
      ProbabilityTheory.jumpOpMatrix_mulVec]
    ext s; rw [ProbabilityTheory.jumpOp_apply]
    rcases fin3_cases s with rfl | rfl | rfl <;>
      simp [Fin.sum_univ_four, jump3, rate3, u₂] <;> ring
  have hsub : 2 - ξ₁ ^ 2 ≠ 0 := sub_ne_zero.mpr hξ₁.symm
  have hdecomp : obs3 = (1 / (2 - ξ₁ ^ 2)) • u₂ - (1 / (2 - ξ₁ ^ 2)) • u₁ := by
    ext s; rcases fin3_cases s with rfl | rfl | rfl <;> simp [obs3, u₁, u₂]; field_simp [hsub]
  have hgen := ProbabilityTheory.isMarkovGenerator_jumpOpMatrix jump3 hrate3_nn
  have hmat := hgen.exp_smul_mulVec_eq_jumpSemigroup (t : ℝ) obs3
  rw [ProbabilityTheory.jumpSemigroup_def (q := q)] at hmat
  have hexp₁ : NormedSpace.exp ((t : ℝ) • ProbabilityTheory.jumpGeneratorCLM q) u₁ =
      Real.exp (-2 * (t : ℝ)) • u₁ := by
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ (μ := (t : ℝ) * (-2))
      (by rw [FunLike.coe_smul, Pi.smul_apply, hQu₁, smul_smul]), ← Real.exp_eq_exp_ℝ]
    congr 2; ring
  have hexp₂ : NormedSpace.exp ((t : ℝ) • ProbabilityTheory.jumpGeneratorCLM q) u₂ =
      Real.exp (-ξ₁ ^ 2 * (t : ℝ)) • u₂ := by
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ (μ := (t : ℝ) * (-ξ₁ ^ 2))
      (by rw [FunLike.coe_smul, Pi.smul_apply, hQu₂, smul_smul]), ← Real.exp_eq_exp_ℝ]
    congr 2; ring
  rw [hmat, hdecomp, map_sub, map_smul, map_smul, hexp₁, hexp₂]
  rcases fin3_cases (proj3 y) with h | h | h <;> rw [h] <;> simp [u₁, u₂]
  · ring
  · field_simp [hsub]

private def ce2Sens1Closed (y : Fin 4 → ℕ) (r : ℝ) : ℝ :=
  if proj3 y = 0 then 2 * ((1 - r) * Real.exp (-r) - Real.exp (-2 * r))
  else if proj3 y = 1 then -2 * r * Real.exp (-r)
  else 0

private lemma firstOrderSensitivity_one_ce2_eq {y : Fin 4 → ℕ} (hy : y 1 + y 2 + y 3 ≤ 1)
    (t : ℝ≥0) :
    unboundedFirstPartialNet.firstOrderSensitivity 1 ce2Param y ce2Obs t =
      ce2Sens1Closed y (t : ℝ) := by
  rw [ReactionNetwork.firstOrderSensitivity_def, partialDeriv_apply]
  have hev : (fun s : ℝ ↦
      unboundedFirstPartialNet.expectedOutput (ce2Param + s • Pi.single 1 (1 : ℝ)) y ce2Obs t)
        =ᶠ[𝓝 0]
      fun s : ℝ ↦
        if proj3 y = 0 then
          (Real.exp (-(1 + s) ^ 2 * (t : ℝ)) - Real.exp (-2 * (t : ℝ))) / (2 - (1 + s) ^ 2)
        else if proj3 y = 1 then Real.exp (-(1 + s) ^ 2 * (t : ℝ))
        else 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hparam : ce2Param + s • Pi.single 1 (1 : ℝ) = ![0, 1 + s] := by
      ext m; fin_cases m <;> simp
    have hsq : (1 + s) ^ 2 ≠ 2 := by have := abs_lt.mp hs; nlinarith
    rw [hparam, expectedOutput_ce2_axis_eq hy hsq t]
  rw [hev.deriv_eq]; dsimp only [ce2Sens1Closed]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) ^ 2 * (t : ℝ)))
      (Real.exp (-(1 + 0) ^ 2 * (t : ℝ)) *
        (-(((2 : ℕ) : ℝ) * (1 + 0) ^ (2 - 1) * 1) * (t : ℝ))) 0 :=
    (Real.hasDerivAt_exp _).comp 0
      (((((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2).neg).mul_const _)
  rcases fin3_cases (proj3 y) with h0 | h1 | h2
  · rw [h0]; simp only [↓reduceIte]
    have hnum := hexp.sub (hasDerivAt_const (0 : ℝ) (Real.exp (-2 * (t : ℝ))))
    have hden := (hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
      (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow 2)
    have hdiv : HasDerivAt (fun s : ℝ ↦
        (Real.exp (-(1 + s) ^ 2 * (t : ℝ)) - Real.exp (-2 * (t : ℝ))) /
          (2 - (1 + s) ^ 2)) _ 0 := hnum.div hden (by norm_num)
    rw [hdiv.deriv]; norm_num; ring
  · rw [h1]; simp only [show ((1 : Fin 3) = 0) = False by decide, ↓reduceIte]
    rw [hexp.deriv]; norm_num; ring
  · rw [h2]
    simp [show ((2 : Fin 3) = 0) = False by decide,
      show ((2 : Fin 3) = 1) = False by decide]

private lemma abs_ce2Sens1Closed_le (y : Fin 4 → ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |ce2Sens1Closed y r| ≤ 4 := by
  have he1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : Real.exp (-2 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp1 : 0 < Real.exp (-r) := Real.exp_pos _
  have hp2 : 0 < Real.exp (-2 * r) := Real.exp_pos _
  dsimp only [ce2Sens1Closed]; split_ifs
  · rw [abs_le]; constructor <;> nlinarith
  · rw [abs_le]; constructor <;> nlinarith
  · norm_num

private lemma jumpProcess_fastGrowthSeq_le_sum {ω : ℕ → (Fin 4 → ℕ) × ℝ≥0∞}
    (hfin : ProbabilityTheory.jumpCountAt ω 1 < ⊤) {s : ℝ} (hs : s ≤ 1) :
    fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) ≤
      ∑ j ∈ Finset.range (⌊(ProbabilityTheory.jumpCountAt ω 1).toNNReal⌋₊ + 1),
        fastGrowthSeq ((ω j).1 0) := by
  have hts : Real.toNNReal s ≤ (1 : ℝ≥0) := Real.toNNReal_le_one.mpr hs
  have hcnt : ProbabilityTheory.jumpCountAt ω (Real.toNNReal s) ≤
      ProbabilityTheory.jumpCountAt ω 1 := by
    rw [ProbabilityTheory.jumpCountAt_def, ProbabilityTheory.jumpCountAt_def]
    refine tsum_le_tsum fun l ↦ ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (h1.trans (ENNReal.coe_le_coe.mpr hts)))
    · exact zero_le
    · exact le_rfl
  let l : ℕ := ⌊(ProbabilityTheory.jumpCountAt ω (Real.toNNReal s)).toNNReal⌋₊
  have hl : l ∈ Finset.range (⌊(ProbabilityTheory.jumpCountAt ω 1).toNNReal⌋₊ + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (ENNReal.toNNReal_mono hfin.ne hcnt)))
  rw [ProbabilityTheory.jumpProcess_def]
  exact Finset.single_le_sum (fun j _ ↦ (fastGrowthSeq_pos ((ω j).1 0)).le) hl

private lemma secondOrderPathFunctional_ce2_eq_of_good {ω : ℕ → (Fin 4 → ℕ) × ℝ≥0∞}
    (hfin : ProbabilityTheory.jumpCountAt ω 1 < ⊤)
    (hmem : ∀ n : ℕ, (ω n).1 1 + (ω n).1 2 + (ω n).1 3 ≤ 1) :
    unboundedFirstPartialNet.secondOrderPathFunctional 0 1 ce2Param ce2Obs 1 ω =
      -∫ s in (0 : ℝ)..1,
        (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) *
          fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) *
          (1 - s) * Real.exp (-(1 - s)) := by
  let X : ℝ → (Fin 4 → ℕ) := fun s ↦ ProbabilityTheory.jumpProcess ω (Real.toNNReal s)
  have hX_mem : ∀ s : ℝ, X s 1 + X s 2 + X s 3 ≤ 1 := fun s ↦ by
    dsimp only [X]; rw [ProbabilityTheory.jumpProcess_def]; exact hmem _
  have hX_disp_mem : ∀ k : Fin 4, ∀ s : ℝ,
      let z := displaceState (unboundedFirstPartialNet.stoich k) (X s)
      z 1 + z 2 + z 3 ≤ 1 := fun k s ↦ by
    have h := (tailMass_srnJumpMap_le k (X s)).trans (hX_mem s)
    rwa [ReactionNetwork.srnJumpMap_apply] at h
  have ht1 : ∀ k : Fin 4, (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      partialDeriv2 0 1 (unboundedFirstPartialNet.propensity k (X s)) ce2Param *
        stateDiff (unboundedFirstPartialNet.stoich k)
          (fun y ↦ unboundedFirstPartialNet.expectedOutput ce2Param y ce2Obs
            (Real.toNNReal (((1 : ℝ≥0) : ℝ) - s))) (X s)) = 0 := fun k ↦
    (intervalIntegral.integral_congr fun s _ ↦ by
      rw [partialDeriv2_zero_one_unboundedFirstPartialNet, zero_mul]).trans
      intervalIntegral.integral_zero
  have ht3 : ∀ k : Fin 4, (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      partialDeriv 1 (unboundedFirstPartialNet.propensity k (X s)) ce2Param *
        stateDiff (unboundedFirstPartialNet.stoich k)
          (fun y ↦ unboundedFirstPartialNet.firstOrderSensitivity 0 ce2Param y ce2Obs
            (Real.toNNReal (((1 : ℝ≥0) : ℝ) - s))) (X s)) = 0 := fun k ↦
    (intervalIntegral.integral_congr fun s _ ↦ by
      rw [partialDeriv_one_unboundedFirstPartialNet]
      by_cases hk : k = 3
      · subst hk
        by_cases hx2 : X s 2 = 0
        · simp [hx2]
        · have hx_le := hX_mem s
          have hx1 : X s 1 = 0 := by omega
          have hd1 : displaceState (unboundedFirstPartialNet.stoich 3) (X s) 1 = 0 := by
            have hc := congrArg Prod.fst (srnJumpMap_ce2_coords 3 (X s))
            rw [ReactionNetwork.srnJumpMap_apply] at hc
            simp only [Fin.reduceEq, false_and, ↓reduceIte, hx1] at hc
            split_ifs at hc <;> exact hc
          rw [stateDiff_apply, firstOrderSensitivity_zero_of_x1_eq_zero hd1,
            firstOrderSensitivity_zero_of_x1_eq_zero hx1, sub_self, mul_zero]
      · simp [hk]).trans intervalIntegral.integral_zero
  have ht2_0 : (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      partialDeriv 0 (unboundedFirstPartialNet.propensity 0 (X s)) ce2Param *
        stateDiff (unboundedFirstPartialNet.stoich 0)
          (fun y ↦ unboundedFirstPartialNet.firstOrderSensitivity 1 ce2Param y ce2Obs
            (Real.toNNReal (((1 : ℝ≥0) : ℝ) - s))) (X s)) = 0 :=
    (intervalIntegral.integral_congr fun s _ ↦ by
      rw [partialDeriv_zero_unboundedFirstPartialNet_ce2Param]; simp).trans
      intervalIntegral.integral_zero
  have ht2_3 : (∫ s in (0 : ℝ)..((1 : ℝ≥0) : ℝ),
      partialDeriv 0 (unboundedFirstPartialNet.propensity 3 (X s)) ce2Param *
        stateDiff (unboundedFirstPartialNet.stoich 3)
          (fun y ↦ unboundedFirstPartialNet.firstOrderSensitivity 1 ce2Param y ce2Obs
            (Real.toNNReal (((1 : ℝ≥0) : ℝ) - s))) (X s)) = 0 :=
    (intervalIntegral.integral_congr fun s _ ↦ by
      rw [partialDeriv_zero_unboundedFirstPartialNet_ce2Param]; simp).trans
      intervalIntegral.integral_zero
  let F : Fin 4 → ℝ → ℝ := fun k s ↦
    partialDeriv 0 (unboundedFirstPartialNet.propensity k (X s)) ce2Param *
      stateDiff (unboundedFirstPartialNet.stoich k)
        (fun y ↦ unboundedFirstPartialNet.firstOrderSensitivity 1 ce2Param y ce2Obs
          (Real.toNNReal (((1 : ℝ≥0) : ℝ) - s))) (X s)
  have hX_meas : Measurable X :=
    ProbabilityTheory.measurable_uncurry_jumpProcess.comp
      (measurable_real_toNNReal.prodMk measurable_const)
  let A_max : ℝ := ∑ j ∈ Finset.range (⌊(ProbabilityTheory.jumpCountAt ω 1).toNNReal⌋₊ + 1),
    fastGrowthSeq ((ω j).1 0)
  have hF_int : ∀ k : Fin 4, IntervalIntegrable (F k) volume 0 1 := fun k ↦ by
    have hF_eq : F k = fun s ↦
        partialDeriv 0 (unboundedFirstPartialNet.propensity k (X s)) ce2Param *
          (ce2Sens1Closed (displaceState (unboundedFirstPartialNet.stoich k) (X s))
              (Real.toNNReal (1 - s) : ℝ) -
            ce2Sens1Closed (X s) (Real.toNNReal (1 - s) : ℝ)) := by
      ext s; dsimp only [F]
      rw [NNReal.coe_one, stateDiff_apply,
        firstOrderSensitivity_one_ce2_eq (hX_disp_mem k s),
        firstOrderSensitivity_one_ce2_eq (hX_mem s)]
    have hsens_meas : ∀ g : (Fin 4 → ℕ) → Fin 4 → ℕ,
        Measurable fun s : ℝ ↦ ce2Sens1Closed (g (X s)) (Real.toNNReal (1 - s) : ℝ) := fun g ↦ by
      have heq_s : (fun s : ℝ ↦ ce2Sens1Closed (g (X s)) (Real.toNNReal (1 - s) : ℝ)) =
          fun s : ℝ ↦
            (if proj3 (g (X s)) = 0 then (1 : ℝ) else 0) *
              (2 * ((1 - (Real.toNNReal (1 - s) : ℝ)) * Real.exp (-(Real.toNNReal (1 - s) : ℝ)) -
                Real.exp (-2 * (Real.toNNReal (1 - s) : ℝ)))) +
            (if proj3 (g (X s)) = 1 then (1 : ℝ) else 0) *
              (-2 * (Real.toNNReal (1 - s) : ℝ) * Real.exp (-(Real.toNNReal (1 - s) : ℝ))) := by
        ext s; dsimp only [ce2Sens1Closed]
        rcases fin3_cases (proj3 (g (X s))) with h | h | h <;> rw [h] <;> norm_num
      rw [heq_s]
      have hm0 : Measurable fun s : ℝ ↦ if proj3 (g (X s)) = 0 then (1 : ℝ) else 0 :=
        (measurable_of_countable fun x : Fin 4 → ℕ ↦
          if proj3 (g x) = 0 then (1 : ℝ) else 0).comp hX_meas
      have hm1 : Measurable fun s : ℝ ↦ if proj3 (g (X s)) = 1 then (1 : ℝ) else 0 :=
        (measurable_of_countable fun x : Fin 4 → ℕ ↦
          if proj3 (g x) = 1 then (1 : ℝ) else 0).comp hX_meas
      have hmr : Measurable fun s : ℝ ↦ (Real.toNNReal (1 - s) : ℝ) :=
        measurable_coe_nnreal_real.comp (measurable_real_toNNReal.comp
          (measurable_const.sub measurable_id))
      exact (hm0.mul (measurable_const.mul
          (((measurable_const.sub hmr).mul hmr.neg.exp).sub
            ((measurable_const.mul hmr).exp)))).add
        (hm1.mul ((measurable_const.mul hmr).mul hmr.neg.exp))
    have hF_meas : Measurable (F k) := by
      rw [hF_eq]
      exact ((measurable_of_countable fun x : Fin 4 → ℕ ↦
          partialDeriv 0 (unboundedFirstPartialNet.propensity k x) ce2Param).comp hX_meas).mul
        ((hsens_meas (displaceState (unboundedFirstPartialNet.stoich k))).sub (hsens_meas id))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 8 * A_max))
      hF_meas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun s hs ↦ ?_))
    rw [hF_eq, Real.norm_eq_abs, abs_mul]
    have hr0 : 0 ≤ (Real.toNNReal (1 - s) : ℝ) := NNReal.coe_nonneg _
    have hr1 : (Real.toNNReal (1 - s) : ℝ) ≤ 1 := by
      rw [Real.coe_toNNReal (1 - s) (by linarith [hs.2])]; linarith [hs.1]
    have hdiff : |ce2Sens1Closed (displaceState (unboundedFirstPartialNet.stoich k) (X s))
        (Real.toNNReal (1 - s) : ℝ) - ce2Sens1Closed (X s) (Real.toNNReal (1 - s) : ℝ)| ≤ 8 :=
      (abs_sub _ _).trans (by
        linarith [abs_ce2Sens1Closed_le (displaceState (unboundedFirstPartialNet.stoich k) (X s))
          hr0 hr1, abs_ce2Sens1Closed_le (X s) hr0 hr1])
    have hp_le : |partialDeriv 0 (unboundedFirstPartialNet.propensity k (X s)) ce2Param| ≤
        A_max := by
      rw [partialDeriv_zero_unboundedFirstPartialNet_ce2Param]
      have hx1_le : (X s 1 : ℝ) ≤ 1 := by exact_mod_cast (by have := hX_mem s; omega : X s 1 ≤ 1)
      have hfast : fastGrowthSeq (X s 0) ≤ A_max := jumpProcess_fastGrowthSeq_le_sum hfin hs.2
      have hfp : 0 ≤ fastGrowthSeq (X s 0) := (fastGrowthSeq_pos _).le
      have hAm : 0 ≤ A_max := le_trans hfp hfast
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · simpa using hAm
      · simp only [Fin.isValue, ↓reduceIte]
        rw [abs_of_nonneg (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) (X s 1)]
      · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_mul, abs_neg]
        rw [abs_of_nonneg (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) (X s 1)]
      · simpa using hAm
    nlinarith [abs_nonneg (partialDeriv 0 (unboundedFirstPartialNet.propensity k (X s)) ce2Param)]
  rw [ReactionNetwork.secondOrderPathFunctional_def, Fin.sum_univ_four]
  simp only [X] at ht1 ht3 ht2_0 ht2_3
  rw [ht1 0, ht1 1, ht1 2, ht1 3, ht3 0, ht3 1, ht3 2, ht3 3, ht2_0, ht2_3]
  simp only [NNReal.coe_one, zero_add, add_zero]
  change (∫ s in (0 : ℝ)..1, F 1 s) + (∫ s in (0 : ℝ)..1, F 2 s) = _
  rw [← intervalIntegral.integral_add (hF_int 1) (hF_int 2), ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hs
  have hr : (Real.toNNReal (1 - s) : ℝ) = 1 - s := Real.coe_toNNReal _ (by linarith [hs.2])
  dsimp only [F]
  rw [NNReal.coe_one, stateDiff_apply, stateDiff_apply,
    firstOrderSensitivity_one_ce2_eq (hX_disp_mem 1 s),
    firstOrderSensitivity_one_ce2_eq (hX_disp_mem 2 s),
    firstOrderSensitivity_one_ce2_eq (hX_mem s), hr,
    partialDeriv_zero_unboundedFirstPartialNet_ce2Param,
    partialDeriv_zero_unboundedFirstPartialNet_ce2Param]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have hx_le := hX_mem s
  by_cases hx1 : X s 1 = 0
  · simp [X, hx1]
  · have hx1_1 : X s 1 = 1 := by omega
    have hp1 : proj3 (displaceState (unboundedFirstPartialNet.stoich 1) (X s)) = 1 := by
      have hp := proj3_srnJumpMap_eq hx_le 1
      rw [ReactionNetwork.srnJumpMap_apply] at hp; simpa [proj3, jump3, hx1_1] using hp
    have hp2 : proj3 (displaceState (unboundedFirstPartialNet.stoich 2) (X s)) = 2 := by
      have hp := proj3_srnJumpMap_eq hx_le 2
      rw [ReactionNetwork.srnJumpMap_apply] at hp; simpa [proj3, jump3, hx1_1] using hp
    dsimp only [ce2Sens1Closed]; rw [hp1, hp2]
    simp only [show ((1 : Fin 3) = 0) = False by decide,
      show ((2 : Fin 3) = 0) = False by decide,
      show ((2 : Fin 3) = 1) = False by decide, ↓reduceIte]
    change (1 / 2 : ℝ) * (X s 1 : ℝ) * fastGrowthSeq (X s 0) *
        (-2 * (1 - s) * Real.exp (-(1 - s)) - _) +
      -(1 / 2 : ℝ) * (X s 1 : ℝ) * fastGrowthSeq (X s 0) * (0 - _) =
      -((X s 1 : ℝ) * fastGrowthSeq (X s 0) * (1 - s) * Real.exp (-(1 - s)))
    rw [hx1_1]; push_cast; ring

end Ce2Sensitivities

section Ce2Divergence

private def ce2StepState (k : ℕ) : Fin 4 → ℕ := ![k, 1, 0, 0]

private def ce2PrefEv : ℕ → ℝ → Set (ℕ → (Fin 4 → ℕ) × ℝ≥0∞)
  | 0, _ => {ω | ω 0 = (ce2Init, 0)}
  | m + 1, δ =>
      ce2PrefEv m δ ∩
        {ω | (ω (m + 1)).1 = ce2StepState (m + 1) ∧ (ω (m + 1)).2 ≤ ENNReal.ofReal δ}

private lemma measurableSet_piLE_ce2PrefEv (m : ℕ) (δ : ℝ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) m] (ce2PrefEv m δ) := by
  induction m with
  | zero =>
    exact @measurableSet_eq_fun _ _ (Filtration.piLE 0) _ _ _ _
      (Filtration.adapted_piLE 0) measurable_const
  | succ m ih =>
    refine ((Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞)).mono
        (Nat.le_succ m) _ ih).inter ?_
    exact (@measurableSet_eq_fun _ _ (Filtration.piLE (m + 1)) _ _ _ _
        (@Measurable.comp _ _ _
          (Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) (m + 1)) _ _
          Prod.fst _ measurable_fst (Filtration.adapted_piLE (m + 1)))
        measurable_const).inter
      (@measurableSet_le _ _ _ _ _ (Filtration.piLE (m + 1)) _ _ _ _ _
        (@Measurable.comp _ _ _
          (Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) (m + 1)) _ _
          Prod.snd _ measurable_snd (Filtration.adapted_piLE (m + 1)))
        measurable_const)

private lemma state_of_mem_ce2PrefEv {m : ℕ} {δ : ℝ} {ω : ℕ → (Fin 4 → ℕ) × ℝ≥0∞}
    (hω : ω ∈ ce2PrefEv m δ) : (ω m).1 = ce2StepState m := by
  cases m with
  | zero => have h0 : ω 0 = (ce2Init, 0) := hω; rw [h0]; rfl
  | succ m => exact hω.2.1

private lemma wait_le_of_mem_ce2PrefEv {m : ℕ} {δ : ℝ} {ω : ℕ → (Fin 4 → ℕ) × ℝ≥0∞}
    (hω : ω ∈ ce2PrefEv m δ) : ∀ k < m, (ω (k + 1)).2 ≤ ENNReal.ofReal δ := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih hω.1 k hlt
    · exact hω.2.2

private lemma one_sub_exp_neg_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ 1 - Real.exp (-u) := by
  have h1 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have h2 : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have h4 : (u + 1) * Real.exp (-u) ≤ 1 := by nlinarith
  have h5 : 1 ≤ (u + 1) * (1 - u / 2) := by nlinarith
  nlinarith

private lemma ce2StepState_totalJumpRate (m : ℕ) :
    ProbabilityTheory.totalJumpRate (unboundedFirstPartialNet.srnRate ce2Param)
      (ce2StepState m) = 3 := by
  rw [ProbabilityTheory.totalJumpRate_apply, Fin.sum_univ_four]
  simp [ce2StepState]; norm_num

private lemma ce2StepState_jumpStep_prob (m : ℕ) :
    ProbabilityTheory.jumpStepKernel unboundedFirstPartialNet.srnJumpMap
      (unboundedFirstPartialNet.srnRate ce2Param) (ce2StepState m)
      {ce2StepState (m + 1)} = ENNReal.ofReal (1 / 3) := by
  let Δ := unboundedFirstPartialNet.srnJumpMap
  let Φ := unboundedFirstPartialNet.srnRate ce2Param
  have hpos : 0 < ProbabilityTheory.totalJumpRate Φ (ce2StepState m) := by
    rw [ce2StepState_totalJumpRate]; norm_num
  rw [ProbabilityTheory.jumpStepKernel_apply_singleton (Δ := Δ) (Φ := Φ)
      (fun k ↦ by
        dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
        exact unboundedFirstPartialNet_propensity_nonneg k _ _),
    ite_eq_left_iff.mpr fun h ↦ absurd hpos h, ce2StepState_totalJumpRate, Fin.sum_univ_four]
  have hj0 : Δ 0 (ce2StepState m) = ce2StepState (m + 1) := by
    have hadm : IsAdmissibleStep (unboundedFirstPartialNet.stoich 0) (ce2StepState m) := by
      rw [isAdmissibleStep_iff]; intro c; fin_cases c <;> simp; omega
    ext c; dsimp only [Δ]; rw [ReactionNetwork.srnJumpMap_apply]
    have hz := displaceState_apply_of_admissible hadm c
    fin_cases c <;> simp [ce2StepState] at hz ⊢ <;> omega
  have hj1 : Δ 1 (ce2StepState m) ≠ ce2StepState (m + 1) := fun h ↦ by
    have hc := congrArg Prod.fst (srnJumpMap_ce2_coords 1 (ce2StepState m))
    dsimp only [Δ] at h; rw [h] at hc; simp [ce2StepState] at hc
  have hj2 : Δ 2 (ce2StepState m) ≠ ce2StepState (m + 1) := fun h ↦ by
    have hc := congrArg Prod.fst (srnJumpMap_ce2_coords 2 (ce2StepState m))
    dsimp only [Δ] at h; rw [h] at hc; simp [ce2StepState] at hc
  have hj3 : Δ 3 (ce2StepState m) ≠ ce2StepState (m + 1) := fun h ↦ by
    have hadm : ¬ IsAdmissibleStep (unboundedFirstPartialNet.stoich 3) (ce2StepState m) := by
      rw [isAdmissibleStep_iff]; intro ha; have h2 := ha 2; simp [ce2StepState] at h2
    dsimp only [Δ] at h
    rw [ReactionNetwork.srnJumpMap_apply, displaceState_of_not_admissible hadm] at h
    have h0 := congrFun h 0; simp [ce2StepState] at h0
  simp [hj0, hj1, hj2, hj3, Φ]

private lemma jumpChainLaw_ce2_inter_next {m : ℕ} {E : Set (ℕ → (Fin 4 → ℕ) × ℝ≥0∞)}
    (hE_piLE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) m] E)
    {y : Fin 4 → ℕ} (hy : ∀ ω ∈ E, (ω m).1 = y)
    {S : Set ((Fin 4 → ℕ) × ℝ≥0∞)} (hS : MeasurableSet S) :
    let Δ := unboundedFirstPartialNet.srnJumpMap
    let Φ := unboundedFirstPartialNet.srnRate ce2Param
    let P := ProbabilityTheory.jumpChainLaw Δ Φ ce2Init
    P (E ∩ {ω | ω (m + 1) ∈ S}) =
      ((ProbabilityTheory.jumpStepKernel Δ Φ y).prod (ProbabilityTheory.waitingKernel Φ y)) S *
        P E := by
  intro Δ Φ P
  have hE_meas : MeasurableSet E := Filtration.le _ m _ hE_piLE
  have h_inter_meas : MeasurableSet (E ∩ {ω | ω (m + 1) ∈ S}) :=
    hE_meas.inter (hS.preimage (measurable_pi_apply (m + 1)))
  let g : (ℕ → (Fin 4 → ℕ) × ℝ≥0∞) → ℝ≥0∞ := fun ω' ↦ S.indicator 1 (ω' 1)
  have hg : Measurable g := (measurable_const.indicator hS).comp (measurable_pi_apply 1)
  let F : (ℕ → (Fin 4 → ℕ) × ℝ≥0∞) × (ℕ → (Fin 4 → ℕ) × ℝ≥0∞) → ℝ≥0∞ := g ∘ Prod.snd
  have hF_meas : @Measurable _ _
      ((Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) m).prod MeasurableSpace.pi)
      inferInstance F :=
    @Measurable.comp _ _ _
      ((Filtration.piLE (X := fun _ : ℕ ↦ (Fin 4 → ℕ) × ℝ≥0∞) m).prod MeasurableSpace.pi)
      MeasurableSpace.pi inferInstance g Prod.snd hg
      (@measurable_snd _ _ (Filtration.piLE m) MeasurableSpace.pi)
  have hind : (E ∩ {ω | ω (m + 1) ∈ S}).indicator
      (1 : (ℕ → (Fin 4 → ℕ) × ℝ≥0∞) → ℝ≥0∞) =
      E.indicator (fun ω ↦ F (ω, ProbabilityTheory.jumpShift m ω)) := by
    ext ω
    by_cases hω : ω ∈ E
    · by_cases hSω : ω (m + 1) ∈ S <;> simp [hω, hSω, F, g]
    · simp [hω]
  rw [← lintegral_indicator_one h_inter_meas, hind, lintegral_indicator hE_meas,
    ProbabilityTheory.setLIntegral_jumpShift_disintegration Δ Φ ce2Init m hE_piLE hF_meas]
  have hinner : ∀ ω ∈ E,
      (∫⁻ ω', F (ω, ω') ∂ProbabilityTheory.jumpChainLaw Δ Φ (ω m).1) =
        ((ProbabilityTheory.jumpStepKernel Δ Φ y).prod
          (ProbabilityTheory.waitingKernel Φ y)) S := fun ω hω ↦ by
    rw [hy ω hω]; dsimp only [F, g, Function.comp_apply]
    rw [show (fun ω' : ℕ → (Fin 4 → ℕ) × ℝ≥0∞ ↦ S.indicator 1 (ω' 1)) =
        ((fun ω' ↦ ω' 1) ⁻¹' S).indicator 1 from rfl,
      lintegral_indicator_one (hS.preimage (measurable_pi_apply 1)),
      ← Measure.map_apply (measurable_pi_apply 1) hS, ProbabilityTheory.jumpChainLaw_eval_one]
  rw [setLIntegral_congr_fun hE_meas hinner, setLIntegral_const]

private lemma measure_ce2PrefEv (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (unboundedFirstPartialNet.srnLaw ce2Param ce2Init).real (ce2PrefEv n δ) =
      ((1 / 3 : ℝ) * (1 - Real.exp (-3 * δ))) ^ n := by
  let Δ := unboundedFirstPartialNet.srnJumpMap
  let Φ := unboundedFirstPartialNet.srnRate ce2Param
  let P := ProbabilityTheory.jumpChainLaw Δ Φ ce2Init
  have henn : ∀ m : ℕ, P (ce2PrefEv m δ) =
      ENNReal.ofReal (((1 / 3 : ℝ) * (1 - Real.exp (-3 * δ))) ^ m) := fun m ↦ by
    induction m with
    | zero =>
      have hm0 : MeasurableSet (ce2PrefEv 0 δ) :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      have h0 : P (ce2PrefEv 0 δ)ᶜ = 0 :=
        ae_iff.mp (ProbabilityTheory.jumpChainLaw_ae_eval_zero Δ Φ ce2Init)
      have h1 : P (ce2PrefEv 0 δ) = 1 := by
        rw [← compl_compl (ce2PrefEv 0 δ), prob_compl_eq_one_sub hm0.compl, h0, tsub_zero]
      rw [h1, pow_zero, ENNReal.ofReal_one]
    | succ m ih =>
      let S : Set ((Fin 4 → ℕ) × ℝ≥0∞) := {ce2StepState (m + 1)} ×ˢ Set.Iic (ENNReal.ofReal δ)
      have hS : MeasurableSet S := (measurableSet_singleton _).prod measurableSet_Iic
      have h_eq : ce2PrefEv (m + 1) δ = ce2PrefEv m δ ∩ {ω | ω (m + 1) ∈ S} := by
        ext ω; simp [ce2PrefEv, S]
      rw [h_eq, jumpChainLaw_ce2_inter_next (measurableSet_piLE_ce2PrefEv m δ)
          (fun _ hω ↦ state_of_mem_ce2PrefEv hω) hS,
        Measure.prod_prod, ce2StepState_jumpStep_prob m, ih]
      have hw_gt := ProbabilityTheory.waitingKernel_Ioi (Φ := Φ) (x := ce2StepState m)
        (by rw [ce2StepState_totalJumpRate]; norm_num) hδ
      rw [ce2StepState_totalJumpRate] at hw_gt
      have hw_le : ProbabilityTheory.waitingKernel Φ (ce2StepState m)
          (Set.Iic (ENNReal.ofReal δ)) = ENNReal.ofReal (1 - Real.exp (-3 * δ)) := by
        rw [← Set.compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi, hw_gt, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      rw [hw_le, ← ENNReal.ofReal_mul (by norm_num), mul_comm, ← ENNReal.ofReal_mul
        (pow_nonneg (mul_nonneg (by norm_num)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) m), pow_succ]
  rw [measureReal_def, ReactionNetwork.srnLaw_def, henn n,
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) n)]

/-- Although `unboundedFirstPartialNet` satisfies `SatisfiesPropensityDynkinOn` on all of
$\mathbb{R}^2$, is globally non-explosive, and satisfies `SatisfiesPropensityRegularityLiteral` at
`ce2Param` for $(0, 1)$ with polynomial-growth observable `ce2Obs`, the second-order BPA trajectory
functional `secondOrderPathFunctional 0 1 ce2Param ce2Obs 1` fails to be integrable under
`srnLaw ce2Param ce2Init`. -/
theorem unboundedFirstPartialNet_not_integrable_secondOrderPathFunctional :
    ¬ Integrable
      (unboundedFirstPartialNet.secondOrderPathFunctional 0 1 ce2Param ce2Obs 1)
      (unboundedFirstPartialNet.srnLaw ce2Param ce2Init) := by
  intro hInt
  let Δ := unboundedFirstPartialNet.srnJumpMap
  let Φ := unboundedFirstPartialNet.srnRate ce2Param
  let P := unboundedFirstPartialNet.srnLaw ce2Param ce2Init
  let Z := unboundedFirstPartialNet.secondOrderPathFunctional 0 1 ce2Param ce2Obs 1
  let M : ℝ := ∫ ω, ‖Z ω‖ ∂P
  let c : ℝ := (1 / 8 : ℝ) * Real.exp (-1) * Real.exp (-3 * (1 / 4 : ℝ))
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let n : ℕ := ⌈max M 0 / (32 * c)⌉₊ + 1
  let δ : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let S_tail : Set ((Fin 4 → ℕ) × ℝ≥0∞) := Set.univ ×ˢ Set.Ioi (ENNReal.ofReal (1 / 4 : ℝ))
  have hS_tail : MeasurableSet S_tail := MeasurableSet.univ.prod measurableSet_Ioi
  let A : Set (ℕ → (Fin 4 → ℕ) × ℝ≥0∞) := ce2PrefEv n δ ∩ {ω | ω (n + 1) ∈ S_tail}
  have hA_pre_piLE := measurableSet_piLE_ce2PrefEv n δ
  have hA_meas : MeasurableSet A :=
    (Filtration.le _ n _ hA_pre_piLE).inter (hS_tail.preimage (measurable_pi_apply (n + 1)))
  have hA_prob : P.real A =
      ((1 / 3 : ℝ) * (1 - Real.exp (-3 * δ))) ^ n * Real.exp (-3 * (1 / 4 : ℝ)) := by
    have hpre := measure_ce2PrefEv n hδ_pos.le
    have hpre_enn := ENNReal.ofReal_toReal (measure_ne_top P (ce2PrefEv n δ))
    rw [← measureReal_def, hpre] at hpre_enn
    dsimp only [P] at hpre_enn ⊢
    rw [ReactionNetwork.srnLaw_def] at hpre_enn
    have hw := ProbabilityTheory.waitingKernel_Ioi (Φ := Φ) (x := ce2StepState n)
      (by rw [ce2StepState_totalJumpRate]; norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [ce2StepState_totalJumpRate] at hw
    have hA_enn : P A =
        ENNReal.ofReal (((1 / 3 : ℝ) * (1 - Real.exp (-3 * δ))) ^ n *
          Real.exp (-3 * (1 / 4 : ℝ))) := by
      dsimp only [P]
      rw [ReactionNetwork.srnLaw_def,
        jumpChainLaw_ce2_inter_next hA_pre_piLE (fun _ hω ↦ state_of_mem_ce2PrefEv hω) hS_tail,
        Measure.prod_prod, measure_univ, one_mul, hw, ← hpre_enn, mul_comm,
        ENNReal.ofReal_mul (pow_nonneg (mul_nonneg (by norm_num)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) n)]
    rw [measureReal_def, hA_enn, ENNReal.toReal_ofReal (mul_nonneg
      (pow_nonneg (mul_nonneg (by norm_num)
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))) n) (Real.exp_pos _).le)]
  have hae_fin : ∀ᵐ ω ∂P, ProbabilityTheory.jumpCountAt ω 1 < ⊤ :=
    (unboundedFirstPartialNet_ae_tendsto_jumpTime ce2Param ce2Init).mono fun ω hω ↦
      ProbabilityTheory.tendsto_jumpTime_nhds_top_iff.mp hω 1
  have hae_mem : ∀ᵐ ω ∂P, ∀ m : ℕ, (ω m).1 1 + (ω m).1 2 + (ω m).1 3 ≤ 1 := by
    dsimp only [P]; rw [ReactionNetwork.srnLaw_def]
    exact ae_mem_invariant_jumpChainLaw Δ Φ (D := {x | x 1 + x 2 + x 3 ≤ 1})
      (by simp) (fun k x hx ↦ (tailMass_srnJumpMap_le k x).trans hx)
      (fun k x _ ↦ by
        dsimp only [Φ]; rw [ReactionNetwork.srnRate_apply]
        exact unboundedFirstPartialNet_propensity_nonneg k x _)
  let B_val : ℝ := (1 / 8 : ℝ) * Real.exp (-1) * fastGrowthSeq n
  have hae_bound : ∀ᵐ ω ∂(P.restrict A), B_val ≤ ‖Z ω‖ := by
    rw [ae_restrict_iff' hA_meas]
    filter_upwards [hae_fin, hae_mem] with ω hfin hmem hωA
    have hZ_eq := secondOrderPathFunctional_ce2_eq_of_good hfin hmem
    have hw_le := wait_le_of_mem_ce2PrefEv hωA.1
    have hjt_le : ProbabilityTheory.jumpTime ω n ≤ ENNReal.ofReal (1 / 4 : ℝ) := by
      rw [ProbabilityTheory.jumpTime_def]
      calc ∑ k ∈ Finset.range n, (ω (k + 1)).2
          ≤ ∑ _ ∈ Finset.range n, ENNReal.ofReal δ :=
            Finset.sum_le_sum fun k hk ↦ hw_le k (Finset.mem_range.mp hk)
        _ = (n : ℝ≥0∞) * ENNReal.ofReal δ := by simp
        _ = ENNReal.ofReal ((n : ℝ) * δ) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) := ENNReal.ofReal_le_ofReal (by
            dsimp only [δ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith)
    have hjt_ne_top : ProbabilityTheory.jumpTime ω n ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hjt_le
    let τ : ℝ := (ProbabilityTheory.jumpTime ω n).toReal
    have hτ_nn : 0 ≤ τ := ENNReal.toReal_nonneg
    have hτ_le : τ ≤ 1 / 4 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hjt_le
      rwa [ENNReal.toReal_ofReal (by norm_num)] at h
    have hjt_eq : ProbabilityTheory.jumpTime ω n = ENNReal.ofReal τ :=
      (ENNReal.ofReal_toReal hjt_ne_top).symm
    have hjt_succ : ENNReal.ofReal (τ + 1 / 4) < ProbabilityTheory.jumpTime ω (n + 1) := by
      rw [ProbabilityTheory.jumpTime_succ, hjt_eq, ENNReal.ofReal_add hτ_nn (by norm_num)]
      exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hωA.2.2
    let G : ℝ → ℝ := fun s ↦
      (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) *
        fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) *
        (1 - s) * Real.exp (-(1 - s))
    have hG_meas : Measurable G := by
      have hX_m : Measurable fun s : ℝ ↦ ProbabilityTheory.jumpProcess ω (Real.toNNReal s) :=
        ProbabilityTheory.measurable_uncurry_jumpProcess.comp
          (measurable_real_toNNReal.prodMk measurable_const)
      exact (((measurable_of_countable fun x : Fin 4 → ℕ ↦
          (x 1 : ℝ) * fastGrowthSeq (x 0)).comp hX_m).mul
        (measurable_const.sub measurable_id)).mul (measurable_const.sub measurable_id).neg.exp
    have hG_int : IntegrableOn G (Set.Ioc 0 1) volume := by
      let C_G : ℝ := ∑ j ∈ Finset.range (⌊(ProbabilityTheory.jumpCountAt ω 1).toNNReal⌋₊ + 1),
        fastGrowthSeq ((ω j).1 0)
      refine Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := C_G))
        hG_meas.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun s hs ↦ ?_))
      have hfast_le : fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) ≤ C_G :=
        jumpProcess_fastGrowthSeq_le_sum hfin hs.2
      have hx1_le : (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) ≤ 1 := by
        rw [ProbabilityTheory.jumpProcess_def]
        have hm := hmem ⌊(ProbabilityTheory.jumpCountAt ω (Real.toNNReal s)).toNNReal⌋₊
        exact_mod_cast (by omega :
          (ω ⌊(ProbabilityTheory.jumpCountAt ω (Real.toNNReal s)).toNNReal⌋₊).1 1 ≤ 1)
      have he_le : Real.exp (-(1 - s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.2])
      have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
      have hG_nn : 0 ≤ G s := by
        dsimp only [G]
        exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (fastGrowthSeq_pos _).le) (by linarith [hs.2])) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hG_nn]; dsimp only [G]
      have hprod1 : (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) *
          fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) ≤ C_G := by
        have := (fastGrowthSeq_pos (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0)).le
        nlinarith [Nat.cast_nonneg (α := ℝ) (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1)]
      have hprod2 : (1 - s) * Real.exp (-(1 - s)) ≤ 1 := by
        calc (1 - s) * Real.exp (-(1 - s))
            ≤ 1 * 1 := mul_le_mul h1s_le he_le (Real.exp_pos _).le zero_le_one
          _ = 1 := mul_one 1
      have hC_nn : 0 ≤ C_G := le_trans (fastGrowthSeq_pos _).le hfast_le
      calc (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) *
            fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0) *
            (1 - s) * Real.exp (-(1 - s))
          = ((ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 1 : ℝ) *
              fastGrowthSeq (ProbabilityTheory.jumpProcess ω (Real.toNNReal s) 0)) *
              ((1 - s) * Real.exp (-(1 - s))) := by ring
        _ ≤ C_G * 1 := mul_le_mul hprod1 hprod2
            (mul_nonneg (by linarith [hs.2]) (Real.exp_pos _).le) hC_nn
        _ = C_G := mul_one C_G
    have hsub_Ioc : Set.Ioc τ (τ + 1 / 4) ⊆ Set.Ioc 0 1 := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hG_sub_lb : ∀ s ∈ Set.Ioc τ (τ + 1 / 4),
        (1 / 2 : ℝ) * Real.exp (-1) * fastGrowthSeq n ≤ G s := fun s hs ↦ by
      have hs_nn : 0 ≤ s := by linarith [hs.1]
      have hcoe_s : ((Real.toNNReal s : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s := rfl
      have hm1 : ProbabilityTheory.jumpTime ω n ≤ ((Real.toNNReal s : ℝ≥0) : ℝ≥0∞) := by
        rw [hjt_eq, hcoe_s]; exact ENNReal.ofReal_le_ofReal hs.1.le
      have hm2 : ((Real.toNNReal s : ℝ≥0) : ℝ≥0∞) < ProbabilityTheory.jumpTime ω (n + 1) := by
        rw [hcoe_s]; exact (ENNReal.ofReal_le_ofReal hs.2).trans_lt hjt_succ
      have hproc : ProbabilityTheory.jumpProcess ω (Real.toNNReal s) = ce2StepState n := by
        rw [ProbabilityTheory.jumpProcess_eq_of_mem hm1 hm2]
        exact state_of_mem_ce2PrefEv hωA.1
      dsimp only [G]; rw [hproc]
      simp only [ce2StepState, Matrix.cons_val_one, Matrix.cons_val_zero, Nat.cast_one, one_mul]
      have h1s : 1 / 2 ≤ 1 - s := by linarith [hs.2, hτ_le]
      have hexp_lb : Real.exp (-1) ≤ Real.exp (-(1 - s)) :=
        Real.exp_le_exp.mpr (by linarith [hs_nn])
      have h1 : (1 / 2 : ℝ) * Real.exp (-1) ≤ (1 - s) * Real.exp (-(1 - s)) :=
        mul_le_mul h1s hexp_lb (Real.exp_pos _).le (by linarith)
      calc (1 / 2 : ℝ) * Real.exp (-1) * fastGrowthSeq n
          = fastGrowthSeq n * ((1 / 2 : ℝ) * Real.exp (-1)) := by ring
        _ ≤ fastGrowthSeq n * ((1 - s) * Real.exp (-(1 - s))) :=
            mul_le_mul_of_nonneg_left h1 (fastGrowthSeq_pos n).le
        _ = fastGrowthSeq n * (1 - s) * Real.exp (-(1 - s)) := by ring
    have hint_lb : B_val ≤ ∫ s in (0 : ℝ)..1, G s := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      have hmono1 : ∫ s in Set.Ioc τ (τ + 1 / 4), G s ≤ ∫ s in Set.Ioc 0 1, G s :=
        setIntegral_mono_set hG_int
          ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ by
            dsimp only [G]
            exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (fastGrowthSeq_pos _).le) (by linarith [hs.2])) (Real.exp_pos _).le))
          hsub_Ioc.eventuallySubset
      have hmono2 : (∫ _ in Set.Ioc τ (τ + 1 / 4),
          (1 / 2 : ℝ) * Real.exp (-1) * fastGrowthSeq n) ≤
          ∫ s in Set.Ioc τ (τ + 1 / 4), G s :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hG_int.mono_set hsub_Ioc) measurableSet_Ioc hG_sub_lb
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        show τ + 1 / 4 - τ = (1 / 4 : ℝ) by ring,
        ENNReal.toReal_ofReal (by norm_num), smul_eq_mul] at hmono2
      dsimp only [B_val]; linarith
    change B_val ≤ ‖Z ω‖
    rw [Real.norm_eq_abs, show Z ω = -∫ s in (0 : ℝ)..1, G s from hZ_eq, abs_neg]
    exact hint_lb.trans (le_abs_self _)
  have hM_ge : B_val * P.real A ≤ M := by
    have h1 : B_val * P.real A = ∫ _ in A, B_val ∂P := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    have h2 : ∫ _ in A, B_val ∂P ≤ ∫ ω in A, ‖Z ω‖ ∂P :=
      setIntegral_mono_ae_restrict (integrableOn_const (hs := (measure_lt_top P A).ne))
        hInt.norm.integrableOn hae_bound
    have h3 : ∫ ω in A, ‖Z ω‖ ∂P ≤ M :=
      setIntegral_le_integral hInt.norm (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    linarith
  have hprob_lb : (1 / (8 * ((n : ℝ) + 1))) ^ n * Real.exp (-3 * (1 / 4 : ℝ)) ≤ P.real A := by
    rw [hA_prob]
    have h3δ_le : 3 * δ ≤ 1 := by
      dsimp only [δ]; rw [mul_one_div, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hexp_lb := one_sub_exp_neg_ge_half (by positivity : 0 ≤ 3 * δ) h3δ_le
    rw [show -(3 * δ) = -3 * δ by ring] at hexp_lb
    have hbase : 1 / (8 * ((n : ℝ) + 1)) ≤ (1 / 3 : ℝ) * (1 - Real.exp (-3 * δ)) := by
      have heq : (1 / 3 : ℝ) * (3 * δ / 2) = 1 / (8 * ((n : ℝ) + 1)) := by
        dsimp only [δ]; field_simp; ring
      linarith
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hbase n) (Real.exp_pos _).le
  have hprod_lb : 32 * c * ((n : ℝ) + 1) ≤ B_val * P.real A := by
    have hB_nn : 0 ≤ B_val := by have := fastGrowthSeq_pos n; dsimp only [B_val]; positivity
    have hstep1 : B_val * ((1 / (8 * ((n : ℝ) + 1))) ^ n * Real.exp (-3 * (1 / 4 : ℝ))) ≤
        B_val * P.real A := mul_le_mul_of_nonneg_left hprob_lb hB_nn
    have hpow_id : fastGrowthSeq n * (1 / (8 * ((n : ℝ) + 1))) ^ n =
        32 * ((n : ℝ) + 1) * (4 : ℝ) ^ n := by
      rw [fastGrowthSeq_apply, pow_succ', mul_assoc, ← mul_pow]
      congr 1
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]; norm_num
    have h4n : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hcn : 0 ≤ 32 * c * ((n : ℝ) + 1) := by positivity
    have hstep2 : 32 * c * ((n : ℝ) + 1) ≤
        B_val * ((1 / (8 * ((n : ℝ) + 1))) ^ n * Real.exp (-3 * (1 / 4 : ℝ))) := by
      calc 32 * c * ((n : ℝ) + 1)
          = (32 * c * ((n : ℝ) + 1)) * 1 := (mul_one _).symm
        _ ≤ (32 * c * ((n : ℝ) + 1)) * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_left h4n hcn
        _ = c * (32 * ((n : ℝ) + 1) * (4 : ℝ) ^ n) := by ring
        _ = c * (fastGrowthSeq n * (1 / (8 * ((n : ℝ) + 1))) ^ n) := by rw [hpow_id]
        _ = B_val * ((1 / (8 * ((n : ℝ) + 1))) ^ n * Real.exp (-3 * (1 / 4 : ℝ))) := by
            dsimp only [B_val, c]; ring
    linarith
  have hn_gt : M < 32 * c * ((n : ℝ) + 1) := by
    have hceil : max M 0 / (32 * c) ≤ (⌈max M 0 / (32 * c)⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : max M 0 ≤ (⌈max M 0 / (32 * c)⌉₊ : ℝ) * (32 * c) :=
      (div_le_iff₀ (by positivity)).mp hceil
    have hn_cast : (n : ℝ) = (⌈max M 0 / (32 * c)⌉₊ : ℝ) + 1 := by
      dsimp only [n]; push_cast; ring
    rw [hn_cast]; linarith [le_max_left M 0]
  linarith

end Ce2Divergence

end Papers.arxiv_2410_11471
