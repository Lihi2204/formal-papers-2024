module

/- Source paper attribution (adapted work):
   Adapted from: Wei-Kuo Chen, Heejune Kim, and Arnab Sen, "Disorder Chaos in Short-Range,
   Diluted, and Lévy Spin Glasses", arXiv:2404.09409v2 (2025-04-09),
   https://arxiv.org/abs/2404.09409v2. Original paper copyright (c) 2025 Wei-Kuo Chen,
   Heejune Kim, and Arnab Sen, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2404_09409.HypergraphDefs
public import PaperLib.Probability.Percolation.BernoulliProduct
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mixed p-Spin Hamiltonians, Gibbs Measures, Overlaps, and Disorder Perturbations

This module develops ball-growth assumptions, mixed $p$-spin Hamiltonians, Gibbs probability
measures at finite and zero temperature ($\beta \in [0, \infty]$), site overlaps, two-spin
correlations, and continuous and discrete disorder perturbations used in the short-range and diluted
spin-glass disorder-chaos results of Chen, Kim, and Sen (`arXiv:2404.09409`).

## Main declarations

- **Ball-growth assumptions**: `HasPolyBallGrowth`, `HasExpBallGrowth`.
- **Mixed $p$-spin Hamiltonians & Gibbs measures**: `mixedSpinHamiltonian`,
  `mixedSpinHamiltonian_eq_sum_card`, `hadamardSpin`, `mixedSpinHamiltonian_flip`,
  `mixedBoltzmannWeight`, `mixedPartition`, `groundStates`, `groundStates_nonempty`,
  `mixedGibbsMeasure`, `mixedGibbsMeasure_real_singleton`,
  `tendsto_mixedGibbsMeasure_real_singleton_atTop`.
- **Overlaps, correlations, and perturbations**: `spinOverlap`, `abs_spinOverlap_le_one`,
  `spinOverlap_sq_le_one`, `spinOverlap_sq_eq_sum_pair`, `twoSpinCorr`,
  `abs_twoSpinCorr_le_one`, `measurable_twoSpinCorr`, `memLp_two_twoSpinCorr`,
  `integral_spinOverlap_sq_eq_sum_twoSpinCorr`, `tendsto_twoSpinCorr_atTop`, `gaussianPi`,
  `contPerturb`, `discPerturb`, `expNegUnitInterval`, `contPerturbedOverlapSq`,
  `discPerturbedOverlapSq`, `unperturbedOverlapSq`, `contPerturbedOverlapSq_eq_sum_twoSpinCorr`,
  `discPerturbedOverlapSq_eq_sum_twoSpinCorr`, `tendsto_contPerturbedOverlapSq_atTop`,
  `tendsto_discPerturbedOverlapSq_atTop`, `exists_nontrivial_mixedSpinGlass_witness`.

## Source correspondence

In `output.tex`:
- Section 1.1 (`\label{edge set assumption: mixed p spin}`, `\label{eq: product notation}`,
  `\label{hamiltonian}`, `\label{Gibbs measure}`, `\label{def: perturbation}`):
  `HasPolyBallGrowth`, `HasExpBallGrowth`, `mixedSpinHamiltonian`, `mixedBoltzmannWeight`,
  `mixedPartition`, `groundStates`, `mixedGibbsMeasure`, `spinOverlap`, `contPerturb`,
  `discPerturb`, `contPerturbedOverlapSq`, `discPerturbedOverlapSq`, `unperturbedOverlapSq`.
-/

@[expose] public section

namespace Papers.arxiv_2404_09409

open Finset Filter Hypergraph MeasureTheory ProbabilityTheory
open scoped ENNReal Hypergraph NNReal Topology

section BallGrowthAssumptions

/-- Polynomial ball-growth hypothesis: `0 < A`, `0 < θ`, and every closed Berge ball of radius
`r ≥ 1` in `H` has cardinality at most `A * r ^ θ`. -/
def HasPolyBallGrowth (N : ℕ) (H : Hypergraph (Fin N)) (A θ : ℝ) : Prop :=
  0 < A ∧ 0 < θ ∧
    ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * (r : ℝ) ^ θ
lemma hasPolyBallGrowth_def (N : ℕ) (H : Hypergraph (Fin N)) (A θ : ℝ) :
    HasPolyBallGrowth N H A θ ↔ 0 < A ∧ 0 < θ ∧
      ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * (r : ℝ) ^ θ :=
  Iff.rfl
@[grind =] theorem hasPolyBallGrowth_iff {N : ℕ} {H : Hypergraph (Fin N)} {A θ : ℝ} :
    HasPolyBallGrowth N H A θ ↔ 0 < A ∧ 0 < θ ∧
      ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * (r : ℝ) ^ θ :=
  Iff.rfl

/-- Ball-cardinality consequence of `HasPolyBallGrowth` in `Finset.card` form. -/
theorem HasPolyBallGrowth.card_ball_le {N : ℕ} {H : Hypergraph (Fin N)} {A θ : ℝ}
    (h : HasPolyBallGrowth N H A θ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    ((ball H i r).card : ℝ) ≤ A * (r : ℝ) ^ θ := by
  rw [card_ball_eq_ncard]; exact h.2.2 r hr i

/-- Exponential ball-growth hypothesis: `0 < A`, `1 < γ`, and every closed Berge ball of radius
`r ≥ 1` in `H` has cardinality at most `A * γ ^ r`. -/
def HasExpBallGrowth (N : ℕ) (H : Hypergraph (Fin N)) (A γ : ℝ) : Prop :=
  0 < A ∧ 1 < γ ∧
    ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * γ ^ r
lemma hasExpBallGrowth_def (N : ℕ) (H : Hypergraph (Fin N)) (A γ : ℝ) :
    HasExpBallGrowth N H A γ ↔ 0 < A ∧ 1 < γ ∧
      ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * γ ^ r :=
  Iff.rfl
@[grind =] theorem hasExpBallGrowth_iff {N : ℕ} {H : Hypergraph (Fin N)} {A γ : ℝ} :
    HasExpBallGrowth N H A γ ↔ 0 < A ∧ 1 < γ ∧
      ∀ r : ℕ, 1 ≤ r → ∀ i : Fin N, ((ballSet H i r).ncard : ℝ) ≤ A * γ ^ r :=
  Iff.rfl

/-- Ball-cardinality consequence of `HasExpBallGrowth` in `Finset.card` form. -/
theorem HasExpBallGrowth.card_ball_le {N : ℕ} {H : Hypergraph (Fin N)} {A γ : ℝ}
    (h : HasExpBallGrowth N H A γ) {r : ℕ} (hr : 1 ≤ r) (i : Fin N) :
    ((ball H i r).card : ℝ) ≤ A * γ ^ r := by
  rw [card_ball_eq_ncard]; exact h.2.2 r hr i

end BallGrowthAssumptions

section MixedSpinHamiltonian

/-- Mixed $p$-spin Hamiltonian `H_J(σ) = ∑ e ∈ E, ρ |e| (J_e) * σ_e` on `Fin N → Bool`. -/
def mixedSpinHamiltonian {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (J : E → ℝ) (σ : Fin N → Bool) : ℝ := ∑ e : E, ρ e.1.card (J e) * isingSpinProd e.1 σ
lemma mixedSpinHamiltonian_def {N : ℕ} (E : Finset (Finset (Fin N))) (ρ : ℕ → ℝ → ℝ)
    (J : E → ℝ) (σ : Fin N → Bool) :
    mixedSpinHamiltonian E ρ J σ = ∑ e : E, ρ e.1.card (J e) * isingSpinProd e.1 σ := rfl

/-- When all hyperedges in `E` have size in `[2, Δ]`, `mixedSpinHamiltonian` decomposes as a sum
over $p$-spin interaction levels `p ∈ Icc 2 Δ`. -/
theorem mixedSpinHamiltonian_eq_sum_card {N Δ : ℕ} {E : Finset (Finset (Fin N))}
    (hE : ∀ e ∈ E, 2 ≤ e.card ∧ e.card ≤ Δ) (ρ : ℕ → ℝ → ℝ) (J : E → ℝ) (σ : Fin N → Bool) :
    mixedSpinHamiltonian E ρ J σ =
      ∑ p ∈ Finset.Icc 2 Δ, ∑ e ∈ Finset.univ.filter (fun e : E ↦ e.1.card = p),
        ρ p (J e) * isingSpinProd e.1 σ := by
  rw [mixedSpinHamiltonian_def, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset E)) (t := Finset.Icc 2 Δ) (g := fun e : E ↦ e.1.card)
    (fun e _ ↦ Finset.mem_Icc.mpr (hE e.1 e.2))]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun e he ↦
    by rw [(Finset.mem_filter.mp he).2]

/-- Measurability of `J ↦ mixedSpinHamiltonian E ρ J σ` when every `ρ p` is measurable. -/
theorem measurable_mixedSpinHamiltonian {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Measurable (ρ p)) (σ : Fin N → Bool) :
    Measurable (fun J : E → ℝ ↦ mixedSpinHamiltonian E ρ J σ) := by
  simp_rw [mixedSpinHamiltonian_def]
  exact Finset.measurable_sum Finset.univ fun e _ ↦
    ((hρ e.1.card).comp (measurable_pi_apply e)).mul measurable_const

/-- Coordinatewise Hadamard product of Boolean spin configurations `a` and `σ`. -/
def hadamardSpin {N : ℕ} (a σ : Fin N → Bool) : Fin N → Bool := fun i ↦ decide (a i = σ i)
lemma hadamardSpin_def {N : ℕ} (a σ : Fin N → Bool) :
    hadamardSpin a σ = fun i ↦ decide (a i = σ i) := rfl
@[simp, grind =] theorem hadamardSpin_apply {N : ℕ} (a σ : Fin N → Bool) (i : Fin N) :
    hadamardSpin a σ i = decide (a i = σ i) := rfl
/-- Coordinatewise evaluation of `isingSpin` under `hadamardSpin`. -/
theorem isingSpin_hadamardSpin {N : ℕ} (a σ : Fin N → Bool) (i : Fin N) :
    isingSpin (hadamardSpin a σ i) = isingSpin (a i) * isingSpin (σ i) := by
  cases ha : a i <;> cases hσ : σ i <;> simp [hadamardSpin_apply, ha, hσ]
@[simp] theorem isingSpinProd_hadamardSpin {N : ℕ} (A : Finset (Fin N)) (a σ : Fin N → Bool) :
    isingSpinProd A (hadamardSpin a σ) = isingSpinProd A a * isingSpinProd A σ := by
  simp only [isingSpinProd_def, isingSpin_hadamardSpin, Finset.prod_mul_distrib]
@[simp] theorem hadamardSpin_hadamardSpin {N : ℕ} (a σ : Fin N → Bool) :
    hadamardSpin a (hadamardSpin a σ) = σ := by
  ext i; cases ha : a i <;> cases hσ : σ i <;> simp [hadamardSpin_apply, ha, hσ]

/-- Commutativity of `hadamardSpin`. -/
theorem hadamardSpin_comm {N : ℕ} (a σ : Fin N → Bool) :
    hadamardSpin a σ = hadamardSpin σ a := by ext i; simp [hadamardSpin_apply, eq_comm]

/-- For every `a`, `hadamardSpin a` is a bijection on `Fin N → Bool`. -/
theorem hadamardSpin_bijective {N : ℕ} (a : Fin N → Bool) :
    Function.Bijective (hadamardSpin a) :=
  Function.Involutive.bijective (hadamardSpin_hadamardSpin a)

private lemma odd_map_isingSpinProd_mul {N : ℕ} {f : ℝ → ℝ} (hf : Function.Odd f)
    (A : Finset (Fin N)) (a : Fin N → Bool) (x : ℝ) :
    f x * isingSpinProd A a = f (isingSpinProd A a * x) := by
  have hpm : isingSpinProd A a = 1 ∨ isingSpinProd A a = -1 := by
    rw [isingSpinProd_def]
    induction A using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]; cases a i <;> rcases ih with h | h <;> simp [h]
  rcases hpm with h | h <;> simp [h, hf x]

/-- Gauge-flip invariance of `mixedSpinHamiltonian` when all `ρ p` are odd: flipping spins by `a`
transfers to multiplying each coupling `J e` by `isingSpinProd e.1 a`. -/
theorem mixedSpinHamiltonian_flip {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Function.Odd (ρ p)) (J : E → ℝ) (a σ : Fin N → Bool) :
    mixedSpinHamiltonian E ρ J (hadamardSpin a σ) =
      mixedSpinHamiltonian E ρ (fun e ↦ isingSpinProd e.1 a * J e) σ := by
  simp only [mixedSpinHamiltonian_def, isingSpinProd_hadamardSpin]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  calc ρ e.1.card (J e) * (isingSpinProd e.1 a * isingSpinProd e.1 σ)
      = (ρ e.1.card (J e) * isingSpinProd e.1 a) * isingSpinProd e.1 σ := by ring
    _ = ρ e.1.card (isingSpinProd e.1 a * J e) * isingSpinProd e.1 σ := by
        rw [odd_map_isingSpinProd_mul (hρ e.1.card)]

end MixedSpinHamiltonian

section MixedGibbsMeasure

/-- Unnormalized Boltzmann weight `exp (β * H σ)` of a Hamiltonian `H` at inverse temperature
`β`. -/
noncomputable def mixedBoltzmannWeight {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ)
    (σ : Fin N → Bool) : ℝ := Real.exp (β * H σ)
lemma mixedBoltzmannWeight_def {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    mixedBoltzmannWeight β H σ = Real.exp (β * H σ) := rfl

/-- Every Boltzmann weight `mixedBoltzmannWeight β H σ` is strictly positive. -/
theorem mixedBoltzmannWeight_pos {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    0 < mixedBoltzmannWeight β H σ := Real.exp_pos _

/-- Partition function `Z = ∑ σ, exp (β * H σ)` of a Hamiltonian `H` at inverse temperature `β`. -/
noncomputable def mixedPartition {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, mixedBoltzmannWeight β H σ
lemma mixedPartition_def {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ) :
    mixedPartition β H = ∑ σ : Fin N → Bool, mixedBoltzmannWeight β H σ := rfl

/-- The partition function `mixedPartition β H` is strictly positive. -/
theorem mixedPartition_pos {N : ℕ} (β : ℝ) (H : (Fin N → Bool) → ℝ) :
    0 < mixedPartition β H :=
  Finset.sum_pos (fun σ _ ↦ mixedBoltzmannWeight_pos β H σ) Finset.univ_nonempty

/-- Set of ground states of `H`: spin configurations maximizing `H`. -/
noncomputable def groundStates {N : ℕ} (H : (Fin N → Bool) → ℝ) : Finset (Fin N → Bool) :=
  @Finset.filter (Fin N → Bool) (fun σ ↦ ∀ σ', H σ' ≤ H σ) (Classical.decPred _) Finset.univ
lemma groundStates_def {N : ℕ} (H : (Fin N → Bool) → ℝ) :
    groundStates H =
      @Finset.filter (Fin N → Bool) (fun σ ↦ ∀ σ', H σ' ≤ H σ) (Classical.decPred _) Finset.univ :=
  rfl
@[simp, grind =] theorem mem_groundStates_iff {N : ℕ} {H : (Fin N → Bool) → ℝ} {σ : Fin N → Bool} :
    σ ∈ groundStates H ↔ ∀ σ', H σ' ≤ H σ := by classical simp [groundStates_def]

/-- Every Hamiltonian on `Fin N → Bool` has at least one ground state. -/
theorem groundStates_nonempty {N : ℕ} (H : (Fin N → Bool) → ℝ) : (groundStates H).Nonempty := by
  obtain ⟨σ₀, _, hmax⟩ := Finset.exists_max_image Finset.univ H Finset.univ_nonempty
  exact ⟨σ₀, mem_groundStates_iff.mpr fun σ' ↦ hmax σ' (Finset.mem_univ σ')⟩

/-- The cardinality of `groundStates H` is strictly positive. -/
theorem groundStates_card_pos {N : ℕ} (H : (Fin N → Bool) → ℝ) :
    0 < (groundStates H).card := Finset.card_pos.mpr (groundStates_nonempty H)

/-- All ground states of `H` attain the same Hamiltonian value. -/
theorem eq_of_mem_groundStates {N : ℕ} {H : (Fin N → Bool) → ℝ} {σ τ : Fin N → Bool}
    (hσ : σ ∈ groundStates H) (hτ : τ ∈ groundStates H) : H σ = H τ :=
  le_antisymm ((mem_groundStates_iff.mp hτ) σ) ((mem_groundStates_iff.mp hσ) τ)

/-- Gibbs probability measure of `H` at extended inverse temperature `β ∈ [0, ∞]`: for `β ≠ ⊤`, the
Boltzmann-weighted measure `latticeGibbsMeasure (mixedBoltzmannWeight β.toReal H)`; for `β = ⊤`,
the uniform probability measure on `groundStates H`. -/
noncomputable def mixedGibbsMeasure {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) :
    Measure (Fin N → Bool) :=
  if β = ⊤ then
    latticeGibbsMeasure ((groundStates H : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ)))
  else latticeGibbsMeasure (mixedBoltzmannWeight β.toReal H)
lemma mixedGibbsMeasure_def {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) :
    mixedGibbsMeasure β H =
      if β = ⊤ then
        latticeGibbsMeasure ((groundStates H : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ)))
      else latticeGibbsMeasure (mixedBoltzmannWeight β.toReal H) := rfl
/-- Evaluation of `mixedGibbsMeasure` at finite inverse temperature `β ≠ ⊤`. -/
theorem mixedGibbsMeasure_of_ne_top {N : ℕ} {β : ℝ≥0∞} (hβ : β ≠ ⊤) (H : (Fin N → Bool) → ℝ) :
    mixedGibbsMeasure β H = latticeGibbsMeasure (mixedBoltzmannWeight β.toReal H) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hβ
/-- Evaluation of `mixedGibbsMeasure` at zero temperature (`β = ⊤`). -/
theorem mixedGibbsMeasure_top {N : ℕ} (H : (Fin N → Bool) → ℝ) :
    mixedGibbsMeasure ⊤ H =
      latticeGibbsMeasure ((groundStates H : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ))) :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma sum_indicator_groundStates {N : ℕ} (H : (Fin N → Bool) → ℝ) :
    (∑ σ : Fin N → Bool, (groundStates H : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ)) σ) =
      ((groundStates H).card : ℝ) := by
  classical simp_rw [Set.indicator_apply, Finset.mem_coe]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

/-- `mixedGibbsMeasure β H` is a probability measure for every `β ∈ [0, ∞]`. -/
instance instIsProbabilityMeasureMixedGibbsMeasure {N : ℕ} (β : ℝ≥0∞)
    (H : (Fin N → Bool) → ℝ) : IsProbabilityMeasure (mixedGibbsMeasure β H) := by
  by_cases hβ : β = ⊤
  · subst hβ; rw [mixedGibbsMeasure_top]
    refine isProbabilityMeasure_latticeGibbsMeasure
      (fun σ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) σ) ?_
    rw [sum_indicator_groundStates]; exact Nat.cast_pos.mpr (groundStates_card_pos H)
  · rw [mixedGibbsMeasure_of_ne_top hβ]
    exact isProbabilityMeasure_latticeGibbsMeasure
      (fun σ ↦ (mixedBoltzmannWeight_pos β.toReal H σ).le) (mixedPartition_pos β.toReal H)

/-- Real singleton mass under `mixedGibbsMeasure β H` when `β ≠ ⊤`. -/
theorem mixedGibbsMeasure_real_singleton_of_ne_top {N : ℕ} {β : ℝ≥0∞} (hβ : β ≠ ⊤)
    (H : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    (mixedGibbsMeasure β H).real {σ} =
      mixedBoltzmannWeight β.toReal H σ / mixedPartition β.toReal H := by
  classical rw [mixedGibbsMeasure_of_ne_top hβ,
    latticeGibbsMeasure_real_apply (fun τ ↦ (mixedBoltzmannWeight_pos β.toReal H τ).le)]
  simp [mixedPartition_def]
/-- Real singleton mass under `mixedGibbsMeasure (ENNReal.ofReal b) H` for `0 ≤ b`. -/
theorem mixedGibbsMeasure_real_singleton_ofReal {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (H : (Fin N → Bool) → ℝ) (σ : Fin N → Bool) :
    (mixedGibbsMeasure (ENNReal.ofReal b) H).real {σ} =
      mixedBoltzmannWeight b H σ / mixedPartition b H := by
  rw [mixedGibbsMeasure_real_singleton_of_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hb]
/-- Real singleton mass under `mixedGibbsMeasure ⊤ H`. -/
theorem mixedGibbsMeasure_real_singleton_top {N : ℕ} (H : (Fin N → Bool) → ℝ)
    (σ : Fin N → Bool) :
    (mixedGibbsMeasure ⊤ H).real {σ} =
      if σ ∈ groundStates H then 1 / ((groundStates H).card : ℝ) else 0 := by
  rw [mixedGibbsMeasure_top,
    latticeGibbsMeasure_real_apply (fun τ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) τ),
    sum_indicator_groundStates]
  have hsum : (∑ x : Fin N → Bool, ({σ} : Set (Fin N → Bool)).indicator
        ((groundStates H : Set (Fin N → Bool)).indicator (fun _ ↦ (1 : ℝ))) x) =
      if σ ∈ groundStates H then (1 : ℝ) else 0 := by
    rw [Finset.sum_eq_single σ]
    · simp [Set.indicator_apply]
    · intro τ _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ σ)).elim
  rw [hsum]; by_cases hσ : σ ∈ groundStates H <;> simp [hσ]
/-- Real singleton mass formula for `mixedGibbsMeasure β H` valid for all `β ∈ [0, ∞]`. -/
theorem mixedGibbsMeasure_real_singleton {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ)
    (σ : Fin N → Bool) :
    (mixedGibbsMeasure β H).real {σ} =
      if β = ⊤ then if σ ∈ groundStates H then 1 / ((groundStates H).card : ℝ) else 0
      else mixedBoltzmannWeight β.toReal H σ / mixedPartition β.toReal H := by
  by_cases hβ : β = ⊤
  · subst hβ; simp [mixedGibbsMeasure_real_singleton_top]
  · simp [hβ, mixedGibbsMeasure_real_singleton_of_ne_top hβ]

/-- Finite-sum expansion of expectation under `mixedGibbsMeasure β H`. -/
theorem integral_mixedGibbsMeasure {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ)
    (f : (Fin N → Bool) → ℝ) :
    ∫ σ, f σ ∂mixedGibbsMeasure β H =
      ∑ σ : Fin N → Bool, (mixedGibbsMeasure β H).real {σ} * f σ := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [smul_eq_mul]

/-- Zero-temperature limit of singleton Gibbs probabilities as `b → ∞`. -/
theorem tendsto_mixedGibbsMeasure_real_singleton_atTop {N : ℕ} (H : (Fin N → Bool) → ℝ)
    (σ : Fin N → Bool) :
    Tendsto (fun b : ℝ ↦ (mixedGibbsMeasure (ENNReal.ofReal b) H).real {σ}) atTop
      (𝓝 ((mixedGibbsMeasure ⊤ H).real {σ})) := by
  obtain ⟨σ₀, hσ₀⟩ := groundStates_nonempty H
  set M : ℝ := H σ₀
  have hle : ∀ τ, H τ ≤ M := fun τ ↦ (mem_groundStates_iff.mp hσ₀) τ
  have hmem_iff : ∀ τ, τ ∈ groundStates H ↔ H τ = M := fun τ ↦
    ⟨fun hτ ↦ eq_of_mem_groundStates hτ hσ₀,
      fun heq ↦ mem_groundStates_iff.mpr fun σ' ↦ heq ▸ hle σ'⟩
  let w : ℝ → (Fin N → Bool) → ℝ := fun b τ ↦ Real.exp (b * (H τ - M))
  have hw_lim : ∀ τ, Tendsto (fun b : ℝ ↦ w b τ) atTop
      (𝓝 (if τ ∈ groundStates H then (1 : ℝ) else 0)) := by
    intro τ; by_cases hτ : τ ∈ groundStates H
    · have heq : H τ - M = 0 := sub_eq_zero.mpr ((hmem_iff τ).mp hτ)
      simp only [hτ, ↓reduceIte, w, heq, mul_zero, Real.exp_zero]; exact tendsto_const_nhds
    · have hlt : H τ - M < 0 := sub_lt_zero.mpr (lt_of_le_of_ne (hle τ) (mt (hmem_iff τ).mpr hτ))
      simp only [hτ, ↓reduceIte, w]
      exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)
  have hden_lim : Tendsto (fun b : ℝ ↦ ∑ τ : Fin N → Bool, w b τ) atTop
      (𝓝 ((groundStates H).card : ℝ)) := by
    have hcard : (∑ τ : Fin N → Bool, if τ ∈ groundStates H then (1 : ℝ) else 0) =
        ((groundStates H).card : ℝ) := by
      convert sum_indicator_groundStates H using 2 with τ; simp [Set.indicator_apply]
    rw [← hcard]; exact tendsto_finsetSum Finset.univ fun τ _ ↦ hw_lim τ
  have hratio : Tendsto (fun b : ℝ ↦ w b σ / ∑ τ : Fin N → Bool, w b τ) atTop
      (𝓝 ((mixedGibbsMeasure ⊤ H).real {σ})) := by
    rw [mixedGibbsMeasure_real_singleton_top]
    have hcard_ne : ((groundStates H).card : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (groundStates_card_pos H)).ne'
    have hdiv : Tendsto (fun b : ℝ ↦ w b σ / ∑ τ : Fin N → Bool, w b τ) atTop
        (𝓝 ((if σ ∈ groundStates H then (1 : ℝ) else 0) / ((groundStates H).card : ℝ))) :=
      (hw_lim σ).div hden_lim hcard_ne
    by_cases hσ : σ ∈ groundStates H <;> simpa [hσ] using hdiv
  refine hratio.congr' (eventually_atTop.mpr ⟨0, fun b hb ↦ ?_⟩)
  dsimp only; rw [mixedGibbsMeasure_real_singleton_ofReal hb]
  simp only [w, mixedBoltzmannWeight_def, mixedPartition_def]
  have hpos : (0 : ℝ) < Real.exp (b * M) := Real.exp_pos _
  have hnum : Real.exp (b * (H σ - M)) = Real.exp (b * H σ) / Real.exp (b * M) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hden : (∑ τ : Fin N → Bool, Real.exp (b * (H τ - M))) =
      (∑ τ : Fin N → Bool, Real.exp (b * H τ)) / Real.exp (b * M) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [← Real.exp_sub]; congr 1; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hpos.ne']

/-- Zero-temperature limit of expectations of any spin observable under `mixedGibbsMeasure` as
`b → ∞`. -/
theorem tendsto_integral_mixedGibbsMeasure_atTop {N : ℕ} (H : (Fin N → Bool) → ℝ)
    (f : (Fin N → Bool) → ℝ) :
    Tendsto (fun b : ℝ ↦ ∫ σ, f σ ∂mixedGibbsMeasure (ENNReal.ofReal b) H) atTop
      (𝓝 (∫ σ, f σ ∂mixedGibbsMeasure ⊤ H)) := by
  simp_rw [integral_mixedGibbsMeasure]
  exact tendsto_finsetSum Finset.univ fun σ _ ↦
    (tendsto_mixedGibbsMeasure_real_singleton_atTop H σ).mul_const (f σ)

end MixedGibbsMeasure

section OverlapAndTwoSpinCorr

/-- Normalized site overlap `R(σ, τ) = N⁻¹ ∑ i, σ_i τ_i` between Boolean spin configurations. -/
noncomputable def spinOverlap {N : ℕ} (σ τ : Fin N → Bool) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)
lemma spinOverlap_def {N : ℕ} (σ τ : Fin N → Bool) :
    spinOverlap σ τ = (N : ℝ)⁻¹ * ∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i) := rfl

/-- Symmetry of `spinOverlap`. -/
theorem spinOverlap_comm {N : ℕ} (σ τ : Fin N → Bool) : spinOverlap σ τ = spinOverlap τ σ := by
  simp only [spinOverlap_def]; exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)

/-- Every site overlap satisfies `|R(σ, τ)| ≤ 1`. -/
theorem abs_spinOverlap_le_one {N : ℕ} (σ τ : Fin N → Bool) : |spinOverlap σ τ| ≤ 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp [spinOverlap_def]
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [spinOverlap_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ i : Fin N, isingSpin (σ i) * isingSpin (τ i)|
        ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |isingSpin (σ i) * isingSpin (τ i)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp [abs_mul, abs_isingSpin]
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

/-- Every squared site overlap satisfies `R(σ, τ) ^ 2 ≤ 1`. -/
theorem spinOverlap_sq_le_one {N : ℕ} (σ τ : Fin N → Bool) : spinOverlap σ τ ^ 2 ≤ 1 := by
  simpa [sq_le_one_iff_abs_le_one] using abs_spinOverlap_le_one σ τ

/-- Double-sum expansion of the squared site overlap `R(σ, τ) ^ 2`. -/
theorem spinOverlap_sq_eq_sum_pair {N : ℕ} (σ τ : Fin N → Bool) :
    spinOverlap σ τ ^ 2 =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        (isingSpin (σ i) * isingSpin (σ j)) * (isingSpin (τ i) * isingSpin (τ j)) := by
  rw [spinOverlap_def, mul_pow, inv_pow, pow_two (∑ i : Fin N, _), Finset.sum_mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Gauge invariance of `spinOverlap` under simultaneous `hadamardSpin a`. -/
theorem spinOverlap_hadamardSpin {N : ℕ} (a σ τ : Fin N → Bool) :
    spinOverlap (hadamardSpin a σ) (hadamardSpin a τ) = spinOverlap σ τ := by
  simp only [spinOverlap_def, isingSpin_hadamardSpin]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (isingSpin (a i) * isingSpin (σ i)) * (isingSpin (a i) * isingSpin (τ i))
      = isingSpin (a i) ^ 2 * (isingSpin (σ i) * isingSpin (τ i)) := by ring
    _ = isingSpin (σ i) * isingSpin (τ i) := by rw [isingSpin_sq, one_mul]

/-- Two-spin Gibbs correlation `⟨σ_i σ_j⟩_{β, H}` under `mixedGibbsMeasure β H`. -/
noncomputable def twoSpinCorr {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) (i j : Fin N) : ℝ :=
  ∫ σ, isingSpin (σ i) * isingSpin (σ j) ∂(mixedGibbsMeasure β H)
lemma twoSpinCorr_def {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) (i j : Fin N) :
    twoSpinCorr β H i j = ∫ σ, isingSpin (σ i) * isingSpin (σ j) ∂(mixedGibbsMeasure β H) := rfl

/-- Symmetry of `twoSpinCorr` in the site indices `i, j`. -/
theorem twoSpinCorr_comm {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) (i j : Fin N) :
    twoSpinCorr β H i j = twoSpinCorr β H j i := by
  simp only [twoSpinCorr_def]; congr 1 with σ; ring

@[simp] theorem twoSpinCorr_self {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) (i : Fin N) :
    twoSpinCorr β H i i = 1 := by
  simp only [twoSpinCorr_def]
  have hsq : (fun σ : Fin N → Bool ↦ isingSpin (σ i) * isingSpin (σ i)) = fun _ ↦ 1 :=
    funext fun σ ↦ by rw [← sq, isingSpin_sq]
  rw [hsq, integral_const, probReal_univ, one_smul]

/-- Every two-spin correlation satisfies `|twoSpinCorr β H i j| ≤ 1`. -/
theorem abs_twoSpinCorr_le_one {N : ℕ} (β : ℝ≥0∞) (H : (Fin N → Bool) → ℝ) (i j : Fin N) :
    |twoSpinCorr β H i j| ≤ 1 := by
  rw [twoSpinCorr_def]
  calc |∫ σ, isingSpin (σ i) * isingSpin (σ j) ∂(mixedGibbsMeasure β H)|
      ≤ ∫ σ, |isingSpin (σ i) * isingSpin (σ j)| ∂(mixedGibbsMeasure β H) :=
        abs_integral_le_integral_abs
    _ = ∫ _, (1 : ℝ) ∂(mixedGibbsMeasure β H) := by
        congr 1 with σ; rw [abs_mul, abs_isingSpin, abs_isingSpin, mul_one]
    _ = 1 := by simp

private lemma measurable_mixedGibbsMeasure_real_singleton {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (σ : Fin N → Bool) :
    Measurable (fun J : E → ℝ ↦ (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).real {σ}) := by
  have hH : ∀ τ, Measurable (fun J : E → ℝ ↦ mixedSpinHamiltonian E ρ J τ) :=
    fun τ ↦ measurable_mixedSpinHamiltonian E hρ τ
  simp_rw [mixedGibbsMeasure_real_singleton]
  by_cases hβ : β = ⊤
  · simp only [hβ, ↓reduceIte]
    have hset : ∀ τ : Fin N → Bool,
        MeasurableSet {J : E → ℝ | τ ∈ groundStates (mixedSpinHamiltonian E ρ J)} := by
      intro τ
      have heq : {J : E → ℝ | τ ∈ groundStates (mixedSpinHamiltonian E ρ J)} =
          ⋂ σ' : Fin N → Bool,
            {J : E → ℝ | mixedSpinHamiltonian E ρ J σ' ≤ mixedSpinHamiltonian E ρ J τ} := by
        ext J; simp [mem_groundStates_iff]
      rw [heq]
      exact MeasurableSet.iInter fun σ' ↦ measurableSet_le (hH σ') (hH τ)
    have hind : ∀ τ : Fin N → Bool, Measurable (fun J : E → ℝ ↦
        if τ ∈ groundStates (mixedSpinHamiltonian E ρ J) then (1 : ℝ) else 0) := fun τ ↦
      Measurable.ite (hset τ) measurable_const measurable_const
    have hcard : Measurable (fun J : E → ℝ ↦
        ((groundStates (mixedSpinHamiltonian E ρ J)).card : ℝ)) := by
      have hsum_eq : ∀ H : (Fin N → Bool) → ℝ,
          (∑ τ : Fin N → Bool, if τ ∈ groundStates H then (1 : ℝ) else 0) =
            ((groundStates H).card : ℝ) := fun H ↦ by
        convert sum_indicator_groundStates H using 2 with τ
        simp [Set.indicator_apply]
      simp_rw [← hsum_eq]
      exact Finset.measurable_sum Finset.univ fun τ _ ↦ hind τ
    exact Measurable.ite (hset σ) (measurable_const.div hcard) measurable_const
  · simp only [hβ, ↓reduceIte, mixedBoltzmannWeight_def, mixedPartition_def]
    have hw : ∀ τ, Measurable (fun J : E → ℝ ↦
        Real.exp (β.toReal * mixedSpinHamiltonian E ρ J τ)) := fun τ ↦
      Real.measurable_exp.comp (measurable_const.mul (hH τ))
    exact (hw σ).div (Finset.measurable_sum Finset.univ fun τ _ ↦ hw τ)

/-- Measurability of `J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j` for all
`β ∈ [0, ∞]` when every `ρ p` is measurable. -/
theorem measurable_twoSpinCorr {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (i j : Fin N) :
    Measurable (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) := by
  simp_rw [twoSpinCorr_def, integral_mixedGibbsMeasure]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    (measurable_mixedGibbsMeasure_real_singleton E hρ β σ).mul measurable_const

/-- Square-integrability of `twoSpinCorr` under any finite measure on `E → ℝ`. -/
theorem memLp_two_twoSpinCorr_of_isFiniteMeasure {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (i j : Fin N)
    (μ : Measure (E → ℝ)) [IsFiniteMeasure μ] :
    MemLp (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) 2 μ :=
  MemLp.of_bound (measurable_twoSpinCorr E hρ β i j).aestronglyMeasurable 1
    (ae_of_all _ fun J ↦ by
      rw [Real.norm_eq_abs]; exact abs_twoSpinCorr_le_one β (mixedSpinHamiltonian E ρ J) i j)

/-- Product expectation of the squared site overlap under two Gibbs measures factors as the
normalized double sum of two-spin correlations. -/
theorem integral_spinOverlap_sq_eq_sum_twoSpinCorr {N : ℕ} (β₁ β₂ : ℝ≥0∞)
    (H₁ H₂ : (Fin N → Bool) → ℝ) :
    ∫ p : (Fin N → Bool) × (Fin N → Bool), spinOverlap p.1 p.2 ^ 2
        ∂((mixedGibbsMeasure β₁ H₁).prod (mixedGibbsMeasure β₂ H₂)) =
      ((N : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j := by
  simp_rw [spinOverlap_sq_eq_sum_pair]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  exact Finset.sum_congr rfl fun j _ ↦ integral_prod_mul (μ := mixedGibbsMeasure β₁ H₁)
    (ν := mixedGibbsMeasure β₂ H₂) (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))
    (fun τ ↦ isingSpin (τ i) * isingSpin (τ j))

/-- Zero-temperature limit of `twoSpinCorr` as `b → ∞`. -/
theorem tendsto_twoSpinCorr_atTop {N : ℕ} (H : (Fin N → Bool) → ℝ) (i j : Fin N) :
    Tendsto (fun b : ℝ ↦ twoSpinCorr (ENNReal.ofReal b) H i j) atTop
      (𝓝 (twoSpinCorr ⊤ H i j)) :=
  tendsto_integral_mixedGibbsMeasure_atTop H (fun σ ↦ isingSpin (σ i) * isingSpin (σ j))

end OverlapAndTwoSpinCorr

section DisorderAndPerturbations

/-- Product of independent standard normal distributions `N(0, 1)` on `ι → ℝ`. -/
noncomputable def gaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)
lemma gaussianPi_def (ι : Type*) [Fintype ι] :
    gaussianPi ι = Measure.pi (fun _ ↦ gaussianReal 0 1) := rfl
/-- `gaussianPi ι` is a probability measure. -/
instance instIsProbabilityMeasureGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussianPi ι) := by rw [gaussianPi_def]; infer_instance

/-- Square-integrability of `J ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j` under
`gaussianPi E`. -/
theorem memLp_two_twoSpinCorr {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ}
    (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (i j : Fin N) :
    MemLp (fun J : E → ℝ ↦ twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j) 2 (gaussianPi E) :=
  memLp_two_twoSpinCorr_of_isFiniteMeasure E hρ β i j (gaussianPi E)

/-- Continuous Gaussian disorder interpolation `J_e(t) = e^{-t} J_e + √(1 - e^{-2t}) J'_e`. -/
noncomputable def contPerturb {ι : Type*} (t : ℝ) (J J' : ι → ℝ) (e : ι) : ℝ :=
  Real.exp (-t) * J e + Real.sqrt (1 - Real.exp (-2 * t)) * J' e
lemma contPerturb_def {ι : Type*} (t : ℝ) (J J' : ι → ℝ) (e : ι) :
    contPerturb t J J' e = Real.exp (-t) * J e + Real.sqrt (1 - Real.exp (-2 * t)) * J' e := rfl
@[simp, grind =] theorem contPerturb_zero {ι : Type*} (J J' : ι → ℝ) :
    contPerturb 0 J J' = J := by ext e; simp [contPerturb_def]
/-- Measurability of `(J, J') ↦ contPerturb t J J'`. -/
theorem measurable_contPerturb {ι : Type*} (t : ℝ) :
    Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ contPerturb t p.1 p.2) := by
  refine Measurable.of_eval fun e ↦ ?_; simp_rw [contPerturb_def]
  exact (measurable_const.mul ((measurable_pi_apply e).comp measurable_fst)).add
    (measurable_const.mul ((measurable_pi_apply e).comp measurable_snd))

/-- Discrete Bernoulli resampling perturbation `J_e(t) = B_e J_e + (1 - B_e) J'_e`. -/
def discPerturb {ι : Type*} (B : ι → Bool) (J J' : ι → ℝ) (e : ι) : ℝ :=
  if B e then J e else J' e
lemma discPerturb_def {ι : Type*} (B : ι → Bool) (J J' : ι → ℝ) (e : ι) :
    discPerturb B J J' e = if B e then J e else J' e := rfl
@[simp, grind =] theorem discPerturb_true {ι : Type*} (J J' : ι → ℝ) :
    discPerturb (fun _ : ι ↦ true) J J' = J := by ext e; simp [discPerturb_def]
@[simp, grind =] theorem discPerturb_false {ι : Type*} (J J' : ι → ℝ) :
    discPerturb (fun _ : ι ↦ false) J J' = J' := by ext e; simp [discPerturb_def]
/-- Measurability of `(B, J, J') ↦ discPerturb B J J'`. -/
theorem measurable_discPerturb {ι : Type*} :
    Measurable (fun p : (ι → Bool) × (ι → ℝ) × (ι → ℝ) ↦ discPerturb p.1 p.2.1 p.2.2) := by
  refine Measurable.of_eval fun e ↦ ?_; simp_rw [discPerturb_def]
  refine Measurable.ite ?_ ((measurable_pi_apply e).comp (measurable_fst.comp measurable_snd))
    ((measurable_pi_apply e).comp (measurable_snd.comp measurable_snd))
  exact (measurableSet_singleton true).preimage ((measurable_pi_apply e).comp measurable_fst)

/-- The retention probability `e^{-t} ∈ [0, 1]` as an element of `unitInterval` for `0 ≤ t`. -/
noncomputable def expNegUnitInterval (t : ℝ) (ht : 0 ≤ t) : unitInterval :=
  ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
lemma expNegUnitInterval_def (t : ℝ) (ht : 0 ≤ t) :
    expNegUnitInterval t ht =
      ⟨Real.exp (-t), (Real.exp_pos (-t)).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩ :=
  rfl
@[simp] theorem coe_expNegUnitInterval (t : ℝ) (ht : 0 ≤ t) :
    (expNegUnitInterval t ht : ℝ) = Real.exp (-t) := rfl
@[simp] theorem expNegUnitInterval_zero : expNegUnitInterval 0 le_rfl = 1 := by ext; simp

/-- Annealed squared overlap `E⟨R(σ, τ)^2⟩_t` under the continuous disorder perturbation. -/
noncomputable def contPerturbedOverlapSq {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : ℝ :=
  ∫ p : (E → ℝ) × (E → ℝ),
    (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
      ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ p.1)).prod
        (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)))))
    ∂((gaussianPi E).prod (gaussianPi E))
lemma contPerturbedOverlapSq_def {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) :
    contPerturbedOverlapSq E ρ β t =
      ∫ p : (E → ℝ) × (E → ℝ),
        (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
          ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ p.1)).prod
            (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)))))
        ∂((gaussianPi E).prod (gaussianPi E)) := rfl

/-- Annealed squared overlap `E⟨R(σ, τ)^2⟩_t` under the discrete disorder perturbation (clamped
to `t = 0` via `max t 0` when `t < 0`). -/
noncomputable def discPerturbedOverlapSq {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : ℝ :=
  ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
    (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
      ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ p.2.1)).prod
        (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)))))
    ∂((bernoulliHomMeasure E (expNegUnitInterval (max t 0) (le_max_right t 0))).prod
      ((gaussianPi E).prod (gaussianPi E)))
lemma discPerturbedOverlapSq_def {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) :
    discPerturbedOverlapSq E ρ β t =
      ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
        (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
          ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ p.2.1)).prod
            (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)))))
        ∂((bernoulliHomMeasure E (expNegUnitInterval (max t 0) (le_max_right t 0))).prod
          ((gaussianPi E).prod (gaussianPi E))) := rfl
/-- Evaluation of `discPerturbedOverlapSq` for `0 ≤ t` using `expNegUnitInterval t ht`. -/
theorem discPerturbedOverlapSq_of_nonneg {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    discPerturbedOverlapSq E ρ β t =
      ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
        (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
          ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ p.2.1)).prod
            (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)))))
        ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
          ((gaussianPi E).prod (gaussianPi E))) := by
  have heq : expNegUnitInterval (max t 0) (le_max_right t 0) = expNegUnitInterval t ht := by
    ext; simp [max_eq_left ht]
  rw [discPerturbedOverlapSq_def, heq]

/-- Unperturbed annealed squared overlap `E⟨R(σ¹, σ²)²⟩`. -/
noncomputable def unperturbedOverlapSq {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) : ℝ :=
  ∫ J : E → ℝ, (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
      ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).prod
        (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)))) ∂gaussianPi E
lemma unperturbedOverlapSq_def {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) :
    unperturbedOverlapSq E ρ β =
      ∫ J : E → ℝ, (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
          ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)).prod
            (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ J)))) ∂gaussianPi E := rfl

private lemma innerOverlapSq_le_one {N : ℕ} (β₁ β₂ : ℝ≥0∞) (H₁ H₂ : (Fin N → Bool) → ℝ) :
    ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
      ∂((mixedGibbsMeasure β₁ H₁).prod (mixedGibbsMeasure β₂ H₂)) ≤ 1 := by
  rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    have hsum_le :
        ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j ≤ (N : ℝ) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            calc twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j
                ≤ |twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j| := le_abs_self _
              _ = |twoSpinCorr β₁ H₁ i j| * |twoSpinCorr β₂ H₂ i j| := abs_mul _ _
              _ ≤ 1 * 1 := mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _)
                  (abs_twoSpinCorr_le_one _ _ _ _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (N : ℝ) ^ 2 := by simp [sq]
    calc ((N : ℝ) ^ 2)⁻¹ *
          ∑ i : Fin N, ∑ j : Fin N, twoSpinCorr β₁ H₁ i j * twoSpinCorr β₂ H₂ i j
        ≤ ((N : ℝ) ^ 2)⁻¹ * (N : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hNpos.le)
      _ = 1 := inv_mul_cancel₀ hNpos.ne'

private lemma integral_le_one_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ 1 := by
  by_cases hint : Integrable f μ
  · exact (integral_mono hint (integrable_const 1) hf1).trans (by simp)
  · rw [integral_undef hint]; exact zero_le_one

private lemma measurable_innerOverlapSq_map {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (β : ℝ≥0∞) {f₁ f₂ : Ω → E → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x : Ω ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (f₁ x))).prod
          (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (f₂ x))))) := by
  simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  exact ((measurable_twoSpinCorr E hρ β i j).comp hf₁).mul
    ((measurable_twoSpinCorr E hρ β i j).comp hf₂)

private lemma integrable_innerOverlapSq_map {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (β : ℝ≥0∞) (μ : Measure Ω) [IsFiniteMeasure μ]
    {f₁ f₂ : Ω → E → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Integrable (fun x : Ω ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (f₁ x))).prod
          (mixedGibbsMeasure β (mixedSpinHamiltonian E ρ (f₂ x))))) μ :=
  Integrable.of_bound (measurable_innerOverlapSq_map E hρ β hf₁ hf₂).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact innerOverlapSq_le_one _ _ _ _)

private lemma integrable_twoSpinCorr_prod_of_isFinite {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (β : ℝ≥0∞) (i j : Fin N) (μ : Measure Ω) [IsFiniteMeasure μ]
    {f₁ f₂ : Ω → E → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Integrable (fun x : Ω ↦
      twoSpinCorr β (mixedSpinHamiltonian E ρ (f₁ x)) i j *
        twoSpinCorr β (mixedSpinHamiltonian E ρ (f₂ x)) i j) μ := by
  refine Integrable.of_bound
    ((((measurable_twoSpinCorr E hρ β i j).comp hf₁).mul
      ((measurable_twoSpinCorr E hρ β i j).comp hf₂)).aestronglyMeasurable) 1
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |twoSpinCorr β (mixedSpinHamiltonian E ρ (f₁ x)) i j| *
        |twoSpinCorr β (mixedSpinHamiltonian E ρ (f₂ x)) i j|
      ≤ 1 * 1 := mul_le_mul (abs_twoSpinCorr_le_one _ _ _ _)
        (abs_twoSpinCorr_le_one _ _ _ _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Double-sum correlation formula for `contPerturbedOverlapSq`. -/
theorem contPerturbedOverlapSq_eq_sum_twoSpinCorr {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) (t : ℝ) :
    contPerturbedOverlapSq E ρ β t =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ∫ p : (E → ℝ) × (E → ℝ),
          twoSpinCorr β (mixedSpinHamiltonian E ρ p.1) i j *
            twoSpinCorr β (mixedSpinHamiltonian E ρ (contPerturb t p.1 p.2)) i j
          ∂((gaussianPi E).prod (gaussianPi E)) := by
  rw [contPerturbedOverlapSq_def]; simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ measurable_fst
        (measurable_contPerturb t))
  · exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ measurable_fst
        (measurable_contPerturb t)

/-- Double-sum correlation formula for `discPerturbedOverlapSq` when `0 ≤ t`. -/
theorem discPerturbedOverlapSq_eq_sum_twoSpinCorr {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    discPerturbedOverlapSq E ρ β t =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ∫ p : (E → Bool) × (E → ℝ) × (E → ℝ),
          twoSpinCorr β (mixedSpinHamiltonian E ρ p.2.1) i j *
            twoSpinCorr β (mixedSpinHamiltonian E ρ (discPerturb p.1 p.2.1 p.2.2)) i j
          ∂((bernoulliHomMeasure E (expNegUnitInterval t ht)).prod
            ((gaussianPi E).prod (gaussianPi E))) := by
  rw [discPerturbedOverlapSq_of_nonneg E ρ β ht]
  simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  have hf₁ : Measurable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ hf₁ measurable_discPerturb)
  · exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ hf₁ measurable_discPerturb

/-- Double-sum correlation formula for `unperturbedOverlapSq`. -/
theorem unperturbedOverlapSq_eq_sum_twoSpinCorr {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) :
    unperturbedOverlapSq E ρ β =
      ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N,
        ∫ J : E → ℝ, twoSpinCorr β (mixedSpinHamiltonian E ρ J) i j ^ 2 ∂gaussianPi E := by
  rw [unperturbedOverlapSq_def]; simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  have hid : Measurable (fun J : E → ℝ ↦ J) := measurable_id
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ hid hid]
    exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [sq]
  · exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_twoSpinCorr_prod_of_isFinite E hρ β i j _ hid hid

/-- At `t = 0`, `contPerturbedOverlapSq E ρ β 0` equals `unperturbedOverlapSq E ρ β`. -/
theorem contPerturbedOverlapSq_zero {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) :
    contPerturbedOverlapSq E ρ β 0 = unperturbedOverlapSq E ρ β := by
  rw [contPerturbedOverlapSq_def, unperturbedOverlapSq_def]; simp_rw [contPerturb_zero]
  rw [integral_prod _ (integrable_innerOverlapSq_map E hρ β _ measurable_fst measurable_fst)]
  simp

/-- At `t = 0`, `discPerturbedOverlapSq E ρ β 0` equals `unperturbedOverlapSq E ρ β`. -/
theorem discPerturbedOverlapSq_zero {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (β : ℝ≥0∞) :
    discPerturbedOverlapSq E ρ β 0 = unperturbedOverlapSq E ρ β := by
  rw [discPerturbedOverlapSq_of_nonneg E ρ β le_rfl, expNegUnitInterval_zero,
    bernoulliHomMeasure_one, unperturbedOverlapSq_def]
  have hf₁ : Measurable (fun p : (E → Bool) × (E → ℝ) × (E → ℝ) ↦ p.2.1) :=
    measurable_fst.comp measurable_snd
  rw [integral_prod _ (integrable_innerOverlapSq_map E hρ β _ hf₁ measurable_discPerturb),
    integral_dirac]
  simp only [discPerturb_true]
  rw [integral_prod _ (integrable_innerOverlapSq_map E hρ β _ measurable_fst measurable_fst)]
  simp

private lemma tendsto_innerOverlapSq_atTop {N : ℕ} (H₁ H₂ : (Fin N → Bool) → ℝ) :
    Tendsto (fun b : ℝ ↦
      ∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) H₁).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) H₂))) atTop
      (𝓝 (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure ⊤ H₁).prod (mixedGibbsMeasure ⊤ H₂)))) := by
  simp_rw [integral_spinOverlap_sq_eq_sum_twoSpinCorr]
  exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_finsetSum Finset.univ fun j _ ↦
      (tendsto_twoSpinCorr_atTop H₁ i j).mul (tendsto_twoSpinCorr_atTop H₂ i j))

private lemma tendsto_outerOverlapSq_atTop {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (E : Finset (Finset (Fin N))) {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p))
    (μ : Measure Ω) [IsFiniteMeasure μ] {f₁ f₂ : Ω → E → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Tendsto (fun b : ℝ ↦ ∫ x : Ω,
      (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
        ∂((mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ (f₁ x))).prod
          (mixedGibbsMeasure (ENNReal.ofReal b) (mixedSpinHamiltonian E ρ (f₂ x))))) ∂μ)
      atTop
      (𝓝 (∫ x : Ω,
        (∫ q : (Fin N → Bool) × (Fin N → Bool), spinOverlap q.1 q.2 ^ 2
          ∂((mixedGibbsMeasure ⊤ (mixedSpinHamiltonian E ρ (f₁ x))).prod
            (mixedGibbsMeasure ⊤ (mixedSpinHamiltonian E ρ (f₂ x))))) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun b ↦
      (measurable_innerOverlapSq_map E hρ (ENNReal.ofReal b) hf₁ hf₂).aestronglyMeasurable)
    (Eventually.of_forall fun b ↦ ae_of_all _ fun x ↦ ?_)
    (integrable_const 1) (ae_of_all _ fun x ↦ tendsto_innerOverlapSq_atTop _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact innerOverlapSq_le_one _ _ _ _

/-- Zero-temperature limit of `contPerturbedOverlapSq` as `b → ∞`. -/
theorem tendsto_contPerturbedOverlapSq_atTop {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (t : ℝ) :
    Tendsto (fun b : ℝ ↦ contPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) atTop
      (𝓝 (contPerturbedOverlapSq E ρ ⊤ t)) := by
  simp_rw [contPerturbedOverlapSq_def]
  exact tendsto_outerOverlapSq_atTop E hρ _ measurable_fst (measurable_contPerturb t)

/-- Zero-temperature limit of `discPerturbedOverlapSq` as `b → ∞`. -/
theorem tendsto_discPerturbedOverlapSq_atTop {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) (t : ℝ) :
    Tendsto (fun b : ℝ ↦ discPerturbedOverlapSq E ρ (ENNReal.ofReal b) t) atTop
      (𝓝 (discPerturbedOverlapSq E ρ ⊤ t)) := by
  simp_rw [discPerturbedOverlapSq_def]
  exact tendsto_outerOverlapSq_atTop E hρ _ (measurable_fst.comp measurable_snd)
    measurable_discPerturb

/-- Zero-temperature limit of `unperturbedOverlapSq` as `b → ∞`. -/
theorem tendsto_unperturbedOverlapSq_atTop {N : ℕ} (E : Finset (Finset (Fin N)))
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ p, Measurable (ρ p)) :
    Tendsto (fun b : ℝ ↦ unperturbedOverlapSq E ρ (ENNReal.ofReal b)) atTop
      (𝓝 (unperturbedOverlapSq E ρ ⊤)) := by
  simp_rw [unperturbedOverlapSq_def]
  exact tendsto_outerOverlapSq_atTop E hρ _ measurable_id measurable_id

/-- Nonnegativity of `contPerturbedOverlapSq`. -/
theorem contPerturbedOverlapSq_nonneg {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : 0 ≤ contPerturbedOverlapSq E ρ β t :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `contPerturbedOverlapSq E ρ β t ≤ 1`. -/
theorem contPerturbedOverlapSq_le_one {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : contPerturbedOverlapSq E ρ β t ≤ 1 :=
  integral_le_one_of_le_one _ (fun _ ↦ innerOverlapSq_le_one _ _ _ _)

/-- Nonnegativity of `discPerturbedOverlapSq`. -/
theorem discPerturbedOverlapSq_nonneg {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : 0 ≤ discPerturbedOverlapSq E ρ β t :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Upper bound `discPerturbedOverlapSq E ρ β t ≤ 1`. -/
theorem discPerturbedOverlapSq_le_one {N : ℕ} (E : Finset (Finset (Fin N)))
    (ρ : ℕ → ℝ → ℝ) (β : ℝ≥0∞) (t : ℝ) : discPerturbedOverlapSq E ρ β t ≤ 1 :=
  integral_le_one_of_le_one _ (fun _ ↦ innerOverlapSq_le_one _ _ _ _)

end DisorderAndPerturbations

section NonVacuityWitnesses

private def finTwoSingleEdge : Finset (Finset (Fin 2)) := {({0, 1} : Finset (Fin 2))}

private lemma finTwoSingleEdge_card_ge_two : ∀ e ∈ finTwoSingleEdge, 2 ≤ e.card := by
  intro e he; rw [finTwoSingleEdge, Finset.mem_singleton] at he; subst he; decide

private lemma toHypergraph_finTwoSingleEdge_isAcyclic :
    (toHypergraph finTwoSingleEdge).IsAcyclic := by
  rw [Hypergraph.isAcyclic_def]
  intro u w hw
  cases w with
  | nil _ => simp at hw
  | @cons _ v _ e₁ he₁ hu₁ hv₁ huv₁ r =>
    cases r with
    | nil _ => simp at hw
    | @cons _ w₂ _ e₂ he₂ hv₂ hw₂ _ q =>
      have hed := hw.2.2
      simp only [Hypergraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hed
      rw [mem_toHypergraph_edgeSet_iff] at he₁ he₂
      obtain ⟨f₁, hf₁, rfl⟩ := he₁; obtain ⟨f₂, hf₂, rfl⟩ := he₂
      rw [finTwoSingleEdge, Finset.mem_singleton] at hf₁ hf₂
      subst hf₁ hf₂; exact hed.1 (Or.inl rfl)

private lemma toHypergraph_finTwoSingleEdge_isConnected :
    (toHypergraph finTwoSingleEdge).IsConnected := by
  rw [Hypergraph.isConnected_def]
  refine ⟨⟨0, Set.mem_univ 0⟩, fun u _ v _ ↦ ?_⟩
  have he : (({0, 1} : Finset (Fin 2)) : Set (Fin 2)) ∈
      E(toHypergraph finTwoSingleEdge) :=
    coe_mem_toHypergraph_edgeSet_iff.mpr (Finset.mem_singleton_self _)
  exact Hypergraph.VertReachable.of_mem_edgeSet he
    (by fin_cases u <;> simp) (by fin_cases v <;> simp)

private lemma finTwo_hamiltonian_eval (σ : Fin 2 → Bool) :
    mixedSpinHamiltonian finTwoSingleEdge (fun _ x ↦ x) (fun _ ↦ 1) σ =
      isingSpin (σ 0) * isingSpin (σ 1) := by
  rw [mixedSpinHamiltonian_def]
  have huniv : (Finset.univ : Finset finTwoSingleEdge) =
      {⟨{0, 1}, Finset.mem_singleton_self _⟩} := by
    ext ⟨e, he⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp he)
  rw [huniv, Finset.sum_singleton]
  simp [isingSpinProd_def, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma finTwo_groundStates :
    groundStates (mixedSpinHamiltonian finTwoSingleEdge (fun _ x ↦ x) (fun _ ↦ 1)) =
      {fun _ ↦ true, fun _ ↦ false} := by
  ext σ
  rw [mem_groundStates_iff, Finset.mem_insert, Finset.mem_singleton]
  simp_rw [finTwo_hamiltonian_eval]
  constructor
  · intro hmax
    have htrue := hmax (fun _ ↦ true)
    simp only [isingSpin_true, mul_one] at htrue
    cases h0 : σ 0 <;> cases h1 : σ 1
    · right; ext i; fin_cases i <;> simp [h0, h1]
    · simp [h0, h1] at htrue; norm_num at htrue
    · simp [h0, h1] at htrue; norm_num at htrue
    · left; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl) σ' <;> cases σ' 0 <;> cases σ' 1 <;> norm_num

private lemma finTwo_sum_eval (f : (Fin 2 → Bool) → ℝ) :
    ∑ σ : Fin 2 → Bool, f σ =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun σ ↦ (σ 0, σ 1), invFun := fun p ↦ ![p.1, p.2],
      left_inv := fun σ ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp e.symm]; simp [e, Fintype.sum_prod_type]; ring

/-- Concrete `Fin 2` non-vacuity witness showing that the standing hypergraph, ball-growth, odd
measurable disorder function, hypertree, ground-state, and temperature-sensitive two-spin
correlation hypotheses are jointly inhabited by a nontrivial ferromagnetic edge model. -/
theorem exists_nontrivial_mixedSpinGlass_witness :
    ∃ (E : Finset (Finset (Fin 2))) (ρ : ℕ → ℝ → ℝ) (J : E → ℝ),
      E.Nonempty ∧ (∀ e ∈ E, 2 ≤ e.card) ∧ (toHypergraph E).IsHypertree ∧
      HasPolyBallGrowth 2 (toHypergraph E) 2 1 ∧
      HasExpBallGrowth 2 (toHypergraph E) 2 2 ∧
      (∀ p, Function.Odd (ρ p)) ∧ (∀ p, Measurable (ρ p)) ∧
      (groundStates (mixedSpinHamiltonian E ρ J)).card = 2 ∧
      twoSpinCorr ⊤ (mixedSpinHamiltonian E ρ J) 0 1 = 1 ∧
      twoSpinCorr 0 (mixedSpinHamiltonian E ρ J) 0 1 = 0 := by
  let E := finTwoSingleEdge
  let ρ : ℕ → ℝ → ℝ := fun _ x ↦ x
  let J : E → ℝ := fun _ ↦ 1
  let H := toHypergraph E
  have hne_tf : (fun _ : Fin 2 ↦ true) ≠ (fun _ : Fin 2 ↦ false) := fun h ↦ by
    have h0 := congrFun h 0; simp at h0
  refine ⟨E, ρ, J, ⟨{0, 1}, Finset.mem_singleton_self _⟩, finTwoSingleEdge_card_ge_two,
    ⟨toHypergraph_finTwoSingleEdge_isConnected,
      toHypergraph_hasNonemptyEdges finTwoSingleEdge_card_ge_two,
      toHypergraph_finTwoSingleEdge_isAcyclic⟩,
    ?_, ?_, fun _ x ↦ rfl, fun _ ↦ measurable_id, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, fun r hr i ↦ ?_⟩
    have hle : (ballSet H i r).ncard ≤ 2 := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (ballSet H i r)) Set.finite_univ
    have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [Real.rpow_one]
    have hleR : ((ballSet H i r).ncard : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  · refine ⟨by norm_num, by norm_num, fun r hr i ↦ ?_⟩
    have hle : (ballSet H i r).ncard ≤ 2 := by
      simpa using Set.ncard_le_ncard (Set.subset_univ (ballSet H i r)) Set.finite_univ
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
    have hleR : ((ballSet H i r).ncard : ℝ) ≤ 2 := by exact_mod_cast hle
    linarith
  · change (groundStates (mixedSpinHamiltonian finTwoSingleEdge (fun _ x ↦ x) (fun _ ↦ 1))).card =
      2
    rw [finTwo_groundStates, Finset.card_pair hne_tf]
  · change twoSpinCorr ⊤ (mixedSpinHamiltonian finTwoSingleEdge (fun _ x ↦ x) (fun _ ↦ 1)) 0 1 = 1
    rw [twoSpinCorr_def, integral_mixedGibbsMeasure, finTwo_sum_eval]
    simp_rw [mixedGibbsMeasure_real_singleton_top, finTwo_groundStates, Finset.card_pair hne_tf]
    have h0 : ![(true : Bool), false] ∉
        ({(fun _ : Fin 2 ↦ true), (fun _ : Fin 2 ↦ false)} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ Bool.false_ne_true (congrFun h 1),
        fun h ↦ Bool.false_ne_true (congrFun h 0).symm⟩
    have h1 : ![(false : Bool), true] ∉
        ({(fun _ : Fin 2 ↦ true), (fun _ : Fin 2 ↦ false)} : Finset (Fin 2 → Bool)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ Bool.false_ne_true (congrFun h 0),
        fun h ↦ Bool.false_ne_true (congrFun h 1).symm⟩
    have h2 : (fun _ : Fin 2 ↦ true) = ![true, true] := by ext i; fin_cases i <;> rfl
    have h3 : (fun _ : Fin 2 ↦ false) = ![false, false] := by ext i; fin_cases i <;> rfl
    simp [h0, h1, ← h2, ← h3]; norm_num
  · rw [twoSpinCorr_def, integral_mixedGibbsMeasure, finTwo_sum_eval]
    simp_rw [mixedGibbsMeasure_real_singleton_of_ne_top ENNReal.zero_ne_top, ENNReal.toReal_zero,
      mixedBoltzmannWeight_def, mixedPartition_def, mixedBoltzmannWeight_def, zero_mul,
      Real.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    simp

end NonVacuityWitnesses

end Papers.arxiv_2404_09409
