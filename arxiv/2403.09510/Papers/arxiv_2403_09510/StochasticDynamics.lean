module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zainab Alalawi, Paolo Bova, Theodor
   Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han,
   Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro, "Trust AI Regulation?
   Discerning users are vital to build trust and effective AI regulation", arXiv:2403.09510
   (v1), https://arxiv.org/abs/2403.09510. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite-Population Stochastic Dynamics and Multi-Population Replicator Dynamics

This module formalizes the evolutionary game-theoretic dynamics for finite and infinite
populations from Alalawi et al. (`arXiv:2403.09510v1`):

1. **Pairwise Fermi imitation probability** `fermiProb` and its positivity, upper bound,
   neutral-selection symmetry, and monotonicity across zero.
2. **Birth-death transition probabilities** `birthProb` and `deathProb` in a finite well-mixed
   population of size `Z`, together with their exponential ratio identity.
3. **Single-mutant fixation probability** `fixationProb`, its exponential-sum simplification,
   positivity, strict upper bound `1` for `2 ≤ Z`, and neutral-drift limit `1 / Z`.
4. **Monomorphic Markov chain transition matrix** `monomorphicTransitionMatrix` in the
   three-population small-mutation limit, together with unit row sums and nonnegativity.
5. **Multi-population replicator dynamics** `avgFitness` and `multiReplicatorVel`, simplex
   invariance, and the reduction to two-strategy frequency coordinates `twoStrategyProfile`.

All definitions and proofs are carried out under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_09510

/-! ### Pairwise Fermi Imitation Probability -/

/-- The pairwise Fermi social-learning imitation probability `[1 + exp (-β * df)]⁻¹`, where `β`
is the strength of selection and `df = f_B - f_A` is the payoff difference between the model
individual and the focal individual. -/
noncomputable def fermiProb (β df : ℝ) : ℝ :=
  (1 + Real.exp (-β * df))⁻¹

/-- Definitional unfolding of `fermiProb`. -/
theorem fermiProb_def (β df : ℝ) : fermiProb β df = (1 + Real.exp (-β * df))⁻¹ := by
  unfold fermiProb
  rfl

/-- The Fermi imitation probability is strictly positive for all selection strengths and
payoff differences. -/
theorem fermiProb_pos (β df : ℝ) : 0 < fermiProb β df := by
  rw [fermiProb_def]
  positivity

/-- The Fermi imitation probability is strictly less than `1`. -/
theorem fermiProb_lt_one (β df : ℝ) : fermiProb β df < 1 := by
  rw [fermiProb_def]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

/-- Under neutral selection (`β = 0`), the Fermi imitation probability equals `1 / 2`. -/
@[simp]
theorem fermiProb_zero_beta (df : ℝ) : fermiProb 0 df = 1 / 2 := by
  rw [fermiProb_def]
  norm_num

/-- When two individuals have equal fitness (`df = 0`), the Fermi imitation probability equals
`1 / 2`. -/
@[simp]
theorem fermiProb_zero_diff (β : ℝ) : fermiProb β 0 = 1 / 2 := by
  rw [fermiProb_def]
  norm_num

/-- Complimentary symmetry of the Fermi imitation probability under reversing the payoff
difference. -/
theorem fermiProb_add_neg (β df : ℝ) : fermiProb β df + fermiProb β (-df) = 1 := by
  rw [fermiProb_def, fermiProb_def]
  have hexp : Real.exp (-β * -df) = (Real.exp (-β * df))⁻¹ := by
    rw [show -β * -df = -(-β * df) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (-β * df) := Real.exp_pos _
  rw [hexp]
  field_simp
  ring

/-- The Fermi imitation probability exceeds `1 / 2` if and only if `β * df > 0`. -/
theorem fermiProb_gt_half_iff (β df : ℝ) : 1 / 2 < fermiProb β df ↔ 0 < β * df := by
  rw [fermiProb_def, one_div]
  have hpos : 0 < 1 + Real.exp (-β * df) := by positivity
  rw [inv_lt_inv₀ two_pos hpos]
  constructor
  · intro h
    have hexp : Real.exp (-β * df) < 1 := by linarith
    have hneg : -β * df < 0 := Real.exp_lt_one_iff.mp hexp
    linarith
  · intro h
    have hneg : -β * df < 0 := by linarith
    have hexp : Real.exp (-β * df) < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith

/-! ### Finite-Population Birth-Death Transition Probabilities -/

/-- The birth transition probability `T⁺(k)` that the number of agents using strategy A
increases from `k` to `k + 1` in a finite well-mixed population of size `Z`. -/
noncomputable def birthProb (Z k : ℕ) (β df : ℝ) : ℝ :=
  ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) * fermiProb β df

/-- Definitional unfolding of `birthProb`. -/
theorem birthProb_def (Z k : ℕ) (β df : ℝ) :
    birthProb Z k β df = ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) * fermiProb β df := by
  unfold birthProb
  rfl

/-- The death transition probability `T⁻(k)` that the number of agents using strategy A
decreases from `k` to `k - 1` in a finite well-mixed population of size `Z`. -/
noncomputable def deathProb (Z k : ℕ) (β df : ℝ) : ℝ :=
  ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) * fermiProb β (-df)

/-- Definitional unfolding of `deathProb`. -/
theorem deathProb_def (Z k : ℕ) (β df : ℝ) :
    deathProb Z k β df = ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) * fermiProb β (-df) := by
  unfold deathProb
  rfl

private lemma popFactor_pos {Z k : ℕ} (hk1 : 1 ≤ k) (hkZ : k < Z) :
    0 < ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (by omega)
  have hZk_pos : (0 : ℝ) < (Z : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkZ)
  positivity

/-- For any interior state `1 ≤ k < Z`, the birth probability `T⁺(k)` is strictly positive. -/
theorem birthProb_pos {Z k : ℕ} (hk1 : 1 ≤ k) (hkZ : k < Z) (β df : ℝ) :
    0 < birthProb Z k β df := by
  rw [birthProb_def]
  exact mul_pos (popFactor_pos hk1 hkZ) (fermiProb_pos β df)

/-- For any interior state `1 ≤ k < Z`, the death probability `T⁻(k)` is strictly positive. -/
theorem deathProb_pos {Z k : ℕ} (hk1 : 1 ≤ k) (hkZ : k < Z) (β df : ℝ) :
    0 < deathProb Z k β df := by
  rw [deathProb_def]
  exact mul_pos (popFactor_pos hk1 hkZ) (fermiProb_pos β (-df))

/-- At any interior state `1 ≤ k < Z`, the ratio `T⁻(k) / T⁺(k)` simplifies to
`exp (-β * df)`. -/
theorem deathProb_div_birthProb {Z k : ℕ} (hk1 : 1 ≤ k) (hkZ : k < Z) (β df : ℝ) :
    deathProb Z k β df / birthProb Z k β df = Real.exp (-β * df) := by
  rw [deathProb_def, birthProb_def]
  have hfac : ((Z - k : ℝ) / Z) * ((k : ℝ) / Z) ≠ 0 := (popFactor_pos hk1 hkZ).ne'
  rw [mul_div_mul_left _ _ hfac, fermiProb_def, fermiProb_def]
  have hexp : Real.exp (-β * -df) = (Real.exp (-β * df))⁻¹ := by
    rw [show -β * -df = -(-β * df) by ring, Real.exp_neg]
  have hpos : 0 < Real.exp (-β * df) := Real.exp_pos _
  rw [hexp]
  field_simp
  ring

/-- Under neutral selection (`β = 0`), the ratio `T⁻(k) / T⁺(k)` equals `1` at every interior
state `1 ≤ k < Z`. -/
theorem deathProb_div_birthProb_zero {Z k : ℕ} (hk1 : 1 ≤ k) (hkZ : k < Z) (df : ℝ) :
    deathProb Z k 0 df / birthProb Z k 0 df = 1 := by
  rw [deathProb_div_birthProb hk1 hkZ 0 df]
  simp

/-! ### Single-Mutant Fixation Probability -/

/-- The fixation probability `ρ_{B,A}` of a single mutant with strategy A in a population of
`Z - 1` residents playing strategy B. -/
noncomputable def fixationProb (Z : ℕ) (β : ℝ) (df : ℕ → ℝ) : ℝ :=
  (1 + ∑ i ∈ Finset.Icc 1 (Z - 1),
    ∏ j ∈ Finset.Icc 1 i, (deathProb Z j β (df j) / birthProb Z j β (df j)))⁻¹

/-- Definitional unfolding of `fixationProb`. -/
theorem fixationProb_def (Z : ℕ) (β : ℝ) (df : ℕ → ℝ) :
    fixationProb Z β df =
      (1 + ∑ i ∈ Finset.Icc 1 (Z - 1),
        ∏ j ∈ Finset.Icc 1 i, (deathProb Z j β (df j) / birthProb Z j β (df j)))⁻¹ := by
  unfold fixationProb
  rfl

/-- Exponential-sum representation of the fixation probability in terms of cumulative fitness
differences. -/
theorem fixationProb_eq_exp_sum {Z : ℕ} (hZ : 1 ≤ Z) (β : ℝ) (df : ℕ → ℝ) :
    fixationProb Z β df =
      (1 + ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j))⁻¹ := by
  rw [fixationProb_def]
  congr 2
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hprod :
      ∏ j ∈ Finset.Icc 1 i, (deathProb Z j β (df j) / birthProb Z j β (df j)) =
        ∏ j ∈ Finset.Icc 1 i, Real.exp (-β * df j) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    exact deathProb_div_birthProb hj.1 (by omega) β (df j)
  rw [hprod, ← Real.exp_sum, Finset.mul_sum]

/-- The fixation probability is strictly positive for any nonempty population (`1 ≤ Z`). -/
theorem fixationProb_pos {Z : ℕ} (hZ : 1 ≤ Z) (β : ℝ) (df : ℕ → ℝ) :
    0 < fixationProb Z β df := by
  rw [fixationProb_eq_exp_sum hZ β df]
  have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) :=
    Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
  positivity

/-- For any population of size `Z ≥ 2`, the fixation probability is strictly less than `1`. -/
theorem fixationProb_lt_one {Z : ℕ} (hZ : 2 ≤ Z) (β : ℝ) (df : ℕ → ℝ) :
    fixationProb Z β df < 1 := by
  rw [fixationProb_eq_exp_sum (by omega) β df]
  have hmem : 1 ∈ Finset.Icc 1 (Z - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hle :
      Real.exp (-β * ∑ j ∈ Finset.Icc 1 1, df j) ≤
        ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) :=
    Finset.single_le_sum (f := fun i ↦ Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j))
      (fun _ _ ↦ Real.exp_nonneg _) hmem
  have hsum_pos :
      0 < ∑ i ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * ∑ j ∈ Finset.Icc 1 i, df j) :=
    lt_of_lt_of_le (Real.exp_pos _) hle
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- Under neutral selection (`β = 0`), the fixation probability of a single mutant in a
population of size `Z ≥ 1` equals `1 / Z`. -/
theorem fixationProb_neutral {Z : ℕ} (hZ : 1 ≤ Z) (df : ℕ → ℝ) :
    fixationProb Z 0 df = 1 / (Z : ℝ) := by
  rw [fixationProb_eq_exp_sum hZ 0 df]
  simp only [neg_zero, zero_mul, Real.exp_zero, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hZ, Nat.cast_one, add_sub_cancel, one_div]

/-! ### Monomorphic Markov Chain Transition Matrix -/

/-- The transition matrix `Λ` of the reduced monomorphic Markov chain on `s` states in the
three-population small-mutation limit, where off-diagonal transitions `i → j` occur at rate
`ρ j i / 3`. -/
noncomputable def monomorphicTransitionMatrix {s : ℕ} (ρ : Fin s → Fin s → ℝ) :
    Matrix (Fin s) (Fin s) ℝ :=
  Matrix.of fun i j ↦ if j = i then 1 - ∑ k ∈ Finset.univ.erase i, ρ k i / 3 else ρ j i / 3

/-- Definitional unfolding of `monomorphicTransitionMatrix`. -/
theorem monomorphicTransitionMatrix_def {s : ℕ} (ρ : Fin s → Fin s → ℝ) :
    monomorphicTransitionMatrix ρ =
      Matrix.of fun i j ↦
        if j = i then 1 - ∑ k ∈ Finset.univ.erase i, ρ k i / 3 else ρ j i / 3 := by
  unfold monomorphicTransitionMatrix
  rfl

/-- Entrywise evaluation of `monomorphicTransitionMatrix`. -/
@[simp]
theorem monomorphicTransitionMatrix_apply {s : ℕ} (ρ : Fin s → Fin s → ℝ) (i j : Fin s) :
    monomorphicTransitionMatrix ρ i j =
      if j = i then 1 - ∑ k ∈ Finset.univ.erase i, ρ k i / 3 else ρ j i / 3 := by
  rw [monomorphicTransitionMatrix_def]
  rfl

/-- Off-diagonal entries `Λ i j` (`j ≠ i`) equal `ρ j i / 3`. -/
theorem monomorphicTransitionMatrix_of_ne {s : ℕ} (ρ : Fin s → Fin s → ℝ) {i j : Fin s}
    (hij : j ≠ i) : monomorphicTransitionMatrix ρ i j = ρ j i / 3 := by
  simp [hij]

/-- Diagonal entries `Λ i i` equal `1 - ∑ k ≠ i, ρ k i / 3`. -/
theorem monomorphicTransitionMatrix_diag {s : ℕ} (ρ : Fin s → Fin s → ℝ) (i : Fin s) :
    monomorphicTransitionMatrix ρ i i = 1 - ∑ k ∈ Finset.univ.erase i, ρ k i / 3 := by
  simp

/-- Each row of `monomorphicTransitionMatrix` sums to `1`. -/
theorem monomorphicTransitionMatrix_row_sum {s : ℕ} (ρ : Fin s → Fin s → ℝ) (i : Fin s) :
    ∑ j : Fin s, monomorphicTransitionMatrix ρ i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [monomorphicTransitionMatrix_diag]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, monomorphicTransitionMatrix ρ i j =
        ∑ j ∈ Finset.univ.erase i, ρ j i / 3 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact monomorphicTransitionMatrix_of_ne ρ (Finset.ne_of_mem_erase hj)
  rw [hrest, sub_add_cancel]

/-- Every entry of `monomorphicTransitionMatrix` is nonnegative whenever all fixation
probabilities are nonnegative and each column off-diagonal sum is at most `3`. -/
theorem monomorphicTransitionMatrix_nonneg {s : ℕ} (ρ : Fin s → Fin s → ℝ)
    (hnonneg : ∀ a b, 0 ≤ ρ a b) (hsum : ∀ i, ∑ k ∈ Finset.univ.erase i, ρ k i ≤ 3)
    (i j : Fin s) : 0 ≤ monomorphicTransitionMatrix ρ i j := by
  by_cases hji : j = i
  · subst hji
    rw [monomorphicTransitionMatrix_diag]
    have hsum_div :
        ∑ k ∈ Finset.univ.erase j, ρ k j / 3 = (∑ k ∈ Finset.univ.erase j, ρ k j) / 3 := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div]
    have := hsum j
    linarith
  · rw [monomorphicTransitionMatrix_of_ne ρ hji]
    have := hnonneg j i
    linarith

/-! ### Multi-Population Replicator Dynamics and Two-Strategy Reduction -/

/-- The average fitness `f̄ᵢ(x) = ∑ⱼ xᵢⱼ fᵢⱼ(x)` of population `i` in a multi-population
evolutionary game where population `k` has `n k` pure strategies. -/
def avgFitness {m : ℕ} {n : Fin m → ℕ}
    (f : ∀ i, Fin (n i) → (∀ k, Fin (n k) → ℝ) → ℝ)
    (x : ∀ k, Fin (n k) → ℝ) (i : Fin m) : ℝ :=
  ∑ j : Fin (n i), x i j * f i j x

/-- Definitional unfolding of `avgFitness`. -/
theorem avgFitness_def {m : ℕ} {n : Fin m → ℕ}
    (f : ∀ i, Fin (n i) → (∀ k, Fin (n k) → ℝ) → ℝ)
    (x : ∀ k, Fin (n k) → ℝ) (i : Fin m) :
    avgFitness f x i = ∑ j : Fin (n i), x i j * f i j x := by
  unfold avgFitness
  rfl

/-- The multi-population replicator vector field component `xᵢⱼ (fᵢⱼ(x) - f̄ᵢ(x))` for
strategy `j` in population `i`. -/
def multiReplicatorVel {m : ℕ} {n : Fin m → ℕ}
    (f : ∀ i, Fin (n i) → (∀ k, Fin (n k) → ℝ) → ℝ)
    (x : ∀ k, Fin (n k) → ℝ) (i : Fin m) (j : Fin (n i)) : ℝ :=
  x i j * (f i j x - avgFitness f x i)

/-- Definitional unfolding of `multiReplicatorVel`. -/
theorem multiReplicatorVel_def {m : ℕ} {n : Fin m → ℕ}
    (f : ∀ i, Fin (n i) → (∀ k, Fin (n k) → ℝ) → ℝ)
    (x : ∀ k, Fin (n k) → ℝ) (i : Fin m) (j : Fin (n i)) :
    multiReplicatorVel f x i j = x i j * (f i j x - avgFitness f x i) := by
  unfold multiReplicatorVel
  rfl

/-- Simplex invariance: whenever the strategy frequencies in population `i` sum to `1`, the
components of the multi-population replicator vector field in population `i` sum to `0`. -/
theorem sum_multiReplicatorVel_eq_zero {m : ℕ} {n : Fin m → ℕ}
    (f : ∀ i, Fin (n i) → (∀ k, Fin (n k) → ℝ) → ℝ)
    (x : ∀ k, Fin (n k) → ℝ) (i : Fin m) (hx : ∑ j : Fin (n i), x i j = 1) :
    ∑ j : Fin (n i), multiReplicatorVel f x i j = 0 := by
  simp only [multiReplicatorVel_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← avgFitness_def, hx, one_mul, sub_self]

/-- The two-strategy population state profile induced by the vector `η : Fin m → ℝ` of
first-strategy frequencies, assigning `[η k, 1 - η k]` to each population `k`. -/
def twoStrategyProfile {m : ℕ} (η : Fin m → ℝ) : ∀ _ : Fin m, Fin 2 → ℝ :=
  fun k ↦ ![η k, 1 - η k]

/-- Definitional unfolding of `twoStrategyProfile`. -/
theorem twoStrategyProfile_def {m : ℕ} (η : Fin m → ℝ) :
    twoStrategyProfile η = fun k ↦ ![η k, 1 - η k] := by
  unfold twoStrategyProfile
  rfl

/-- Pointwise evaluation of `twoStrategyProfile`. -/
@[simp]
theorem twoStrategyProfile_apply {m : ℕ} (η : Fin m → ℝ) (k : Fin m) :
    twoStrategyProfile η k = ![η k, 1 - η k] := by
  rw [twoStrategyProfile_def]

/-- In every population `i`, the two strategy frequencies in `twoStrategyProfile η` sum to `1`. -/
theorem twoStrategyProfile_sum {m : ℕ} (η : Fin m → ℝ) (i : Fin m) :
    ∑ j : Fin 2, twoStrategyProfile η i j = 1 := by
  simp [Fin.sum_univ_two]

/-- Expansion of average fitness in a two-strategy multi-population game. -/
theorem avgFitness_twoStrategyProfile {m : ℕ}
    (f : ∀ _ : Fin m, Fin 2 → (∀ _ : Fin m, Fin 2 → ℝ) → ℝ)
    (η : Fin m → ℝ) (i : Fin m) :
    avgFitness f (twoStrategyProfile η) i =
      η i * f i 0 (twoStrategyProfile η) + (1 - η i) * f i 1 (twoStrategyProfile η) := by
  rw [avgFitness_def, Fin.sum_univ_two]
  simp

/-- In a two-strategy multi-population game, the excess fitness of the first strategy over the
population average equals `(1 - η i) * (f i 0 - f i 1)`. -/
theorem twoStrategy_fitness_sub_avg {m : ℕ}
    (f : ∀ _ : Fin m, Fin 2 → (∀ _ : Fin m, Fin 2 → ℝ) → ℝ)
    (η : Fin m → ℝ) (i : Fin m) :
    f i 0 (twoStrategyProfile η) - avgFitness f (twoStrategyProfile η) i =
      (1 - η i) * (f i 0 (twoStrategyProfile η) - f i 1 (twoStrategyProfile η)) := by
  rw [avgFitness_twoStrategyProfile]
  ring

/-- Reduction of the multi-population replicator equation to the `m`-dimensional ODE system
`η̇ᵢ = ηᵢ (1 - ηᵢ) (fᵢ₀(η) - fᵢ₁(η))` when every population has two strategies. -/
theorem twoStrategy_replicator_eq {m : ℕ}
    (f : ∀ _ : Fin m, Fin 2 → (∀ _ : Fin m, Fin 2 → ℝ) → ℝ)
    (η : Fin m → ℝ) (i : Fin m) :
    multiReplicatorVel f (twoStrategyProfile η) i 0 =
      η i * (1 - η i) * (f i 0 (twoStrategyProfile η) - f i 1 (twoStrategyProfile η)) := by
  rw [multiReplicatorVel_def, twoStrategy_fitness_sub_avg]
  simp
  ring

end Papers.arxiv_2403_09510
