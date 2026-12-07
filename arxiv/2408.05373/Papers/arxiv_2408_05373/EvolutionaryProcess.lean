module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v2), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Sym.Card

/-!
# Finite-Population Evolutionary Markov Transition Matrix and Fermi Imitation

This module formalizes the finite-population state space $\Delta^m_N$, stars-and-bars state count,
Fermi imitation probability $P_{A,B}$, well-mixed pairwise fitness $f_i(\mathbf{n})$, state total
payoff $SW(\mathbf{n})$, and evolutionary Markov chain transition matrix
$\omega_{\mathbf{n}, \mathbf{n}'}$ from Section 2.2 of Han, Duong, and Perc (`arXiv:2408.05373v2`):

- **Population state space (`PopulationState m N`)**: configurations
  $\mathbf{n} = (n_0, \dots, n_{m-1}) \in (\mathrm{Fin}\,(N + 1))^m$ with $\sum_i n_i = N$,
  identified via `populationStateEquivSym` with `Sym (Fin m) N` to establish
  $S = |\Delta^m_N| = \binom{N + m - 1}{m - 1}$ (`card_populationState`) and its specializations
  $S = (N + 2)(N + 1) / 2$ for $m = 3$ and $S = N + 1$ for $m = 2$.
- **Fermi imitation probability (`fermiProb`)**: $P_{A,B} = (1 + e^{\beta(f_A - f_B)})^{-1}$,
  establishing positivity, upper bound $1$, swap symmetry $P_{A,B} + P_{B,A} = 1$, neutral drift
  $P_{A,B} = 1 / 2$ at $\beta = 0$, strict monotonicity, and deterministic strong-selection limits
  as $\beta \to +\infty$.
- **Pairwise fitness and state total payoff (`pairwiseFitness`, `stateTotalPayoff`,
  `matrixStateTotalPayoff`)**: average payoff across the $N - 1$ co-players in a well-mixed
  population and total state payoff $SW(\mathbf{n}) = \sum_i n_i f_i(\mathbf{n})$.
- **Evolutionary transition matrix (`evolTransitionMatrix`)**: Equation (4) combining mutation rate
  $\mu$ and Fermi imitation, proving row-stochasticity (`isStochasticMatrix_evolTransitionMatrix`),
  positivity of diagonal self-loops for $\mu < 1$ (`evolTransitionMatrix_diag_pos`), and invariance
  under payoff profiles sharing pairwise fitness differences
  (`evolTransitionMatrix_congr_fitness_diff`).

## Main declarations

- `PopulationState`, `populationStateEquivSym`, `card_populationState`,
  `card_populationState_two`, `card_populationState_three`, `popStep`: simplex population state
  space, stars-and-bars cardinality, and single-individual replacement step.
- `fermiProb`, `fermiProb_pos`, `fermiProb_lt_one`, `fermiProb_add_swap`, `fermiProb_zero_beta`,
  `tendsto_fermiProb_atTop_of_lt`, `tendsto_fermiProb_atTop_of_gt`: Fermi imitation rule.
- `pairwiseFitness`, `stateTotalPayoff`, `matrixStateTotalPayoff`,
  `matrixStateTotalPayoff_bounds`: well-mixed pairwise fitness and state total population payoff.
- `stepTransitionProb`, `evolTransitionMatrix`, `evolTransitionMatrix_self`,
  `evolTransitionMatrix_popStep`, `evolTransitionMatrix_congr_fitness_diff`,
  `evolTransitionMatrix_diag_pos`, `isStochasticMatrix_evolTransitionMatrix`: evolutionary Markov
  chain transition matrix.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v2`),
Section 2.2 (*Evolutionary processes*, Equations (1)–(4), lines 203–238).
-/

public section

namespace Papers.arxiv_2408_05373

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

section PopulationStates

/-- Well-mixed finite-population state space $\Delta^m_N$ consisting of strategy count vectors
$\mathbf{n} = (n_0, \dots, n_{m-1})$ with $0 \le n_i \le N$ and $\sum_{i=0}^{m-1} n_i = N$. -/
abbrev PopulationState (m N : ℕ) : Type :=
  {n : Fin m → Fin (N + 1) // ∑ i : Fin m, (n i : ℕ) = N}

/-- Each strategy count in a `PopulationState m N` is at most `N`. -/
theorem popCount_le {m N : ℕ} (n : PopulationState m N) (i : Fin m) : (n.1 i : ℕ) ≤ N :=
  Nat.lt_succ_iff.mp (n.1 i).isLt

/-- Homogeneous state placing all `N` individuals in strategy `0`. -/
def popSingle (m N : ℕ) [NeZero m] : PopulationState m N :=
  Subtype.mk (fun i ↦ if i = 0 then ⟨N, Nat.lt_succ_self N⟩ else 0)
    (by rw [Finset.sum_eq_single 0] <;> simp_all)

/-- Entrywise evaluation of `popSingle`. -/
@[simp, grind =]
theorem popSingle_apply (m N : ℕ) [NeZero m] (i : Fin m) :
    ((popSingle m N).1 i : ℕ) = if i = 0 then N else 0 := by
  by_cases hi : i = 0 <;> simp [popSingle, hi]

instance instNonemptyPopulationState (m N : ℕ) [NeZero m] : Nonempty (PopulationState m N) :=
  ⟨popSingle m N⟩

/-- Multiset representation of a population state `n : PopulationState m N`. -/
def popToMultiset {m N : ℕ} (n : PopulationState m N) : Multiset (Fin m) :=
  ∑ i : Fin m, Multiset.replicate (n.1 i : ℕ) i

/-- Cardinality of `popToMultiset n` equals `N`. -/
lemma card_popToMultiset {m N : ℕ} (n : PopulationState m N) :
    (popToMultiset n).card = N := by
  simp [popToMultiset, n.2]

/-- Multiplicity of strategy `j` in `popToMultiset n` equals `n.1 j`. -/
lemma count_popToMultiset {m N : ℕ} (n : PopulationState m N) (j : Fin m) :
    (popToMultiset n).count j = (n.1 j : ℕ) := by
  simp only [popToMultiset, Multiset.count_sum', Multiset.count_replicate]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Sum of strategy multiplicities in `s : Sym (Fin m) N` equals `N`. -/
lemma sum_count_sym {m N : ℕ} (s : Sym (Fin m) N) :
    ∑ i : Fin m, s.1.count i = N := by
  classical
  have h1 : ∑ i ∈ (Finset.univ : Finset (Fin m)), Multiset.count i s.1 = s.1.card := by
    rw [← Multiset.toFinset_sum_count_eq s.1]
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
    rw [Multiset.mem_toFinset] at hi
    exact Multiset.count_eq_zero.mpr hi
  exact h1.trans s.2

/-- Each strategy multiplicity in `s : Sym (Fin m) N` is strictly less than `N + 1`. -/
lemma count_sym_lt_succ {m N : ℕ} (s : Sym (Fin m) N) (i : Fin m) :
    s.1.count i < N + 1 := by
  have hle : s.1.count i ≤ s.1.card := Multiset.count_le_card i s.1
  rw [s.2] at hle
  omega

/-- Stars-and-bars equivalence between `PopulationState m N` and unordered `N`-tuples
`Sym (Fin m) N`. -/
def populationStateEquivSym (m N : ℕ) : PopulationState m N ≃ Sym (Fin m) N where
  toFun n := ⟨popToMultiset n, card_popToMultiset n⟩
  invFun s := Subtype.mk (fun i ↦ ⟨s.1.count i, count_sym_lt_succ s i⟩) (sum_count_sym s)
  left_inv n := Subtype.ext (funext fun i ↦ Fin.ext (count_popToMultiset n i))
  right_inv s := by
    apply Subtype.ext
    ext i
    exact count_popToMultiset
      (Subtype.mk (fun j ↦ ⟨s.1.count j, count_sym_lt_succ s j⟩) (sum_count_sym s)) i

/-- Stars-and-bars cardinality of $\Delta^m_N$: $|\Delta^m_N| = \binom{N + m - 1}{m - 1}$ for
$m \ge 1$. -/
theorem card_populationState (m N : ℕ) (hm : 1 ≤ m) :
    Fintype.card (PopulationState m N) = Nat.choose (N + m - 1) (m - 1) := by
  rw [Fintype.card_congr (populationStateEquivSym m N), Sym.card_sym_eq_choose, Fintype.card_fin]
  have hsub : m + N - 1 - N = m - 1 := by omega
  rw [← Nat.choose_symm (by omega : N ≤ m + N - 1), hsub, add_comm m N]

/-- Two-strategy state space cardinality $|\Delta^2_N| = N + 1$. -/
theorem card_populationState_two (N : ℕ) :
    Fintype.card (PopulationState 2 N) = N + 1 := by
  rw [card_populationState 2 N (by omega)]
  have h1 : N + 2 - 1 = N + 1 := by omega
  rw [h1]
  simp

/-- Three-strategy state space cardinality $|\Delta^3_N| = (N + 2)(N + 1) / 2$. -/
theorem card_populationState_three (N : ℕ) :
    Fintype.card (PopulationState 3 N) = (N + 2) * (N + 1) / 2 := by
  rw [card_populationState 3 N (by omega)]
  have h1 : N + 3 - 1 = N + 2 := by omega
  rw [h1, Nat.choose_two_right]
  have h2 : N + 2 - 1 = N + 1 := by omega
  rw [h2]

/-- Entry bound `< N + 1` for a single-individual replacement step `popStep`. -/
lemma popStep_entry_lt {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) (k : Fin m) :
    (if k = i then (n.1 i : ℕ) - 1 else if k = j then (n.1 j : ℕ) + 1 else (n.1 k : ℕ)) <
      N + 1 := by
  by_cases hki : k = i
  · subst hki
    have := popCount_le n k
    simp only [↓reduceIte]
    omega
  · by_cases hkj : k = j
    · subst hkj
      have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
      have hk_mem : k ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ k⟩
      have hsum := n.2
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hk_mem] at hsum
      simp only [hij.symm, ↓reduceIte]
      omega
    · simp only [hki, hkj, ↓reduceIte]
      exact (n.1 k).isLt

/-- Total population invariant `= N` for a single-individual replacement step `popStep`. -/
lemma popStep_sum_eq {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) :
    ∑ k : Fin m,
      (if k = i then (n.1 i : ℕ) - 1 else if k = j then (n.1 j : ℕ) + 1 else (n.1 k : ℕ)) =
      N := by
  have hsplit : ∑ k : Fin m,
      (if k = i then (n.1 i : ℕ) - 1 else if k = j then (n.1 j : ℕ) + 1 else (n.1 k : ℕ)) +
      ((n.1 i : ℕ) + (n.1 j : ℕ)) =
      ∑ k : Fin m, (n.1 k : ℕ) + (((n.1 i : ℕ) - 1) + ((n.1 j : ℕ) + 1)) := by
    have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    rw [← Finset.add_sum_erase _ (fun k ↦ (n.1 k : ℕ)) hi_mem,
      ← Finset.add_sum_erase _ (fun k ↦ (n.1 k : ℕ)) hj_mem]
    simp only [↓reduceIte, hij.symm]
    have hcongr : ∑ k ∈ (Finset.univ.erase i).erase j,
        (if k = i then (n.1 i : ℕ) - 1 else if k = j then (n.1 j : ℕ) + 1 else (n.1 k : ℕ)) =
        ∑ k ∈ (Finset.univ.erase i).erase j, (n.1 k : ℕ) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hcongr]
    ring
  rw [n.2] at hsplit
  omega

/-- Single-individual transition replacing one `i`-strategist by one `j`-strategist (`i ≠ j`) in
population state `n`. -/
@[expose] def popStep {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) : PopulationState m N :=
  Subtype.mk
    (fun k ↦ ⟨if k = i then (n.1 i : ℕ) - 1 else if k = j then (n.1 j : ℕ) + 1 else (n.1 k : ℕ),
      popStep_entry_lt n i j hij hi k⟩)
    (popStep_sum_eq n i j hij hi)

/-- Coordinate `i` decreases by `1` under `popStep n i j`. -/
@[simp, grind =]
theorem popStep_apply_left {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) : ((popStep n i j hij hi).1 i : ℕ) = (n.1 i : ℕ) - 1 := by
  simp [popStep]

/-- Coordinate `j` increases by `1` under `popStep n i j`. -/
@[simp, grind =]
theorem popStep_apply_right {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) : ((popStep n i j hij hi).1 j : ℕ) = (n.1 j : ℕ) + 1 := by
  simp [popStep, hij.symm]

/-- All coordinates `k ∉ {i, j}` are unchanged under `popStep n i j`. -/
@[simp, grind =]
theorem popStep_apply_of_ne {m N : ℕ} (n : PopulationState m N) (i j k : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) (hki : k ≠ i) (hkj : k ≠ j) :
    ((popStep n i j hij hi).1 k : ℕ) = (n.1 k : ℕ) := by
  simp [popStep, hki, hkj]

/-- A single-step replacement `popStep n i j` is strictly distinct from `n`. -/
theorem popStep_ne_self {m N : ℕ} (n : PopulationState m N) (i j : Fin m) (hij : i ≠ j)
    (hi : 1 ≤ (n.1 i : ℕ)) : popStep n i j hij hi ≠ n := by
  intro heq
  have h := congrArg (fun s : PopulationState m N ↦ (s.1 i : ℕ)) heq
  simp at h
  omega

/-- The source-target pair `(i, j)` of a single-step transition `popStep n i j` is uniquely
determined by `n` and `n'`. -/
theorem popStep_pair_unique {m N : ℕ} {n : PopulationState m N} {i₁ j₁ i₂ j₂ : Fin m}
    {hij₁ : i₁ ≠ j₁} {hi₁ : 1 ≤ (n.1 i₁ : ℕ)} {hij₂ : i₂ ≠ j₂} {hi₂ : 1 ≤ (n.1 i₂ : ℕ)}
    (heq : popStep n i₁ j₁ hij₁ hi₁ = popStep n i₂ j₂ hij₂ hi₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hi_eq : i₁ = i₂ := by
    by_contra hne
    have h := congrArg (fun s : PopulationState m N ↦ (s.1 i₁ : ℕ)) heq
    simp only [popStep_apply_left] at h
    by_cases h1j2 : i₁ = j₂
    · subst h1j2
      rw [popStep_apply_right] at h
      omega
    · rw [popStep_apply_of_ne _ _ _ _ hij₂ hi₂ hne h1j2] at h
      omega
  have hj_eq : j₁ = j₂ := by
    by_contra hne
    have h := congrArg (fun s : PopulationState m N ↦ (s.1 j₁ : ℕ)) heq
    simp only [popStep_apply_right] at h
    by_cases hj1i2 : j₁ = i₂
    · subst hj1i2
      rw [popStep_apply_left] at h
      omega
    · rw [popStep_apply_of_ne _ _ _ _ hij₂ hi₂ hj1i2 hne] at h
      omega
  exact ⟨hi_eq, hj_eq⟩

end PopulationStates

section FermiImitation

/-- Fermi imitation probability $P_{A,B} = (1 + e^{\beta (f_A - f_B)})^{-1}$ that an individual
with fitness $f_A$ imitates an individual with fitness $f_B$ under selection intensity $\beta$. -/
noncomputable def fermiProb (β fA fB : ℝ) : ℝ :=
  (1 + Real.exp (β * (fA - fB)))⁻¹

/-- Definitional equality for `fermiProb`. -/
theorem fermiProb_def (β fA fB : ℝ) :
    fermiProb β fA fB = (1 + Real.exp (β * (fA - fB)))⁻¹ := by
  rfl

/-- `fermiProb β fA fB` is strictly positive for all real parameters. -/
theorem fermiProb_pos (β fA fB : ℝ) : 0 < fermiProb β fA fB := by
  rw [fermiProb_def]
  positivity

/-- `fermiProb β fA fB` is nonnegative for all real parameters. -/
theorem fermiProb_nonneg (β fA fB : ℝ) : 0 ≤ fermiProb β fA fB :=
  (fermiProb_pos β fA fB).le

/-- `fermiProb β fA fB` is strictly less than `1` for all real parameters. -/
theorem fermiProb_lt_one (β fA fB : ℝ) : fermiProb β fA fB < 1 := by
  rw [fermiProb_def]
  exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos _))

/-- `fermiProb β fA fB` is at most `1` for all real parameters. -/
theorem fermiProb_le_one (β fA fB : ℝ) : fermiProb β fA fB ≤ 1 :=
  (fermiProb_lt_one β fA fB).le

/-- Symmetry identity $P_{A,B} + P_{B,A} = 1$ for the Fermi function. -/
theorem fermiProb_add_swap (β fA fB : ℝ) :
    fermiProb β fA fB + fermiProb β fB fA = 1 := by
  rw [fermiProb_def, fermiProb_def]
  have hneg : β * (fB - fA) = -(β * (fA - fB)) := by ring
  rw [hneg, Real.exp_neg]
  have hexp : 0 < Real.exp (β * (fA - fB)) := Real.exp_pos _
  field_simp [hexp.ne']
  ring

/-- At neutral drift $\beta = 0$, the Fermi imitation probability equals $1 / 2$. -/
@[simp, grind =]
theorem fermiProb_zero_beta (fA fB : ℝ) : fermiProb 0 fA fB = 1 / 2 := by
  simp [fermiProb_def]
  norm_num

/-- Equal-fitness Fermi imitation probability equals $1 / 2$. -/
@[simp, grind =]
theorem fermiProb_self (β f : ℝ) : fermiProb β f f = 1 / 2 := by
  simp [fermiProb_def]
  norm_num

/-- Shifting both fitnesses by a common constant leaves `fermiProb` invariant. -/
@[simp]
theorem fermiProb_add_const (β fA fB c : ℝ) :
    fermiProb β (fA + c) (fB + c) = fermiProb β fA fB := by
  simp [fermiProb_def]

/-- For positive selection intensity `0 < β`, `fermiProb β fA fB` is strictly decreasing in `fA`. -/
theorem fermiProb_strictAnti_left {β : ℝ} (hβ : 0 < β) (fB : ℝ) :
    StrictAnti (fun fA ↦ fermiProb β fA fB) := by
  intro x y hxy
  dsimp only
  rw [fermiProb_def, fermiProb_def]
  exact inv_strictAnti₀ (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hβ)) 1)

/-- For positive selection intensity `0 < β`, `fermiProb β fA fB` is strictly increasing in `fB`. -/
theorem fermiProb_strictMono_right {β : ℝ} (hβ : 0 < β) (fA : ℝ) :
    StrictMono (fun fB ↦ fermiProb β fA fB) := by
  intro x y hxy
  dsimp only
  rw [fermiProb_def, fermiProb_def]
  exact inv_strictAnti₀ (by positivity)
    (add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hβ)) 1)

/-- Strong-selection limit $\beta \to +\infty$ when $f_A < f_B$: $P_{A,B} \to 1$. -/
theorem tendsto_fermiProb_atTop_of_lt {fA fB : ℝ} (h : fA < fB) :
    Tendsto (fun β ↦ fermiProb β fA fB) atTop (𝓝 1) := by
  have hneg : fA - fB < 0 := sub_neg.mpr h
  have hmul : Tendsto (fun β ↦ β * (fA - fB)) atTop atBot :=
    Tendsto.atTop_mul_const_of_neg hneg tendsto_id
  have hexp : Tendsto (fun β ↦ Real.exp (β * (fA - fB))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have hadd : Tendsto (fun β ↦ 1 + Real.exp (β * (fA - fB))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hexp
  simpa [fermiProb_def] using hadd.inv₀ one_ne_zero

/-- Strong-selection limit $\beta \to +\infty$ when $f_B < f_A$: $P_{A,B} \to 0$. -/
theorem tendsto_fermiProb_atTop_of_gt {fA fB : ℝ} (h : fB < fA) :
    Tendsto (fun β ↦ fermiProb β fA fB) atTop (𝓝 0) := by
  have h1 := tendsto_fermiProb_atTop_of_lt h
  have heq : (fun β ↦ fermiProb β fA fB) = fun β ↦ 1 - fermiProb β fB fA := by
    ext β
    linarith [fermiProb_add_swap β fA fB]
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

end FermiImitation

section PayoffsAndWelfare

/-- Average pairwise payoff of an $i$-strategist interacting with the other $N - 1$ players in a
well-mixed population state `n` under payoff matrix `A`. -/
noncomputable def pairwiseFitness {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (n : PopulationState m N) (i : Fin m) : ℝ :=
  ((((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i +
      ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k) / ((N : ℝ) - 1)

/-- Definitional equality for `pairwiseFitness`. -/
theorem pairwiseFitness_def {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (n : PopulationState m N) (i : Fin m) :
    pairwiseFitness A n i =
      ((((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i +
        ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k) / ((N : ℝ) - 1) := by
  rfl

/-- Total population payoff $SW(\mathbf{n}) = \sum_{i=1}^m n_i f_i(\mathbf{n})$ in state
$\mathbf{n}$ for fitness profile `f`. -/
noncomputable def stateTotalPayoff {m N : ℕ} (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) : ℝ :=
  ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * f n i

/-- Definitional equality for `stateTotalPayoff`. -/
theorem stateTotalPayoff_def {m N : ℕ} (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) :
    stateTotalPayoff f n = ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * f n i := by
  rfl

/-- Total population payoff $SW(\mathbf{n})$ induced by a pairwise payoff matrix `A`. -/
noncomputable def matrixStateTotalPayoff {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (n : PopulationState m N) : ℝ :=
  stateTotalPayoff (pairwiseFitness A) n

/-- Definitional equality for `matrixStateTotalPayoff`. -/
theorem matrixStateTotalPayoff_def {m N : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (n : PopulationState m N) :
    matrixStateTotalPayoff A n = stateTotalPayoff (pairwiseFitness A) n := by
  rfl

/-- When $1 \le n_i$, the opponent counts around an $i$-strategist sum to $N - 1$. -/
theorem sum_opponent_counts_eq {m N : ℕ} (n : PopulationState m N) (i : Fin m)
    (hi : 1 ≤ (n.1 i : ℕ)) :
    (((n.1 i : ℕ) - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) = (N : ℝ) - 1 := by
  have hsum : ∑ k : Fin m, ((n.1 k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  rw [Nat.cast_sub hi, Nat.cast_one]
  linarith

/-- Uniform entrywise bounds $L \le A_{i,j} \le U$ imply
$(N : ℝ) L \le SW(\mathbf{n}) \le (N : ℝ) U$ for $N \ge 2$. -/
theorem matrixStateTotalPayoff_bounds {m N : ℕ} (hN : 2 ≤ N) {A : Matrix (Fin m) (Fin m) ℝ}
    {L U : ℝ} (hA : ∀ i j, L ≤ A i j ∧ A i j ≤ U) (n : PopulationState m N) :
    (N : ℝ) * L ≤ matrixStateTotalPayoff A n ∧ matrixStateTotalPayoff A n ≤ (N : ℝ) * U := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hterm (i : Fin m) :
      ((n.1 i : ℕ) : ℝ) * L ≤ ((n.1 i : ℕ) : ℝ) * pairwiseFitness A n i ∧
        ((n.1 i : ℕ) : ℝ) * pairwiseFitness A n i ≤ ((n.1 i : ℕ) : ℝ) * U := by
    by_cases hi : (n.1 i : ℕ) = 0
    · simp [hi]
    · have hi1 : 1 ≤ (n.1 i : ℕ) := Nat.one_le_iff_ne_zero.mpr hi
      have hcnt := sum_opponent_counts_eq n i hi1
      have hfit_lo : L ≤ pairwiseFitness A n i := by
        rw [pairwiseFitness_def, le_div_iff₀ hN1]
        have h1 : (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * L ≤ (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i :=
          mul_le_mul_of_nonneg_left (hA i i).1 (Nat.cast_nonneg _)
        have h2 : ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * L ≤
            ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hA i k).1 (Nat.cast_nonneg _)
        rw [← Finset.sum_mul] at h2
        calc L * ((N : ℝ) - 1) =
              ((((n.1 i : ℕ) - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ)) * L := by
                rw [hcnt, mul_comm]
          _ ≤ (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i +
                ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k := by
                linarith [add_mul (((n.1 i : ℕ) - 1 : ℕ) : ℝ)
                  (∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ)) L]
      have hfit_hi : pairwiseFitness A n i ≤ U := by
        rw [pairwiseFitness_def, div_le_iff₀ hN1]
        have h1 : (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i ≤ (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * U :=
          mul_le_mul_of_nonneg_left (hA i i).2 (Nat.cast_nonneg _)
        have h2 : ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k ≤
            ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * U :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hA i k).2 (Nat.cast_nonneg _)
        rw [← Finset.sum_mul] at h2
        calc (((n.1 i : ℕ) - 1 : ℕ) : ℝ) * A i i +
              ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ) * A i k ≤
              ((((n.1 i : ℕ) - 1 : ℕ) : ℝ) + ∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ)) * U := by
                linarith [add_mul (((n.1 i : ℕ) - 1 : ℕ) : ℝ)
                  (∑ k ∈ Finset.univ.erase i, ((n.1 k : ℕ) : ℝ)) U]
          _ = U * ((N : ℝ) - 1) := by rw [hcnt, mul_comm]
      exact ⟨mul_le_mul_of_nonneg_left hfit_lo (Nat.cast_nonneg _),
        mul_le_mul_of_nonneg_left hfit_hi (Nat.cast_nonneg _)⟩
  have hsumN : ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
  rw [matrixStateTotalPayoff_def, stateTotalPayoff_def]
  refine ⟨?_, ?_⟩
  · calc (N : ℝ) * L = ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * L := by rw [← Finset.sum_mul, hsumN]
      _ ≤ ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * pairwiseFitness A n i :=
          Finset.sum_le_sum fun i _ ↦ (hterm i).1
  · calc ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * pairwiseFitness A n i ≤
          ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) * U := Finset.sum_le_sum fun i _ ↦ (hterm i).2
      _ = (N : ℝ) * U := by rw [← Finset.sum_mul, hsumN]

end PayoffsAndWelfare

section EvolutionaryMarkovChain

/-- One-step transition rate from state `n` to `popStep n i j` (`i ≠ j`) combining mutation
rate `μ` and Fermi imitation with selection intensity `β`. -/
noncomputable def stepTransitionProb {m N : ℕ} (μ β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) (i j : Fin m) : ℝ :=
  (((n.1 i : ℕ) : ℝ) / (N : ℝ)) *
    (μ / ((m : ℝ) - 1) +
      (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j))

/-- Definitional equality for `stepTransitionProb`. -/
theorem stepTransitionProb_def {m N : ℕ} (μ β : ℝ) (f : PopulationState m N → Fin m → ℝ)
    (n : PopulationState m N) (i j : Fin m) :
    stepTransitionProb μ β f n i j =
      (((n.1 i : ℕ) : ℝ) / (N : ℝ)) *
        (μ / ((m : ℝ) - 1) +
          (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j)) := by
  rfl

/-- `stepTransitionProb` vanishes whenever `(n.1 i : ℕ) = 0`. -/
@[simp]
theorem stepTransitionProb_eq_zero_of_zero {m N : ℕ} (μ β : ℝ)
    (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) (i j : Fin m)
    (hi : (n.1 i : ℕ) = 0) : stepTransitionProb μ β f n i j = 0 := by
  simp [stepTransitionProb_def, hi]

/-- `stepTransitionProb` is strictly positive whenever `2 ≤ m`, `1 ≤ N`, `0 < μ`, `μ ≤ 1`, and
`1 ≤ (n.1 i : ℕ)`. -/
theorem stepTransitionProb_pos {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 < μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N)
    (i j : Fin m) (hi : 1 ≤ (n.1 i : ℕ)) : 0 < stepTransitionProb μ β f n i j := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hni : (0 : ℝ) < ((n.1 i : ℕ) : ℝ) := by exact_mod_cast hi
  have hmut : 0 < μ / ((m : ℝ) - 1) := div_pos hμ0 hm1
  have himit : 0 ≤ (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
      (fermiProb_nonneg β _ _)
  rw [stepTransitionProb_def]
  exact mul_pos (div_pos hni hNpos) (by linarith)

/-- `stepTransitionProb` is nonnegative whenever `2 ≤ m`, `1 ≤ N`, `0 ≤ μ`, and `μ ≤ 1`. -/
theorem stepTransitionProb_nonneg {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N)
    (i j : Fin m) : 0 ≤ stepTransitionProb μ β f n i j := by
  by_cases hi : (n.1 i : ℕ) = 0
  · rw [stepTransitionProb_eq_zero_of_zero μ β f n i j hi]
  · rcases eq_or_lt_of_le hμ0 with rfl | hμ_pos
    · have hNpos : (0 : ℝ) < (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      rw [stepTransitionProb_def]
      simp only [zero_div, zero_add, sub_zero, one_mul]
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le) (fermiProb_nonneg β _ _))
    · exact (stepTransitionProb_pos hm hN hμ_pos hμ1 β f n i j
        (Nat.one_le_iff_ne_zero.mpr hi)).le

/-- Evolutionary Markov chain transition matrix $\omega_{\mathbf{n}, \mathbf{n}'}$ on
$\Delta^m_N$ (Equation (4)). -/
noncomputable def evolTransitionMatrix (m N : ℕ) (μ β : ℝ)
    (f : PopulationState m N → Fin m → ℝ) :
    Matrix (PopulationState m N) (PopulationState m N) ℝ :=
  Matrix.of fun n n' ↦
    if n = n' then
      1 - ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j
    else
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
        if ∃ (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)), n' = popStep n i j hij hi then
          stepTransitionProb μ β f n i j
        else 0

/-- Diagonal entry of `evolTransitionMatrix`. -/
@[simp]
theorem evolTransitionMatrix_self (m N : ℕ) (μ β : ℝ)
    (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) :
    evolTransitionMatrix m N μ β f n n =
      1 - ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j := by
  simp [evolTransitionMatrix]

/-- Single-step entry of `evolTransitionMatrix` from `n` to `popStep n i j hij hi`. -/
theorem evolTransitionMatrix_popStep (m N : ℕ) (μ β : ℝ)
    (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) (i j : Fin m)
    (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)) :
    evolTransitionMatrix m N μ β f n (popStep n i j hij hi) =
      stepTransitionProb μ β f n i j := by
  have hne : n ≠ popStep n i j hij hi := (popStep_ne_self n i j hij hi).symm
  simp only [evolTransitionMatrix, Matrix.of_apply, hne, ↓reduceIte]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · have hex : ∃ (hij' : i ≠ j) (hi' : 1 ≤ (n.1 i : ℕ)),
          popStep n i j hij hi = popStep n i j hij' hi' := ⟨hij, hi, rfl⟩
      split_ifs
      rfl
    · intro j' _ hj'j
      have hnot : ¬ ∃ (hij' : i ≠ j') (hi' : 1 ≤ (n.1 i : ℕ)),
          popStep n i j hij hi = popStep n i j' hij' hi' := by
        rintro ⟨hij', hi', heq⟩
        exact hj'j (popStep_pair_unique heq).2.symm
      split_ifs
      rfl
    · intro hj
      exact absurd (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩) hj
  · intro i' _ hi'i
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hnot : ¬ ∃ (hij' : i' ≠ j') (hi' : 1 ≤ (n.1 i' : ℕ)),
        popStep n i j hij hi = popStep n i' j' hij' hi' := by
      rintro ⟨hij', hi', heq⟩
      exact hi'i (popStep_pair_unique heq).1.symm
    split_ifs
    rfl
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

/-- Any off-diagonal entry not reachable in one single-individual step vanishes. -/
theorem evolTransitionMatrix_eq_zero_of_not_step (m N : ℕ) (μ β : ℝ)
    (f : PopulationState m N → Fin m → ℝ) {n n' : PopulationState m N} (hne : n ≠ n')
    (hnot : ∀ (i j : Fin m) (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)), n' ≠ popStep n i j hij hi) :
    evolTransitionMatrix m N μ β f n n' = 0 := by
  simp only [evolTransitionMatrix, Matrix.of_apply, hne, ↓reduceIte]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have hex : ¬ ∃ (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)), n' = popStep n i j hij hi := by
    rintro ⟨hij, hi, heq⟩
    exact hnot i j hij hi heq
  split_ifs
  rfl

/-- Two fitness profiles with identical pairwise differences `f₁ n i - f₁ n j = f₂ n i - f₂ n j` on
coexisting strategies generate the exact same `evolTransitionMatrix`. -/
theorem evolTransitionMatrix_congr_fitness_diff (m N : ℕ) (μ β : ℝ)
    {f₁ f₂ : PopulationState m N → Fin m → ℝ}
    (hdiff : ∀ (n : PopulationState m N) (i j : Fin m),
      i ≠ j → 1 ≤ (n.1 i : ℕ) → 1 ≤ (n.1 j : ℕ) → f₁ n i - f₁ n j = f₂ n i - f₂ n j) :
    evolTransitionMatrix m N μ β f₁ = evolTransitionMatrix m N μ β f₂ := by
  have hstep : ∀ (n : PopulationState m N) (i j : Fin m), i ≠ j →
      stepTransitionProb μ β f₁ n i j = stepTransitionProb μ β f₂ n i j := by
    intro n i j hij
    rw [stepTransitionProb_def, stepTransitionProb_def]
    by_cases hi : (n.1 i : ℕ) = 0
    · simp [hi]
    · by_cases hj : (n.1 j : ℕ) = 0
      · simp [hj]
      · have hd := hdiff n i j hij (Nat.one_le_iff_ne_zero.mpr hi) (Nat.one_le_iff_ne_zero.mpr hj)
        simp [fermiProb_def, hd]
  ext n n'
  simp only [evolTransitionMatrix, Matrix.of_apply]
  split_ifs with hnn'
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    exact hstep n i j (Finset.mem_erase.mp hj).1.symm
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    split_ifs
    · exact hstep n i j (Finset.mem_erase.mp hj).1.symm
    · rfl

private lemma row_stepTransitionProb_le {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N)
    (i : Fin m) :
    ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j ≤ ((n.1 i : ℕ) : ℝ) / (N : ℝ) := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcard : ((Finset.univ.erase i : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hsum_j : ∑ j ∈ Finset.univ.erase i, ((n.1 j : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc ∑ j ∈ Finset.univ.erase i, ((n.1 j : ℕ) : ℝ) ≤
          ∑ j : Fin m, ((n.1 j : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            Nat.cast_nonneg _
      _ = (N : ℝ) := by exact_mod_cast n.2
  have h1 : ∑ j ∈ Finset.univ.erase i,
      (μ / ((m : ℝ) - 1) +
        (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j)) ≤
      1 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
      mul_div_cancel₀ _ hm1.ne']
    have h2 : ∑ j ∈ Finset.univ.erase i,
        (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j) ≤
        ∑ j ∈ Finset.univ.erase i, (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * 1 :=
      Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (fermiProb_le_one β _ _)
          (mul_nonneg (sub_nonneg.mpr hμ1) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
    simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_div] at h2
    have h3 : (1 - μ) * ((∑ j ∈ Finset.univ.erase i, ((n.1 j : ℕ) : ℝ)) / (N : ℝ)) ≤
        (1 - μ) * ((N : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right hNpos).mpr hsum_j)
        (sub_nonneg.mpr hμ1)
    rw [div_self hNpos.ne', mul_one] at h3
    linarith
  simp only [stepTransitionProb_def, ← Finset.mul_sum]
  calc (((n.1 i : ℕ) : ℝ) / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i,
        (μ / ((m : ℝ) - 1) +
          (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i) (f n j)) ≤
        (((n.1 i : ℕ) : ℝ) / (N : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg _) hNpos.le)
    _ = ((n.1 i : ℕ) : ℝ) / (N : ℝ) := mul_one _

private lemma sum_offDiag_le_one {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ} (hμ1 : μ ≤ 1)
    (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) :
    ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j ≤ 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsumN : ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
  calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j ≤
        ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) / (N : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ row_stepTransitionProb_le hm hN hμ1 β f n i
    _ = 1 := by rw [← Finset.sum_div, hsumN, div_self hNpos.ne']

/-- When `μ < 1`, the diagonal self-loop probability `evolTransitionMatrix m N μ β f n n` is
strictly positive at every state `n`. -/
theorem evolTransitionMatrix_diag_pos {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) {μ : ℝ}
    (hμ1 : μ < 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) (n : PopulationState m N) :
    0 < evolTransitionMatrix m N μ β f n n := by
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hex_i : ∃ i : Fin m, 1 ≤ (n.1 i : ℕ) := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin m, (n.1 i : ℕ) = 0 := Finset.sum_eq_zero fun i _ ↦ by have := hall i; omega
    rw [n.2] at h0
    omega
  obtain ⟨i₀, hi₀⟩ := hex_i
  have hrow_lt :
      ∑ j ∈ Finset.univ.erase i₀, stepTransitionProb μ β f n i₀ j <
        ((n.1 i₀ : ℕ) : ℝ) / (N : ℝ) := by
    have hcard : ((Finset.univ.erase i₀ : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hsum_j : ∑ j ∈ Finset.univ.erase i₀, ((n.1 j : ℕ) : ℝ) ≤ (N : ℝ) - 1 := by
      have htot : ∑ j : Fin m, ((n.1 j : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at htot
      have hi₀_ge : (1 : ℝ) ≤ ((n.1 i₀ : ℕ) : ℝ) := by exact_mod_cast hi₀
      linarith
    have h1 : ∑ j ∈ Finset.univ.erase i₀,
        (μ / ((m : ℝ) - 1) +
          (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i₀) (f n j)) < 1 := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        mul_div_cancel₀ _ hm1.ne']
      have h2 : ∑ j ∈ Finset.univ.erase i₀,
          (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i₀) (f n j) ≤
          ∑ j ∈ Finset.univ.erase i₀, (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * 1 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (fermiProb_le_one β _ _)
            (mul_nonneg (sub_nonneg.mpr hμ1.le) (div_nonneg (Nat.cast_nonneg _) hNpos.le))
      simp only [mul_one, ← Finset.mul_sum, ← Finset.sum_div] at h2
      have h3 : (1 - μ) * ((∑ j ∈ Finset.univ.erase i₀, ((n.1 j : ℕ) : ℝ)) / (N : ℝ)) <
          1 - μ := by
        have hfrac : (∑ j ∈ Finset.univ.erase i₀, ((n.1 j : ℕ) : ℝ)) / (N : ℝ) < 1 := by
          rw [div_lt_one hNpos]
          linarith
        nlinarith [sub_pos.mpr hμ1]
      have h23 := h2.trans_lt h3
      linarith
    simp only [stepTransitionProb_def, ← Finset.mul_sum]
    have hni0 : (0 : ℝ) < ((n.1 i₀ : ℕ) : ℝ) / (N : ℝ) :=
      div_pos (by exact_mod_cast hi₀) hNpos
    calc (((n.1 i₀ : ℕ) : ℝ) / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i₀,
          (μ / ((m : ℝ) - 1) +
            (1 - μ) * (((n.1 j : ℕ) : ℝ) / (N : ℝ)) * fermiProb β (f n i₀) (f n j)) <
          (((n.1 i₀ : ℕ) : ℝ) / (N : ℝ)) * 1 :=
        mul_lt_mul_of_pos_left h1 hni0
      _ = ((n.1 i₀ : ℕ) : ℝ) / (N : ℝ) := mul_one _
  have hsumN : ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast n.2
  have hsum_lt :
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j < 1 := by
    calc ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j <
          ∑ i : Fin m, ((n.1 i : ℕ) : ℝ) / (N : ℝ) :=
          Finset.sum_lt_sum (fun i _ ↦ row_stepTransitionProb_le hm hN hμ1.le β f n i)
            ⟨i₀, Finset.mem_univ i₀, hrow_lt⟩
      _ = 1 := by rw [← Finset.sum_div, hsumN, div_self hNpos.ne']
  rw [evolTransitionMatrix_self]
  linarith

/-- The evolutionary transition matrix `evolTransitionMatrix m N μ β f` is row-stochastic
whenever `2 ≤ m`, `1 ≤ N`, and `0 ≤ μ ≤ 1`. -/
theorem isStochasticMatrix_evolTransitionMatrix {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (β : ℝ) (f : PopulationState m N → Fin m → ℝ) :
    IsStochasticMatrix (evolTransitionMatrix m N μ β f) := by
  refine ⟨fun n n' ↦ ?_, fun n ↦ ?_⟩
  · by_cases hnn' : n = n'
    · subst hnn'
      rw [evolTransitionMatrix_self]
      linarith [sum_offDiag_le_one hm hN hμ1 β f n]
    · simp only [evolTransitionMatrix, Matrix.of_apply, hnn', ↓reduceIte]
      refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
      split_ifs
      · exact stepTransitionProb_nonneg hm hN hμ0 hμ1 β f n i j
      · exact le_rfl
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n), evolTransitionMatrix_self]
    have hoff : ∑ n' ∈ Finset.univ.erase n, evolTransitionMatrix m N μ β f n n' =
        ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, stepTransitionProb μ β f n i j := by
      have hcongr : ∑ n' ∈ Finset.univ.erase n, evolTransitionMatrix m N μ β f n n' =
          ∑ n' ∈ Finset.univ.erase n, ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i,
            if ∃ (hij : i ≠ j) (hi : 1 ≤ (n.1 i : ℕ)), n' = popStep n i j hij hi then
              stepTransitionProb μ β f n i j
            else 0 := by
        refine Finset.sum_congr rfl fun n' hn' ↦ ?_
        have hne : n ≠ n' := (Finset.mem_erase.mp hn').1.symm
        simp [evolTransitionMatrix, hne]
      rw [hcongr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      by_cases hi : 1 ≤ (n.1 i : ℕ)
      · have hmem : popStep n i j hij hi ∈ Finset.univ.erase n :=
          Finset.mem_erase.mpr ⟨popStep_ne_self n i j hij hi, Finset.mem_univ _⟩
        rw [Finset.sum_eq_single (popStep n i j hij hi)]
        · have hex : ∃ (hij' : i ≠ j) (hi' : 1 ≤ (n.1 i : ℕ)),
              popStep n i j hij hi = popStep n i j hij' hi' := ⟨hij, hi, rfl⟩
          split_ifs
          rfl
        · intro n' _ hn'step
          have hnot : ¬ ∃ (hij' : i ≠ j) (hi' : 1 ≤ (n.1 i : ℕ)),
              n' = popStep n i j hij' hi' := by
            rintro ⟨hij', hi', heq⟩
            exact hn'step heq
          split_ifs
          rfl
        · intro hnotmem
          exact absurd hmem hnotmem
      · have hi0 : (n.1 i : ℕ) = 0 := by omega
        rw [stepTransitionProb_eq_zero_of_zero μ β f n i j hi0]
        refine Finset.sum_eq_zero fun n' _ ↦ ?_
        have hnot : ¬ ∃ (hij' : i ≠ j) (hi' : 1 ≤ (n.1 i : ℕ)),
            n' = popStep n i j hij' hi' := by
          rintro ⟨_, hi', _⟩
          omega
        split_ifs
        rfl
    rw [hoff]
    ring

end EvolutionaryMarkovChain

end Papers.arxiv_2408_05373

end
