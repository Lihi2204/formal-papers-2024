module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.PeriodDoubling
public import PaperLib.Dynamics.SymbolicDynamics.RegularToeplitz
public import PaperLib.Dynamics.SymbolicDynamics.Toeplitz
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2401_11594.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries

/-!
# Toeplitz Period-Doubling Ground State and Instability under Power-Law Interactions

This module formalizes Section 3 of Głodkowski and Miękisz (`arXiv:2401.11594v1`):

* the Toeplitz period-doubling sublattices $L_j \subset \mathbb{Z}$ ($j \ge 1$) of period $2^j$
  (`toeplitzLevel`, `toeplitzSublattice`), forming a partition of $\mathbb{Z}$ into pairwise
  disjoint arithmetic progressions,
* the Toeplitz period-doubling spin configuration $X_{\mathrm{To}} : \mathbb{Z} \to \{-1, 1\}$
  (`toeplitzSpinSeq`) with $X_{\mathrm{To}}(i) = (-1)^j$ for $i \in L_j$, and the corresponding
  Boolean particle configuration `toeplitzConfig : ℤ → Bool` placing particles on even sublattices
  $L_{2k}$,
* the connection to `SymbolicDynamics.FullShift.IsToeplitzPoint`, `TauCeti.periodDoubling`,
  non-periodicity (`not_isPeriodicBiInfinite_toeplitzConfig`), and the particle density $1 / 3$
  (`hasWordFrequency_toeplitzConfig_singleton_true`),
* the explicit alignment of even sublattices $L_{2k}$ along offsets
  $s_k = \sum_{r=0}^{k-1} 2 \cdot 4^r = \frac{2(4^k - 1)}{3}$ (`toeplitzOffset`), the segment $W$
  of span $\frac{4}{3}(4^K - 1)$ (`toeplitzSegmentSpan`, `toeplitzSegmentLength`), the sublattice
  particle counts $n_k = \frac{4^{K + 1 - k} + 2}{3}$ satisfying $n_K = 2$ and
  $n_{k-1} = 4 n_k - 2$ (`toeplitzLevelCount`), and the shifted segments $V = W + a_n$
  (`toeplitzShift`) on which particle counts decrease by $1$ on each $L_{2k}$ ($n_0 < k \le K$),
* the violation of the strict boundary condition by the Toeplitz configuration
  (`not_hasParticleStrictBoundaryCondition_toeplitzConfig`,
  `not_hasStrictBoundaryCondition_toeplitzConfig`).

The power-law tail energy bounds (3.1)–(3.4) and Theorem 3.1 (`toeplitz_instability`) are proved in
`Papers.arxiv_2401_11594.ToeplitzInstability`.

## Main declarations

* `Papers.arxiv_2401_11594.toeplitzLevel`
* `Papers.arxiv_2401_11594.toeplitzSublattice`
* `Papers.arxiv_2401_11594.toeplitzSpinSeq`
* `Papers.arxiv_2401_11594.toeplitzConfig`
* `Papers.arxiv_2401_11594.hasWordFrequency_toeplitzConfig_singleton_true`
* `Papers.arxiv_2401_11594.toeplitzOffset`
* `Papers.arxiv_2401_11594.toeplitzSegmentSpan`
* `Papers.arxiv_2401_11594.toeplitzSegmentLength`
* `Papers.arxiv_2401_11594.toeplitzLevelCount`
* `Papers.arxiv_2401_11594.toeplitzShift`
* `Papers.arxiv_2401_11594.not_hasParticleStrictBoundaryCondition_toeplitzConfig`
* `Papers.arxiv_2401_11594.not_hasStrictBoundaryCondition_toeplitzConfig`

## Source correspondence

* `main.tex`, Section 3, lines 173–200.
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology InfiniteWord SymbolicDynamics.FullShift MeasureTheory

/-! ### 1. Toeplitz Period-Doubling Sublattices $L_j$ and Configuration $X_{\mathrm{To}}$ -/

private theorem three_mul_add_two_ne_zero (i : ℤ) : 3 * i + 2 ≠ 0 := by
  omega

private theorem three_mul_add_two_natAbs_ne_zero (i : ℤ) : (3 * i + 2).natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (three_mul_add_two_ne_zero i)

/-- The 1-indexed Toeplitz period-doubling sublattice level $j \ge 1$ of a lattice site
$i \in \mathbb{Z}$ (`main.tex:176–179`), defined as $v_2(\lvert 3i + 2\rvert) + 1$. -/
def toeplitzLevel (i : ℤ) : ℕ :=
  padicValNat 2 (3 * i + 2).natAbs + 1

theorem toeplitzLevel_def (i : ℤ) :
    toeplitzLevel i = padicValNat 2 (3 * i + 2).natAbs + 1 := by
  rfl

theorem toeplitzLevel_pos (i : ℤ) : 1 ≤ toeplitzLevel i := by
  rw [toeplitzLevel_def]
  omega

/-- The $j$-th Toeplitz sublattice $L_j = \{i \in \mathbb{Z} \mid \mathrm{toeplitzLevel}(i) = j\}$
of period $2^j$ (`main.tex:176–179`). -/
def toeplitzSublattice (j : ℕ) : Set ℤ :=
  {i : ℤ | toeplitzLevel i = j}

theorem toeplitzSublattice_def (j : ℕ) :
    toeplitzSublattice j = {i : ℤ | toeplitzLevel i = j} := by
  rfl

/-- Decidability of membership in the Toeplitz sublattice `toeplitzSublattice j`. -/
local instance instDecidableMemToeplitzSublattice (j : ℕ) (i : ℤ) :
    Decidable (i ∈ toeplitzSublattice j) :=
  inferInstanceAs (Decidable (toeplitzLevel i = j))

@[simp]
theorem mem_toeplitzSublattice_iff {i : ℤ} {j : ℕ} :
    i ∈ toeplitzSublattice j ↔ toeplitzLevel i = j := by
  rfl

@[simp]
theorem toeplitzSublattice_zero : toeplitzSublattice 0 = ∅ := by
  ext i
  simp only [mem_toeplitzSublattice_iff, Set.mem_empty_iff_false, iff_false]
  have h := toeplitzLevel_pos i
  omega

/-- Every site $i \in \mathbb{Z}$ belongs to a unique Toeplitz sublattice $L_j$ with $j \ge 1$
(`main.tex:176–179`). -/
theorem existsUnique_mem_toeplitzSublattice (i : ℤ) :
    ∃! j : ℕ, 1 ≤ j ∧ i ∈ toeplitzSublattice j := by
  refine ⟨toeplitzLevel i, ⟨toeplitzLevel_pos i, rfl⟩, ?_⟩
  rintro j ⟨_, rfl⟩
  rfl

/-- The Toeplitz sublattices $L_j$ are pairwise disjoint (`main.tex:177–178`). -/
theorem pairwise_disjoint_toeplitzSublattice :
    Pairwise (fun j₁ j₂ : ℕ ↦ Disjoint (toeplitzSublattice j₁) (toeplitzSublattice j₂)) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_iff]
  rintro i ⟨h₁, h₂⟩
  exact hne (h₁.symm.trans h₂)

/-- The Toeplitz sublattices $L_j$ ($j \ge 1$) partition $\mathbb{Z}$ (`main.tex:176–179`). -/
theorem iUnion_toeplitzSublattice :
    (⋃ j : ℕ, toeplitzSublattice (j + 1)) = Set.univ := by
  ext i
  simp only [Set.mem_iUnion, mem_toeplitzSublattice_iff, Set.mem_univ, iff_true]
  exact ⟨padicValNat 2 (3 * i + 2).natAbs, rfl⟩

/-- Divisibility characterization of $i \in L_j$ for $j \ge 1$: $i \in L_j$ if and only if
$2^{j-1} \mid (3i + 2)$ and $2^j \nmid (3i + 2)$. -/
theorem mem_toeplitzSublattice_iff_dvd {i : ℤ} {j : ℕ} (hj : 1 ≤ j) :
    i ∈ toeplitzSublattice j ↔
      ((2 : ℤ) ^ (j - 1) ∣ 3 * i + 2) ∧ ¬ ((2 : ℤ) ^ j ∣ 3 * i + 2) := by
  have hne : (3 * i + 2).natAbs ≠ 0 := three_mul_add_two_natAbs_ne_zero i
  rw [mem_toeplitzSublattice_iff, toeplitzLevel_def]
  have hj_eq : (padicValNat 2 (3 * i + 2).natAbs + 1 = j) ↔
      padicValNat 2 (3 * i + 2).natAbs = j - 1 := by omega
  have hdvd1 : ((2 : ℤ) ^ (j - 1) ∣ 3 * i + 2) ↔ 2 ^ (j - 1) ∣ (3 * i + 2).natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
    simp
  have hdvd2 : ((2 : ℤ) ^ j ∣ 3 * i + 2) ↔ 2 ^ j ∣ (3 * i + 2).natAbs := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow]
    simp
  rw [hj_eq, hdvd1, hdvd2, Nat.pow_dvd_iff_le_multiplicity (by decide) hne,
    Nat.pow_dvd_iff_le_multiplicity (by decide) hne, ← Nat.padicValNat_def]
  omega

/-- Shifting a site $i$ by any multiple of $2^n$ preserves `toeplitzLevel i` whenever
`toeplitzLevel i ≤ n`. -/
theorem toeplitzLevel_add_of_dvd {i s : ℤ} {n : ℕ}
    (hlev : toeplitzLevel i ≤ n) (hdvd : (2 : ℤ) ^ n ∣ s) :
    toeplitzLevel (i + s) = toeplitzLevel i := by
  set j := toeplitzLevel i
  have hj1 : 1 ≤ j := toeplitzLevel_pos i
  have hi : i ∈ toeplitzSublattice j := rfl
  rw [mem_toeplitzSublattice_iff_dvd hj1] at hi
  suffices hmem : i + s ∈ toeplitzSublattice j from hmem
  rw [mem_toeplitzSublattice_iff_dvd hj1]
  have heq : 3 * (i + s) + 2 = (3 * i + 2) + 3 * s := by ring
  rw [heq]
  have hdvd_j : (2 : ℤ) ^ j ∣ 3 * s :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hlev) (dvd_mul_of_dvd_right hdvd 3)
  have hdvd_jm1 : (2 : ℤ) ^ (j - 1) ∣ 3 * s :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdvd_j
  constructor
  · exact dvd_add hi.1 hdvd_jm1
  · intro h
    exact hi.2 ((dvd_add_left hdvd_j).mp h)

/-- Each Toeplitz sublattice $L_j$ is $2^j$-periodic (`main.tex:176–178`). -/
theorem mem_toeplitzSublattice_add_mul_two_pow_iff {i m : ℤ} {j : ℕ} :
    i ∈ toeplitzSublattice j ↔ i + m * (2 ^ j : ℤ) ∈ toeplitzSublattice j := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · constructor
    · intro h
      rw [mem_toeplitzSublattice_iff] at h ⊢
      rw [toeplitzLevel_add_of_dvd h.le (dvd_mul_left _ _), h]
    · intro h
      rw [mem_toeplitzSublattice_iff] at h ⊢
      have h' := toeplitzLevel_add_of_dvd (i := i + m * (2 ^ j : ℤ))
        (s := -m * (2 ^ j : ℤ)) h.le (dvd_mul_left _ _)
      have hcancel : i + m * (2 ^ j : ℤ) + -m * (2 ^ j : ℤ) = i := by ring
      rw [hcancel, h] at h'
      exact h'

/-- The Toeplitz period-doubling spin configuration $X_{\mathrm{To}} : \mathbb{Z} \to \{-1, 1\}$
defined by $X_{\mathrm{To}}(i) = (-1)^j$ for $i \in L_j$ (`main.tex:178`). -/
def toeplitzSpinSeq (i : ℤ) : ℤ :=
  (-1 : ℤ) ^ toeplitzLevel i

theorem toeplitzSpinSeq_def (i : ℤ) :
    toeplitzSpinSeq i = (-1 : ℤ) ^ toeplitzLevel i := by
  rfl

theorem toeplitzSpinSeq_of_mem_toeplitzSublattice {i : ℤ} {j : ℕ}
    (h : i ∈ toeplitzSublattice j) : toeplitzSpinSeq i = (-1 : ℤ) ^ j := by
  rw [toeplitzSpinSeq_def, h]

/-- The Boolean Toeplitz period-doubling particle configuration `toeplitzConfig : ℤ → Bool`,
taking value `true` (particle `1`) on $L_j$ for even $j$ and `false` (empty `-1`) on $L_j$ for
odd $j$ (`main.tex:178–179`). -/
def toeplitzConfig (i : ℤ) : Bool :=
  decide (Even (toeplitzLevel i))

theorem toeplitzConfig_def (i : ℤ) :
    toeplitzConfig i = decide (Even (toeplitzLevel i)) := by
  rfl

@[simp]
theorem toeplitzConfig_eq_true_iff (i : ℤ) :
    toeplitzConfig i = true ↔ Even (toeplitzLevel i) := by
  simp [toeplitzConfig]

@[simp]
theorem toeplitzConfig_eq_false_iff (i : ℤ) :
    toeplitzConfig i = false ↔ Odd (toeplitzLevel i) := by
  simp [toeplitzConfig, Nat.not_even_iff_odd]

/-- Mapping `toeplitzConfig` via `boolToSpin` recovers the spin sequence `toeplitzSpinSeq`
(`main.tex:176–178`). -/
@[simp]
theorem boolToSpin_toeplitzConfig (i : ℤ) :
    boolToSpin (toeplitzConfig i) = toeplitzSpinSeq i := by
  rw [boolToSpin_def, toeplitzConfig_def, toeplitzSpinSeq_def]
  by_cases h : Even (toeplitzLevel i)
  · simp [h, Even.neg_one_pow h]
  · have hodd : Odd (toeplitzLevel i) := Nat.not_even_iff_odd.mp h
    simp [h, Odd.neg_one_pow hodd]

/-- `toeplitzConfig` is a Toeplitz point in `SymbolicDynamics.FullShift.IsToeplitzPoint`
(`main.tex:175–178`). -/
theorem isToeplitzPoint_toeplitzConfig : IsToeplitzPoint toeplitzConfig := by
  rw [isToeplitzPoint_iff]
  intro i
  refine ⟨2 ^ toeplitzLevel i, Nat.pos_of_ne_zero (by positivity), fun m ↦ ?_⟩
  simp only [toeplitzConfig_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [toeplitzLevel_add_of_dvd le_rfl (dvd_mul_left _ _)]

/-- `toeplitzSpinSeq` is a Toeplitz point in `SymbolicDynamics.FullShift.IsToeplitzPoint`
(`main.tex:175–178`). -/
theorem isToeplitzPoint_toeplitzSpinSeq : IsToeplitzPoint toeplitzSpinSeq := by
  rw [isToeplitzPoint_iff]
  intro i
  refine ⟨2 ^ toeplitzLevel i, Nat.pos_of_ne_zero (by positivity), fun m ↦ ?_⟩
  simp only [toeplitzSpinSeq_def, Nat.cast_pow, Nat.cast_ofNat]
  rw [toeplitzLevel_add_of_dvd le_rfl (dvd_mul_left _ _)]

/-- Connection between `toeplitzConfig` and the canonical period-doubling sequence
`TauCeti.periodDoubling`: for every $n \in \mathbb{N}$,
`TauCeti.periodDoubling (3 * n + 1) = toeplitzConfig (n : ℤ)`. -/
theorem periodDoubling_three_mul_add_one (n : ℕ) :
    TauCeti.periodDoubling (3 * n + 1) = toeplitzConfig (n : ℤ) := by
  rw [TauCeti.periodDoubling_def, toeplitzConfig_def, toeplitzLevel_def]
  have hnat : (3 * (n : ℤ) + 2).natAbs = 3 * n + 1 + 1 := by omega
  rw [hnat]
  congr 1
  rw [propext Nat.even_add_one, propext Nat.not_even_iff]

/-- Explicit values of `toeplitzLevel` modulo $4$: odd sites have level $1$, sites congruent to
$0 \pmod 4$ have level $2$, and sites of the form $4q + 2$ have level `toeplitzLevel q + 2`. -/
theorem toeplitzLevel_two_mul_add_one (m : ℤ) :
    toeplitzLevel (2 * m + 1) = 1 := by
  have h1 : 1 ≤ (1 : ℕ) := le_rfl
  rw [← mem_toeplitzSublattice_iff, mem_toeplitzSublattice_iff_dvd h1]
  refine ⟨by simp, ?_⟩
  intro hdvd
  omega

theorem toeplitzLevel_four_mul (q : ℤ) :
    toeplitzLevel (4 * q) = 2 := by
  have h2 : 1 ≤ (2 : ℕ) := by omega
  rw [← mem_toeplitzSublattice_iff, mem_toeplitzSublattice_iff_dvd h2]
  refine ⟨⟨6 * q + 1, by ring⟩, ?_⟩
  intro hdvd
  omega

theorem toeplitzLevel_four_mul_add_two (q : ℤ) :
    toeplitzLevel (4 * q + 2) = toeplitzLevel q + 2 := by
  rw [toeplitzLevel_def, toeplitzLevel_def, Nat.padicValNat_def, Nat.padicValNat_def]
  have hEq : (3 * (4 * q + 2) + 2).natAbs = 2 ^ 2 * (3 * q + 2).natAbs := by
    have h1 : 3 * (4 * q + 2) + 2 = (4 : ℤ) * (3 * q + 2) := by ring
    rw [h1, Int.natAbs_mul]
    rfl
  rw [hEq, multiplicity_base_pow_mul one_lt_two (three_mul_add_two_natAbs_ne_zero q) 2]

@[simp]
theorem toeplitzConfig_two_mul_add_one (m : ℤ) :
    toeplitzConfig (2 * m + 1) = false := by
  simp [toeplitzConfig_def, toeplitzLevel_two_mul_add_one]

@[simp]
theorem toeplitzConfig_four_mul (q : ℤ) :
    toeplitzConfig (4 * q) = true := by
  simp [toeplitzConfig_def, toeplitzLevel_four_mul]

@[simp]
theorem toeplitzConfig_four_mul_add_two (q : ℤ) :
    toeplitzConfig (4 * q + 2) = toeplitzConfig q := by
  simp [toeplitzConfig_def, toeplitzLevel_four_mul_add_two, Nat.even_add]

/-- For every positive period $p > 0$, there exists a site $i \in \mathbb{Z}$ where
`toeplitzConfig (i + p) ≠ toeplitzConfig i` (`main.tex:179`). -/
theorem exists_ne_add_period_toeplitzConfig (p : ℕ) (hp : 0 < p) :
    ∃ i : ℤ, toeplitzConfig (i + (p : ℤ)) ≠ toeplitzConfig i := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    rcases Nat.even_or_odd p with ⟨k, rfl⟩ | hodd
    · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm_pos : 0 < m := by omega
        have hm_lt : m < m + m + (m + m) := by omega
        rcases ih m hm_lt hm_pos with ⟨q, hq⟩
        refine ⟨4 * q + 2, ?_⟩
        have hshift : (4 * q + 2 : ℤ) + ((m + m + (m + m) : ℕ) : ℤ) =
            4 * (q + (m : ℤ)) + 2 := by
          push_cast
          ring
        rw [hshift, toeplitzConfig_four_mul_add_two, toeplitzConfig_four_mul_add_two]
        exact hq
      · refine ⟨4 * (1 - (m : ℤ)), ?_⟩
        have hshift : 4 * (1 - (m : ℤ)) + ((2 * m + 1 + (2 * m + 1) : ℕ) : ℤ) =
            4 * 1 + 2 := by
          push_cast
          ring
        have h1 : toeplitzConfig 1 = false := by simpa using toeplitzConfig_two_mul_add_one 0
        rw [hshift, toeplitzConfig_four_mul_add_two, toeplitzConfig_four_mul, h1]
        decide
    · refine ⟨0, ?_⟩
      rcases hodd with ⟨m, rfl⟩
      have h0 : toeplitzConfig 0 = true := by simpa using toeplitzConfig_four_mul 0
      have h1 : toeplitzConfig ((0 : ℤ) + ((2 * m + 1 : ℕ) : ℤ)) = false := by
        simp [toeplitzConfig_two_mul_add_one]
      rw [h0, h1]
      decide

/-- The Toeplitz period-doubling configuration is non-periodic (`main.tex:179`). -/
theorem not_isPeriodicBiInfinite_toeplitzConfig :
    ¬ InfiniteWord.IsPeriodicBiInfinite toeplitzConfig := by
  rintro ⟨p, hp, hper⟩
  rcases exists_ne_add_period_toeplitzConfig p hp with ⟨i, hi⟩
  exact hi (hper i)

private theorem biSlice_singleton_true_iff (X : ℤ → Bool) (n : ℤ) :
    biSlice X n [true].length = [true] ↔ X n = true := by
  rw [biSlice_def]
  constructor
  · intro h
    have h0 := congrArg (fun l : List Bool ↦ l[0]?) h
    simpa using h0
  · intro h
    apply List.ext_getElem?
    intro i
    rcases i with _ | i
    · simp [h]
    · simp

private theorem symmWordCount_singleton_true (X : ℤ → Bool) (N : ℕ) :
    symmWordCount X [true] N =
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ X n = true)).card := by
  rw [symmWordCount_def]
  congr 1
  refine Finset.filter_congr fun n _ ↦ biSlice_singleton_true_iff X n

private theorem symmWordCount_toeplitzConfig_step (N : ℕ) :
    2 * (N / 4) + symmWordCount toeplitzConfig [true] (N / 4) ≤
        symmWordCount toeplitzConfig [true] N ∧
      symmWordCount toeplitzConfig [true] N ≤
        2 * (N / 4) + 2 + symmWordCount toeplitzConfig [true] (N / 4) := by
  set M : ℕ := N / 4
  have hM1 : 4 * M ≤ N := Nat.mul_div_le N 4
  have hM2 : N < 4 * M + 4 := by
    have : N % 4 < 4 := Nat.mod_lt N (by decide)
    have : 4 * (N / 4) + N % 4 = N := Nat.div_add_mod N 4
    omega
  set S := (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ toeplitzConfig n = true)
  set SM := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter (fun q : ℤ ↦ toeplitzConfig q = true)
  rw [symmWordCount_singleton_true, symmWordCount_singleton_true]
  change 2 * M + SM.card ≤ S.card ∧ S.card ≤ 2 * M + 2 + SM.card
  set S₀ := S.filter (fun n : ℤ ↦ n % 4 = 0)
  set S₂ := S.filter (fun n : ℤ ↦ ¬ (n % 4 = 0))
  have hsplit : S.card = S₀.card + S₂.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hS₀_eq : S₀ = (Finset.Icc (-(M : ℤ)) (M : ℤ)).image (fun q : ℤ ↦ 4 * q) := by
    ext n
    simp only [S₀, S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · intro h
      have hn1 : -(N : ℤ) ≤ n := h.1.1.1
      have hn2 : n ≤ (N : ℤ) := h.1.1.2
      have hmod : n % 4 = 0 := h.2
      refine ⟨n / 4, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      refine ⟨⟨⟨by omega, by omega⟩, toeplitzConfig_four_mul q⟩, by omega⟩
  have hS₀_card : S₀.card = 2 * M + 1 := by
    rw [hS₀_eq, Finset.card_image_of_injective _ (fun a b (h : 4 * a = 4 * b) ↦ by omega),
      Int.card_Icc]
    omega
  have hinj : Function.Injective (fun q : ℤ ↦ 4 * q + 2) :=
    fun a b (h : 4 * a + 2 = 4 * b + 2) ↦ by omega
  have hS₂_sub1 : S₂ ⊆ (insert (-(M : ℤ) - 1) SM).image (fun q : ℤ ↦ 4 * q + 2) := by
    intro n hn
    have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
    have hmod0 : ¬ (n % 4 = 0) := (Finset.mem_filter.mp hn).2
    have hn1 : -(N : ℤ) ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).1
    have hn2 : n ≤ (N : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnS).1).2
    have hcfg : toeplitzConfig n = true := (Finset.mem_filter.mp hnS).2
    have hmod2 : n % 4 = 2 := by
      by_contra hne2
      have hodd : n = 2 * (n / 2) + 1 := by omega
      rw [hodd, toeplitzConfig_two_mul_add_one] at hcfg
      exact Bool.false_ne_true hcfg
    have hn_eq : 4 * (n / 4) + 2 = n := by omega
    have hq_cfg : toeplitzConfig (n / 4) = true := by
      rw [← toeplitzConfig_four_mul_add_two (n / 4), hn_eq, hcfg]
    rw [Finset.mem_image]
    refine ⟨n / 4, ?_, hn_eq⟩
    rw [Finset.mem_insert]
    by_cases hq : n / 4 = -(M : ℤ) - 1
    · exact Or.inl hq
    · right
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hq_cfg⟩
  have hS₂_upper : S₂.card ≤ SM.card + 1 := by
    calc S₂.card
        ≤ ((insert (-(M : ℤ) - 1) SM).image (fun q : ℤ ↦ 4 * q + 2)).card :=
          Finset.card_le_card hS₂_sub1
      _ = (insert (-(M : ℤ) - 1) SM).card := Finset.card_image_of_injective _ hinj
      _ ≤ SM.card + 1 := Finset.card_insert_le _ _
  have hS₂_sub2 : (SM.erase (M : ℤ)).image (fun q : ℤ ↦ 4 * q + 2) ⊆ S₂ := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
    have hq_ne : q ≠ (M : ℤ) := (Finset.mem_erase.mp hq).1
    have hq_SM : q ∈ SM := (Finset.mem_erase.mp hq).2
    have hq1 : -(M : ℤ) ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_SM).1).1
    have hq2 : q ≤ (M : ℤ) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_SM).1).2
    have hcfg : toeplitzConfig q = true := (Finset.mem_filter.mp hq_SM).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ?_⟩, by omega⟩
    rw [toeplitzConfig_four_mul_add_two, hcfg]
  have hS₂_lower : SM.card - 1 ≤ S₂.card := by
    calc SM.card - 1
        ≤ (SM.erase (M : ℤ)).card := Finset.pred_card_le_card_erase
      _ = ((SM.erase (M : ℤ)).image (fun q : ℤ ↦ 4 * q + 2)).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ S₂.card := Finset.card_le_card hS₂_sub2
  omega

private theorem symmWordCount_toeplitzConfig_err_step (N : ℕ) :
    |(symmWordCount toeplitzConfig [true] N : ℝ) - 2 * (N : ℝ) / 3| ≤
      |(symmWordCount toeplitzConfig [true] (N / 4) : ℝ) - 2 * ((N / 4 : ℕ) : ℝ) / 3| + 2 := by
  have hstep := symmWordCount_toeplitzConfig_step N
  have h1 : 2 * ((N / 4 : ℕ) : ℝ) + (symmWordCount toeplitzConfig [true] (N / 4) : ℝ) ≤
      (symmWordCount toeplitzConfig [true] N : ℝ) := by
    exact_mod_cast hstep.1
  have h2 : (symmWordCount toeplitzConfig [true] N : ℝ) ≤
      2 * ((N / 4 : ℕ) : ℝ) + 2 + (symmWordCount toeplitzConfig [true] (N / 4) : ℝ) := by
    exact_mod_cast hstep.2
  have hdiv1 : 4 * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.mul_div_le N 4
  have hdiv2 : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by
    have hlt : N ≤ 4 * (N / 4) + 3 := by
      have : N % 4 < 4 := Nat.mod_lt N (by decide)
      have : 4 * (N / 4) + N % 4 = N := Nat.div_add_mod N 4
      omega
    exact_mod_cast hlt
  rw [abs_le]
  constructor
  · have h3 := neg_abs_le ((symmWordCount toeplitzConfig [true] (N / 4) : ℝ) -
      2 * ((N / 4 : ℕ) : ℝ) / 3)
    linarith
  · have h3 := le_abs_self ((symmWordCount toeplitzConfig [true] (N / 4) : ℝ) -
      2 * ((N / 4 : ℕ) : ℝ) / 3)
    linarith

private theorem symmWordCount_toeplitzConfig_err_bound (K N : ℕ) :
    |(symmWordCount toeplitzConfig [true] N : ℝ) - 2 * (N : ℝ) / 3| ≤
      2 * (N : ℝ) / (4 : ℝ) ^ K + 2 * (K : ℝ) + 1 := by
  induction K generalizing N with
  | zero =>
    have h0 : 0 ≤ (symmWordCount toeplitzConfig [true] N : ℝ) := Nat.cast_nonneg _
    have hle : (symmWordCount toeplitzConfig [true] N : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      exact_mod_cast symmWordCount_le toeplitzConfig [true] N
    simp only [pow_zero, div_one, Nat.cast_zero, mul_zero, add_zero]
    rw [abs_le]
    constructor <;> linarith
  | succ K ih =>
    have hstep := symmWordCount_toeplitzConfig_err_step N
    have hih := ih (N / 4)
    have hdiv : ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) / 4 := by
      have hmul : 4 * ((N / 4 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N 4
      linarith
    have hpow_pos : (0 : ℝ) < (4 : ℝ) ^ K := by positivity
    have hfrac : 2 * ((N / 4 : ℕ) : ℝ) / (4 : ℝ) ^ K ≤ 2 * (N : ℝ) / (4 : ℝ) ^ (K + 1) := by
      rw [pow_succ', ← div_div]
      have h2 : 2 * ((N / 4 : ℕ) : ℝ) ≤ 2 * (N : ℝ) / 4 := by linarith
      exact div_le_div_of_nonneg_right h2 hpow_pos.le
    push_cast
    linarith

/-- The asymptotic particle density of `toeplitzConfig` is equal to $1 / 3$ (`main.tex:183`). -/
theorem hasWordFrequency_toeplitzConfig_singleton_true :
    HasWordFrequency toeplitzConfig [true] (1 / 3 : ℝ) := by
  rw [hasWordFrequency_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 / 4 : ℝ) ^ K < ε / 2 :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
  have hK' : 1 / (4 : ℝ) ^ K < ε / 2 := by simpa using hK
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (K : ℝ) + 1) / ε + 1)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h0 : (0 : ℝ) ≤ (2 * (K : ℝ) + 1) / ε := by positivity
    have h1 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by linarith) (Nat.cast_le.mpr hN)
    linarith
  rw [Real.dist_eq]
  have hrew : (symmWordCount toeplitzConfig [true] N : ℝ) / (2 * (N : ℝ)) - 1 / 3 =
      ((symmWordCount toeplitzConfig [true] N : ℝ) - 2 * (N : ℝ) / 3) / (2 * (N : ℝ)) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
  have herr := symmWordCount_toeplitzConfig_err_bound K N
  have hdiv : |(symmWordCount toeplitzConfig [true] N : ℝ) - 2 * (N : ℝ) / 3| / (2 * (N : ℝ)) ≤
      1 / (4 : ℝ) ^ K + (2 * (K : ℝ) + 1) / (2 * (N : ℝ)) := by
    calc |(symmWordCount toeplitzConfig [true] N : ℝ) - 2 * (N : ℝ) / 3| / (2 * (N : ℝ))
        ≤ (2 * (N : ℝ) / (4 : ℝ) ^ K + 2 * (K : ℝ) + 1) / (2 * (N : ℝ)) :=
          div_le_div_of_nonneg_right herr (by positivity)
      _ = 1 / (4 : ℝ) ^ K + (2 * (K : ℝ) + 1) / (2 * (N : ℝ)) := by
          have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
          field_simp
          ring
  have htail : (2 * (K : ℝ) + 1) / (2 * (N : ℝ)) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hN_gt : (2 * (K : ℝ) + 1) / ε + 1 < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hN)
    have hmul : 2 * (K : ℝ) + 1 < ε * (N : ℝ) := by
      have := (div_lt_iff₀ hε).mp (by linarith : (2 * (K : ℝ) + 1) / ε < (N : ℝ))
      linarith
    linarith
  linarith

/-! ### 2. Explicit Alignment of Even Sublattices $L_{2k}$, Recurrence $n_{k-1} = 4 n_k - 2$,
and Shift Fluctuations -/

private theorem one_le_four_pow (k : ℕ) : 1 ≤ 4 ^ k :=
  Nat.one_le_pow k 4 (by decide)

private theorem three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 4 ^ k := one_le_four_pow k
    have hrew : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
      rw [pow_succ']
      omega
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) dvd_rfl

private theorem three_dvd_four_pow_add_two (k : ℕ) : 3 ∣ 4 ^ k + 2 := by
  have h1 : 1 ≤ 4 ^ k := one_le_four_pow k
  have hrew : 4 ^ k + 2 = (4 ^ k - 1) + 3 := by omega
  rw [hrew]
  exact dvd_add (three_dvd_four_pow_sub_one k) dvd_rfl

private theorem four_pow_dvd_of_dvd_three_mul {k : ℕ} {x : ℤ}
    (h : (4 ^ k : ℤ) ∣ 3 * x) : (4 ^ k : ℤ) ∣ x := by
  rcases three_dvd_four_pow_sub_one k with ⟨u, hu⟩
  have h1 : 1 ≤ 4 ^ k := one_le_four_pow k
  have hnat : 4 ^ k = 3 * u + 1 := by omega
  have hu_int : (4 ^ k : ℤ) - 3 * (u : ℤ) = 1 := by
    have hcast : ((4 ^ k : ℕ) : ℤ) = ((3 * u + 1 : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hcast
    linarith
  have hx : x = (4 ^ k : ℤ) * x - (u : ℤ) * (3 * x) := by
    calc x = ((4 ^ k : ℤ) - 3 * (u : ℤ)) * x := by rw [hu_int, one_mul]
      _ = (4 ^ k : ℤ) * x - (u : ℤ) * (3 * x) := by ring
  rw [hx]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

/-- The initial alignment offset $s_k = \sum_{r=0}^{k-1} 2 \cdot 4^r = \frac{2(4^k - 1)}{3}$
marking the first site of $W$ in $L_{2k+2}$ (`main.tex:186–187`). -/
def toeplitzOffset (k : ℕ) : ℕ :=
  2 * (4 ^ k - 1) / 3

theorem toeplitzOffset_def (k : ℕ) :
    toeplitzOffset k = 2 * (4 ^ k - 1) / 3 := by
  rfl

@[simp]
theorem toeplitzOffset_zero : toeplitzOffset 0 = 0 := by
  rfl

theorem three_mul_toeplitzOffset (k : ℕ) :
    3 * toeplitzOffset k = 2 * (4 ^ k - 1) := by
  rw [toeplitzOffset_def]
  rcases three_dvd_four_pow_sub_one k with ⟨m, hm⟩
  omega

theorem three_mul_toeplitzOffset_add_two (k : ℕ) :
    3 * (toeplitzOffset k : ℤ) + 2 = (2 : ℤ) ^ (2 * k + 1) := by
  have hnat : 3 * toeplitzOffset k + 2 = 2 ^ (2 * k + 1) := by
    have h1 := three_mul_toeplitzOffset k
    have h2 : 1 ≤ 4 ^ k := one_le_four_pow k
    have h3 : 2 * 4 ^ k = 2 ^ (2 * k + 1) := by
      calc 2 * 4 ^ k = 2 * (2 ^ 2) ^ k := by rfl
        _ = 2 ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ']
    omega
  exact_mod_cast hnat

theorem toeplitzLevel_toeplitzOffset (k : ℕ) :
    toeplitzLevel (toeplitzOffset k : ℤ) = 2 * (k + 1) := by
  rw [toeplitzLevel_def, three_mul_toeplitzOffset_add_two, Nat.padicValNat_def]
  have hnat : ((2 : ℤ) ^ (2 * k + 1)).natAbs = 2 ^ (2 * k + 1) := by simp
  rw [hnat, multiplicity_base_pow one_lt_two (2 * k + 1)]
  omega

/-- The offset `toeplitzOffset k` belongs to the even sublattice $L_{2k+2}$ (`main.tex:186–187`). -/
theorem toeplitzOffset_mem_toeplitzSublattice (k : ℕ) :
    (toeplitzOffset k : ℤ) ∈ toeplitzSublattice (2 * (k + 1)) :=
  toeplitzLevel_toeplitzOffset k

@[simp]
theorem toeplitzConfig_toeplitzOffset (k : ℕ) :
    toeplitzConfig (toeplitzOffset k : ℤ) = true := by
  simp [toeplitzConfig_def, toeplitzLevel_toeplitzOffset]

/-- Exact arithmetic-progression characterization of the even sublattice $L_{2k}$ ($k \ge 1$):
a site $i \in \mathbb{Z}$ belongs to $L_{2k}$ if and only if $4^k$ divides
$i - \mathrm{toeplitzOffset}(k - 1)$. -/
theorem mem_toeplitzSublattice_two_mul_iff {i : ℤ} {k : ℕ} (hk : 1 ≤ k) :
    i ∈ toeplitzSublattice (2 * k) ↔ (4 ^ k : ℤ) ∣ i - (toeplitzOffset (k - 1) : ℤ) := by
  set s : ℤ := (toeplitzOffset (k - 1) : ℤ)
  have hs : 3 * s + 2 = (2 : ℤ) ^ (2 * k - 1) := by
    have h0 := three_mul_toeplitzOffset_add_two (k - 1)
    have hexp : 2 * (k - 1) + 1 = 2 * k - 1 := by omega
    simpa [s, hexp] using h0
  have hpow : (4 ^ k : ℤ) = (2 : ℤ) ^ (2 * k - 1) * 2 := by
    have hnat : 4 ^ k = 2 ^ (2 * k - 1) * 2 := by
      calc 4 ^ k = (2 ^ 2) ^ k := by rfl
        _ = 2 ^ (2 * k) := by rw [← pow_mul]
        _ = 2 ^ (2 * k - 1 + 1) := by congr 1; omega
        _ = 2 ^ (2 * k - 1) * 2 := by rw [pow_succ]
    exact_mod_cast hnat
  have hpow2 : (2 : ℤ) ^ (2 * k) = (2 : ℤ) ^ (2 * k - 1) * 2 := by
    have hnat : 2 ^ (2 * k) = 2 ^ (2 * k - 1) * 2 := by
      calc 2 ^ (2 * k) = 2 ^ (2 * k - 1 + 1) := by congr 1; omega
        _ = 2 ^ (2 * k - 1) * 2 := by rw [pow_succ]
    exact_mod_cast hnat
  have hdecomp : 3 * i + 2 = 3 * (i - s) + (2 : ℤ) ^ (2 * k - 1) := by
    calc 3 * i + 2 = 3 * (i - s) + (3 * s + 2) := by ring
      _ = 3 * (i - s) + (2 : ℤ) ^ (2 * k - 1) := by rw [hs]
  rw [mem_toeplitzSublattice_iff_dvd (by omega : 1 ≤ 2 * k), hdecomp]
  constructor
  · rintro ⟨h1, h2⟩
    have hdvd3 : (2 : ℤ) ^ (2 * k - 1) ∣ 3 * (i - s) :=
      (dvd_add_self_right.mp h1)
    rcases hdvd3 with ⟨m, hm⟩
    have hm_even : (2 : ℤ) ∣ m := by
      by_contra hnot
      obtain ⟨r, hr⟩ : ∃ r : ℤ, m = 2 * r + 1 := ⟨m / 2, by omega⟩
      apply h2
      refine ⟨r + 1, ?_⟩
      rw [hm, hr, hpow2]
      ring
    rcases hm_even with ⟨q, rfl⟩
    apply four_pow_dvd_of_dvd_three_mul
    refine ⟨q, ?_⟩
    rw [hm, hpow]
    ring
  · rintro ⟨q, hq⟩
    have h3 : 3 * (i - s) + (2 : ℤ) ^ (2 * k - 1) =
        (2 : ℤ) ^ (2 * k - 1) * (6 * q + 1) := by
      rw [hq, hpow]
      ring
    rw [h3]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rw [hpow2]
    intro hdvd
    have hne : (2 : ℤ) ^ (2 * k - 1) ≠ 0 := by positivity
    have h2 : (2 : ℤ) ∣ 6 * q + 1 := (mul_dvd_mul_iff_left hne).mp hdvd
    omega

/-- The span $\lvert W\rvert = 2(2 + 8 + \dots + 2 \cdot 4^{K-1}) = \frac{4}{3}(4^K - 1)$ of the
alignment segment $W$ (`main.tex:189`). -/
def toeplitzSegmentSpan (K : ℕ) : ℕ :=
  4 * (4 ^ K - 1) / 3

theorem toeplitzSegmentSpan_def (K : ℕ) :
    toeplitzSegmentSpan K = 4 * (4 ^ K - 1) / 3 := by
  rfl

theorem three_mul_toeplitzSegmentSpan (K : ℕ) :
    3 * toeplitzSegmentSpan K = 4 ^ (K + 1) - 4 := by
  rw [toeplitzSegmentSpan_def, pow_succ']
  rcases three_dvd_four_pow_sub_one K with ⟨m, hm⟩
  omega

/-- The inclusive number of lattice sites $\frac{4}{3}(4^K - 1) + 1$ in the segment
$W = [0, \mathrm{toeplitzSegmentSpan}(K)] \subset \mathbb{Z}$ (`main.tex:186–192`). -/
def toeplitzSegmentLength (K : ℕ) : ℕ :=
  toeplitzSegmentSpan K + 1

theorem toeplitzSegmentLength_def (K : ℕ) :
    toeplitzSegmentLength K = toeplitzSegmentSpan K + 1 := by
  rfl

theorem three_mul_toeplitzSegmentLength (K : ℕ) :
    3 * toeplitzSegmentLength K = 4 ^ (K + 1) - 1 := by
  have h1 := three_mul_toeplitzSegmentSpan K
  have h2 : 4 ≤ 4 ^ (K + 1) := by
    rw [pow_succ']
    have := one_le_four_pow K
    omega
  rw [toeplitzSegmentLength_def]
  omega

/-- The sublattice particle count $n_k = \frac{4^{K + 1 - k} + 2}{3}$ of $X_{\mathrm{To}}$ on
$L_{2k} \cap W$ for $1 \le k \le K$ (`main.tex:191–192`). -/
def toeplitzLevelCount (K k : ℕ) : ℕ :=
  (4 ^ (K + 1 - k) + 2) / 3

theorem toeplitzLevelCount_def (K k : ℕ) :
    toeplitzLevelCount K k = (4 ^ (K + 1 - k) + 2) / 3 := by
  rfl

theorem three_mul_toeplitzLevelCount (K k : ℕ) :
    3 * toeplitzLevelCount K k = 4 ^ (K + 1 - k) + 2 := by
  rw [toeplitzLevelCount_def]
  rcases three_dvd_four_pow_add_two (K + 1 - k) with ⟨m, hm⟩
  omega

/-- At the top scale $k = K = m / 2$, the sublattice particle count satisfies $n_{m/2} = 2$
(`main.tex:192`). -/
@[simp]
theorem toeplitzLevelCount_self (K : ℕ) :
    toeplitzLevelCount K K = 2 := by
  have h := three_mul_toeplitzLevelCount K K
  rw [Nat.add_sub_cancel_left] at h
  omega

/-- The sublattice particle counts satisfy the downward recurrence $n_{k-1} = 4 n_k - 2$ for
$1 \le k \le K$ (`main.tex:192`). -/
theorem toeplitzLevelCount_sub_one {K k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    toeplitzLevelCount K (k - 1) = 4 * toeplitzLevelCount K k - 2 := by
  have h1 := three_mul_toeplitzLevelCount K (k - 1)
  have h2 := three_mul_toeplitzLevelCount K k
  have hexp : K + 1 - (k - 1) = (K + 1 - k) + 1 := by omega
  rw [hexp, pow_succ'] at h1
  omega

/-- For every $1 \le k \le K$, the number of sites in $W = [0, \mathrm{toeplitzSegmentLength}(K))$
belonging to the even sublattice $L_{2k}$ equals `toeplitzLevelCount K k` (`main.tex:191–192`). -/
theorem card_filter_mem_toeplitzSublattice_segment (K k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    ((Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ (j : ℤ) ∈ toeplitzSublattice (2 * k))).card = toeplitzLevelCount K k := by
  set s := toeplitzOffset (k - 1)
  set N := toeplitzLevelCount K k
  have hs3 : 3 * s = 2 * (4 ^ (k - 1) - 1) := three_mul_toeplitzOffset (k - 1)
  have hpow_k : 4 ^ k = 4 * 4 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hpow_pos : 1 ≤ 4 ^ (k - 1) := one_le_four_pow (k - 1)
  have hs_lt : s < 4 ^ k := by omega
  have hN3 : 3 * N = 4 ^ (K + 1 - k) + 2 := three_mul_toeplitzLevelCount K k
  have hL3 : 3 * toeplitzSegmentLength K = 4 ^ (K + 1) - 1 := three_mul_toeplitzSegmentLength K
  have hpow_K : 4 ^ (K + 1 - k) * 4 ^ k = 4 ^ (K + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hset : (Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ (j : ℤ) ∈ toeplitzSublattice (2 * k)) =
      (Finset.range N).image (fun m : ℕ ↦ s + m * 4 ^ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      mem_toeplitzSublattice_two_mul_iff hk1]
    constructor
    · rintro ⟨hj, ⟨q, hq⟩⟩
      have hq_nonneg : 0 ≤ q := by
        by_contra hlt
        have hle : q ≤ -1 := by omega
        have hmul : (4 ^ k : ℤ) * q ≤ -(4 ^ k : ℤ) := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ (4 ^ k : ℤ))
          linarith
        have hs_lt_int : (s : ℤ) < (4 ^ k : ℤ) := by exact_mod_cast hs_lt
        linarith
      lift q to ℕ using hq_nonneg
      have hj_eq : j = s + q * 4 ^ k := by
        have hcast : (j : ℤ) = ((s + q * 4 ^ k : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast hcast
      refine ⟨q, ?_, hj_eq.symm⟩
      by_contra hqN
      have hq_ge : N ≤ q := by omega
      have h3q : 4 ^ (K + 1 - k) + 2 ≤ 3 * q := by omega
      have hmul := Nat.mul_le_mul_right (4 ^ k) h3q
      rw [right_distrib, hpow_K] at hmul
      have h3qm : (3 * q) * 4 ^ k = 3 * (q * 4 ^ k) := by ring
      omega
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, ⟨(m : ℤ), by push_cast; ring⟩⟩
      have h3m : 3 * m + 1 ≤ 4 ^ (K + 1 - k) := by omega
      have hmul := Nat.mul_le_mul_right (4 ^ k) h3m
      rw [right_distrib, one_mul, hpow_K] at hmul
      have h3mm : (3 * m) * 4 ^ k = 3 * (m * 4 ^ k) := by ring
      omega
  rw [hset, Finset.card_image_of_injective]
  · exact Finset.card_range N
  · intro a b hab
    dsimp only at hab
    have h4k : 0 < 4 ^ k := by positivity
    exact Nat.eq_of_mul_eq_mul_right h4k (Nat.add_left_cancel hab)

/-- The shift $a_{n_0} = \frac{4^K + 2 \cdot 4^{n_0}}{3}$ aligning sublattices $L_j$ ($j \le 2 n_0$)
between $W$ and $V = W + a_{n_0}$ (`main.tex:195, 210–211`). -/
def toeplitzShift (K n₀ : ℕ) : ℤ :=
  ((4 ^ K + 2 * 4 ^ n₀) / 3 : ℕ)

theorem toeplitzShift_def (K n₀ : ℕ) :
    toeplitzShift K n₀ = ((4 ^ K + 2 * 4 ^ n₀) / 3 : ℕ) := by
  rfl

private theorem three_dvd_four_pow_add_two_mul_four_pow (K n₀ : ℕ) :
    3 ∣ 4 ^ K + 2 * 4 ^ n₀ := by
  rcases three_dvd_four_pow_sub_one K with ⟨a, ha⟩
  rcases three_dvd_four_pow_sub_one n₀ with ⟨b, hb⟩
  have h1 := one_le_four_pow K
  have h2 := one_le_four_pow n₀
  refine ⟨a + 2 * b + 1, ?_⟩
  omega

theorem three_mul_toeplitzShift (K n₀ : ℕ) :
    3 * toeplitzShift K n₀ = (4 ^ K + 2 * 4 ^ n₀ : ℤ) := by
  rw [toeplitzShift_def]
  rcases three_dvd_four_pow_add_two_mul_four_pow K n₀ with ⟨m, hm⟩
  have hnat : 3 * ((4 ^ K + 2 * 4 ^ n₀) / 3) = 4 ^ K + 2 * 4 ^ n₀ := by omega
  exact_mod_cast hnat

/-- For $n_0 \le K$, $4^{n_0} = 2^{2 n_0}$ divides `toeplitzShift K n₀`
(`main.tex:195, 210–211`). -/
theorem four_pow_dvd_toeplitzShift {K n₀ : ℕ} (hn₀ : n₀ ≤ K) :
    (4 ^ n₀ : ℤ) ∣ toeplitzShift K n₀ := by
  apply four_pow_dvd_of_dvd_three_mul
  rw [three_mul_toeplitzShift]
  refine ⟨(4 : ℤ) ^ (K - n₀) + 2, ?_⟩
  have hpow : (4 : ℤ) ^ K = (4 : ℤ) ^ n₀ * (4 : ℤ) ^ (K - n₀) := by
    rw [← pow_add, Nat.add_sub_of_le hn₀]
  rw [hpow]
  ring

/-- Shifting by `toeplitzShift K n₀` preserves `toeplitzLevel i` for every site $i$ in a sublattice
$L_j$ with $j \le 2 n_0$ (`main.tex:210–211`). -/
theorem toeplitzLevel_add_toeplitzShift {K n₀ : ℕ} {i : ℤ}
    (hn₀ : n₀ ≤ K) (hlev : toeplitzLevel i ≤ 2 * n₀) :
    toeplitzLevel (i + toeplitzShift K n₀) = toeplitzLevel i := by
  apply toeplitzLevel_add_of_dvd hlev
  have hpow : (2 : ℤ) ^ (2 * n₀) = (4 ^ n₀ : ℤ) := by
    calc (2 : ℤ) ^ (2 * n₀) = ((2 ^ 2 : ℤ) ^ n₀) := by rw [pow_mul]
      _ = (4 ^ n₀ : ℤ) := by norm_num
  rw [hpow]
  exact four_pow_dvd_toeplitzShift hn₀

/-- For $1 \le k \le n_0 \le K$, the number of sites in the shifted segment
$V = [a, a + L)$ (with $a = \mathrm{toeplitzShift}(K, n_0)$ and
$L = \mathrm{toeplitzSegmentLength}(K)$) belonging to $L_{2k}$ equals `toeplitzLevelCount K k`
(`main.tex:210–211`). -/
theorem card_filter_mem_toeplitzSublattice_shifted_le (K n₀ k : ℕ)
    (hn₀ : n₀ ≤ K) (hk1 : 1 ≤ k) (hkn₀ : k ≤ n₀) :
    ((Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card =
      toeplitzLevelCount K k := by
  rw [← card_filter_mem_toeplitzSublattice_segment K k hk1 (hkn₀.trans hn₀)]
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  rw [mem_toeplitzSublattice_iff, mem_toeplitzSublattice_iff, add_comm (toeplitzShift K n₀)]
  constructor
  · intro h
    have h' := toeplitzLevel_add_of_dvd (i := (j : ℤ) + toeplitzShift K n₀)
      (s := -toeplitzShift K n₀) (n := 2 * n₀) (by omega) ?_
    · have hcancel : (j : ℤ) + toeplitzShift K n₀ + -toeplitzShift K n₀ = (j : ℤ) := by ring
      rw [hcancel, h] at h'
      exact h'
    · have hpow : (2 : ℤ) ^ (2 * n₀) = (4 ^ n₀ : ℤ) := by
        calc (2 : ℤ) ^ (2 * n₀) = ((2 ^ 2 : ℤ) ^ n₀) := by rw [pow_mul]
          _ = (4 ^ n₀ : ℤ) := by norm_num
      rw [hpow]
      exact (four_pow_dvd_toeplitzShift hn₀).neg_right
  · intro h
    rw [toeplitzLevel_add_toeplitzShift hn₀ (by omega), h]

/-- For $n_0 < k \le K$, the number of sites in the shifted segment
$V = [a, a + L)$ (with $a = \mathrm{toeplitzShift}(K, n_0)$ and
$L = \mathrm{toeplitzSegmentLength}(K)$) belonging to $L_{2k}$ is `toeplitzLevelCount K k - 1`,
decreasing by $1$ on each even sublattice above $2 n_0$ (`main.tex:196, 211`). -/
theorem card_filter_mem_toeplitzSublattice_shifted_gt (K n₀ k : ℕ)
    (hn₀k : n₀ < k) (hkK : k ≤ K) :
    ((Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card =
      toeplitzLevelCount K k - 1 := by
  have hk1 : 1 ≤ k := by omega
  set r : ℕ := (2 * 4 ^ k + 2 * 4 ^ (k - 1) - 2 * 4 ^ n₀ - 2) / 3
  have hpow_k : 4 ^ k = 4 * 4 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
  have hpow_n0_le : 4 ^ n₀ ≤ 4 ^ (k - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpow_pos : 1 ≤ 4 ^ n₀ := one_le_four_pow n₀
  have hr3 : 3 * r = 2 * 4 ^ k + 2 * 4 ^ (k - 1) - 2 * 4 ^ n₀ - 2 := by
    rcases three_dvd_four_pow_sub_one k with ⟨a, ha⟩
    rcases three_dvd_four_pow_sub_one (k - 1) with ⟨b, hb⟩
    rcases three_dvd_four_pow_sub_one n₀ with ⟨c, hc⟩
    have h1 := one_le_four_pow k
    have h2 := one_le_four_pow (k - 1)
    dsimp [r]
    omega
  have hr_lt : r < 4 ^ k := by omega
  have hshift_r : (4 ^ k : ℤ) ∣
      toeplitzShift K n₀ + (r : ℤ) - (toeplitzOffset (k - 1) : ℤ) := by
    apply four_pow_dvd_of_dvd_three_mul
    have h1 := three_mul_toeplitzShift K n₀
    have h2 := three_mul_toeplitzOffset (k - 1)
    have h2_int : (3 : ℤ) * (toeplitzOffset (k - 1) : ℤ) =
        2 * (4 : ℤ) ^ (k - 1) - 2 := by
      have hpos : 1 ≤ 4 ^ (k - 1) := one_le_four_pow (k - 1)
      have hcast : ((3 * toeplitzOffset (k - 1) + 2 : ℕ) : ℤ) =
          ((2 * 4 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast (by omega :
            3 * toeplitzOffset (k - 1) + 2 = 2 * 4 ^ (k - 1))
      push_cast at hcast
      linarith
    have hr_int : (3 : ℤ) * (r : ℤ) =
        2 * (4 : ℤ) ^ k + 2 * (4 : ℤ) ^ (k - 1) - 2 * (4 : ℤ) ^ n₀ - 2 := by
      have hnat_r : 3 * r + 2 * 4 ^ n₀ + 2 = 2 * 4 ^ k + 2 * 4 ^ (k - 1) := by omega
      have hcast : ((3 * r + 2 * 4 ^ n₀ + 2 : ℕ) : ℤ) =
          ((2 * 4 ^ k + 2 * 4 ^ (k - 1) : ℕ) : ℤ) := by exact_mod_cast hnat_r
      push_cast at hcast
      linarith
    have hpow_K : (4 : ℤ) ^ K = (4 : ℤ) ^ k * (4 : ℤ) ^ (K - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkK]
    refine ⟨(4 : ℤ) ^ (K - k) + 2, ?_⟩
    have hsum : 3 * (toeplitzShift K n₀ + (r : ℤ) - (toeplitzOffset (k - 1) : ℤ)) =
        (4 : ℤ) ^ K + 2 * (4 : ℤ) ^ k := by
      linarith
    rw [hsum, hpow_K]
    ring
  set N := toeplitzLevelCount K k
  have hN3 : 3 * N = 4 ^ (K + 1 - k) + 2 := three_mul_toeplitzLevelCount K k
  have hL3 : 3 * toeplitzSegmentLength K = 4 ^ (K + 1) - 1 := three_mul_toeplitzSegmentLength K
  have hpow_K1 : 4 ^ (K + 1 - k) * 4 ^ k = 4 ^ (K + 1) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hset : (Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k)) =
      (Finset.range (N - 1)).image (fun m : ℕ ↦ r + m * 4 ^ k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image,
      mem_toeplitzSublattice_two_mul_iff hk1]
    have hdvd_iff : ((4 ^ k : ℤ) ∣ toeplitzShift K n₀ + (j : ℤ) - (toeplitzOffset (k - 1) : ℤ)) ↔
        ((4 ^ k : ℤ) ∣ (j : ℤ) - (r : ℤ)) := by
      have heq : toeplitzShift K n₀ + (j : ℤ) - (toeplitzOffset (k - 1) : ℤ) =
          (toeplitzShift K n₀ + (r : ℤ) - (toeplitzOffset (k - 1) : ℤ)) + ((j : ℤ) - (r : ℤ)) := by
        ring
      rw [heq, dvd_add_right hshift_r]
    rw [hdvd_iff]
    constructor
    · rintro ⟨hj, ⟨q, hq⟩⟩
      have hq_nonneg : 0 ≤ q := by
        by_contra hlt
        have hle : q ≤ -1 := by omega
        have hmul : (4 ^ k : ℤ) * q ≤ -(4 ^ k : ℤ) := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ (4 ^ k : ℤ))
          linarith
        have hr_lt_int : (r : ℤ) < (4 ^ k : ℤ) := by exact_mod_cast hr_lt
        linarith
      lift q to ℕ using hq_nonneg
      have hj_eq : j = r + q * 4 ^ k := by
        have hcast : (j : ℤ) = ((r + q * 4 ^ k : ℕ) : ℤ) := by
          push_cast
          linarith
        exact_mod_cast hcast
      refine ⟨q, ?_, hj_eq.symm⟩
      by_contra hqN
      have hq_ge : N - 1 ≤ q := by omega
      have h3q : 4 ^ (K + 1 - k) - 1 ≤ 3 * q := by omega
      have hmul := Nat.mul_le_mul_right (4 ^ k) h3q
      have hsub : (4 ^ (K + 1 - k) - 1) * 4 ^ k = 4 ^ (K + 1) - 4 ^ k := by
        rw [Nat.sub_mul, one_mul, hpow_K1]
      have h3qm : (3 * q) * 4 ^ k = 3 * (q * 4 ^ k) := by ring
      omega
    · rintro ⟨m, hm, rfl⟩
      refine ⟨?_, ⟨(m : ℤ), by push_cast; ring⟩⟩
      have hN_pos : 2 ≤ N := by
        have : 4 ≤ 4 ^ (K + 1 - k) := by
          have : 1 ≤ K + 1 - k := by omega
          exact le_trans (by decide : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by decide) this)
        omega
      have h3m : 3 * m + 4 ≤ 4 ^ (K + 1 - k) := by omega
      have hmul := Nat.mul_le_mul_right (4 ^ k) h3m
      rw [right_distrib, hpow_K1] at hmul
      have h3mm : (3 * m) * 4 ^ k = 3 * (m * 4 ^ k) := by ring
      omega
  rw [hset, Finset.card_image_of_injective]
  · exact Finset.card_range (N - 1)
  · intro a b hab
    dsimp only at hab
    have h4k : 0 < 4 ^ k := by positivity
    exact Nat.eq_of_mul_eq_mul_right h4k (Nat.add_left_cancel hab)

private theorem card_high_even_toeplitzLevel_le_one (K : ℕ) (a : ℤ) :
    ((Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ toeplitzConfig (a + (j : ℤ)) = true ∧
        2 * K < toeplitzLevel (a + (j : ℤ)))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro j₁ hj₁ j₂ hj₂
  simp only [Finset.mem_filter, Finset.mem_range, toeplitzConfig_eq_true_iff] at hj₁ hj₂
  rcases hj₁ with ⟨hj₁_lt, ⟨m₁, hm₁⟩, hgt₁⟩
  rcases hj₂ with ⟨hj₂_lt, ⟨m₂, hm₂⟩, hgt₂⟩
  have hlev₁ : 2 * K + 2 ≤ toeplitzLevel (a + (j₁ : ℤ)) := by omega
  have hlev₂ : 2 * K + 2 ≤ toeplitzLevel (a + (j₂ : ℤ)) := by omega
  have hdvd₁ : (2 : ℤ) ^ (2 * K + 1) ∣ 3 * (a + (j₁ : ℤ)) + 2 := by
    have h := (mem_toeplitzSublattice_iff_dvd (toeplitzLevel_pos (a + (j₁ : ℤ)))).mp rfl
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h.1
  have hdvd₂ : (2 : ℤ) ^ (2 * K + 1) ∣ 3 * (a + (j₂ : ℤ)) + 2 := by
    have h := (mem_toeplitzSublattice_iff_dvd (toeplitzLevel_pos (a + (j₂ : ℤ)))).mp rfl
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h.1
  have hdvd_diff : (4 ^ (K + 1) : ℤ) ∣ 2 * ((j₁ : ℤ) - (j₂ : ℤ)) := by
    have hsub := dvd_sub hdvd₁ hdvd₂
    have hrew : (3 * (a + (j₁ : ℤ)) + 2) - (3 * (a + (j₂ : ℤ)) + 2) =
        3 * ((j₁ : ℤ) - (j₂ : ℤ)) := by ring
    rw [hrew] at hsub
    have hmul2 : (2 : ℤ) * (2 : ℤ) ^ (2 * K + 1) ∣ 3 * (2 * ((j₁ : ℤ) - (j₂ : ℤ))) := by
      have : 3 * (2 * ((j₁ : ℤ) - (j₂ : ℤ))) = 2 * (3 * ((j₁ : ℤ) - (j₂ : ℤ))) := by ring
      rw [this]
      exact mul_dvd_mul_left 2 hsub
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (2 * K + 1) = (4 ^ (K + 1) : ℤ) := by
      have hnat : 2 * 2 ^ (2 * K + 1) = 4 ^ (K + 1) := by
        calc 2 * 2 ^ (2 * K + 1) = 2 ^ (2 * K + 2) := by rw [← pow_succ']
          _ = 2 ^ (2 * (K + 1)) := by rfl
          _ = (2 ^ 2) ^ (K + 1) := by rw [pow_mul]
      exact_mod_cast hnat
    rw [hpow] at hmul2
    exact four_pow_dvd_of_dvd_three_mul hmul2
  rcases hdvd_diff with ⟨q, hq⟩
  have hL := three_mul_toeplitzSegmentLength K
  have hL_int : (3 : ℤ) * (toeplitzSegmentLength K : ℤ) < (4 ^ (K + 1) : ℤ) := by
    have hnat : 3 * toeplitzSegmentLength K < 4 ^ (K + 1) := by
      have h1 := one_le_four_pow (K + 1)
      omega
    exact_mod_cast hnat
  have hj₁_int : (j₁ : ℤ) < (toeplitzSegmentLength K : ℤ) := by exact_mod_cast hj₁_lt
  have hj₂_int : (j₂ : ℤ) < (toeplitzSegmentLength K : ℤ) := by exact_mod_cast hj₂_lt
  have hq0 : q = 0 := by
    by_contra hq_ne
    rcases lt_or_gt_of_ne hq_ne with hlt | hgt
    · have hle : q ≤ -1 := by omega
      have hmul : (4 ^ (K + 1) : ℤ) * q ≤ -(4 ^ (K + 1) : ℤ) := by
        have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℤ) ≤ (4 ^ (K + 1) : ℤ))
        linarith
      linarith
    · have hge : 1 ≤ q := by omega
      have hmul : (4 ^ (K + 1) : ℤ) ≤ (4 ^ (K + 1) : ℤ) * q := by
        have := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℤ) ≤ (4 ^ (K + 1) : ℤ))
        linarith
      linarith
  have hdiff0 : (j₁ : ℤ) - (j₂ : ℤ) = 0 := by
    rw [hq0, mul_zero] at hq
    linarith
  exact_mod_cast sub_eq_zero.mp hdiff0

private theorem card_high_even_toeplitzLevel_zero (K : ℕ) :
    ((Finset.range (toeplitzSegmentLength K)).filter
      (fun j : ℕ ↦ toeplitzConfig ((0 : ℤ) + (j : ℤ)) = true ∧
        2 * K < toeplitzLevel ((0 : ℤ) + (j : ℤ)))).card = 1 := by
  apply le_antisymm (card_high_even_toeplitzLevel_le_one K 0)
  rw [Finset.one_le_card]
  refine ⟨toeplitzOffset K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩⟩
  · have h1 := three_mul_toeplitzOffset K
    have h2 := three_mul_toeplitzSegmentLength K
    have h3 : 4 ^ (K + 1) = 4 * 4 ^ K := by rw [pow_succ']
    have h4 := one_le_four_pow K
    omega
  · simp [toeplitzConfig_toeplitzOffset]
  · simp only [zero_add, toeplitzLevel_toeplitzOffset]
    omega

private theorem segmentParticleCount_toeplitzConfig_decomp (K : ℕ) (a : ℤ) :
    segmentParticleCount toeplitzConfig a (toeplitzSegmentLength K) =
      (∑ k ∈ Finset.Icc 1 K,
        ((Finset.range (toeplitzSegmentLength K)).filter
          (fun j : ℕ ↦ a + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card) +
      ((Finset.range (toeplitzSegmentLength K)).filter
        (fun j : ℕ ↦ toeplitzConfig (a + (j : ℤ)) = true ∧
          2 * K < toeplitzLevel (a + (j : ℤ)))).card := by
  rw [segmentParticleCount_def]
  set P := (Finset.range (toeplitzSegmentLength K)).filter
    (fun j : ℕ ↦ toeplitzConfig (a + (j : ℤ)) = true)
  set P_le := P.filter (fun j : ℕ ↦ ¬ (2 * K < toeplitzLevel (a + (j : ℤ))))
  set P_gt := P.filter (fun j : ℕ ↦ 2 * K < toeplitzLevel (a + (j : ℤ)))
  have hsplit : P.card = P_le.card + P_gt.card := by
    rw [add_comm, Finset.card_filter_add_card_filter_not]
  rw [hsplit]
  congr 1
  · have hbi : P_le = (Finset.Icc 1 K).biUnion (fun k : ℕ ↦
        (Finset.range (toeplitzSegmentLength K)).filter
          (fun j : ℕ ↦ a + (j : ℤ) ∈ toeplitzSublattice (2 * k))) := by
      ext j
      simp only [P_le, P, Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion,
        Finset.mem_Icc, mem_toeplitzSublattice_iff, toeplitzConfig_eq_true_iff]
      constructor
      · rintro ⟨⟨hj, ⟨k, hk⟩⟩, hle⟩
        have hpos := toeplitzLevel_pos (a + (j : ℤ))
        exact ⟨k, ⟨by omega, by omega⟩, hj, by omega⟩
      · rintro ⟨k, ⟨hk1, hkK⟩, hj, hlev⟩
        exact ⟨⟨hj, ⟨k, by omega⟩⟩, by omega⟩
    rw [hbi, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    simp only [Finset.mem_filter, mem_toeplitzSublattice_iff] at hj₁ hj₂
    have : 2 * k₁ = 2 * k₂ := hj₁.2.symm.trans hj₂.2
    omega
  · congr 1
    ext j
    simp [P_gt, P, and_assoc]

/-- Exact formula for the number of particles of `toeplitzConfig` in the segment
$W = [0, \mathrm{toeplitzSegmentLength}(K))$ (`main.tex:191–192`). -/
theorem segmentParticleCount_toeplitzConfig_zero (K : ℕ) :
    segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) =
      (∑ k ∈ Finset.Icc 1 K, toeplitzLevelCount K k) + 1 := by
  rw [segmentParticleCount_toeplitzConfig_decomp, card_high_even_toeplitzLevel_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  simpa using card_filter_mem_toeplitzSublattice_segment K k hk.1 hk.2

/-- For every $n_0 \le K$, the particle count on $W$ exceeds the particle count on the shifted
segment $V = W + \mathrm{toeplitzShift}(K, n_0)$ by at least $K - n_0$ (`main.tex:196, 211`). -/
theorem sub_le_segmentParticleCount_toeplitzConfig_sub (K n₀ : ℕ) (hn₀ : n₀ ≤ K) :
    K - n₀ ≤ segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) -
      segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) := by
  rw [segmentParticleCount_toeplitzConfig_zero,
    segmentParticleCount_toeplitzConfig_decomp K (toeplitzShift K n₀)]
  have hhigh := card_high_even_toeplitzLevel_le_one K (toeplitzShift K n₀)
  have hIcc_union : Finset.Icc 1 K = Finset.Icc 1 n₀ ∪ Finset.Icc (n₀ + 1) K := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hIcc_disj : Disjoint (Finset.Icc 1 n₀) (Finset.Icc (n₀ + 1) K) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hsum1 : ∑ k ∈ Finset.Icc 1 n₀,
      ((Finset.range (toeplitzSegmentLength K)).filter
        (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card =
      ∑ k ∈ Finset.Icc 1 n₀, toeplitzLevelCount K k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    exact card_filter_mem_toeplitzSublattice_shifted_le K n₀ k hn₀ hk.1 hk.2
  have hsum2 : ∑ k ∈ Finset.Icc (n₀ + 1) K,
      ((Finset.range (toeplitzSegmentLength K)).filter
        (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card +
      (K - n₀) =
      ∑ k ∈ Finset.Icc (n₀ + 1) K, toeplitzLevelCount K k := by
    have hcard : K - n₀ = ∑ _k ∈ Finset.Icc (n₀ + 1) K, 1 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
      omega
    rw [hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_Icc] at hk
    rw [card_filter_mem_toeplitzSublattice_shifted_gt K n₀ k (by omega) hk.2]
    have hpos : 1 ≤ toeplitzLevelCount K k := by
      have h1 := three_mul_toeplitzLevelCount K k
      have h2 := one_le_four_pow (K + 1 - k)
      omega
    omega
  have hsum_all : ∑ k ∈ Finset.Icc 1 K, toeplitzLevelCount K k =
      (∑ k ∈ Finset.Icc 1 n₀, toeplitzLevelCount K k) +
        (∑ k ∈ Finset.Icc (n₀ + 1) K, toeplitzLevelCount K k) := by
    conv_lhs => rw [hIcc_union]
    exact Finset.sum_union hIcc_disj
  have hsum_shift : ∑ k ∈ Finset.Icc 1 K,
      ((Finset.range (toeplitzSegmentLength K)).filter
        (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card =
      (∑ k ∈ Finset.Icc 1 n₀, toeplitzLevelCount K k) +
        (∑ k ∈ Finset.Icc (n₀ + 1) K,
          ((Finset.range (toeplitzSegmentLength K)).filter
            (fun j : ℕ ↦ toeplitzShift K n₀ + (j : ℤ) ∈ toeplitzSublattice (2 * k))).card) := by
    conv_lhs => rw [hIcc_union]
    rw [Finset.sum_union hIcc_disj, hsum1]
  omega

theorem sub_sub_one_le_segmentParticleCount_toeplitzConfig_sub (K n₀ : ℕ) (hn₀ : n₀ ≤ K) :
    K - n₀ - 1 ≤ segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) -
      segmentParticleCount toeplitzConfig (toeplitzShift K n₀) (toeplitzSegmentLength K) :=
  le_trans (Nat.sub_le _ _) (sub_le_segmentParticleCount_toeplitzConfig_sub K n₀ hn₀)

/-- The Toeplitz period-doubling configuration does not satisfy the particle strict boundary
condition (`main.tex:198`). -/
theorem not_hasParticleStrictBoundaryCondition_toeplitzConfig :
    ¬ HasParticleStrictBoundaryCondition toeplitzConfig := by
  rw [hasParticleStrictBoundaryCondition_def]
  apply not_hasWordStrictBoundaryCondition_of_unbounded_fluctuations
  intro C hC
  obtain ⟨K, hK⟩ := exists_nat_gt (max C 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) < (K : ℝ) := (le_max_right C 1).trans_lt hK
    exact_mod_cast this.le
  have hKC : C < (K : ℝ) := (le_max_left C 1).trans_lt hK
  refine ⟨toeplitzShift K 0, 0, toeplitzSegmentLength K, ?_⟩
  rw [segmentWordCount_singleton_true, segmentWordCount_singleton_true]
  have hdiff := sub_le_segmentParticleCount_toeplitzConfig_sub K 0 (Nat.zero_le K)
  have hadd : K + segmentParticleCount toeplitzConfig (toeplitzShift K 0)
      (toeplitzSegmentLength K) ≤
      segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) := by omega
  have hadd_real : (K : ℝ) +
      (segmentParticleCount toeplitzConfig (toeplitzShift K 0) (toeplitzSegmentLength K) : ℝ) ≤
      (segmentParticleCount toeplitzConfig 0 (toeplitzSegmentLength K) : ℝ) := by
    exact_mod_cast hadd
  linarith

/-- The Toeplitz period-doubling configuration does not satisfy the strict boundary condition
(`main.tex:198`). -/
theorem not_hasStrictBoundaryCondition_toeplitzConfig :
    ¬ HasStrictBoundaryCondition toeplitzConfig := by
  intro h
  exact not_hasParticleStrictBoundaryCondition_toeplitzConfig h.hasParticleStrictBoundaryCondition

end Papers.arxiv_2401_11594
