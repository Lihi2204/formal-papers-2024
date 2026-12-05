module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Abernethy, Robert E. Schapire, Umar
   Syed, "Lexicographic Optimization: Algorithms and Stability", arXiv:2405.01387,
   https://arxiv.org/abs/2405.01387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01387.Basic
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-Sum Matrix Games, Lexicographic Equilibria, and MWU Trajectories

This module formalizes the game-theoretic setup and Algorithm 2 (`alg:mwu`) from Section 5.3 of
Abernethy, Schapire, and Syed, *Lexicographic Optimization: Algorithms and Stability*
(`arXiv:2405.01387`), using canonical `GameTheory` and `StdSimplex` carriers under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_01387.IsZeroSumEquilibrium`,
  `Papers.arxiv_2405_01387.isZeroSumEquilibrium_iff_isSaddlePointOn`,
  `Papers.arxiv_2405_01387.isZeroSumEquilibrium_iff_isNashEquilibriumOn`,
  `Papers.arxiv_2405_01387.exists_isZeroSumEquilibrium`: minimax equilibria of
  `min_p max_q pᵀ M q` and von Neumann's existence theorem.
- `Papers.arxiv_2405_01387.IsColLexMaxStrategy`,
  `Papers.arxiv_2405_01387.IsRowLexMinStrategy`,
  `Papers.arxiv_2405_01387.exists_isColLexMaxStrategy`,
  `Papers.arxiv_2405_01387.exists_isRowLexMinStrategy`,
  `Papers.arxiv_2405_01387.IsColLexMaxStrategy.exists_equilibrium`,
  `Papers.arxiv_2405_01387.isZeroSumEquilibrium_of_isRowLexMinStrategy_of_isColLexMaxStrategy`:
  lexicographically optimal column and row strategies form special zero-sum Nash equilibria.
- `Papers.arxiv_2405_01387.mwuWeights`, `Papers.arxiv_2405_01387.IsMwuTrajectory`,
  `Papers.arxiv_2405_01387.mwuAvgP`, `Papers.arxiv_2405_01387.mwuAvgQ`,
  `Papers.arxiv_2405_01387.exists_isMwuTrajectory`: Algorithm 2 (`alg:mwu`) trajectories and
  time averages.
- `Papers.arxiv_2405_01387.alg_mwu_init_not_mem_stdSimplex_of_ne`,
  `Papers.arxiv_2405_01387.alg_mwu_init_argmax_iff`: verification of the `1 / n` initialization
  erratum in `alg:mwu` (`paper.tex:664`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2405.01387`):
- Game setup & von Neumann (1928) (L640–652): `IsZeroSumEquilibrium`,
  `isZeroSumEquilibrium_iff_isSaddlePointOn`, `isZeroSumEquilibrium_iff_isNashEquilibriumOn`,
  `exists_isZeroSumEquilibrium`.
- Algorithm 2 (`alg:mwu`, L661–674): `mwuWeights`, `IsMwuTrajectory`, `mwuAvgP`, `mwuAvgQ`,
  `exists_isMwuTrajectory`, and init erratum `alg_mwu_init_not_mem_stdSimplex_of_ne`,
  `alg_mwu_init_argmax_iff`.
- Lexicographic equilibrium strategies (L677–686): `IsColLexMaxStrategy`, `IsRowLexMinStrategy`,
  `IsColLexMaxStrategy.exists_equilibrium`,
  `isZeroSumEquilibrium_of_isRowLexMinStrategy_of_isColLexMaxStrategy`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2405_01387

section ZeroSumAndLexEquilibrium

variable {m n : ℕ}

/-- Every standard basis vector `Pi.single i 1 : Fin k → ℝ` belongs to the standard simplex. -/
theorem piSingle_mem_stdSimplex {k : ℕ} (i : Fin k) :
    (Pi.single i (1 : ℝ) : Fin k → ℝ) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases hji : j = i <;> [subst hji; skip] <;> simp [Pi.single_eq_of_ne, *]

/-- Equilibrium `(p, q)` for the zero-sum matrix game `min_{p ∈ Δ_m} max_{q ∈ Δ_n} pᵀ M q`. -/
def IsZeroSumEquilibrium (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    Prop :=
  p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
    q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
    (∀ p' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights),
      ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j ≤
        ∑ i : Fin m, ∑ j : Fin n, p' i * M i j * q j) ∧
    (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
      ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q' j ≤
        ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j)

theorem isZeroSumEquilibrium_def (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) (q : Fin n → ℝ) :
    IsZeroSumEquilibrium M p q =
      (p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
        q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        (∀ p' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j ≤
            ∑ i : Fin m, ∑ j : Fin n, p' i * M i j * q j) ∧
        (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q' j ≤
            ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j)) := by rfl

@[simp]
theorem isZeroSumEquilibrium_iff {M : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ} :
    IsZeroSumEquilibrium M p q ↔
      p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
        q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        (∀ p' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j ≤
            ∑ i : Fin m, ∑ j : Fin n, p' i * M i j * q j) ∧
        (∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q' j ≤
            ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j) := by rfl

/-- Zero-sum equilibrium coincides with constrained `IsSaddlePointOn` on `Δ_m × Δ_n`. -/
theorem isZeroSumEquilibrium_iff_isSaddlePointOn (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    IsZeroSumEquilibrium M p q ↔
      p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
        q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        IsSaddlePointOn
          (Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights))
          (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))
          (fun p' q' ↦ ∑ i : Fin m, ∑ j : Fin n, p' i * M i j * q' j) p q := by
  rw [isZeroSumEquilibrium_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun hq ↦ ?_
  exact ⟨fun ⟨hp_min, hq_max⟩ p' hp' q' hq' ↦ (hq_max q' hq').trans (hp_min p' hp'),
    fun hs ↦ ⟨fun p' hp' ↦ hs p' hp' q hq, fun q' hq' ↦ hs p hp q' hq'⟩⟩

/-- Zero-sum equilibrium coincides with constrained Nash equilibrium in `GameTheory`. -/
theorem isZeroSumEquilibrium_iff_isNashEquilibriumOn (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    IsZeroSumEquilibrium M p q ↔
      GameTheory.IsNashEquilibriumOn
        (GameTheory.twoPlayerSet
          (Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights))
          (Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)))
        (GameTheory.zeroSumPayoff
          (fun (p' : Fin m → ℝ) (q' : Fin n → ℝ) ↦
            ∑ i : Fin m, ∑ j : Fin n, p' i * M i j * q' j))
        (GameTheory.twoPlayerProfile p q) := by
  rw [isZeroSumEquilibrium_iff_isSaddlePointOn,
    GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn]

/-- Von Neumann minimax theorem (`paper.tex:651`): every nonempty `m × n` matrix game admits a
zero-sum equilibrium pair `(p, q) ∈ Δ_m × Δ_n`. -/
theorem exists_isZeroSumEquilibrium (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n) :
    ∃ p q, IsZeroSumEquilibrium M p q := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, q, hs⟩ := GameTheory.exists_isSaddlePointOn_matrixBilinearPayoff (fun i j ↦ M i j)
  refine ⟨⇑p.weights, ⇑q.weights, ⟨p, rfl⟩, ⟨q, rfl⟩, fun p' ⟨p₀, hp₀⟩ ↦ ?_,
    fun q' ⟨q₀, hq₀⟩ ↦ ?_⟩
  · subst hp₀
    have h := hs p₀ (Set.mem_univ _) q (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_apply, GameTheory.matrixBilinearPayoff_apply] at h
    exact h
  · subst hq₀
    have h := hs p (Set.mem_univ _) q₀ (Set.mem_univ _)
    rw [GameTheory.matrixBilinearPayoff_apply, GameTheory.matrixBilinearPayoff_apply] at h
    exact h

/-- Column-player strategy `q ∈ Δ_n` is lexicographically optimal if
`M *ᵥ q ∈ lexmaxSet ((M *ᵥ ·) '' Δ_n)`. -/
def IsColLexMaxStrategy (M : Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ) : Prop :=
  q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
    (M *ᵥ q) ∈ Multiobjective.lexmaxSet
      ((fun q' ↦ M *ᵥ q') '' Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))

theorem isColLexMaxStrategy_def (M : Matrix (Fin m) (Fin n) ℝ) (q : Fin n → ℝ) :
    IsColLexMaxStrategy M q =
      (q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        (M *ᵥ q) ∈ Multiobjective.lexmaxSet ((fun q' ↦ M *ᵥ q') ''
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights))) := by rfl

@[simp]
theorem isColLexMaxStrategy_iff {M : Matrix (Fin m) (Fin n) ℝ} {q : Fin n → ℝ} :
    IsColLexMaxStrategy M q ↔
      q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        (M *ᵥ q) ∈ Multiobjective.lexmaxSet ((fun q' ↦ M *ᵥ q') ''
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) := by rfl

/-- Row-player strategy `p ∈ Δ_m` is lexicographically minimax-optimal if
`-(Mᵀ *ᵥ p) ∈ lexmaxSet ((-(Mᵀ *ᵥ ·)) '' Δ_m)`. -/
def IsRowLexMinStrategy (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) : Prop :=
  p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
    (-(Mᵀ *ᵥ p)) ∈ Multiobjective.lexmaxSet ((fun p' ↦ -(Mᵀ *ᵥ p')) ''
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights))

theorem isRowLexMinStrategy_def (M : Matrix (Fin m) (Fin n) ℝ) (p : Fin m → ℝ) :
    IsRowLexMinStrategy M p =
      (p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
        (-(Mᵀ *ᵥ p)) ∈ Multiobjective.lexmaxSet ((fun p' ↦ -(Mᵀ *ᵥ p')) ''
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights))) := by rfl

@[simp]
theorem isRowLexMinStrategy_iff {M : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} :
    IsRowLexMinStrategy M p ↔
      p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) ∧
        (-(Mᵀ *ᵥ p)) ∈ Multiobjective.lexmaxSet ((fun p' ↦ -(Mᵀ *ᵥ p')) ''
          Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights)) := by rfl

private lemma isCompact_stdSimplex_range (k : ℕ) :
    IsCompact (Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights)) :=
  isCompact_range <| continuous_pi fun j ↦
    (continuous_apply j).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin k)).continuous

private lemma continuous_mulVec (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (fun q : Fin n → ℝ ↦ M *ᵥ q) := by
  refine continuous_pi fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∀ s : Finset (Fin n),
      Continuous (fun q : Fin n → ℝ ↦ ∑ j ∈ s, M i j * q j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (continuous_const.mul (continuous_apply a)).add ih
  exact hsum Finset.univ

/-- Every matrix `M : Matrix (Fin m) (Fin n) ℝ` with `0 < n` admits a lexicographically optimal
column strategy `q ∈ Δ_n`. -/
theorem exists_isColLexMaxStrategy (M : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) :
    ∃ q, IsColLexMaxStrategy M q := by
  let S : Set (Fin n → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)
  have hS_ne : S.Nonempty := ⟨_, piSingle_mem_stdSimplex ⟨0, hn⟩⟩
  have hImg_comp : IsCompact ((fun q' ↦ M *ᵥ q') '' S) :=
    (isCompact_stdSimplex_range n).image (continuous_mulVec M)
  obtain ⟨y, hy⟩ := lexmaxSet_nonempty (hS_ne.image _) hImg_comp
  obtain ⟨q, hq, rfl⟩ := hy.1
  exact ⟨q, hq, hy⟩

/-- Every matrix `M : Matrix (Fin m) (Fin n) ℝ` with `0 < m` admits a lexicographically
minimax-optimal row strategy `p ∈ Δ_m`. -/
theorem exists_isRowLexMinStrategy (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) :
    ∃ p, IsRowLexMinStrategy M p := by
  let S : Set (Fin m → ℝ) := Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights)
  have hS_ne : S.Nonempty := ⟨_, piSingle_mem_stdSimplex ⟨0, hm⟩⟩
  have hcont : Continuous (fun p' : Fin m → ℝ ↦ -(Mᵀ *ᵥ p')) := (continuous_mulVec Mᵀ).neg
  have hImg_comp : IsCompact ((fun p' ↦ -(Mᵀ *ᵥ p')) '' S) :=
    (isCompact_stdSimplex_range m).image hcont
  obtain ⟨y, hy⟩ := lexmaxSet_nonempty (hS_ne.image _) hImg_comp
  obtain ⟨p, hp, rfl⟩ := hy.1
  exact ⟨p, hp, hy⟩

private lemma pos_of_mem_stdSimplex {k : ℕ} {x : Fin k → ℝ}
    (hx : x ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights)) : 0 < k := by
  by_contra hk0
  have h0 : k = 0 := by omega
  subst h0
  have hsum := (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hx).2
  simp at hsum

private lemma sortedCoord_zero_le_of_lexSortedLe' {k : ℕ} (hk : 0 < k) {x y : Fin k → ℝ}
    (hle : Multiobjective.lexSortedLe x y) :
    Multiobjective.sortedCoord x ⟨0, hk⟩ ≤ Multiobjective.sortedCoord y ⟨0, hk⟩ := by
  rw [Multiobjective.lexSortedLe_iff_forall_eq_or_exists_lt] at hle
  rcases hle with heq | ⟨j, hpre, hjlt⟩
  · exact le_of_eq (heq ⟨0, hk⟩)
  · by_cases hj0 : j = ⟨0, hk⟩
    · subst hj0; exact le_of_lt hjlt
    · exact le_of_eq (hpre ⟨0, hk⟩ (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h))))

private lemma bilinear_eq_sum_mulVec (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j = ∑ i : Fin m, p i * (M *ᵥ q) i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

private lemma bilinear_eq_sum_transpose_mulVec (M : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j = ∑ j : Fin n, (Mᵀ *ᵥ p) j * q j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma sortedCoord_zero_mulVec_le_bilinear {M : Matrix (Fin m) (Fin n) ℝ} (hm : 0 < m)
    {p : Fin m → ℝ}
    (hp : p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights)) (q : Fin n → ℝ) :
    Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩ ≤
      ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j := by
  have : NeZero m := ⟨hm.ne'⟩
  have hp' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hp
  rw [bilinear_eq_sum_mulVec]
  calc Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩
      = ∑ i : Fin m, p i * Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩ := by
        rw [← Finset.sum_mul, hp'.2, one_mul]
    _ ≤ ∑ i : Fin m, p i * (M *ᵥ q) i := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hp'.1 i)
        simpa [Multiobjective.sortedCoord_apply] using
          Multiobjective.monotone_sortedCoord (M *ᵥ q) (Fin.zero_le ((Tuple.sort (M *ᵥ q)).symm i))

private lemma bilinear_le_neg_sortedCoord_zero_transpose {M : Matrix (Fin m) (Fin n) ℝ}
    (hn : 0 < n) (p : Fin m → ℝ) {q : Fin n → ℝ}
    (hq : q ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) :
    ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j ≤
      -Multiobjective.sortedCoord (-(Mᵀ *ᵥ p)) ⟨0, hn⟩ := by
  have : NeZero n := ⟨hn.ne'⟩
  have hq' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq
  rw [bilinear_eq_sum_transpose_mulVec]
  have hneg : Multiobjective.sortedCoord (-(Mᵀ *ᵥ p)) ⟨0, hn⟩ ≤
      -(∑ j : Fin n, (Mᵀ *ᵥ p) j * q j) := by
    calc Multiobjective.sortedCoord (-(Mᵀ *ᵥ p)) ⟨0, hn⟩
        = ∑ j : Fin n, Multiobjective.sortedCoord (-(Mᵀ *ᵥ p)) ⟨0, hn⟩ * q j := by
          rw [← Finset.mul_sum, hq'.2, mul_one]
      _ ≤ ∑ j : Fin n, (-(Mᵀ *ᵥ p)) j * q j := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (hq'.1 j)
          simpa [Multiobjective.sortedCoord_apply] using
            Multiobjective.monotone_sortedCoord (-(Mᵀ *ᵥ p))
              (Fin.zero_le ((Tuple.sort (-(Mᵀ *ᵥ p))).symm j))
      _ = -(∑ j : Fin n, (Mᵀ *ᵥ p) j * q j) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp [neg_mul]
  linarith

/-- Every lexicographically optimal column strategy `q` forms a zero-sum equilibrium pair with an
equilibrium row strategy `p` (`paper.tex:682-685`). -/
theorem IsColLexMaxStrategy.exists_equilibrium {M : Matrix (Fin m) (Fin n) ℝ}
    (hm : 0 < m) {q : Fin n → ℝ} (hq : IsColLexMaxStrategy M q) :
    ∃ p, IsZeroSumEquilibrium M p q := by
  have hn : 0 < n := pos_of_mem_stdSimplex hq.1
  obtain ⟨p₀, q₀, hp₀_mem, hq₀_mem, hp₀_min, hq₀_max⟩ := exists_isZeroSumEquilibrium M hm hn
  let v : ℝ := ∑ i : Fin m, ∑ j : Fin n, p₀ i * M i j * q₀ j
  have hv_le_coord : ∀ i : Fin m, v ≤ (M *ᵥ q₀) i := fun i ↦ by
    refine (hp₀_min (Pi.single i 1) (piSingle_mem_stdSimplex i)).trans_eq ?_
    rw [bilinear_eq_sum_mulVec]
    simp [Pi.single_apply]
  have hv_le_sorted0 : v ≤ Multiobjective.sortedCoord (M *ᵥ q₀) ⟨0, hm⟩ := by
    obtain ⟨i₀, hi₀⟩ := Multiobjective.exists_apply_eq_sortedCoord (M *ᵥ q₀) ⟨0, hm⟩
    exact hi₀ ▸ hv_le_coord i₀
  have hsorted0_le_q : Multiobjective.sortedCoord (M *ᵥ q₀) ⟨0, hm⟩ ≤
      Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩ :=
    sortedCoord_zero_le_of_lexSortedLe' hm (hq.2.2 (M *ᵥ q₀) (Set.mem_image_of_mem _ hq₀_mem))
  have hval_le_v : ∑ i : Fin m, ∑ j : Fin n, p₀ i * M i j * q j ≤ v := hq₀_max q hq.1
  have hsorted0_le_val : Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩ ≤
      ∑ i : Fin m, ∑ j : Fin n, p₀ i * M i j * q j :=
    sortedCoord_zero_mulVec_le_bilinear (M := M) hm hp₀_mem q
  have heq : ∑ i : Fin m, ∑ j : Fin n, p₀ i * M i j * q j = v := by linarith
  refine ⟨p₀, hp₀_mem, hq.1, fun p' hp' ↦ ?_, fun q' hq' ↦ ?_⟩
  · have := sortedCoord_zero_mulVec_le_bilinear (M := M) hm hp' q; linarith
  · have := hq₀_max q' hq'; linarith

/-- Pairing any lexicographically minimax-optimal row strategy `p` with any lexicographically
optimal column strategy `q` produces a zero-sum Nash equilibrium `(p, q)` (`paper.tex:685`). -/
theorem isZeroSumEquilibrium_of_isRowLexMinStrategy_of_isColLexMaxStrategy
    {M : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}
    (hp : IsRowLexMinStrategy M p) (hq : IsColLexMaxStrategy M q) :
    IsZeroSumEquilibrium M p q := by
  have hm : 0 < m := pos_of_mem_stdSimplex hp.1
  have hn : 0 < n := pos_of_mem_stdSimplex hq.1
  obtain ⟨p₀, q₀, hp₀_mem, hq₀_mem, hp₀_min, hq₀_max⟩ := exists_isZeroSumEquilibrium M hm hn
  let v : ℝ := ∑ i : Fin m, ∑ j : Fin n, p₀ i * M i j * q₀ j
  have hv_le_sorted_q₀ : v ≤ Multiobjective.sortedCoord (M *ᵥ q₀) ⟨0, hm⟩ := by
    obtain ⟨i₀, hi₀⟩ := Multiobjective.exists_apply_eq_sortedCoord (M *ᵥ q₀) ⟨0, hm⟩
    rw [← hi₀]
    refine (hp₀_min (Pi.single i₀ 1) (piSingle_mem_stdSimplex i₀)).trans_eq ?_
    rw [bilinear_eq_sum_mulVec]
    simp [Pi.single_apply]
  have hsorted_p₀_le_negv :
      -v ≤ Multiobjective.sortedCoord (-(Mᵀ *ᵥ p₀)) ⟨0, hn⟩ := by
    obtain ⟨j₀, hj₀⟩ := Multiobjective.exists_apply_eq_sortedCoord (-(Mᵀ *ᵥ p₀)) ⟨0, hn⟩
    have hj' : (Mᵀ *ᵥ p₀) j₀ ≤ v := by
      refine le_trans ?_ (hq₀_max (Pi.single j₀ 1) (piSingle_mem_stdSimplex j₀))
      rw [bilinear_eq_sum_transpose_mulVec]
      simp [Pi.single_apply]
    rw [← hj₀]; simp only [Pi.neg_apply]; linarith
  have hcol_v : v ≤ Multiobjective.sortedCoord (M *ᵥ q) ⟨0, hm⟩ :=
    hv_le_sorted_q₀.trans <|
      sortedCoord_zero_le_of_lexSortedLe' hm (hq.2.2 (M *ᵥ q₀) (Set.mem_image_of_mem _ hq₀_mem))
  have hrow_v : -Multiobjective.sortedCoord (-(Mᵀ *ᵥ p)) ⟨0, hn⟩ ≤ v := by
    have hle := sortedCoord_zero_le_of_lexSortedLe' hn
      (hp.2.2 (-(Mᵀ *ᵥ p₀)) (Set.mem_image_of_mem _ hp₀_mem))
    linarith
  have hv_le_pq := hcol_v.trans (sortedCoord_zero_mulVec_le_bilinear (M := M) hm hp.1 q)
  have hpq_le_v := (bilinear_le_neg_sortedCoord_zero_transpose (M := M) hn p hq.1).trans hrow_v
  have heq : ∑ i : Fin m, ∑ j : Fin n, p i * M i j * q j = v := by linarith
  refine ⟨hp.1, hq.1, fun p' hp' ↦ ?_, fun q' hq' ↦ ?_⟩
  · have := sortedCoord_zero_mulVec_le_bilinear (M := M) hm hp' q; linarith
  · have := bilinear_le_neg_sortedCoord_zero_transpose (M := M) hn p hq'; linarith

end ZeroSumAndLexEquilibrium

section MultiplicativeWeightsAlgorithm

variable {m n : ℕ}

/-- Row-player weights `p t` generated by Algorithm 2 (`alg:mwu`). -/
noncomputable def mwuWeights (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (q : ℕ → Fin n → ℝ) (t : ℕ) : Fin m → ℝ :=
  match t with
  | 0 => fun _ ↦ (1 : ℝ) / (m : ℝ)
  | t + 1 =>
    let s : Fin m → ℝ := ∑ s' ∈ Finset.range (t + 1), M *ᵥ q s'
    let u : Fin m → ℝ := fun i ↦ Real.exp (-(η t) * s i)
    fun i ↦ u i / ∑ j : Fin m, u j

theorem mwuWeights_def (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ) (q : ℕ → Fin n → ℝ) (t : ℕ) :
    mwuWeights M η q t = match t with
      | 0 => fun _ ↦ (1 : ℝ) / (m : ℝ)
      | t + 1 =>
        let s : Fin m → ℝ := ∑ s' ∈ Finset.range (t + 1), M *ᵥ q s'
        let u : Fin m → ℝ := fun i ↦ Real.exp (-(η t) * s i)
        fun i ↦ u i / ∑ j : Fin m, u j := by rfl

@[simp]
theorem mwuWeights_zero_apply (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (q : ℕ → Fin n → ℝ) (i : Fin m) : mwuWeights M η q 0 i = (1 : ℝ) / (m : ℝ) := by
  rw [mwuWeights_def]

@[simp]
theorem mwuWeights_succ_apply (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (q : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin m) :
    mwuWeights M η q (t + 1) i =
      Real.exp (-(η t) * ∑ s' ∈ Finset.range (t + 1), (M *ᵥ q s') i) /
        ∑ j : Fin m, Real.exp (-(η t) * ∑ s' ∈ Finset.range (t + 1), (M *ᵥ q s') j) := by
  rw [mwuWeights_def]; simp only [Finset.sum_apply]

/-- Trajectory predicate for Algorithm 2 (`alg:mwu`) with matrix `M` and stepsizes `η`. -/
def IsMwuTrajectory (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (p : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) : Prop :=
  0 < m ∧ 0 < n ∧
    (∀ t : ℕ, q t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
      ∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
        ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q' j ≤
          ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q t j) ∧
    p = mwuWeights M η q

theorem isMwuTrajectory_def (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (p : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ) :
    IsMwuTrajectory M η p q = (0 < m ∧ 0 < n ∧
      (∀ t : ℕ, q t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        ∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q' j ≤
            ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q t j) ∧
      p = mwuWeights M η q) := by rfl

@[simp]
theorem isMwuTrajectory_iff {M : Matrix (Fin m) (Fin n) ℝ} {η : ℕ → ℝ}
    {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ} :
    IsMwuTrajectory M η p q ↔ 0 < m ∧ 0 < n ∧
      (∀ t : ℕ, q t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) ∧
        ∀ q' ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights),
          ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q' j ≤
            ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * q t j) ∧
      p = mwuWeights M η q := by rfl

/-- Time-averaged row-player iterate `p̄_T = (1 / T) ∑_{t < T} p t`. -/
noncomputable def mwuAvgP (p : ℕ → Fin m → ℝ) (T : ℕ) : Fin m → ℝ :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, p t

theorem mwuAvgP_def (p : ℕ → Fin m → ℝ) (T : ℕ) :
    mwuAvgP p T = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, p t := by rfl

@[simp]
theorem mwuAvgP_apply (p : ℕ → Fin m → ℝ) (T : ℕ) (i : Fin m) :
    mwuAvgP p T i = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, p t i := by
  simp [mwuAvgP_def, Finset.sum_apply]

/-- Time-averaged column-player iterate `q̄_T = (1 / T) ∑_{t < T} q t`. -/
noncomputable def mwuAvgQ (q : ℕ → Fin n → ℝ) (T : ℕ) : Fin n → ℝ :=
  (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, q t

theorem mwuAvgQ_def (q : ℕ → Fin n → ℝ) (T : ℕ) :
    mwuAvgQ q T = (1 / (T : ℝ)) • ∑ t ∈ Finset.range T, q t := by rfl

@[simp]
theorem mwuAvgQ_apply (q : ℕ → Fin n → ℝ) (T : ℕ) (j : Fin n) :
    mwuAvgQ q T j = (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, q t j := by
  simp [mwuAvgQ_def, Finset.sum_apply]

/-- Every MWU row weight vector `mwuWeights M η q t` lies in `Δ_m` when `0 < m`. -/
theorem mwuWeights_mem_stdSimplex (M : Matrix (Fin m) (Fin n) ℝ) (η : ℕ → ℝ)
    (q : ℕ → Fin n → ℝ) (hm : 0 < m) (t : ℕ) :
    mwuWeights M η q t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  cases t with
  | zero =>
    refine ⟨fun _ ↦ by rw [mwuWeights_zero_apply]; positivity, ?_⟩
    simp only [mwuWeights_zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]
    exact div_self (Nat.cast_ne_zero.mpr hm.ne')
  | succ t =>
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hpos : 0 < ∑ j : Fin m,
        Real.exp (-(η t) * ∑ s' ∈ Finset.range (t + 1), (M *ᵥ q s') j) :=
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
    simp only [mwuWeights_succ_apply]
    refine ⟨fun _ ↦ div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hpos.ne'

private lemma avg_mem_stdSimplex {k : ℕ} {x : ℕ → Fin k → ℝ} {T : ℕ} (hT : 0 < T)
    (hx : ∀ t < T, x t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights)) :
    ((1 / (T : ℝ)) • ∑ t ∈ Finset.range T, x t) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin k) ↦ ⇑t.weights) := by
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine ⟨fun j ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht ↦
    (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp
      (hx t (Finset.mem_range.mp ht))).1 j), ?_⟩
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum : ∑ t ∈ Finset.range T, ∑ j : Fin k, x t j = T := by
    simpa using Finset.sum_congr rfl fun t ht ↦
      (Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp
        (hx t (Finset.mem_range.mp ht))).2
  rw [hsum, one_div_mul_cancel (Nat.cast_pos.mpr hT).ne']

/-- For `0 < T`, any average `mwuAvgQ q T` of simplex points lies in `Δ_n`. -/
theorem mwuAvgQ_mem_stdSimplex {q : ℕ → Fin n → ℝ} {T : ℕ} (hT : 0 < T)
    (hq : ∀ t < T, q t ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)) :
    mwuAvgQ q T ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) :=
  avg_mem_stdSimplex hT hq

/-- Every averaged column play `mwuAvgQ q T` (`0 < T`) of an MWU trajectory lies in `Δ_n`. -/
theorem IsMwuTrajectory.mwuAvgQ_mem_stdSimplex {M : Matrix (Fin m) (Fin n) ℝ} {η : ℕ → ℝ}
    {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ} (h : IsMwuTrajectory M η p q)
    {T : ℕ} (hT : 0 < T) :
    mwuAvgQ q T ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) :=
  avg_mem_stdSimplex hT fun t _ ↦ (h.2.2.1 t).1

/-- Every averaged row weight `mwuAvgP p T` (`0 < T`) of an MWU trajectory lies in `Δ_m`. -/
theorem IsMwuTrajectory.mwuAvgP_mem_stdSimplex {M : Matrix (Fin m) (Fin n) ℝ} {η : ℕ → ℝ}
    {p : ℕ → Fin m → ℝ} {q : ℕ → Fin n → ℝ} (h : IsMwuTrajectory M η p q)
    {T : ℕ} (hT : 0 < T) :
    mwuAvgP p T ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) :=
  avg_mem_stdSimplex hT fun t _ ↦ h.2.2.2 ▸ mwuWeights_mem_stdSimplex M η q h.1 t

/-- Erratum on `alg:mwu` (`paper.tex:664`): `fun _ : Fin m ↦ 1 / n` fails `∑ i, p₀ i = 1`
whenever `m ≠ n` (`0 < n`). -/
theorem alg_mwu_init_not_mem_stdSimplex_of_ne {m n : ℕ} (hn : 0 < n) (hne : m ≠ n) :
    ∑ _i : Fin m, (1 : ℝ) / (n : ℝ) ≠ 1 ∧ (fun _ : Fin m ↦ (1 : ℝ) / (n : ℝ)) ∉
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin m) ↦ ⇑t.weights) := by
  have hsum : ∑ _i : Fin m, (1 : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  have hneq : (m : ℝ) / (n : ℝ) ≠ 1 :=
    fun h ↦ hne (Nat.cast_injective ((div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hn.ne')).mp h))
  refine ⟨hsum ▸ hneq, fun hmem ↦ ?_⟩
  rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hmem; exact hneq (hsum ▸ hmem.2)

/-- Scaling `p₀` from `1 / m` to `1 / n` preserves every `argmax` comparison over `Δ_n` (and
subsequent weights `mwuWeights M η q (t + 1)` are independent of `p₀`). -/
theorem alg_mwu_init_argmax_iff (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
    (η : ℕ → ℝ) (q₀ : ℕ → Fin n → ℝ) (q q' : Fin n → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) * M i j * q' j ≤
        ∑ i : Fin m, ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) * M i j * q j) ↔
      (∑ i : Fin m, ∑ j : Fin n, mwuWeights M η q₀ 0 i * M i j * q' j ≤
        ∑ i : Fin m, ∑ j : Fin n, mwuWeights M η q₀ 0 i * M i j * q j) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hrew : ∀ u : Fin n → ℝ, ∑ i : Fin m, ∑ j : Fin n, ((1 : ℝ) / (n : ℝ)) * M i j * u j =
      ((m : ℝ) / (n : ℝ)) *
        ∑ i : Fin m, ∑ j : Fin n, mwuWeights M η q₀ 0 i * M i j * u j := fun u ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mwuWeights_zero_apply]; field_simp [hm0]
  rw [hrew q', hrew q, mul_le_mul_iff_right₀ (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn))]

private noncomputable def mwuGreedyColIdx {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hn : 0 < n) (pVec : Fin m → ℝ) : Fin n :=
  (Finset.univ.exists_max_image (fun j : Fin n ↦ ∑ i : Fin m, pVec i * M i j)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose

private noncomputable def mwuStepP {m : ℕ} (η : ℕ → ℝ) (t : ℕ) (s : Fin m → ℝ) : Fin m → ℝ :=
  match t with
  | 0 => fun _ ↦ (1 : ℝ) / (m : ℝ)
  | t' + 1 =>
    let u : Fin m → ℝ := fun i ↦ Real.exp (-(η t') * s i)
    fun i ↦ u i / ∑ j : Fin m, u j

private noncomputable def mwuCanonSum {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n)
    (η : ℕ → ℝ) : ℕ → Fin m → ℝ
  | 0 => 0
  | t + 1 =>
    let s := mwuCanonSum M hn η t
    s + M *ᵥ Pi.single (mwuGreedyColIdx M hn (mwuStepP η t s)) 1

/-- Every `m × n` matrix game with `0 < m`, `0 < n` and any stepsize schedule `η` admits an
`IsMwuTrajectory`. -/
theorem exists_isMwuTrajectory (M : Matrix (Fin m) (Fin n) ℝ) (hm : 0 < m) (hn : 0 < n)
    (η : ℕ → ℝ) : ∃ (p : ℕ → Fin m → ℝ) (q : ℕ → Fin n → ℝ), IsMwuTrajectory M η p q := by
  let q : ℕ → Fin n → ℝ := fun t ↦
    Pi.single (mwuGreedyColIdx M hn (mwuStepP η t (mwuCanonSum M hn η t))) 1
  let p : ℕ → Fin m → ℝ := mwuWeights M η q
  have hsum : ∀ t : ℕ, mwuCanonSum M hn η t = ∑ s' ∈ Finset.range t, M *ᵥ q s' := by
    intro t; induction t with
    | zero => simp [mwuCanonSum]
    | succ t ih => rw [mwuCanonSum, Finset.sum_range_succ, ← ih]
  have hp_eq : ∀ t : ℕ, p t = mwuStepP η t (mwuCanonSum M hn η t) := fun t ↦ by
    cases t with
    | zero => ext i; simp [p, mwuStepP]
    | succ t' =>
      ext i; simp only [p, mwuWeights_succ_apply, mwuStepP, hsum (t' + 1), Finset.sum_apply]
  refine ⟨p, q, hm, hn, fun t ↦ ?_, rfl⟩
  let k₀ := mwuGreedyColIdx M hn (mwuStepP η t (mwuCanonSum M hn η t))
  have hk₀_max : ∀ j : Fin n,
      ∑ i : Fin m, p t i * M i j ≤ ∑ i : Fin m, p t i * M i k₀ := fun j ↦ by
    rw [hp_eq t]
    exact (Finset.univ.exists_max_image
      (fun j' : Fin n ↦ ∑ i : Fin m, mwuStepP η t (mwuCanonSum M hn η t) i * M i j')
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩).choose_spec.2 j (Finset.mem_univ j)
  refine ⟨piSingle_mem_stdSimplex k₀, fun q' hq' ↦ ?_⟩
  have hm' := Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mp hq'
  have hrew : ∀ u : Fin n → ℝ,
      ∑ i : Fin m, ∑ j : Fin n, p t i * M i j * u j =
        ∑ j : Fin n, (∑ i : Fin m, p t i * M i j) * u j := fun u ↦ by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hrew q', hrew (q t)]
  calc ∑ j : Fin n, (∑ i : Fin m, p t i * M i j) * q' j
      ≤ ∑ j : Fin n, (∑ i : Fin m, p t i * M i k₀) * q' j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hk₀_max j) (hm'.1 j)
    _ = ∑ i : Fin m, p t i * M i k₀ := by rw [← Finset.mul_sum, hm'.2, mul_one]
    _ = ∑ j : Fin n, (∑ i : Fin m, p t i * M i j) * q t j := by
        symm
        rw [Finset.sum_eq_single k₀]
        · simp [q, k₀]
        · intro j _ hj; simp [q, k₀, Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ k₀) h

end MultiplicativeWeightsAlgorithm

end Papers.arxiv_2405_01387
