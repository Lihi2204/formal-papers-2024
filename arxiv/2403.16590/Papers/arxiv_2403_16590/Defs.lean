module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Frechet
public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.ExtremeValue.DomainsOfAttraction.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Max-ARMA(p, q) Coefficients, Impulse Weights, and Process Definitions

Core algebraic and probabilistic definitions for discrete-time max-autoregressive moving average
processes `Max-ARMA(p, q)` with Fréchet innovations: coefficient well-definedness and stationarity
predicates, the index set `S_τ`, the impulse-response weights `γ_τ` and their dynamic-programming
recurrence and geometric decay bounds, the innovation scale parameter `γ`, the autoregressive
partition lower bound `R_k`, two-sided stationarity, and the `IsMaxArmaProcess` predicate.

## Main declarations

* `Papers.«arxiv-2403.16590».IsMaxArmaCoeffs`,
  `Papers.«arxiv-2403.16590».IsStationaryMaxArmaCoeffs`: well-definedness and stationarity
  constraints on `(α, β)`.
* `Papers.«arxiv-2403.16590».maxArmaIndexSet`, `Papers.«arxiv-2403.16590».gammaSeq`,
  `Papers.«arxiv-2403.16590».partialGammaSum`, `Papers.«arxiv-2403.16590».gammaParam`:
  index set `S_τ`, impulse weights `γ_τ`, truncated sums, and innovation scale `γ`.
* `Papers.«arxiv-2403.16590».arPartitionSet`, `Papers.«arxiv-2403.16590».arLowerBound`:
  partition index set `R_k` and autoregressive monomial lower bound.
* `Papers.«arxiv-2403.16590».IsTwoSidedStationary`,
  `Papers.«arxiv-2403.16590».IsMaxArmaRecursion`, `Papers.«arxiv-2403.16590».IsMaxArmaProcess`:
  two-sided stationarity and `Max-ARMA(p, q)` stochastic process predicates.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/definition.tex` (`\label{Max-ARMA:eq::Max-ARMA_definition}`):
  `IsMaxArmaCoeffs`, `IsMaxArmaRecursion`, `IsMaxArmaProcess`.
* `Sections/marginal.tex` (`\label{Max-ARMA:rmk::gamma}`, `\label{Max-ARMA:eq::gamma}`,
  `\label{Max-ARMA:eq::set}`, `\label{Max-ARMA:rmk:identifiable}`):
  `IsStationaryMaxArmaCoeffs`, `maxArmaIndexSet`, `gammaSeq`, `gammaParam`, `arPartitionSet`,
  `arLowerBound`.
* `Sections/chi.tex` (`\label{Max-ARMA:eqn:Edefn}`): `gammaSeq`, `gammaSeq_le_betaMax`,
  `gammaSeq_le_betaMax_mul_pow`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

/-! ### 1. Coefficient Vectors and Parameter Predicates -/

section Coefficients

/-- Indexed autoregressive coefficient `α_i` for `i : ℕ` (`1 ≤ i ≤ p`), returning `0` outside
the range `{1, ..., p}`. -/
def arCoeff {p : ℕ} (α : Fin p → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ p then α ⟨i - 1, by omega⟩ else 0

/-- Definitional unfolding of `arCoeff`. -/
theorem arCoeff_def {p : ℕ} (α : Fin p → ℝ) (i : ℕ) :
    arCoeff α i = if h : 1 ≤ i ∧ i ≤ p then α ⟨i - 1, by omega⟩ else 0 := by rfl

/-- Evaluation of `arCoeff` at `0`. -/
@[simp] theorem arCoeff_zero {p : ℕ} (α : Fin p → ℝ) : arCoeff α 0 = 0 := by
  simp [arCoeff_def]

/-- Evaluation of `arCoeff` at `i + 1` for `i < p`. -/
@[simp] theorem arCoeff_succ_lt {p : ℕ} (α : Fin p → ℝ) {i : ℕ} (hi : i < p) :
    arCoeff α (i + 1) = α ⟨i, hi⟩ := by
  simp [arCoeff_def, hi]

/-- Evaluation of `arCoeff` at `i.1 + 1`. -/
theorem arCoeff_fin_succ {p : ℕ} (α : Fin p → ℝ) (i : Fin p) :
    arCoeff α (i.1 + 1) = α i := by
  rw [arCoeff_succ_lt α i.2]

/-- Evaluation of `arCoeff` outside `{1, ..., p}`. -/
@[simp] theorem arCoeff_of_gt {p : ℕ} (α : Fin p → ℝ) {i : ℕ} (hi : p < i) :
    arCoeff α i = 0 := by
  simp [arCoeff_def, hi.not_ge]

/-- Indexed moving-average coefficient `β_j` for `j : ℕ` (`0 ≤ j ≤ q`), returning `0` for
`j > q`. -/
def maCoeff {q : ℕ} (β : Fin (q + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j ≤ q then β ⟨j, Nat.lt_succ_of_le h⟩ else 0

/-- Definitional unfolding of `maCoeff`. -/
theorem maCoeff_def {q : ℕ} (β : Fin (q + 1) → ℝ) (j : ℕ) :
    maCoeff β j = if h : j ≤ q then β ⟨j, Nat.lt_succ_of_le h⟩ else 0 := by rfl

/-- Evaluation of `maCoeff` at `j ≤ q`. -/
@[simp] theorem maCoeff_of_le {q : ℕ} (β : Fin (q + 1) → ℝ) {j : ℕ} (hj : j ≤ q) :
    maCoeff β j = β ⟨j, Nat.lt_succ_of_le hj⟩ := by
  simp [maCoeff_def, hj]

/-- Evaluation of `maCoeff` at `j.1`. -/
@[simp] theorem maCoeff_fin {q : ℕ} (β : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    maCoeff β j.1 = β j := by
  rw [maCoeff_of_le β (Nat.lt_succ_iff.mp j.2)]

/-- Evaluation of `maCoeff` above `q`. -/
@[simp] theorem maCoeff_of_gt {q : ℕ} (β : Fin (q + 1) → ℝ) {j : ℕ} (hj : q < j) :
    maCoeff β j = 0 := by
  simp [maCoeff_def, hj.not_ge]

/-- Maximum autoregressive coefficient `α_M = max_{1 ≤ i ≤ p} α_i` for `1 ≤ p`. -/
def alphaMax {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ α

/-- Definitional unfolding of `alphaMax`. -/
theorem alphaMax_def {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) :
    alphaMax hp α = Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ α := by rfl

/-- Each `α i` is bounded above by `alphaMax hp α`. -/
theorem le_alphaMax {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (i : Fin p) :
    α i ≤ alphaMax hp α :=
  Finset.le_sup' α (Finset.mem_univ i)

/-- Maximum moving-average coefficient `β_M = max_{0 ≤ j ≤ q} β_j`. -/
def betaMax {q : ℕ} (β : Fin (q + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty β

/-- Definitional unfolding of `betaMax`. -/
theorem betaMax_def {q : ℕ} (β : Fin (q + 1) → ℝ) :
    betaMax β = Finset.univ.sup' Finset.univ_nonempty β := by rfl

/-- Each `β j` is bounded above by `betaMax β`. -/
theorem le_betaMax {q : ℕ} (β : Fin (q + 1) → ℝ) (j : Fin (q + 1)) :
    β j ≤ betaMax β :=
  Finset.le_sup' β (Finset.mem_univ j)

/-- `betaMax` attains one of the `β j`. -/
theorem exists_eq_betaMax {q : ℕ} (β : Fin (q + 1) → ℝ) :
    ∃ j : Fin (q + 1), β j = betaMax β :=
  let ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty β
  ⟨j, hj.symm⟩

/-- Well-definedness constraints for `Max-ARMA(p, q)` coefficients (`1 ≤ p`, `0 ≤ q`):
`α_i ≥ 0`, `α_p > 0`, `β_0 = 1`, `β_j ≥ 0`, and `β_q > 0`. -/
def IsMaxArmaCoeffs {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) : Prop :=
  (∀ i : Fin p, 0 ≤ α i) ∧ 0 < α ⟨p - 1, by omega⟩ ∧
    β 0 = 1 ∧ (∀ j : Fin (q + 1), 0 ≤ β j) ∧ 0 < β ⟨q, Nat.lt_succ_self q⟩

/-- Unfolding of `IsMaxArmaCoeffs`. -/
@[simp] theorem isMaxArmaCoeffs_iff {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) :
    IsMaxArmaCoeffs hp α β ↔
      (∀ i : Fin p, 0 ≤ α i) ∧ 0 < α ⟨p - 1, by omega⟩ ∧
        β 0 = 1 ∧ (∀ j : Fin (q + 1), 0 ≤ β j) ∧ 0 < β ⟨q, Nat.lt_succ_self q⟩ :=
  Iff.rfl

/-- Stationarity constraints for `Max-ARMA(p, q)` coefficients: well-definedness together with
`α_i < 1` for all `i`. -/
def IsStationaryMaxArmaCoeffs {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) : Prop :=
  IsMaxArmaCoeffs hp α β ∧ ∀ i : Fin p, α i < 1

/-- Unfolding of `IsStationaryMaxArmaCoeffs`. -/
@[simp] theorem isStationaryMaxArmaCoeffs_iff {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) :
    IsStationaryMaxArmaCoeffs hp α β ↔
      IsMaxArmaCoeffs hp α β ∧ ∀ i : Fin p, α i < 1 :=
  Iff.rfl

/-- Nonnegativity of `α i` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.alpha_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) (i : Fin p) : 0 ≤ α i :=
  h.1 i

/-- Strict positivity of `α_p` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.alpha_last_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) : 0 < α ⟨p - 1, by omega⟩ :=
  h.2.1

/-- Normalization `β_0 = 1` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.beta_zero {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) : β 0 = 1 :=
  h.2.2.1

/-- Nonnegativity of `β j` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.beta_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) (j : Fin (q + 1)) : 0 ≤ β j :=
  h.2.2.2.1 j

/-- Strict positivity of `alphaMax` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.alphaMax_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) : 0 < alphaMax hp α :=
  lt_of_lt_of_le h.alpha_last_pos (le_alphaMax hp α _)

/-- `1 ≤ betaMax β` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.one_le_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) : 1 ≤ betaMax β :=
  h.beta_zero ▸ le_betaMax β 0

/-- Strict positivity of `betaMax` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.betaMax_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) : 0 < betaMax β :=
  lt_of_lt_of_le zero_lt_one h.one_le_betaMax

/-- Strict upper bound `α i < 1` from `IsStationaryMaxArmaCoeffs`. -/
theorem IsStationaryMaxArmaCoeffs.alpha_lt_one {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (i : Fin p) : α i < 1 :=
  h.2 i

/-- Strict upper bound `alphaMax hp α < 1` from `IsStationaryMaxArmaCoeffs`. -/
theorem IsStationaryMaxArmaCoeffs.alphaMax_lt_one {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) : alphaMax hp α < 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ α
  rw [alphaMax_def, hi]
  exact h.alpha_lt_one i

/-- Nonnegativity of `arCoeff α i` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.arCoeff_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) (i : ℕ) : 0 ≤ arCoeff α i := by
  rw [arCoeff_def]
  split_ifs with hi
  · exact h.alpha_nonneg _
  · exact le_rfl

/-- Nonnegativity of `maCoeff β j` from `IsMaxArmaCoeffs`. -/
theorem IsMaxArmaCoeffs.maCoeff_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsMaxArmaCoeffs hp α β) (j : ℕ) : 0 ≤ maCoeff β j := by
  rw [maCoeff_def]
  split_ifs with hj
  · exact h.beta_nonneg _
  · exact le_rfl

end Coefficients

/-! ### 2. Index Set `S_τ`, Impulse Weights `γ_τ`, and Innovation Scale `γ` -/

section ImpulseWeights

/-- Finite index set `S_τ` of tuples `(j, a)` with `j ∈ {0, ..., q}`, `a_i ∈ {0, ..., τ}`,
and `j + ∑_{i=1}^p i * a_i = τ`. -/
def maxArmaIndexSet (p q τ : ℕ) : Finset (Fin (q + 1) × (Fin p → Fin (τ + 1))) :=
  Finset.univ.filter (fun ja ↦ ja.1.1 + ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = τ)

/-- Membership criterion for `maxArmaIndexSet`. -/
@[simp] theorem mem_maxArmaIndexSet {p q τ : ℕ}
    {ja : Fin (q + 1) × (Fin p → Fin (τ + 1))} :
    ja ∈ maxArmaIndexSet p q τ ↔
      ja.1.1 + ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = τ := by
  simp [maxArmaIndexSet]

/-- When `1 ≤ p`, `maxArmaIndexSet p q τ` is always nonempty via `j = 0, a₁ = τ`. -/
theorem maxArmaIndexSet_nonempty {p : ℕ} (hp : 1 ≤ p) (q τ : ℕ) :
    (maxArmaIndexSet p q τ).Nonempty := by
  let a0 : Fin p → Fin (τ + 1) := fun i ↦ if i.1 = 0 then ⟨τ, Nat.lt_succ_self τ⟩ else 0
  refine ⟨((0 : Fin (q + 1)), a0), mem_maxArmaIndexSet.mpr ?_⟩
  have hsum : ∑ i : Fin p, (i.1 + 1) * (a0 i).1 = τ := by
    rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
    · simp [a0]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [a0, hi0]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) hmem
  simpa using hsum

/-- Impulse-response weight `γ_τ = max_{(j, a) ∈ S_τ} β_j * ∏_{i=1}^p α_i^{a_i}` at lag `τ`.
Under `0 ≤ α_i`, terms with `α_i = 0` and `a_i > 0` evaluate to `0`. -/
def gammaSeq {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (τ : ℕ) : ℝ :=
  (maxArmaIndexSet p q τ).sup' (maxArmaIndexSet_nonempty hp q τ)
    (fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1)

/-- Definitional unfolding of `gammaSeq`. -/
theorem gammaSeq_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (τ : ℕ) :
    gammaSeq hp α β τ =
      (maxArmaIndexSet p q τ).sup' (maxArmaIndexSet_nonempty hp q τ)
        (fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1) := by
  rfl

/-- Lower bound on `gammaSeq` from any feasible index tuple in `maxArmaIndexSet`. -/
theorem le_gammaSeq_of_mem {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    {τ : ℕ} {ja : Fin (q + 1) × (Fin p → Fin (τ + 1))}
    (hja : ja ∈ maxArmaIndexSet p q τ) :
    β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1 ≤ gammaSeq hp α β τ :=
  Finset.le_sup' (f := fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1) hja

/-- Witness existence of an index tuple attaining `gammaSeq`. -/
theorem exists_mem_eq_gammaSeq {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (τ : ℕ) :
    ∃ ja ∈ maxArmaIndexSet p q τ, β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1 = gammaSeq hp α β τ :=
  let ⟨ja, hja, heq⟩ := Finset.exists_mem_eq_sup' (maxArmaIndexSet_nonempty hp q τ)
    (fun ja ↦ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1)
  ⟨ja, hja, heq.symm⟩

/-- Characterization of `gammaSeq` at `0`: `γ_0 = β_0`. -/
theorem gammaSeq_zero {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) :
    gammaSeq hp α β 0 = β 0 := by
  have hmem : ((0 : Fin (q + 1)), fun _ : Fin p ↦ (0 : Fin 1)) ∈ maxArmaIndexSet p q 0 := by
    simp [mem_maxArmaIndexSet]
  refine le_antisymm ?_ ?_
  · rw [gammaSeq_def, Finset.sup'_le_iff]
    intro ja hja
    rw [mem_maxArmaIndexSet] at hja
    have hj0 : ja.1 = 0 := Fin.ext (by
      have h0 : ja.1.1 = 0 := by omega
      simpa using h0)
    have ha0 : ∀ i : Fin p, (ja.2 i).1 = 0 := fun i ↦ by
      simp [Fin.eq_zero (ja.2 i)]
    simp [hj0]
  · have hle := le_gammaSeq_of_mem hp α β hmem
    simpa only [Fin.val_zero, pow_zero, Finset.prod_const_one, mul_one] using hle

/-- `gammaSeq` is always nonnegative when coefficients are nonnegative. -/
theorem gammaSeq_nonneg {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsMaxArmaCoeffs hp α β) (τ : ℕ) : 0 ≤ gammaSeq hp α β τ := by
  obtain ⟨ja, hja⟩ := maxArmaIndexSet_nonempty hp q τ
  have hterm : 0 ≤ β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1 :=
    mul_nonneg (h.beta_nonneg ja.1) (Finset.prod_nonneg fun i _ ↦ pow_nonneg (h.alpha_nonneg i) _)
  exact hterm.trans (le_gammaSeq_of_mem hp α β hja)

/-- `maCoeff β τ ≤ gammaSeq hp α β τ` for all `τ`. -/
theorem maCoeff_le_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsMaxArmaCoeffs hp α β) (τ : ℕ) : maCoeff β τ ≤ gammaSeq hp α β τ := by
  by_cases hτ : τ ≤ q
  · rw [maCoeff_of_le β hτ]
    let ja : Fin (q + 1) × (Fin p → Fin (τ + 1)) := (⟨τ, Nat.lt_succ_of_le hτ⟩, fun _ ↦ 0)
    have hmem : ja ∈ maxArmaIndexSet p q τ := by
      simp [mem_maxArmaIndexSet, ja]
    simpa [ja] using le_gammaSeq_of_mem hp α β hmem
  · rw [maCoeff_of_gt β (not_le.mp hτ)]
    exact gammaSeq_nonneg h τ

/-- Autoregressive step inequality `α_i * γ_s ≤ γ_{s + i + 1}` for `i : Fin p`. -/
theorem alpha_mul_gammaSeq_le {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (i : Fin p) (s : ℕ) :
    α i * gammaSeq hp α β s ≤ gammaSeq hp α β (s + (i.1 + 1)) := by
  obtain ⟨ja, hja, hval⟩ := exists_mem_eq_gammaSeq hp α β s
  rw [← hval]
  have hja' : ja.1.1 + ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 = s := mem_maxArmaIndexSet.mp hja
  let b : Fin p → Fin (s + (i.1 + 1) + 1) := fun k ↦
    if hk : k = i then ⟨(ja.2 k).1 + 1, by
      have hk_le : (ja.2 k).1 ≤ s := (ja.2 k).2 |> Nat.lt_succ_iff.mp
      omega⟩
    else ⟨(ja.2 k).1, by
      have hk_le : (ja.2 k).1 ≤ s := (ja.2 k).2 |> Nat.lt_succ_iff.mp
      omega⟩
  have hsum : ∑ k : Fin p, (k.1 + 1) * (b k).1 =
      (i.1 + 1) + ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
    have hb_eq : (fun k : Fin p ↦ (k.1 + 1) * (b k).1) =
        fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1 + if k = i then (i.1 + 1) else 0 := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [b, mul_add]
      · simp [b, hk]
    rw [hb_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
      add_comm]
  have hmem : (ja.1, b) ∈ maxArmaIndexSet p q (s + (i.1 + 1)) := by
    rw [mem_maxArmaIndexSet]
    dsimp only
    rw [hsum]
    omega
  have hprod : ∏ k : Fin p, α k ^ (b k).1 = α i * ∏ k : Fin p, α k ^ (ja.2 k).1 := by
    have hsplit : (∏ k : Fin p, α k ^ (b k).1) =
        α i ^ (b i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i)).symm
    have hsplit' : (∏ k : Fin p, α k ^ (ja.2 k).1) =
        α i ^ (ja.2 i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i)).symm
    have herase : ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 =
        ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ i := (Finset.mem_erase.mp hk).1
      simp [b, hne]
    rw [hsplit, hsplit', herase]
    have hbi : (b i).1 = (ja.2 i).1 + 1 := by simp [b]
    rw [hbi, pow_succ']
    ring
  have hbound := le_gammaSeq_of_mem hp α β hmem
  rw [hprod] at hbound
  nlinarith

/-- Dynamic-programming recursion for `gammaSeq` at every positive lag `τ ≥ 1`:
`γ_τ = max(maCoeff β τ, max_{i : Fin p, i.1 + 1 ≤ τ} α_i * γ_{τ - (i.1 + 1)})`. -/
theorem gammaSeq_eq_max_dp {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsMaxArmaCoeffs hp α β) {τ : ℕ} (hτ : 1 ≤ τ) :
    gammaSeq hp α β τ =
      max (maCoeff β τ)
        ((Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ τ)).sup'
          ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
          (fun i ↦ α i * gammaSeq hp α β (τ - (i.1 + 1)))) := by
  refine le_antisymm ?_ ?_
  · rw [gammaSeq_def, Finset.sup'_le_iff]
    intro ja hja
    rw [mem_maxArmaIndexSet] at hja
    by_cases ha0 : ∃ i : Fin p, 1 ≤ (ja.2 i).1
    · obtain ⟨i, hi⟩ := ha0
      have hterm_le : (i.1 + 1) * (ja.2 i).1 ≤ ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 :=
        Finset.single_le_sum (f := fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1)
          (fun k _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hsum_le : ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 ≤ τ := by omega
      have h1 : (i.1 + 1) * (ja.2 i).1 ≤ τ := hterm_le.trans hsum_le
      have h2 : i.1 + 1 ≤ (i.1 + 1) * (ja.2 i).1 := Nat.le_mul_of_pos_right _ hi
      have hi_le : i.1 + 1 ≤ τ := h2.trans h1
      set s := τ - (i.1 + 1)
      have hi_sub_le : (ja.2 i).1 - 1 ≤ s := by
        have hmul : (i.1 + 1) * ((ja.2 i).1 - 1) + (i.1 + 1) = (i.1 + 1) * (ja.2 i).1 := by
          rw [← mul_add_one, Nat.sub_add_cancel hi]
        have hle_mul : (ja.2 i).1 - 1 ≤ (i.1 + 1) * ((ja.2 i).1 - 1) :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos i.1)
        omega
      let b : Fin p → Fin (s + 1) := fun k ↦
        if hk : k = i then ⟨(ja.2 k).1 - 1, by rw [hk]; omega⟩
        else ⟨(ja.2 k).1, by
          have hk_mul : (ja.2 k).1 ≤ (k.1 + 1) * (ja.2 k).1 :=
            Nat.le_mul_of_pos_left _ (Nat.succ_pos k.1)
          have hpair : (i.1 + 1) * (ja.2 i).1 + (k.1 + 1) * (ja.2 k).1 ≤
              ∑ m : Fin p, (m.1 + 1) * (ja.2 m).1 :=
            Finset.add_le_sum (f := fun m : Fin p ↦ (m.1 + 1) * (ja.2 m).1)
              (fun m _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ k)
              (Ne.symm hk)
          omega⟩
      have hsum_b : ∑ k : Fin p, (k.1 + 1) * (b k).1 + (i.1 + 1) =
          ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 := by
        have hb_eq : (fun k : Fin p ↦ (k.1 + 1) * (ja.2 k).1) =
            fun k : Fin p ↦ (k.1 + 1) * (b k).1 + if k = i then (i.1 + 1) else 0 := by
          ext k
          by_cases hk : k = i
          · subst hk
            have hbi : (b k).1 + 1 = (ja.2 k).1 := by
              have hbval : (b k).1 = (ja.2 k).1 - 1 := by simp [b]
              omega
            calc (k.1 + 1) * (ja.2 k).1
                = (k.1 + 1) * ((b k).1 + 1) := by rw [hbi]
              _ = (k.1 + 1) * (b k).1 + (k.1 + 1) := by ring
              _ = (k.1 + 1) * (b k).1 + if k = k then (k.1 + 1) else 0 := by simp
          · simp [b, hk]
        rw [hb_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
      have hmem_s : (ja.1, b) ∈ maxArmaIndexSet p q s := by
        rw [mem_maxArmaIndexSet]
        dsimp only
        have hja_eq : ja.1.1 + ∑ k : Fin p, (k.1 + 1) * (ja.2 k).1 = τ := hja
        omega
      have hprod : (∏ k : Fin p, α k ^ (ja.2 k).1) = α i * ∏ k : Fin p, α k ^ (b k).1 := by
        have hsplit : (∏ k : Fin p, α k ^ (ja.2 k).1) =
            α i ^ (ja.2 i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (ja.2 k).1) (Finset.mem_univ i)).symm
        have hsplit' : (∏ k : Fin p, α k ^ (b k).1) =
            α i ^ (b i).1 * ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ α k ^ (b k).1) (Finset.mem_univ i)).symm
        have herase : ∏ k ∈ Finset.univ.erase i, α k ^ (ja.2 k).1 =
            ∏ k ∈ Finset.univ.erase i, α k ^ (b k).1 := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hne : k ≠ i := (Finset.mem_erase.mp hk).1
          simp [b, hne]
        rw [hsplit, hsplit', herase]
        have hbi : (ja.2 i).1 = (b i).1 + 1 := by
          have hbval : (b i).1 = (ja.2 i).1 - 1 := by simp [b]
          omega
        rw [hbi, pow_succ']
        ring
      have hle_s : β ja.1 * ∏ k : Fin p, α k ^ (b k).1 ≤ gammaSeq hp α β s :=
        le_gammaSeq_of_mem hp α β hmem_s
      have hle_prod : β ja.1 * ∏ k : Fin p, α k ^ (ja.2 k).1 ≤ α i * gammaSeq hp α β s := by
        rw [hprod]
        calc β ja.1 * (α i * ∏ k : Fin p, α k ^ (b k).1)
            = α i * (β ja.1 * ∏ k : Fin p, α k ^ (b k).1) := by ring
          _ ≤ α i * gammaSeq hp α β s := mul_le_mul_of_nonneg_left hle_s (h.alpha_nonneg i)
      refine le_trans hle_prod (le_max_of_le_right ?_)
      exact Finset.le_sup' (f := fun k : Fin p ↦ α k * gammaSeq hp α β (τ - (k.1 + 1)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_le⟩)
    · push Not at ha0
      have haz : ∀ i : Fin p, (ja.2 i).1 = 0 := fun i ↦ Nat.lt_one_iff.mp (ha0 i)
      have hj_eq : ja.1.1 = τ := by
        have hsum0 : ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by simp [haz i]
        omega
      have hj_le : τ ≤ q := hj_eq ▸ Nat.lt_succ_iff.mp ja.1.2
      have hprod1 : ∏ i : Fin p, α i ^ (ja.2 i).1 = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [haz i]
      have hbeq : β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1 = maCoeff β τ := by
        rw [hprod1, mul_one, maCoeff_of_le β hj_le]
        congr 1
        exact Fin.ext hj_eq
      rw [hbeq]
      exact le_max_left _ _
  · refine max_le (maCoeff_le_gammaSeq h τ) ?_
    refine Finset.sup'_le _ _ fun i hi ↦ ?_
    have hi_le : i.1 + 1 ≤ τ := (Finset.mem_filter.mp hi).2
    have hstep := alpha_mul_gammaSeq_le hp α β i (τ - (i.1 + 1))
    rwa [Nat.sub_add_cancel hi_le] at hstep

/-- Uniform upper bound `γ_τ ≤ betaMax β` under stationarity `α_i < 1`. -/
theorem gammaSeq_le_betaMax {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (τ : ℕ) : gammaSeq hp α β τ ≤ betaMax β := by
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja _
  have hprod : ∏ i : Fin p, α i ^ (ja.2 i).1 ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ pow_nonneg (h.1.alpha_nonneg i) _)
      (fun i _ ↦ pow_le_one₀ (h.1.alpha_nonneg i) (h.alpha_lt_one i).le)
  calc β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1
      ≤ β ja.1 * 1 := mul_le_mul_of_nonneg_left hprod (h.1.beta_nonneg ja.1)
    _ = β ja.1 := mul_one _
    _ ≤ betaMax β := le_betaMax β ja.1

/-- Geometric decay bound `γ_τ ≤ betaMax β * (alphaMax hp α) ^ ((τ - q) / p)`. -/
theorem gammaSeq_le_betaMax_mul_pow {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (h : IsStationaryMaxArmaCoeffs hp α β) (τ : ℕ) :
    gammaSeq hp α β τ ≤ betaMax β * (alphaMax hp α) ^ ((τ - q) / p) := by
  rw [gammaSeq_def, Finset.sup'_le_iff]
  intro ja hja
  rw [mem_maxArmaIndexSet] at hja
  set r := alphaMax hp α
  have hr_pos : 0 < r := h.1.alphaMax_pos
  have hr_le : r ≤ 1 := h.alphaMax_lt_one.le
  have hdiv : (τ - q) / p ≤ ∑ i : Fin p, (ja.2 i).1 := by
    refine Nat.div_le_of_le_mul ?_
    have hq : ja.1.1 ≤ q := Nat.lt_succ_iff.mp ja.1.2
    have hp_sum : ∑ i : Fin p, (i.1 + 1) * (ja.2 i).1 ≤ ∑ i : Fin p, p * (ja.2 i).1 :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (by omega)
    rw [← Finset.mul_sum] at hp_sum
    omega
  have hprod : ∏ i : Fin p, α i ^ (ja.2 i).1 ≤ r ^ ((τ - q) / p) := by
    calc ∏ i : Fin p, α i ^ (ja.2 i).1
        ≤ ∏ i : Fin p, r ^ (ja.2 i).1 :=
          Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (h.1.alpha_nonneg i) _)
            (fun i _ ↦ pow_le_pow_left₀ (h.1.alpha_nonneg i) (le_alphaMax hp α i) _)
      _ = r ^ (∑ i : Fin p, (ja.2 i).1) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ r ^ ((τ - q) / p) := pow_le_pow_of_le_one hr_pos.le hr_le hdiv
  calc β ja.1 * ∏ i : Fin p, α i ^ (ja.2 i).1
      ≤ betaMax β * r ^ ((τ - q) / p) :=
        mul_le_mul (le_betaMax β ja.1) hprod
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (h.1.alpha_nonneg i) _)
          (h.1.betaMax_pos.le)

/-- Summability of `γ_τ` under stationarity `IsStationaryMaxArmaCoeffs`. -/
theorem summable_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : Summable (gammaSeq hp α β) := by
  set r := alphaMax hp α
  have hr_nonneg : 0 ≤ r := h.1.alphaMax_pos.le
  have hr_lt : r < 1 := h.alphaMax_lt_one
  have hgeo : Summable (fun m : ℕ ↦ betaMax β * r ^ m) :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left (betaMax β)
  have hmaj : Summable (fun τ : ℕ ↦ betaMax β * r ^ ((τ - q) / p)) := by
    refine summable_of_sum_range_le (fun τ ↦ mul_nonneg h.1.betaMax_pos.le (pow_nonneg hr_nonneg _))
      (c := q * betaMax β + (p : ℝ) * ∑' m : ℕ, betaMax β * r ^ m) fun N ↦ ?_
    calc ∑ τ ∈ Finset.range N, betaMax β * r ^ ((τ - q) / p)
        ≤ ∑ τ ∈ Finset.range (q + N * p), betaMax β * r ^ ((τ - q) / p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by nlinarith))
            (fun _ _ _ ↦ mul_nonneg h.1.betaMax_pos.le (pow_nonneg hr_nonneg _))
      _ = ∑ τ ∈ Finset.range q, betaMax β * r ^ ((τ - q) / p) +
            ∑ k ∈ Finset.range (N * p), betaMax β * r ^ (k / p) := by
          rw [Finset.sum_range_add]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp
      _ ≤ q * betaMax β + p * ∑ m ∈ Finset.range N, betaMax β * r ^ m := by
          have h1 : ∑ τ ∈ Finset.range q, betaMax β * r ^ ((τ - q) / p) ≤ q * betaMax β := by
            calc ∑ τ ∈ Finset.range q, betaMax β * r ^ ((τ - q) / p)
                ≤ ∑ _τ ∈ Finset.range q, betaMax β := by
                  refine Finset.sum_le_sum fun τ _ ↦ ?_
                  exact mul_le_of_le_one_right h.1.betaMax_pos.le
                    (pow_le_one₀ hr_nonneg hr_lt.le)
              _ = q * betaMax β := by simp
          have h2 : ∑ k ∈ Finset.range (N * p), betaMax β * r ^ (k / p) =
              p * ∑ m ∈ Finset.range N, betaMax β * r ^ m := by
            have hp_pos : 0 < p := hp
            have hbi : ∑ k ∈ Finset.range (N * p), betaMax β * r ^ (k / p) =
                ∑ m ∈ Finset.range N, ∑ j ∈ Finset.range p, betaMax β * r ^ ((m * p + j) / p) := by
              clear h1 hgeo
              induction N with
              | zero => simp
              | succ n ihn =>
                rw [Nat.succ_mul, Finset.sum_range_add, ihn, Finset.sum_range_add]
                simp
            rw [hbi]
            have hinner : ∀ m : ℕ,
                ∑ j ∈ Finset.range p, betaMax β * r ^ ((m * p + j) / p) =
                  (p : ℝ) * (betaMax β * r ^ m) := fun m ↦ by
              have hcongr : ∑ j ∈ Finset.range p, betaMax β * r ^ ((m * p + j) / p) =
                  ∑ _j ∈ Finset.range p, betaMax β * r ^ m := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hj_lt : j < p := Finset.mem_range.mp hj
                have hdiv_eq : (m * p + j) / p = m := by
                  rw [Nat.mul_comm m p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hj_lt, add_zero]
                rw [hdiv_eq]
              rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            simp_rw [hinner, ← Finset.mul_sum]
          have h3 : (p : ℝ) * ∑ m ∈ Finset.range N, betaMax β * r ^ m ≤
              (p : ℝ) * ∑' m : ℕ, betaMax β * r ^ m :=
            mul_le_mul_of_nonneg_left
              (hgeo.sum_le_tsum (Finset.range N) fun m _ ↦
                mul_nonneg h.1.betaMax_pos.le (pow_nonneg hr_nonneg _))
              (Nat.cast_nonneg p)
          linarith
      _ ≤ q * betaMax β + (p : ℝ) * ∑' m : ℕ, betaMax β * r ^ m := by
          gcongr
          exact hgeo.sum_le_tsum (Finset.range N) fun m _ ↦
            mul_nonneg h.1.betaMax_pos.le (pow_nonneg hr_nonneg _)
  exact Summable.of_nonneg_of_le (gammaSeq_nonneg h.1) (gammaSeq_le_betaMax_mul_pow h) hmaj

/-- `1 ≤ ∑' τ, gammaSeq hp α β τ` under stationarity. -/
theorem one_le_tsum_gammaSeq {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) : 1 ≤ ∑' τ : ℕ, gammaSeq hp α β τ := by
  have h0 : gammaSeq hp α β 0 ≤ ∑' τ : ℕ, gammaSeq hp α β τ :=
    (summable_gammaSeq h).le_tsum 0 fun τ _ ↦ gammaSeq_nonneg h.1 τ
  rwa [gammaSeq_zero, h.1.beta_zero] at h0

/-- Partial sum `∑_{τ=0}^N γ_τ` used for numerical truncation of `γ`. -/
def partialGammaSum {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (N : ℕ) : ℝ :=
  ∑ τ ∈ Finset.range (N + 1), gammaSeq hp α β τ

/-- Definitional unfolding of `partialGammaSum`. -/
theorem partialGammaSum_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (N : ℕ) :
    partialGammaSum hp α β N = ∑ τ ∈ Finset.range (N + 1), gammaSeq hp α β τ := by rfl

/-- Innovation Fréchet scale parameter `γ = σ * (∑_{τ=0}^∞ γ_τ)⁻¹`. -/
noncomputable def gammaParam {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (σ : ℝ) : ℝ :=
  σ * (∑' τ : ℕ, gammaSeq hp α β τ)⁻¹

/-- Definitional unfolding of `gammaParam`. -/
theorem gammaParam_def {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    (σ : ℝ) :
    gammaParam hp α β σ = σ * (∑' τ : ℕ, gammaSeq hp α β τ)⁻¹ := by rfl

/-- Under stationarity and `0 < σ`, `0 < gammaParam hp α β σ`. -/
theorem gammaParam_pos {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {σ : ℝ} (hσ : 0 < σ) :
    0 < gammaParam hp α β σ := by
  rw [gammaParam_def]
  exact mul_pos hσ (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h)))

/-- Under stationarity and `0 < σ`, `gammaParam hp α β σ ≤ σ`. -/
theorem gammaParam_le_sigma {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {σ : ℝ} (hσ : 0 < σ) :
    gammaParam hp α β σ ≤ σ := by
  rw [gammaParam_def]
  exact mul_le_of_le_one_right hσ.le (inv_le_one_of_one_le₀ (one_le_tsum_gammaSeq h))

/-- Product identity `gammaParam hp α β σ * ∑' τ, gammaSeq hp α β τ = σ`. -/
theorem gammaParam_mul_tsum {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) (σ : ℝ) :
    gammaParam hp α β σ * ∑' τ : ℕ, gammaSeq hp α β τ = σ := by
  have hne : ∑' τ : ℕ, gammaSeq hp α β τ ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_tsum_gammaSeq h)).ne'
  rw [gammaParam_def, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- Specialization of `gammaSeq` for `Max-ARMA(1, 0)`: `γ_τ = α₁^τ`. -/
theorem gammaSeq_one_zero {α : Fin 1 → ℝ} {β : Fin 1 → ℝ} (hβ : β 0 = 1) (τ : ℕ) :
    gammaSeq (le_refl 1) α β τ = α 0 ^ τ := by
  refine le_antisymm ?_ ?_
  · rw [gammaSeq_def, Finset.sup'_le_iff]
    intro ja hja
    rw [mem_maxArmaIndexSet] at hja
    have hj0 : ja.1 = 0 := Fin.eq_zero ja.1
    have ha0 : (ja.2 0).1 = τ := by
      have : ja.1.1 + ∑ i : Fin 1, (i.1 + 1) * (ja.2 i).1 = τ := hja
      simpa [hj0] using this
    rw [hj0, hβ, one_mul, Fin.prod_univ_one, ha0]
  · let ja : Fin 1 × (Fin 1 → Fin (τ + 1)) := (0, fun _ ↦ ⟨τ, Nat.lt_succ_self τ⟩)
    have hmem : ja ∈ maxArmaIndexSet 1 0 τ := by simp [mem_maxArmaIndexSet, ja]
    have hle := le_gammaSeq_of_mem (le_refl 1) α β hmem
    simpa [ja, hβ] using hle

/-- Specialization of `gammaParam` for `Max-ARMA(1, 0)` with unit Fréchet marginals (`σ = 1`):
`γ = 1 - α₁`. -/
theorem gammaParam_one_zero {α : Fin 1 → ℝ} {β : Fin 1 → ℝ}
    (h : IsStationaryMaxArmaCoeffs (le_refl 1) α β) :
    gammaParam (le_refl 1) α β 1 = 1 - α 0 := by
  have hsum : ∑' τ : ℕ, gammaSeq (le_refl 1) α β τ = (1 - α 0)⁻¹ := by
    simp_rw [gammaSeq_one_zero h.1.beta_zero]
    exact tsum_geometric_of_lt_one (h.1.alpha_nonneg 0) (h.alpha_lt_one 0)
  rw [gammaParam_def, one_mul, hsum, inv_inv]

end ImpulseWeights

/-! ### 3. Autoregressive Partition Index Set `R_k` and Lower Bound -/

section ArLowerBound

/-- Partition index set `R_k` of exponent vectors `a : Fin p → Fin (k + 1)` using only indices
`< k` (`k ≤ i + 1 → a_i = 0`) with `∑_{i=1}^p i * a_i = k`. -/
def arPartitionSet (p k : ℕ) : Finset (Fin p → Fin (k + 1)) :=
  Finset.univ.filter (fun a ↦
    (∀ i : Fin p, k ≤ i.1 + 1 → a i = 0) ∧ ∑ i : Fin p, (i.1 + 1) * (a i).1 = k)

/-- Membership criterion for `arPartitionSet`. -/
@[simp] theorem mem_arPartitionSet {p k : ℕ} {a : Fin p → Fin (k + 1)} :
    a ∈ arPartitionSet p k ↔
      (∀ i : Fin p, k ≤ i.1 + 1 → a i = 0) ∧ ∑ i : Fin p, (i.1 + 1) * (a i).1 = k := by
  simp [arPartitionSet]

/-- When `1 ≤ p` and `2 ≤ k`, `arPartitionSet p k` is always nonempty (`a_1 = k`). -/
theorem arPartitionSet_nonempty {p k : ℕ} (hp : 1 ≤ p) (hk : 2 ≤ k) :
    (arPartitionSet p k).Nonempty := by
  let a0 : Fin p → Fin (k + 1) :=
    fun i ↦ if i.1 = 0 then ⟨k, Nat.lt_succ_self k⟩ else (0 : Fin (k + 1))
  refine ⟨a0, mem_arPartitionSet.mpr ⟨?_, ?_⟩⟩
  · intro i hi
    have hi0 : i.1 ≠ 0 := by omega
    simp [a0, hi0]
  · rw [Finset.sum_eq_single (⟨0, hp⟩ : Fin p)]
    · simp [a0]
    · intro i _ hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
      simp [a0, hi0]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨0, hp⟩ : Fin p)) hmem

/-- Autoregressive monomial lower bound `max_{a ∈ R_k} ∏_{i < k} α_i^{a_i}` for `2 ≤ k`. -/
def arLowerBound {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  (arPartitionSet p k).sup' (arPartitionSet_nonempty hp hk)
    (fun a ↦ ∏ i : Fin p, α i ^ (a i).1)

/-- Definitional unfolding of `arLowerBound`. -/
theorem arLowerBound_def {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) {k : ℕ} (hk : 2 ≤ k) :
    arLowerBound hp α hk =
      (arPartitionSet p k).sup' (arPartitionSet_nonempty hp hk)
        (fun a ↦ ∏ i : Fin p, α i ^ (a i).1) := by
  rfl

/-- Lower bound on `arLowerBound` from any element of `arPartitionSet`. -/
theorem le_arLowerBound_of_mem {p : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) {k : ℕ} (hk : 2 ≤ k)
    {a : Fin p → Fin (k + 1)} (ha : a ∈ arPartitionSet p k) :
    ∏ i : Fin p, α i ^ (a i).1 ≤ arLowerBound hp α hk :=
  Finset.le_sup' (f := fun a ↦ ∏ i : Fin p, α i ^ (a i).1) ha

/-- `arLowerBound` is nonnegative when `α_i ≥ 0`. -/
theorem arLowerBound_nonneg {p : ℕ} (hp : 1 ≤ p) {α : Fin p → ℝ} (hα : ∀ i : Fin p, 0 ≤ α i)
    {k : ℕ} (hk : 2 ≤ k) : 0 ≤ arLowerBound hp α hk := by
  obtain ⟨a, ha⟩ := arPartitionSet_nonempty hp hk
  exact (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hα i) _).trans (le_arLowerBound_of_mem hp α hk ha)

end ArLowerBound

/-! ### 4. Two-Sided Stationarity and Max-ARMA(p, q) Process Predicates -/

section ProcessDefs

/-- Strict stationarity of a two-sided discrete-time stochastic process `X : ℤ → Ω → α`:
`P` is a probability measure, each coordinate `X t` is `AEMeasurable`, and all finite-dimensional
block laws are invariant under integer time shifts. -/
def IsTwoSidedStationary {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (X : ℤ → Ω → α) : Prop :=
  IsProbabilityMeasure P ∧ (∀ t : ℤ, AEMeasurable (X t) P) ∧
    ∀ (m : ℤ) (n : ℕ) (k : Fin n → ℤ),
      TauCeti.Probability.blockLaw P X (fun i ↦ m + k i) = TauCeti.Probability.blockLaw P X k

/-- Unfolding of `IsTwoSidedStationary`. -/
@[simp] theorem isTwoSidedStationary_iff {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (P : Measure Ω) (X : ℤ → Ω → α) :
    IsTwoSidedStationary P X ↔
      IsProbabilityMeasure P ∧ (∀ t : ℤ, AEMeasurable (X t) P) ∧
        ∀ (m : ℤ) (n : ℕ) (k : Fin n → ℤ),
          TauCeti.Probability.blockLaw P X (fun i ↦ m + k i) = TauCeti.Probability.blockLaw P X k :=
  Iff.rfl

/-- Coordinate marginal laws of a two-sided stationary process agree with time `0`. -/
theorem IsTwoSidedStationary.hasLaw_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : ℤ → Ω → α} (hX : IsTwoSidedStationary P X)
    {μ : Measure α} (h0 : HasLaw (X 0) μ P) (t : ℤ) : HasLaw (X t) μ P := by
  refine ⟨hX.2.1 t, ?_⟩
  have hblk := hX.2.2 t 1 (fun _ ↦ 0)
  have hmap := congrArg (Measure.map fun v : Fin 1 → α ↦ v 0) hblk
  have hm1 : AEMeasurable (fun ω (i : Fin 1) ↦ X (t + 0) ω) P :=
    aemeasurable_pi_iff.mpr fun _ ↦ by simpa using hX.2.1 t
  have hm0 : AEMeasurable (fun ω (i : Fin 1) ↦ X 0 ω) P :=
    aemeasurable_pi_iff.mpr fun _ ↦ hX.2.1 0
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
    Measure.map_congr hm1.ae_eq_mk, Measure.map_congr hm0.ae_eq_mk,
    Measure.map_map (measurable_pi_apply 0) hm1.measurable_mk,
    Measure.map_map (measurable_pi_apply 0) hm0.measurable_mk] at hmap
  have hL : (fun v : Fin 1 → α ↦ v 0) ∘ hm1.mk _ =ᵐ[P] X t :=
    hm1.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω]
  have hR : (fun v : Fin 1 → α ↦ v 0) ∘ hm0.mk _ =ᵐ[P] X 0 :=
    hm0.ae_eq_mk.symm.mono fun ω hω ↦ by simp [hω]
  rw [Measure.map_congr hL, Measure.map_congr hR, h0.map_eq] at hmap
  exact hmap

/-- Restriction of a two-sided stationary process `X : ℤ → Ω → α` starting at any `t₀ : ℤ`
is a stationary `ℕ`-indexed process in the sense of `ProbabilityTheory.IsStationaryProcess`. -/
theorem IsTwoSidedStationary.isStationaryProcess {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : ℤ → Ω → α} (hX : IsTwoSidedStationary P X)
    (t₀ : ℤ) : ProbabilityTheory.IsStationaryProcess (fun n : ℕ ↦ fun ω ↦ X (t₀ + n) ω) P := by
  let _ : IsProbabilityMeasure P := hX.1
  have hm : ∀ n : ℕ, AEMeasurable (fun ω ↦ X (t₀ + n) ω) P := fun n ↦ hX.2.1 _
  rw [ProbabilityTheory.isStationaryProcess_iff_forall_blockLaw_eq_prefixLaw hm]
  intro n m
  rw [TauCeti.Probability.prefixLaw_def]
  have h1 := hX.2.2 (m : ℤ) n (fun i : Fin n ↦ t₀ + (i.1 : ℤ))
  have hfun1 : (fun i : Fin n ↦ (m : ℤ) + (t₀ + (i.1 : ℤ))) =
      fun i : Fin n ↦ t₀ + ((m + i.1 : ℕ) : ℤ) := by
    ext i; push_cast; ring
  rw [hfun1] at h1
  simpa [TauCeti.Probability.blockLaw_def] using h1

/-- Pointwise `Max-ARMA(p, q)` recurrence holding almost surely at every time `t : ℤ`:
`X_t = max(max_{1 ≤ i ≤ p} α_i X_{t-i}, max_{0 ≤ j ≤ q} β_j Z_{t-j})`. -/
def IsMaxArmaRecursion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Z : ℤ → Ω → ℝ) {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) : Prop :=
  ∀ t : ℤ, ∀ᵐ ω ∂P,
    X t ω = max
      (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦ α i * X (t - (i.1 + 1)) ω)
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω)

/-- Unfolding of `IsMaxArmaRecursion`. -/
@[simp] theorem isMaxArmaRecursion_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Z : ℤ → Ω → ℝ) {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) :
    IsMaxArmaRecursion P X Z hp α β ↔
      ∀ t : ℤ, ∀ᵐ ω ∂P,
        X t ω = max
          (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun i : Fin p ↦ α i * X (t - (i.1 + 1)) ω)
          (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) :=
  Iff.rfl

/-- Complete `Max-ARMA(p, q)` stochastic process predicate on `(Ω, P)`:
`(α, β)` satisfies `IsMaxArmaCoeffs`, `{Z_t}_{t ∈ ℤ}` are IID `frechetScaleMeasure 1 γ` (`0 < γ`),
`{X_t}_{t ∈ ℤ}` is `AEMeasurable` and satisfies the `Max-ARMA(p, q)` recursion a.s., and
`X_t` is independent of `Z_s` for all `s > t`. -/
def IsMaxArmaProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X Z : ℤ → Ω → ℝ)
    {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (γ : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsMaxArmaCoeffs hp α β ∧ 0 < γ ∧
    iIndepFun Z P ∧ (∀ t : ℤ, HasLaw (Z t) (frechetScaleMeasure 1 γ) P) ∧
    (∀ t : ℤ, AEMeasurable (X t) P) ∧ IsMaxArmaRecursion P X Z hp α β ∧
    (∀ t s : ℤ, t < s → IndepFun (X t) (Z s) P)

/-- Unfolding of `IsMaxArmaProcess`. -/
@[simp] theorem isMaxArmaProcess_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X Z : ℤ → Ω → ℝ) {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) (γ : ℝ) :
    IsMaxArmaProcess P X Z hp α β γ ↔
      IsProbabilityMeasure P ∧ IsMaxArmaCoeffs hp α β ∧ 0 < γ ∧
        iIndepFun Z P ∧ (∀ t : ℤ, HasLaw (Z t) (frechetScaleMeasure 1 γ) P) ∧
        (∀ t : ℤ, AEMeasurable (X t) P) ∧ IsMaxArmaRecursion P X Z hp α β ∧
        (∀ t s : ℤ, t < s → IndepFun (X t) (Z s) P) :=
  Iff.rfl

end ProcessDefs

end Papers.arxiv_2403_16590
