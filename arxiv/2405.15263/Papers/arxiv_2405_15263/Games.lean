module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Tomasz Natkaniec, Piotr
   Szuca, "Point-set games and functions with the hereditary small oscillation property",
   arXiv:2405.15263, https://arxiv.org/abs/2405.15263. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.OfFn
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Linarith

/-!
# Point-Set Games and Equivalences of Block Selection Schemes

This module formalizes Section 2 ("A scheme of games") of Marek Balcerzak, Tomasz Natkaniec, and
Piotr Szuca, *Point-set games and functions with the hereditary small oscillation property*
(`arXiv:2405.15263v1`), under standard Lean axioms.

Given a space `X`, a family `S` of subsets of `X`, and `f : X → ℝ`, two players alternate choosing
sets in `S` and points (or nonempty finite blocks of points) from those sets. Player II wins when
the resulting sequence `(x_n)` converges to some `a : X` with `f (x_n) → f a`; else Player I wins.

## Main declarations

* `Papers.«arxiv-2405.15263».WinsPlayII`, `dBar`, `winsPlayII_iff_exists_tendsto_graphDist`:
  Player II's payoff condition and its graph-pseudometric characterization.
* `Papers.«arxiv-2405.15263».StrategyIG1`–`IsDeterminedG1`: the single-point game `G_1(S, f)`,
  mutual exclusion `not_hasWinningStrategyIG1_and_hasWinningStrategyIIG1`, legal-history and
  stateful strategy constructors, and coinitial-subfamily transfers.
* `Papers.«arxiv-2405.15263».blockCutoff`, `flattenBlocks`, `tendsto_flattenBlocks_iff`,
  `winsPlayII_flattenBlocks_iff`, `StrategyIGFin`–`IsDeterminedGFin`: block concatenation and the
  nonempty finite-block game `G_{<ω}(S, f)`.
* `Papers.«arxiv-2405.15263».StrategyIGLambda`–`IsDeterminedGLambda`, `blockSchedule`,
  `HasWinningStrategyIGBlock`, `HasWinningStrategyIIGBlock`: scheduled block games `G_λ(S, f)` and
  constant-block games `G_m(S, f)`.
* `Papers.«arxiv-2405.15263».HasWinningStrategyIGFin.hasWinningStrategyIG1`,
  `HasWinningStrategyIIG1.hasWinningStrategyIIGFin`, `gamesEquivalent_g1_gFin`,
  `gamesEquivalent_gLambda_g1`, `gamesEquivalent_gBlock_g1`: equivalences of `G_1(S, f)`,
  `G_{<ω}(S, f)`, `G_λ(S, f)`, and `G_m(S, f)` on metric spaces.

## Source correspondence

* Definitions of `G_{<ω}(Σ, f)` and `G_1(Σ, f)` (lines 101–131) and Remark 2.1 (lines 133–136):
  `WinsPlayII`, `StrategyIG1`–`IsDeterminedG1`, `blockCutoff`, `flattenBlocks`,
  `StrategyIGFin`–`IsDeterminedGFin`.
* Remark 2.2 (`\label{remark}`, lines 139–142): `HasWinningStrategyIG1.hasWinningStrategyIGFin`
  and `HasWinningStrategyIIGFin.hasWinningStrategyIIG1`.
* Proposition 2.3 (`\label{propi}`, lines 144–199): `HasWinningStrategyIGFin.hasWinningStrategyIG1`.
* Proposition 2.4 (`\label{propii}`, lines 202–234):
  `HasWinningStrategyIIG1.hasWinningStrategyIIGFin`.
* Corollary 2.5 (lines 237–243): `hasWinningStrategyIG1_iff_hasWinningStrategyIGFin`,
  `hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin`, `gamesEquivalent_g1_gFin`, and
  `isDeterminedG1_iff_isDeterminedGFin`.
* Scheduled games `G_λ(Σ, f)` and `G_m(Σ, f)` (lines 245–263): `StrategyIGLambda`, `blockSchedule`,
  `HasWinningStrategyIG1.hasWinningStrategyIGLambda`,
  `HasWinningStrategyIIGFin.hasWinningStrategyIIGLambda`, `gamesEquivalent_gLambda_g1`, and
  `gamesEquivalent_gBlock_g1`.
* Problem 2.6 (lines 267–269) asks whether there exist nonempty sets `S` in `ℝ` and `f : ℝ → ℝ`
  with `¬ IsDeterminedG1 S f`.
-/

public section

namespace Papers.arxiv_2405_15263

section Payoff

variable {X : Type*}

/-- Player II wins an infinite play `x : ℕ → X` with respect to `f : X → ℝ` when `(x n)` converges
to some `a : X` and `(f (x n))` converges to `f a`. -/
def WinsPlayII [TopologicalSpace X] (f : X → ℝ) (x : ℕ → X) : Prop :=
  ∃ a : X, Filter.Tendsto x Filter.atTop (nhds a) ∧
    Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (f a))
theorem winsPlayII_def [TopologicalSpace X] (f : X → ℝ) (x : ℕ → X) :
    WinsPlayII f x = (∃ a : X, Filter.Tendsto x Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (f a))) := by rfl
@[simp, grind =] theorem winsPlayII_iff [TopologicalSpace X] (f : X → ℝ) (x : ℕ → X) :
    WinsPlayII f x ↔ ∃ a : X, Filter.Tendsto x Filter.atTop (nhds a) ∧
      Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (f a)) := by rfl

/-- Graph distance `dist x y + |f x - f y|` on a metric space `X`. -/
def dBar [MetricSpace X] (f : X → ℝ) (x y : X) : ℝ := dist x y + |f x - f y|
theorem dBar_def [MetricSpace X] (f : X → ℝ) (x y : X) :
    dBar f x y = dist x y + |f x - f y| := by rfl
@[simp, grind =] theorem dBar_self [MetricSpace X] (f : X → ℝ) (x : X) : dBar f x x = 0 := by
  simp [dBar]
/-- Nonnegativity of `dBar f x y`. -/
theorem dBar_nonneg [MetricSpace X] (f : X → ℝ) (x y : X) : 0 ≤ dBar f x y :=
  add_nonneg dist_nonneg (abs_nonneg _)
/-- Symmetry of `dBar f`. -/
theorem dBar_comm [MetricSpace X] (f : X → ℝ) (x y : X) : dBar f x y = dBar f y x := by
  simp only [dBar, dist_comm, abs_sub_comm]
/-- Triangle inequality for `dBar f`. -/
theorem dBar_triangle [MetricSpace X] (f : X → ℝ) (x y z : X) :
    dBar f x z ≤ dBar f x y + dBar f y z := by
  have h1 := dist_triangle x y z; have h2 := abs_sub_le (f x) (f y) (f z)
  dsimp only [dBar]; linarith

/-- `dBar f (x n) a → 0` is equivalent to `x n → a` and `f (x n) → f a`. -/
theorem tendsto_dBar_zero_iff [MetricSpace X] (f : X → ℝ) (x : ℕ → X) (a : X) :
    Filter.Tendsto (fun n ↦ dBar f (x n) a) Filter.atTop (nhds 0) ↔
      Filter.Tendsto x Filter.atTop (nhds a) ∧
        Filter.Tendsto (fun n ↦ f (x n)) Filter.atTop (nhds (f a)) := by
  simp only [Metric.tendsto_atTop, Real.dist_eq, sub_zero]
  constructor
  · intro hd; refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩ <;> obtain ⟨N, hN⟩ := hd ε hε <;>
      refine ⟨N, fun n hn ↦ ?_⟩
    · have h := hN n hn; rw [abs_of_nonneg (dBar_nonneg f (x n) a), dBar_def] at h
      have h0 : 0 ≤ |f (x n) - f a| := abs_nonneg _; linarith
    · have h := hN n hn; rw [abs_of_nonneg (dBar_nonneg f (x n) a), dBar_def] at h
      have h0 : 0 ≤ dist (x n) a := dist_nonneg; linarith
  · rintro ⟨hx, hf⟩ ε hε
    obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n (le_of_max_le_left hn); have h2 := hN₂ n (le_of_max_le_right hn)
    rw [abs_of_nonneg (dBar_nonneg f (x n) a), dBar_def]; linarith

/-- Metric characterization of `WinsPlayII f x` via `dist (x n) a + |f (x n) - f a| → 0`. -/
theorem winsPlayII_iff_exists_tendsto_graphDist [MetricSpace X] (f : X → ℝ) (x : ℕ → X) :
    WinsPlayII f x ↔
      ∃ a : X, Filter.Tendsto (fun n ↦ dist (x n) a + |f (x n) - f a|) Filter.atTop (nhds 0) := by
  simp only [winsPlayII_iff, ← tendsto_dBar_zero_iff, dBar_def]

/-- Metric characterization of `WinsPlayII f x` via `dBar`. -/
theorem winsPlayII_iff_exists_tendsto_dBar [MetricSpace X] (f : X → ℝ) (x : ℕ → X) :
    WinsPlayII f x ↔ ∃ a : X, Filter.Tendsto (fun n ↦ dBar f (x n) a) Filter.atTop (nhds 0) := by
  simp only [winsPlayII_iff, tendsto_dBar_zero_iff]

end Payoff

/-! ### Generic interactive history battle helper -/

private def battleHist {X M : Type*} (init : Set X) (step : List (Set X) → M)
    (τ : Set X → List M → Set X) : ℕ → List (Set X) × List M
  | 0 => ([], [])
  | n + 1 =>
    let h := battleHist init step τ n
    let Pn := τ init h.2
    (h.1 ++ [Pn], h.2 ++ [step (h.1 ++ [Pn])])

private theorem battleHist_eq {X M : Type*} (init : Set X) (step : List (Set X) → M)
    (τ : Set X → List M → Set X) : ∀ n : ℕ,
      (battleHist init step τ n).1 =
          List.ofFn (fun i : Fin n ↦ τ init (battleHist init step τ i.1).2) ∧
        (battleHist init step τ n).2 =
          List.ofFn (fun i : Fin n ↦
            step ((battleHist init step τ i.1).1 ++ [τ init (battleHist init step τ i.1).2]))
  | 0 => by simp [battleHist]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := battleHist_eq init step τ n
    simp only [battleHist, List.ofFn_succ', List.concat_eq_append, Fin.val_castSucc, Fin.val_last]
    exact ⟨by rw [ih1], by rw [← ih2]⟩

/-! ### Single-point game `G_1(S, f)` -/

section SinglePointGame

variable {X : Type*}

/-- A strategy for Player I in the single-point game `G_1(S, f)`. -/
@[ext] structure StrategyIG1 (X : Type*) where
  /-- Initial set `P` played by Player I. -/
  init : Set X
  /-- Point chosen by Player I after each finite history of Player II's set moves. -/
  step : List (Set X) → X

/-- Validity of a Player I strategy `σ` in `G_1(S, f)`. -/
def IsValidStrategyIG1 (S : Set (Set X)) (σ : StrategyIG1 X) : Prop :=
  σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
    (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init → σ.step (s ++ [Q]) ∈ Q
theorem isValidStrategyIG1_def (S : Set (Set X)) (σ : StrategyIG1 X) :
    IsValidStrategyIG1 S σ = (σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init → σ.step (s ++ [Q]) ∈ Q) := by rfl
@[simp, grind =] theorem isValidStrategyIG1_iff (S : Set (Set X)) (σ : StrategyIG1 X) :
    IsValidStrategyIG1 S σ ↔ σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init → σ.step (s ++ [Q]) ∈ Q := by rfl

/-- Sequence of points played by Player I under `σ` against `P : ℕ → Set X`. -/
def playSeqIG1 (σ : StrategyIG1 X) (P : ℕ → Set X) (n : ℕ) : X :=
  σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n])
theorem playSeqIG1_def (σ : StrategyIG1 X) (P : ℕ → Set X) :
    playSeqIG1 σ P = fun n ↦ σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl
@[simp, grind =] theorem playSeqIG1_apply (σ : StrategyIG1 X) (P : ℕ → Set X) (n : ℕ) :
    playSeqIG1 σ P n = σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl

/-- Prefix-localized membership `playSeqIG1 σ P n ∈ P n` when `P k` is legal for all `k ≤ n`. -/
theorem playSeqIG1_mem_of_le {S : Set (Set X)} {σ : StrategyIG1 X}
    (hσ : IsValidStrategyIG1 S σ) {P : ℕ → Set X} {n : ℕ}
    (hP : ∀ k ≤ n, P k ∈ S ∧ P k ⊆ σ.init) : playSeqIG1 σ P n ∈ P n := by
  refine hσ.2 (List.ofFn fun i : Fin n ↦ P i) (P n) ?_ (hP n le_rfl).1 (hP n le_rfl).2
  intro R hR; rw [List.mem_ofFn] at hR; rcases hR with ⟨i, rfl⟩; exact hP i.1 (Nat.le_of_lt i.2)

/-- Every point `playSeqIG1 σ P n` of a valid strategy against legal sets `P` lies in `P n`. -/
theorem playSeqIG1_mem {S : Set (Set X)} {σ : StrategyIG1 X} (hσ : IsValidStrategyIG1 S σ)
    {P : ℕ → Set X} (hP : ∀ n, P n ∈ S ∧ P n ⊆ σ.init) (n : ℕ) : playSeqIG1 σ P n ∈ P n :=
  playSeqIG1_mem_of_le hσ fun k _ ↦ hP k

/-- `σ` is a winning strategy for Player I in `G_1(S, f)`. -/
def IsWinningStrategyIG1 [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (σ : StrategyIG1 X) : Prop :=
  IsValidStrategyIG1 S σ ∧
    ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ¬ WinsPlayII f (playSeqIG1 σ P)
theorem isWinningStrategyIG1_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (σ : StrategyIG1 X) : IsWinningStrategyIG1 S f σ = (IsValidStrategyIG1 S σ ∧
      ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ¬ WinsPlayII f (playSeqIG1 σ P)) := by rfl
@[simp, grind =] theorem isWinningStrategyIG1_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) (σ : StrategyIG1 X) : IsWinningStrategyIG1 S f σ ↔ IsValidStrategyIG1 S σ ∧
      ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ¬ WinsPlayII f (playSeqIG1 σ P) := by rfl

/-- Player I has a winning strategy in `G_1(S, f)`. -/
def HasWinningStrategyIG1 [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∃ σ : StrategyIG1 X, IsWinningStrategyIG1 S f σ
theorem hasWinningStrategyIG1_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIG1 S f = ∃ σ : StrategyIG1 X, IsWinningStrategyIG1 S f σ := by rfl
@[simp, grind =] theorem hasWinningStrategyIG1_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) : HasWinningStrategyIG1 S f ↔ ∃ σ : StrategyIG1 X, IsWinningStrategyIG1 S f σ := by
  rfl

/-- Validity of a Player II strategy `τ : Set X → List X → Set X` in `G_1(S, f)`. -/
def IsValidStrategyIIG1 (S : Set (Set X)) (τ : Set X → List X → Set X) : Prop :=
  ∀ P ∈ S, ∀ xs : List X, τ P xs ∈ S ∧ τ P xs ⊆ P
theorem isValidStrategyIIG1_def (S : Set (Set X)) (τ : Set X → List X → Set X) :
    IsValidStrategyIIG1 S τ = ∀ P ∈ S, ∀ xs : List X, τ P xs ∈ S ∧ τ P xs ⊆ P := by rfl
@[simp, grind =] theorem isValidStrategyIIG1_iff (S : Set (Set X)) (τ : Set X → List X → Set X) :
    IsValidStrategyIIG1 S τ ↔ ∀ P ∈ S, ∀ xs : List X, τ P xs ∈ S ∧ τ P xs ⊆ P := by rfl

/-- `x : ℕ → X` is a legal play against Player II's strategy `τ` starting from `P`. -/
def IsLegalPlayIIG1 (τ : Set X → List X → Set X) (P : Set X) (x : ℕ → X) : Prop :=
  ∀ n : ℕ, x n ∈ τ P (List.ofFn fun i : Fin n ↦ x i)
theorem isLegalPlayIIG1_def (τ : Set X → List X → Set X) (P : Set X) (x : ℕ → X) :
    IsLegalPlayIIG1 τ P x = ∀ n : ℕ, x n ∈ τ P (List.ofFn fun i : Fin n ↦ x i) := by rfl
@[simp, grind =] theorem isLegalPlayIIG1_iff (τ : Set X → List X → Set X) (P : Set X) (x : ℕ → X) :
    IsLegalPlayIIG1 τ P x ↔ ∀ n : ℕ, x n ∈ τ P (List.ofFn fun i : Fin n ↦ x i) := by rfl

/-- `τ` is a winning strategy for Player II in `G_1(S, f)`. -/
def IsWinningStrategyIIG1 [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (τ : Set X → List X → Set X) : Prop :=
  IsValidStrategyIIG1 S τ ∧ ∀ P ∈ S, ∀ x : ℕ → X, IsLegalPlayIIG1 τ P x → WinsPlayII f x
theorem isWinningStrategyIIG1_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (τ : Set X → List X → Set X) : IsWinningStrategyIIG1 S f τ = (IsValidStrategyIIG1 S τ ∧
      ∀ P ∈ S, ∀ x : ℕ → X, IsLegalPlayIIG1 τ P x → WinsPlayII f x) := by rfl
@[simp, grind =] theorem isWinningStrategyIIG1_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) (τ : Set X → List X → Set X) :
    IsWinningStrategyIIG1 S f τ ↔ IsValidStrategyIIG1 S τ ∧
      ∀ P ∈ S, ∀ x : ℕ → X, IsLegalPlayIIG1 τ P x → WinsPlayII f x := by rfl

/-- Player II has a winning strategy in `G_1(S, f)`. -/
def HasWinningStrategyIIG1 [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∃ τ : Set X → List X → Set X, IsWinningStrategyIIG1 S f τ
theorem hasWinningStrategyIIG1_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIG1 S f = ∃ τ : Set X → List X → Set X, IsWinningStrategyIIG1 S f τ := by rfl
@[simp, grind =] theorem hasWinningStrategyIIG1_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) :
    HasWinningStrategyIIG1 S f ↔ ∃ τ : Set X → List X → Set X, IsWinningStrategyIIG1 S f τ := by rfl

/-- Players I and II cannot both have winning strategies in `G_1(S, f)`. -/
theorem not_hasWinningStrategyIG1_and_hasWinningStrategyIIG1 [TopologicalSpace X]
    (S : Set (Set X)) (f : X → ℝ) : ¬ (HasWinningStrategyIG1 S f ∧ HasWinningStrategyIIG1 S f) := by
  rintro ⟨⟨σ, hσval, hσwin⟩, ⟨τ, hτval, hτwin⟩⟩
  let PSeq : ℕ → Set X := fun n ↦ τ σ.init (battleHist σ.init σ.step τ n).2
  let xSeq : ℕ → X := fun n ↦ σ.step ((battleHist σ.init σ.step τ n).1 ++ [PSeq n])
  have hx_eq : xSeq = playSeqIG1 σ PSeq := by
    ext n; dsimp only [xSeq, PSeq]; rw [playSeqIG1_apply, (battleHist_eq σ.init σ.step τ n).1]
  have hPSeq : ∀ n, PSeq n ∈ S ∧ PSeq n ⊆ σ.init :=
    fun n ↦ hτval σ.init hσval.1 (battleHist σ.init σ.step τ n).2
  have hleg : IsLegalPlayIIG1 τ σ.init xSeq := by
    intro n
    have hmem : xSeq n ∈ PSeq n := hx_eq ▸ playSeqIG1_mem hσval hPSeq n
    dsimp only [PSeq] at hmem; rwa [(battleHist_eq σ.init σ.step τ n).2] at hmem
  exact hσwin PSeq hPSeq (hx_eq ▸ hτwin σ.init hσval.1 xSeq hleg)

/-- A Player I winning strategy in `G_1(S, f)` rules out a Player II winning strategy. -/
theorem HasWinningStrategyIG1.not_hasWinningStrategyIIG1 [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hI : HasWinningStrategyIG1 S f) : ¬ HasWinningStrategyIIG1 S f :=
  fun hII ↦ not_hasWinningStrategyIG1_and_hasWinningStrategyIIG1 S f ⟨hI, hII⟩

/-- A Player II winning strategy in `G_1(S, f)` rules out a Player I winning strategy. -/
theorem HasWinningStrategyIIG1.not_hasWinningStrategyIG1 [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hII : HasWinningStrategyIIG1 S f) :
    ¬ HasWinningStrategyIG1 S f :=
  fun hI ↦ not_hasWinningStrategyIG1_and_hasWinningStrategyIIG1 S f ⟨hI, hII⟩

/-- Determinacy of the single-point game `G_1(S, f)`. -/
def IsDeterminedG1 [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  HasWinningStrategyIG1 S f ∨ HasWinningStrategyIIG1 S f
theorem isDeterminedG1_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedG1 S f = (HasWinningStrategyIG1 S f ∨ HasWinningStrategyIIG1 S f) := by rfl
@[simp, grind =] theorem isDeterminedG1_iff [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedG1 S f ↔ HasWinningStrategyIG1 S f ∨ HasWinningStrategyIIG1 S f := by rfl

/-- Under determinacy of `G_1(S, f)`, Player I wins if and only if Player II does not. -/
theorem IsDeterminedG1.hasWinningStrategyIG1_iff_not_hasWinningStrategyIIG1 [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdet : IsDeterminedG1 S f) :
    HasWinningStrategyIG1 S f ↔ ¬ HasWinningStrategyIIG1 S f :=
  ⟨HasWinningStrategyIG1.not_hasWinningStrategyIIG1, fun hnII ↦ hdet.resolve_right hnII⟩

/-- Under determinacy of `G_1(S, f)`, Player II wins if and only if Player I does not. -/
theorem IsDeterminedG1.hasWinningStrategyIIG1_iff_not_hasWinningStrategyIG1 [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hdet : IsDeterminedG1 S f) :
    HasWinningStrategyIIG1 S f ↔ ¬ HasWinningStrategyIG1 S f :=
  ⟨HasWinningStrategyIIG1.not_hasWinningStrategyIG1, fun hnI ↦ hdet.resolve_left hnI⟩

/-- A finite list `xs` is a legal partial history against `τ` from initial set `P`. -/
def IsLegalHistoryIIG1 (τ : Set X → List X → Set X) (P : Set X) (xs : List X) : Prop :=
  ∀ i : Fin xs.length, xs[i] ∈ τ P (xs.take i.1)
theorem isLegalHistoryIIG1_def (τ : Set X → List X → Set X) (P : Set X) (xs : List X) :
    IsLegalHistoryIIG1 τ P xs = ∀ i : Fin xs.length, xs[i] ∈ τ P (xs.take i.1) := by rfl
@[simp, grind =] theorem isLegalHistoryIIG1_iff (τ : Set X → List X → Set X) (P : Set X)
    (xs : List X) : IsLegalHistoryIIG1 τ P xs ↔ ∀ i : Fin xs.length, xs[i] ∈ τ P (xs.take i.1) := by
  rfl

/-- Builds a winning strategy for Player II in `G_1(S, f)` from a rule `τ₀` valid on legal finite
histories by returning `P` as fallback on out-of-rule histories. -/
theorem HasWinningStrategyIIG1.of_legalHistory [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (τ₀ : Set X → List X → Set X)
    (hvalid : ∀ P ∈ S, ∀ xs : List X, IsLegalHistoryIIG1 τ₀ P xs → τ₀ P xs ∈ S ∧ τ₀ P xs ⊆ P)
    (hwin : ∀ P ∈ S, ∀ x : ℕ → X, IsLegalPlayIIG1 τ₀ P x → WinsPlayII f x) :
    HasWinningStrategyIIG1 S f := by
  classical
  let τ : Set X → List X → Set X := fun P xs ↦ if τ₀ P xs ∈ S ∧ τ₀ P xs ⊆ P then τ₀ P xs else P
  refine ⟨τ, fun P hP xs ↦ ?_, fun P hP x hleg ↦ ?_⟩
  · dsimp only [τ]; split_ifs with h; exacts [h, ⟨hP, Set.Subset.rfl⟩]
  · have hagree : ∀ n : ℕ,
        τ P (List.ofFn fun i : Fin n ↦ x i.1) = τ₀ P (List.ofFn fun i : Fin n ↦ x i.1) := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        have hhist : IsLegalHistoryIIG1 τ₀ P (List.ofFn fun i : Fin n ↦ x i.1) := by
          intro j; have hj : j.1 < n := by simpa using j.2
          have htake : (List.ofFn fun i : Fin n ↦ x i.1).take j.1 =
              List.ofFn fun i : Fin j.1 ↦ x i.1 := by
            apply List.ext_getElem; · simp [Nat.min_eq_left (Nat.le_of_lt hj)]
            · intro m _ _; simp
          have hmem : x j.1 ∈ τ P (List.ofFn fun i : Fin j.1 ↦ x i.1) := hleg j.1
          rw [ih j.1 hj] at hmem; simpa [htake] using hmem
        have hv := hvalid P hP _ hhist; dsimp only [τ]; split_ifs; rfl
    exact hwin P hP x fun n ↦ hagree n ▸ hleg n

private def stepFoldIIG1 (nextSet : Set X → ℕ → Set X → X → Set X)
    (P : Set X) (k : ℕ) (Q : Set X) : List X → Set X
  | [] => Q
  | y :: ys => stepFoldIIG1 nextSet P (k + 1) (nextSet P k Q y) ys

private theorem stepFoldIIG1_append_singleton
    (nextSet : Set X → ℕ → Set X → X → Set X) (P : Set X) :
    ∀ (xs : List X) (k : ℕ) (Q : Set X) (y : X),
      stepFoldIIG1 nextSet P k Q (xs ++ [y]) =
        nextSet P (k + xs.length) (stepFoldIIG1 nextSet P k Q xs) y
  | [], _, _, _ => by simp [stepFoldIIG1]
  | z :: zs, k, Q, y => by
    simp only [List.cons_append, stepFoldIIG1, List.length_cons]
    rw [stepFoldIIG1_append_singleton nextSet P zs (k + 1) (nextSet P k Q z) y]; ac_rfl

/-- Stateful recursive constructor for `HasWinningStrategyIIG1 S f` from an initial refinement
relation `R₀` and a step refinement relation `R`. -/
theorem HasWinningStrategyIIG1.of_stepRelation [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (R₀ : Set X → Set X → Prop)
    (R : Set X → ℕ → Set X → X → Set X → Prop)
    (hinit : ∀ P ∈ S, ∃ P₀ ∈ S, P₀ ⊆ P ∧ R₀ P P₀)
    (hstep : ∀ P ∈ S, ∀ n : ℕ, ∀ Q ∈ S, Q ⊆ P → ∀ y ∈ Q, ∃ Q' ∈ S, Q' ⊆ Q ∧ R P n Q y Q')
    (hwin : ∀ P ∈ S, ∀ (Q : ℕ → Set X) (x : ℕ → X), R₀ P (Q 0) →
      (∀ n, Q n ∈ S ∧ Q n ⊆ P ∧ x n ∈ Q n ∧ Q (n + 1) ⊆ Q n ∧ R P n (Q n) (x n) (Q (n + 1))) →
      WinsPlayII f x) : HasWinningStrategyIIG1 S f := by
  classical
  let initSet : Set X → Set X := fun P ↦ if hP : P ∈ S then (hinit P hP).choose else P
  let nextSet : Set X → ℕ → Set X → X → Set X := fun P n Q y ↦
    if h : P ∈ S ∧ Q ∈ S ∧ Q ⊆ P ∧ y ∈ Q then
      (hstep P h.1 n Q h.2.1 h.2.2.1 y h.2.2.2).choose
    else P
  let τ : Set X → List X → Set X := fun P xs ↦ stepFoldIIG1 nextSet P 0 (initSet P) xs
  have hnext_val : ∀ {P : Set X}, P ∈ S → ∀ n Q y,
      nextSet P n Q y ∈ S ∧ nextSet P n Q y ⊆ P := by
    intro P hP n Q y; dsimp only [nextSet]; split_ifs with h
    · exact ⟨(hstep P h.1 n Q h.2.1 h.2.2.1 y h.2.2.2).choose_spec.1,
        (hstep P h.1 n Q h.2.1 h.2.2.1 y h.2.2.2).choose_spec.2.1.trans h.2.2.1⟩
    · exact ⟨hP, Set.Subset.rfl⟩
  have hfold_val : ∀ {P : Set X}, P ∈ S → ∀ xs k Q, Q ∈ S → Q ⊆ P →
      stepFoldIIG1 nextSet P k Q xs ∈ S ∧ stepFoldIIG1 nextSet P k Q xs ⊆ P := by
    intro P hP xs; induction xs with
    | nil => intro k Q hQ hQP; exact ⟨hQ, hQP⟩
    | cons y ys ih =>
      intro k Q _ _; exact ih (k + 1) _ (hnext_val hP k Q y).1 (hnext_val hP k Q y).2
  have hinit_spec : ∀ {P : Set X}, P ∈ S →
      initSet P ∈ S ∧ initSet P ⊆ P ∧ R₀ P (initSet P) := by
    intro P hP; dsimp only [initSet]; split_ifs; exact (hinit P hP).choose_spec
  refine ⟨τ, fun P hP xs ↦ hfold_val hP xs 0 _ (hinit_spec hP).1 (hinit_spec hP).2.1, ?_⟩
  intro P hP x hleg
  let Q : ℕ → Set X := fun n ↦ τ P (List.ofFn fun i : Fin n ↦ x i.1)
  apply hwin P hP Q x (by simpa [Q, τ, stepFoldIIG1] using (hinit_spec hP).2.2)
  intro n
  have hQn := hfold_val hP (List.ofFn fun i : Fin n ↦ x i.1) 0 _
    (hinit_spec hP).1 (hinit_spec hP).2.1
  have hcond : P ∈ S ∧ Q n ∈ S ∧ Q n ⊆ P ∧ x n ∈ Q n := ⟨hP, hQn.1, hQn.2, hleg n⟩
  have hQsucc : Q (n + 1) = nextSet P n (Q n) (x n) := by
    dsimp only [Q, τ]; rw [List.ofFn_succ', List.concat_eq_append, stepFoldIIG1_append_singleton]
    simp
  have hspec : Q (n + 1) ∈ S ∧ Q (n + 1) ⊆ Q n ∧ R P n (Q n) (x n) (Q (n + 1)) := by
    rw [hQsucc]; dsimp only [nextSet]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact (hstep P hP n (Q n) hQn.1 hQn.2 (x n) (hleg n)).choose_spec
  exact ⟨hQn.1, hQn.2, hleg n, hspec.2.1, hspec.2.2⟩

private noncomputable def coinitialShrink (S' : Set (Set X)) (P : Set X) : Set X := by
  classical exact if h : ∃ Q ∈ S', Q ⊆ P then h.choose else P

private theorem coinitialShrink_spec {S S' : Set (Set X)}
    (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) {P : Set X} (hP : P ∈ S) :
    coinitialShrink S' P ∈ S' ∧ coinitialShrink S' P ⊆ P := by
  classical dsimp only [coinitialShrink]; rw [dite_eq_left_of_eq_true (eq_true (hcoinit P hP))]
  exact (hcoinit P hP).choose_spec

/-- Transfers a Player II winning strategy along a coinitial subfamily `S' ⊆ S`. -/
theorem HasWinningStrategyIIG1.of_coinitial_subset [TopologicalSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S)
    (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) (hwin : HasWinningStrategyIIG1 S' f) :
    HasWinningStrategyIIG1 S f := by
  rcases hwin with ⟨τ', hτ'val, hτ'win⟩
  refine ⟨fun P xs ↦ τ' (coinitialShrink S' P) xs, fun P hP xs ↦ ?_, fun P hP x hleg ↦ ?_⟩
  · have hsh := coinitialShrink_spec hcoinit hP
    exact ⟨hsub (hτ'val _ hsh.1 xs).1, (hτ'val _ hsh.1 xs).2.trans hsh.2⟩
  · exact hτ'win _ (coinitialShrink_spec hcoinit hP).1 x hleg

/-- Transfers a Player I winning strategy along a coinitial subfamily `S' ⊆ S`. -/
theorem HasWinningStrategyIG1.of_coinitial_subset [TopologicalSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S)
    (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) (hwin : HasWinningStrategyIG1 S' f) :
    HasWinningStrategyIG1 S f := by
  rcases hwin with ⟨σ', hσ'val, hσ'win⟩
  let σ : StrategyIG1 X := ⟨σ'.init, fun s ↦ σ'.step (s.map (coinitialShrink S'))⟩
  refine ⟨σ, ⟨hsub hσ'val.1, fun s Q hs hQ hQsub ↦ ?_⟩, fun P hP ↦ ?_⟩
  · have hs' : ∀ R' ∈ s.map (coinitialShrink S'), R' ∈ S' ∧ R' ⊆ σ'.init := by
      intro R' hR'; rcases List.mem_map.mp hR' with ⟨R, hRs, rfl⟩
      have hsh := coinitialShrink_spec hcoinit (hs R hRs).1
      exact ⟨hsh.1, hsh.2.trans (hs R hRs).2⟩
    have hshQ := coinitialShrink_spec hcoinit hQ
    simpa [σ, List.map_append] using hshQ.2 (hσ'val.2 _ _ hs' hshQ.1 (hshQ.2.trans hQsub))
  · let P' : ℕ → Set X := fun n ↦ coinitialShrink S' (P n)
    have hP' : ∀ n, P' n ∈ S' ∧ P' n ⊆ σ'.init := fun n ↦
      ⟨(coinitialShrink_spec hcoinit (hP n).1).1,
        (coinitialShrink_spec hcoinit (hP n).1).2.trans (hP n).2⟩
    have hseq : playSeqIG1 σ P = playSeqIG1 σ' P' := by
      ext n; simp [playSeqIG1_apply, σ, P', List.map_append, List.map_ofFn, Function.comp_def]
    exact hseq ▸ hσ'win P' hP'

/-- Coinitial subfamilies preserve `HasWinningStrategyIG1` in both directions. -/
theorem hasWinningStrategyIG1_iff_of_coinitial_subset [TopologicalSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S) (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) :
    HasWinningStrategyIG1 S' f ↔ HasWinningStrategyIG1 S f := by
  refine ⟨HasWinningStrategyIG1.of_coinitial_subset hsub hcoinit, ?_⟩
  rintro ⟨σ, hσval, hσwin⟩; obtain ⟨Q₀, hQ₀mem, hQ₀sub⟩ := hcoinit σ.init hσval.1
  exact ⟨⟨Q₀, σ.step⟩, ⟨hQ₀mem, fun s Q hs hQ hQsub ↦ hσval.2 s Q
    (fun R hR ↦ ⟨hsub (hs R hR).1, (hs R hR).2.trans hQ₀sub⟩) (hsub hQ) (hQsub.trans hQ₀sub)⟩,
    fun P hP ↦ hσwin P fun n ↦ ⟨hsub (hP n).1, (hP n).2.trans hQ₀sub⟩⟩

/-- Coinitial subfamilies preserve `HasWinningStrategyIIG1` in both directions. -/
theorem hasWinningStrategyIIG1_iff_of_coinitial_subset [TopologicalSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S) (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) :
    HasWinningStrategyIIG1 S' f ↔ HasWinningStrategyIIG1 S f := by
  refine ⟨HasWinningStrategyIIG1.of_coinitial_subset hsub hcoinit, ?_⟩
  rintro ⟨τ, hτval, hτwin⟩
  refine ⟨fun P xs ↦ coinitialShrink S' (τ P xs), fun P hP xs ↦ ?_, fun P hP x hleg ↦ ?_⟩
  · have hτ := hτval P (hsub hP) xs; have hsh := coinitialShrink_spec hcoinit hτ.1
    exact ⟨hsh.1, hsh.2.trans hτ.2⟩
  · exact hτwin P (hsub hP) x fun n ↦
      (coinitialShrink_spec hcoinit (hτval P (hsub hP) _).1).2 (hleg n)

/-- Determinacy of `G_1` is invariant under passing to a coinitial subfamily `S' ⊆ S`. -/
theorem isDeterminedG1_iff_of_coinitial_subset [TopologicalSpace X]
    {S S' : Set (Set X)} {f : X → ℝ} (hsub : S' ⊆ S) (hcoinit : ∀ P ∈ S, ∃ Q ∈ S', Q ⊆ P) :
    IsDeterminedG1 S' f ↔ IsDeterminedG1 S f := by
  simp only [isDeterminedG1_iff, hasWinningStrategyIG1_iff_of_coinitial_subset hsub hcoinit,
    hasWinningStrategyIIG1_iff_of_coinitial_subset hsub hcoinit]

end SinglePointGame

/-! ### Concatenation of nonempty finite blocks and the game `G_{<ω}(S, f)` -/

section FiniteBlockGame

variable {X : Type*}

/-- Cumulative block-length cutoffs `k_n` for a sequence of finite blocks `w : ℕ → List X`. -/
def blockCutoff (w : ℕ → List X) : ℕ → ℕ
  | 0 => 0
  | n + 1 => blockCutoff w n + (w n).length
@[simp, grind =] theorem blockCutoff_zero (w : ℕ → List X) : blockCutoff w 0 = 0 := by rfl
@[simp, grind =] theorem blockCutoff_succ (w : ℕ → List X) (n : ℕ) :
    blockCutoff w (n + 1) = blockCutoff w n + (w n).length := by rfl

/-- `blockCutoff w` is monotone. -/
theorem monotone_blockCutoff (w : ℕ → List X) : Monotone (blockCutoff w) :=
  monotone_nat_of_le_succ fun n ↦ Nat.le_add_right (blockCutoff w n) (w n).length

/-- When every block `w n` is nonempty, `blockCutoff w` is strictly increasing. -/
theorem strictMono_blockCutoff {w : ℕ → List X} (hw : ∀ n, w n ≠ []) :
    StrictMono (blockCutoff w) :=
  strictMono_nat_of_lt_succ fun n ↦ Nat.lt_add_of_pos_right (List.length_pos_iff.mpr (hw n))

private theorem blockCutoff_shift_succ (w : ℕ → List X) :
    ∀ n : ℕ, blockCutoff w (n + 1) = (w 0).length + blockCutoff (fun m ↦ w (m + 1)) n
  | 0 => by simp
  | n + 1 => by rw [blockCutoff_succ, blockCutoff_shift_succ w n, blockCutoff_succ]; ac_rfl

/-- Concatenates nonempty finite blocks `w : ℕ → List X` into a sequence `ℕ → X`. -/
def flattenBlocks (w : ℕ → List X) (hw : ∀ n, w n ≠ []) (k : ℕ) : X :=
  if h : k < (w 0).length then (w 0)[k]
  else flattenBlocks (fun m ↦ w (m + 1)) (fun m ↦ hw (m + 1)) (k - (w 0).length)
termination_by k
decreasing_by have := List.length_pos_iff.mpr (hw 0); omega

/-- At index `blockCutoff w n + i`, `flattenBlocks w hw` equals `(w n).get i`. -/
theorem flattenBlocks_blockCutoff_add (w : ℕ → List X) (hw : ∀ n, w n ≠ []) :
    ∀ (n : ℕ) (i : Fin (w n).length),
      flattenBlocks w hw (blockCutoff w n + i.1) = (w n).get i
  | 0, i => by
    rw [blockCutoff_zero, zero_add, flattenBlocks, dite_eq_left_of_eq_true (eq_true i.2)]; rfl
  | n + 1, i => by
    have hge : ¬ (blockCutoff w (n + 1) + i.1 < (w 0).length) := by
      rw [blockCutoff_shift_succ]; omega
    have hsub : blockCutoff w (n + 1) + i.1 - (w 0).length =
        blockCutoff (fun m ↦ w (m + 1)) n + i.1 := by rw [blockCutoff_shift_succ]; omega
    rw [flattenBlocks, dite_eq_right_of_eq_false (eq_false hge)]
    simpa only [hsub] using
      flattenBlocks_blockCutoff_add (fun m ↦ w (m + 1)) (fun m ↦ hw (m + 1)) n i

private theorem exists_blockCutoff_add (w : ℕ → List X) (hw : ∀ n, w n ≠ []) (k : ℕ) :
    ∃ (n : ℕ) (i : Fin (w n).length), k = blockCutoff w n + i.1 := by
  if h : k < (w 0).length then exact ⟨0, ⟨k, h⟩, by simp⟩
  else
    obtain ⟨n, i, hi⟩ :=
      exists_blockCutoff_add (fun m ↦ w (m + 1)) (fun m ↦ hw (m + 1)) (k - (w 0).length)
    exact ⟨n + 1, i, by rw [blockCutoff_shift_succ]; omega⟩
termination_by k
decreasing_by have := List.length_pos_iff.mpr (hw 0); omega

/-- `g (flattenBlocks w hw k) → b` iff every neighborhood of `b` eventually contains `g '' w n`. -/
theorem tendsto_comp_flattenBlocks_iff {Y : Type*} [TopologicalSpace Y]
    {w : ℕ → List X} (hw : ∀ n, w n ≠ []) (g : X → Y) (b : Y) :
    Filter.Tendsto (fun k ↦ g (flattenBlocks w hw k)) Filter.atTop (nhds b) ↔
      ∀ V ∈ nhds b, ∀ᶠ n in Filter.atTop, ∀ y ∈ w n, g y ∈ V := by
  rw [Filter.tendsto_atTop']; simp only [Filter.eventually_atTop]
  refine ⟨fun h V hV ↦ ?_, fun h V hV ↦ ?_⟩
  · obtain ⟨K, hK⟩ := h V hV
    refine ⟨K, fun n hn y hy ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    have hid : n ≤ blockCutoff w n := (strictMono_blockCutoff hw).id_le n
    simpa only [flattenBlocks_blockCutoff_add] using hK (blockCutoff w n + i.1) (by omega)
  · obtain ⟨N, hN⟩ := h V hV
    refine ⟨blockCutoff w N, fun k hk ↦ ?_⟩
    obtain ⟨n, i, rfl⟩ := exists_blockCutoff_add w hw k
    have hNn : N ≤ n := by
      by_contra hlt
      have hle := monotone_blockCutoff w (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))
      have hi := i.2; rw [blockCutoff_succ] at hle; omega
    rw [flattenBlocks_blockCutoff_add]; exact hN n hNn ((w n).get i) (List.get_mem (w n) i)

/-- `flattenBlocks w hw` converges to `a` iff every `U ∈ nhds a` eventually contains `w n`. -/
theorem tendsto_flattenBlocks_iff [TopologicalSpace X] {w : ℕ → List X}
    (hw : ∀ n, w n ≠ []) (a : X) :
    Filter.Tendsto (flattenBlocks w hw) Filter.atTop (nhds a) ↔
      ∀ U ∈ nhds a, ∀ᶠ n in Filter.atTop, ∀ y ∈ w n, y ∈ U :=
  tendsto_comp_flattenBlocks_iff hw id a

/-- Topological characterization of `WinsPlayII` on `flattenBlocks w hw`. -/
theorem winsPlayII_flattenBlocks_iff [TopologicalSpace X] (f : X → ℝ)
    {w : ℕ → List X} (hw : ∀ n, w n ≠ []) :
    WinsPlayII f (flattenBlocks w hw) ↔
      ∃ a : X, (∀ U ∈ nhds a, ∀ᶠ n in Filter.atTop, ∀ y ∈ w n, y ∈ U) ∧
        (∀ V ∈ nhds (f a), ∀ᶠ n in Filter.atTop, ∀ y ∈ w n, f y ∈ V) := by
  simp only [winsPlayII_iff, tendsto_flattenBlocks_iff hw, tendsto_comp_flattenBlocks_iff hw f]

/-- Metric characterization of `WinsPlayII` on `flattenBlocks w hw` via `dBar`. -/
theorem winsPlayII_flattenBlocks_iff_dBar [MetricSpace X] (f : X → ℝ)
    {w : ℕ → List X} (hw : ∀ n, w n ≠ []) :
    WinsPlayII f (flattenBlocks w hw) ↔
      ∃ a : X, ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∀ y ∈ w n, dBar f y a < ε := by
  rw [winsPlayII_iff_exists_tendsto_dBar]; refine exists_congr fun a ↦ ?_
  rw [tendsto_comp_flattenBlocks_iff hw (fun y ↦ dBar f y a) 0]
  refine ⟨fun h ε hε ↦ ?_, fun h V hV ↦ ?_⟩
  · filter_upwards [h _ (Metric.ball_mem_nhds 0 hε)] with n hn y hy
    have hb : dBar f y a ∈ Metric.ball (0 : ℝ) ε := hn y hy
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (dBar_nonneg f y a)] at hb
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hV
    filter_upwards [h ε hε] with n hn y hy
    apply hsub; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (dBar_nonneg f y a)]
    exact hn y hy

/-- A strategy for Player I in the finite-block game `G_{<ω}(S, f)`. -/
@[ext] structure StrategyIGFin (X : Type*) where
  /-- Initial set `P` played by Player I. -/
  init : Set X
  /-- Nonempty finite block of points played by Player I after Player II's set moves. -/
  step : List (Set X) → List X

/-- Validity of a Player I strategy `σ` in `G_{<ω}(S, f)`. -/
def IsValidStrategyIGFin (S : Set (Set X)) (σ : StrategyIGFin X) : Prop :=
  σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
    (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
      σ.step (s ++ [Q]) ≠ [] ∧ ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q
theorem isValidStrategyIGFin_def (S : Set (Set X)) (σ : StrategyIGFin X) :
    IsValidStrategyIGFin S σ = (σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
        σ.step (s ++ [Q]) ≠ [] ∧ ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q) := by rfl
@[simp, grind =] theorem isValidStrategyIGFin_iff (S : Set (Set X)) (σ : StrategyIGFin X) :
    IsValidStrategyIGFin S σ ↔ σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
        σ.step (s ++ [Q]) ≠ [] ∧ ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q := by rfl

/-- Sequence of finite blocks played by Player I under `σ : StrategyIGFin X` against `P`. -/
def playBlocksIGFin (σ : StrategyIGFin X) (P : ℕ → Set X) (n : ℕ) : List X :=
  σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n])
theorem playBlocksIGFin_def (σ : StrategyIGFin X) (P : ℕ → Set X) :
    playBlocksIGFin σ P = fun n ↦ σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl
@[simp, grind =] theorem playBlocksIGFin_apply (σ : StrategyIGFin X) (P : ℕ → Set X) (n : ℕ) :
    playBlocksIGFin σ P n = σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl

/-- Each block `playBlocksIGFin σ P n` of a valid strategy against legal sets `P` is nonempty. -/
theorem playBlocksIGFin_ne_nil {S : Set (Set X)} {σ : StrategyIGFin X}
    (hσ : IsValidStrategyIGFin S σ) {P : ℕ → Set X} (hP : ∀ n, P n ∈ S ∧ P n ⊆ σ.init)
    (n : ℕ) : playBlocksIGFin σ P n ≠ [] := by
  refine (hσ.2 (List.ofFn fun i : Fin n ↦ P i) (P n) ?_ (hP n).1 (hP n).2).1
  intro R hR; rw [List.mem_ofFn] at hR; rcases hR with ⟨i, rfl⟩; exact hP i.1

/-- Elements of `playBlocksIGFin σ P n` for a valid strategy against legal sets `P` lie in `P n`. -/
theorem playBlocksIGFin_mem {S : Set (Set X)} {σ : StrategyIGFin X}
    (hσ : IsValidStrategyIGFin S σ) {P : ℕ → Set X} (hP : ∀ n, P n ∈ S ∧ P n ⊆ σ.init)
    (n : ℕ) : ∀ y ∈ playBlocksIGFin σ P n, y ∈ P n := by
  refine (hσ.2 (List.ofFn fun i : Fin n ↦ P i) (P n) ?_ (hP n).1 (hP n).2).2
  intro R hR; rw [List.mem_ofFn] at hR; rcases hR with ⟨i, rfl⟩; exact hP i.1

/-- `σ` is a winning strategy for Player I in `G_{<ω}(S, f)`. -/
def IsWinningStrategyIGFin [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (σ : StrategyIGFin X) : Prop :=
  IsValidStrategyIGFin S σ ∧ ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) →
    ∀ hw : ∀ n, playBlocksIGFin σ P n ≠ [],
      ¬ WinsPlayII f (flattenBlocks (playBlocksIGFin σ P) hw)
theorem isWinningStrategyIGFin_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (σ : StrategyIGFin X) : IsWinningStrategyIGFin S f σ = (IsValidStrategyIGFin S σ ∧
      ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ∀ hw : ∀ n, playBlocksIGFin σ P n ≠ [],
        ¬ WinsPlayII f (flattenBlocks (playBlocksIGFin σ P) hw)) := by rfl
@[simp, grind =] theorem isWinningStrategyIGFin_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) (σ : StrategyIGFin X) : IsWinningStrategyIGFin S f σ ↔ IsValidStrategyIGFin S σ ∧
      ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ∀ hw : ∀ n, playBlocksIGFin σ P n ≠ [],
        ¬ WinsPlayII f (flattenBlocks (playBlocksIGFin σ P) hw) := by rfl

/-- Player I has a winning strategy in `G_{<ω}(S, f)`. -/
def HasWinningStrategyIGFin [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∃ σ : StrategyIGFin X, IsWinningStrategyIGFin S f σ
theorem hasWinningStrategyIGFin_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIGFin S f = ∃ σ : StrategyIGFin X, IsWinningStrategyIGFin S f σ := by rfl
@[simp, grind =] theorem hasWinningStrategyIGFin_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) :
    HasWinningStrategyIGFin S f ↔ ∃ σ : StrategyIGFin X, IsWinningStrategyIGFin S f σ := by rfl

/-- Validity of a Player II strategy `τ : Set X → List (List X) → Set X` in `G_{<ω}(S, f)`. -/
def IsValidStrategyIIGFin (S : Set (Set X)) (τ : Set X → List (List X) → Set X) : Prop :=
  ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P
theorem isValidStrategyIIGFin_def (S : Set (Set X)) (τ : Set X → List (List X) → Set X) :
    IsValidStrategyIIGFin S τ = ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P := by rfl
@[simp, grind =] theorem isValidStrategyIIGFin_iff (S : Set (Set X))
    (τ : Set X → List (List X) → Set X) :
    IsValidStrategyIIGFin S τ ↔ ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P := by rfl

/-- `w : ℕ → List X` is a legal block play against `τ` from initial set `P`. -/
def IsLegalPlayIIGFin (τ : Set X → List (List X) → Set X) (P : Set X) (w : ℕ → List X) : Prop :=
  ∀ n : ℕ, w n ≠ [] ∧ ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i)
theorem isLegalPlayIIGFin_def (τ : Set X → List (List X) → Set X) (P : Set X) (w : ℕ → List X) :
    IsLegalPlayIIGFin τ P w =
      ∀ n : ℕ, w n ≠ [] ∧ ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i) := by rfl
@[simp, grind =] theorem isLegalPlayIIGFin_iff (τ : Set X → List (List X) → Set X) (P : Set X)
    (w : ℕ → List X) : IsLegalPlayIIGFin τ P w ↔
      ∀ n : ℕ, w n ≠ [] ∧ ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i) := by rfl

/-- `τ` is a winning strategy for Player II in `G_{<ω}(S, f)`. -/
def IsWinningStrategyIIGFin [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (τ : Set X → List (List X) → Set X) : Prop :=
  IsValidStrategyIIGFin S τ ∧ ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGFin τ P w →
    ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw)
theorem isWinningStrategyIIGFin_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ)
    (τ : Set X → List (List X) → Set X) : IsWinningStrategyIIGFin S f τ =
      (IsValidStrategyIIGFin S τ ∧ ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGFin τ P w →
        ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw)) := by rfl
@[simp, grind =] theorem isWinningStrategyIIGFin_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) (τ : Set X → List (List X) → Set X) : IsWinningStrategyIIGFin S f τ ↔
      IsValidStrategyIIGFin S τ ∧ ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGFin τ P w →
        ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw) := by rfl

/-- Player II has a winning strategy in `G_{<ω}(S, f)`. -/
def HasWinningStrategyIIGFin [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGFin S f τ
theorem hasWinningStrategyIIGFin_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIGFin S f =
      ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGFin S f τ := by rfl
@[simp, grind =] theorem hasWinningStrategyIIGFin_iff [TopologicalSpace X] (S : Set (Set X))
    (f : X → ℝ) : HasWinningStrategyIIGFin S f ↔
      ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGFin S f τ := by rfl

/-- Players I and II cannot both possess winning strategies in `G_{<ω}(S, f)`. -/
theorem not_hasWinningStrategyIGFin_and_hasWinningStrategyIIGFin [TopologicalSpace X]
    (S : Set (Set X)) (f : X → ℝ) :
    ¬ (HasWinningStrategyIGFin S f ∧ HasWinningStrategyIIGFin S f) := by
  rintro ⟨⟨σ, hσval, hσwin⟩, ⟨τ, hτval, hτwin⟩⟩
  let PSeq : ℕ → Set X := fun n ↦ τ σ.init (battleHist σ.init σ.step τ n).2
  let wSeq : ℕ → List X := fun n ↦ σ.step ((battleHist σ.init σ.step τ n).1 ++ [PSeq n])
  have hw_eq : wSeq = playBlocksIGFin σ PSeq := by
    ext n : 1; dsimp only [wSeq, PSeq]; rw [playBlocksIGFin_apply, (battleHist_eq _ _ _ n).1]
  have hPSeq : ∀ n, PSeq n ∈ S ∧ PSeq n ⊆ σ.init := fun n ↦ hτval σ.init hσval.1 _
  have hne : ∀ n, playBlocksIGFin σ PSeq n ≠ [] := fun n ↦ playBlocksIGFin_ne_nil hσval hPSeq n
  have hleg : IsLegalPlayIIGFin τ σ.init wSeq := by
    intro n; refine ⟨hw_eq ▸ hne n, fun y hy ↦ ?_⟩
    have hy' : y ∈ PSeq n := playBlocksIGFin_mem hσval hPSeq n y (hw_eq ▸ hy)
    dsimp only [PSeq] at hy'; rwa [(battleHist_eq σ.init σ.step τ n).2] at hy'
  exact hσwin PSeq hPSeq hne (hτwin σ.init hσval.1 (playBlocksIGFin σ PSeq) (hw_eq ▸ hleg) hne)

/-- Determinacy of the finite-block game `G_{<ω}(S, f)`. -/
def IsDeterminedGFin [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) : Prop :=
  HasWinningStrategyIGFin S f ∨ HasWinningStrategyIIGFin S f
theorem isDeterminedGFin_def [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedGFin S f = (HasWinningStrategyIGFin S f ∨ HasWinningStrategyIIGFin S f) := by rfl
@[simp, grind =] theorem isDeterminedGFin_iff [TopologicalSpace X] (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedGFin S f ↔ HasWinningStrategyIGFin S f ∨ HasWinningStrategyIIGFin S f := by rfl

end FiniteBlockGame

/-! ### Scheduled block games `G_λ(S, f)` and topological strategy transfers -/

section ScheduledBlockGames

variable {X : Type*}

/-- A strategy for Player I in the scheduled block game `G_λ(S, f)`. -/
@[ext] structure StrategyIGLambda (X : Type*) where
  /-- Initial set `P` played by Player I. -/
  init : Set X
  /-- Finite block of points played by Player I after Player II's set moves. -/
  step : List (Set X) → List X

/-- Validity of a Player I strategy `σ` in `G_λ(S, f)`. -/
def IsValidStrategyIGLambda (lam : ℕ → ℕ) (S : Set (Set X)) (σ : StrategyIGLambda X) : Prop :=
  σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
    (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
      (σ.step (s ++ [Q])).length = lam (s.length + 1) - lam s.length ∧
        ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q
theorem isValidStrategyIGLambda_def (lam : ℕ → ℕ) (S : Set (Set X)) (σ : StrategyIGLambda X) :
    IsValidStrategyIGLambda lam S σ = (σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
        (σ.step (s ++ [Q])).length = lam (s.length + 1) - lam s.length ∧
          ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q) := by rfl
@[simp, grind =] theorem isValidStrategyIGLambda_iff (lam : ℕ → ℕ) (S : Set (Set X))
    (σ : StrategyIGLambda X) :
    IsValidStrategyIGLambda lam S σ ↔ σ.init ∈ S ∧ ∀ (s : List (Set X)) (Q : Set X),
      (∀ R ∈ s, R ∈ S ∧ R ⊆ σ.init) → Q ∈ S → Q ⊆ σ.init →
        (σ.step (s ++ [Q])).length = lam (s.length + 1) - lam s.length ∧
          ∀ y ∈ σ.step (s ++ [Q]), y ∈ Q := by rfl

/-- Sequence of finite blocks played by Player I under `σ : StrategyIGLambda X` against `P`. -/
def playBlocksIGLambda (σ : StrategyIGLambda X) (P : ℕ → Set X) (n : ℕ) : List X :=
  σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n])
theorem playBlocksIGLambda_def (σ : StrategyIGLambda X) (P : ℕ → Set X) :
    playBlocksIGLambda σ P = fun n ↦ σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl
@[simp, grind =] theorem playBlocksIGLambda_apply (σ : StrategyIGLambda X) (P : ℕ → Set X)
    (n : ℕ) : playBlocksIGLambda σ P n = σ.step ((List.ofFn fun i : Fin n ↦ P i) ++ [P n]) := by rfl

/-- Length of `playBlocksIGLambda σ P n` for a valid strategy against legal sets `P`. -/
theorem playBlocksIGLambda_length {lam : ℕ → ℕ} {S : Set (Set X)} {σ : StrategyIGLambda X}
    (hσ : IsValidStrategyIGLambda lam S σ) {P : ℕ → Set X}
    (hP : ∀ n, P n ∈ S ∧ P n ⊆ σ.init) (n : ℕ) :
    (playBlocksIGLambda σ P n).length = lam (n + 1) - lam n := by
  have hs : ∀ R ∈ (List.ofFn fun i : Fin n ↦ P i), R ∈ S ∧ R ⊆ σ.init := by
    intro R hR; rw [List.mem_ofFn] at hR; rcases hR with ⟨i, rfl⟩; exact hP i.1
  simpa using (hσ.2 (List.ofFn fun i : Fin n ↦ P i) (P n) hs (hP n).1 (hP n).2).1

/-- When `lam 0 = 0` and `Monotone lam`, blocks of length `lam (n + 1) - lam n` have cumulative
cutoffs `blockCutoff w n = lam n`. -/
theorem blockCutoff_eq_of_length_eq {lam : ℕ → ℕ} (hlam0 : lam 0 = 0) (hmono : Monotone lam)
    {w : ℕ → List X} (hlen : ∀ n, (w n).length = lam (n + 1) - lam n) :
    ∀ n : ℕ, blockCutoff w n = lam n
  | 0 => hlam0.symm
  | n + 1 => by
    rw [blockCutoff_succ, blockCutoff_eq_of_length_eq hlam0 hmono hlen n, hlen n]
    exact Nat.add_sub_of_le (hmono (Nat.le_succ n))

/-- `σ` is a winning strategy for Player I in `G_λ(S, f)`. -/
def IsWinningStrategyIGLambda [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X)) (f : X → ℝ)
    (σ : StrategyIGLambda X) : Prop :=
  IsValidStrategyIGLambda lam S σ ∧ ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) →
    ∀ hw : ∀ n, playBlocksIGLambda σ P n ≠ [],
      ¬ WinsPlayII f (flattenBlocks (playBlocksIGLambda σ P) hw)
theorem isWinningStrategyIGLambda_def [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) (σ : StrategyIGLambda X) : IsWinningStrategyIGLambda lam S f σ =
      (IsValidStrategyIGLambda lam S σ ∧ ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) →
        ∀ hw : ∀ n, playBlocksIGLambda σ P n ≠ [],
          ¬ WinsPlayII f (flattenBlocks (playBlocksIGLambda σ P) hw)) := by rfl
@[simp, grind =] theorem isWinningStrategyIGLambda_iff [TopologicalSpace X] (lam : ℕ → ℕ)
    (S : Set (Set X)) (f : X → ℝ) (σ : StrategyIGLambda X) :
    IsWinningStrategyIGLambda lam S f σ ↔ IsValidStrategyIGLambda lam S σ ∧
      ∀ P : ℕ → Set X, (∀ n, P n ∈ S ∧ P n ⊆ σ.init) → ∀ hw : ∀ n, playBlocksIGLambda σ P n ≠ [],
        ¬ WinsPlayII f (flattenBlocks (playBlocksIGLambda σ P) hw) := by rfl

/-- Player I has a winning strategy in `G_λ(S, f)`. -/
def HasWinningStrategyIGLambda [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) : Prop :=
  ∃ σ : StrategyIGLambda X, IsWinningStrategyIGLambda lam S f σ
theorem hasWinningStrategyIGLambda_def [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) : HasWinningStrategyIGLambda lam S f =
      ∃ σ : StrategyIGLambda X, IsWinningStrategyIGLambda lam S f σ := by rfl
@[simp, grind =] theorem hasWinningStrategyIGLambda_iff [TopologicalSpace X] (lam : ℕ → ℕ)
    (S : Set (Set X)) (f : X → ℝ) : HasWinningStrategyIGLambda lam S f ↔
      ∃ σ : StrategyIGLambda X, IsWinningStrategyIGLambda lam S f σ := by rfl

/-- Validity of a Player II strategy `τ` in `G_λ(S, f)`. -/
def IsValidStrategyIIGLambda (S : Set (Set X)) (τ : Set X → List (List X) → Set X) : Prop :=
  ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P
theorem isValidStrategyIIGLambda_def (S : Set (Set X)) (τ : Set X → List (List X) → Set X) :
    IsValidStrategyIIGLambda S τ = ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P := by rfl
@[simp, grind =] theorem isValidStrategyIIGLambda_iff (S : Set (Set X))
    (τ : Set X → List (List X) → Set X) :
    IsValidStrategyIIGLambda S τ ↔ ∀ P ∈ S, ∀ ws : List (List X), τ P ws ∈ S ∧ τ P ws ⊆ P := by rfl

/-- Legal play `w : ℕ → List X` against Player II's strategy `τ` in `G_λ(S, f)`. -/
def IsLegalPlayIIGLambda (lam : ℕ → ℕ) (τ : Set X → List (List X) → Set X) (P : Set X)
    (w : ℕ → List X) : Prop :=
  ∀ n : ℕ, w n ≠ [] ∧ (w n).length = lam (n + 1) - lam n ∧
    ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i)
theorem isLegalPlayIIGLambda_def (lam : ℕ → ℕ) (τ : Set X → List (List X) → Set X) (P : Set X)
    (w : ℕ → List X) :
    IsLegalPlayIIGLambda lam τ P w = ∀ n : ℕ, w n ≠ [] ∧ (w n).length = lam (n + 1) - lam n ∧
      ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i) := by rfl
@[simp, grind =] theorem isLegalPlayIIGLambda_iff (lam : ℕ → ℕ)
    (τ : Set X → List (List X) → Set X) (P : Set X) (w : ℕ → List X) :
    IsLegalPlayIIGLambda lam τ P w ↔ ∀ n : ℕ, w n ≠ [] ∧ (w n).length = lam (n + 1) - lam n ∧
      ∀ y ∈ w n, y ∈ τ P (List.ofFn fun i : Fin n ↦ w i) := by rfl

/-- `τ` is a winning strategy for Player II in `G_λ(S, f)`. -/
def IsWinningStrategyIIGLambda [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X)) (f : X → ℝ)
    (τ : Set X → List (List X) → Set X) : Prop :=
  IsValidStrategyIIGLambda S τ ∧ ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGLambda lam τ P w →
    ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw)
theorem isWinningStrategyIIGLambda_def [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) (τ : Set X → List (List X) → Set X) : IsWinningStrategyIIGLambda lam S f τ =
      (IsValidStrategyIIGLambda S τ ∧ ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGLambda lam τ P w →
        ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw)) := by rfl
@[simp, grind =] theorem isWinningStrategyIIGLambda_iff [TopologicalSpace X] (lam : ℕ → ℕ)
    (S : Set (Set X)) (f : X → ℝ) (τ : Set X → List (List X) → Set X) :
    IsWinningStrategyIIGLambda lam S f τ ↔ IsValidStrategyIIGLambda S τ ∧
      ∀ P ∈ S, ∀ w : ℕ → List X, IsLegalPlayIIGLambda lam τ P w →
        ∀ hw : ∀ n, w n ≠ [], WinsPlayII f (flattenBlocks w hw) := by rfl

/-- Player II has a winning strategy in `G_λ(S, f)`. -/
def HasWinningStrategyIIGLambda [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) : Prop :=
  ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGLambda lam S f τ
theorem hasWinningStrategyIIGLambda_def [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) : HasWinningStrategyIIGLambda lam S f =
      ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGLambda lam S f τ := by rfl
@[simp, grind =] theorem hasWinningStrategyIIGLambda_iff [TopologicalSpace X] (lam : ℕ → ℕ)
    (S : Set (Set X)) (f : X → ℝ) : HasWinningStrategyIIGLambda lam S f ↔
      ∃ τ : Set X → List (List X) → Set X, IsWinningStrategyIIGLambda lam S f τ := by rfl

/-- Determinacy of `G_λ(S, f)`. -/
def IsDeterminedGLambda [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X)) (f : X → ℝ) : Prop :=
  HasWinningStrategyIGLambda lam S f ∨ HasWinningStrategyIIGLambda lam S f
theorem isDeterminedGLambda_def [TopologicalSpace X] (lam : ℕ → ℕ) (S : Set (Set X))
    (f : X → ℝ) : IsDeterminedGLambda lam S f =
      (HasWinningStrategyIGLambda lam S f ∨ HasWinningStrategyIIGLambda lam S f) := by rfl
@[simp, grind =] theorem isDeterminedGLambda_iff [TopologicalSpace X] (lam : ℕ → ℕ)
    (S : Set (Set X)) (f : X → ℝ) : IsDeterminedGLambda lam S f ↔
      HasWinningStrategyIGLambda lam S f ∨ HasWinningStrategyIIGLambda lam S f := by rfl

/-- Repeating each single-point move `lam (n + 1) - lam n` times turns a Player I winning strategy
in `G_1(S, f)` into one in `G_λ(S, f)` for any `StrictMono lam`. -/
theorem HasWinningStrategyIG1.hasWinningStrategyIGLambda [TopologicalSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) {S : Set (Set X)} {f : X → ℝ}
    (hI : HasWinningStrategyIG1 S f) : HasWinningStrategyIGLambda lam S f := by
  rcases hI with ⟨σ, hσval, hσwin⟩
  let σLam : StrategyIGLambda X :=
    ⟨σ.init, fun l ↦ List.replicate (lam l.length - lam (l.length - 1)) (σ.step l)⟩
  refine ⟨σLam, ⟨hσval.1, fun s Q hs hQ hQsub ↦ ?_⟩, fun P hP hw hwin ↦ ?_⟩
  · refine ⟨by simp [σLam], fun y hy ↦ ?_⟩
    simp only [σLam, List.mem_replicate] at hy; rw [hy.2]; exact hσval.2 s Q hs hQ hQsub
  · rw [winsPlayII_flattenBlocks_iff] at hwin; rcases hwin with ⟨a, ha, hfa⟩
    have hm : ∀ n, playSeqIG1 σ P n ∈ playBlocksIGLambda σLam P n := fun n ↦ by
      have hne : lam (n + 1) - lam n ≠ 0 := Nat.sub_ne_zero_of_lt (hlam (Nat.lt_succ_self n))
      simp [playBlocksIGLambda_apply, playSeqIG1_apply, σLam, List.mem_replicate, hne]
    refine hσwin P hP ⟨a, Filter.tendsto_def.mpr fun U hU ↦ ?_,
      Filter.tendsto_def.mpr fun V hV ↦ ?_⟩
    · filter_upwards [ha U hU] with n hn using hn _ (hm n)
    · filter_upwards [hfa V hV] with n hn using hn _ (hm n)

/-- Every Player II winning strategy in `G_{<ω}(S, f)` is directly a Player II winning strategy in
`G_λ(S, f)`. -/
theorem HasWinningStrategyIIGFin.hasWinningStrategyIIGLambda [TopologicalSpace X]
    (lam : ℕ → ℕ) {S : Set (Set X)} {f : X → ℝ} (hII : HasWinningStrategyIIGFin S f) :
    HasWinningStrategyIIGLambda lam S f := by
  rcases hII with ⟨τ, hτval, hτwin⟩
  exact ⟨τ, hτval, fun P hP w hleg hw ↦ hτwin P hP w (fun n ↦ ⟨(hleg n).1, (hleg n).2.2⟩) hw⟩

/-- For `StrictMono lam`, any Player I winning strategy in `G_λ(S, f)` is also one in
`G_{<ω}(S, f)`. -/
theorem HasWinningStrategyIGLambda.hasWinningStrategyIGFin [TopologicalSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) {S : Set (Set X)} {f : X → ℝ}
    (hI : HasWinningStrategyIGLambda lam S f) : HasWinningStrategyIGFin S f := by
  rcases hI with ⟨σ, hσval, hσwin⟩
  refine ⟨⟨σ.init, σ.step⟩, ⟨hσval.1, fun s Q hs hQ hQsub ↦ ?_⟩, fun P hP hw ↦ hσwin P hP hw⟩
  obtain ⟨hlen, hmem⟩ := hσval.2 s Q hs hQ hQsub
  have hpos : 0 < lam (s.length + 1) - lam s.length :=
    Nat.sub_pos_of_lt (hlam (Nat.lt_succ_self s.length))
  exact ⟨List.length_pos_iff.mp (hlen ▸ hpos), hmem⟩

/-- For `StrictMono lam`, any Player II winning strategy in `G_λ(S, f)` induces one in `G_1(S, f)`
by replicating single-point moves. -/
theorem HasWinningStrategyIIGLambda.hasWinningStrategyIIG1 [TopologicalSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) {S : Set (Set X)} {f : X → ℝ}
    (hII : HasWinningStrategyIIGLambda lam S f) : HasWinningStrategyIIG1 S f := by
  rcases hII with ⟨τ, hτval, hτwin⟩
  let τ1 : Set X → List X → Set X := fun P xs ↦
    τ P (List.ofFn fun i : Fin xs.length ↦ List.replicate (lam (i.1 + 1) - lam i.1) xs[i])
  refine ⟨τ1, fun P hP xs ↦ hτval P hP _, fun P hP x hleg ↦ ?_⟩
  let w : ℕ → List X := fun n ↦ List.replicate (lam (n + 1) - lam n) (x n)
  have hne : ∀ n, lam (n + 1) - lam n ≠ 0 :=
    fun n ↦ Nat.sub_ne_zero_of_lt (hlam (Nat.lt_succ_self n))
  have hw_ne : ∀ n, w n ≠ [] := fun n ↦ by simp [w, hne n]
  have hlegLam : IsLegalPlayIIGLambda lam τ P w := by
    intro n; refine ⟨hw_ne n, by simp [w], fun y hy ↦ ?_⟩
    simp only [w, List.mem_replicate] at hy; rw [hy.2]
    have hlist : (List.ofFn fun i : Fin (List.ofFn fun j : Fin n ↦ x j.1).length ↦
        List.replicate (lam (i.1 + 1) - lam i.1) (List.ofFn fun j : Fin n ↦ x j.1)[i]) =
          List.ofFn (fun i : Fin n ↦ w i.1) := by apply List.ext_getElem <;> simp [w]
    simpa only [τ1, hlist] using hleg n
  obtain ⟨a, ha, hfa⟩ := (winsPlayII_flattenBlocks_iff f hw_ne).mp (hτwin P hP w hlegLam hw_ne)
  refine ⟨a, Filter.tendsto_def.mpr fun U hU ↦ ?_, Filter.tendsto_def.mpr fun V hV ↦ ?_⟩
  · filter_upwards [ha U hU] with n hn using hn (x n) (List.mem_replicate.mpr ⟨hne n, rfl⟩)
  · filter_upwards [hfa V hV] with n hn using hn (x n) (List.mem_replicate.mpr ⟨hne n, rfl⟩)

/-- Players I and II cannot both possess winning strategies in `G_λ(S, f)` when `StrictMono lam`. -/
theorem not_hasWinningStrategyIGLambda_and_hasWinningStrategyIIGLambda [TopologicalSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) (S : Set (Set X)) (f : X → ℝ) :
    ¬ (HasWinningStrategyIGLambda lam S f ∧ HasWinningStrategyIIGLambda lam S f) := by
  rintro ⟨⟨σ, hσval, hσwin⟩, ⟨τ, hτval, hτwin⟩⟩
  let PSeq : ℕ → Set X := fun n ↦ τ σ.init (battleHist σ.init σ.step τ n).2
  let wSeq : ℕ → List X := fun n ↦ σ.step ((battleHist σ.init σ.step τ n).1 ++ [PSeq n])
  have hw_eq : wSeq = playBlocksIGLambda σ PSeq := by
    ext n : 1; dsimp only [wSeq, PSeq]; rw [playBlocksIGLambda_apply, (battleHist_eq _ _ _ n).1]
  have hPSeq : ∀ n, PSeq n ∈ S ∧ PSeq n ⊆ σ.init := fun n ↦ hτval σ.init hσval.1 _
  have hlen : ∀ n, (wSeq n).length = lam (n + 1) - lam n :=
    fun n ↦ hw_eq ▸ playBlocksIGLambda_length hσval hPSeq n
  have hne : ∀ n, wSeq n ≠ [] := fun n ↦ List.length_pos_iff.mp <| by
    rw [hlen n]; exact Nat.sub_pos_of_lt (hlam (Nat.lt_succ_self n))
  have hleg : IsLegalPlayIIGLambda lam τ σ.init wSeq := by
    intro n; refine ⟨hne n, hlen n, fun y hy ↦ ?_⟩
    have hs : ∀ R ∈ (List.ofFn fun i : Fin n ↦ PSeq i.1), R ∈ S ∧ R ⊆ σ.init := by
      intro R hR; rw [List.mem_ofFn] at hR; rcases hR with ⟨i, rfl⟩; exact hPSeq i.1
    have hmem := (hσval.2 _ (PSeq n) hs (hPSeq n).1 (hPSeq n).2).2
    rw [← playBlocksIGLambda_apply, ← hw_eq] at hmem
    have hy' : y ∈ PSeq n := hmem y hy
    dsimp only [PSeq] at hy'; rwa [(battleHist_eq σ.init σ.step τ n).2] at hy'
  have hne' : ∀ n, playBlocksIGLambda σ PSeq n ≠ [] := hw_eq ▸ hne
  exact hσwin PSeq hPSeq hne'
    (hτwin σ.init hσval.1 (playBlocksIGLambda σ PSeq) (hw_eq ▸ hleg) hne')

end ScheduledBlockGames

/-! ### Metric equivalence of `G_1(S, f)`, `G_{<ω}(S, f)`, `G_λ(S, f)`, and `G_m(S, f)` -/

section EquivalenceG1GFin

variable {X : Type*}

/-- Playing singleton blocks turns a Player I winning strategy in `G_1(S, f)` into one in
`G_{<ω}(S, f)` on any topological space. -/
theorem HasWinningStrategyIG1.hasWinningStrategyIGFin [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hI : HasWinningStrategyIG1 S f) :
    HasWinningStrategyIGFin S f :=
  (hI.hasWinningStrategyIGLambda strictMono_id).hasWinningStrategyIGFin strictMono_id

/-- Treating single points as singleton blocks turns a Player II winning strategy in
`G_{<ω}(S, f)` into one in `G_1(S, f)` on any topological space. -/
theorem HasWinningStrategyIIGFin.hasWinningStrategyIIG1 [TopologicalSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hII : HasWinningStrategyIIGFin S f) :
    HasWinningStrategyIIG1 S f :=
  (hII.hasWinningStrategyIIGLambda id).hasWinningStrategyIIG1 strictMono_id

private noncomputable def maxElemBy (g : X → ℝ) : (l : List X) → l ≠ [] → X
  | [a], _ => a
  | a :: b :: rest, _ =>
    let m := maxElemBy g (b :: rest) (List.cons_ne_nil b rest)
    if g m ≤ g a then a else m

private theorem maxElemBy_mem (g : X → ℝ) :
    ∀ (l : List X) (hl : l ≠ []), maxElemBy g l hl ∈ l
  | [a], _ => List.mem_singleton.mpr rfl
  | a :: b :: rest, _ => by
    dsimp only [maxElemBy]; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (maxElemBy_mem g (b :: rest) (List.cons_ne_nil b rest))

private theorem le_maxElemBy (g : X → ℝ) :
    ∀ (l : List X) (hl : l ≠ []) {y : X}, y ∈ l → g y ≤ g (maxElemBy g l hl)
  | [a], _, _, hy => by rw [List.mem_singleton.mp hy]; exact le_rfl
  | a :: b :: rest, _, y, hy => by
    dsimp only [maxElemBy]; split_ifs with hma
    · rcases List.mem_cons.mp hy with rfl | hrest
      · exact le_rfl
      · exact (le_maxElemBy g (b :: rest) (List.cons_ne_nil b rest) hrest).trans hma
    · rcases List.mem_cons.mp hy with rfl | hrest
      · exact le_of_not_ge hma
      · exact le_maxElemBy g (b :: rest) (List.cons_ne_nil b rest) hrest

private noncomputable def step1Rev [MetricSpace X] (f : X → ℝ)
    (σ : StrategyIGFin X) (x₀ : X) : List (Set X) → X
  | [] => x₀
  | [P₀] => if hw : σ.step [P₀] ≠ [] then (σ.step [P₀]).head hw else x₀
  | Q :: PPrev :: revRest =>
    let b := step1Rev f σ x₀ (PPrev :: revRest)
    let w := σ.step ((Q :: PPrev :: revRest).reverse)
    if hw : w ≠ [] then maxElemBy (fun a ↦ dBar f b a) w hw else x₀

/-- On a metric space `X`, a Player I winning strategy in `G_{<ω}(S, f)` yields a Player I
winning strategy in `G_1(S, f)` by selecting a `dBar`-farthest element in each block. -/
theorem HasWinningStrategyIGFin.hasWinningStrategyIG1 [MetricSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hI : HasWinningStrategyIGFin S f) :
    HasWinningStrategyIG1 S f := by
  rcases hI with ⟨σ, hσval, hσwin⟩
  have hinit_ne : σ.step [σ.init] ≠ [] := (hσval.2 [] σ.init (by simp) hσval.1 Set.Subset.rfl).1
  let x₀ : X := (σ.step [σ.init]).head hinit_ne
  let σ1 : StrategyIG1 X := ⟨σ.init, fun l ↦ step1Rev f σ x₀ l.reverse⟩
  have hstep_mem : ∀ (s : List (Set X)) (Q : Set X),
      σ.step (s ++ [Q]) ≠ [] → σ1.step (s ++ [Q]) ∈ σ.step (s ++ [Q]) := by
    intro s Q hne; rcases s.eq_nil_or_concat with rfl | ⟨s', PPrev, rfl⟩
    · rw [List.nil_append] at hne ⊢; dsimp only [σ1]; rw [List.reverse_singleton]
      dsimp only [step1Rev]; rw [dite_eq_left_of_eq_true (eq_true hne)]; exact List.head_mem hne
    · rw [List.concat_eq_append] at hne ⊢
      have hrev : (s' ++ [PPrev] ++ [Q]).reverse = Q :: PPrev :: s'.reverse := by
        simp [List.append_assoc]
      have hrev2 : (Q :: PPrev :: s'.reverse).reverse = s' ++ [PPrev] ++ [Q] := by
        rw [← hrev, List.reverse_reverse]
      dsimp only [σ1]; rw [hrev]; dsimp only [step1Rev]; rw [hrev2]
      rw [dite_eq_left_of_eq_true (eq_true hne)]; exact maxElemBy_mem _ _ hne
  have hstep_max : ∀ (s' : List (Set X)) (PPrev Q : Set X),
      σ.step (s' ++ [PPrev] ++ [Q]) ≠ [] → ∀ y ∈ σ.step (s' ++ [PPrev] ++ [Q]),
        dBar f (σ1.step (s' ++ [PPrev])) y ≤
          dBar f (σ1.step (s' ++ [PPrev])) (σ1.step (s' ++ [PPrev] ++ [Q])) := by
    intro s' PPrev Q hne y hy
    have hrev : (s' ++ [PPrev] ++ [Q]).reverse = Q :: PPrev :: s'.reverse := by
      simp [List.append_assoc]
    have hrev2 : (Q :: PPrev :: s'.reverse).reverse = s' ++ [PPrev] ++ [Q] := by
      rw [← hrev, List.reverse_reverse]
    dsimp only [σ1]; rw [hrev, (by simp : (s' ++ [PPrev]).reverse = PPrev :: s'.reverse)]
    dsimp only [step1Rev]; rw [hrev2, dite_eq_left_of_eq_true (eq_true hne)]
    exact le_maxElemBy _ _ hne hy
  refine ⟨σ1, ⟨hσval.1, fun s Q hs hQ hQsub ↦ ?_⟩, fun P hP hwin1 ↦ ?_⟩
  · obtain ⟨hne, hmem⟩ := hσval.2 s Q hs hQ hQsub; exact hmem _ (hstep_mem s Q hne)
  · let w : ℕ → List X := playBlocksIGFin σ P
    have hw : ∀ n, w n ≠ [] := fun n ↦ playBlocksIGFin_ne_nil hσval hP n
    obtain ⟨a, ha⟩ := (winsPlayII_iff_exists_tendsto_dBar f _).mp hwin1
    have hnot : ¬ WinsPlayII f (flattenBlocks w hw) := hσwin P hP hw
    rw [winsPlayII_flattenBlocks_iff_dBar] at hnot; push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot a
    have hε3 : 0 < ε / 3 := by linarith
    have hconv : ∀ᶠ n in Filter.atTop, dBar f (playSeqIG1 σ1 P n) a < ε / 3 := by
      filter_upwards [ha (Metric.ball_mem_nhds (0 : ℝ) hε3)] with n hn
      have hb : dBar f (playSeqIG1 σ1 P n) a ∈ Metric.ball (0 : ℝ) (ε / 3) := hn
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (dBar_nonneg f _ a)] at hb
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hconv
    obtain ⟨m, hm, y, hyw, hyε⟩ := Filter.frequently_atTop.mp hfreq (N₀ + 1)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have hx_k : dBar f (playSeqIG1 σ1 P k) a < ε / 3 := hN₀ k (by omega)
    have hx_k1 : dBar f (playSeqIG1 σ1 P (k + 1)) a < ε / 3 := hN₀ (k + 1) (by omega)
    have hlist : (List.ofFn fun i : Fin (k + 1) ↦ P i.1) ++ [P (k + 1)] =
        (List.ofFn fun i : Fin k ↦ P i.1) ++ [P k] ++ [P (k + 1)] := by
      rw [List.ofFn_succ', List.concat_eq_append]; rfl
    have hw_eq : w (k + 1) =
        σ.step ((List.ofFn fun i : Fin k ↦ P i.1) ++ [P k] ++ [P (k + 1)]) := by
      simp only [w, playBlocksIGFin_apply, hlist]
    have hmax : dBar f (playSeqIG1 σ1 P k) y ≤
        dBar f (playSeqIG1 σ1 P k) (playSeqIG1 σ1 P (k + 1)) := by
      simpa only [playSeqIG1_apply, hlist] using
        hstep_max _ (P k) (P (k + 1)) (hw_eq ▸ hw (k + 1)) y (hw_eq ▸ hyw)
    have htri1 : dBar f (playSeqIG1 σ1 P k) (playSeqIG1 σ1 P (k + 1)) ≤
        dBar f (playSeqIG1 σ1 P k) a + dBar f (playSeqIG1 σ1 P (k + 1)) a := by
      rw [dBar_comm f (playSeqIG1 σ1 P (k + 1)) a]; exact dBar_triangle f _ a _
    have htri2 : dBar f y a ≤ dBar f (playSeqIG1 σ1 P k) y + dBar f (playSeqIG1 σ1 P k) a := by
      rw [dBar_comm f (playSeqIG1 σ1 P k) y]; exact dBar_triangle f y _ a
    linarith

private noncomputable def compressBlocksAux [MetricSpace X] (f : X → ℝ)
    (prev : X) : List (List X) → List X
  | [] => []
  | w :: ws =>
    if hw : w ≠ [] then
      let cur := maxElemBy (fun y ↦ dBar f prev y) w hw
      cur :: compressBlocksAux f cur ws
    else compressBlocksAux f prev ws

private noncomputable def compressBlocks [MetricSpace X] (f : X → ℝ) : List (List X) → List X
  | [] => []
  | w₀ :: ws =>
    if hw₀ : w₀ ≠ [] then
      let x₀ := maxElemBy (fun y ↦ dBar f (w₀.head hw₀) y) w₀ hw₀
      x₀ :: compressBlocksAux f x₀ ws
    else []

private noncomputable def compressedSeq [MetricSpace X] (f : X → ℝ)
    (w : ℕ → List X) (hw : ∀ n, w n ≠ []) : ℕ → X
  | 0 => maxElemBy (fun y ↦ dBar f ((w 0).head (hw 0)) y) (w 0) (hw 0)
  | n + 1 => maxElemBy (fun y ↦ dBar f (compressedSeq f w hw n) y) (w (n + 1)) (hw (n + 1))

private theorem compressBlocksAux_ofFn [MetricSpace X] (f : X → ℝ)
    (w : ℕ → List X) (hw : ∀ n, w n ≠ []) : ∀ (m k : ℕ),
      compressBlocksAux f (compressedSeq f w hw k)
        (List.ofFn fun i : Fin m ↦ w (k + 1 + i.1)) =
        List.ofFn (fun i : Fin m ↦ compressedSeq f w hw (k + 1 + i.1))
  | 0, _ => rfl
  | m + 1, k => by
    rw [List.ofFn_succ, List.ofFn_succ]
    change compressBlocksAux f (compressedSeq f w hw k)
        (w (k + 1) :: List.ofFn fun i : Fin m ↦ w (k + 1 + (i.succ : ℕ))) =
      compressedSeq f w hw (k + 1) ::
        List.ofFn fun i : Fin m ↦ compressedSeq f w hw (k + 1 + (i.succ : ℕ))
    dsimp only [compressBlocksAux]; rw [dite_eq_left_of_eq_true (eq_true (hw (k + 1)))]
    change compressedSeq f w hw (k + 1) :: compressBlocksAux f (compressedSeq f w hw (k + 1))
      (List.ofFn fun i : Fin m ↦ w (k + 1 + (i.succ : ℕ))) = _; congr 1
    have hs1 : (fun i : Fin m ↦ w (k + 1 + (i.succ : ℕ))) =
        fun i : Fin m ↦ w ((k + 1) + 1 + i.1) := by ext i : 1; congr 1; simp [Fin.val_succ]; omega
    have hs2 : (fun i : Fin m ↦ compressedSeq f w hw (k + 1 + (i.succ : ℕ))) =
        fun i : Fin m ↦ compressedSeq f w hw ((k + 1) + 1 + i.1) := by
      ext i : 1; congr 1; simp [Fin.val_succ]; omega
    rw [hs1, hs2]; exact compressBlocksAux_ofFn f w hw m (k + 1)

private theorem compressBlocks_ofFn [MetricSpace X] (f : X → ℝ)
    (w : ℕ → List X) (hw : ∀ n, w n ≠ []) : ∀ n : ℕ,
      compressBlocks f (List.ofFn fun i : Fin n ↦ w i.1) =
        List.ofFn (fun i : Fin n ↦ compressedSeq f w hw i.1)
  | 0 => rfl
  | m + 1 => by
    rw [List.ofFn_succ, List.ofFn_succ]
    change compressBlocks f (w 0 :: List.ofFn fun i : Fin m ↦ w (i.succ : ℕ)) =
      compressedSeq f w hw 0 :: List.ofFn fun i : Fin m ↦ compressedSeq f w hw (i.succ : ℕ)
    dsimp only [compressBlocks]; rw [dite_eq_left_of_eq_true (eq_true (hw 0))]
    change compressedSeq f w hw 0 :: compressBlocksAux f (compressedSeq f w hw 0)
      (List.ofFn fun i : Fin m ↦ w (i.succ : ℕ)) = _; congr 1
    have hs1 : (fun i : Fin m ↦ w (i.succ : ℕ)) = fun i : Fin m ↦ w (0 + 1 + i.1) := by
      ext i : 1; congr 1; simp [Fin.val_succ]; omega
    have hs2 : (fun i : Fin m ↦ compressedSeq f w hw (i.succ : ℕ)) =
        fun i : Fin m ↦ compressedSeq f w hw (0 + 1 + i.1) := by
      ext i : 1; congr 1; simp [Fin.val_succ]; omega
    rw [hs1, hs2]; exact compressBlocksAux_ofFn f w hw m 0

/-- On a metric space `X`, a Player II winning strategy in `G_1(S, f)` yields a Player II
winning strategy in `G_{<ω}(S, f)` by compressing each block via `dBar`-maximization. -/
theorem HasWinningStrategyIIG1.hasWinningStrategyIIGFin [MetricSpace X]
    {S : Set (Set X)} {f : X → ℝ} (hII : HasWinningStrategyIIG1 S f) :
    HasWinningStrategyIIGFin S f := by
  rcases hII with ⟨τ1, hτ1val, hτ1win⟩
  let τFin : Set X → List (List X) → Set X := fun P ws ↦ τ1 P (compressBlocks f ws)
  refine ⟨τFin, fun P hP ws ↦ hτ1val P hP _, fun P hP w hleg hw ↦ ?_⟩
  let xBar : ℕ → X := compressedSeq f w hw
  have hxBar_mem : ∀ n, xBar n ∈ w n := fun n ↦ by cases n <;> exact maxElemBy_mem _ _ _
  have hleg1 : IsLegalPlayIIG1 τ1 P xBar := fun n ↦ by
    simpa only [τFin, xBar, compressBlocks_ofFn f w hw n] using (hleg n).2 (xBar n) (hxBar_mem n)
  obtain ⟨a, ha⟩ := (winsPlayII_iff_exists_tendsto_dBar f xBar).mp (hτ1win P hP xBar hleg1)
  rw [winsPlayII_flattenBlocks_iff_dBar]; refine ⟨a, fun ε hε ↦ ?_⟩
  have hε3 : 0 < ε / 3 := by linarith
  have hconv : ∀ᶠ n in Filter.atTop, dBar f (xBar n) a < ε / 3 := by
    filter_upwards [ha (Metric.ball_mem_nhds (0 : ℝ) hε3)] with n hn
    have hb : dBar f (xBar n) a ∈ Metric.ball (0 : ℝ) (ε / 3) := hn
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (dBar_nonneg f _ a)] at hb
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hconv
  rw [Filter.eventually_atTop]; refine ⟨N₀ + 1, fun n hn y hy ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hx_k : dBar f (xBar k) a < ε / 3 := hN₀ k (by omega)
  have hx_k1 : dBar f (xBar (k + 1)) a < ε / 3 := hN₀ (k + 1) (by omega)
  have hmax : dBar f (xBar k) y ≤ dBar f (xBar k) (xBar (k + 1)) :=
    le_maxElemBy (fun z ↦ dBar f (xBar k) z) (w (k + 1)) (hw (k + 1)) hy
  have htri1 : dBar f y a ≤ dBar f (xBar k) y + dBar f (xBar k) a := by
    rw [dBar_comm f (xBar k) y]; exact dBar_triangle f y (xBar k) a
  have htri2 : dBar f (xBar k) (xBar (k + 1)) ≤ dBar f (xBar k) a + dBar f (xBar (k + 1)) a := by
    rw [dBar_comm f (xBar (k + 1)) a]; exact dBar_triangle f (xBar k) a (xBar (k + 1))
  linarith

/-- On a metric space `X`, Player I wins `G_1(S, f)` iff Player I wins `G_{<ω}(S, f)`. -/
theorem hasWinningStrategyIG1_iff_hasWinningStrategyIGFin [MetricSpace X]
    (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIG1 S f ↔ HasWinningStrategyIGFin S f :=
  ⟨HasWinningStrategyIG1.hasWinningStrategyIGFin, HasWinningStrategyIGFin.hasWinningStrategyIG1⟩

/-- On a metric space `X`, Player II wins `G_1(S, f)` iff Player II wins `G_{<ω}(S, f)`. -/
theorem hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin [MetricSpace X]
    (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIG1 S f ↔ HasWinningStrategyIIGFin S f :=
  ⟨HasWinningStrategyIIG1.hasWinningStrategyIIGFin,
    HasWinningStrategyIIGFin.hasWinningStrategyIIG1⟩

/-- Equivalence of the games `G_1(S, f)` and `G_{<ω}(S, f)` on any metric space `X`. -/
theorem gamesEquivalent_g1_gFin [MetricSpace X] (S : Set (Set X)) (f : X → ℝ) :
    (HasWinningStrategyIG1 S f ↔ HasWinningStrategyIGFin S f) ∧
      (HasWinningStrategyIIG1 S f ↔ HasWinningStrategyIIGFin S f) :=
  ⟨hasWinningStrategyIG1_iff_hasWinningStrategyIGFin S f,
    hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin S f⟩

/-- On a metric space `X`, `G_1(S, f)` is determined iff `G_{<ω}(S, f)` is determined. -/
theorem isDeterminedG1_iff_isDeterminedGFin [MetricSpace X]
    (S : Set (Set X)) (f : X → ℝ) : IsDeterminedG1 S f ↔ IsDeterminedGFin S f := by
  simp only [isDeterminedG1_iff, isDeterminedGFin_iff,
    hasWinningStrategyIG1_iff_hasWinningStrategyIGFin,
    hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin]

/-- On a metric space `X`, Player I wins `G_λ(S, f)` iff Player I wins `G_1(S, f)`. -/
theorem hasWinningStrategyIGLambda_iff_hasWinningStrategyIG1 [MetricSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIGLambda lam S f ↔ HasWinningStrategyIG1 S f :=
  ⟨fun h ↦ (h.hasWinningStrategyIGFin hlam).hasWinningStrategyIG1,
    fun h ↦ h.hasWinningStrategyIGLambda hlam⟩

/-- On a metric space `X`, Player II wins `G_λ(S, f)` iff Player II wins `G_1(S, f)`. -/
theorem hasWinningStrategyIIGLambda_iff_hasWinningStrategyIIG1 [MetricSpace X]
    {lam : ℕ → ℕ} (hlam : StrictMono lam) (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIGLambda lam S f ↔ HasWinningStrategyIIG1 S f :=
  ⟨fun h ↦ h.hasWinningStrategyIIG1 hlam,
    fun h ↦ h.hasWinningStrategyIIGFin.hasWinningStrategyIIGLambda lam⟩

/-- Equivalence of `G_λ(S, f)` and `G_1(S, f)` on metric spaces for `StrictMono lam`. -/
theorem gamesEquivalent_gLambda_g1 [MetricSpace X] {lam : ℕ → ℕ} (hlam : StrictMono lam)
    (S : Set (Set X)) (f : X → ℝ) :
    (HasWinningStrategyIGLambda lam S f ↔ HasWinningStrategyIG1 S f) ∧
      (HasWinningStrategyIIGLambda lam S f ↔ HasWinningStrategyIIG1 S f) :=
  ⟨hasWinningStrategyIGLambda_iff_hasWinningStrategyIG1 hlam S f,
    hasWinningStrategyIIGLambda_iff_hasWinningStrategyIIG1 hlam S f⟩

/-- Equivalence of `G_λ(S, f)` and `G_{<ω}(S, f)` on metric spaces for `StrictMono lam`. -/
theorem gamesEquivalent_gLambda_gFin [MetricSpace X] {lam : ℕ → ℕ} (hlam : StrictMono lam)
    (S : Set (Set X)) (f : X → ℝ) :
    (HasWinningStrategyIGLambda lam S f ↔ HasWinningStrategyIGFin S f) ∧
      (HasWinningStrategyIIGLambda lam S f ↔ HasWinningStrategyIIGFin S f) :=
  ⟨(hasWinningStrategyIGLambda_iff_hasWinningStrategyIG1 hlam S f).trans
      (hasWinningStrategyIG1_iff_hasWinningStrategyIGFin S f),
    (hasWinningStrategyIIGLambda_iff_hasWinningStrategyIIG1 hlam S f).trans
      (hasWinningStrategyIIG1_iff_hasWinningStrategyIIGFin S f)⟩

/-- On a metric space `X`, `G_λ(S, f)` is determined iff `G_1(S, f)` is determined. -/
theorem isDeterminedGLambda_iff_isDeterminedG1 [MetricSpace X] {lam : ℕ → ℕ}
    (hlam : StrictMono lam) (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedGLambda lam S f ↔ IsDeterminedG1 S f := by
  simp only [isDeterminedGLambda_iff, isDeterminedG1_iff,
    hasWinningStrategyIGLambda_iff_hasWinningStrategyIG1 hlam,
    hasWinningStrategyIIGLambda_iff_hasWinningStrategyIIG1 hlam]

/-- Linear cutoff schedule `blockSchedule m n = m * n` for the constant-block game `G_m(S, f)`. -/
def blockSchedule (m n : ℕ) : ℕ := m * n
theorem blockSchedule_def (m : ℕ) : blockSchedule m = fun n ↦ m * n := by rfl
@[simp, grind =] theorem blockSchedule_apply (m n : ℕ) : blockSchedule m n = m * n := by rfl

/-- `blockSchedule m` is strictly increasing for `0 < m`. -/
theorem strictMono_blockSchedule {m : ℕ} (hm : 0 < m) : StrictMono (blockSchedule m) :=
  fun a b hlt ↦ by dsimp only [blockSchedule]; exact Nat.mul_lt_mul_of_pos_left hlt hm

/-- Each step of `blockSchedule m` has constant block length `m`. -/
theorem blockSchedule_succ_sub (m n : ℕ) : blockSchedule m (n + 1) - blockSchedule m n = m := by
  simp [blockSchedule, Nat.mul_succ]

/-- Player I has a winning strategy in the constant-block game `G_m(S, f)`. -/
def HasWinningStrategyIGBlock [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) : Prop :=
  HasWinningStrategyIGLambda (blockSchedule m) S f
theorem hasWinningStrategyIGBlock_def [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIGBlock m S f = HasWinningStrategyIGLambda (blockSchedule m) S f := by rfl
@[simp, grind =] theorem hasWinningStrategyIGBlock_iff [TopologicalSpace X] (m : ℕ)
    (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIGBlock m S f ↔ HasWinningStrategyIGLambda (blockSchedule m) S f := by rfl

/-- Player II has a winning strategy in the constant-block game `G_m(S, f)`. -/
def HasWinningStrategyIIGBlock [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) : Prop :=
  HasWinningStrategyIIGLambda (blockSchedule m) S f
theorem hasWinningStrategyIIGBlock_def [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIGBlock m S f = HasWinningStrategyIIGLambda (blockSchedule m) S f := by rfl
@[simp, grind =] theorem hasWinningStrategyIIGBlock_iff [TopologicalSpace X] (m : ℕ)
    (S : Set (Set X)) (f : X → ℝ) :
    HasWinningStrategyIIGBlock m S f ↔ HasWinningStrategyIIGLambda (blockSchedule m) S f := by rfl

/-- Determinacy of the constant-block game `G_m(S, f)`. -/
def IsDeterminedGBlock [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) : Prop :=
  IsDeterminedGLambda (blockSchedule m) S f
theorem isDeterminedGBlock_def [TopologicalSpace X] (m : ℕ) (S : Set (Set X)) (f : X → ℝ) :
    IsDeterminedGBlock m S f = IsDeterminedGLambda (blockSchedule m) S f := by rfl
@[simp, grind =] theorem isDeterminedGBlock_iff [TopologicalSpace X] (m : ℕ) (S : Set (Set X))
    (f : X → ℝ) : IsDeterminedGBlock m S f ↔ IsDeterminedGLambda (blockSchedule m) S f := by rfl

/-- Equivalence of the constant-block game `G_m(S, f)` (`0 < m`) and `G_1(S, f)` on metric
spaces. -/
theorem gamesEquivalent_gBlock_g1 [MetricSpace X] {m : ℕ} (hm : 0 < m)
    (S : Set (Set X)) (f : X → ℝ) :
    (HasWinningStrategyIGBlock m S f ↔ HasWinningStrategyIG1 S f) ∧
      (HasWinningStrategyIIGBlock m S f ↔ HasWinningStrategyIIG1 S f) :=
  gamesEquivalent_gLambda_g1 (strictMono_blockSchedule hm) S f

end EquivalenceG1GFin

end Papers.arxiv_2405_15263

end
