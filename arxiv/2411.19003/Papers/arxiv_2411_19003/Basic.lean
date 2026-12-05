module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mackenzie, Abdallah Saffidine,
   "Refuting the Direct Sum Conjecture for Total Functions in Deterministic Communication
   Complexity", arXiv:2411.19003, https://arxiv.org/abs/2411.19003. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Discrepancy
public import CslibFrontier.Computability.Communication.FoolingSet
public import CslibFrontier.Computability.Communication.Operations
public import CslibFrontier.Computability.Communication.Partition
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Communication.Announce
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations for Refuting the Direct Sum Conjecture

This module formalizes the core definitions and preliminary results from Sections 2 and 3.1–3.2 of
Simon Mackenzie and Abdallah Saffidine, *Refuting the Direct Sum Conjecture for Total Functions in
Deterministic Communication Complexity* (`arXiv:2411.19003`):

- Two-party deterministic protocols (`Cslib.Communication.Protocol`), partial protocols
  (`PartialProtocol`, Definition `definition:PartialProtocol`), Boolean communication games
  (`BoolGame`), deterministic communication complexity (`commComplexity`, `setComplexity`,
  `setCommComplexity`, Definition `def:CC`), and transposition invariance (Proposition 2.5).
- The Direct Sum operation (`directSum`, Definition `def:directSum`) and Direct Sum Conjecture
  (`DirectSumConjecture`, Conjecture 2.6).
- Binary interlacing (`binaryInterlace`, Definition `def:OverBinary`), functional interlacing
  (`funcInterlace`, Definition `def:funcOverOp`), matrix interlacing (`BoolGame.interlace`,
  Definition `def:overOperation`), subgames and set-subgames (`BoolGame.Subgame`, `SetSubgame`,
  Definitions `def:Subgames`, `def:SetSubgames`), and monotonicity of complexity under subgames
  (`setComplexity_le_of_setSubgame`, Proposition `prop:subgames`).
- The alternating communicating game family (`phiZero`, `altGame`, Definition
  `definition:AlternatingGame`), its dimension recurrences, and the barrier showing that rank,
  fooling set, monochromatic rectangle tiling, and inverse discrepancy lower bounds cannot
  establish `D(φ_i⟨B⟩) ≥ (i + 1) k` when `2 ^ (k - 1) < B < 2 ^ k` (Proposition 3.10).
-/

public section

namespace Papers.arxiv_2411_19003

open Cslib Cslib.Communication Finset

/-! ### Partial Protocols and Finite Boolean Communication Games -/

/-- A *partial protocol* (Definition `definition:PartialProtocol`) over `X × Y`, represented as a
protocol whose leaves output combinatorial rectangles `X_v × Y_v` covering `X` and `Y` with
pairwise-disjoint sides across distinct leaves. -/
structure PartialProtocol (X Y : Type*) where
  /-- The underlying protocol tree whose leaves carry pairs `(X_v, Y_v)`. -/
  tree : Protocol X Y (Set X × Set Y)
  /-- The union of Alice's leaf sets covers `X`. -/
  coverLeft : (⋃ i : Fin tree.leafCount, (tree.leafOutput i).1) = Set.univ
  /-- The union of Bob's leaf sets covers `Y`. -/
  coverRight : (⋃ i : Fin tree.leafCount, (tree.leafOutput i).2) = Set.univ
  /-- Distinct leaves have disjoint Alice sides. -/
  disjointLeft : ∀ i j : Fin tree.leafCount, i ≠ j →
    Disjoint (tree.leafOutput i).1 (tree.leafOutput j).1
  /-- Distinct leaves have disjoint Bob sides. -/
  disjointRight : ∀ i j : Fin tree.leafCount, i ≠ j →
    Disjoint (tree.leafOutput i).2 (tree.leafOutput j).2

/-- A finite two-party Boolean communication game represented by an `rows × cols` Boolean matrix.
We identify a matrix, its two-argument Boolean function, and its communication game as in Section 2
of `arXiv:2411.19003`. -/
structure BoolGame where
  /-- Number of rows (Alice's inputs). -/
  rows : ℕ
  /-- Number of columns (Bob's inputs). -/
  cols : ℕ
  /-- Entry matrix `Fin rows → Fin cols → Bool`. -/
  val : Fin rows → Fin cols → Bool

namespace BoolGame

/-- Transposition of a Boolean communication game (`Mᵀ`). -/
@[expose] def transpose (g : BoolGame) : BoolGame where
  rows := g.cols
  cols := g.rows
  val := fun i j ↦ g.val j i

@[simp] theorem transpose_rows (g : BoolGame) : g.transpose.rows = g.cols := rfl

@[simp] theorem transpose_cols (g : BoolGame) : g.transpose.cols = g.rows := rfl

@[simp] theorem transpose_val (g : BoolGame) (i : Fin g.cols) (j : Fin g.rows) :
    g.transpose.val i j = g.val j i := rfl

@[simp] theorem transpose_transpose (g : BoolGame) : g.transpose.transpose = g := by
  cases g
  rfl

/-- Deterministic communication complexity of a finite Boolean game in `ℕ∞` (Definition `def:CC`),
given directly by `Cslib.Communication.Protocol.ecomplexityFun`. -/
noncomputable def ecomplexity (g : BoolGame) : ℕ∞ :=
  Protocol.ecomplexityFun g.val

/-- Every finite Boolean game has finite deterministic communication complexity. -/
theorem ecomplexity_ne_top (g : BoolGame) : g.ecomplexity ≠ ⊤ := by
  have h : g.ecomplexity ≤ Nat.clog 2 (Fintype.card (Fin g.rows)) + 1 :=
    Protocol.ecomplexityFun_le_clog_card_succ g.val
  exact ne_top_of_le_ne_top (by simp) h

/-- Natural-number deterministic communication complexity `D(g)` of a finite Boolean game
(Definition `def:CC`). -/
noncomputable def commComplexity (g : BoolGame) : ℕ :=
  g.ecomplexity.toNat

@[simp] theorem coe_commComplexity (g : BoolGame) :
    (g.commComplexity : ℕ∞) = g.ecomplexity :=
  ENat.natCast_toNat (ecomplexity_ne_top g)

/-- Upper-bound characterization of `commComplexity`. -/
theorem commComplexity_le_iff (g : BoolGame) {k : ℕ} :
    g.commComplexity ≤ k ↔ ∃ p : Protocol (Fin g.rows) (Fin g.cols) Bool,
      p.run = g.val ∧ p.depth ≤ k := by
  rw [← ENat.natCast_le_natCast, coe_commComplexity, ecomplexity]
  exact Protocol.ecomplexityFun_le_iff

/-- Lower-bound characterization of `commComplexity`. -/
theorem le_commComplexity_iff (g : BoolGame) {k : ℕ} :
    k ≤ g.commComplexity ↔ ∀ p : Protocol (Fin g.rows) (Fin g.cols) Bool,
      p.run = g.val → k ≤ p.depth := by
  rw [← ENat.natCast_le_natCast, coe_commComplexity, ecomplexity, Protocol.le_ecomplexityFun_iff]
  simp only [ENat.natCast_le_natCast]

/-- Existence of an optimal deterministic protocol attaining `commComplexity g`. -/
theorem exists_optimal_protocol (g : BoolGame) :
    ∃ p : Protocol (Fin g.rows) (Fin g.cols) Bool,
      p.run = g.val ∧ p.depth = g.commComplexity := by
  obtain ⟨p, hp, hd⟩ := (commComplexity_le_iff g).mp le_rfl
  exact ⟨p, hp, le_antisymm hd ((le_commComplexity_iff g).mp le_rfl p hp)⟩

/-- Complexity is invariant under transposition (Proposition 2.5): `D(Mᵀ) = D(M)`. -/
@[simp] theorem ecomplexity_transpose (g : BoolGame) :
    g.transpose.ecomplexity = g.ecomplexity :=
  Protocol.ecomplexityFun_swap g.val

/-- Natural-number complexity is invariant under transposition (Proposition 2.5). -/
@[simp] theorem commComplexity_transpose (g : BoolGame) :
    g.transpose.commComplexity = g.commComplexity := by
  simp [commComplexity]

/-- If a game has `0` rows, its communication complexity is `0`. -/
theorem commComplexity_eq_zero_of_rows_zero {g : BoolGame} (hr : g.rows = 0) :
    g.commComplexity = 0 := by
  refine Nat.eq_zero_of_le_zero ((commComplexity_le_iff g).mpr ?_)
  refine ⟨Protocol.output false, funext fun i ↦ ?_, le_rfl⟩
  exact (hr ▸ i).elim0

/-- If a game has `0` columns, its communication complexity is `0`. -/
theorem commComplexity_eq_zero_of_cols_zero {g : BoolGame} (hc : g.cols = 0) :
    g.commComplexity = 0 := by
  rw [← commComplexity_transpose]
  exact commComplexity_eq_zero_of_rows_zero hc

/-- Subgame relation `g' ⊑ g` (Definition `def:Subgames`): rows and columns of `g'` embed
injectively into those of `g` preserving matrix entries. -/
@[expose] def Subgame (g' g : BoolGame) : Prop :=
  ∃ (σ : Fin g'.rows ↪ Fin g.rows) (τ : Fin g'.cols ↪ Fin g.cols),
    ∀ i j, g'.val i j = g.val (σ i) (τ j)

/-- Reflexivity of the subgame relation. -/
theorem Subgame.refl (g : BoolGame) : g.Subgame g :=
  ⟨Function.Embedding.refl _, Function.Embedding.refl _, fun _ _ ↦ rfl⟩

/-- Transitivity of the subgame relation. -/
theorem Subgame.trans {g₁ g₂ g₃ : BoolGame} (h₁ : g₁.Subgame g₂) (h₂ : g₂.Subgame g₃) :
    g₁.Subgame g₃ := by
  rcases h₁ with ⟨σ₁, τ₁, h1⟩
  rcases h₂ with ⟨σ₂, τ₂, h2⟩
  exact ⟨σ₁.trans σ₂, τ₁.trans τ₂, fun i j ↦ (h1 i j).trans (h2 (σ₁ i) (τ₁ j))⟩

/-- Transposition preserves the subgame relation. -/
theorem Subgame.transpose {g' g : BoolGame} (h : g'.Subgame g) :
    g'.transpose.Subgame g.transpose := by
  rcases h with ⟨σ, τ, hval⟩
  exact ⟨τ, σ, fun i j ↦ hval j i⟩

/-- Subgames have no larger deterministic communication complexity. -/
theorem Subgame.ecomplexity_le {g' g : BoolGame} (h : g'.Subgame g) :
    g'.ecomplexity ≤ g.ecomplexity := by
  rcases h with ⟨σ, τ, hval⟩
  have hfun : g'.val = fun i j ↦ g.val (σ i) (τ j) := funext fun i ↦ funext fun j ↦ hval i j
  rw [ecomplexity, ecomplexity, hfun]
  exact Protocol.ecomplexityFun_comap_le g.val σ τ

/-- Subgames have no larger natural-number communication complexity. -/
theorem Subgame.commComplexity_le {g' g : BoolGame} (h : g'.Subgame g) :
    g'.commComplexity ≤ g.commComplexity := by
  rw [← ENat.natCast_le_natCast, coe_commComplexity, coe_commComplexity]
  exact h.ecomplexity_le

end BoolGame

/-! ### Sets of Games, Set-Subgames, and Direct Sum -/

/-- Deterministic communication complexity `D(Φ) = ⨅ g ∈ Φ, D(g)` of a set of Boolean games in `ℕ∞`
(Definition `def:CC`). -/
noncomputable def setComplexity (Φ : Set BoolGame) : ℕ∞ :=
  ⨅ g ∈ Φ, g.ecomplexity

/-- When `Φ` is nonempty, `setComplexity Φ` is finite. -/
theorem setComplexity_ne_top {Φ : Set BoolGame} (hΦ : Φ.Nonempty) :
    setComplexity Φ ≠ ⊤ := by
  rcases hΦ with ⟨g, hg⟩
  exact ne_top_of_le_ne_top g.ecomplexity_ne_top (biInf_le (fun x : BoolGame ↦ x.ecomplexity) hg)

/-- Natural-number communication complexity of a set of Boolean games (Definition `def:CC`). -/
noncomputable def setCommComplexity (Φ : Set BoolGame) : ℕ :=
  (setComplexity Φ).toNat

/-- Cast identity for `setCommComplexity` on nonempty sets of games. -/
theorem coe_setCommComplexity {Φ : Set BoolGame} (hΦ : Φ.Nonempty) :
    (setCommComplexity Φ : ℕ∞) = setComplexity Φ :=
  ENat.natCast_toNat (setComplexity_ne_top hΦ)

/-- Lower bound characterization of `setCommComplexity` on a nonempty set of games. -/
theorem le_setCommComplexity_iff {Φ : Set BoolGame} (hΦ : Φ.Nonempty) {k : ℕ} :
    k ≤ setCommComplexity Φ ↔ ∀ g ∈ Φ, k ≤ g.commComplexity := by
  rw [← ENat.natCast_le_natCast, coe_setCommComplexity hΦ, setComplexity]
  simp only [le_iInf_iff, ← BoolGame.coe_commComplexity, ENat.natCast_le_natCast]

/-- Any game in `Φ` upper-bounds `setCommComplexity Φ`. -/
theorem setCommComplexity_le {Φ : Set BoolGame} {g : BoolGame} (hg : g ∈ Φ) :
    setCommComplexity Φ ≤ g.commComplexity := by
  rw [← ENat.natCast_le_natCast, coe_setCommComplexity ⟨g, hg⟩, BoolGame.coe_commComplexity,
    setComplexity]
  exact biInf_le (fun x : BoolGame ↦ x.ecomplexity) hg

/-- On a nonempty set `Φ`, some game `g ∈ Φ` attains `setCommComplexity Φ`. -/
theorem exists_mem_commComplexity_eq {Φ : Set BoolGame} (hΦ : Φ.Nonempty) :
    ∃ g ∈ Φ, g.commComplexity = setCommComplexity Φ := by
  have hle : setComplexity Φ ≤ setCommComplexity Φ := by
    rw [coe_setCommComplexity hΦ]
  have hmem : ∃ g ∈ Φ, g.ecomplexity ≤ setCommComplexity Φ := by
    rw [setComplexity] at hle
    have hle' : (⨅ g : Φ, g.1.ecomplexity) ≤ setCommComplexity Φ := by
      simpa only [iInf_subtype'] using hle
    obtain ⟨⟨g, hg⟩, hge⟩ := ENat.iInf_le_natCast_iff.mp hle'
    exact ⟨g, hg, hge⟩
  rcases hmem with ⟨g, hg, hge⟩
  refine ⟨g, hg, le_antisymm ?_ (setCommComplexity_le hg)⟩
  rw [← ENat.natCast_le_natCast, BoolGame.coe_commComplexity]
  exact hge

/-- Set-subgame relation `Φ' ⊑ Φ` (Definition `def:SetSubgames`): every game in `Φ` contains a
subgame in `Φ'`. -/
@[expose] def SetSubgame (Φ' Φ : Set BoolGame) : Prop :=
  ∀ g ∈ Φ, ∃ g' ∈ Φ', g'.Subgame g

/-- Subgames are easier (Proposition `prop:subgames`): if `Φ' ⊑ Φ` then `D(Φ') ≤ D(Φ)`. -/
theorem setComplexity_le_of_setSubgame {Φ' Φ : Set BoolGame} (h : SetSubgame Φ' Φ) :
    setComplexity Φ' ≤ setComplexity Φ := by
  refine le_iInf fun g ↦ le_iInf fun hg ↦ ?_
  obtain ⟨g', hg', hsub⟩ := h g hg
  exact (biInf_le (fun x : BoolGame ↦ x.ecomplexity) hg').trans hsub.ecomplexity_le

/-- Natural-number version of Proposition `prop:subgames` for nonempty `Φ`. -/
theorem setCommComplexity_le_of_setSubgame {Φ' Φ : Set BoolGame} (hΦ : Φ.Nonempty)
    (h : SetSubgame Φ' Φ) :
    setCommComplexity Φ' ≤ setCommComplexity Φ := by
  obtain ⟨g, hg⟩ := hΦ
  obtain ⟨g', hg', _⟩ := h g hg
  rw [← ENat.natCast_le_natCast, coe_setCommComplexity ⟨g', hg'⟩, coe_setCommComplexity ⟨g, hg⟩]
  exact setComplexity_le_of_setSubgame h

/-- The `l`-fold direct sum `f^l : X^l × Y^l → Z^l` of a two-argument function
(Definition `def:directSum`). -/
@[expose] def directSum {X Y Z : Type*} (l : ℕ) (f : X → Y → Z) :
    (Fin l → X) → (Fin l → Y) → (Fin l → Z) :=
  fun x y i ↦ f (x i) (y i)

/-- The `l`-fold direct sum of a finite Boolean game has finite communication complexity. -/
theorem ecomplexityFun_directSum_ne_top {X Y : Type*} [Finite X] [Finite Y]
    (l : ℕ) (f : X → Y → Bool) :
    Protocol.ecomplexityFun (directSum l f) ≠ ⊤ := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hle : Protocol.ecomplexityFun (directSum l f) ≤
      ((Nat.clog 2 (Fintype.card (Fin l → X)) + Nat.clog 2 (Fintype.card (Fin l → Bool)) : ℕ) :
        ℕ∞) := by
    rcases isEmpty_or_nonempty (Fin l → X) with hX | hX
    · refine Protocol.ecomplexityFun_le_iff.mpr ⟨Protocol.output (fun _ ↦ false), ?_, Nat.zero_le _⟩
      funext x
      exact (IsEmpty.false x).elim
    · obtain ⟨pA, hpA_d, hpA_r⟩ :=
        Protocol.exists_run_eq_left (Y := Fin l → Y) (id : (Fin l → X) → _)
      have hB : ∀ x : Fin l → X, ∃ q : Protocol (Fin l → X) (Fin l → Y) (Fin l → Bool),
          q.depth ≤ Nat.clog 2 (Fintype.card (Fin l → Bool)) ∧
          ∀ x' y, q.run x' y = directSum l f x y := fun x ↦
        Protocol.exists_run_eq_right (X := Fin l → X) (fun y ↦ directSum l f x y)
      choose q hq_d hq_r using hB
      refine Protocol.ecomplexityFun_le_iff.mpr ⟨pA.bind q, ?_, ?_⟩
      · funext x y
        simp only [Protocol.run_bind, hpA_r, id, hq_r]
      · exact (Protocol.depth_bind_le hq_d).trans (Nat.add_le_add_right hpA_d _)
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- Natural-number communication complexity of a function on finite types with finite nonempty
codomain. -/
@[expose] noncomputable def funCommComplexity {X Y Z : Type*} (f : X → Y → Z) : ℕ :=
  (Protocol.ecomplexityFun f).toNat

/-- Cast identity for `funCommComplexity` on finite direct sums. -/
theorem coe_funCommComplexity_directSum {X Y : Type*} [Finite X] [Finite Y]
    (l : ℕ) (f : X → Y → Bool) :
    (funCommComplexity (directSum l f) : ℕ∞) = Protocol.ecomplexityFun (directSum l f) :=
  ENat.natCast_toNat (ecomplexityFun_directSum_ne_top l f)

/-- Cast identity for `funCommComplexity` on finite Boolean functions. -/
theorem coe_funCommComplexity_bool {X Y : Type*} [Finite X]
    (f : X → Y → Bool) :
    (funCommComplexity f : ℕ∞) = Protocol.ecomplexityFun f := by
  let _ := Fintype.ofFinite X
  have h : Protocol.ecomplexityFun f ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (Protocol.ecomplexityFun_le_clog_card_succ f)
  exact ENat.natCast_toNat h

/-- Coordinate evaluation of `directSum l f`. -/
theorem directSum_apply {X Y Z : Type*} (l : ℕ) (f : X → Y → Z)
    (x : Fin l → X) (y : Fin l → Y) (i : Fin l) :
    directSum l f x y i = f (x i) (y i) := rfl

/-- The Direct Sum Conjecture in deterministic communication complexity (Conjecture 2.6,
following Ambainis–Buhrman–Gasarch–Kalyanasundaram–Torenvliet 2000): for every family
`f_n : {0,1}^n × {0,1}^n → {0,1}`, there exist `N, L, C : ℕ` such that for all `n ≥ N` and
`l ≥ L`, `D(f_n^l) ≥ l (D(f_n) - C)` (stated over `ℝ` to avoid truncated natural subtraction). -/
@[expose] def DirectSumConjecture : Prop :=
  ∀ f : ∀ n : ℕ, BitString n → BitString n → Bool,
    ∃ N L C : ℕ, ∀ n ≥ N, ∀ l ≥ L,
      ((funCommComplexity (directSum l (f n)) : ℝ)) ≥
        (l : ℝ) * ((funCommComplexity (f n) : ℝ) - (C : ℝ))

/-! ### Interlacing Operations -/

/-- Binary interlacing operation `f ∘ g` on functions (Definition `def:OverBinary`). -/
@[expose] def binaryInterlace {X₁ Y₁ X₂ Y₂ : Type*}
    (f : X₁ → Y₁ → Bool) (g : X₂ → Y₂ → Bool) :
    (X₁ ⊕ X₂) → (Y₁ × Y₂) → Bool
  | Sum.inl x₁, (y₁, _) => f x₁ y₁
  | Sum.inr x₂, (_, y₂) => g x₂ y₂

/-- `k`-fold functional interlacing operation `f⟨k⟩` (Definition `def:funcOverOp`). -/
@[expose] def funcInterlace {X Y : Type*} (f : X → Y → Bool) (k : ℕ) :
    (Fin k × X) → (Fin k → Y) → Bool :=
  fun x y ↦ f x.2 (y x.1)

/-- Pointwise evaluation of `funcInterlace f k`. -/
theorem funcInterlace_apply {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k × X) (y : Fin k → Y) :
    funcInterlace f k x y = f x.2 (y x.1) := rfl

/-- Matrix interlacing operation `A⟨p⟩` on a finite Boolean game (Definition `def:overOperation`).
For `A` an `m × n` matrix and `p : ℕ`, `A.interlace p` is the `(m * p) × (n ^ p)` matrix with
entry `(i, j) ↦ A(i % m, (j / n ^ (i / m)) % n)`. -/
@[expose] def BoolGame.interlace (A : BoolGame) (p : ℕ) : BoolGame where
  rows := A.rows * p
  cols := A.cols ^ p
  val := fun i j ↦
    if hm : 0 < A.rows then
      if hn : 0 < A.cols then
        A.val ⟨i.val % A.rows, Nat.mod_lt _ hm⟩
          ⟨(j.val / A.cols ^ (i.val / A.rows)) % A.cols, Nat.mod_lt _ hn⟩
      else false
    else false

@[simp] theorem BoolGame.interlace_rows (A : BoolGame) (p : ℕ) :
    (A.interlace p).rows = A.rows * p := rfl

@[simp] theorem BoolGame.interlace_cols (A : BoolGame) (p : ℕ) :
    (A.interlace p).cols = A.cols ^ p := rfl

/-- Explicit entry formula for `A.interlace p` when `0 < A.rows` and `0 < A.cols`. -/
theorem BoolGame.interlace_val {A : BoolGame} (hm : 0 < A.rows) (hn : 0 < A.cols)
    (p : ℕ) (i : Fin (A.rows * p)) (j : Fin (A.cols ^ p)) :
    (A.interlace p).val i j =
      A.val ⟨i.val % A.rows, Nat.mod_lt _ hm⟩
        ⟨(j.val / A.cols ^ (i.val / A.rows)) % A.cols, Nat.mod_lt _ hn⟩ := by
  simp [BoolGame.interlace, hm, hn]

/-- Interlacing once returns the original game (`A⟨1⟩ = A` up to canonical index casts). -/
theorem BoolGame.interlace_one_equiv (A : BoolGame) :
    (A.interlace 1).Subgame A ∧ A.Subgame (A.interlace 1) := by
  have hr : A.rows * 1 = A.rows := Nat.mul_one _
  have hc : A.cols ^ 1 = A.cols := pow_one _
  refine ⟨⟨(finCongr hr).toEmbedding, (finCongr hc).toEmbedding, fun i j ↦ ?_⟩,
    ⟨(finCongr hr.symm).toEmbedding, (finCongr hc.symm).toEmbedding, fun i j ↦ ?_⟩⟩
  · have hm : 0 < A.rows := Nat.pos_of_ne_zero fun h ↦ by
      have hi := i.isLt; simp [BoolGame.interlace_rows, h] at hi
    have hn : 0 < A.cols := Nat.pos_of_ne_zero fun h ↦ by
      have hj := j.isLt; simp [BoolGame.interlace_cols, h] at hj
    have hval := BoolGame.interlace_val hm hn 1 i j
    have hi : i.val < A.rows := hr ▸ i.isLt
    have hj : j.val < A.cols := hc ▸ j.isLt
    have hdiv : i.val / A.rows = 0 := Nat.div_eq_of_lt hi
    rw [hval]
    congr 1
    · ext; simp [Nat.mod_eq_of_lt hi]; rfl
    · ext; simp [hdiv, Nat.mod_eq_of_lt hj]; rfl
  · have hm : 0 < A.rows := Nat.pos_of_ne_zero fun h ↦ by
      have := i.isLt; omega
    have hn : 0 < A.cols := Nat.pos_of_ne_zero fun h ↦ by
      have := j.isLt; omega
    have hval := BoolGame.interlace_val hm hn 1 ((finCongr hr.symm) i) ((finCongr hc.symm) j)
    have hdiv : i.val / A.rows = 0 := Nat.div_eq_of_lt i.isLt
    symm
    change (A.interlace 1).val ((finCongr hr.symm) i) ((finCongr hc.symm) j) = A.val i j
    rw [hval]
    congr 1
    · ext; simp [Nat.mod_eq_of_lt i.isLt]
    · ext; simp [hdiv, Nat.mod_eq_of_lt j.isLt]

/-- Base-`n` decomposition of a column index `j < n ^ p` into `p` digits in `Fin n`,
and its inverse sum `∑ γ, d γ * n ^ γ` (Definition 3.13). -/
def baseNDigit (n p : ℕ) (c : Fin (n ^ p)) (γ : Fin p) : Fin n :=
  ⟨(c.val / n ^ γ.val) % n,
    Nat.mod_lt _ (Nat.pos_of_ne_zero fun hn ↦ by
      have hc := c.isLt
      have hp : p ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_ne_zero fun h ↦ by
        exact (h ▸ γ).elim0)
      have hnp : n ^ p = 0 := by rw [hn, zero_pow hp]
      omega)⟩

/-- Reconstruct a natural number in `[0, n^p)` from its base-`n` digits `d : Fin p → Fin n`. -/
def baseNVal (n : ℕ) : ∀ {p : ℕ}, (Fin p → Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, d => (d 0).val + n * baseNVal n (fun i ↦ d i.succ)

theorem baseNVal_lt (n : ℕ) : ∀ {p : ℕ} (d : Fin p → Fin n), baseNVal n d < n ^ p
  | 0, _ => by simp [baseNVal]
  | p + 1, d => by
    simp only [baseNVal, pow_succ']
    have h0 : (d 0).val < n := (d 0).isLt
    have ih : baseNVal n (fun i ↦ d i.succ) < n ^ p := baseNVal_lt n _
    have h1 : baseNVal n (fun i ↦ d i.succ) + 1 ≤ n ^ p := ih
    calc (d 0).val + n * baseNVal n (fun i ↦ d i.succ)
        < n + n * baseNVal n (fun i ↦ d i.succ) := Nat.add_lt_add_right h0 _
      _ = n * (baseNVal n (fun i ↦ d i.succ) + 1) := by ring
      _ ≤ n * n ^ p := Nat.mul_le_mul_left n h1

/-- Equivalence `Fin (n ^ p) ≃ (Fin p → Fin n)` given by base-`n` digit decomposition. -/
def baseNEquiv (n p : ℕ) : Fin (n ^ p) ≃ (Fin p → Fin n) where
  toFun := baseNDigit n p
  invFun d := ⟨baseNVal n d, baseNVal_lt n d⟩
  left_inv := by
    intro c
    ext
    dsimp only
    induction p with
    | zero =>
      have hc := c.isLt
      simp only [pow_zero] at hc
      simp only [baseNVal]
      omega
    | succ p ih =>
      simp only [baseNVal]
      have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
        have hc := c.isLt
        have hnp : n ^ (p + 1) = 0 := by rw [h, zero_pow (Nat.succ_ne_zero p)]
        omega
      have hc_div : c.val / n < n ^ p := by
        rw [Nat.div_lt_iff_lt_mul hn, mul_comm]
        simpa [pow_succ'] using c.isLt
      have hrec := ih ⟨c.val / n, hc_div⟩
      have hdigit : (fun i : Fin p ↦ baseNDigit n (p + 1) c i.succ) =
          baseNDigit n p ⟨c.val / n, hc_div⟩ := by
        funext i
        ext
        simp only [baseNDigit, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [hdigit, hrec]
      simp only [baseNDigit, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.mod_add_div]
  right_inv := by
    intro d
    funext γ
    ext
    induction p with
    | zero => exact γ.elim0
    | succ p ih =>
      have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
        have h0 := (d 0).isLt
        omega
      refine Fin.cases ?_ (fun i ↦ ?_) γ
      · simp only [baseNDigit, baseNVal, Fin.val_zero, pow_zero, Nat.div_one]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0).isLt]
      · simp only [baseNDigit, baseNVal, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (d 0).isLt, zero_add]
        exact ih (fun j ↦ d j.succ) i

@[simp] theorem baseNEquiv_apply (n p : ℕ) (c : Fin (n ^ p)) (γ : Fin p) :
    baseNEquiv n p c γ = baseNDigit n p c γ := by
  rfl

/-- Row index equivalence `Fin (m * p) ≃ Fin p × Fin m` via division and remainder by `m`. -/
def rowBlockEquiv (m p : ℕ) : Fin (m * p) ≃ Fin p × Fin m where
  toFun i :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      have := i.isLt; simp [h] at this
    (⟨i.val / m, (Nat.div_lt_iff_lt_mul hm).mpr (mul_comm m p ▸ i.isLt)⟩,
     ⟨i.val % m, Nat.mod_lt _ hm⟩)
  invFun x :=
    ⟨m * x.1.val + x.2.val, by
      have h1 : x.1.val + 1 ≤ p := x.1.isLt
      calc m * x.1.val + x.2.val
          < m * x.1.val + m := Nat.add_lt_add_left x.2.isLt _
        _ = m * (x.1.val + 1) := by ring
        _ ≤ m * p := Nat.mul_le_mul_left m h1⟩
  left_inv i := by
    ext
    dsimp
    exact Nat.div_add_mod i.val m
  right_inv x := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      have := x.2.isLt; omega
    ext
    · dsimp
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt x.2.isLt, add_zero]
    · dsimp
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt x.2.isLt]

@[simp] theorem rowBlockEquiv_apply_fst_val (m p : ℕ) (i : Fin (m * p)) :
    (rowBlockEquiv m p i).1.val = i.val / m := by
  rfl

@[simp] theorem rowBlockEquiv_apply_snd_val (m p : ℕ) (i : Fin (m * p)) :
    (rowBlockEquiv m p i).2.val = i.val % m := by
  rfl

@[simp] theorem rowBlockEquiv_symm_apply_val (m p : ℕ) (x : Fin p × Fin m) :
    ((rowBlockEquiv m p).symm x).val = m * x.1.val + x.2.val := by
  rfl

/-- The matrix interlacing `A.interlace p` agrees with the functional interlacing
`funcInterlace A.val p` under `rowBlockEquiv` and `baseNEquiv`. -/
theorem BoolGame.interlace_eq_funcInterlace (A : BoolGame) (p : ℕ)
    (i : Fin (A.rows * p)) (j : Fin (A.cols ^ p)) :
    (A.interlace p).val i j =
      funcInterlace A.val p (rowBlockEquiv A.rows p i) (baseNEquiv A.cols p j) := by
  have hm : 0 < A.rows := Nat.pos_of_ne_zero fun h ↦ by
    have := i.isLt; simp [h] at this
  have hn : 0 < A.cols := Nat.pos_of_ne_zero fun h ↦ by
    rcases p with _ | p
    · have := i.isLt; simp at this
    · have := j.isLt; simp [h] at this
  rw [BoolGame.interlace_val hm hn]
  rfl

/-- Matrix interlacing and functional interlacing have identical communication complexity. -/
theorem BoolGame.ecomplexity_interlace_eq_funcInterlace (A : BoolGame) (p : ℕ) :
    (A.interlace p).ecomplexity = Protocol.ecomplexityFun (funcInterlace A.val p) := by
  refine le_antisymm ?_ ?_
  · have hfun : (A.interlace p).val = fun i j ↦
        funcInterlace A.val p (rowBlockEquiv A.rows p i) (baseNEquiv A.cols p j) :=
      funext fun i ↦ funext fun j ↦ A.interlace_eq_funcInterlace p i j
    rw [BoolGame.ecomplexity, hfun]
    exact Protocol.ecomplexityFun_comap_le _ _ _
  · have hfun : funcInterlace A.val p = fun x y ↦
        (A.interlace p).val ((rowBlockEquiv A.rows p).symm x) ((baseNEquiv A.cols p).symm y) := by
      funext x y
      rw [A.interlace_eq_funcInterlace, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [hfun]
    exact Protocol.ecomplexityFun_comap_le _ _ _

/-! ### Alternating Communicating Games -/

/-- Base game `φ₀ = [1 0]` of size `1 × 2` (Definition `definition:AlternatingGame`). -/
@[expose] def phiZero : BoolGame where
  rows := 1
  cols := 2
  val := fun _ j ↦ j.val == 0

/-- Row count of `φ₀`. -/
theorem phiZero_rows : phiZero.rows = 1 := rfl

/-- Column count of `φ₀`. -/
theorem phiZero_cols : phiZero.cols = 2 := rfl

/-- Entry formula of `φ₀`. -/
theorem phiZero_val (i : Fin phiZero.rows) (j : Fin phiZero.cols) :
    phiZero.val i j = (j.val == 0) := rfl

/-- Alternating communicating game family `φ_i` parameterized by `B`
(Definition `definition:AlternatingGame`): `φ₀ = [1 0]` and `φ_{i+1} = (φ_i⟨B⟩)ᵀ`. -/
@[expose] def altGame (B : ℕ) : ℕ → BoolGame
  | 0 => phiZero
  | i + 1 => ((altGame B i).interlace B).transpose

@[simp] theorem altGame_zero (B : ℕ) : altGame B 0 = phiZero := rfl

@[simp] theorem altGame_succ (B i : ℕ) :
    altGame B (i + 1) = ((altGame B i).interlace B).transpose := rfl

@[simp] theorem altGame_succ_rows (B i : ℕ) :
    (altGame B (i + 1)).rows = (altGame B i).cols ^ B := rfl

@[simp] theorem altGame_succ_cols (B i : ℕ) :
    (altGame B (i + 1)).cols = (altGame B i).rows * B := rfl

/-- For `1 ≤ B`, every alternating game `altGame B i` has positive dimensions. -/
theorem altGame_dims_pos {B : ℕ} (hB : 1 ≤ B) (i : ℕ) :
    0 < (altGame B i).rows ∧ 0 < (altGame B i).cols := by
  induction i with
  | zero => simp [altGame, phiZero]
  | succ i ih =>
    simp only [altGame_succ_rows, altGame_succ_cols]
    exact ⟨pow_pos ih.2 B, Nat.mul_pos ih.1 (by omega)⟩

/-- Monotonicity of `altGame B i` dimensions when `2 ≤ B`. -/
theorem altGame_dims_mono_step {B : ℕ} (hB : 2 ≤ B) (i : ℕ) :
    (altGame B i).rows ≤ (altGame B (i + 1)).rows ∧
    (altGame B i).cols ≤ (altGame B (i + 1)).cols := by
  induction i with
  | zero =>
    simp only [altGame_zero, altGame_succ_rows, altGame_succ_cols, phiZero]
    exact ⟨Nat.one_le_pow B 2 (by omega), by omega⟩
  | succ i ih =>
    simp only [altGame_succ_rows, altGame_succ_cols]
    constructor
    · exact Nat.pow_le_pow_left ih.2 B
    · exact Nat.mul_le_mul_right B ih.1

/-- Monotonicity of `altGame B` dimensions in `i` when `2 ≤ B`. -/
theorem altGame_dims_mono {B : ℕ} (hB : 2 ≤ B) {i j : ℕ} (hij : i ≤ j) :
    (altGame B i).rows ≤ (altGame B j).rows ∧ (altGame B i).cols ≤ (altGame B j).cols := by
  induction hij with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step m _ ih =>
    have hstep := altGame_dims_mono_step hB m
    exact ⟨ih.1.trans hstep.1, ih.2.trans hstep.2⟩

/-- Row and column counts of `altGame B i` grow without bound when `2 ≤ B`. -/
theorem altGame_dims_unbounded {B : ℕ} (hB : 2 ≤ B) (M : ℕ) :
    ∃ i : ℕ, M < (altGame B i).rows ∧ M < (altGame B i).cols := by
  have hgrow : ∀ i, i < (altGame B (2 * i + 2)).rows ∧ i < (altGame B (2 * i + 2)).cols := by
    intro i
    induction i with
    | zero => exact altGame_dims_pos (by omega : 1 ≤ B) 2
    | succ i ih =>
      have hidx : 2 * (i + 1) + 2 = 2 * i + 4 := by omega
      rw [hidx]
      have hpos := altGame_dims_pos (by omega : 1 ≤ B) (2 * i + 2)
      have hr : (altGame B (2 * i + 2)).rows < (altGame B (2 * i + 4)).rows := by
        simp only [altGame_succ_rows, altGame_succ_cols]
        have h1 : (altGame B (2 * i + 2)).rows < (altGame B (2 * i + 2)).rows * B := by
          have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) hpos.1
          simpa using this
        have h2 : (altGame B (2 * i + 2)).rows * B ≤
            ((altGame B (2 * i + 2)).rows * B) ^ B :=
          Nat.le_self_pow (by omega) _
        exact lt_of_lt_of_le h1 h2
      have hc : (altGame B (2 * i + 2)).cols < (altGame B (2 * i + 4)).cols := by
        simp only [altGame_succ_rows, altGame_succ_cols]
        have h1 : (altGame B (2 * i + 2)).cols ≤ (altGame B (2 * i + 2)).cols ^ B :=
          Nat.le_self_pow (by omega) _
        have h2 : (altGame B (2 * i + 2)).cols ^ B <
            (altGame B (2 * i + 2)).cols ^ B * B := by
          have := Nat.mul_lt_mul_of_pos_left (by omega : 1 < B) (pow_pos hpos.2 B)
          simpa using this
        exact lt_of_le_of_lt h1 h2
      exact ⟨by omega, by omega⟩
  exact ⟨2 * M + 2, hgrow M⟩

/-- Closed-form dimension identities for `altGame B` (Section 5.2):
for `B ≥ 2`, `(r_{2i}, c_{2i})` and `(r_{2i+1}, c_{2i+1})` satisfy the exact geometric-series
exponents. -/
theorem altGame_dims_closed_form {B : ℕ} (hB : 2 ≤ B) (i : ℕ) :
    (altGame B (2 * i)).rows = B ^ ((B ^ (i + 1) - B) / (B - 1)) ∧
    (altGame B (2 * i)).cols = 2 ^ (B ^ i) * B ^ ((B ^ i - 1) / (B - 1)) ∧
    (altGame B (2 * i + 1)).rows = 2 ^ (B ^ (i + 1)) * B ^ ((B ^ (i + 1) - B) / (B - 1)) ∧
    (altGame B (2 * i + 1)).cols = B ^ ((B ^ (i + 1) - 1) / (B - 1)) := by
  have hBm1 : 0 < B - 1 := by omega
  have hdiv : ∀ n : ℕ, (B - 1) ∣ (B ^ n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow : 1 ≤ B ^ n := Nat.one_le_pow n B (by omega)
      have hsplit : B ^ (n + 1) - 1 = (B ^ n - 1) * B + (B - 1) := by
        rw [Nat.sub_mul, one_mul, pow_succ]
        have : B ≤ B ^ n * B := Nat.le_mul_of_pos_left B hpow
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left ih B) (dvd_refl _)
  have hgeom1 : ∀ n : ℕ, (B ^ n - 1) / (B - 1) * B = (B ^ (n + 1) - B) / (B - 1) := by
    intro n
    have hmul : (B ^ n - 1) * B = B ^ (n + 1) - B := by
      rw [Nat.sub_mul, one_mul, pow_succ]
    rw [← hmul, Nat.div_mul_right_comm (hdiv n)]
  have hgeom2 : ∀ n : ℕ, (B ^ (n + 1) - B) / (B - 1) + 1 = (B ^ (n + 1) - 1) / (B - 1) := by
    intro n
    have h1 : B ≤ B ^ (n + 1) := by
      calc B = B ^ 1 := (pow_one B).symm
        _ ≤ B ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le n))
    have hadd : (B ^ (n + 1) - B) + (B - 1) = B ^ (n + 1) - 1 := by omega
    rw [← hadd, Nat.add_div_right _ hBm1]
  induction i with
  | zero =>
    have h3 : (B - 1) / (B - 1) = 1 := Nat.div_self hBm1
    simp [altGame, phiZero, BoolGame.interlace, BoolGame.transpose, h3]
  | succ i ih =>
    rcases ih with ⟨hr2, hc2, hr21, hc21⟩
    have hstep_r2 : (altGame B (2 * (i + 1))).rows = B ^ ((B ^ (i + 2) - B) / (B - 1)) := by
      have : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [this, altGame_succ_rows, hc21, ← pow_mul, hgeom1 (i + 1)]
    have hstep_c2 : (altGame B (2 * (i + 1))).cols =
        2 ^ (B ^ (i + 1)) * B ^ ((B ^ (i + 1) - 1) / (B - 1)) := by
      have : 2 * (i + 1) = (2 * i + 1) + 1 := by omega
      rw [this, altGame_succ_cols, hr21, mul_assoc, ← pow_succ, hgeom2 i]
    have hstep_r21 : (altGame B (2 * (i + 1) + 1)).rows =
        2 ^ (B ^ (i + 2)) * B ^ ((B ^ (i + 2) - B) / (B - 1)) := by
      rw [altGame_succ_rows, hstep_c2, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, hgeom1 (i + 1)]
    have hstep_c21 : (altGame B (2 * (i + 1) + 1)).cols =
        B ^ ((B ^ (i + 2) - 1) / (B - 1)) := by
      rw [altGame_succ_cols, hstep_r2, ← pow_succ, hgeom2 (i + 1)]
    exact ⟨hstep_r2, hstep_c2, hstep_r21, hstep_c21⟩

/-! ### Barrier for Standard Lower-Bound Methods (Proposition 3.10) -/

/-- Matrix rank of the communication matrix over `ℝ` grows by at most a factor of `l` under
`l`-fold functional interlacing. -/
theorem rank_communicationMatrix_funcInterlace_le {X Y : Type*} [Fintype Y]
    (f : X → Y → Bool) (l : ℕ) :
    (communicationMatrix ℝ (funcInterlace f l)).rank ≤ l * (communicationMatrix ℝ f).rank := by
  classical
  set M := communicationMatrix ℝ f
  obtain ⟨C, D, hCD⟩ := Matrix.exists_eq_mul_rank M
  let C' : Matrix (Fin l × X) (Fin l × Fin M.rank) ℝ :=
    Matrix.of fun ax ar ↦ if ax.1 = ar.1 then C ax.2 ar.2 else 0
  let D' : Matrix (Fin l × Fin M.rank) (Fin l → Y) ℝ :=
    Matrix.of fun ar y ↦ D ar.2 (y ar.1)
  have hmul : communicationMatrix ℝ (funcInterlace f l) = C' * D' := by
    ext ax y
    simp only [communicationMatrix_apply, funcInterlace, Matrix.mul_apply, C', D',
      Matrix.of_apply, Fintype.sum_prod_type]
    have hsum : ∑ a' : Fin l, ∑ r : Fin M.rank, (if ax.1 = a' then C ax.2 r else 0) * D r (y a') =
        ∑ r : Fin M.rank, C ax.2 r * D r (y ax.1) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp
    rw [hsum]
    have hCD_ij : M ax.2 (y ax.1) = (C * D) ax.2 (y ax.1) := congrFun (congrFun hCD ax.2) (y ax.1)
    simp only [M, communicationMatrix_apply, Matrix.mul_apply] at hCD_ij
    exact hCD_ij
  rw [hmul]
  calc (C' * D').rank ≤ C'.rank := Matrix.rank_mul_le_left C' D'
    _ ≤ Fintype.card (Fin l × Fin M.rank) := Matrix.rank_le_card_width C'
    _ = l * M.rank := by simp

/-- Matrix rank of the communication matrix over `ℝ` grows by at most a factor of `l` under
matrix interlacing `A.interlace l`. -/
theorem BoolGame.rank_interlace_le (A : BoolGame) (l : ℕ) :
    (communicationMatrix ℝ (A.interlace l).val).rank ≤ l * (communicationMatrix ℝ A.val).rank := by
  change (communicationMatrix ℝ (fun (i : Fin (A.rows * l)) (j : Fin (A.cols ^ l)) ↦
    (A.interlace l).val i j)).rank ≤ _
  have heq : communicationMatrix ℝ (fun (i : Fin (A.rows * l)) (j : Fin (A.cols ^ l)) ↦
        (A.interlace l).val i j) =
      Matrix.reindex (rowBlockEquiv A.rows l).symm (baseNEquiv A.cols l).symm
        (communicationMatrix ℝ (funcInterlace A.val l)) := by
    ext i j
    simp only [communicationMatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]
    rw [BoolGame.interlace_eq_funcInterlace]
  rw [heq, Matrix.rank_reindex]
  exact rank_communicationMatrix_funcInterlace_le A.val l

/-- Matrix rank is preserved by game transposition. -/
theorem BoolGame.rank_transpose (A : BoolGame) :
    (communicationMatrix ℝ A.transpose.val).rank = (communicationMatrix ℝ A.val).rank := by
  change (communicationMatrix ℝ (fun (i : Fin A.cols) (j : Fin A.rows) ↦ A.val j i)).rank = _
  have h : communicationMatrix ℝ (fun (i : Fin A.cols) (j : Fin A.rows) ↦ A.val j i) =
      Matrix.transpose (communicationMatrix ℝ A.val) := by
    ext i j
    rfl
  rw [h, Matrix.rank_transpose]

/-- Monochromatic rectangle tiling number grows by at most a factor of `l` under functional
interlacing. -/
theorem tilingNumber_funcInterlace_le {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (l : ℕ) :
    tilingNumber (funcInterlace f l) ≤ (l : ℕ∞) * tilingNumber f := by
  classical
  obtain ⟨p, hp_run, hp_min⟩ := exists_minimal_tiling f
  rw [← hp_min]
  let e : Fin (l * p.size) ≃ Fin l × Fin p.size := finProdFinEquiv.symm
  let q : RectanglePartition (Fin l × X) (Fin l → Y) Bool :=
    { size := l * p.size
      alice := fun k ↦ {ax | ax.1 = (e k).1 ∧ ax.2 ∈ p.alice (e k).2}
      bob := fun k ↦ {y | y (e k).1 ∈ p.bob (e k).2}
      output := fun k ↦ p.output (e k).2
      partition := fun ax y ↦ by
        obtain ⟨j, ⟨hjx, hjy⟩, hjuniq⟩ := p.partition ax.2 (y ax.1)
        refine ⟨e.symm (ax.1, j), ?_, ?_⟩
        · simp [hjx, hjy]
        · intro k ⟨⟨hk1, hk2⟩, hky⟩
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact Prod.ext hk1.symm (hjuniq (e k).2 ⟨hk2, hk1 ▸ hky⟩) }
  have hq_run : q.run = funcInterlace f l := by
    funext ax y
    let j := p.part ax.2 (y ax.1)
    have hmem := p.part_mem ax.2 (y ax.1)
    have hqA : ax ∈ q.alice (e.symm (ax.1, j)) := by
      change ax.1 = (e (e.symm (ax.1, j))).1 ∧ ax.2 ∈ p.alice (e (e.symm (ax.1, j))).2
      rw [Equiv.apply_symm_apply]
      exact ⟨rfl, hmem.1⟩
    have hqB : y ∈ q.bob (e.symm (ax.1, j)) := by
      change y (e (e.symm (ax.1, j))).1 ∈ p.bob (e (e.symm (ax.1, j))).2
      rw [Equiv.apply_symm_apply]
      exact hmem.2
    have h := q.run_eq_output hqA hqB
    rw [h]
    change p.output (e (e.symm (ax.1, j))).2 = f ax.2 (y ax.1)
    rw [Equiv.apply_symm_apply, ← hp_run]
    exact (p.run_eq_output_part ax.2 (y ax.1)).symm
  have hle : tilingNumber (funcInterlace f l) ≤ ((l * p.size : ℕ) : ℕ∞) :=
    q.tilingNumber_le hq_run
  simpa only [Nat.cast_mul] using hle

/-- Monochromatic rectangle tiling number does not increase under input maps. -/
private theorem tilingNumber_comap_le {X Y X' Y' Z : Type*} (f : X → Y → Z)
    (eX : X' → X) (eY : Y' → Y) :
    tilingNumber (fun x y ↦ f (eX x) (eY y)) ≤ tilingNumber f := by
  refine le_tilingNumber_iff.mpr fun p hp ↦ ?_
  let q : RectanglePartition X' Y' Z :=
    { size := p.size
      alice := fun i ↦ eX ⁻¹' p.alice i
      bob := fun i ↦ eY ⁻¹' p.bob i
      output := p.output
      partition := fun a b ↦ p.partition (eX a) (eY b) }
  have hq : q.run = fun a b ↦ f (eX a) (eY b) := by
    funext a b
    have hmem := p.part_mem (eX a) (eY b)
    have h := q.run_eq_output (i := p.part (eX a) (eY b)) hmem.1 hmem.2
    rw [h, ← hp]
    exact (p.run_eq_output_part (eX a) (eY b)).symm
  exact q.tilingNumber_le hq

/-- Monochromatic rectangle tiling number grows by at most a factor of `l` under `A.interlace l`. -/
theorem BoolGame.tilingNumber_interlace_le (A : BoolGame) (l : ℕ) :
    tilingNumber (A.interlace l).val ≤ (l : ℕ∞) * tilingNumber A.val := by
  have h1 : tilingNumber (A.interlace l).val ≤ tilingNumber (funcInterlace A.val l) := by
    have hfun : (A.interlace l).val = fun (i : Fin (A.rows * l)) (j : Fin (A.cols ^ l)) ↦
        funcInterlace A.val l (rowBlockEquiv A.rows l i) (baseNEquiv A.cols l j) :=
      funext fun i ↦ funext fun j ↦ A.interlace_eq_funcInterlace l i j
    change tilingNumber (fun (i : Fin (A.rows * l)) (j : Fin (A.cols ^ l)) ↦
      (A.interlace l).val i j) ≤ _
    rw [hfun]
    exact tilingNumber_comap_le (funcInterlace A.val l) (rowBlockEquiv A.rows l)
      (baseNEquiv A.cols l)
  exact h1.trans (tilingNumber_funcInterlace_le A.val l)

/-- Monochromatic rectangle tiling number does not increase under transposition. -/
private theorem BoolGame.tilingNumber_transpose_le (g : BoolGame) :
    tilingNumber g.transpose.val ≤ tilingNumber g.val := by
  refine le_tilingNumber_iff.mpr fun p hp ↦ ?_
  let q : RectanglePartition (Fin g.cols) (Fin g.rows) Bool :=
    { size := p.size
      alice := p.bob
      bob := p.alice
      output := p.output
      partition := fun y x ↦ by
        obtain ⟨i, ⟨hx, hy⟩, huniq⟩ := p.partition x y
        exact ⟨i, ⟨hy, hx⟩, fun j ⟨hj1, hj2⟩ ↦ huniq j ⟨hj2, hj1⟩⟩ }
  have hq : q.run = g.transpose.val := by
    funext y x
    have hmem := p.part_mem x y
    have h := q.run_eq_output (i := p.part x y) hmem.2 hmem.1
    rw [h]
    change p.output (p.part x y) = g.val x y
    rw [← hp]
    exact (p.run_eq_output_part x y).symm
  exact q.tilingNumber_le hq

/-- Monochromatic rectangle tiling number is invariant under transposition. -/
theorem BoolGame.tilingNumber_transpose (A : BoolGame) :
    tilingNumber A.transpose.val = tilingNumber A.val := by
  have h2 := BoolGame.tilingNumber_transpose_le A.transpose
  rw [BoolGame.transpose_transpose] at h2
  exact le_antisymm (BoolGame.tilingNumber_transpose_le A) h2

/-- Rank upper bound for the alternating game family: `rank(φ_i) ≤ B ^ i`. -/
theorem rank_altGame_le (B i : ℕ) :
    (communicationMatrix ℝ (altGame B i).val).rank ≤ B ^ i := by
  induction i with
  | zero =>
    have h := Matrix.rank_le_card_height (communicationMatrix ℝ phiZero.val)
    rw [Fintype.card_fin] at h
    exact h
  | succ i ih =>
    rw [altGame_succ, BoolGame.rank_transpose, pow_succ']
    exact (BoolGame.rank_interlace_le _ B).trans (Nat.mul_le_mul_left B ih)

/-- Monochromatic rectangle tiling number upper bound for `altGame B i`:
`tilingNumber(φ_i) ≤ 2 * B ^ i`. -/
theorem tilingNumber_altGame_le (B i : ℕ) :
    tilingNumber (altGame B i).val ≤ ((2 * B ^ i : ℕ) : ℕ∞) := by
  induction i with
  | zero =>
    have h0 : tilingNumber phiZero.val ≤ ((2 : ℕ) : ℕ∞) := by
      have h := (RectanglePartition.singletons phiZero.val).tilingNumber_le
        (RectanglePartition.run_singletons phiZero.val)
      have hcard : Fintype.card (Fin phiZero.rows × Fin phiZero.cols) = 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        rfl
      simpa [RectanglePartition.singletons, hcard] using h
    simpa [altGame] using h0
  | succ i ih =>
    rw [altGame_succ, BoolGame.tilingNumber_transpose]
    refine (BoolGame.tilingNumber_interlace_le _ B).trans ?_
    calc (B : ℕ∞) * tilingNumber (altGame B i).val
        ≤ (B : ℕ∞) * ((2 * B ^ i : ℕ) : ℕ∞) := mul_le_mul_right ih (B : ℕ∞)
      _ = ((2 * B ^ (i + 1) : ℕ) : ℕ∞) := by push_cast; ring

/-- Proposition 3.10 (`main.tex:1741-1759`): for `2 ^ (k - 1) < B < 2 ^ k`, the rank, fooling-set,
monochromatic-rectangle, and inverse-discrepancy lower bounds for `φ_i⟨B⟩` are each bounded by
`log₂(2 * B ^ (i + 1))`, whose gap below `(i + 1) * k` grows arbitrarily large as `i → ∞`.
Consequently, for sufficiently large `i`, none of these four lower-bound methods can establish
`D(φ_i⟨B⟩) ≥ (i + 1) * k`. -/
theorem standard_lower_bounds_barrier {B k : ℕ} (hB_lo : 2 ^ (k - 1) < B)
    (hB_hi : B < 2 ^ k) :
    (∀ i : ℕ,
      (communicationMatrix ℝ ((altGame B i).interlace B).val).rank ≤ B ^ (i + 1) ∧
      (∀ (z : Bool) (S : Finset (Fin ((altGame B i).interlace B).rows ×
          Fin ((altGame B i).interlace B).cols)),
        IsFoolingSet ((altGame B i).interlace B).val z S → #S ≤ 2 * B ^ (i + 1)) ∧
      tilingNumber ((altGame B i).interlace B).val ≤ ((2 * B ^ (i + 1) : ℕ) : ℕ∞) ∧
      (∀ ν : PMF (Fin ((altGame B i).interlace B).rows ×
          Fin ((altGame B i).interlace B).cols),
        1 / discrepancy ν ((altGame B i).interlace B).val ≤ (2 * B ^ (i + 1) : ℝ))) ∧
    ∀ M : ℝ, ∃ I : ℕ, ∀ i ≥ I,
      Real.logb 2 (2 * (B : ℝ) ^ (i + 1)) + M < ((i + 1 : ℕ) : ℝ) * (k : ℝ) := by
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB_lo
  constructor
  · intro i
    have hrank : (communicationMatrix ℝ ((altGame B i).interlace B).val).rank ≤ B ^ (i + 1) := by
      rw [pow_succ']
      exact (BoolGame.rank_interlace_le _ B).trans (Nat.mul_le_mul_left B (rank_altGame_le B i))
    have htiling :
        tilingNumber ((altGame B i).interlace B).val ≤ ((2 * B ^ (i + 1) : ℕ) : ℕ∞) := by
      refine (BoolGame.tilingNumber_interlace_le _ B).trans ?_
      calc (B : ℕ∞) * tilingNumber (altGame B i).val
          ≤ (B : ℕ∞) * ((2 * B ^ i : ℕ) : ℕ∞) := mul_le_mul_right (tilingNumber_altGame_le B i) _
        _ = ((2 * B ^ (i + 1) : ℕ) : ℕ∞) := by push_cast; ring
    have htiling_nat : (tilingNumber ((altGame B i).interlace B).val).toNat ≤ 2 * B ^ (i + 1) := by
      have hne : tilingNumber ((altGame B i).interlace B).val ≠ ⊤ :=
        ne_top_of_le_ne_top (ENat.natCast_ne_top _) htiling
      rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]
      exact htiling
    refine ⟨hrank, ?_, htiling, ?_⟩
    · intro z S hS
      have h1 : (#S : ℕ∞) ≤ ((2 * B ^ (i + 1) : ℕ) : ℕ∞) :=
        hS.card_le_tilingNumber.trans htiling
      exact_mod_cast h1
    · intro ν
      exact (one_div_discrepancy_le_tilingNumber ν _).trans (by exact_mod_cast htiling_nat)
  · intro M
    have hBlog : Real.logb 2 (B : ℝ) < (k : ℝ) := by
      have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
      have h2k : (B : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast hB_hi
      have h := Real.logb_lt_logb (b := 2) (by norm_num) hBposR h2k
      simpa [Real.logb_pow] using h
    set δ : ℝ := (k : ℝ) - Real.logb 2 (B : ℝ)
    have hδ : 0 < δ := sub_pos.mpr hBlog
    obtain ⟨I, hI⟩ := exists_nat_gt ((1 + M) / δ)
    refine ⟨I, fun i hi ↦ ?_⟩
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBpos
    have hlog : Real.logb 2 (2 * (B : ℝ) ^ (i + 1)) =
        1 + ((i + 1 : ℕ) : ℝ) * Real.logb 2 (B : ℝ) := by
      rw [Real.logb_mul (by norm_num) (pow_pos hBposR _).ne',
        Real.logb_self_eq_one (by norm_num), Real.logb_pow]
    rw [hlog]
    have hiR : ((1 + M) / δ) < ((i + 1 : ℕ) : ℝ) := by
      have hi' : (I : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      push_cast
      linarith
    have hmul : 1 + M < ((i + 1 : ℕ) : ℝ) * δ := (div_lt_iff₀ hδ).mp hiR
    dsimp [δ] at hmul
    linarith

end Papers.arxiv_2411_19003
