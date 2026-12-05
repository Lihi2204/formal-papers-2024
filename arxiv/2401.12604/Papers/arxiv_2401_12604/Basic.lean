module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddhartha Jain, Jiawei Li, Robert Robere,
   Zhiyang Xun, "On Pigeonhole Principles and Ramsey in TFNP", arXiv:2401.12604,
   https://arxiv.org/abs/2401.12604. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Query TFNP, Generalized Pigeonhole Principles, and the Pecking Order

This module formalizes the core definitions and basic structural properties of the
decision-tree TFNP framework and the generalized pigeonhole classes ("the Pecking Order")
from *On Pigeonhole Principles and Ramsey in TFNP* (arXiv:2401.12604, Sections 1 and 2).

## Main definitions

* `QueryRel`, `IsTotal`, `DTReduction`, `DTReduction.IsDepthBounded`, `DTReduction.comp`:
  query total search problems and decision-tree reductions built on `Cslib.DecisionTree`.
* `RandDTReduction`: randomized decision-tree reductions (distributions over reductions).
* `SearchFamily`, `TFNPdt`, `PolyLogRed`: families of query total search problems and
  `poly(log n)`-complexity black-box reductions.
* `pigeonRel`, `tightPigeonFamily`, `tPPPdt`, `tPWPPdt`, `PPPdt`, `PWPPdt`, `PiHdt`,
  `PAPdt`, `SAPdt`: the generalized pigeonhole search problems and the Pecking Order classes.
* `PolynomiallyClose`: polynomial closeness of parameter functions.

## Main results

* `isTotal_pigeonRel`: totality of `t-Pigeon^M_N` whenever `M > (t - 1) * N`.
* `tPPPdt_subset_of_le`, `tPPPdt_subset_succ`, `tPWPPdt_subset_of_le`:
  monotonicity of the Pecking Order hierarchy (Lemma `lem:hierarchy`).
* `tPPPdt_eq_of_polynomiallyClose`, `tPWPPdt_eq_of_polynomiallyClose`:
  polynomial robustness of `t-PPP^{dt}` and `t-PWPP^{dt}` (Theorem `thm:polynomial-robustness`).
-/

public section

namespace Papers.arxiv_2401_12604

open Cslib Cslib.BitString

/-! ### Decision-tree bind and composition helpers -/

/-- Replace every leaf of a Boolean tree `s` with `r₀` on `false` and `r₁` on `true`. -/
@[expose] def dtBindAux {ι₁ β : Type*} :
    DecisionTree ι₁ Bool → DecisionTree ι₁ β → DecisionTree ι₁ β → DecisionTree ι₁ β
  | .leaf false, r₀, _ => r₀
  | .leaf true, _, r₁ => r₁
  | .node i s₀ s₁, r₀, r₁ => .node i (dtBindAux s₀ r₀ r₁) (dtBindAux s₁ r₀ r₁)

/-- Sequentially substitute a family of Boolean decision trees `f` into the query nodes
of a decision tree `t`, yielding a decision tree over the source domain `ι₁`. -/
@[expose] def dtBind {ι₁ ι₂ β : Type*} (f : ι₂ → DecisionTree ι₁ Bool) :
    DecisionTree ι₂ β → DecisionTree ι₁ β
  | .leaf b => .leaf b
  | .node j t₀ t₁ => dtBindAux (f j) (dtBind f t₀) (dtBind f t₁)

theorem eval_dtBindAux {ι₁ β : Type*} (s : DecisionTree ι₁ Bool) (r₀ r₁ : DecisionTree ι₁ β)
    (x : ι₁ → Bool) :
    (dtBindAux s r₀ r₁).eval x = cond (s.eval x) (r₁.eval x) (r₀.eval x) := by
  induction s with
  | leaf b => cases b <;> rfl
  | node i s₀ s₁ ih₀ ih₁ =>
    simp only [dtBindAux, DecisionTree.eval_node]
    cases x i <;> [exact ih₀; exact ih₁]

theorem depth_dtBindAux_le {ι₁ β : Type*} (s : DecisionTree ι₁ Bool) (r₀ r₁ : DecisionTree ι₁ β) :
    (dtBindAux s r₀ r₁).depth ≤ s.depth + max r₀.depth r₁.depth := by
  induction s with
  | leaf b =>
    cases b <;> simp [dtBindAux]
  | node i s₀ s₁ ih₀ ih₁ =>
    simp only [dtBindAux, DecisionTree.depth_node]
    omega

theorem eval_dtBind {ι₁ ι₂ β : Type*} (f : ι₂ → DecisionTree ι₁ Bool) (t : DecisionTree ι₂ β)
    (x : ι₁ → Bool) :
    (dtBind f t).eval x = t.eval (fun j => (f j).eval x) := by
  induction t with
  | leaf b => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, eval_dtBindAux, DecisionTree.eval_node, ih₀, ih₁]

theorem depth_dtBind_le {ι₁ ι₂ β : Type*} {d₁ : ℕ} (f : ι₂ → DecisionTree ι₁ Bool)
    (hf : ∀ j, (f j).depth ≤ d₁) (t : DecisionTree ι₂ β) :
    (dtBind f t).depth ≤ d₁ * t.depth := by
  induction t with
  | leaf b => simp [dtBind]
  | node j t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.depth_node]
    have h1 := depth_dtBindAux_le (f j) (dtBind f t₀) (dtBind f t₁)
    have h2 := hf j
    have h3 : max (dtBind f t₀).depth (dtBind f t₁).depth ≤ d₁ * max t₀.depth t₁.depth := by
      apply max_le
      · exact ih₀.trans (Nat.mul_le_mul_left d₁ (le_max_left _ _))
      · exact ih₁.trans (Nat.mul_le_mul_left d₁ (le_max_right _ _))
    calc (dtBindAux (f j) (dtBind f t₀) (dtBind f t₁)).depth
        ≤ (f j).depth + max (dtBind f t₀).depth (dtBind f t₁).depth := h1
      _ ≤ d₁ + d₁ * max t₀.depth t₁.depth := Nat.add_le_add h2 h3
      _ = d₁ * (max t₀.depth t₁.depth + 1) := by ring

/-- Bind a decision tree `t` returning values in `α` with a continuation
`k : α → DecisionTree ι β`. -/
@[expose] def dtFlatMap {ι α β : Type*} (k : α → DecisionTree ι β) :
    DecisionTree ι α → DecisionTree ι β
  | .leaf a => k a
  | .node i t₀ t₁ => .node i (dtFlatMap k t₀) (dtFlatMap k t₁)

theorem eval_dtFlatMap {ι α β : Type*} (k : α → DecisionTree ι β) (t : DecisionTree ι α)
    (x : ι → Bool) :
    (dtFlatMap k t).eval x = (k (t.eval x)).eval x := by
  induction t with
  | leaf a => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtFlatMap, DecisionTree.eval_node]
    cases x i <;> [exact ih₀; exact ih₁]

theorem depth_dtFlatMap_le {ι α β : Type*} {d : ℕ} (k : α → DecisionTree ι β)
    (hk : ∀ a, (k a).depth ≤ d) (t : DecisionTree ι α) :
    (dtFlatMap k t).depth ≤ t.depth + d := by
  induction t with
  | leaf a => simpa [dtFlatMap] using hk a
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtFlatMap, DecisionTree.depth_node]
    omega

/-- Query a finite list of indices, accumulating their Boolean answers in a function and feeding
them into `k`. -/
@[expose] def dtQueryList {ι β : Type*} [DecidableEq ι] (k : (ι → Bool) → β) :
    List ι → (ι → Bool) → DecisionTree ι β
  | [], acc => .leaf (k acc)
  | i :: is, acc =>
      .node i (dtQueryList k is (Function.update acc i false))
        (dtQueryList k is (Function.update acc i true))

theorem eval_dtQueryList {ι β : Type*} [DecidableEq ι] (k : (ι → Bool) → β)
    (l : List ι) (acc x : ι → Bool) :
    (dtQueryList k l acc).eval x = k (fun j => if j ∈ l then x j else acc j) := by
  induction l generalizing acc with
  | nil => simp [dtQueryList]
  | cons i is ih =>
    simp only [dtQueryList, DecisionTree.eval_node]
    cases hxi : x i
    · rw [Bool.cond_false, ih]
      congr 1; funext j
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simp [hj, hxi]
        · simp [hj, hji]
    · rw [Bool.cond_true, ih]
      congr 1; funext j
      by_cases hj : j ∈ is
      · simp [hj]
      · by_cases hji : j = i
        · subst hji; simp [hj, hxi]
        · simp [hj, hji]

theorem depth_dtQueryList {ι β : Type*} [DecidableEq ι] (k : (ι → Bool) → β)
    (l : List ι) (acc : ι → Bool) :
    (dtQueryList k l acc).depth = l.length := by
  induction l generalizing acc with
  | nil => rfl
  | cons i is ih =>
    simp [dtQueryList, DecisionTree.depth_node, ih]

theorem dtQueryList_nil {ι β : Type*} [DecidableEq ι] (k : (ι → Bool) → β) (acc : ι → Bool) :
    dtQueryList k [] acc = .leaf (k acc) := rfl

theorem dtQueryList_cons {ι β : Type*} [DecidableEq ι] (k : (ι → Bool) → β) (i : ι) (is : List ι)
    (acc : ι → Bool) :
    dtQueryList k (i :: is) acc =
      .node i (dtQueryList k is (Function.update acc i false))
        (dtQueryList k is (Function.update acc i true)) := rfl

/-! ### Query total search problems and decision-tree reductions -/

/-- A query search relation on Boolean inputs `ι → Bool` with solution set `O`. -/
abbrev QueryRel (ι : Type*) (O : Type*) : Type _ :=
  (ι → Bool) → O → Prop

/-- A query search relation is total if every Boolean input admits at least one solution. -/
@[expose] def IsTotal {ι O : Type*} (R : QueryRel ι O) : Prop :=
  ∀ x : ι → Bool, ∃ o : O, R x o

/-- Restriction of a query search relation `R` by a partial assignment `ρ`: solutions are valid
for `ρ.fill x`. -/
@[expose] def restrictRel {ι O : Type*} (R : QueryRel ι O) (ρ : PartialAssignment ι) :
    QueryRel ι O :=
  fun x o => R (ρ.fill x) o

theorem restrictRel_iff {ι O : Type*} (R : QueryRel ι O) (ρ : PartialAssignment ι)
    (x : ι → Bool) (o : O) :
    restrictRel R ρ x o ↔ R (ρ.fill x) o := Iff.rfl

/-- A decision tree `T` solves `R` if `R x (T.eval x)` holds for all inputs `x`. -/
@[expose] def SolvesDT {ι O : Type*} (R : QueryRel ι O) (T : DecisionTree ι O) : Prop :=
  ∀ x : ι → Bool, R x (T.eval x)

/-- Query complexity `DT(R) > d` means no decision tree of depth `≤ d` solves `R`. -/
@[expose] def QueryComplexityGt {ι O : Type*} (R : QueryRel ι O) (d : ℕ) : Prop :=
  ∀ T : DecisionTree ι O, T.depth ≤ d → ¬ SolvesDT R T

/-- Query complexity `DT(R) ≥ d` means no decision tree of depth `< d` solves `R`. -/
@[expose] def QueryComplexityGe {ι O : Type*} (R : QueryRel ι O) (d : ℕ) : Prop :=
  ∀ T : DecisionTree ι O, T.depth < d → ¬ SolvesDT R T

/-- Query complexity `DT(R) ≤ d` means some decision tree of depth `≤ d` solves `R`. -/
@[expose] def QueryComplexityLe {ι O : Type*} (R : QueryRel ι O) (d : ℕ) : Prop :=
  ∃ T : DecisionTree ι O, T.depth ≤ d ∧ SolvesDT R T

/-- A decision-tree reduction from `R : QueryRel ι₁ O₁` to `Q : QueryRel ι₂ O₂` consists of
decision trees `f j` computing each input bit of `Q` and `g o` mapping each solution `o` of `Q`
back to a solution of `R`. -/
structure DTReduction {ι₁ ι₂ O₁ O₂ : Type*} (R : QueryRel ι₁ O₁) (Q : QueryRel ι₂ O₂) where
  /-- Instance-mapping trees computing each bit of the `Q`-instance. -/
  f : ι₂ → DecisionTree ι₁ Bool
  /-- Solution-decoding trees translating `Q`-solutions back to `R`-solutions. -/
  g : O₂ → DecisionTree ι₁ O₁
  /-- Correctness: every valid `Q`-solution of `f(x)` decodes to a valid `R`-solution of `x`. -/
  correct : ∀ (x : ι₁ → Bool) (o : O₂), Q (fun j => (f j).eval x) o → R x ((g o).eval x)

/-- A decision-tree reduction has depth at most `d` if every `f j` and `g o` has depth `≤ d`. -/
@[expose] def DTReduction.IsDepthBounded {ι₁ ι₂ O₁ O₂ : Type*}
    {R : QueryRel ι₁ O₁} {Q : QueryRel ι₂ O₂} (d : ℕ) (red : DTReduction R Q) : Prop :=
  (∀ j, (red.f j).depth ≤ d) ∧ (∀ o, (red.g o).depth ≤ d)

/-- The identity decision-tree reduction of depth 1. -/
def DTReduction.id {ι O : Type*} (R : QueryRel ι O) : DTReduction R R where
  f i := .node i (.leaf false) (.leaf true)
  g o := .leaf o
  correct x o h := by
    have hfx : (fun j => (DecisionTree.node j (.leaf false) (.leaf true)).eval x) = x := by
      funext j; simp [DecisionTree.eval_node]
    rw [hfx] at h
    simpa using h

theorem DTReduction.isDepthBounded_id {ι O : Type*} (R : QueryRel ι O) :
    (DTReduction.id R).IsDepthBounded 1 := by
  refine ⟨fun _ => by simp [DTReduction.id], fun _ => by simp [DTReduction.id]⟩

/-- Composition of two decision-tree reductions. -/
def DTReduction.comp {ι₁ ι₂ ι₃ O₁ O₂ O₃ : Type*}
    {R₁ : QueryRel ι₁ O₁} {R₂ : QueryRel ι₂ O₂} {R₃ : QueryRel ι₃ O₃}
    (r₁ : DTReduction R₁ R₂) (r₂ : DTReduction R₂ R₃) : DTReduction R₁ R₃ where
  f k := dtBind r₁.f (r₂.f k)
  g o₃ := dtFlatMap r₁.g (dtBind r₁.f (r₂.g o₃))
  correct x o₃ h := by
    have h1 : R₃ (fun k => (r₂.f k).eval (fun j => (r₁.f j).eval x)) o₃ := by
      simpa [eval_dtBind] using h
    have h2 := r₂.correct (fun j => (r₁.f j).eval x) o₃ h1
    have h3 := r₁.correct x ((r₂.g o₃).eval (fun j => (r₁.f j).eval x)) h2
    simpa [eval_dtFlatMap, eval_dtBind] using h3

theorem DTReduction.isDepthBounded_comp {ι₁ ι₂ ι₃ O₁ O₂ O₃ : Type*}
    {R₁ : QueryRel ι₁ O₁} {R₂ : QueryRel ι₂ O₂} {R₃ : QueryRel ι₃ O₃}
    {r₁ : DTReduction R₁ R₂} {r₂ : DTReduction R₂ R₃} {d₁ d₂ : ℕ}
    (h₁ : r₁.IsDepthBounded d₁) (h₂ : r₂.IsDepthBounded d₂) :
    (r₁.comp r₂).IsDepthBounded (d₁ * (d₂ + 1)) := by
  refine ⟨fun k => ?_, fun o₃ => ?_⟩
  · calc (dtBind r₁.f (r₂.f k)).depth
        ≤ d₁ * (r₂.f k).depth := depth_dtBind_le r₁.f h₁.1 (r₂.f k)
      _ ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ (h₂.1 k)
      _ ≤ d₁ * (d₂ + 1) := Nat.mul_le_mul_left d₁ (Nat.le_succ d₂)
  · calc (dtFlatMap r₁.g (dtBind r₁.f (r₂.g o₃))).depth
        ≤ (dtBind r₁.f (r₂.g o₃)).depth + d₁ := depth_dtFlatMap_le r₁.g h₁.2 _
      _ ≤ d₁ * (r₂.g o₃).depth + d₁ := Nat.add_le_add_right (depth_dtBind_le r₁.f h₁.1 _) d₁
      _ ≤ d₁ * d₂ + d₁ := Nat.add_le_add_right (Nat.mul_le_mul_left d₁ (h₂.2 o₃)) d₁
      _ = d₁ * (d₂ + 1) := by ring

/-- Transport a decision-tree reduction across equivalences of input index types. -/
def DTReduction.congrLeft {ι₁ ι₁' ι₂ O₁ O₂ : Type*}
    {R : QueryRel ι₁ O₁} {Q : QueryRel ι₂ O₂}
    (e : ι₁ ≃ ι₁') (red : DTReduction R Q) :
    DTReduction (fun x' o => R (x' ∘ e) o) Q where
  f j := (red.f j).mapQueries e
  g o := (red.g o).mapQueries e
  correct x' o h := by
    simpa [DecisionTree.eval_mapQueries] using red.correct (x' ∘ e) o (by simpa using h)

theorem DTReduction.isDepthBounded_congrLeft {ι₁ ι₁' ι₂ O₁ O₂ : Type*}
    {R : QueryRel ι₁ O₁} {Q : QueryRel ι₂ O₂} {d : ℕ}
    (e : ι₁ ≃ ι₁') {red : DTReduction R Q} (h : red.IsDepthBounded d) :
    (red.congrLeft e).IsDepthBounded d :=
  ⟨fun j => by simpa [DTReduction.congrLeft] using h.1 j,
   fun o => by simpa [DTReduction.congrLeft] using h.2 o⟩

/-- Transport a decision-tree reduction across an equivalence on the target input index type. -/
def DTReduction.congrRight {ι₁ ι₂ ι₂' O₁ O₂ : Type*}
    {R : QueryRel ι₁ O₁} {Q : QueryRel ι₂ O₂}
    (e : ι₂ ≃ ι₂') (red : DTReduction R Q) :
    DTReduction R (fun y' o => Q (y' ∘ e) o) where
  f j' := red.f (e.symm j')
  g o := red.g o
  correct x o h := by
    apply red.correct x o
    have hcomp : (fun j => (red.f (e.symm (e j))).eval x) = fun j => (red.f j).eval x := by
      funext j; simp
    change Q (fun j => (red.f (e.symm (e j))).eval x) o at h
    rwa [hcomp] at h

theorem DTReduction.isDepthBounded_congrRight {ι₁ ι₂ ι₂' O₁ O₂ : Type*}
    {R : QueryRel ι₁ O₁} {Q : QueryRel ι₂ O₂} {d : ℕ}
    (e : ι₂ ≃ ι₂') {red : DTReduction R Q} (h : red.IsDepthBounded d) :
    (red.congrRight e).IsDepthBounded d :=
  ⟨fun j' => h.1 (e.symm j'), h.2⟩

/-- A randomized decision-tree reduction from `R` to `Q` of depth `d`
(Definition `def:rand_reduct`): a finitely supported distribution over depth-`d` decision-tree maps
`(f, g)` such that for every input `x`, with probability at least `1/2`, every valid `Q`-solution
`o` of `f(x)` decodes via `g(o)` to a valid `R`-solution of `x`. -/
structure RandDTReduction {ι₁ ι₂ O₁ O₂ : Type*} (R : QueryRel ι₁ O₁) (Q : QueryRel ι₂ O₂)
    (d : ℕ) where
  /-- Index type for the randomness (finite). -/
  Seed : Type
  /-- Finiteness of the random seed space. -/
  [seedFintype : Fintype Seed]
  /-- Decidable equality on the random seed space. -/
  [seedDecEq : DecidableEq Seed]
  /-- Probability distribution over seeds. -/
  dist : Seed → ℝ
  dist_nonneg : ∀ s, 0 ≤ dist s
  dist_sum : ∑ s : Seed, dist s = 1
  /-- Deterministic candidate instance-mapping trees `f_s` for each seed `s`. -/
  f : Seed → ι₂ → DecisionTree ι₁ Bool
  /-- Deterministic candidate solution-decoding trees `g_s` for each seed `s`. -/
  g : Seed → O₂ → DecisionTree ι₁ O₁
  depth_f : ∀ s j, (f s j).depth ≤ d
  depth_g : ∀ s o, (g s o).depth ≤ d
  /-- For every input `x`, there is a subset `S` of seeds of total probability mass at least `1/2`
  on which `(f_s, g_s)` is universally sound for all `Q`-solutions `o`. -/
  sound_prob : ∀ x : ι₁ → Bool,
    ∃ S : Finset Seed,
      (∀ s ∈ S, ∀ o : O₂, Q (fun j => (f s j).eval x) o → R x ((g s o).eval x)) ∧
      (1 / 2 : ℝ) ≤ ∑ s ∈ S, dist s

/-! ### Families of query search problems and `TFNP^{dt}` -/

/-- A family of finite-input query total search problems indexed by `n : ℕ`. -/
structure SearchFamily where
  /-- Bit-length of inputs at parameter `n`. -/
  inputLen : ℕ → ℕ
  /-- Finite solution type at parameter `n`. -/
  Out : ℕ → Type
  /-- `Fintype` structure on `Out n` at every parameter `n`. -/
  [outFintype : ∀ n, Fintype (Out n)]
  /-- `DecidableEq` structure on `Out n` at every parameter `n`. -/
  [outDecEq : ∀ n, DecidableEq (Out n)]
  /-- The search relation at parameter `n`. -/
  rel : ∀ n, QueryRel (Fin (inputLen n)) (Out n)
  /-- Totality of the search relation at every parameter `n`. -/
  total : ∀ n, IsTotal (rel n)

/-- `Fintype` instance on the output space `R.Out n` of a `SearchFamily`. -/
instance SearchFamily.instFintypeOut (R : SearchFamily) (n : ℕ) : Fintype (R.Out n) :=
  R.outFintype n

/-- `DecidableEq` instance on the output space `R.Out n` of a `SearchFamily`. -/
instance SearchFamily.instDecidableEqOut (R : SearchFamily) (n : ℕ) : DecidableEq (R.Out n) :=
  R.outDecEq n

/-- Smooth logarithmic size `⌈log₂(k + 2)⌉ ≥ 1`. -/
@[expose] def logSize (k : ℕ) : ℕ :=
  Nat.clog 2 (k + 2)

theorem logSize_eq_clog (k : ℕ) : logSize k = Nat.clog 2 (k + 2) := rfl

theorem one_le_logSize (k : ℕ) : 1 ≤ logSize k := by
  unfold logSize
  have h : 1 < k + 2 := by omega
  exact Nat.clog_pos (by omega) h

theorem logSize_mono {a b : ℕ} (h : a ≤ b) : logSize a ≤ logSize b :=
  Nat.clog_mono_right 2 (by omega)

/-- A family `R` belongs to `TFNP^{dt}` if every solution `o` can be verified by a
`poly(log(inputLen n))`-depth Boolean decision tree. -/
@[expose] def InTFNPdt (R : SearchFamily) : Prop :=
  ∃ C c : ℕ, ∀ n (o : R.Out n),
    ∃ T : DecisionTree (Fin (R.inputLen n)) Bool,
      T.depth ≤ C * (logSize (R.inputLen n)) ^ c + C ∧
      ∀ x, T.eval x = true ↔ R.rel n x o

/-- `PolyLogRed R Q` (`R ≤_m Q` in `TFNP^{dt}`): there exists a polynomial `p(L) = C * L^c + C`
such that for every `n`, setting `L = logSize (R.inputLen n)`, there exists `m` with
`logSize (Q.inputLen m) ≤ p L` and a decision-tree reduction from `R.rel n` to `Q.rel m`
of depth at most `p L`. -/
@[expose] def PolyLogRed (R Q : SearchFamily) : Prop :=
  ∃ C c : ℕ, ∀ n,
    let L := logSize (R.inputLen n)
    ∃ m, logSize (Q.inputLen m) ≤ C * L ^ c + C ∧
      ∃ red : DTReduction (R.rel n) (Q.rel m), red.IsDepthBounded (C * L ^ c + C)

theorem polyLogRed_refl (R : SearchFamily) : PolyLogRed R R := by
  refine ⟨1, 1, fun n => ⟨n, ?_, DTReduction.id (R.rel n), ?_⟩⟩
  · simp only [pow_one, one_mul]; omega
  · have h1 := one_le_logSize (R.inputLen n)
    have hid := DTReduction.isDepthBounded_id (R.rel n)
    exact ⟨fun j => (hid.1 j).trans (by simp only [pow_one, one_mul]; omega),
           fun o => (hid.2 o).trans (by simp only [pow_one, one_mul]; omega)⟩

/-- Helper polynomial bound: `(A * L^a + A)^b` is bounded by a single monomial
`K * L^(a * b) + K`. -/
theorem poly_comp_bound (A a B b : ℕ) :
    ∃ K k : ℕ, ∀ L, 1 ≤ L →
      B * (A * L ^ a + A) ^ b + B ≤ K * L ^ k + K ∧
      (A * L ^ a + A) * (B * (A * L ^ a + A) ^ b + B + 1) ≤ K * L ^ k + K := by
  let M := 2 * A + 1
  refine ⟨M * (B * M ^ b + B + 1), a * (b + 1), fun L hL => ?_⟩
  have hLa : 1 ≤ L ^ a := Nat.one_le_pow a L hL
  have h1 : A * L ^ a + A ≤ M * L ^ a := by
    have : A ≤ (A + 1) * L ^ a := le_trans (Nat.le_succ A) (Nat.le_mul_of_pos_right _ hLa)
    have hM : M * L ^ a = A * L ^ a + (A + 1) * L ^ a := by dsimp [M]; ring
    omega
  have h2 : (A * L ^ a + A) ^ b ≤ M ^ b * L ^ (a * b) := by
    calc (A * L ^ a + A) ^ b ≤ (M * L ^ a) ^ b := Nat.pow_le_pow_left h1 b
      _ = M ^ b * (L ^ a) ^ b := Nat.mul_pow M (L ^ a) b
      _ = M ^ b * L ^ (a * b) := by rw [← pow_mul]
  have hLab : 1 ≤ L ^ (a * b) := Nat.one_le_pow _ L hL
  have h3 : B * (A * L ^ a + A) ^ b + B + 1 ≤ (B * M ^ b + B + 1) * L ^ (a * b) := by
    calc B * (A * L ^ a + A) ^ b + B + 1
        ≤ B * (M ^ b * L ^ (a * b)) + B + 1 := by
          have := Nat.mul_le_mul_left B h2; omega
      _ = B * M ^ b * L ^ (a * b) + (B + 1) := by ring
      _ ≤ B * M ^ b * L ^ (a * b) + (B + 1) * L ^ (a * b) := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hLab) _
      _ = (B * M ^ b + B + 1) * L ^ (a * b) := by ring
  have h4 : (A * L ^ a + A) * (B * (A * L ^ a + A) ^ b + B + 1) ≤
      (M * (B * M ^ b + B + 1)) * L ^ (a * (b + 1)) := by
    calc (A * L ^ a + A) * (B * (A * L ^ a + A) ^ b + B + 1)
        ≤ (M * L ^ a) * ((B * M ^ b + B + 1) * L ^ (a * b)) := Nat.mul_le_mul h1 h3
      _ = (M * (B * M ^ b + B + 1)) * (L ^ a * L ^ (a * b)) := by ring
      _ = (M * (B * M ^ b + B + 1)) * L ^ (a * (b + 1)) := by
          rw [← pow_add]; congr 2; ring
  have h1pos : 1 ≤ M * L ^ a := Nat.mul_pos (by omega) hLa
  have h5 : B * (A * L ^ a + A) ^ b + B ≤
      (M * (B * M ^ b + B + 1)) * L ^ (a * (b + 1)) := by
    calc B * (A * L ^ a + A) ^ b + B
        ≤ (B * M ^ b + B + 1) * L ^ (a * b) := by omega
      _ = 1 * ((B * M ^ b + B + 1) * L ^ (a * b)) := by ring
      _ ≤ (M * L ^ a) * ((B * M ^ b + B + 1) * L ^ (a * b)) := Nat.mul_le_mul_right _ h1pos
      _ = (M * (B * M ^ b + B + 1)) * L ^ (a * (b + 1)) := by
          have : L ^ a * L ^ (a * b) = L ^ (a * (b + 1)) := by rw [← pow_add]; congr 1; ring
          calc (M * L ^ a) * ((B * M ^ b + B + 1) * L ^ (a * b))
              = (M * (B * M ^ b + B + 1)) * (L ^ a * L ^ (a * b)) := by ring
            _ = (M * (B * M ^ b + B + 1)) * L ^ (a * (b + 1)) := by rw [this]
  exact ⟨by omega, by omega⟩

theorem polyLogRed_trans {R S T : SearchFamily} (hRS : PolyLogRed R S) (hST : PolyLogRed S T) :
    PolyLogRed R T := by
  obtain ⟨A, a, h1⟩ := hRS
  obtain ⟨B, b, h2⟩ := hST
  obtain ⟨K, k, hK⟩ := poly_comp_bound A a B b
  refine ⟨K, k, fun n => ?_⟩
  set L := logSize (R.inputLen n)
  obtain ⟨m, hmSize, r₁, hr₁⟩ := h1 n
  obtain ⟨l, hlSize, r₂, hr₂⟩ := h2 m
  have hL : 1 ≤ L := one_le_logSize _
  obtain ⟨hKb1, hKb2⟩ := hK L hL
  have hmon : B * (logSize (S.inputLen m)) ^ b + B ≤ B * (A * L ^ a + A) ^ b + B :=
    Nat.add_le_add_right (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hmSize b)) B
  refine ⟨l, hlSize.trans (hmon.trans hKb1), r₁.comp r₂, ?_⟩
  have hcomp := DTReduction.isDepthBounded_comp hr₁ hr₂
  have hdepth : (A * L ^ a + A) * (B * (logSize (S.inputLen m)) ^ b + B + 1) ≤ K * L ^ k + K := by
    calc (A * L ^ a + A) * (B * (logSize (S.inputLen m)) ^ b + B + 1)
        ≤ (A * L ^ a + A) * (B * (A * L ^ a + A) ^ b + B + 1) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ K * L ^ k + K := hKb2
  exact ⟨fun j => (hcomp.1 j).trans hdepth, fun o => (hcomp.2 o).trans hdepth⟩

/-! ### Binary encoding of finite-alphabet maps `Fin M → Fin N` -/

/-- Bit width needed to represent elements of `Fin N` (at least 1 bit). -/
@[expose] def bitWidth (N : ℕ) : ℕ :=
  max 1 (Nat.clog 2 N)

theorem bitWidth_eq_max (N : ℕ) : bitWidth N = max 1 (Nat.clog 2 N) := rfl

theorem bitWidth_mono {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) : bitWidth N₁ ≤ bitWidth N₂ :=
  max_le_max_left 1 (Nat.clog_mono_right 2 h)

theorem one_le_bitWidth (N : ℕ) : 1 ≤ bitWidth N :=
  le_max_left 1 _

theorem le_two_pow_bitWidth (N : ℕ) : N ≤ 2 ^ bitWidth N := by
  unfold bitWidth
  calc N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by omega) N
    _ ≤ 2 ^ max 1 (Nat.clog 2 N) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- Encode a natural number `< 2 ^ k` as a length-`k` Boolean vector via little-endian bits. -/
@[expose] def encodeNat (k x : ℕ) : Fin k → Bool :=
  fun b => x.testBit b.val

theorem encodeNat_apply (k x : ℕ) (b : Fin k) : encodeNat k x b = x.testBit b.val := rfl

/-- Decode a length-`k` little-endian Boolean vector to a natural number `< 2 ^ k`. -/
@[expose] def decodeNat {k : ℕ} (bs : Fin k → Bool) : ℕ :=
  ∑ b : Fin k, if bs b then 2 ^ b.val else 0

theorem decodeNat_eq_sum {k : ℕ} (bs : Fin k → Bool) :
    decodeNat bs = ∑ b : Fin k, if bs b then 2 ^ b.val else 0 := rfl

theorem decodeNat_lt_two_pow {k : ℕ} (bs : Fin k → Bool) : decodeNat bs < 2 ^ k := by
  induction k with
  | zero => simp [decodeNat]
  | succ k ih =>
    unfold decodeNat
    rw [Fin.sum_univ_castSucc]
    have hlt := ih (fun b : Fin k => bs b.castSucc)
    unfold decodeNat at hlt
    dsimp only at hlt
    have hlast : (if bs (Fin.last k) = true then 2 ^ (Fin.last k).val else 0) ≤ 2 ^ k := by
      split_ifs <;> simp
    simp only [Fin.val_castSucc]
    rw [pow_succ']
    omega

theorem decodeNat_encodeNat {k x : ℕ} (hx : x < 2 ^ k) : decodeNat (encodeNat k x) = x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hx
    simp [decodeNat]; omega
  | succ k ih =>
    unfold decodeNat encodeNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hdiv : x / 2 < 2 ^ k := by rw [pow_succ'] at hx; omega
    have hstep : ∀ i : Fin k, x.testBit (i.val + 1) = (x / 2).testBit i.val := by
      intro i
      rw [Nat.testBit_succ]
    have hsum :
        (∑ i : Fin k, if x.testBit (i.val + 1) = true then 2 ^ (i.val + 1) else 0) =
          2 * ∑ i : Fin k, if (x / 2).testBit i.val = true then 2 ^ i.val else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hstep i, pow_succ']
      split_ifs <;> ring
    rw [hsum]
    have hih := ih hdiv
    unfold decodeNat encodeNat at hih
    rw [hih, Nat.testBit_zero]
    by_cases hmod : x % 2 = 1
    · simp [hmod]; omega
    · have h0 : x % 2 = 0 := by omega
      simp [h0]; omega

/-- Testing bit `j` of `decodeNat bs` recovers `bs j`. -/
theorem testBit_decodeNat {k : ℕ} (bs : Fin k → Bool) (j : Fin k) :
    (decodeNat bs).testBit j.val = bs j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k' ih =>
    unfold decodeNat
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ]
    have hsum : (∑ r : Fin k', if bs r.succ = true then 2 ^ (r.val + 1) else 0) =
        2 * decodeNat (fun r : Fin k' => bs r.succ) := by
      unfold decodeNat
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pow_succ']; split_ifs <;> ring
    rw [hsum]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.testBit_zero]
      cases bs 0 <;> simp
    | succ r =>
      simp only [Fin.val_succ, Nat.testBit_succ]
      have hdiv : ((if bs 0 = true then 1 else 0) +
          2 * decodeNat (fun r : Fin k' => bs r.succ)) / 2 =
          decodeNat (fun r : Fin k' => bs r.succ) := by
        cases bs 0
        · simp
        · simp; omega
      rw [hdiv]
      exact ih (fun r : Fin k' => bs r.succ) r

/-- Testing bit `j` of `a + b * 2 ^ n` when `a < 2 ^ n`. -/
theorem testBit_add_mul_two_pow_of_lt {a b n : ℕ} (ha : a < 2 ^ n) (j : ℕ) :
    (a + b * 2 ^ n).testBit j = if j < n then a.testBit j else b.testBit (j - n) := by
  induction n generalizing a j with
  | zero =>
    simp only [pow_zero] at ha
    have ha0 : a = 0 := by omega
    simp [ha0]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.succ_pos, ↓reduceIte, Nat.testBit_zero]
      have hmod : (a + b * 2 ^ (n + 1)) % 2 = a % 2 := by
        rw [pow_succ, ← mul_assoc, Nat.add_mul_mod_self_right]
      rw [hmod]
    | succ j =>
      rw [Nat.testBit_succ]
      have hdiv : (a + b * 2 ^ (n + 1)) / 2 = a / 2 + b * 2 ^ n := by
        rw [pow_succ, ← mul_assoc, Nat.add_mul_div_right _ _ (by omega : 0 < 2)]
      have ha' : a / 2 < 2 ^ n := by rw [pow_succ'] at ha; omega
      rw [hdiv, ih ha' j]
      by_cases hj : j < n
      · have hj1 : j + 1 < n + 1 := by omega
        simp only [hj, hj1, ↓reduceIte, Nat.testBit_succ]
      · have hj1 : ¬ j + 1 < n + 1 := by omega
        simp only [hj, hj1, ↓reduceIte, Nat.succ_sub_succ_eq_sub]

/-- Encode `y : Fin N` as a `bitWidth N`-bit Boolean vector. -/
@[expose] def encodeFin {N : ℕ} (y : Fin N) : Fin (bitWidth N) → Bool :=
  encodeNat (bitWidth N) y.val

/-- Decode a `bitWidth N`-bit Boolean vector to `Fin N` (clamping out-of-range values to `0`). -/
@[expose] def decodeFin (N : ℕ) (hN : 0 < N) (bs : Fin (bitWidth N) → Bool) : Fin N :=
  if h : decodeNat bs < N then ⟨decodeNat bs, h⟩ else ⟨0, hN⟩

theorem decodeFin_eq_dite (N : ℕ) (hN : 0 < N) (bs : Fin (bitWidth N) → Bool) :
    decodeFin N hN bs = if h : decodeNat bs < N then ⟨decodeNat bs, h⟩ else ⟨0, hN⟩ := rfl

theorem decodeFin_encodeFin {N : ℕ} (hN : 0 < N) (y : Fin N) :
    decodeFin N hN (encodeFin y) = y := by
  unfold decodeFin encodeFin
  have hlt : y.val < 2 ^ bitWidth N := lt_of_lt_of_le y.isLt (le_two_pow_bitWidth N)
  rw [decodeNat_encodeNat hlt]
  simp [y.isLt]

/-- Encode a pigeonhole map `h : Fin M → Fin N` into a flat Boolean vector on
`Fin (M * bitWidth N)`. -/
@[expose] def encodeMap {M N : ℕ} (h : Fin M → Fin N) : Fin (M * bitWidth N) → Bool :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    encodeFin (h p.1) p.2

theorem encodeMap_apply {M N : ℕ} (h : Fin M → Fin N) (idx : Fin (M * bitWidth N)) :
    encodeMap h idx = encodeFin (h (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2 :=
  rfl

/-- Decode a flat Boolean vector on `Fin (M * bitWidth N)` into a map `Fin M → Fin N`. -/
@[expose] def decodeMap {M N : ℕ} (hN : 0 < N) (x : Fin (M * bitWidth N) → Bool) :
    Fin M → Fin N :=
  fun p => decodeFin N hN (fun b => x (finProdFinEquiv (p, b)))

theorem decodeMap_apply {M N : ℕ} (hN : 0 < N) (x : Fin (M * bitWidth N) → Bool) (p : Fin M) :
    decodeMap hN x p = decodeFin N hN (fun b => x (finProdFinEquiv (p, b))) := rfl

theorem decodeMap_encodeMap {M N : ℕ} (hN : 0 < N) (h : Fin M → Fin N) :
    decodeMap hN (encodeMap h) = h := by
  funext p
  unfold decodeMap encodeMap
  simp only [Equiv.symm_apply_apply]
  exact decodeFin_encodeFin hN (h p)

/-- Querying a single pigeon `p : Fin M` in `encodeMap` takes `bitWidth N` Boolean queries. -/
def queryPigeonTree {M N : ℕ} (hN : 0 < N) (p : Fin M) :
    DecisionTree (Fin (M * bitWidth N)) (Fin N) :=
  dtQueryList (fun a => decodeFin N hN (fun b => a (finProdFinEquiv (p, b))))
    ((List.finRange (bitWidth N)).map (fun b => finProdFinEquiv (p, b)))
    (fun _ => false)

theorem eval_queryPigeonTree {M N : ℕ} (hN : 0 < N) (p : Fin M)
    (x : Fin (M * bitWidth N) → Bool) :
    (queryPigeonTree hN p).eval x = decodeMap hN x p := by
  unfold queryPigeonTree decodeMap
  rw [eval_dtQueryList]
  congr 1; funext b
  have hmem : finProdFinEquiv (p, b) ∈
      (List.finRange (bitWidth N)).map (fun b' => finProdFinEquiv (p, b')) :=
    List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩
  simp [hmem]

theorem depth_queryPigeonTree {M N : ℕ} (hN : 0 < N) (p : Fin M) :
    (queryPigeonTree hN p).depth = bitWidth N := by
  unfold queryPigeonTree
  rw [depth_dtQueryList, List.length_map, List.length_finRange]

/-! ### Generalized Pigeonhole Principles `t-Pigeon^M_N` (Definition `def:pigeon`) -/

/-- A `t`-collision for a function `h : Fin M → Fin N` is a `t`-element subset `S ⊆ Fin M`
all mapped to the same hole by `h`. -/
@[expose] def IsTCollision {M N : ℕ} (t : ℕ) (h : Fin M → Fin N) (S : Finset (Fin M)) : Prop :=
  S.card = t ∧ ∃ y : Fin N, ∀ p ∈ S, h p = y

/-- The query search relation `t-Pigeon^M_N` (Definition `def:pigeon`): given a map
`h : Fin M → Fin N` in binary encoding, find a `t`-collision in `h`. -/
@[expose] def pigeonRel (t M N : ℕ) (hN : 0 < N) :
    QueryRel (Fin (M * bitWidth N)) (Finset (Fin M)) :=
  fun x S => IsTCollision t (decodeMap hN x) S

theorem pigeonRel_iff {t M N : ℕ} {hN : 0 < N} (x : Fin (M * bitWidth N) → Bool)
    (S : Finset (Fin M)) :
    pigeonRel t M N hN x S ↔ IsTCollision t (decodeMap hN x) S := Iff.rfl

/-- Totality of `t-Pigeon^M_N` whenever `M > (t - 1) * N` (and `1 ≤ t`). -/
theorem isTotal_pigeonRel {t M N : ℕ} (ht : 1 ≤ t) (hN : 0 < N) (hM : (t - 1) * N < M) :
    IsTotal (pigeonRel t M N hN) := by
  classical
  intro x
  let h := decodeMap hN x
  have hcard : (Finset.univ : Finset (Fin N)).card * (t - 1) <
      (Finset.univ : Finset (Fin M)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_comm]
    exact hM
  obtain ⟨y, _, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := h) (fun _ _ => Finset.mem_univ _) hcard
  have hle : t ≤ (Finset.filter (fun p : Fin M => h p = y) Finset.univ).card := by omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨S, hScard, y, fun p hp => ?_⟩
  exact (Finset.mem_filter.mp (hSsub hp)).2

/-- The tight generalized pigeonhole family `t-Pigeon` (`M = (t(n) - 1) * 2^n + 1`, `N = 2^n`). -/
@[expose] def tightPigeonFamily (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) : SearchFamily where
  inputLen n := ((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n)
  Out n := Finset (Fin ((t n - 1) * 2 ^ n + 1))
  rel n := pigeonRel (t n) ((t n - 1) * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n)
  total n := isTotal_pigeonRel (by have := ht n; omega) (Nat.two_pow_pos n) (Nat.lt_succ_self _)

theorem tightPigeonFamily_inputLen (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) (n : ℕ) :
    (tightPigeonFamily t ht).inputLen n = ((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) := rfl

theorem tightPigeonFamily_rel (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) (n : ℕ) :
    (tightPigeonFamily t ht).rel n =
      pigeonRel (t n) ((t n - 1) * 2 ^ n + 1) (2 ^ n) (Nat.two_pow_pos n) := rfl

/-- The weak generalized pigeonhole family `t-Pigeon^{M(n)}_{2^n}` with `M(n) = (t(n) - 1 + c)*2^n`
for a positive integer constant `c ≥ 1`. -/
@[expose] def weakPigeonFamily (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) (c : ℕ) (hc : 1 ≤ c) :
    SearchFamily where
  inputLen n := ((t n - 1 + c) * 2 ^ n) * bitWidth (2 ^ n)
  Out n := Finset (Fin ((t n - 1 + c) * 2 ^ n))
  rel n := pigeonRel (t n) ((t n - 1 + c) * 2 ^ n) (2 ^ n) (Nat.two_pow_pos n)
  total n := isTotal_pigeonRel (by have := ht n; omega) (Nat.two_pow_pos n) (by
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    calc (t n - 1) * 2 ^ n < (t n - 1) * 2 ^ n + c * 2 ^ n :=
          Nat.lt_add_of_pos_right (Nat.mul_pos hc hpos)
      _ = (t n - 1 + c) * 2 ^ n := by ring)

theorem weakPigeonFamily_inputLen (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) (c : ℕ) (hc : 1 ≤ c) (n : ℕ) :
    (weakPigeonFamily t ht c hc).inputLen n = ((t n - 1 + c) * 2 ^ n) * bitWidth (2 ^ n) := rfl

theorem weakPigeonFamily_rel (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) (c : ℕ) (hc : 1 ≤ c) (n : ℕ) :
    (weakPigeonFamily t ht c hc).rel n =
      pigeonRel (t n) ((t n - 1 + c) * 2 ^ n) (2 ^ n) (Nat.two_pow_pos n) := rfl

/-- Generalized pigeonhole family `t-Pigeon^{M(n)}_{N(n)}` for arbitrary valid parameters. -/
@[expose] def genPigeonFamily (t M N : ℕ → ℕ) (ht : ∀ n, 1 ≤ t n) (hN : ∀ n, 0 < N n)
    (hM : ∀ n, (t n - 1) * N n < M n) : SearchFamily where
  inputLen n := M n * bitWidth (N n)
  Out n := Finset (Fin (M n))
  rel n := pigeonRel (t n) (M n) (N n) (hN n)
  total n := isTotal_pigeonRel (ht n) (hN n) (hM n)

theorem genPigeonFamily_inputLen (t M N : ℕ → ℕ) (ht : ∀ n, 1 ≤ t n) (hN : ∀ n, 0 < N n)
    (hM : ∀ n, (t n - 1) * N n < M n) (n : ℕ) :
    (genPigeonFamily t M N ht hN hM).inputLen n = M n * bitWidth (N n) := rfl

theorem genPigeonFamily_rel (t M N : ℕ → ℕ) (ht : ∀ n, 1 ≤ t n) (hN : ∀ n, 0 < N n)
    (hM : ∀ n, (t n - 1) * N n < M n) (n : ℕ) :
    (genPigeonFamily t M N ht hN hM).rel n = pigeonRel (t n) (M n) (N n) (hN n) := rfl

/-! ### The Pecking Order Complexity Classes (`t-PPP^{dt}`, `t-PWPP^{dt}`, `PiH`, `PAP`, `SAP`) -/

/-- `t-PPP^{dt}`: all query total search families `poly(log n)`-reducible to `t-Pigeon`
(Definition `def:t_ppp`). -/
@[expose] def tPPPdt (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) : Set SearchFamily :=
  { R | PolyLogRed R (tightPigeonFamily t ht) }

/-- `t-PWPP^{dt}`: all query total search families `poly(log n)`-reducible to
`t-Pigeon^{(t - 1 + c) * 2^n}_{2^n}` for some constant `c ≥ 1` (Definition `def:t_ppp`). -/
@[expose] def tPWPPdt (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n) : Set SearchFamily :=
  { R | ∃ (c : ℕ) (hc : 1 ≤ c), PolyLogRed R (weakPigeonFamily t ht c hc) }

/-- Classic `PPP^{dt} = 2-PPP^{dt}`. -/
@[expose] def PPPdt : Set SearchFamily :=
  tPPPdt (fun _ => 2) (fun _ => le_rfl)

/-- Classic `PWPP^{dt} = 2-PWPP^{dt}`. -/
@[expose] def PWPPdt : Set SearchFamily :=
  tPWPPdt (fun _ => 2) (fun _ => le_rfl)

/-- The Pigeon Hierarchy `PiH^{dt} = ⋃_{t ≥ 2} t-PPP^{dt}` (Section 1.1). -/
@[expose] def PiHdt : Set SearchFamily :=
  { R | ∃ (t : ℕ) (ht : 2 ≤ t), R ∈ tPPPdt (fun _ => t) (fun _ => ht) }

/-- Polynomial Averaging Principle `PAP^{dt} = n-PPP^{dt}` (taking `max 2 n` so `t(n) ≥ 2`). -/
@[expose] def PAPdt : Set SearchFamily :=
  tPPPdt (fun n => max 2 n) (fun _ => le_max_left 2 _)

/-- A function `t : ℕ → ℕ` is sub-polynomial (`t(n) = o(n^ε)` for every `ε > 0`), formulated
in natural numbers as: for every integer `k ≥ 1`, eventually `(t n) ^ k ≤ n`. -/
@[expose] def IsSubpolynomial (t : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ n ≥ n₀, (t n) ^ k ≤ n

/-- Subpolynomial Averaging Principle `SAP^{dt}`: union of `t-PPP^{dt}` over sub-polynomial `t`. -/
@[expose] def SAPdt : Set SearchFamily :=
  { R | ∃ (t : ℕ → ℕ) (ht : ∀ n, 2 ≤ t n), IsSubpolynomial t ∧ R ∈ tPPPdt t ht }

/-! ### Padding & Hierarchy Lemmas (Lemma `lem:hierarchy`) -/

/-- Deterministic `a`-element trimming of a `Finset (Fin M)` using the standard linear order. -/
@[expose] def takeFinset {M : ℕ} (a : ℕ) (S : Finset (Fin M)) : Finset (Fin M) :=
  ((S.sort (· ≤ ·)).take a).toFinset

theorem takeFinset_subset {M : ℕ} (a : ℕ) (S : Finset (Fin M)) :
    takeFinset a S ⊆ S := by
  intro x hx
  unfold takeFinset at hx
  rw [List.mem_toFinset] at hx
  exact (Finset.mem_sort (r := (· ≤ ·))).mp (List.mem_of_mem_take hx)

theorem card_takeFinset {M : ℕ} {a : ℕ} {S : Finset (Fin M)} (ha : a ≤ S.card) :
    (takeFinset a S).card = a := by
  unfold takeFinset
  have hnd : ((S.sort (· ≤ ·)).take a).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left ha

/-- Direct depth-1 reduction from `a-Pigeon^M_N` to `b-Pigeon^{M + (b - a) * N}_N` for `a ≤ b`,
by adding `b - a` dummy pigeons to each of the `N` holes (Lemma `lem:hierarchy`). -/
def pigeonPaddingReduction {a b M N : ℕ} (hab : a ≤ b) (hN : 0 < N) :
    DTReduction (pigeonRel a M N hN) (pigeonRel b (M + (b - a) * N) N hN) where
  f idx :=
    let pair := finProdFinEquiv.symm idx
    let p : Fin (M + (b - a) * N) := pair.1
    let bit : Fin (bitWidth N) := pair.2
    if hp : p.val < M then
      .node (finProdFinEquiv (⟨p.val, hp⟩, bit)) (.leaf false) (.leaf true)
    else
      let holeIdx : Fin N := ⟨(p.val - M) % N, Nat.mod_lt _ hN⟩
      .leaf (encodeFin holeIdx bit)
  g S :=
    .leaf (takeFinset a
      (S.attach.filterMap (fun ⟨p, _⟩ => if h : p.val < M then some ⟨p.val, h⟩ else none)
        (by
          rintro ⟨p₁, _⟩ ⟨p₂, _⟩ q h₁ h₂
          dsimp only at h₁ h₂
          split_ifs at h₁ h₂ with hp₁ hp₂
          · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
            exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin M → ℕ) (h₁.trans h₂.symm)))
          · simp at h₂
          · simp at h₁
          · simp at h₁)))
  correct x S hS := by
    classical
    obtain ⟨hScard, y, hy⟩ := hS
    let h := decodeMap hN x
    let h' : Fin (M + (b - a) * N) → Fin N := fun p =>
      if hp : p.val < M then h ⟨p.val, hp⟩ else ⟨(p.val - M) % N, Nat.mod_lt _ hN⟩
    have hh' : decodeMap hN (fun idx =>
        (if hp : (finProdFinEquiv.symm idx).1.val < M then
          DecisionTree.node (finProdFinEquiv (⟨(finProdFinEquiv.symm idx).1.val, hp⟩,
            (finProdFinEquiv.symm idx).2)) (.leaf false) (.leaf true)
        else
          .leaf (encodeFin ⟨((finProdFinEquiv.symm idx).1.val - M) % N, Nat.mod_lt _ hN⟩
            (finProdFinEquiv.symm idx).2)).eval x) = h' := by
      funext p
      unfold decodeMap h'
      by_cases hp : p.val < M
      · simp only [hp, ↓reduceDIte]
        congr 1; funext bit
        simp [hp]
      · simp only [hp, ↓reduceDIte]
        have hbits : (fun bit : Fin (bitWidth N) =>
            (if hp' : (finProdFinEquiv.symm (finProdFinEquiv (p, bit))).1.val < M then
              DecisionTree.node (finProdFinEquiv
                (⟨(finProdFinEquiv.symm (finProdFinEquiv (p, bit))).1.val, hp'⟩,
                  (finProdFinEquiv.symm (finProdFinEquiv (p, bit))).2))
                (.leaf false) (.leaf true)
            else
              .leaf (encodeFin
                ⟨((finProdFinEquiv.symm (finProdFinEquiv (p, bit))).1.val - M) % N,
                  Nat.mod_lt _ hN⟩
                (finProdFinEquiv.symm (finProdFinEquiv (p, bit))).2)).eval x) =
            encodeFin ⟨(p.val - M) % N, Nat.mod_lt _ hN⟩ := by
          funext bit
          simp [hp]
        rw [hbits]
        exact decodeFin_encodeFin hN _
    let Sreal : Finset (Fin M) :=
      S.attach.filterMap (fun ⟨p, _⟩ => if h : p.val < M then some ⟨p.val, h⟩ else none)
        (by
          rintro ⟨p₁, _⟩ ⟨p₂, _⟩ q h₁ h₂
          dsimp only at h₁ h₂
          split_ifs at h₁ h₂ with hp₁ hp₂
          · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
            exact Subtype.ext (Fin.ext (congrArg (Fin.val : Fin M → ℕ) (h₁.trans h₂.symm)))
          · simp at h₂
          · simp at h₁
          · simp at h₁)
    let Sdummy : Finset (Fin (M + (b - a) * N)) := S.filter (fun p => M ≤ p.val)
    let Sorig : Finset (Fin (M + (b - a) * N)) := S.filter (fun p => p.val < M)
    have hSsplit : Sorig.card + Sdummy.card = S.card := by
      have hdisj : Disjoint Sorig Sdummy := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := (Finset.mem_filter.mp hp1).2
        have := (Finset.mem_filter.mp hp2).2
        omega
      have hunion : Sorig ∪ Sdummy = S := by
        ext p; simp only [Sorig, Sdummy, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
        · intro hS; by_cases hlt : p.val < M
          · exact Or.inl ⟨hS, hlt⟩
          · exact Or.inr ⟨hS, by omega⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hreal_card : Sreal.card = Sorig.card := by
      refine Finset.card_bij (fun (p : Fin M) _ => ⟨p.val, by omega⟩) ?_ ?_ ?_
      · intro p hp
        simp only [Sreal, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists] at hp
        obtain ⟨q, hqS, hqp⟩ := hp
        split_ifs at hqp with hqM
        simp only [Option.some.injEq] at hqp
        subst hqp
        exact Finset.mem_filter.mpr ⟨hqS, hqM⟩
      · intro p₁ _ p₂ _ heq
        ext; simpa [Fin.mk.injEq] using heq
      · intro q hq
        obtain ⟨hqS, hqM⟩ := Finset.mem_filter.mp hq
        refine ⟨⟨q.val, hqM⟩, ?_, by ext; rfl⟩
        simp only [Sreal, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨q, hqS, by simp [hqM]⟩
    have hdummy_le : Sdummy.card ≤ b - a := by
      have hinj : ∀ p ∈ Sdummy, (p.val - M) / N < b - a := by
        intro p hp
        have hpM : M ≤ p.val := (Finset.mem_filter.mp hp).2
        have hlt : p.val - M < (b - a) * N := by omega
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm (b - a) N ▸ hlt)
      by_cases hba : b - a = 0
      · have h0 : Sdummy = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
            have hlt : (p.val - M) / N < 0 := by
              have h := hinj p hp
              omega
            exact Nat.not_lt_zero _ hlt
        simp [h0]
      · have hpos : 0 < b - a := Nat.pos_of_ne_zero hba
        have hcard_le : Sdummy.card ≤ (Finset.univ : Finset (Fin (b - a))).card := by
          refine Finset.card_le_card_of_injOn
            (fun p => if hlt : (p.val - M) / N < b - a then ⟨(p.val - M) / N, hlt⟩ else ⟨0, hpos⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro p₁ hp₁ p₂ hp₂ heq
          have h1S : p₁ ∈ S := (Finset.mem_filter.mp hp₁).1
          have h2S : p₂ ∈ S := (Finset.mem_filter.mp hp₂).1
          have h1M : M ≤ p₁.val := (Finset.mem_filter.mp hp₁).2
          have h2M : M ≤ p₂.val := (Finset.mem_filter.mp hp₂).2
          have hy1 : h' p₁ = y := by rw [← hh']; exact hy p₁ h1S
          have hy2 : h' p₂ = y := by rw [← hh']; exact hy p₂ h2S
          have hmod1 : (p₁.val - M) % N = y.val := by
            have : ¬ p₁.val < M := by omega
            simpa [h', this, Fin.ext_iff] using hy1
          have hmod2 : (p₂.val - M) % N = y.val := by
            have : ¬ p₂.val < M := by omega
            simpa [h', this, Fin.ext_iff] using hy2
          have hdiv1 := hinj p₁ hp₁
          have hdiv2 := hinj p₂ hp₂
          simp only [hdiv1, hdiv2, ↓reduceDIte, Fin.mk.injEq] at heq
          have hsub_eq : p₁.val - M = p₂.val - M := by
            have e1 := Nat.div_add_mod (p₁.val - M) N
            have e2 := Nat.div_add_mod (p₂.val - M) N
            have hmul : N * ((p₁.val - M) / N) = N * ((p₂.val - M) / N) := congrArg (N * ·) heq
            omega
          ext; omega
        simpa using hcard_le
    have ha_le : a ≤ Sreal.card := by omega
    refine ⟨card_takeFinset ha_le, y, fun p hp => ?_⟩
    have hpReal : p ∈ Sreal := takeFinset_subset a Sreal hp
    simp only [Sreal, Finset.mem_filterMap, Finset.mem_attach, true_and, Subtype.exists] at hpReal
    obtain ⟨q, hqS, hqp⟩ := hpReal
    split_ifs at hqp with hqM
    simp only [Option.some.injEq] at hqp
    subst hqp
    have hyq : h' q = y := by rw [← hh']; exact hy q hqS
    simpa [h', hqM, h] using hyq

theorem isDepthBounded_pigeonPaddingReduction {a b M N : ℕ} (hab : a ≤ b) (hN : 0 < N) :
    (pigeonPaddingReduction (M := M) hab hN).IsDepthBounded 1 := by
  refine ⟨fun idx => ?_, fun S => by simp [pigeonPaddingReduction]⟩
  dsimp only [pigeonPaddingReduction]
  split_ifs <;> simp

/-- Helper: transport `pigeonRel t M₁ N` to `pigeonRel t M₂ N` when `M₁ = M₂`. -/
def pigeonRelCast {t M₁ M₂ N : ℕ} (hM : M₁ = M₂) (hN : 0 < N) :
    DTReduction (pigeonRel t M₁ N hN) (pigeonRel t M₂ N hN) :=
  hM ▸ DTReduction.id (pigeonRel t M₁ N hN)

theorem isDepthBounded_pigeonRelCast {t M₁ M₂ N : ℕ} (hM : M₁ = M₂) (hN : 0 < N) :
    (pigeonRelCast (t := t) hM hN).IsDepthBounded 1 := by
  subst hM
  exact DTReduction.isDepthBounded_id _

/-- Bounding `logSize` of a product. -/
theorem logSize_mul_le (A B : ℕ) :
    logSize (A * B) ≤ logSize A + logSize B := by
  unfold logSize
  rw [Nat.clog_le_iff_le_pow (by omega)]
  have hA : A + 2 ≤ 2 ^ Nat.clog 2 (A + 2) := Nat.le_pow_clog (by omega) (A + 2)
  have hB : B + 2 ≤ 2 ^ Nat.clog 2 (B + 2) := Nat.le_pow_clog (by omega) (B + 2)
  calc A * B + 2 ≤ (A + 2) * (B + 2) := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (A + 2) * 2 ^ Nat.clog 2 (B + 2) := Nat.mul_le_mul hA hB
    _ = 2 ^ (Nat.clog 2 (A + 2) + Nat.clog 2 (B + 2)) := (pow_add 2 _ _).symm

theorem logSize_two_pow_le (n : ℕ) : logSize (2 ^ n) ≤ n + 2 := by
  unfold logSize
  have h : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    omega
  calc Nat.clog 2 (2 ^ n + 2) ≤ Nat.clog 2 (2 ^ (n + 2)) := Nat.clog_mono_right 2 h
    _ = n + 2 := Nat.clog_pow 2 (n + 2) (by omega)

theorem le_logSize_two_pow_mul {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    n ≤ logSize (k * 2 ^ n) := by
  unfold logSize
  have h1 : 2 ^ n ≤ k * 2 ^ n + 2 := by
    have : 2 ^ n ≤ k * 2 ^ n := Nat.le_mul_of_pos_left _ hk
    omega
  calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
    _ ≤ Nat.clog 2 (k * 2 ^ n + 2) := Nat.clog_mono_right 2 h1

theorem logSize_tightPigeon_le {t : ℕ → ℕ} {C c : ℕ}
    (ht : ∀ n, t n ≤ C * n ^ c + C) (n : ℕ) :
    logSize (((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n)) ≤
      (C + 2) * (n + 1) ^ (c + 1) + (C + 6) := by
  have hbw : bitWidth (2 ^ n) ≤ n + 1 := by
    unfold bitWidth
    rw [Nat.clog_pow 2 n (by omega)]
    omega
  have h1 : logSize (((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n)) ≤
      logSize ((t n - 1) * 2 ^ n + 1) + logSize (bitWidth (2 ^ n)) :=
    logSize_mul_le _ _
  have htn : (t n - 1) * 2 ^ n + 1 ≤ (C * n ^ c + C + 1) * 2 ^ n := by
    have := ht n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsub : t n - 1 ≤ C * n ^ c + C := by omega
    calc (t n - 1) * 2 ^ n + 1 ≤ (C * n ^ c + C) * 2 ^ n + 2 ^ n := by
          exact Nat.add_le_add (Nat.mul_le_mul_right _ hsub) hpos
      _ = (C * n ^ c + C + 1) * 2 ^ n := by ring
  have h3 : logSize ((t n - 1) * 2 ^ n + 1) ≤
      logSize (C * n ^ c + C + 1) + logSize (2 ^ n) :=
    (logSize_mono htn).trans (logSize_mul_le _ _)
  have h4 : ∀ k, logSize k ≤ k + 1 := by
    intro k
    unfold logSize
    have hk : k + 2 ≤ 2 ^ (k + 1) := by
      induction k with
      | zero => decide
      | succ m ih =>
        rw [pow_succ']
        omega
    exact (Nat.clog_mono_right 2 hk).trans_eq (Nat.clog_pow 2 (k + 1) (by omega))
  have h5 := h4 (C * n ^ c + C + 1)
  have h6 := h4 (bitWidth (2 ^ n))
  have h7 := logSize_two_pow_le n
  have hpow : n ^ c ≤ (n + 1) ^ (c + 1) := by
    calc n ^ c ≤ (n + 1) ^ c := Nat.pow_le_pow_left (Nat.le_succ n) c
      _ ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ c)
  have hlin : n + 1 ≤ (n + 1) ^ (c + 1) :=
    le_self_pow₀ (Nat.succ_pos n) (Nat.succ_ne_zero c)
  nlinarith

theorem le_logSize_tightPigeon {t : ℕ → ℕ} (ht : ∀ n, 2 ≤ t n) (n : ℕ) :
    n ≤ logSize ((tightPigeonFamily t ht).inputLen n) := by
  dsimp only [tightPigeonFamily]
  have h1 : 2 ^ n ≤ ((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) := by
    have ht1 : 1 ≤ t n - 1 := by have := ht n; omega
    have hbw : 1 ≤ bitWidth (2 ^ n) := one_le_bitWidth _
    calc 2 ^ n = 1 * 2 ^ n := by ring
      _ ≤ (t n - 1) * 2 ^ n := Nat.mul_le_mul_right _ ht1
      _ ≤ (t n - 1) * 2 ^ n + 1 := Nat.le_succ _
      _ = ((t n - 1) * 2 ^ n + 1) * 1 := by ring
      _ ≤ ((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) := Nat.mul_le_mul_left _ hbw
  calc n = Nat.clog 2 (2 ^ n) := (Nat.clog_pow 2 n (by omega)).symm
    _ ≤ Nat.clog 2 (((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) + 2) :=
      Nat.clog_mono_right 2 (by omega)

/-- **Lemma `lem:hierarchy` (reduction level)**: if `a(n) ≤ b(n)` for all `n` and `b` is
polynomially bounded, then `tightPigeonFamily a` black-box reduces to `tightPigeonFamily b`. -/
theorem tightPigeonFamily_polyLogRed_of_le {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n) (hab : ∀ n, a n ≤ b n)
    (hb_poly : ∃ C c : ℕ, ∀ n, b n ≤ C * n ^ c + C) :
    PolyLogRed (tightPigeonFamily a ha) (tightPigeonFamily b hb) := by
  obtain ⟨C, c, hbp⟩ := hb_poly
  let K := (C + 2) * 2 ^ (c + 1) + (C + 6)
  refine ⟨K, c + 1, fun n => ⟨n, ?_, ?_, ?_⟩⟩
  · have hL : n ≤ logSize ((tightPigeonFamily a ha).inputLen n) := le_logSize_tightPigeon ha n
    have hL1 : 1 ≤ logSize ((tightPigeonFamily a ha).inputLen n) := one_le_logSize _
    have hup := logSize_tightPigeon_le hbp n
    have hn2L : n + 1 ≤ 2 * logSize ((tightPigeonFamily a ha).inputLen n) := by omega
    have hpow : (n + 1) ^ (c + 1) ≤
        2 ^ (c + 1) * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) := by
      calc (n + 1) ^ (c + 1)
          ≤ (2 * logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) :=
            Nat.pow_le_pow_left hn2L _
        _ = 2 ^ (c + 1) * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) :=
            Nat.mul_pow _ _ _
    have h1 : (C + 2) * (n + 1) ^ (c + 1) + (C + 6) ≤
        K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) + K := by
      have hm := Nat.mul_le_mul_left (C + 2) hpow
      have hK1 : (C + 2) * 2 ^ (c + 1) ≤ K := by dsimp [K]; omega
      have hK2 : C + 6 ≤ K := by dsimp [K]; omega
      calc (C + 2) * (n + 1) ^ (c + 1) + (C + 6)
          ≤ (C + 2) * (2 ^ (c + 1) * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1)) +
              (C + 6) := by omega
        _ = ((C + 2) * 2 ^ (c + 1)) * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) +
              (C + 6) := by ring
        _ ≤ K * (logSize ((tightPigeonFamily a ha).inputLen n)) ^ (c + 1) + K :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hK1) hK2
    exact hup.trans h1
  · exact (pigeonPaddingReduction (hab n) (Nat.two_pow_pos n)).comp
      (pigeonRelCast (by
        have ha1 := ha n; have hb1 := hb n; have hle := hab n
        have hsub : (a n - 1) + (b n - a n) = b n - 1 := by omega
        calc (a n - 1) * 2 ^ n + 1 + (b n - a n) * 2 ^ n
            = ((a n - 1) + (b n - a n)) * 2 ^ n + 1 := by ring
          _ = (b n - 1) * 2 ^ n + 1 := by rw [hsub]) (Nat.two_pow_pos n))
  · have hcomp := DTReduction.isDepthBounded_comp
      (isDepthBounded_pigeonPaddingReduction (M := (a n - 1) * 2 ^ n + 1) (hab n)
        (Nat.two_pow_pos n))
      (isDepthBounded_pigeonRelCast (t := b n) (by
        have ha1 := ha n; have hb1 := hb n; have hle := hab n
        have hsub : (a n - 1) + (b n - a n) = b n - 1 := by omega
        calc (a n - 1) * 2 ^ n + 1 + (b n - a n) * 2 ^ n
            = ((a n - 1) + (b n - a n)) * 2 ^ n + 1 := by ring
          _ = (b n - 1) * 2 ^ n + 1 := by rw [hsub]) (Nat.two_pow_pos n))
    have hK2 : 2 ≤ K := by dsimp [K]; omega
    exact ⟨fun j => (hcomp.1 j).trans (by omega), fun o => (hcomp.2 o).trans (by omega)⟩

/-- **Lemma `lem:hierarchy`**: `a-PPP^{dt} ⊆ b-PPP^{dt}` whenever `a(n) ≤ b(n)` for all `n`
(and `b` is polynomially bounded). -/
theorem tPPPdt_subset_of_le {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n) (hab : ∀ n, a n ≤ b n)
    (hb_poly : ∃ C c : ℕ, ∀ n, b n ≤ C * n ^ c + C) :
    tPPPdt a ha ⊆ tPPPdt b hb :=
  fun _ hR => polyLogRed_trans hR (tightPigeonFamily_polyLogRed_of_le ha hb hab hb_poly)

/-- **Lemma `lem:hierarchy` (constant step)**: `t-PPP^{dt} ⊆ (t + 1)-PPP^{dt}`. -/
theorem tPPPdt_subset_succ (t : ℕ) (ht : 2 ≤ t) :
    tPPPdt (fun _ => t) (fun _ => ht) ⊆
      tPPPdt (fun _ => t + 1) (fun _ => by omega) :=
  tPPPdt_subset_of_le _ _ (fun _ => Nat.le_succ t) ⟨t + 1, 0, fun _ => by simp⟩

/-- Restriction reduction from `t-Pigeon^{M₂}_N` to `t-Pigeon^{M₁}_N` when `M₁ ≤ M₂`. -/
def pigeonRestrictReduction {t M₁ M₂ N : ℕ} (hM : M₁ ≤ M₂) (hN : 0 < N) :
    DTReduction (pigeonRel t M₂ N hN) (pigeonRel t M₁ N hN) where
  f idx :=
    let pair := finProdFinEquiv.symm idx
    .node (finProdFinEquiv (Fin.castLE hM pair.1, pair.2)) (.leaf false) (.leaf true)
  g S := .leaf (S.map ⟨Fin.castLE hM, Fin.castLE_injective hM⟩)
  correct x S hS := by
    obtain ⟨hScard, y, hy⟩ := hS
    refine ⟨by simp [hScard], y, fun p hp => ?_⟩
    simp only [DecisionTree.eval_leaf, Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨q, hqS, rfl⟩ := hp
    have hq := hy q hqS
    unfold decodeMap at hq ⊢
    simpa [Equiv.symm_apply_apply, DecisionTree.eval_node] using hq

theorem isDepthBounded_pigeonRestrictReduction {t M₁ M₂ N : ℕ} (hM : M₁ ≤ M₂) (hN : 0 < N) :
    (pigeonRestrictReduction (t := t) hM hN).IsDepthBounded 1 :=
  ⟨fun _ => by simp [pigeonRestrictReduction], fun _ => by simp [pigeonRestrictReduction]⟩

/-- `t-PWPP^{dt} ⊆ t-PPP^{dt}` for every `t(n) ≥ 2`. -/
theorem tPWPPdt_subset_tPPPdt {t : ℕ → ℕ} (ht : ∀ n, 2 ≤ t n) :
    tPWPPdt t ht ⊆ tPPPdt t ht := by
  rintro R ⟨c, hc, hR⟩
  refine polyLogRed_trans hR ⟨2, 1, fun n => ⟨n, ?_, ?_, ?_⟩⟩
  · have hle : ((t n - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) ≤
        ((t n - 1 + c) * 2 ^ n) * bitWidth (2 ^ n) := by
      apply Nat.mul_le_mul_right
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : (t n - 1) * 2 ^ n + 1 ≤ (t n - 1) * 2 ^ n + c * 2 ^ n :=
        Nat.add_le_add_left (le_trans hpos (Nat.le_mul_of_pos_left _ hc)) _
      simpa [Nat.add_mul] using h1
    have hmon := logSize_mono hle
    have h1 := one_le_logSize ((weakPigeonFamily t ht c hc).inputLen n)
    dsimp only [tightPigeonFamily, weakPigeonFamily] at hmon ⊢
    simp only [pow_one]
    omega
  · exact pigeonRestrictReduction (by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h1 : (t n - 1) * 2 ^ n + 1 ≤ (t n - 1) * 2 ^ n + c * 2 ^ n :=
        Nat.add_le_add_left (le_trans hpos (Nat.le_mul_of_pos_left _ hc)) _
      simpa [Nat.add_mul] using h1) (Nat.two_pow_pos n)
  · have hdb := isDepthBounded_pigeonRestrictReduction (t := t n)
      (M₁ := (t n - 1) * 2 ^ n + 1) (M₂ := (t n - 1 + c) * 2 ^ n) (by
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h1 : (t n - 1) * 2 ^ n + 1 ≤ (t n - 1) * 2 ^ n + c * 2 ^ n :=
          Nat.add_le_add_left (le_trans hpos (Nat.le_mul_of_pos_left _ hc)) _
        simpa [Nat.add_mul] using h1) (Nat.two_pow_pos n)
    exact ⟨fun j => (hdb.1 j).trans (by omega), fun o => (hdb.2 o).trans (by omega)⟩

/-- `a-PWPP^{dt} ⊆ b-PWPP^{dt}` whenever `a(n) ≤ b(n)` and `b` is polynomially bounded
(Remark after Lemma `lem:hierarchy`). -/
theorem tPWPPdt_subset_of_le {a b : ℕ → ℕ}
    (ha : ∀ n, 2 ≤ a n) (hb : ∀ n, 2 ≤ b n) (hab : ∀ n, a n ≤ b n)
    (hb_poly : ∃ C c : ℕ, ∀ n, b n ≤ C * n ^ c + C) :
    tPWPPdt a ha ⊆ tPWPPdt b hb := by
  rintro R ⟨k, hk, hR⟩
  refine ⟨k, hk, polyLogRed_trans hR ?_⟩
  obtain ⟨C, c, hbp⟩ := hb_poly
  let K := (C + k + 2) * 2 ^ (c + 1) + (C + k + 8)
  refine ⟨K, c + 1, fun n => ⟨n, ?_, ?_, ?_⟩⟩
  · have hL : n ≤ logSize ((weakPigeonFamily a ha k hk).inputLen n) := by
      dsimp only [weakPigeonFamily]
      have h1 : 2 ^ n ≤ ((a n - 1 + k) * 2 ^ n) * bitWidth (2 ^ n) := by
        have hpos : 1 ≤ a n - 1 + k := by omega
        have hbw : 1 ≤ bitWidth (2 ^ n) := one_le_bitWidth _
        calc 2 ^ n = (1 * 2 ^ n) * 1 := by ring
          _ ≤ ((a n - 1 + k) * 2 ^ n) * bitWidth (2 ^ n) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hpos) hbw
      exact (Nat.clog_pow 2 n (by omega)).symm.le.trans (Nat.clog_mono_right 2 (by omega))
    have hL1 : 1 ≤ logSize ((weakPigeonFamily a ha k hk).inputLen n) := one_le_logSize _
    have hup : logSize ((weakPigeonFamily b hb k hk).inputLen n) ≤
        (C + k + 2) * (n + 1) ^ (c + 1) + (C + k + 6) := by
      have hbp' : ∀ m, b m + k ≤ (C + k) * m ^ c + (C + k) := by
        intro m
        have hm := hbp m
        have hpow : 0 ≤ k * m ^ c := Nat.zero_le _
        have : C * m ^ c + C + k ≤ (C + k) * m ^ c + (C + k) := by nlinarith
        omega
      have hle : ((b n - 1 + k) * 2 ^ n) * bitWidth (2 ^ n) ≤
          (((b n + k) - 1) * 2 ^ n + 1) * bitWidth (2 ^ n) := by
        apply Nat.mul_le_mul_right
        have hb1 := hb n
        have heq : b n - 1 + k = b n + k - 1 := by omega
        rw [heq]; exact Nat.le_succ _
      exact (logSize_mono hle).trans (logSize_tightPigeon_le hbp' n)
    have hn2L : n + 1 ≤ 2 * logSize ((weakPigeonFamily a ha k hk).inputLen n) := by omega
    have hpow : (n + 1) ^ (c + 1) ≤
        2 ^ (c + 1) * (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) := by
      calc (n + 1) ^ (c + 1)
          ≤ (2 * logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) :=
            Nat.pow_le_pow_left hn2L _
        _ = 2 ^ (c + 1) * (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) :=
            Nat.mul_pow _ _ _
    have hm := Nat.mul_le_mul_left (C + k + 2) hpow
    have hK1 : (C + k + 2) * 2 ^ (c + 1) ≤ K := by dsimp [K]; omega
    have hK2 : C + k + 6 ≤ K := by dsimp [K]; omega
    have hfin : (C + k + 2) * (n + 1) ^ (c + 1) + (C + k + 6) ≤
        K * (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) + K := by
      calc (C + k + 2) * (n + 1) ^ (c + 1) + (C + k + 6)
          ≤ (C + k + 2) * (2 ^ (c + 1) *
              (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1)) + (C + k + 6) := by
            omega
        _ = ((C + k + 2) * 2 ^ (c + 1)) *
              (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) + (C + k + 6) := by
            ring
        _ ≤ K * (logSize ((weakPigeonFamily a ha k hk).inputLen n)) ^ (c + 1) + K :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hK1) hK2
    exact hup.trans hfin
  · exact (pigeonPaddingReduction (hab n) (Nat.two_pow_pos n)).comp
      (pigeonRelCast (by
        have ha1 := ha n; have hb1 := hb n; have hle := hab n
        have hsub : (a n - 1 + k) + (b n - a n) = b n - 1 + k := by omega
        calc (a n - 1 + k) * 2 ^ n + (b n - a n) * 2 ^ n
            = ((a n - 1 + k) + (b n - a n)) * 2 ^ n := by ring
          _ = (b n - 1 + k) * 2 ^ n := by rw [hsub]) (Nat.two_pow_pos n))
  · have hcomp := DTReduction.isDepthBounded_comp
      (isDepthBounded_pigeonPaddingReduction (M := (a n - 1 + k) * 2 ^ n) (hab n)
        (Nat.two_pow_pos n))
      (isDepthBounded_pigeonRelCast (t := b n) (by
        have ha1 := ha n; have hb1 := hb n; have hle := hab n
        have hsub : (a n - 1 + k) + (b n - a n) = b n - 1 + k := by omega
        calc (a n - 1 + k) * 2 ^ n + (b n - a n) * 2 ^ n
            = ((a n - 1 + k) + (b n - a n)) * 2 ^ n := by ring
          _ = (b n - 1 + k) * 2 ^ n := by rw [hsub]) (Nat.two_pow_pos n))
    have hK2 : 2 ≤ K := by dsimp [K]; omega
    exact ⟨fun j => (hcomp.1 j).trans (by omega), fun o => (hcomp.2 o).trans (by omega)⟩

/-- Helper lemma: `bitWidth (2 ^ n) = max 1 n`. -/
theorem bitWidth_two_pow (n : ℕ) : bitWidth (2 ^ n) = max 1 n := by
  unfold bitWidth
  rw [Nat.clog_pow 2 n (by omega)]

end Papers.arxiv_2401_12604
