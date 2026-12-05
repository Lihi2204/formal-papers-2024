module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaesun Shin, Eunjoo Jeon, Taewon Cho,
   Namkyeong Cho, Youngjune Gwon, "Line Graph Vietoris-Rips Persistence Diagram for Topological
   Graph Representation Learning", arXiv:2412.17468 (v1), https://arxiv.org/abs/2412.17468v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

import Papers.arxiv_2412_17468.MultisetIntegration
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weisfeiler-Lehman Hierarchy and GNN Expressivity (`1-WL`, `3-WL`, `2-FWL`, GIN, PPGN)

This module formalizes the Weisfeiler-Lehman color-refinement hierarchy (`1-WL`, `3-WL`, and
`2-FWL`) and the Weisfeiler-Lehman simulation theorems for Graph Isomorphism Networks (`GIN`)
and Provably Powerful Graph Networks (`PPGN`) from Shin, Jeon, Cho, Cho, and Gwon (*Line Graph
Vietoris-Rips Persistence Diagram for Topological Graph Representation Learning*,
`arXiv:2412.17468v1`), under standard Lean axioms.

## Main declarations

- **Weisfeiler-Lehman hierarchy (`1-WL`, `3-WL`, `2-FWL`)**:
  `OneWLColorType`, `oneWLColor`, `oneWLHist`, `oneWLColor_satisfiesDegreeAssumption`,
  `ThreeWLInit`, `ThreeWLColorType`, `threeWLColor`, `threeWLHist`,
  `TwoFWLInit`, `TwoFWLColorType`, `twoFWLColor`, `twoFWLHist`,
  `twoFWLFlip`, `threeWLOfTwoFWL`, `twoFWL_refines_threeWL`.
- **GIN and PPGN architectures and WL simulation**:
  `GINNet`, `encGIN`, `ginGraphPool`, `exists_ginNet_simulates_oneWL`,
  `PPGNNet`, `ppgnInitVec`, `encPPGN`, `ppgnGraphPool`, `exists_ppgnNet_simulates_twoFWL`.

## Source correspondence

From `main.tex` (`arXiv:2412.17468v1`):

- `\label{subsection:higher}`: `OneWLColorType`, `oneWLColor`, `oneWLHist`, `ThreeWLColorType`,
  `threeWLColor`, `threeWLHist`, `TwoFWLColorType`, `twoFWLColor`, `twoFWLHist`,
  `twoFWL_refines_threeWL`.
- Section 2.2 (`Graph Neural Network`): `GINNet`, `ginGraphPool`, `exists_ginNet_simulates_oneWL`.
- Section 6.2–6.3:
  `encGIN`, `PPGNNet`, `ppgnInitVec`, `encPPGN`, `ppgnGraphPool`,
  `exists_ppgnNet_simulates_twoFWL`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2412_17468

/-! ### Section 1: Weisfeiler-Lehman Hierarchy (`1-WL`, `3-WL`, `2-FWL`) -/

section WLHierarchy

/-- Color universe at round `t` of the `1-WL` color refinement algorithm over `α`. -/
def OneWLColorType (α : Type*) : ℕ → Type _
  | 0 => α
  | t + 1 => OneWLColorType α t × Multiset (OneWLColorType α t)

@[simp, grind =] lemma OneWLColorType_zero (α : Type*) : OneWLColorType α 0 = α := rfl
@[simp, grind =] lemma OneWLColorType_succ (α : Type*) (t : ℕ) :
    OneWLColorType α (t + 1) = (OneWLColorType α t × Multiset (OneWLColorType α t)) := rfl

/-- `t`-round `1-WL` node coloring of a finite simple graph `G` from `x₀ : V → α`. -/
def oneWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → α) : (t : ℕ) → V → OneWLColorType α t
  | 0, v => x₀ v
  | t + 1, v => (oneWLColor G x₀ t v, (G.neighborFinset v).val.map (oneWLColor G x₀ t))

lemma oneWLColor_def {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → α) (t : ℕ) :
    oneWLColor G x₀ t = match t with
      | 0 => x₀
      | t' + 1 => fun v ↦
        (oneWLColor G x₀ t' v, (G.neighborFinset v).val.map (oneWLColor G x₀ t')) := by
  cases t <;> rfl

@[simp, grind =] lemma oneWLColor_zero {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x₀ : V → α) (v : V) : oneWLColor G x₀ 0 v = x₀ v := rfl

@[simp, grind =] lemma oneWLColor_succ {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x₀ : V → α) (t : ℕ) (v : V) :
    oneWLColor G x₀ (t + 1) v =
      (oneWLColor G x₀ t v, (G.neighborFinset v).val.map (oneWLColor G x₀ t)) := rfl

/-- Graph-level multiset histogram of `t`-round `1-WL` node colors. -/
def oneWLHist {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → α) (t : ℕ) : Multiset (OneWLColorType α t) :=
  Finset.univ.val.map (oneWLColor G x₀ t)

lemma oneWLHist_def {V α : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → α) (t : ℕ) : oneWLHist G x₀ t = Finset.univ.val.map (oneWLColor G x₀ t) := rfl

/-- For every `1 ≤ t`, `t`-round `1-WL` coloring satisfies the Degree Assumption across any pair
of finite simple graphs. -/
theorem oneWLColor_satisfiesDegreeAssumption {V W α : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
    (x₀ : V → α) (y₀ : W → α) {t : ℕ} (ht : 1 ≤ t) (u : V) (v : W)
    (hcol : oneWLColor G x₀ t u = oneWLColor H y₀ t v) : G.degree u = H.degree v := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  have h2 := congrArg Prod.snd hcol
  simp only [oneWLColor_succ] at h2
  simpa only [Multiset.card_map, Finset.card_val, SimpleGraph.card_neighborFinset_eq_degree]
    using congrArg Multiset.card h2

/-- Initial `3`-tuple isomorphism type in `3-WL` over initial vertex color type `α`. -/
abbrev ThreeWLInit (α : Type*) : Type _ :=
  (Fin 3 → Fin 3 → Prop) × (Fin 3 → Fin 3 → Prop) × (Fin 3 → α)

/-- Color universe at round `t` of the `3-WL` tuple refinement algorithm. -/
def ThreeWLColorType (α : Type*) : ℕ → Type _
  | 0 => ThreeWLInit α
  | t + 1 => ThreeWLColorType α t × (Fin 3 → Multiset (ThreeWLColorType α t))

@[simp, grind =] lemma ThreeWLColorType_zero (α : Type*) :
    ThreeWLColorType α 0 = ThreeWLInit α := rfl
@[simp, grind =] lemma ThreeWLColorType_succ (α : Type*) (t : ℕ) :
    ThreeWLColorType α (t + 1) =
      (ThreeWLColorType α t × (Fin 3 → Multiset (ThreeWLColorType α t))) := rfl

/-- `t`-round `3-WL` coloring on `3`-tuples `Fin 3 → V` of a finite simple graph `G`. -/
def threeWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) :
    (t : ℕ) → (Fin 3 → V) → ThreeWLColorType α t
  | 0, v => (fun i j ↦ v i = v j, fun i j ↦ G.Adj (v i) (v j), fun i ↦ x₀ (v i))
  | t + 1, v =>
    (threeWLColor G x₀ t v,
      fun j : Fin 3 ↦ Finset.univ.val.map (fun u ↦ threeWLColor G x₀ t (Function.update v j u)))

@[simp, grind =] lemma threeWLColor_zero {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (x₀ : V → α) (v : Fin 3 → V) :
    threeWLColor G x₀ 0 v =
      (fun i j ↦ v i = v j, fun i j ↦ G.Adj (v i) (v j), fun i ↦ x₀ (v i)) := rfl

@[simp, grind =] lemma threeWLColor_succ {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (x₀ : V → α) (t : ℕ) (v : Fin 3 → V) :
    threeWLColor G x₀ (t + 1) v =
      (threeWLColor G x₀ t v, fun j : Fin 3 ↦
        Finset.univ.val.map (fun u ↦ threeWLColor G x₀ t (Function.update v j u))) := rfl

/-- Graph-level multiset histogram of `t`-round `3-WL` `3`-tuple colors. -/
def threeWLHist {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) (t : ℕ) :
    Multiset (ThreeWLColorType α t) :=
  Finset.univ.val.map (threeWLColor G x₀ t)

lemma threeWLHist_def {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) (t : ℕ) :
    threeWLHist G x₀ t = Finset.univ.val.map (threeWLColor G x₀ t) := rfl

/-- Initial ordered-pair isomorphism type in `2-FWL` over initial vertex color type `α`. -/
abbrev TwoFWLInit (α : Type*) : Type _ := Prop × Prop × α × α

/-- Color universe at round `t` of the folklore `2-FWL` pair refinement algorithm. -/
def TwoFWLColorType (α : Type*) : ℕ → Type _
  | 0 => TwoFWLInit α
  | t + 1 => TwoFWLColorType α t × Multiset (TwoFWLColorType α t × TwoFWLColorType α t)

@[simp, grind =] lemma TwoFWLColorType_zero (α : Type*) :
    TwoFWLColorType α 0 = TwoFWLInit α := rfl
@[simp, grind =] lemma TwoFWLColorType_succ (α : Type*) (t : ℕ) :
    TwoFWLColorType α (t + 1) =
      (TwoFWLColorType α t × Multiset (TwoFWLColorType α t × TwoFWLColorType α t)) := rfl

/-- `t`-round folklore `2-FWL` coloring on ordered vertex pairs `V × V`. -/
def twoFWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) :
    (t : ℕ) → V × V → TwoFWLColorType α t
  | 0, p => (p.1 = p.2, G.Adj p.1 p.2, x₀ p.1, x₀ p.2)
  | t + 1, p =>
    (twoFWLColor G x₀ t p,
      Finset.univ.val.map (fun w ↦ (twoFWLColor G x₀ t (p.1, w), twoFWLColor G x₀ t (w, p.2))))

@[simp, grind =] lemma twoFWLColor_zero {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (x₀ : V → α) (p : V × V) :
    twoFWLColor G x₀ 0 p = (p.1 = p.2, G.Adj p.1 p.2, x₀ p.1, x₀ p.2) := rfl

@[simp, grind =] lemma twoFWLColor_succ {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (x₀ : V → α) (t : ℕ) (p : V × V) :
    twoFWLColor G x₀ (t + 1) p = (twoFWLColor G x₀ t p,
      Finset.univ.val.map (fun w ↦ (twoFWLColor G x₀ t (p.1, w), twoFWLColor G x₀ t (w, p.2)))) :=
  rfl

/-- Graph-level multiset histogram of `t`-round `2-FWL` ordered-pair colors. -/
def twoFWLHist {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) (t : ℕ) :
    Multiset (TwoFWLColorType α t) :=
  Finset.univ.val.map (twoFWLColor G x₀ t)

lemma twoFWLHist_def {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α) (t : ℕ) :
    twoFWLHist G x₀ t = Finset.univ.val.map (twoFWLColor G x₀ t) := rfl

/-- Canonical transpose involution on `t`-round `2-FWL` colors corresponding to swapping `(u, v)`
to `(v, u)`. -/
def twoFWLFlip (α : Type*) : (t : ℕ) → TwoFWLColorType α t → TwoFWLColorType α t
  | 0, c => (c.1, c.2.1, c.2.2.2, c.2.2.1)
  | t + 1, c =>
    (twoFWLFlip α t c.1, c.2.map (fun q ↦ (twoFWLFlip α t q.2, twoFWLFlip α t q.1)))

@[simp, grind =] lemma twoFWLFlip_involutive (α : Type*) (t : ℕ) (c : TwoFWLColorType α t) :
    twoFWLFlip α t (twoFWLFlip α t c) = c := by
  induction t with
  | zero => rcases c with ⟨_, _, _, _⟩; rfl
  | succ t ih =>
    rcases c with ⟨c₁, M⟩
    simp only [twoFWLFlip, ih, Multiset.map_map, Function.comp_apply]
    congr 1; conv_rhs => rw [← Multiset.map_id M]
    exact Multiset.map_congr rfl fun ⟨_, _⟩ _ ↦ rfl

/-- Transpose equivariance of `twoFWLColor`: flipping the color of `(u, v)` yields the color of
`(v, u)`. -/
theorem twoFWLFlip_twoFWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α)
    (t : ℕ) (u v : V) :
    twoFWLFlip α t (twoFWLColor G x₀ t (u, v)) = twoFWLColor G x₀ t (v, u) := by
  induction t generalizing u v with
  | zero =>
    simp only [twoFWLColor_zero, twoFWLFlip]
    exact Prod.ext (propext eq_comm) (Prod.ext (propext (G.adj_comm u v)) rfl)
  | succ t ih =>
    simp only [twoFWLColor_succ, twoFWLFlip, ih, Multiset.map_map, Function.comp_apply]; rfl

/-- Transpose invariance of `2-FWL` color equality across graphs. -/
theorem twoFWLColor_swap_iff {V W α : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x₀ : V → α) (y₀ : W → α)
    (t : ℕ) (u v : V) (u' v' : W) :
    twoFWLColor G x₀ t (u, v) = twoFWLColor H y₀ t (u', v') ↔
      twoFWLColor G x₀ t (v, u) = twoFWLColor H y₀ t (v', u') := by
  constructor <;> intro h
  · rw [← twoFWLFlip_twoFWLColor G x₀ t u v, ← twoFWLFlip_twoFWLColor H y₀ t u' v', h]
  · rw [← twoFWLFlip_twoFWLColor G x₀ t v u, ← twoFWLFlip_twoFWLColor H y₀ t v' u', h]

/-- Base-case reconstruction of an initial `3-WL` tuple isomorphism type from its three ordered
pair isomorphism types. -/
def threeWLInitOfTwoFWL {α : Type*} (c₀₁ c₁₂ c₀₂ : TwoFWLInit α) : ThreeWLInit α :=
  (fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 | 2, 2 => True | 0, 1 | 1, 0 => c₀₁.1 | 1, 2 | 2, 1 => c₁₂.1 | _, _ => c₀₂.1,
   fun i j ↦ match i.1, j.1 with
    | 0, 0 | 1, 1 | 2, 2 => False
    | 0, 1 | 1, 0 => c₀₁.2.1 | 1, 2 | 2, 1 => c₁₂.2.1 | _, _ => c₀₂.2.1,
   ![c₀₁.2.2.1, c₀₁.2.2.2, c₁₂.2.2.2])

/-- Reconstructs the `t`-round `3-WL` color of a `3`-tuple `(v 0, v 1, v 2)` from the `t`-round
`2-FWL` colors of its three ordered projections `(v 0, v 1)`, `(v 1, v 2)`, and `(v 0, v 2)`. -/
def threeWLOfTwoFWL (α : Type*) :
    (t : ℕ) → TwoFWLColorType α t × TwoFWLColorType α t × TwoFWLColorType α t →
      ThreeWLColorType α t
  | 0, (c₀₁, c₁₂, c₀₂) => threeWLInitOfTwoFWL c₀₁ c₁₂ c₀₂
  | t + 1, (c₀₁, c₁₂, c₀₂) =>
    (threeWLOfTwoFWL α t (c₀₁.1, c₁₂.1, c₀₂.1),
      fun j : Fin 3 ↦ match j.1 with
        | 0 => c₁₂.2.map (fun q ↦ threeWLOfTwoFWL α t (twoFWLFlip α t q.1, c₁₂.1, q.2))
        | 1 => c₀₂.2.map (fun q ↦ threeWLOfTwoFWL α t (q.1, q.2, c₀₂.1))
        | _ => c₀₁.2.map (fun q ↦ threeWLOfTwoFWL α t (c₀₁.1, twoFWLFlip α t q.2, q.1)))

/-- Pointwise reconstruction theorem: `threeWLOfTwoFWL` recovers `threeWLColor G x₀ t v`
from the `t`-round `2-FWL` colors of `(v 0, v 1)`, `(v 1, v 2)`, and `(v 0, v 2)`. -/
theorem threeWLOfTwoFWL_apply {V α : Type*} [Fintype V] (G : SimpleGraph V) (x₀ : V → α)
    (t : ℕ) (v : Fin 3 → V) :
    threeWLOfTwoFWL α t
      (twoFWLColor G x₀ t (v 0, v 1), twoFWLColor G x₀ t (v 1, v 2),
        twoFWLColor G x₀ t (v 0, v 2)) = threeWLColor G x₀ t v := by
  induction t generalizing v with
  | zero =>
    simp only [twoFWLColor_zero, threeWLOfTwoFWL, threeWLInitOfTwoFWL, threeWLColor_zero]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, eq_iff_iff] <;> exact eq_comm
    · funext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, SimpleGraph.irrefl] <;>
        exact propext (G.adj_comm _ _)
    · funext i; fin_cases i <;> rfl
  | succ t ih =>
    simp only [twoFWLColor_succ, threeWLOfTwoFWL, threeWLColor_succ]
    refine Prod.ext (ih v) (funext fun j ↦ ?_)
    fin_cases j
    · simp only [Fin.zero_eta, Multiset.map_map, Function.comp_apply]
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      rw [twoFWLFlip_twoFWLColor, show Function.update v 0 u = ![u, v 1, v 2] by
        funext i; fin_cases i <;> rfl]; exact ih ![u, v 1, v 2]
    · simp only [Fin.mk_one, Multiset.map_map, Function.comp_apply]
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      rw [show Function.update v 1 u = ![v 0, u, v 2] by funext i; fin_cases i <;> rfl]
      exact ih ![v 0, u, v 2]
    · simp only [Fin.reduceFinMk, Multiset.map_map, Function.comp_apply]
      refine Multiset.map_congr rfl fun u _ ↦ ?_
      rw [twoFWLFlip_twoFWLColor, show Function.update v 2 u = ![v 0, v 1, u] by
        funext i; fin_cases i <;> rfl]; exact ih ![v 0, v 1, u]

/-- Extracts the `t`-round `3-WL` histogram from the `(t + 1)`-round `2-FWL` histogram. -/
def threeWLHistFromTwoFWL (α : Type*) (t : ℕ)
    (h : Multiset (TwoFWLColorType α (t + 1))) : Multiset (ThreeWLColorType α t) :=
  h.bind (fun p ↦ p.2.map (fun q ↦ threeWLOfTwoFWL α t (q.1, q.2, p.1)))

theorem threeWLHistFromTwoFWL_twoFWLHist {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (x₀ : V → α) (t : ℕ) :
    threeWLHistFromTwoFWL α t (twoFWLHist G x₀ (t + 1)) = threeWLHist G x₀ t := by
  classical
  simp only [threeWLHistFromTwoFWL, twoFWLHist_def, Multiset.bind_map, twoFWLColor_succ,
    Multiset.map_map, Function.comp_apply, threeWLHist_def]
  have hrew : ∀ p : V × V, (Finset.univ.val.map (fun w : V ↦
      threeWLOfTwoFWL α t (twoFWLColor G x₀ t (p.1, w), twoFWLColor G x₀ t (w, p.2),
        twoFWLColor G x₀ t p))) =
      Finset.univ.val.map (fun w : V ↦ threeWLColor G x₀ t ![p.1, w, p.2]) := fun p ↦
    Multiset.map_congr rfl fun w _ ↦ threeWLOfTwoFWL_apply G x₀ t ![p.1, w, p.2]
  simp_rw [hrew]
  let e : (V × V) × V ≃ (Fin 3 → V) :=
    { toFun := fun q ↦ ![q.1.1, q.2, q.1.2], invFun := fun v ↦ ((v 0, v 2), v 1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun v ↦ by funext i; fin_cases i <;> rfl }
  have huniv_eq : (Finset.univ : Finset (Fin 3 → V)).val =
      (Finset.univ : Finset ((V × V) × V)).val.map e := by
    have hm : (Finset.univ : Finset ((V × V) × V)).map e.toEmbedding = Finset.univ :=
      Finset.map_univ_equiv e
    rw [← hm, Finset.map_val]; rfl
  rw [huniv_eq, Multiset.map_map, show (Finset.univ : Finset ((V × V) × V)).val =
    (Finset.univ : Finset (V × V)).val ×ˢ (Finset.univ : Finset V).val by
    rw [← Finset.univ_product_univ, Finset.product_val]]
  induction (Finset.univ : Finset (V × V)).val using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    simp only [Multiset.cons_bind, Multiset.cons_product, Multiset.map_add, Multiset.map_map,
      Function.comp_apply, ih, e]; rfl

/-- `2-FWL` refines `3-WL`: equality of `(t + 1)`-round `2-FWL` histograms implies equality of
`t`-round `3-WL` histograms. -/
theorem twoFWL_refines_threeWL {V W α : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (x₀ : V → α) (y₀ : W → α) (t : ℕ)
    (h : twoFWLHist G x₀ (t + 1) = twoFWLHist H y₀ (t + 1)) :
    threeWLHist G x₀ t = threeWLHist H y₀ t := by
  rw [← threeWLHistFromTwoFWL_twoFWLHist G x₀ t, ← threeWLHistFromTwoFWL_twoFWLHist H y₀ t, h]

end WLHierarchy

/-! ### Section 2: GIN and PPGN Architectures and WL Simulation Theorems -/

section GINAndPPGN

private lemma multiset_map_pow_cast {ι : Type*} [Fintype ι] (base : ℕ) (c : ι → ℕ) :
    (((Finset.univ.val.map c).map (fun n ↦ base ^ n)).sum : ℝ) = ∑ x : ι, (base : ℝ) ^ (c x) := by
  suffices h : ∀ M : Multiset ι,
      (((M.map c).map (fun n ↦ base ^ n)).sum : ℝ) = (M.map (fun x ↦ (base : ℝ) ^ (c x))).sum from
    h Finset.univ.val
  intro M; induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_pow, ih]

private lemma fintype_sum_prod {U : Type*} [Fintype U] (f : U × U → ℝ) :
    (∑ a : U, ∑ b : U, f (a, b)) = ∑ q : U × U, f q := by
  rw [← Finset.sum_coe_sort (Finset.univ : Finset (U × U))]
  have hprod : (Finset.univ : Finset (U × U)) = Finset.univ ×ˢ Finset.univ :=
    Finset.univ_product_univ.symm
  rw [Finset.sum_coe_sort, hprod, Finset.sum_product]

private lemma approx_pow_point_inj {base : ℕ} (hbase : 2 ≤ base) {δ : ℝ} (hδ : 2 * δ < 1)
    {a₁ a₂ : ℕ} {y₁ y₂ : ℝ} (hy₁ : |y₁ - (base : ℝ) ^ a₁| ≤ δ)
    (hy₂ : |y₂ - (base : ℝ) ^ a₂| ≤ δ) (heq : y₁ = y₂) : a₁ = a₂ := by
  subst heq
  have htri : |(base : ℝ) ^ a₁ - (base : ℝ) ^ a₂| ≤
      |y₁ - (base : ℝ) ^ a₁| + |y₁ - (base : ℝ) ^ a₂| := by
    calc |(base : ℝ) ^ a₁ - (base : ℝ) ^ a₂|
      _ = |((base : ℝ) ^ a₁ - y₁) + (y₁ - (base : ℝ) ^ a₂)| := by ring_nf
      _ ≤ |(base : ℝ) ^ a₁ - y₁| + |y₁ - (base : ℝ) ^ a₂| := abs_add_le _ _
      _ = |y₁ - (base : ℝ) ^ a₁| + |y₁ - (base : ℝ) ^ a₂| := by rw [abs_sub_comm]
  have hlt1 : |((base ^ a₁ : ℕ) : ℝ) - ((base ^ a₂ : ℕ) : ℝ)| < 1 := by push_cast; linarith
  rcases abs_lt.mp hlt1 with ⟨hL, hR⟩
  have hnat : base ^ a₁ = base ^ a₂ := by
    rcases lt_trichotomy (base ^ a₁) (base ^ a₂) with hlt | heq' | hgt
    · have : ((base ^ a₁ : ℕ) : ℝ) + 1 ≤ ((base ^ a₂ : ℕ) : ℝ) := by exact_mod_cast hlt
      linarith
    · exact heq'
    · have : ((base ^ a₂ : ℕ) : ℝ) + 1 ≤ ((base ^ a₁ : ℕ) : ℝ) := by exact_mod_cast hgt
      linarith
  exact Nat.pow_right_injective (by omega) hnat

private lemma approx_pow_sum_distinguishes {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {base : ℕ} (hbase : 2 ≤ base) (hcard₁ : Fintype.card ι₁ < base)
    (hcard₂ : Fintype.card ι₂ < base) {δ : ℝ}
    (hδ : ((Fintype.card ι₁ : ℝ) + Fintype.card ι₂) * δ < 1)
    (c₁ : ι₁ → ℕ) (c₂ : ι₂ → ℕ) (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ)
    (hf₁ : ∀ x, |f₁ x - (base : ℝ) ^ (c₁ x)| ≤ δ) (hf₂ : ∀ y, |f₂ y - (base : ℝ) ^ (c₂ y)| ≤ δ)
    (hne : Finset.univ.val.map c₁ ≠ Finset.univ.val.map c₂) : ∑ x : ι₁, f₁ x ≠ ∑ y : ι₂, f₂ y := by
  let N₁ : ℕ := ((Finset.univ.val.map c₁).map (fun n ↦ base ^ n)).sum
  let N₂ : ℕ := ((Finset.univ.val.map c₂).map (fun n ↦ base ^ n)).sum
  have herr₁ : |∑ x : ι₁, f₁ x - (N₁ : ℝ)| ≤ (Fintype.card ι₁ : ℝ) * δ := by
    dsimp only [N₁]; rw [multiset_map_pow_cast base c₁, ← Finset.sum_sub_distrib]
    calc |∑ x : ι₁, (f₁ x - (base : ℝ) ^ c₁ x)|
      _ ≤ ∑ x : ι₁, |f₁ x - (base : ℝ) ^ c₁ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : ι₁, δ := Finset.sum_le_sum fun x _ ↦ hf₁ x
      _ = (Fintype.card ι₁ : ℝ) * δ := by simp
  have herr₂ : |∑ y : ι₂, f₂ y - (N₂ : ℝ)| ≤ (Fintype.card ι₂ : ℝ) * δ := by
    dsimp only [N₂]; rw [multiset_map_pow_cast base c₂, ← Finset.sum_sub_distrib]
    calc |∑ y : ι₂, (f₂ y - (base : ℝ) ^ c₂ y)|
      _ ≤ ∑ y : ι₂, |f₂ y - (base : ℝ) ^ c₂ y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y : ι₂, δ := Finset.sum_le_sum fun y _ ↦ hf₂ y
      _ = (Fintype.card ι₂ : ℝ) * δ := by simp
  have hN_ne : N₁ ≠ N₂ := fun hN ↦
    hne (multiset_pow_sum_injective hbase (by simpa using hcard₁) (by simpa using hcard₂) hN)
  have h1 : (1 : ℝ) ≤ |(N₁ : ℝ) - (N₂ : ℝ)| := by
    rcases lt_trichotomy N₁ N₂ with hlt | heq' | hgt
    · have : (N₁ : ℝ) + 1 ≤ (N₂ : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · exact False.elim (hN_ne heq')
    · have : (N₂ : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  intro heq
  have htri : |(N₁ : ℝ) - (N₂ : ℝ)| ≤
      |∑ x : ι₁, f₁ x - (N₁ : ℝ)| + |∑ y : ι₂, f₂ y - (N₂ : ℝ)| := by
    calc |(N₁ : ℝ) - (N₂ : ℝ)|
      _ = |((N₁ : ℝ) - ∑ x : ι₁, f₁ x) + (∑ y : ι₂, f₂ y - (N₂ : ℝ))| := by rw [heq]; ring_nf
      _ ≤ |(N₁ : ℝ) - ∑ x : ι₁, f₁ x| + |∑ y : ι₂, f₂ y - (N₂ : ℝ)| := abs_add_le _ _
      _ = |∑ x : ι₁, f₁ x - (N₁ : ℝ)| + |∑ y : ι₂, f₂ y - (N₂ : ℝ)| := by rw [abs_sub_comm]
  linarith

private lemma exact_pow_sum_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {base : ℕ} (hbase : 2 ≤ base) (hcard₁ : Fintype.card ι₁ < base)
    (hcard₂ : Fintype.card ι₂ < base) (c₁ : ι₁ → ℕ) (c₂ : ι₂ → ℕ) :
    (∑ x : ι₁, (base : ℝ) ^ (c₁ x) = ∑ y : ι₂, (base : ℝ) ^ (c₂ y)) ↔
      Finset.univ.val.map c₁ = Finset.univ.val.map c₂ := by
  refine ⟨fun heq ↦ ?_, fun hmap ↦ by
    rw [← multiset_map_pow_cast base c₁, ← multiset_map_pow_cast base c₂, hmap]⟩
  by_contra hne
  exact approx_pow_sum_distinguishes hbase hcard₁ hcard₂ (δ := 0) (by norm_num) c₁ c₂
    (fun x ↦ (base : ℝ) ^ c₁ x) (fun y ↦ (base : ℝ) ^ c₂ y)
    (fun _ ↦ by simp) (fun _ ↦ by simp) hne heq

/-- A Graph Isomorphism Network (GIN) of depth `depth` on `N`-dimensional node features,
consisting of an initial node map `mlp₀` and `depth` message-passing layers `(eps k, mlp k)`. -/
structure GINNet (N : ℕ) where
  /-- Number of message-passing rounds. -/
  depth : ℕ
  /-- Feature dimensions `[d₀, d₁, ..., d_depth]` across rounds. -/
  dims : Fin (depth + 1) → ℕ
  /-- Initial node feature transformation `ℝ^N → ℝ^{d₀}`. -/
  mlp₀ : (Fin N → ℝ) → (Fin (dims 0) → ℝ)
  /-- Learnable self-loop weight parameters `ε_k` at each layer `k`. -/
  eps : Fin depth → ℝ
  /-- Layer update maps `ℝ^{d_k} → ℝ^{d_{k+1}}`. -/
  mlp : ∀ k : Fin depth, (Fin (dims k.castSucc) → ℝ) → (Fin (dims k.succ) → ℝ)

namespace GINNet

/-- Output feature dimension `d_depth` of a `GINNet`. -/
def outDim {N : ℕ} (net : GINNet N) : ℕ := net.dims ⟨net.depth, Nat.lt_succ_self _⟩

lemma outDim_def {N : ℕ} (net : GINNet N) :
    net.outDim = net.dims ⟨net.depth, Nat.lt_succ_self _⟩ := rfl

/-- Node embeddings produced by `net` after `k ≤ net.depth` message-passing rounds. -/
def evalAt {N : ℕ} (net : GINNet N) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) :
    (k : ℕ) → (hk : k ≤ net.depth) → V → (Fin (net.dims ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _, v => net.mlp₀ (x₀ v)
  | k + 1, hk, v =>
    let prev := net.evalAt G x₀ k (Nat.le_of_lt hk)
    net.mlp ⟨k, hk⟩ ((1 + net.eps ⟨k, hk⟩) • prev v + ∑ w ∈ G.neighborFinset v, prev w)

@[simp, grind =] lemma evalAt_zero {N : ℕ} (net : GINNet N) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) (hk : 0 ≤ net.depth) (v : V) :
    net.evalAt G x₀ 0 hk v = net.mlp₀ (x₀ v) := rfl

@[simp, grind =] lemma evalAt_succ {N : ℕ} (net : GINNet N) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ)
    (k : ℕ) (hk : k + 1 ≤ net.depth) (v : V) :
    net.evalAt G x₀ (k + 1) hk v =
      net.mlp ⟨k, hk⟩
        ((1 + net.eps ⟨k, hk⟩) • net.evalAt G x₀ k (Nat.le_of_lt hk) v +
          ∑ w ∈ G.neighborFinset v, net.evalAt G x₀ k (Nat.le_of_lt hk) w) := rfl

/-- Final node embeddings `V → ℝ^{net.outDim}` produced by `net` after `net.depth` rounds. -/
def eval {N : ℕ} (net : GINNet N) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) : V → (Fin net.outDim → ℝ) :=
  net.evalAt G x₀ net.depth le_rfl

lemma eval_def {N : ℕ} (net : GINNet N) {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) :
    net.eval G x₀ = net.evalAt G x₀ net.depth le_rfl := rfl

end GINNet

/-- Node coloring extractor `ENC` for GIN (`ENC(Y) = Y`). -/
def encGIN {V α : Type*} (Y : V → α) : V → α := id Y

lemma encGIN_def {V α : Type*} (Y : V → α) : encGIN Y = id Y := rfl
@[simp, grind =] lemma encGIN_apply {V α : Type*} (Y : V → α) (v : V) : encGIN Y v = Y v := rfl

/-- Summed graph-level readout pooling of a `GINNet`. -/
def ginGraphPool {N : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (net : GINNet N) (x₀ : V → Fin N → ℝ) :
    Fin net.outDim → ℝ :=
  ∑ v : V, net.eval G x₀ v

lemma ginGraphPool_def {N : ℕ} {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (net : GINNet N) (x₀ : V → Fin N → ℝ) :
    ginGraphPool G net x₀ = ∑ v : V, net.eval G x₀ v := rfl

private lemma nat_add_nat_mul_sqrt_two_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : (a₁ : ℝ) + (b₁ : ℝ) * Real.sqrt 2 = (a₂ : ℝ) + (b₂ : ℝ) * Real.sqrt 2) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by
    by_contra hne
    have hsub : (b₁ : ℝ) - (b₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    exact irrational_sqrt_two ⟨((a₂ : ℚ) - (a₁ : ℚ)) / ((b₁ : ℚ) - (b₂ : ℚ)), by
      push_cast; rw [div_eq_iff hsub]; linarith⟩
  subst hb; exact ⟨Nat.cast_inj.mp (add_right_cancel h), rfl⟩

/-- `OneWLColorType α t` is countable whenever `α` is countable. -/
lemma countable_oneWLColorType {α : Type*} (hα : Countable α) (t : ℕ) :
    Countable (OneWLColorType α t) := by
  induction t with
  | zero => exact hα
  | succ t ih =>
    have : Countable (Multiset (OneWLColorType α t)) := Quotient.countable
    exact instCountableProd

private def embOneWL {α : Type*} (S : Set α) : (t : ℕ) → OneWLColorType S t → OneWLColorType α t
  | 0, x => x.1
  | t + 1, p => (embOneWL S t p.1, p.2.map (embOneWL S t))

private lemma embOneWL_injective {α : Type*} (S : Set α) (t : ℕ) :
    Function.Injective (embOneWL S t) := by
  induction t with
  | zero => exact Subtype.val_injective
  | succ t ih =>
    exact fun p q hpq ↦ Prod.ext (ih (congrArg Prod.fst hpq))
      (Multiset.map_injective ih (congrArg Prod.snd hpq))

private lemma embOneWL_oneWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set α) (x₀ : V → α) (hx₀ : ∀ v, x₀ v ∈ S) (t : ℕ) (v : V) :
    embOneWL S t (oneWLColor G (fun w ↦ (⟨x₀ w, hx₀ w⟩ : S)) t v) = oneWLColor G x₀ t v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    simp only [oneWLColor_succ, embOneWL, ih, Multiset.map_map, Function.comp_apply]; rfl

private lemma oneWLHist_emb {N : ℕ} {χ : Set (Fin N → ℝ)} {U : Type*} [Fintype U]
    (K : SimpleGraph U) [DecidableRel K.Adj] (z₀ : U → Fin N → ℝ) (hz₀ : ∀ u, z₀ u ∈ χ) (T : ℕ) :
    oneWLHist K z₀ T = (oneWLHist K (fun u ↦ (⟨z₀ u, hz₀ u⟩ : χ)) T).map (embOneWL χ T) := by
  simp only [oneWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun u _ ↦ (embOneWL_oneWLColor K χ z₀ hz₀ T u).symm

private lemma gin_consequences_of_approx.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ)) (B T : ℕ)
    (net : GINNet N) (hdim : net.outDim = 1) (base : ℕ) (hbase : B + 2 ≤ base)
    (code : OneWLColorType χ T → ℕ) (hcode : Function.Injective code)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : 2 * ((B : ℝ) + 1) * δ < 1)
    (happrox₁ : ∀ {V : Type w₁} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ), Fintype.card V ≤ B →
      ∀ w, |net.eval G x₀ w ⟨0, by omega⟩ -
        (base : ℝ) ^ (code (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w))| ≤ δ)
    (happrox₂ : ∀ {W : Type w₂} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ), Fintype.card W ≤ B →
      ∀ z, |net.eval H y₀ z ⟨0, by omega⟩ -
        (base : ℝ) ^ (code (oneWLColor H (fun a ↦ ⟨y₀ a, hy₀ a⟩) T z))| ≤ δ) :
    (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      ∀ w z, net.eval G x₀ w = net.eval H y₀ z → oneWLColor G x₀ T w = oneWLColor H y₀ T z) ∧
    (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      oneWLHist G x₀ T ≠ oneWLHist H y₀ T → ginGraphPool G net x₀ ≠ ginGraphPool H net y₀) ∧
    (1 ≤ T → ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ) (w : V) (z : W),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ a, x₀ a ∈ χ) → (∀ b, y₀ b ∈ χ) →
      encGIN (net.eval G x₀) w = encGIN (net.eval H y₀) z → G.degree w = H.degree z) := by
  have hB0 : 0 ≤ (B : ℝ) * δ := mul_nonneg (Nat.cast_nonneg B) hδ0
  have h2δ : 2 * δ < 1 := by nlinarith
  have hpt : ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      ∀ w z, net.eval G x₀ w = net.eval H y₀ z → oneWLColor G x₀ T w = oneWLColor H y₀ T z := by
    intro V W _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀ w z heq
    have hc := hcode (approx_pow_point_inj (by omega) h2δ
      (happrox₁ G x₀ hx₀ hV w) (happrox₂ H y₀ hy₀ hW z) (congrFun heq ⟨0, by omega⟩))
    rw [← embOneWL_oneWLColor G χ x₀ hx₀ T w, ← embOneWL_oneWLColor H χ y₀ hy₀ T z, hc]
  refine ⟨hpt, ?_, fun hT V W _ _ G _ H _ x₀ y₀ w z hV hW hx₀ hy₀ henc ↦
    oneWLColor_satisfiesDegreeAssumption G H x₀ y₀ hT w z (hpt G H x₀ y₀ hV hW hx₀ hy₀ w z henc)⟩
  intro V W _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀ hne hpool
  let cV : V → ℕ := fun w ↦ code (oneWLColor G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T w)
  let cW : W → ℕ := fun z ↦ code (oneWLColor H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T z)
  have hV_real : (Fintype.card V : ℝ) ≤ B := by exact_mod_cast hV
  have hW_real : (Fintype.card W : ℝ) ≤ B := by exact_mod_cast hW
  have hc_ne : Finset.univ.val.map cV ≠ Finset.univ.val.map cW := fun hceq ↦ by
    have hmapV : Finset.univ.val.map cV = (oneWLHist G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T).map code :=
      (Multiset.map_map _ _ _).symm
    have hmapW : Finset.univ.val.map cW = (oneWLHist H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T).map code :=
      (Multiset.map_map _ _ _).symm
    rw [hmapV, hmapW] at hceq
    exact hne (by rw [oneWLHist_emb G x₀ hx₀ T, oneWLHist_emb H y₀ hy₀ T,
      Multiset.map_injective hcode hceq])
  have h0 := congrFun hpool ⟨0, by omega⟩
  simp only [ginGraphPool_def, Finset.sum_apply] at h0
  exact approx_pow_sum_distinguishes (by omega) (by omega) (by omega) (by nlinarith)
    cV cW (fun w ↦ net.eval G x₀ w ⟨0, by omega⟩) (fun z ↦ net.eval H y₀ z ⟨0, by omega⟩)
    (happrox₁ G x₀ hx₀ hV) (happrox₂ H y₀ hy₀ hW) hc_ne h0

private noncomputable def exactGINNet {N : ℕ} (χ : Set (Fin N → ℝ)) (base T : ℕ)
    (code : ∀ k : ℕ, OneWLColorType χ k → ℕ)
    (stepVal : ∀ k : ℕ, OneWLColorType χ (k + 1) → ℝ) : GINNet N := by
  classical
  exact GINNet.mk T (fun _ ↦ 1)
    (fun x _ ↦ if hx : x ∈ χ then (base : ℝ) ^ (code 0 ⟨x, hx⟩) else 0)
    (fun _ ↦ Real.sqrt 2)
    (fun k y _ ↦
      if h : ∃ p : OneWLColorType χ (k.1 + 1), p.2.card < base ∧ stepVal k.1 p = y 0 then
        (base : ℝ) ^ (code (k.1 + 1) h.choose) else 0)

private lemma exactGINNet_evalAt {N : ℕ} (χ : Set (Fin N → ℝ)) (B T : ℕ)
    (code : ∀ k : ℕ, OneWLColorType χ k → ℕ) (hcode : ∀ k, Function.Injective (code k))
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ) (hcard : Fintype.card V ≤ B)
    (k : ℕ) (hk : k ≤ T) (w : V) :
    let base := B + 2
    let stepVal := fun m (p : OneWLColorType χ (m + 1)) ↦
      (1 + Real.sqrt 2) * (base : ℝ) ^ (code m p.1) +
        (p.2.map (fun c ↦ (base : ℝ) ^ (code m c))).sum
    (exactGINNet χ base T code stepVal).evalAt G x₀ k hk w =
      fun _ ↦ (base : ℝ) ^ (code k (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) k w)) := by
  classical
  intro base stepVal
  have hbase : 2 ≤ base := by omega
  have hcast_sum : ∀ (m : ℕ) (M : Multiset (OneWLColorType χ m)),
      (M.map (fun c ↦ (base : ℝ) ^ (code m c))).sum =
        (((M.map (code m)).map (fun n ↦ base ^ n)).sum : ℝ) := fun m M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_pow, ih]
  have hstep_inj : ∀ m : ℕ, Set.InjOn (stepVal m) {p | p.2.card < base} := by
    intro m p hp q hq hpq
    dsimp only [stepVal] at hpq; rw [hcast_sum m p.2, hcast_sum m q.2] at hpq
    have hlin : (((base ^ (code m p.1) + ((p.2.map (code m)).map (fun n ↦ base ^ n)).sum : ℕ) : ℝ) +
        ((base ^ (code m p.1) : ℕ) : ℝ) * Real.sqrt 2) =
        (((base ^ (code m q.1) + ((q.2.map (code m)).map (fun n ↦ base ^ n)).sum : ℕ) : ℝ) +
        ((base ^ (code m q.1) : ℕ) : ℝ) * Real.sqrt 2) := by
      simp only [Nat.cast_add, Nat.cast_pow]; linarith
    obtain ⟨h1, h2⟩ := nat_add_nat_mul_sqrt_two_inj hlin
    have hc1 : p.1 = q.1 := hcode m (Nat.pow_right_injective (by omega) h2)
    have hsum_eq : ((p.2.map (code m)).map (fun n ↦ base ^ n)).sum =
        ((q.2.map (code m)).map (fun n ↦ base ^ n)).sum := Nat.add_left_cancel (h2 ▸ h1)
    exact Prod.ext hc1 (Multiset.map_injective (hcode m)
      (multiset_pow_sum_injective hbase ((Multiset.card_map (code m) p.2).trans_lt hp)
        ((Multiset.card_map (code m) q.2).trans_lt hq) hsum_eq))
  induction k generalizing w with
  | zero =>
    ext i; simp only [GINNet.evalAt_zero, exactGINNet, oneWLColor_zero]
    exact dite_eq_left (hx₀ w)
  | succ k ih =>
    let p : OneWLColorType χ (k + 1) := oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) (k + 1) w
    have hp_card : p.2.card < base := by
      have hlt := G.degree_lt_card_verts w
      simp only [p, oneWLColor_succ, Multiset.card_map, Finset.card_val,
        SimpleGraph.card_neighborFinset_eq_degree]; omega
    have harg : ((1 + (exactGINNet χ base T code stepVal).eps ⟨k, hk⟩) •
        (exactGINNet χ base T code stepVal).evalAt G x₀ k (Nat.le_of_lt hk) w +
        ∑ u ∈ G.neighborFinset w,
          (exactGINNet χ base T code stepVal).evalAt G x₀ k (Nat.le_of_lt hk) u)
        ⟨0, Nat.zero_lt_one⟩ = stepVal k p := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
        ih (Nat.le_of_lt hk)]
      simp only [exactGINNet, stepVal, p, oneWLColor_succ, Multiset.map_map,
        Function.comp_apply]; rfl
    ext i; fin_cases i
    dsimp only [GINNet.evalAt_succ, exactGINNet]
    split_ifs with h
    · exact congrArg (fun q ↦ (base : ℝ) ^ (code (k + 1) q))
        (hstep_inj k h.choose_spec.1 hp_card (h.choose_spec.2.trans harg))
    · exact False.elim (h ⟨p, hp_card, harg.symm⟩)

/-- **GIN Simulates 1-WL**: for any countable node-feature universe `χ : Set (Fin N → ℝ)`,
graph size bound `B : ℕ`, and round count `T : ℕ`, there exists a `GINNet` of depth `T` with
`eps _ = √2` whose node outputs on graphs of size `≤ B` with features in `χ` are in injective
correspondence with `T`-round `1-WL` colors, whose summed readout `ginGraphPool` distinguishes
precisely the graphs distinguished by `T`-round `1-WL`, and whose extracted node coloring
`encGIN (net.eval G x₀)` satisfies the Degree Assumption whenever `1 ≤ T`. -/
theorem exists_ginNet_simulates_oneWL.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ))
    (hχ : Countable χ) (B T : ℕ) :
    ∃ (net : GINNet N) (φ : OneWLColorType χ T → (Fin net.outDim → ℝ)),
      net.depth = T ∧
      net.outDim = 1 ∧
      (∀ k : Fin net.depth, net.eps k = Real.sqrt 2) ∧
      Function.Injective φ ∧
      (∀ {V : Type w₁} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ), Fintype.card V ≤ B →
        ∀ w, net.eval G x₀ w = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w)) ∧
      (∀ {W : Type w₂} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ), Fintype.card W ≤ B →
        ∀ z, net.eval H y₀ z = φ (oneWLColor H (fun a ↦ ⟨y₀ a, hy₀ a⟩) T z)) ∧
      (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
        (ginGraphPool G net x₀ = ginGraphPool H net y₀ ↔
          oneWLHist G x₀ T = oneWLHist H y₀ T)) ∧
      (1 ≤ T → ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ) (w : V) (z : W),
        Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ a, x₀ a ∈ χ) → (∀ b, y₀ b ∈ χ) →
        encGIN (net.eval G x₀) w = encGIN (net.eval H y₀) z → G.degree w = H.degree z) := by
  classical
  let base : ℕ := B + 2
  have hbase : 2 ≤ base := by omega
  choose code hcode using fun k : ℕ ↦
    @exists_injective_nat (OneWLColorType χ k) (countable_oneWLColorType hχ k)
  let stepVal : ∀ k : ℕ, OneWLColorType χ (k + 1) → ℝ := fun k p ↦
    (1 + Real.sqrt 2) * (base : ℝ) ^ (code k p.1) +
      (p.2.map (fun c ↦ (base : ℝ) ^ (code k c))).sum
  let net := exactGINNet χ base T code stepVal
  let φ : OneWLColorType χ T → (Fin net.outDim → ℝ) := fun c _ ↦ (base : ℝ) ^ (code T c)
  have hφ_inj : Function.Injective φ := fun c₁ c₂ hc ↦
    hcode T (approx_pow_point_inj hbase (δ := 0) (by norm_num)
      (y₁ := φ c₁ ⟨0, Nat.zero_lt_one⟩) (y₂ := φ c₂ ⟨0, Nat.zero_lt_one⟩)
      (by simp [φ]) (by simp [φ]) (congrFun hc ⟨0, Nat.zero_lt_one⟩))
  have heval₁ : ∀ {V : Type w₁} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ), Fintype.card V ≤ B →
      ∀ w, net.eval G x₀ w = φ (oneWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T w) := by
    intro V _ G _ x₀ hx₀ hV w
    exact exactGINNet_evalAt χ B T code hcode G x₀ hx₀ hV T le_rfl w
  have heval₂ : ∀ {W : Type w₂} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ), Fintype.card W ≤ B →
      ∀ z, net.eval H y₀ z = φ (oneWLColor H (fun a ↦ ⟨y₀ a, hy₀ a⟩) T z) := by
    intro W _ H _ y₀ hy₀ hW z
    exact exactGINNet_evalAt χ B T code hcode H y₀ hy₀ hW T le_rfl z
  obtain ⟨_, hdist, hdeg⟩ := gin_consequences_of_approx χ B T net rfl base le_rfl
    (code T) (hcode T) 0 le_rfl (by norm_num)
    (by intro V _ G _ x₀ hx₀ hV w; rw [heval₁ G x₀ hx₀ hV w]; simp [φ])
    (by intro W _ H _ y₀ hy₀ hW z; rw [heval₂ H y₀ hy₀ hW z]; simp [φ])
  refine ⟨net, φ, rfl, rfl, fun _ ↦ rfl, hφ_inj, heval₁, heval₂, ?_, hdeg⟩
  intro V W _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀
  refine ⟨fun hpool ↦ ?_, fun hhist ↦ ?_⟩
  · by_contra hne; exact hdist G H x₀ y₀ hV hW hx₀ hy₀ hne hpool
  · have hh' : oneWLHist G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T =
        oneWLHist H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T := by
      apply Multiset.map_injective (embOneWL_injective χ T)
      rw [← oneWLHist_emb G x₀ hx₀ T, ← oneWLHist_emb H y₀ hy₀ T, hhist]
    ext i; fin_cases i
    simp only [ginGraphPool_def, Finset.sum_apply, heval₁ G x₀ hx₀ hV, heval₂ H y₀ hy₀ hW, φ]
    have hcardV : Fintype.card V < base := by dsimp only [base]; omega
    have hcardW : Fintype.card W < base := by dsimp only [base]; omega
    rw [exact_pow_sum_iff hbase hcardV hcardW]
    change Multiset.map (code T ∘ oneWLColor G (fun z ↦ (⟨x₀ z, hx₀ z⟩ : χ)) T) Finset.univ.val =
      Multiset.map (code T ∘ oneWLColor H (fun z ↦ (⟨y₀ z, hy₀ z⟩ : χ)) T) Finset.univ.val
    rw [← Multiset.map_map, ← Multiset.map_map]
    exact congrArg (Multiset.map (code T)) hh'

/-- Initial ordered-pair feature vector `(𝟙_{u=v}, 𝟙_{G.Adj u v}, x₀ u, x₀ v) : Fin (2 * N + 2) → ℝ`
for a `PPGNNet`. -/
def ppgnInitVec {N : ℕ} {V : Type*} (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (u v : V) : Fin (2 * N + 2) → ℝ :=
  fun i ↦
    have hi : i.1 < 2 * N + 2 := i.2
    if h0 : i.1 = 0 then (if u = v then 1 else 0)
    else if h1 : i.1 = 1 then (if G.Adj u v then 1 else 0)
    else if h2 : i.1 < N + 2 then x₀ u ⟨i.1 - 2, by omega⟩
    else x₀ v ⟨i.1 - (N + 2), by omega⟩

/-- Provably Powerful Graph Network (`PPGN`) of depth `depth` on `N`-dimensional node features,
consisting of an initial pair MLP `mlp₀` on `ppgnInitVec` and `depth` matrix-multiplication
blocks `(phi₁ k, phi₂ k, phi₃ k)`. -/
structure PPGNNet (N : ℕ) where
  /-- Number of matrix-multiplication blocks. -/
  depth : ℕ
  /-- Pair feature dimensions `[d₀, d₁, ..., d_depth]`. -/
  dims : Fin (depth + 1) → ℕ
  /-- Intermediate Hadamard-product feature dimensions `[m₀, ..., m_{depth-1}]`. -/
  hiddenDims : Fin depth → ℕ
  /-- Initial pair feature transformation `ℝ^{2N+2} → ℝ^{d₀}`. -/
  mlp₀ : (Fin (2 * N + 2) → ℝ) → (Fin (dims 0) → ℝ)
  /-- Left factor map `φ₁_k : ℝ^{d_k} → ℝ^{m_k}` in block `k`. -/
  phi₁ : ∀ k : Fin depth, (Fin (dims k.castSucc) → ℝ) → (Fin (hiddenDims k) → ℝ)
  /-- Right factor map `φ₂_k : ℝ^{d_k} → ℝ^{m_k}` in block `k`. -/
  phi₂ : ∀ k : Fin depth, (Fin (dims k.castSucc) → ℝ) → (Fin (hiddenDims k) → ℝ)
  /-- Combined update map `φ₃_k : ℝ^{d_k + m_k} → ℝ^{d_{k+1}}` in block `k`. -/
  phi₃ : ∀ k : Fin depth, (Fin (dims k.castSucc + hiddenDims k) → ℝ) → (Fin (dims k.succ) → ℝ)

namespace PPGNNet

/-- Output pair-feature dimension `d_depth` of a `PPGNNet`. -/
def outDim {N : ℕ} (net : PPGNNet N) : ℕ := net.dims ⟨net.depth, Nat.lt_succ_self _⟩

lemma outDim_def {N : ℕ} (net : PPGNNet N) :
    net.outDim = net.dims ⟨net.depth, Nat.lt_succ_self _⟩ := rfl

/-- Matrix-multiplication aggregation `M_k(u, v) c = ∑ w : V, φ₁_k(Y(u, w)) c * φ₂_k(Y(w, v)) c`
at block `k`. -/
def matMulBlock {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V] (k : Fin net.depth)
    (Y : V → V → (Fin (net.dims k.castSucc) → ℝ)) (u v : V) : Fin (net.hiddenDims k) → ℝ :=
  fun c ↦ ∑ w : V, net.phi₁ k (Y u w) c * net.phi₂ k (Y w v) c

lemma matMulBlock_def {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V] (k : Fin net.depth)
    (Y : V → V → (Fin (net.dims k.castSucc) → ℝ)) (u v : V) :
    net.matMulBlock k Y u v = fun c ↦ ∑ w : V, net.phi₁ k (Y u w) c * net.phi₂ k (Y w v) c := rfl

/-- Pair tensor `Y^{(k)}` produced by `net` after `k ≤ net.depth` blocks. -/
def evalAt {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) :
    (k : ℕ) → (hk : k ≤ net.depth) → V → V → (Fin (net.dims ⟨k, Nat.lt_succ_of_le hk⟩) → ℝ)
  | 0, _, u, v => net.mlp₀ (ppgnInitVec G x₀ u v)
  | k + 1, hk, u, v =>
    let Yprev := net.evalAt G x₀ k (Nat.le_of_lt hk)
    net.phi₃ ⟨k, hk⟩ (Fin.addCases (Yprev u v) (net.matMulBlock ⟨k, hk⟩ Yprev u v))

@[simp, grind =] lemma evalAt_zero {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ)
    (hk : 0 ≤ net.depth) (u v : V) :
    net.evalAt G x₀ 0 hk u v = net.mlp₀ (ppgnInitVec G x₀ u v) := rfl

@[simp, grind =] lemma evalAt_succ {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ)
    (k : ℕ) (hk : k + 1 ≤ net.depth) (u v : V) :
    net.evalAt G x₀ (k + 1) hk u v =
      net.phi₃ ⟨k, hk⟩
        (Fin.addCases (net.evalAt G x₀ k (Nat.le_of_lt hk) u v)
          (net.matMulBlock ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk)) u v)) := rfl

/-- Final pair representations `V → V → ℝ^{net.outDim}` produced by `net`. -/
def eval {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) :
    V → V → (Fin net.outDim → ℝ) :=
  net.evalAt G x₀ net.depth le_rfl

lemma eval_def {N : ℕ} (net : PPGNNet N) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) :
    net.eval G x₀ = net.evalAt G x₀ net.depth le_rfl := rfl

end PPGNNet

/-- Diagonal node-coloring extractor `ENC` for PPGN (`ENC(Y)(u) = Y(u, u)`). -/
def encPPGN {V α : Type*} (Y : V → V → α) (u : V) : α := Y u u

lemma encPPGN_def {V α : Type*} (Y : V → V → α) (u : V) : encPPGN Y u = Y u u := rfl
@[simp, grind =] lemma encPPGN_apply {V α : Type*} (Y : V → V → α) (u : V) :
    encPPGN Y u = Y u u := rfl

/-- Summed graph-level readout pooling of a `PPGNNet` over all ordered vertex pairs `(u, v)`. -/
def ppgnGraphPool {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (net : PPGNNet N) (x₀ : V → Fin N → ℝ) :
    Fin net.outDim → ℝ :=
  ∑ u : V, ∑ v : V, net.eval G x₀ u v

lemma ppgnGraphPool_def {N : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (net : PPGNNet N) (x₀ : V → Fin N → ℝ) :
    ppgnGraphPool G net x₀ = ∑ u : V, ∑ v : V, net.eval G x₀ u v := rfl

private lemma four_pow_mod_four (n : ℕ) : 4 ^ n % 4 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => norm_num
  | succ n => rw [pow_succ, Nat.mul_mod_left]; simp

private lemma two_mul_four_pow_mod_four (n : ℕ) : (2 * 4 ^ n) % 4 = if n = 0 then 2 else 0 := by
  cases n with
  | zero => norm_num
  | succ n => rw [pow_succ, ← mul_assoc, Nat.mul_mod_left]; simp

private lemma four_pow_pair_inj {a₁ b₁ a₂ b₂ : ℕ}
    (h : 2 * 4 ^ a₁ + 4 ^ b₁ = 2 * 4 ^ a₂ + 4 ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing b₁ a₂ b₂ with
  | zero =>
    have hmod : (2 * 4 ^ 0 + 4 ^ b₁) % 4 = (2 * 4 ^ a₂ + 4 ^ b₂) % 4 := congrArg (· % 4) h
    rw [Nat.add_mod, two_mul_four_pow_mod_four, four_pow_mod_four,
      Nat.add_mod (2 * 4 ^ a₂), two_mul_four_pow_mod_four, four_pow_mod_four] at hmod
    rcases b₁ with _ | b₁ <;> rcases a₂ with _ | a₂ <;> rcases b₂ with _ | b₂ <;>
      simp only [↓reduceIte, Nat.succ_ne_zero] at hmod <;> try omega
    exact ⟨rfl, by simpa using h⟩
  | succ a₁ ih =>
    have hmod : (2 * 4 ^ (a₁ + 1) + 4 ^ b₁) % 4 = (2 * 4 ^ a₂ + 4 ^ b₂) % 4 := congrArg (· % 4) h
    rw [Nat.add_mod, two_mul_four_pow_mod_four, four_pow_mod_four,
      Nat.add_mod (2 * 4 ^ a₂), two_mul_four_pow_mod_four, four_pow_mod_four] at hmod
    rcases b₁ with _ | b₁ <;> rcases a₂ with _ | a₂ <;> rcases b₂ with _ | b₂ <;>
      simp only [↓reduceIte, Nat.succ_ne_zero] at hmod <;> try omega
    · exact ⟨by simpa using h, rfl⟩
    · have hdiv : 2 * 4 ^ a₁ + 4 ^ b₁ = 2 * 4 ^ a₂ + 4 ^ b₂ :=
        Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 4)
          (by simp only [pow_succ] at h; omega)
      obtain ⟨ha, hb⟩ := ih hdiv
      exact ⟨congrArg Nat.succ ha, congrArg Nat.succ hb⟩

/-- `TwoFWLColorType α t` is countable whenever `α` is countable. -/
lemma countable_twoFWLColorType {α : Type*} (hα : Countable α) (t : ℕ) :
    Countable (TwoFWLColorType α t) := by
  have : Countable Prop := Countable.of_equiv Bool Equiv.propEquivBool.symm
  induction t with
  | zero => exact instCountableProd
  | succ t ih =>
    have : Countable (Multiset (TwoFWLColorType α t × TwoFWLColorType α t)) := Quotient.countable
    exact instCountableProd

private def embTwoFWL {α : Type*} (S : Set α) :
    (t : ℕ) → TwoFWLColorType S t → TwoFWLColorType α t
  | 0, c => (c.1, c.2.1, c.2.2.1.1, c.2.2.2.1)
  | t + 1, p => (embTwoFWL S t p.1, p.2.map (fun q ↦ (embTwoFWL S t q.1, embTwoFWL S t q.2)))

private lemma embTwoFWL_injective {α : Type*} (S : Set α) (t : ℕ) :
    Function.Injective (embTwoFWL S t) := by
  induction t with
  | zero =>
    rintro ⟨a₁, b₁, ⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨a₂, b₂, ⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h; cases h; rfl
  | succ t ih =>
    exact fun p q hpq ↦ Prod.ext (ih (congrArg Prod.fst hpq))
      (Multiset.map_injective (fun r₁ r₂ hr ↦
        Prod.ext (ih (congrArg Prod.fst hr)) (ih (congrArg Prod.snd hr))) (congrArg Prod.snd hpq))

private lemma embTwoFWL_twoFWLColor {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Set α) (x₀ : V → α) (hx₀ : ∀ v, x₀ v ∈ S) (t : ℕ) (p : V × V) :
    embTwoFWL S t (twoFWLColor G (fun w ↦ (⟨x₀ w, hx₀ w⟩ : S)) t p) = twoFWLColor G x₀ t p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    simp only [twoFWLColor_succ, embTwoFWL, ih, Multiset.map_map, Function.comp_apply]; rfl

private lemma twoFWLHist_emb {N : ℕ} {χ : Set (Fin N → ℝ)} {U : Type*} [Fintype U]
    (K : SimpleGraph U) (z₀ : U → Fin N → ℝ) (hz₀ : ∀ u, z₀ u ∈ χ) (T : ℕ) :
    twoFWLHist K z₀ T = (twoFWLHist K (fun u ↦ (⟨z₀ u, hz₀ u⟩ : χ)) T).map (embTwoFWL χ T) := by
  simp only [twoFWLHist_def, Multiset.map_map, Function.comp_apply]
  exact Multiset.map_congr rfl fun q _ ↦ (embTwoFWL_twoFWLColor K χ z₀ hz₀ T q).symm

/-- Reconstructs the initial pair feature vector in `ℝ^{2N+2}` from an initial `2-FWL` pair
isomorphism type in `TwoFWLInit χ`. -/
noncomputable def ppgnInitVecOfColor {N : ℕ} {χ : Set (Fin N → ℝ)} (c : TwoFWLInit χ) :
    Fin (2 * N + 2) → ℝ := by
  classical
  exact fun i ↦
    have hi : i.1 < 2 * N + 2 := i.2
    if h0 : i.1 = 0 then (if c.1 then 1 else 0)
    else if h1 : i.1 = 1 then (if c.2.1 then 1 else 0)
    else if h2 : i.1 < N + 2 then c.2.2.1.1 ⟨i.1 - 2, by omega⟩
    else c.2.2.2.1 ⟨i.1 - (N + 2), by omega⟩

lemma ppgnInitVecOfColor_twoFWLColor {N : ℕ} {χ : Set (Fin N → ℝ)} {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ v, x₀ v ∈ χ) (u v : V) :
    ppgnInitVecOfColor (twoFWLColor G (fun w ↦ (⟨x₀ w, hx₀ w⟩ : χ)) 0 (u, v)) =
      ppgnInitVec G x₀ u v := by
  classical
  ext i; dsimp only [ppgnInitVecOfColor, ppgnInitVec, twoFWLColor_zero]; split_ifs <;> rfl

lemma ppgnInitVecOfColor_injective {N : ℕ} {χ : Set (Fin N → ℝ)} :
    Function.Injective (ppgnInitVecOfColor (N := N) (χ := χ)) := by
  classical
  rintro ⟨a₁, b₁, x₁, y₁⟩ ⟨a₂, b₂, x₂, y₂⟩ h
  have h0 := congrFun h ⟨0, by omega⟩; have h1 := congrFun h ⟨1, by omega⟩
  simp only [ppgnInitVecOfColor, ↓reduceDIte] at h0
  simp only [ppgnInitVecOfColor, one_ne_zero, ↓reduceDIte] at h1
  have ha : a₁ = a₂ := by
    by_cases ha₁ : a₁ <;> by_cases ha₂ : a₂ <;> simp only [ha₁, ha₂, ↓reduceIte] at h0
    · exact propext ⟨fun _ ↦ ha₂, fun _ ↦ ha₁⟩
    · norm_num at h0
    · norm_num at h0
    · exact propext ⟨fun h ↦ (ha₁ h).elim, fun h ↦ (ha₂ h).elim⟩
  have hb : b₁ = b₂ := by
    by_cases hb₁ : b₁ <;> by_cases hb₂ : b₂ <;> simp only [hb₁, hb₂, ↓reduceIte] at h1
    · exact propext ⟨fun _ ↦ hb₂, fun _ ↦ hb₁⟩
    · norm_num at h1
    · norm_num at h1
    · exact propext ⟨fun h ↦ (hb₁ h).elim, fun h ↦ (hb₂ h).elim⟩
  have hx : x₁ = x₂ := by
    ext j; have hj := congrFun h ⟨j.1 + 2, by omega⟩
    simp only [ppgnInitVecOfColor, show j.1 + 2 ≠ 0 by omega, show j.1 + 2 ≠ 1 by omega,
      show j.1 + 2 < N + 2 by omega, ↓reduceDIte, Nat.add_sub_cancel] at hj
    exact hj
  have hy : y₁ = y₂ := by
    ext j; have hj := congrFun h ⟨j.1 + (N + 2), by omega⟩
    simp only [ppgnInitVecOfColor, show j.1 + (N + 2) ≠ 0 by omega,
      show j.1 + (N + 2) ≠ 1 by omega, show ¬ (j.1 + (N + 2) < N + 2) by omega,
      ↓reduceDIte, Nat.add_sub_cancel] at hj
    exact hj
  exact Prod.ext ha (Prod.ext hb (Prod.ext hx hy))

private lemma ppgn_consequences_of_approx.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ)) (B T : ℕ)
    (net : PPGNNet N) (hdim : net.outDim = 1) (base : ℕ) (hbase : B * B + 2 ≤ base)
    (code : TwoFWLColorType χ T → ℕ) (hcode : Function.Injective code)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : 2 * (((B * B : ℕ) : ℝ) + 1) * δ < 1)
    (happrox₁ : ∀ {V : Type w₁} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
      Fintype.card V ≤ B →
      ∀ a b, |net.eval G x₀ a b ⟨0, by omega⟩ -
        (base : ℝ) ^ (code (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (a, b)))| ≤ δ)
    (happrox₂ : ∀ {W : Type w₂} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
      Fintype.card W ≤ B →
      ∀ a' b', |net.eval H y₀ a' b' ⟨0, by omega⟩ -
        (base : ℝ) ^ (code (twoFWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T (a', b')))| ≤ δ) :
    (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      ∀ a b a' b', net.eval G x₀ a b = net.eval H y₀ a' b' →
        twoFWLColor G x₀ T (a, b) = twoFWLColor H y₀ T (a', b')) ∧
    (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      twoFWLHist G x₀ T ≠ twoFWLHist H y₀ T → ppgnGraphPool G net x₀ ≠ ppgnGraphPool H net y₀) ∧
    (∀ t : ℕ, T = t + 1 →
      ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
        threeWLHist G x₀ t ≠ threeWLHist H y₀ t →
        ppgnGraphPool G net x₀ ≠ ppgnGraphPool H net y₀) := by
  have hB2_0 : 0 ≤ ((B * B : ℕ) : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
  have h2δ : 2 * δ < 1 := by nlinarith
  have hpt : ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      ∀ a b a' b', net.eval G x₀ a b = net.eval H y₀ a' b' →
        twoFWLColor G x₀ T (a, b) = twoFWLColor H y₀ T (a', b') := by
    intro V W _ _ _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀ a b a' b' heq
    have hc := hcode (approx_pow_point_inj (by omega) h2δ
      (happrox₁ G x₀ hx₀ hV a b) (happrox₂ H y₀ hy₀ hW a' b') (congrFun heq ⟨0, by omega⟩))
    rw [← embTwoFWL_twoFWLColor G χ x₀ hx₀ T (a, b),
      ← embTwoFWL_twoFWLColor H χ y₀ hy₀ T (a', b'), hc]
  have hdist : ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W]
      [DecidableEq V] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
      Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
      twoFWLHist G x₀ T ≠ twoFWLHist H y₀ T → ppgnGraphPool G net x₀ ≠ ppgnGraphPool H net y₀ := by
    intro V W _ _ _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀ hne hpool
    let cV : V × V → ℕ := fun q ↦ code (twoFWLColor G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T q)
    let cW : W × W → ℕ := fun r ↦ code (twoFWLColor H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T r)
    have hV2 : Fintype.card (V × V) ≤ B * B := by rw [Fintype.card_prod]; exact Nat.mul_le_mul hV hV
    have hW2 : Fintype.card (W × W) ≤ B * B := by rw [Fintype.card_prod]; exact Nat.mul_le_mul hW hW
    have hV2_real : (Fintype.card (V × V) : ℝ) ≤ (B * B : ℕ) := by exact_mod_cast hV2
    have hW2_real : (Fintype.card (W × W) : ℝ) ≤ (B * B : ℕ) := by exact_mod_cast hW2
    have hc_ne : Finset.univ.val.map cV ≠ Finset.univ.val.map cW := fun hceq ↦ by
      have hmapV : Finset.univ.val.map cV =
          (twoFWLHist G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T).map code := (Multiset.map_map _ _ _).symm
      have hmapW : Finset.univ.val.map cW =
          (twoFWLHist H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T).map code := (Multiset.map_map _ _ _).symm
      rw [hmapV, hmapW] at hceq
      exact hne (by rw [twoFWLHist_emb G x₀ hx₀ T, twoFWLHist_emb H y₀ hy₀ T,
        Multiset.map_injective hcode hceq])
    have h0 := congrFun hpool ⟨0, by omega⟩
    simp only [ppgnGraphPool_def, Finset.sum_apply] at h0
    rw [fintype_sum_prod (fun q : V × V ↦ net.eval G x₀ q.1 q.2 ⟨0, by omega⟩),
      fintype_sum_prod (fun r : W × W ↦ net.eval H y₀ r.1 r.2 ⟨0, by omega⟩)] at h0
    exact approx_pow_sum_distinguishes (by omega) (by omega) (by omega) (by nlinarith)
      cV cW (fun q ↦ net.eval G x₀ q.1 q.2 ⟨0, by omega⟩)
      (fun r ↦ net.eval H y₀ r.1 r.2 ⟨0, by omega⟩)
      (fun q ↦ happrox₁ G x₀ hx₀ hV q.1 q.2) (fun r ↦ happrox₂ H y₀ hy₀ hW r.1 r.2) hc_ne h0
  refine ⟨hpt, hdist, ?_⟩
  rintro t rfl V W _ _ _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀ h3 hpool
  exact hdist G H x₀ y₀ hV hW hx₀ hy₀
    (fun h2 ↦ h3 (twoFWL_refines_threeWL G H x₀ y₀ t h2)) hpool

private noncomputable def exactPPGNNet {N : ℕ} (χ : Set (Fin N → ℝ)) (base T : ℕ)
    (code : ∀ k : ℕ, TwoFWLColorType χ k → ℕ)
    (stepVal₂ : ∀ k : ℕ, TwoFWLColorType χ (k + 1) → ℝ × ℝ) : PPGNNet N := by
  classical
  exact PPGNNet.mk T (fun _ ↦ 1) (fun _ ↦ 1)
    (fun x _ ↦
      if h : ∃ c : TwoFWLInit χ, ppgnInitVecOfColor c = x then
        (base : ℝ) ^ (code 0 h.choose)
      else 0)
    (fun _ y _ ↦
      if h : ∃ a : ℕ, (base : ℝ) ^ a = y 0 then (base : ℝ) ^ (2 * 4 ^ h.choose) else 0)
    (fun _ y _ ↦
      if h : ∃ b : ℕ, (base : ℝ) ^ b = y 0 then (base : ℝ) ^ (4 ^ h.choose) else 0)
    (fun k z _ ↦
      if h : ∃ p : TwoFWLColorType χ (k.1 + 1), p.2.card < base ∧ stepVal₂ k.1 p = (z 0, z 1) then
        (base : ℝ) ^ (code (k.1 + 1) h.choose) else 0)

private lemma exactPPGNNet_evalAt {N : ℕ} (χ : Set (Fin N → ℝ)) (B T : ℕ)
    (code : ∀ k : ℕ, TwoFWLColorType χ k → ℕ) (hcode : ∀ k, Function.Injective (code k))
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ) (hcard : Fintype.card V ≤ B)
    (k : ℕ) (hk : k ≤ T) (a b : V) :
    let base := B * B + 2
    let stepVal₂ := fun m (p : TwoFWLColorType χ (m + 1)) ↦
      ((base : ℝ) ^ (code m p.1),
        (p.2.map (fun q ↦ (base : ℝ) ^ (2 * 4 ^ (code m q.1) + 4 ^ (code m q.2)))).sum)
    (exactPPGNNet χ base T code stepVal₂).evalAt G x₀ k hk a b =
      fun _ ↦ (base : ℝ) ^ (code k (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) k (a, b))) := by
  classical
  intro base stepVal₂
  have hbase : 2 ≤ base := by omega
  have hcast_sum : ∀ (m : ℕ) (M : Multiset (TwoFWLColorType χ m × TwoFWLColorType χ m)),
      (M.map (fun q ↦ (base : ℝ) ^ (2 * 4 ^ (code m q.1) + 4 ^ (code m q.2)))).sum =
        (((M.map (fun q ↦ 2 * 4 ^ (code m q.1) + 4 ^ (code m q.2))).map
          (fun n ↦ base ^ n)).sum : ℝ) := fun m M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, Nat.cast_pow, ih]
  have hstep₂_inj : ∀ m : ℕ, Set.InjOn (stepVal₂ m) {p | p.2.card < base} := by
    intro m p hp q hq hpq
    have h1 := congrArg Prod.fst hpq; have h2 := congrArg Prod.snd hpq
    dsimp only [stepVal₂] at h1 h2
    have hc1 : p.1 = q.1 := hcode m (approx_pow_point_inj hbase (δ := 0) (by norm_num)
      (by simp) (by simp) h1)
    rw [hcast_sum m p.2, hcast_sum m q.2, Nat.cast_inj] at h2
    have hmap_eq := multiset_pow_sum_injective hbase ((Multiset.card_map _ p.2).trans_lt hp)
      ((Multiset.card_map _ q.2).trans_lt hq) h2
    have hpair_inj : Function.Injective (fun r : TwoFWLColorType χ m × TwoFWLColorType χ m ↦
        2 * 4 ^ (code m r.1) + 4 ^ (code m r.2)) := fun r₁ r₂ hr ↦ by
      obtain ⟨ha, hb⟩ := four_pow_pair_inj hr; exact Prod.ext (hcode m ha) (hcode m hb)
    exact Prod.ext hc1 (Multiset.map_injective hpair_inj hmap_eq)
  have hpow_inj_real : Function.Injective (fun n : ℕ ↦ (base : ℝ) ^ n) := fun a₁ a₂ ha ↦
    approx_pow_point_inj hbase (δ := 0) (by norm_num)
      (y₁ := (base : ℝ) ^ a₁) (y₂ := (base : ℝ) ^ a₂) (by simp) (by simp) ha
  let net := exactPPGNNet χ base T code stepVal₂
  induction k generalizing a b with
  | zero =>
    ext i; fin_cases i
    dsimp only [PPGNNet.evalAt_zero, exactPPGNNet]
    split_ifs with h
    · exact congrArg (fun c ↦ (base : ℝ) ^ (code 0 c))
        (ppgnInitVecOfColor_injective (h.choose_spec.trans
          (ppgnInitVecOfColor_twoFWLColor G x₀ hx₀ a b).symm))
    · exact False.elim (h ⟨twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) 0 (a, b),
        ppgnInitVecOfColor_twoFWLColor G x₀ hx₀ a b⟩)
  | succ k ih =>
    let x₀' : V → χ := fun z ↦ ⟨x₀ z, hx₀ z⟩
    let p : TwoFWLColorType χ (k + 1) := twoFWLColor G x₀' (k + 1) (a, b)
    have hp_card : p.2.card < base := by
      have hlt : Fintype.card V < base := by dsimp only [base]; nlinarith
      simpa only [p, twoFWLColor_succ, Multiset.card_map, Finset.card_val,
        Finset.card_univ] using hlt
    have hphi₁ : ∀ w : V,
        net.phi₁ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) a w) ⟨0, Nat.zero_lt_one⟩ =
          (base : ℝ) ^ (2 * 4 ^ (code k (twoFWLColor G x₀' k (a, w)))) := fun w ↦ by
      rw [ih (Nat.le_of_lt hk) a w]
      dsimp only [net, exactPPGNNet]
      split_ifs with h
      · exact congrArg (fun n ↦ (base : ℝ) ^ (2 * 4 ^ n)) (hpow_inj_real h.choose_spec)
      · exact False.elim (h ⟨code k (twoFWLColor G x₀' k (a, w)), rfl⟩)
    have hphi₂ : ∀ w : V,
        net.phi₂ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) w b) ⟨0, Nat.zero_lt_one⟩ =
          (base : ℝ) ^ (4 ^ (code k (twoFWLColor G x₀' k (w, b)))) := fun w ↦ by
      rw [ih (Nat.le_of_lt hk) w b]
      dsimp only [net, exactPPGNNet]
      split_ifs with h
      · exact congrArg (fun n ↦ (base : ℝ) ^ (4 ^ n)) (hpow_inj_real h.choose_spec)
      · exact False.elim (h ⟨code k (twoFWLColor G x₀' k (w, b)), rfl⟩)
    let zVec : Fin (1 + 1) → ℝ :=
      Fin.addCases (net.evalAt G x₀ k (Nat.le_of_lt hk) a b)
        (net.matMulBlock ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk)) a b)
    have hz0 : zVec 0 = (base : ℝ) ^ (code k p.1) := by
      change net.evalAt G x₀ k (Nat.le_of_lt hk) a b ⟨0, Nat.zero_lt_one⟩ = _
      rw [ih (Nat.le_of_lt hk) a b]; rfl
    have hz1 : zVec 1 =
        (p.2.map (fun q ↦ (base : ℝ) ^ (2 * 4 ^ (code k q.1) + 4 ^ (code k q.2)))).sum := by
      change (∑ w : V, net.phi₁ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) a w)
        ⟨0, Nat.zero_lt_one⟩ * net.phi₂ ⟨k, hk⟩ (net.evalAt G x₀ k (Nat.le_of_lt hk) w b)
        ⟨0, Nat.zero_lt_one⟩) = _
      simp only [hphi₁, hphi₂, ← pow_add, p, twoFWLColor_succ, Multiset.map_map,
        Function.comp_apply]; rfl
    have harg : stepVal₂ k p = (zVec 0, zVec 1) := Prod.ext hz0.symm hz1.symm
    ext i; fin_cases i
    dsimp only [PPGNNet.evalAt_succ, exactPPGNNet]
    split_ifs with h
    · exact congrArg (fun q ↦ (base : ℝ) ^ (code (k + 1) q))
        (hstep₂_inj k h.choose_spec.1 hp_card (h.choose_spec.2.trans harg.symm))
    · exact False.elim (h ⟨p, hp_card, harg⟩)

/-- **PPGN Simulates 2-FWL (and 3-WL)**: for any countable node-feature universe
`χ : Set (Fin N → ℝ)`, graph size bound `B : ℕ`, and round count `T : ℕ`, there exists a
`PPGNNet` of depth `T` whose pair outputs on graphs of size `≤ B` with features in `χ` are in
injective correspondence with `T`-round `2-FWL` pair colors, whose summed readout `ppgnGraphPool`
distinguishes precisely the graphs distinguished by `T`-round `2-FWL`, and which for `T = t + 1`
distinguishes any two such graphs distinguished by `t`-round `3-WL`. -/
theorem exists_ppgnNet_simulates_twoFWL.{w₁, w₂} {N : ℕ} (χ : Set (Fin N → ℝ))
    (hχ : Countable χ) (B T : ℕ) :
    ∃ (net : PPGNNet N) (φ : TwoFWLColorType χ T → (Fin net.outDim → ℝ)),
      net.depth = T ∧
      net.outDim = 1 ∧
      Function.Injective φ ∧
      (∀ {V : Type w₁} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ), Fintype.card V ≤ B →
        ∀ a b, net.eval G x₀ a b = φ (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (a, b))) ∧
      (∀ {W : Type w₂} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
        (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ), Fintype.card W ≤ B →
        ∀ a' b', net.eval H y₀ a' b' = φ (twoFWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T (a', b'))) ∧
      (∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
        (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
        (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
        Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
        (ppgnGraphPool G net x₀ = ppgnGraphPool H net y₀ ↔
          twoFWLHist G x₀ T = twoFWLHist H y₀ T)) ∧
      (∀ t : ℕ, T = t + 1 →
        ∀ {V : Type w₁} {W : Type w₂} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
          (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
          (x₀ : V → Fin N → ℝ) (y₀ : W → Fin N → ℝ),
          Fintype.card V ≤ B → Fintype.card W ≤ B → (∀ w, x₀ w ∈ χ) → (∀ z, y₀ z ∈ χ) →
          threeWLHist G x₀ t ≠ threeWLHist H y₀ t →
          ppgnGraphPool G net x₀ ≠ ppgnGraphPool H net y₀) := by
  classical
  let base : ℕ := B * B + 2
  have hbase : 2 ≤ base := by omega
  choose code hcode using fun k : ℕ ↦
    @exists_injective_nat (TwoFWLColorType χ k) (countable_twoFWLColorType hχ k)
  let stepVal₂ : ∀ k : ℕ, TwoFWLColorType χ (k + 1) → ℝ × ℝ := fun k p ↦
    ((base : ℝ) ^ (code k p.1),
      (p.2.map (fun q ↦ (base : ℝ) ^ (2 * 4 ^ (code k q.1) + 4 ^ (code k q.2)))).sum)
  let net := exactPPGNNet χ base T code stepVal₂
  let φ : TwoFWLColorType χ T → (Fin net.outDim → ℝ) := fun c _ ↦ (base : ℝ) ^ (code T c)
  have hφ_inj : Function.Injective φ := fun c₁ c₂ hc ↦
    hcode T (approx_pow_point_inj hbase (δ := 0) (by norm_num)
      (y₁ := φ c₁ ⟨0, Nat.zero_lt_one⟩) (y₂ := φ c₂ ⟨0, Nat.zero_lt_one⟩)
      (by simp [φ]) (by simp [φ]) (congrFun hc ⟨0, Nat.zero_lt_one⟩))
  have heval₁ : ∀ {V : Type w₁} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (x₀ : V → Fin N → ℝ) (hx₀ : ∀ w, x₀ w ∈ χ),
      Fintype.card V ≤ B →
      ∀ a b, net.eval G x₀ a b = φ (twoFWLColor G (fun z ↦ ⟨x₀ z, hx₀ z⟩) T (a, b)) := by
    intro V _ _ G _ x₀ hx₀ hV a b
    exact exactPPGNNet_evalAt χ B T code hcode G x₀ hx₀ hV T le_rfl a b
  have heval₂ : ∀ {W : Type w₂} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj] (y₀ : W → Fin N → ℝ) (hy₀ : ∀ z, y₀ z ∈ χ),
      Fintype.card W ≤ B →
      ∀ a' b', net.eval H y₀ a' b' = φ (twoFWLColor H (fun z ↦ ⟨y₀ z, hy₀ z⟩) T (a', b')) := by
    intro W _ _ H _ y₀ hy₀ hW a' b'
    exact exactPPGNNet_evalAt χ B T code hcode H y₀ hy₀ hW T le_rfl a' b'
  obtain ⟨_, hdist, h3⟩ := ppgn_consequences_of_approx χ B T net rfl base le_rfl
    (code T) (hcode T) 0 le_rfl (by norm_num)
    (by intro V _ _ G _ x₀ hx₀ hV a b; rw [heval₁ G x₀ hx₀ hV a b]; simp [φ])
    (by intro W _ _ H _ y₀ hy₀ hW a' b'; rw [heval₂ H y₀ hy₀ hW a' b']; simp [φ])
  refine ⟨net, φ, rfl, rfl, hφ_inj, heval₁, heval₂, ?_, h3⟩
  intro V W _ _ _ _ G _ H _ x₀ y₀ hV hW hx₀ hy₀
  refine ⟨fun hpool ↦ ?_, fun hhist ↦ ?_⟩
  · by_contra hne; exact hdist G H x₀ y₀ hV hW hx₀ hy₀ hne hpool
  · have hh' : twoFWLHist G (fun a ↦ (⟨x₀ a, hx₀ a⟩ : χ)) T =
        twoFWLHist H (fun b ↦ (⟨y₀ b, hy₀ b⟩ : χ)) T := by
      apply Multiset.map_injective (embTwoFWL_injective χ T)
      rw [← twoFWLHist_emb G x₀ hx₀ T, ← twoFWLHist_emb H y₀ hy₀ T, hhist]
    have hcardV2 : Fintype.card (V × V) < base := by
      have : Fintype.card V * Fintype.card V ≤ B * B := Nat.mul_le_mul hV hV
      rw [Fintype.card_prod]; omega
    have hcardW2 : Fintype.card (W × W) < base := by
      have : Fintype.card W * Fintype.card W ≤ B * B := Nat.mul_le_mul hW hW
      rw [Fintype.card_prod]; omega
    ext i; fin_cases i
    simp only [ppgnGraphPool_def, Finset.sum_apply, heval₁ G x₀ hx₀ hV, heval₂ H y₀ hy₀ hW, φ]
    rw [fintype_sum_prod (fun q : V × V ↦ (base : ℝ) ^ code T (twoFWLColor G _ T q)),
      fintype_sum_prod (fun r : W × W ↦ (base : ℝ) ^ code T (twoFWLColor H _ T r)),
      exact_pow_sum_iff hbase hcardV2 hcardW2]
    change Multiset.map (code T ∘ twoFWLColor G (fun z ↦ (⟨x₀ z, hx₀ z⟩ : χ)) T) Finset.univ.val =
      Multiset.map (code T ∘ twoFWLColor H (fun z ↦ (⟨y₀ z, hy₀ z⟩ : χ)) T) Finset.univ.val
    rw [← Multiset.map_map, ← Multiset.map_map]
    exact congrArg (Multiset.map (code T)) hh'

end GINAndPPGN

end Papers.arxiv_2412_17468
