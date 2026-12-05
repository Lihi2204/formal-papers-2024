module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianle Jiang, Yuhao Zhang, "Edge Arrival
   Online Matching: The Power of Free Disposal on Acyclic Graphs", arXiv:2410.21727,
   https://arxiv.org/abs/2410.21727. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21727.ForestRounding

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Maximum Cardinality Matching on Forests: State, Operations & Invariants

Core state, algorithmic transitions (Algorithms 2, 3, repaired Algorithm 4, and trivial merging),
and invariants (`inv:2/8surplus`, `inv:fixtype`, `inv:typeA`, `inv:stable`, `inv:stableB`,
`inv:unsafe`, `prop:parent2`) for Section 5 (`sec:forest`, `main.tex:465-916`) of Jiang–Zhang
(`arXiv:2410.21727`).

## Main definitions

* `Papers.arxiv_2410_21727.ForestVType`: vertex classification (`inactive`, `isolated`, `leaf`,
  `typeA`, `typeB`).
* `Papers.arxiv_2410_21727.ForestMCMState`: primal fractional matching `x`, vertex duals `α`,
  uncertain edge duals `β`, vertex types, parent links, root flags, edge-type flags, and component
  representatives.
* `Papers.arxiv_2410_21727.ForestMCMState.stepIsolated`, `stepGrowFromIsolated`,
  `disposeLeafEdge`, `stepGrowLeaf`, `stepGrowTypeA`, `makeSafeIfUnsafe`, `stepGrowTypeB`,
  `stepGrowing`, `stepTrivialMerge1`, `stepTrivialMerge2`, `stepNonTrivialMerge`, `forestMCMRun`.
* `Papers.arxiv_2410_21727.ForestMCMInv`: complete inductive invariant bundling Invariants 1–5,
  Proposition `prop:parent2`, primal feasibility, `1/8`-grid integrality, and approximate dual
  feasibility.

## Main results

* `Papers.arxiv_2410_21727.forestMCMInv_nil`: base case on the empty forest.
* `Papers.arxiv_2410_21727.forestMCMInv_perm`: invariance of `ForestMCMInv` under arrival-list
  permutations (used to analyze trivial merges as two virtual growing-edge steps).
* `Papers.arxiv_2410_21727.forestMCMInv_eraseIsolated`: stripping an isolated edge preserves
  `ForestMCMInv` cleanly.
-/

open scoped BigOperators

public section

namespace Papers.arxiv_2410_21727

section ForestMCMDefinitions

variable {V : Type*}

/-- Vertex classification in Section 5 (`main.tex:489-494`). -/
inductive ForestVType : Type
  | inactive
  | isolated
  | leaf
  | typeA
  | typeB
  deriving DecidableEq

/-- A real number lies on the nonnegative `1/8`-grid `{k / 8 | k : ℕ}` (`main.tex:501`). -/
def IsEighthGrid (r : ℝ) : Prop :=
  ∃ k : ℕ, r = (k : ℝ) / 8

theorem isEighthGrid_iff {r : ℝ} : IsEighthGrid r ↔ ∃ k : ℕ, r = (k : ℝ) / 8 := by rfl

theorem isEighthGrid_zero : IsEighthGrid 0 := ⟨0, by norm_num⟩

theorem isEighthGrid_nat_div (k : ℕ) : IsEighthGrid ((k : ℝ) / 8) := ⟨k, rfl⟩

theorem isEighthGrid_nonneg {r : ℝ} (h : IsEighthGrid r) : 0 ≤ r := by
  obtain ⟨k, rfl⟩ := h; positivity

theorem isEighthGrid_add {a b : ℝ} (ha : IsEighthGrid a) (hb : IsEighthGrid b) :
    IsEighthGrid (a + b) := by
  obtain ⟨k₁, rfl⟩ := ha; obtain ⟨k₂, rfl⟩ := hb
  refine ⟨k₁ + k₂, ?_⟩; push_cast; ring

theorem isEighthGrid_sub {a b : ℝ} (ha : IsEighthGrid a) (hb : IsEighthGrid b) (hle : b ≤ a) :
    IsEighthGrid (a - b) := by
  obtain ⟨k₁, rfl⟩ := ha; obtain ⟨k₂, rfl⟩ := hb
  have hk : k₂ ≤ k₁ := by
    have : (k₂ : ℝ) ≤ (k₁ : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨k₁ - k₂, ?_⟩
  rw [Nat.cast_sub hk]; ring

theorem isEighthGrid_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, IsEighthGrid (f i)) : IsEighthGrid (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isEighthGrid_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isEighthGrid_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem isEighthGrid_eq_two_eighths {r : ℝ} (h : IsEighthGrid r)
    (hlb : 2 / 8 ≤ r) (hub : r < 3 / 8) : r = 2 / 8 := by
  obtain ⟨k, rfl⟩ := h
  have h1 : 2 ≤ k := by
    have : (2 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have h2 : k < 3 := by
    have : (k : ℝ) < (3 : ℝ) := by linarith
    exact_mod_cast this
  have hk : k = 2 := by omega
  subst hk; norm_num

theorem isEighthGrid_le_three_eighths_of_lt_four {r : ℝ} (h : IsEighthGrid r)
    (hlt : r < 4 / 8) : r ≤ 3 / 8 := by
  obtain ⟨k, rfl⟩ := h
  have hk : k < 4 := by
    have : (k : ℝ) < (4 : ℝ) := by linarith
    exact_mod_cast this
  have hle : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
  linarith

theorem isEighthGrid_ge_six_eighths_of_gt_five {r : ℝ} (h : IsEighthGrid r)
    (hgt : 5 / 8 < r) : 6 / 8 ≤ r := by
  obtain ⟨k, rfl⟩ := h
  have hk : 5 < k := by
    have : (5 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast this
  have hge : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 ≤ k)
  linarith

/-- Finset of all isolated (1-edge component) edges in `L`. -/
noncomputable def isolatedEdgesFinset [DecidableEq V] (L : List (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact L.toFinset.filter (fun e ↦ IsIsolatedEdge L e)

theorem mem_isolatedEdgesFinset [DecidableEq V] {L : List (Sym2 V)} {e : Sym2 V} :
    e ∈ isolatedEdgesFinset L ↔ IsIsolatedEdge L e := by
  classical
  unfold isolatedEdgesFinset
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.mem, h⟩⟩

theorem isIsolatedEdge_perm {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) {e : Sym2 V} :
    IsIsolatedEdge L₁ e ↔ IsIsolatedEdge L₂ e :=
  ⟨fun h ↦ ⟨hp.subset h.mem,
      fun e' he' hne v hv ↦ h.disjoint_other e' (hp.symm.subset he') hne v hv⟩,
   fun h ↦ ⟨hp.symm.subset h.mem,
      fun e' he' hne v hv ↦ h.disjoint_other e' (hp.subset he') hne v hv⟩⟩

theorem isolatedEdgesFinset_perm [DecidableEq V] {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) :
    isolatedEdgesFinset L₁ = isolatedEdgesFinset L₂ := by
  ext e; simp only [mem_isolatedEdgesFinset]; exact isIsolatedEdge_perm hp

/-- State maintained by the Section 5 `5/8`-competitive fractional forest algorithm
(`main.tex:465-916`). -/
structure ForestMCMState (V : Type*) where
  /-- Edge arrival prefix processed so far. -/
  edges : List (Sym2 V)
  /-- Current fractional matching `x(e)`. -/
  x : Sym2 V → ℝ
  /-- Vertex dual variables `α(v)`. -/
  α : V → ℝ
  /-- Uncertain dual value `β(e) ∈ {0, 1/8}` stored on merging edges (`main.tex:606`). -/
  β : Sym2 V → ℝ
  /-- Classification of each vertex (`inactive`, `isolated`, `leaf`, `typeA`, `typeB`). -/
  vtype : V → ForestVType
  /-- Parent pointer orienting each growing edge from parent to child. -/
  parent : V → Option V
  /-- Whether `v` is a Type A root (receiving `-2/8` surplus adjustment in `prop:parent2`). -/
  isRoot : V → Bool
  /-- Whether edge `e` is a growing edge (`true`) or a merging / isolated edge (`false`). -/
  isGrowing : Sym2 V → Bool
  /-- Exact set of component representatives: one vertex per non-trivial tree component. -/
  nonTrivReps : Finset V

/-- Empty initial state for Section 5. -/
def ForestMCMState.empty (V : Type*) : ForestMCMState V where
  edges := []
  x := fun _ ↦ 0
  α := fun _ ↦ 0
  β := fun _ ↦ 0
  vtype := fun _ ↦ .inactive
  parent := fun _ ↦ none
  isRoot := fun _ ↦ false
  isGrowing := fun _ ↦ false
  nonTrivReps := ∅

/-- Sum of `st.x s(u, c)` over all children `c` of `u` (`st.parent c = some u`). -/
noncomputable def ForestMCMState.childSum [DecidableEq V] (st : ForestMCMState V) (u : V) : ℝ := by
  classical
  exact ∑ c ∈ (activeVertsFinset st.edges).filter (fun c ↦ st.parent c = some u), st.x s(u, c)

theorem ForestMCMState.childSum_eq [DecidableEq V] (st : ForestMCMState V) (u : V) :
    st.childSum u = by
      classical
      exact ∑ c ∈ (activeVertsFinset st.edges).filter (fun c ↦ st.parent c = some u), st.x s(u, c)
  := by rfl

/-- A Type B vertex `u` is unsafe (`inv:unsafe`, `main.tex:601`) if `α(u) + 1 - x(u) < 5/8`. -/
def ForestMCMState.IsUnsafe [DecidableEq V] (st : ForestMCMState V) (u : V) : Prop :=
  st.vtype u = .typeB ∧ st.α u + 1 - incidentSum st.edges st.x u < 5 / 8

theorem ForestMCMState.isUnsafe_iff [DecidableEq V] {st : ForestMCMState V} {u : V} :
    st.IsUnsafe u ↔ st.vtype u = .typeB ∧ st.α u + 1 - incidentSum st.edges st.x u < 5 / 8 :=
  by rfl

/-! ### Elementary state transitions for Algorithms 2, 3, 4, and trivial merging -/

/-- Algorithm 2 Case 1 (`main.tex:508-509`): isolated edge `s(u, v)` receives `x = 1`. -/
def ForestMCMState.stepIsolated [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    ForestMCMState V where
  edges := st.edges ++ [s(u, v)]
  x := Function.update st.x s(u, v) 1
  α := st.α
  β := st.β
  vtype := Function.update (Function.update st.vtype u .isolated) v .isolated
  parent := st.parent
  isRoot := st.isRoot
  isGrowing := Function.update st.isGrowing s(u, v) false
  nonTrivReps := st.nonTrivReps

theorem ForestMCMState.stepIsolated_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepIsolated u v =
      { edges := st.edges ++ [s(u, v)]
        x := Function.update st.x s(u, v) 1
        α := st.α
        β := st.β
        vtype := Function.update (Function.update st.vtype u .isolated) v .isolated
        parent := st.parent
        isRoot := st.isRoot
        isGrowing := Function.update st.isGrowing s(u, v) false
        nonTrivReps := st.nonTrivReps } := by rfl

/-- Algorithm 2 Case 2 (`main.tex:510-513`): growing edge `s(u, v)` from isolated edge `s(a, u)`. -/
noncomputable def ForestMCMState.stepGrowFromIsolated [DecidableEq V]
    (st : ForestMCMState V) (u v a : V) : ForestMCMState V where
  edges := st.edges ++ [s(u, v)]
  x := Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8)
  α := Function.update st.α u (6 / 8)
  β := st.β
  vtype := Function.update (Function.update (Function.update st.vtype u .typeA) a .leaf) v .leaf
  parent := Function.update (Function.update st.parent a (some u)) v (some u)
  isRoot := Function.update st.isRoot u true
  isGrowing := Function.update (Function.update st.isGrowing s(a, u) true) s(u, v) true
  nonTrivReps := insert u st.nonTrivReps

theorem ForestMCMState.stepGrowFromIsolated_eq [DecidableEq V]
    (st : ForestMCMState V) (u v a : V) :
    st.stepGrowFromIsolated u v a =
      { edges := st.edges ++ [s(u, v)]
        x := Function.update (Function.update st.x s(a, u) (4 / 8)) s(u, v) (4 / 8)
        α := Function.update st.α u (6 / 8)
        β := st.β
        vtype := Function.update (Function.update (Function.update st.vtype u .typeA) a .leaf)
          v .leaf
        parent := Function.update (Function.update st.parent a (some u)) v (some u)
        isRoot := Function.update st.isRoot u true
        isGrowing := Function.update (Function.update st.isGrowing s(a, u) true) s(u, v) true
        nonTrivReps := insert u st.nonTrivReps } := by rfl

/-- Safe disposal step (`lem:safedisposal`, `main.tex:553-556`, `718-725`): if leaf `u` has an
unstable parent edge `s(p, u)` (`x ≥ 4/8`), lower `x(p, u)` to `3/8` and reduce `α(p)` by the
exact same amount `x(p, u) - 3/8`. -/
noncomputable def ForestMCMState.disposeLeafEdge [DecidableEq V]
    (st : ForestMCMState V) (u : V) : ForestMCMState V := by
  classical
  exact
    match st.parent u with
    | some p =>
      if 4 / 8 ≤ st.x s(p, u) then
        { st with
          x := Function.update st.x s(p, u) (3 / 8)
          α := Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) }
      else st
    | none => st

theorem ForestMCMState.disposeLeafEdge_eq [DecidableEq V] (st : ForestMCMState V) (u : V) :
    st.disposeLeafEdge u = by
      classical
      exact
        match st.parent u with
        | some p =>
          if 4 / 8 ≤ st.x s(p, u) then
            { st with
              x := Function.update st.x s(p, u) (3 / 8)
              α := Function.update st.α p (st.α p - (st.x s(p, u) - 3 / 8)) }
          else st
        | none => st := by rfl

/-- Algorithm 2 Case 3 when parent `u` is currently a `leaf` (`main.tex:514-521`). -/
noncomputable def ForestMCMState.stepGrowLeaf [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V :=
  let st₁ := st.disposeLeafEdge u
  let x_uv := 1 - incidentSum st₁.edges st₁.x u
  { st₁ with
    edges := st₁.edges ++ [s(u, v)]
    x := Function.update st₁.x s(u, v) x_uv
    α := Function.update st₁.α u x_uv
    vtype := Function.update (Function.update st₁.vtype u .typeA) v .leaf
    parent := Function.update st₁.parent v (some u)
    isGrowing := Function.update st₁.isGrowing s(u, v) true }

theorem ForestMCMState.stepGrowLeaf_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepGrowLeaf u v =
      let st₁ := st.disposeLeafEdge u
      let x_uv := 1 - incidentSum st₁.edges st₁.x u
      { st₁ with
        edges := st₁.edges ++ [s(u, v)]
        x := Function.update st₁.x s(u, v) x_uv
        α := Function.update st₁.α u x_uv
        vtype := Function.update (Function.update st₁.vtype u .typeA) v .leaf
        parent := Function.update st₁.parent v (some u)
        isGrowing := Function.update st₁.isGrowing s(u, v) true } := by rfl

/-- Algorithm 2 Case 3 when parent `u` is currently `typeA` (`main.tex:501, 514-521`):
lower every unstable growing edge incident to `u` (`x ≥ 4/8`, all child edges of `u`) to `3/8`,
then match `s(u, v)` to `1 - x_after(u)` and update `α(u)` by the net change. -/
noncomputable def ForestMCMState.stepGrowTypeA [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V := by
  classical
  exact
    let U := st.edges.toFinset.filter (fun e' ↦ st.isGrowing e' = true ∧ u ∈ e' ∧ 4 / 8 ≤ st.x e')
    let x_disp : Sym2 V → ℝ := fun e' ↦ if e' ∈ U then 3 / 8 else st.x e'
    let Δ := ∑ e' ∈ U, (st.x e' - 3 / 8)
    let x_uv := 1 - incidentSum st.edges x_disp u
    { st with
      edges := st.edges ++ [s(u, v)]
      x := Function.update x_disp s(u, v) x_uv
      α := Function.update st.α u (st.α u - Δ + x_uv)
      vtype := Function.update st.vtype v .leaf
      parent := Function.update st.parent v (some u)
      isGrowing := Function.update st.isGrowing s(u, v) true }

theorem ForestMCMState.stepGrowTypeA_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepGrowTypeA u v = by
      classical
      exact
        let U := st.edges.toFinset.filter
          (fun e' ↦ st.isGrowing e' = true ∧ u ∈ e' ∧ 4 / 8 ≤ st.x e')
        let x_disp : Sym2 V → ℝ := fun e' ↦ if e' ∈ U then 3 / 8 else st.x e'
        let Δ := ∑ e' ∈ U, (st.x e' - 3 / 8)
        let x_uv := 1 - incidentSum st.edges x_disp u
        { st with
          edges := st.edges ++ [s(u, v)]
          x := Function.update x_disp s(u, v) x_uv
          α := Function.update st.α u (st.α u - Δ + x_uv)
          vtype := Function.update st.vtype v .leaf
          parent := Function.update st.parent v (some u)
          isGrowing := Function.update st.isGrowing s(u, v) true } := by rfl

/-- Unsafe-disposal helper shared by Algorithm 3 (`main.tex:629-633`) and Algorithm 4
(`main.tex:732-736`): if `u` is unsafe, dispose `1/8` from the incident edge carrying uncertain
dual `1/8` and clear its uncertain dual. -/
noncomputable def ForestMCMState.makeSafeIfUnsafe [DecidableEq V]
    (st : ForestMCMState V) (u : V) : ForestMCMState V := by
  classical
  exact
    if h : st.IsUnsafe u ∧ ∃ e ∈ st.edges, u ∈ e ∧ st.β e = 1 / 8 then
      let e_unc := h.2.choose
      { st with
        x := Function.update st.x e_unc (st.x e_unc - 1 / 8)
        β := Function.update st.β e_unc 0 }
    else st

theorem ForestMCMState.makeSafeIfUnsafe_eq [DecidableEq V] (st : ForestMCMState V) (u : V) :
    st.makeSafeIfUnsafe u = by
      classical
      exact
        if h : st.IsUnsafe u ∧ ∃ e ∈ st.edges, u ∈ e ∧ st.β e = 1 / 8 then
          let e_unc := h.2.choose
          { st with
            x := Function.update st.x e_unc (st.x e_unc - 1 / 8)
            β := Function.update st.β e_unc 0 }
        else st := by rfl

/-- Algorithm 3 (`alg:FracMCMgotoB`, `main.tex:625-638`): growing edge `s(u, v)` to a Type B
vertex `u`. -/
noncomputable def ForestMCMState.stepGrowTypeB [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V :=
  let st₁ := st.makeSafeIfUnsafe u
  let x_uv := max (5 / 8 - st₁.α u) 0
  { st₁ with
    edges := st₁.edges ++ [s(u, v)]
    x := Function.update st₁.x s(u, v) x_uv
    α := Function.update st₁.α u (st₁.α u + x_uv)
    vtype := Function.update st₁.vtype v .leaf
    parent := Function.update st₁.parent v (some u)
    isGrowing := Function.update st₁.isGrowing s(u, v) true }

theorem ForestMCMState.stepGrowTypeB_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepGrowTypeB u v =
      let st₁ := st.makeSafeIfUnsafe u
      let x_uv := max (5 / 8 - st₁.α u) 0
      { st₁ with
        edges := st₁.edges ++ [s(u, v)]
        x := Function.update st₁.x s(u, v) x_uv
        α := Function.update st₁.α u (st₁.α u + x_uv)
        vtype := Function.update st₁.vtype v .leaf
        parent := Function.update st₁.parent v (some u)
        isGrowing := Function.update st₁.isGrowing s(u, v) true } := by rfl

/-- Combined growing-edge transition when `u` is already active and `v` is new. -/
noncomputable def ForestMCMState.stepGrowing [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V :=
  match st.vtype u with
  | .isolated => by
    classical
    exact
      if h : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then st.stepGrowFromIsolated u v h.choose
      else { st with edges := st.edges ++ [s(u, v)] }
  | .leaf => st.stepGrowLeaf u v
  | .typeA => st.stepGrowTypeA u v
  | .typeB => st.stepGrowTypeB u v
  | .inactive => { st with edges := st.edges ++ [s(u, v)] }

theorem ForestMCMState.stepGrowing_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepGrowing u v =
      match st.vtype u with
      | .isolated =>
        (by
          classical
          exact
            if h : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then st.stepGrowFromIsolated u v h.choose
            else { st with edges := st.edges ++ [s(u, v)] })
      | .leaf => st.stepGrowLeaf u v
      | .typeA => st.stepGrowTypeA u v
      | .typeB => st.stepGrowTypeB u v
      | .inactive => { st with edges := st.edges ++ [s(u, v)] } := by rfl

/-- Remove an isolated edge `s(a, u)` from state `st` (used to view trivial merges via virtual
growing-edge order, `main.tex:582`). -/
def ForestMCMState.eraseIsolated [DecidableEq V] (st : ForestMCMState V) (a u : V) :
    ForestMCMState V where
  edges := st.edges.erase s(a, u)
  x := Function.update st.x s(a, u) 0
  α := st.α
  β := st.β
  vtype := Function.update (Function.update st.vtype a .inactive) u .inactive
  parent := st.parent
  isRoot := st.isRoot
  isGrowing := st.isGrowing
  nonTrivReps := st.nonTrivReps

theorem ForestMCMState.eraseIsolated_eq [DecidableEq V] (st : ForestMCMState V) (a u : V) :
    st.eraseIsolated a u =
      { edges := st.edges.erase s(a, u)
        x := Function.update st.x s(a, u) 0
        α := st.α
        β := st.β
        vtype := Function.update (Function.update st.vtype a .inactive) u .inactive
        parent := st.parent
        isRoot := st.isRoot
        isGrowing := st.isGrowing
        nonTrivReps := st.nonTrivReps } := by rfl

/-- Trivial merge (`main.tex:582`) of an isolated edge `s(a, u)` with a non-trivial tree at `v`
via `s(u, v)`: virtually grow `s(v, u)` then `s(u, a)`. -/
noncomputable def ForestMCMState.stepTrivialMerge1 [DecidableEq V]
    (st : ForestMCMState V) (u v a : V) : ForestMCMState V :=
  let st0 := st.eraseIsolated a u
  let st1 := st0.stepGrowing v u
  let st2 := st1.stepGrowLeaf u a
  { st2 with edges := st.edges ++ [s(u, v)] }

theorem ForestMCMState.stepTrivialMerge1_eq [DecidableEq V]
    (st : ForestMCMState V) (u v a : V) :
    st.stepTrivialMerge1 u v a =
      let st0 := st.eraseIsolated a u
      let st1 := st0.stepGrowing v u
      let st2 := st1.stepGrowLeaf u a
      { st2 with edges := st.edges ++ [s(u, v)] } := by rfl

/-- Trivial merge (`main.tex:582`) of two isolated edges `s(a, u)` and `s(v, b)` via `s(u, v)`:
virtually grow `s(u, v)` from `s(a, u)` and then `s(v, b)` from leaf `v`. -/
noncomputable def ForestMCMState.stepTrivialMerge2 [DecidableEq V]
    (st : ForestMCMState V) (u v a b : V) : ForestMCMState V :=
  let st0 := st.eraseIsolated v b
  let st1 := st0.stepGrowFromIsolated u v a
  let st2 := st1.stepGrowLeaf v b
  { st2 with edges := st.edges ++ [s(u, v)] }

theorem ForestMCMState.stepTrivialMerge2_eq [DecidableEq V]
    (st : ForestMCMState V) (u v a b : V) :
    st.stepTrivialMerge2 u v a b =
      let st0 := st.eraseIsolated v b
      let st1 := st0.stepGrowFromIsolated u v a
      let st2 := st1.stepGrowLeaf v b
      { st2 with edges := st.edges ++ [s(u, v)] } := by rfl

/-- Repaired Algorithm 4 (`alg:FracMCMmerge`, `main.tex:708-742`): perform leaf parent-edge
disposal BEFORE branching on `α(u) + α(v) ≥ 3/8` so merged former leaves always satisfy
`inv:stableB` (2) and `inv:unsafe`. -/
noncomputable def ForestMCMState.stepNonTrivialMerge [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V := by
  classical
  exact
    let st₁ := if st.vtype u = .leaf then st.disposeLeafEdge u else st
    let st₂ := if st₁.vtype v = .leaf then st₁.disposeLeafEdge v else st₁
    let reps' :=
      if h : ∃ r ∈ st₂.nonTrivReps, (graphOfEdges st.edges).Reachable v r then
        st₂.nonTrivReps.erase h.choose
      else st₂.nonTrivReps
    if 3 / 8 ≤ st₂.α u + st₂.α v then
      -- No-matching merge (`x(u, v) = 0`, `main.tex:674-678, 712-716`):
      let αu := if st₂.vtype u = .leaf then 2 / 8
                else if st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8 then 3 / 8 else st₂.α u
      let αv := if st₂.vtype v = .leaf then 2 / 8
                else if st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8 then 3 / 8 else st₂.α v
      let tu := if st₂.vtype u = .leaf then .typeB else st₂.vtype u
      let tv := if st₂.vtype v = .leaf then .typeB else st₂.vtype v
      { st₂ with
        edges := st.edges ++ [s(u, v)]
        x := Function.update st₂.x s(u, v) 0
        α := Function.update (Function.update st₂.α u αu) v αv
        vtype := Function.update (Function.update st₂.vtype u tu) v tv
        isGrowing := Function.update st₂.isGrowing s(u, v) false
        nonTrivReps := reps' }
    else if st₂.vtype u = .leaf ∧ st₂.vtype v = .leaf then
      -- Both leaves (`main.tex:726-729`):
      { st₂ with
        edges := st.edges ++ [s(u, v)]
        x := Function.update st₂.x s(u, v) (3 / 8)
        α := Function.update (Function.update st₂.α u (2 / 8)) v (2 / 8)
        β := Function.update st₂.β s(u, v) (1 / 8)
        vtype := Function.update (Function.update st₂.vtype u .typeB) v .typeB
        isGrowing := Function.update st₂.isGrowing s(u, v) false
        nonTrivReps := reps' }
    else if st₂.vtype u = .leaf then
      -- `u` is leaf, `v` is Type B with `α(v) = 2/8` (`main.tex:730-740`):
      let st₃ := st₂.makeSafeIfUnsafe v
      { st₃ with
        edges := st.edges ++ [s(u, v)]
        x := Function.update st₃.x s(u, v) (1 / 8)
        α := Function.update (Function.update st₃.α u (2 / 8)) v (3 / 8)
        vtype := Function.update st₃.vtype u .typeB
        isGrowing := Function.update st₃.isGrowing s(u, v) false
        nonTrivReps := reps' }
    else
      -- Symmetric case: `v` is leaf, `u` is Type B with `α(u) = 2/8`:
      let st₃ := st₂.makeSafeIfUnsafe u
      { st₃ with
        edges := st.edges ++ [s(u, v)]
        x := Function.update st₃.x s(u, v) (1 / 8)
        α := Function.update (Function.update st₃.α v (2 / 8)) u (3 / 8)
        vtype := Function.update st₃.vtype v .typeB
        isGrowing := Function.update st₃.isGrowing s(u, v) false
        nonTrivReps := reps' }

theorem ForestMCMState.stepNonTrivialMerge_eq [DecidableEq V]
    (st : ForestMCMState V) (u v : V) :
    st.stepNonTrivialMerge u v = by
      classical
      exact
        let st₁ := if st.vtype u = .leaf then st.disposeLeafEdge u else st
        let st₂ := if st₁.vtype v = .leaf then st₁.disposeLeafEdge v else st₁
        let reps' :=
          if h : ∃ r ∈ st₂.nonTrivReps, (graphOfEdges st.edges).Reachable v r then
            st₂.nonTrivReps.erase h.choose
          else st₂.nonTrivReps
        if 3 / 8 ≤ st₂.α u + st₂.α v then
          let αu := if st₂.vtype u = .leaf then 2 / 8
                    else if st₂.vtype u = .typeB ∧ st₂.α u = 2 / 8 then 3 / 8 else st₂.α u
          let αv := if st₂.vtype v = .leaf then 2 / 8
                    else if st₂.vtype v = .typeB ∧ st₂.α v = 2 / 8 then 3 / 8 else st₂.α v
          let tu := if st₂.vtype u = .leaf then .typeB else st₂.vtype u
          let tv := if st₂.vtype v = .leaf then .typeB else st₂.vtype v
          { st₂ with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st₂.x s(u, v) 0
            α := Function.update (Function.update st₂.α u αu) v αv
            vtype := Function.update (Function.update st₂.vtype u tu) v tv
            isGrowing := Function.update st₂.isGrowing s(u, v) false
            nonTrivReps := reps' }
        else if st₂.vtype u = .leaf ∧ st₂.vtype v = .leaf then
          { st₂ with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st₂.x s(u, v) (3 / 8)
            α := Function.update (Function.update st₂.α u (2 / 8)) v (2 / 8)
            β := Function.update st₂.β s(u, v) (1 / 8)
            vtype := Function.update (Function.update st₂.vtype u .typeB) v .typeB
            isGrowing := Function.update st₂.isGrowing s(u, v) false
            nonTrivReps := reps' }
        else if st₂.vtype u = .leaf then
          let st₃ := st₂.makeSafeIfUnsafe v
          { st₃ with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st₃.x s(u, v) (1 / 8)
            α := Function.update (Function.update st₃.α u (2 / 8)) v (3 / 8)
            vtype := Function.update st₃.vtype u .typeB
            isGrowing := Function.update st₃.isGrowing s(u, v) false
            nonTrivReps := reps' }
        else
          let st₃ := st₂.makeSafeIfUnsafe u
          { st₃ with
            edges := st.edges ++ [s(u, v)]
            x := Function.update st₃.x s(u, v) (1 / 8)
            α := Function.update (Function.update st₃.α v (2 / 8)) u (3 / 8)
            vtype := Function.update st₃.vtype v .typeB
            isGrowing := Function.update st₃.isGrowing s(u, v) false
            nonTrivReps := reps' } := by rfl

/-- Unified single-edge step of the Section 5 forest algorithm on arriving edge `e = s(u, v)`. -/
noncomputable def ForestMCMState.stepWith [DecidableEq V]
    (st : ForestMCMState V) (u v : V) : ForestMCMState V := by
  classical
  exact
    if st.vtype u = .inactive ∧ st.vtype v = .inactive then
      st.stepIsolated u v
    else if st.vtype v = .inactive then
      st.stepGrowing u v
    else if st.vtype u = .inactive then
      st.stepGrowing v u
    else if st.vtype u = .isolated ∧ st.vtype v = .isolated then
      if h1 : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then
        if h2 : ∃ b, b ≠ v ∧ s(v, b) ∈ st.edges then
          st.stepTrivialMerge2 u v h1.choose h2.choose
        else { st with edges := st.edges ++ [s(u, v)] }
      else { st with edges := st.edges ++ [s(u, v)] }
    else if st.vtype u = .isolated then
      if h1 : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then
        st.stepTrivialMerge1 u v h1.choose
      else { st with edges := st.edges ++ [s(u, v)] }
    else if st.vtype v = .isolated then
      if h2 : ∃ b, b ≠ v ∧ s(b, v) ∈ st.edges then
        st.stepTrivialMerge1 v u h2.choose
      else { st with edges := st.edges ++ [s(u, v)] }
    else
      st.stepNonTrivialMerge u v

theorem ForestMCMState.stepWith_eq [DecidableEq V] (st : ForestMCMState V) (u v : V) :
    st.stepWith u v = by
      classical
      exact
        if st.vtype u = .inactive ∧ st.vtype v = .inactive then
          st.stepIsolated u v
        else if st.vtype v = .inactive then
          st.stepGrowing u v
        else if st.vtype u = .inactive then
          st.stepGrowing v u
        else if st.vtype u = .isolated ∧ st.vtype v = .isolated then
          if h1 : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then
            if h2 : ∃ b, b ≠ v ∧ s(v, b) ∈ st.edges then
              st.stepTrivialMerge2 u v h1.choose h2.choose
            else { st with edges := st.edges ++ [s(u, v)] }
          else { st with edges := st.edges ++ [s(u, v)] }
        else if st.vtype u = .isolated then
          if h1 : ∃ a, a ≠ u ∧ s(a, u) ∈ st.edges then
            st.stepTrivialMerge1 u v h1.choose
          else { st with edges := st.edges ++ [s(u, v)] }
        else if st.vtype v = .isolated then
          if h2 : ∃ b, b ≠ v ∧ s(b, v) ∈ st.edges then
            st.stepTrivialMerge1 v u h2.choose
          else { st with edges := st.edges ++ [s(u, v)] }
        else
          st.stepNonTrivialMerge u v := by rfl

/-- Execute the Section 5 fractional forest algorithm on arrival sequence `L`. -/
noncomputable def forestMCMRun [DecidableEq V] (L : List (Sym2 V)) : ForestMCMState V := by
  classical
  exact L.foldl (fun st e ↦
    if h : ∃ u v, e = s(u, v) ∧ u ≠ v then
      st.stepWith h.choose h.choose_spec.choose
    else { st with edges := st.edges ++ [e] }) (ForestMCMState.empty V)

theorem forestMCMRun_nil [DecidableEq V] :
    forestMCMRun ([] : List (Sym2 V)) = ForestMCMState.empty V := by rfl

theorem forestMCMRun_append_step [DecidableEq V] {L : List (Sym2 V)} {e : Sym2 V}
    (hLe : IsForestArrival (L ++ [e])) :
    ∃ u v, e = s(u, v) ∧ u ≠ v ∧ s(u, v) ∉ L ∧ ¬ (graphOfEdges L).Reachable u v ∧
      forestMCMRun (L ++ [e]) = (forestMCMRun L).stepWith u v := by
  classical
  have hex : ∃ u v, e = s(u, v) ∧ u ≠ v := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        simpa [Sym2.mk_isDiag_iff] using hLe.simple.not_isDiag s(a, b) (by simp)
      exact ⟨a, b, rfl, hab⟩
  have hfold : forestMCMRun (L ++ [e]) =
      (if h : ∃ u v, e = s(u, v) ∧ u ≠ v then
        (forestMCMRun L).stepWith h.choose h.choose_spec.choose
      else { forestMCMRun L with edges := (forestMCMRun L).edges ++ [e] }) := by
    unfold forestMCMRun; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [hfold, dite_eq_left hex]
  set u := hex.choose
  set v := hex.choose_spec.choose
  have heq : e = s(u, v) := hex.choose_spec.choose_spec.1
  have huv : u ≠ v := hex.choose_spec.choose_spec.2
  have hnr := (heq ▸ hLe).not_reachable_of_append_singleton
  exact ⟨u, v, heq, huv, hnr.2.1, hnr.2.2, rfl⟩

/-! ### Complete Section 5 Invariant Bundle -/

/-- Complete inductive invariant maintained by the Section 5 fractional forest algorithm,
bundling Invariants `inv:2/8surplus`, `inv:fixtype`, `inv:typeA`, `inv:stable`, `inv:stableB`,
`inv:unsafe`, Proposition `prop:parent2`, primal feasibility, `1/8`-grid integrality, and
approximate dual feasibility on every non-isolated arrived edge. -/
structure ForestMCMInv [DecidableEq V] (L : List (Sym2 V)) (st : ForestMCMState V) : Prop where
  /-- Recorded edges equal `L`. -/
  edges_eq : st.edges = L
  /-- Primal fractional matching feasibility on `L`. -/
  feasible : IsFractionalMatching L st.x
  /-- Every edge value lies on the nonnegative `1/8`-grid. -/
  x_grid : ∀ e, IsEighthGrid (st.x e)
  /-- Every vertex dual lies on the nonnegative `1/8`-grid. -/
  α_grid : ∀ v, IsEighthGrid (st.α v)
  /-- Inactive vertices have zero dual. -/
  α_zero_inactive : ∀ v, v ∉ activeVerts L → st.α v = 0
  /-- Non-arrived edges have zero uncertain dual. -/
  β_zero_notMem : ∀ e, e ∉ L → st.β e = 0
  /-- `vtype v = .inactive` iff `v` is not active in `L`. -/
  vtype_inactive : ∀ v, st.vtype v = .inactive ↔ v ∉ activeVerts L
  /-- `vtype v = .isolated` iff `v` lies in an isolated edge of `L`. -/
  vtype_isolated : ∀ v, st.vtype v = .isolated ↔ ∃ e, v ∈ e ∧ IsIsolatedEdge L e
  /-- Every isolated edge has `x = 1`, `β = 0`, and `isGrowing = false`. -/
  iso_edge_x : ∀ e, IsIsolatedEdge L e → st.x e = 1 ∧ st.β e = 0 ∧ st.isGrowing e = false
  /-- Isolated vertices have `α = 0`, no parent, and are not roots. -/
  iso_vert_props : ∀ v, st.vtype v = .isolated →
    st.α v = 0 ∧ st.parent v = none ∧ st.isRoot v = false
  /-- Leaves have `α = 0`, are not roots, and have a unique incident edge (their parent edge). -/
  leaf_props : ∀ v, st.vtype v = .leaf →
    st.α v = 0 ∧ st.isRoot v = false ∧
    ∃ p, st.parent v = some p ∧ s(p, v) ∈ L ∧ st.isGrowing s(p, v) = true ∧
      ∀ e ∈ L, v ∈ e → e = s(p, v)
  /-- Roots are Type A and have no parent. -/
  root_props : ∀ r, st.isRoot r = true → st.vtype r = .typeA ∧ st.parent r = none
  /-- Every parent link corresponds to an arrived growing edge with Type A/B parent. -/
  parent_spec : ∀ c p, st.parent c = some p →
    c ≠ p ∧ s(p, c) ∈ L ∧ st.isGrowing s(p, c) = true ∧
    (st.vtype p = .typeA ∨ st.vtype p = .typeB) ∧
    st.vtype c ≠ .inactive ∧ st.vtype c ≠ .isolated
  /-- Parent relation is asymmetric. -/
  parent_asymm : ∀ a b, st.parent a = some b → st.parent b ≠ some a
  /-- Every arrived growing edge is oriented from parent to child. -/
  growing_edge_oriented : ∀ e ∈ L, st.isGrowing e = true →
    ∃ p c, e = s(p, c) ∧ st.parent c = some p
  /-- Non-isolated merging edges connect non-leaves; positive ones connect Type B vertices. -/
  merging_edge_props : ∀ e ∈ L, st.isGrowing e = false → ¬ IsIsolatedEdge L e →
    ∃ u v, e = s(u, v) ∧
      (st.vtype u = .typeA ∨ st.vtype u = .typeB) ∧
      (st.vtype v = .typeA ∨ st.vtype v = .typeB) ∧
      (0 < st.x e → st.vtype u = .typeB ∧ st.vtype v = .typeB)
  /-- Non-root Type A vertices have a parent. -/
  nonroot_typeA_has_parent : ∀ u, st.vtype u = .typeA → st.isRoot u = false →
    ∃ p, st.parent u = some p
  /-- Type A vertices have no positive incident merging edges (`main.tex:489`). -/
  typeA_no_pos_merging : ∀ u, st.vtype u = .typeA →
    ∀ e ∈ L, u ∈ e → st.isGrowing e = false → st.x e = 0
  /-- Proposition `prop:parent2` (`main.tex:526-533`) for Type A vertices. -/
  typeA_parent_only : ∀ u, st.vtype u = .typeA →
    st.α u = st.childSum u - (if st.isRoot u then 2 / 8 else 0)
  /-- Invariant `inv:typeA` (`main.tex:537-540`). -/
  typeA_inv : ∀ u, st.vtype u = .typeA →
    3 / 8 ≤ st.α u ∧ ((∃ c, st.parent c = some u ∧ st.vtype c = .leaf) → 5 / 8 ≤ st.α u)
  /-- Structural characterization of unstable growing edges (`lem:safedisposal`, `main.tex:553`). -/
  unstable_spec : ∀ c p, st.parent c = some p → 4 / 8 ≤ st.x s(p, c) →
    st.vtype c = .leaf ∧ st.vtype p = .typeA ∧
    ((st.isRoot p = true ∧ st.x s(p, c) = 4 / 8 ∧
        ∃ c', c' ≠ c ∧ st.parent c' = some p ∧
          (∀ d, st.parent d = some p → d = c ∨ d = c') ∧
          ((st.vtype c' = .leaf ∧ st.x s(p, c') = 4 / 8) ∨
           (st.vtype c' ≠ .leaf ∧ st.x s(p, c') = 3 / 8))) ∨
     (st.isRoot p = false ∧
        ((∀ d, st.parent d = some p → d = c) ∨
         3 / 8 ≤ st.childSum p - st.x s(p, c))))
  /-- Invariant `inv:stableB` (2), `inv:unsafe` lower bound, and Lemma `lem:growB_5/8`. -/
  typeB_inv : ∀ u, st.vtype u = .typeB →
    2 / 8 ≤ st.α u ∧
    (∀ e ∈ L, u ∈ e → st.isGrowing e = true → st.x e ≤ 3 / 8) ∧
    ((∃ c, st.parent c = some u) → 5 / 8 ≤ st.α u)
  /-- Uncertain edge dual specification (`main.tex:606`). -/
  β_spec : ∀ e ∈ L, st.β e = 0 ∨
    (st.β e = 1 / 8 ∧ st.isGrowing e = false ∧ ¬ IsIsolatedEdge L e ∧ st.x e = 3 / 8 ∧
      ∃ u v, e = s(u, v) ∧ st.vtype u = .typeB ∧ st.vtype v = .typeB)
  /-- Distinct edges carrying uncertain `1/8` dual are vertex-disjoint. -/
  β_disjoint : ∀ e₁ ∈ L, ∀ e₂ ∈ L, e₁ ≠ e₂ → st.β e₁ = 1 / 8 → st.β e₂ = 1 / 8 →
    ∀ w, w ∈ e₁ → w ∉ e₂
  /-- Invariant `inv:unsafe` (`main.tex:599-602`). -/
  unsafe_spec : ∀ u, st.vtype u = .typeB →
    5 / 8 ≤ st.α u + 1 - incidentSum L st.x u ∨
    (st.α u = 2 / 8 ∧ incidentSum L st.x u = 6 / 8 ∧ ∃ e ∈ L, u ∈ e ∧ st.β e = 1 / 8)
  /-- Non-trivial component representatives are active non-isolated vertices. -/
  reps_valid : ∀ r ∈ st.nonTrivReps, r ∈ activeVerts L ∧ st.vtype r ≠ .isolated
  /-- Distinct representatives belong to distinct connected components of `graphOfEdges L`. -/
  reps_disj : ∀ r₁ ∈ st.nonTrivReps, ∀ r₂ ∈ st.nonTrivReps, r₁ ≠ r₂ →
    ¬ (graphOfEdges L).Reachable r₁ r₂
  /-- Every non-isolated active vertex is reachable from some representative. -/
  reps_cover : ∀ w ∈ activeVerts L, st.vtype w ≠ .isolated →
    ∃ r ∈ st.nonTrivReps, (graphOfEdges L).Reachable w r
  /-- Surplus Invariant `inv:2/8surplus` (`main.tex:476-479`): every isolated edge carries surplus
  `1` and every non-trivial tree component carries surplus `2/8`. -/
  surplus : (∑ v ∈ activeVertsFinset L, st.α v) + (∑ e ∈ L.toFinset, st.β e) +
      ((isolatedEdgesFinset L).card : ℝ) + (2 / 8 : ℝ) * (st.nonTrivReps.card : ℝ) ≤
      fracCard L st.x
  /-- Approximate `5/8`-dual feasibility on every non-isolated arrived edge (including `β`). -/
  dual_feas : ∀ e ∈ L, ¬ IsIsolatedEdge L e → ∀ u v, e = s(u, v) →
    5 / 8 ≤ st.α u + st.α v + st.β e

/-! ### Base case, permutation invariance, and isolated-edge stripping -/

theorem forestMCMInv_nil [DecidableEq V] :
    ForestMCMInv ([] : List (Sym2 V)) (ForestMCMState.empty V) := by
  refine ⟨rfl,
    ⟨fun _ ↦ le_rfl, fun _ _ ↦ rfl, fun v ↦ by simp [incidentSum_eq_sum]⟩,
    fun _ ↦ isEighthGrid_zero, fun _ ↦ isEighthGrid_zero,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ by simp [ForestMCMState.empty],
    fun _ ↦ by
      simp only [ForestMCMState.empty, reduceCtorEq, false_iff]
      rintro ⟨e, _, h⟩; exact List.not_mem_nil h.mem,
    fun _ h ↦ absurd h.mem (List.not_mem_nil),
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ absurd h (List.not_mem_nil),
    fun _ h ↦ absurd h (List.not_mem_nil),
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ absurd h (List.not_mem_nil),
    fun _ h ↦ absurd h (List.not_mem_nil),
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp [ForestMCMState.empty] at h,
    fun _ h ↦ by simp at h,
    by
      have hiso : isolatedEdgesFinset ([] : List (Sym2 V)) = ∅ := by
        ext e
        simp only [mem_isolatedEdgesFinset, Finset.notMem_empty, iff_false]
        intro h; exact List.not_mem_nil h.mem
      have hact : activeVertsFinset ([] : List (Sym2 V)) = ∅ := by
        ext v; simp [mem_activeVertsFinset_iff]
      rw [hiso, hact, fracCard_eq_sum]
      simp [ForestMCMState.empty],
    fun _ h ↦ absurd h (List.not_mem_nil)⟩

private theorem graphOfEdges_perm {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) :
    graphOfEdges L₁ = graphOfEdges L₂ := by
  ext u v
  simp only [graphOfEdges_adj, hp.mem_iff]

private theorem activeVerts_perm {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) :
    activeVerts L₁ = activeVerts L₂ := by
  ext v; simp only [mem_activeVerts_iff, hp.mem_iff]

private theorem activeVertsFinset_perm [DecidableEq V] {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) :
    activeVertsFinset L₁ = activeVertsFinset L₂ := by
  ext v; simp only [mem_activeVertsFinset_iff, activeVerts_perm hp]

private theorem toFinset_perm [DecidableEq V] {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂) :
    L₁.toFinset = L₂.toFinset := by
  ext e; simp only [List.mem_toFinset, hp.mem_iff]

theorem isForestArrival_perm {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂)
    (h : IsForestArrival L₁) : IsForestArrival L₂ :=
  ⟨⟨hp.nodup_iff.mp h.simple.nodup, fun e he ↦ h.simple.not_isDiag e (hp.symm.subset he)⟩,
   graphOfEdges_perm hp ▸ h.acyclic⟩

/-- `ForestMCMInv` is invariant under permuting the edge arrival list `L`. -/
theorem forestMCMInv_perm [DecidableEq V] {L₁ L₂ : List (Sym2 V)} (hp : L₁.Perm L₂)
    {st : ForestMCMState V} (hinv : ForestMCMInv L₁ st) :
    ForestMCMInv L₂ { st with edges := L₂ } := by
  have hmem : ∀ e, e ∈ L₁ ↔ e ∈ L₂ := fun _ ↦ hp.mem_iff
  have hact := activeVerts_perm hp
  have hactF := activeVertsFinset_perm hp
  have htoF := toFinset_perm hp
  have hgr := graphOfEdges_perm hp
  have hisoF := isolatedEdgesFinset_perm hp
  have hinc : ∀ x w, incidentSum L₁ x w = incidentSum L₂ x w := fun x w ↦ by
    rw [incidentSum_eq_sum, incidentSum_eq_sum, htoF]
  have hfc : ∀ x, fracCard L₁ x = fracCard L₂ x := fun x ↦ by
    rw [fracCard_eq_sum, fracCard_eq_sum, htoF]
  have hcs : ∀ u, ({ st with edges := L₂ }).childSum u = st.childSum u := fun u ↦ by
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq, hinv.edges_eq, hactF]
  refine ⟨rfl,
    ⟨hinv.feasible.nonneg, fun e he ↦ hinv.feasible.zero_of_notMem e (by rwa [hmem]),
      fun w ↦ hinc st.x w ▸ hinv.feasible.incident_le_one w⟩,
    hinv.x_grid, hinv.α_grid,
    fun v hv ↦ hinv.α_zero_inactive v (hact.symm ▸ hv),
    fun e he ↦ hinv.β_zero_notMem e (by rwa [hmem]),
    fun v ↦ by simpa [hact] using hinv.vtype_inactive v,
    fun v ↦ (hinv.vtype_isolated v).trans
      ⟨fun ⟨e, hve, hi⟩ ↦ ⟨e, hve, (isIsolatedEdge_perm hp).mp hi⟩,
       fun ⟨e, hve, hi⟩ ↦ ⟨e, hve, (isIsolatedEdge_perm hp).mpr hi⟩⟩,
    fun e hi ↦ hinv.iso_edge_x e ((isIsolatedEdge_perm hp).mpr hi),
    hinv.iso_vert_props,
    fun v hv ↦ by
      obtain ⟨h1, h2, p, hp1, hp2, hp3, hp4⟩ := hinv.leaf_props v hv
      exact ⟨h1, h2, p, hp1, (hmem _).mp hp2, hp3, fun e he hve ↦ hp4 e ((hmem _).mpr he) hve⟩,
    hinv.root_props,
    fun c p hcp ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c p hcp
      exact ⟨h1, (hmem _).mp h2, h3, h4, h5, h6⟩,
    hinv.parent_asymm,
    fun e he hg ↦ hinv.growing_edge_oriented e ((hmem _).mpr he) hg,
    fun e he hg hni ↦ hinv.merging_edge_props e ((hmem _).mpr he) hg
      (fun hi ↦ hni ((isIsolatedEdge_perm hp).mp hi)),
    hinv.nonroot_typeA_has_parent,
    fun u hu e he hue hg ↦ hinv.typeA_no_pos_merging u hu e ((hmem _).mpr he) hue hg,
    fun u hu ↦ by rw [hcs u]; exact hinv.typeA_parent_only u hu,
    hinv.typeA_inv,
    fun c p hcp hx ↦ by
      have hu := hinv.unstable_spec c p hcp hx
      simpa [hcs p] using hu,
    fun u hu ↦ by
      obtain ⟨h1, h2, h3⟩ := hinv.typeB_inv u hu
      exact ⟨h1, fun e he ↦ h2 e ((hmem _).mpr he), h3⟩,
    fun e he ↦ by
      rcases hinv.β_spec e ((hmem _).mpr he) with h0 | ⟨hb, hg, hni, hx, rest⟩
      · exact Or.inl h0
      · exact Or.inr ⟨hb, hg, fun hi ↦ hni ((isIsolatedEdge_perm hp).mpr hi), hx, rest⟩,
    fun e₁ h1 e₂ h2 ↦ hinv.β_disjoint e₁ ((hmem _).mpr h1) e₂ ((hmem _).mpr h2),
    fun u hu ↦ by simpa [hinc, hmem] using hinv.unsafe_spec u hu,
    fun r hr ↦ by simpa [hact] using hinv.reps_valid r hr,
    fun r₁ h1 r₂ h2 hne ↦ by simpa [hgr] using hinv.reps_disj r₁ h1 r₂ h2 hne,
    fun w hw hni ↦ by simpa [hgr] using hinv.reps_cover w (hact ▸ hw) hni,
    by simpa [hactF, htoF, hisoF, hfc] using hinv.surplus,
    fun e he hni u v heq ↦
      hinv.dual_feas e ((hmem _).mpr he) (fun hi ↦ hni ((isIsolatedEdge_perm hp).mp hi)) u v heq⟩

/-- Stripping an isolated edge `s(a, u)` from a valid forest state preserves `ForestMCMInv` on
`L.erase s(a, u)`. -/
theorem forestMCMInv_eraseIsolated [DecidableEq V] {L : List (Sym2 V)}
    (hL : IsForestArrival L) {st : ForestMCMState V} (hinv : ForestMCMInv L st)
    {a u : V} (hau : a ≠ u) (hiso : IsIsolatedEdge L s(a, u)) :
    IsForestArrival (L.erase s(a, u)) ∧
    ForestMCMInv (L.erase s(a, u)) (st.eraseIsolated a u) ∧
    a ∉ activeVerts (L.erase s(a, u)) ∧
    u ∉ activeVerts (L.erase s(a, u)) := by
  classical
  set L' := L.erase s(a, u)
  have hmem_L' : ∀ e, e ∈ L' ↔ e ∈ L ∧ e ≠ s(a, u) := fun e ↦ by
    simpa [L', and_comm] using hL.simple.nodup.mem_erase_iff (a := e) (b := s(a, u))
  have hL'_for : IsForestArrival L' :=
    ⟨⟨hL.simple.nodup.erase _, fun e he ↦ hL.simple.not_isDiag e ((hmem_L' e).mp he).1⟩,
     hL.acyclic.anti (graphOfEdges_mono fun e he ↦ ((hmem_L' e).mp he).1)⟩
  have ha_not : a ∉ activeVerts L' := by
    rw [mem_activeVerts_iff]; rintro ⟨e, he, hae⟩
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    exact hiso.disjoint_other e heL hne a (by simp) hae
  have hu_not : u ∉ activeVerts L' := by
    rw [mem_activeVerts_iff]; rintro ⟨e, he, hue⟩
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    exact hiso.disjoint_other e heL hne u (by simp) hue
  have hact' : ∀ w, w ∈ activeVerts L' ↔ w ∈ activeVerts L ∧ w ≠ a ∧ w ≠ u := by
    intro w
    constructor
    · intro hw
      obtain ⟨e, he, hwe⟩ := mem_activeVerts_iff.mp hw
      obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
      refine ⟨mem_activeVerts_iff.mpr ⟨e, heL, hwe⟩, fun h ↦ ha_not (h ▸ hw),
        fun h ↦ hu_not (h ▸ hw)⟩
    · rintro ⟨hw, hwa, hwu⟩
      obtain ⟨e, he, hwe⟩ := mem_activeVerts_iff.mp hw
      have hne : e ≠ s(a, u) := fun h ↦ by
        rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwa hwu
      exact mem_activeVerts_iff.mpr ⟨e, (hmem_L' e).mpr ⟨he, hne⟩, hwe⟩
  have hvt_a : st.vtype a = .isolated := (hinv.vtype_isolated a).mpr ⟨s(a, u), by simp, hiso⟩
  have hvt_u : st.vtype u = .isolated := (hinv.vtype_isolated u).mpr ⟨s(a, u), by simp, hiso⟩
  have hiso_eq : ∀ e, IsIsolatedEdge L' e ↔ IsIsolatedEdge L e ∧ e ≠ s(a, u) := by
    intro e
    constructor
    · intro hi
      obtain ⟨heL, hne⟩ := (hmem_L' e).mp hi.mem
      refine ⟨⟨heL, fun e' he'L hne' w hwe hwe' ↦ ?_⟩, hne⟩
      by_cases he'au : e' = s(a, u)
      · subst he'au; exact hiso.disjoint_other e heL hne w hwe' hwe
      · exact hi.disjoint_other e' ((hmem_L' e').mpr ⟨he'L, he'au⟩) hne' w hwe hwe'
    · rintro ⟨hi, hne⟩
      exact ⟨(hmem_L' e).mpr ⟨hi.mem, hne⟩, fun e' he' hne' w hwe ↦
        hi.disjoint_other e' ((hmem_L' e').mp he').1 hne' w hwe⟩
  have htoF_L' : L'.toFinset = L.toFinset.erase s(a, u) := by
    ext e; simp [Finset.mem_erase, hmem_L', and_comm]
  have hisoF_L' : isolatedEdgesFinset L' = (isolatedEdgesFinset L).erase s(a, u) := by
    ext e; simp [mem_isolatedEdgesFinset, Finset.mem_erase, hiso_eq, and_comm]
  have hactF_L' : activeVertsFinset L' = ((activeVertsFinset L).erase a).erase u := by
    ext w
    simp [mem_activeVertsFinset_iff, Finset.mem_erase, hact', and_comm, and_left_comm, and_assoc]
  have hinc_L' : ∀ w, incidentSum L' (Function.update st.x s(a, u) 0) w =
      if w = a ∨ w = u then 0 else incidentSum L st.x w := by
    intro w
    by_cases hw : w = a ∨ w = u
    · rw [ite_eq_left hw, incidentSum_eq_sum]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have he' := (Finset.mem_filter.mp he).1
      have hwe := (Finset.mem_filter.mp he).2
      exfalso
      rcases hw with rfl | rfl
      · exact ha_not (mem_activeVerts_iff.mpr ⟨e, List.mem_toFinset.mp he', hwe⟩)
      · exact hu_not (mem_activeVerts_iff.mpr ⟨e, List.mem_toFinset.mp he', hwe⟩)
    · rw [ite_eq_right hw, incidentSum_eq_sum, incidentSum_eq_sum, htoF_L']
      have hfilt : (L.toFinset.erase s(a, u)).filter (w ∈ ·) = L.toFinset.filter (w ∈ ·) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, he⟩, hwe⟩; exact ⟨he, hwe⟩
        · rintro ⟨he, hwe⟩
          refine ⟨⟨fun h ↦ hw (by rw [h, Sym2.mem_iff] at hwe; exact hwe), he⟩, hwe⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne : e ≠ s(a, u) := fun h ↦ hw (by
        have hwe := (Finset.mem_filter.mp he).2; rw [h, Sym2.mem_iff] at hwe; exact hwe)
      exact Function.update_of_ne hne 0 st.x
  have hreach_L' : ∀ x y, x ≠ a → x ≠ u →
      ((graphOfEdges L').Reachable x y ↔ (graphOfEdges L).Reachable x y) := by
    intro x y hxa hxu
    constructor
    · exact SimpleGraph.Reachable.mono (graphOfEdges_mono fun e he ↦ ((hmem_L' e).mp he).1)
    · intro hr; obtain ⟨p⟩ := hr
      have hsub : ∀ v w, (graphOfEdges L).Adj v w → v ≠ a → v ≠ u →
          (graphOfEdges L').Adj v w ∧ w ≠ a ∧ w ≠ u := by
        intro v w hadj hva hvu
        rw [graphOfEdges_adj] at hadj
        have hne : s(v, w) ≠ s(a, u) := fun h ↦ by
          have hv : v ∈ s(a, u) := h ▸ by simp
          rw [Sym2.mem_iff] at hv; exact hv.elim hva hvu
        have hwa : w ≠ a := fun h ↦ by
          subst h; exact hiso.disjoint_other s(v, w) hadj.2 hne w (by simp) (by simp)
        have hwu : w ≠ u := fun h ↦ by
          subst h; exact hiso.disjoint_other s(v, w) hadj.2 hne w (by simp) (by simp)
        exact ⟨graphOfEdges_adj.mpr ⟨hadj.1, (hmem_L' _).mpr ⟨hadj.2, hne⟩⟩, hwa, hwu⟩
      have hwalk : ∀ {x y : V} (q : (graphOfEdges L).Walk x y), x ≠ a → x ≠ u →
          (graphOfEdges L').Reachable x y := by
        intro x y q
        induction q with
        | nil => intro _ _; exact SimpleGraph.Reachable.refl _
        | @cons v w z hadj rest ih =>
          intro hva hvu
          obtain ⟨hadj', hwa, hwu⟩ := hsub v w hadj hva hvu
          exact hadj'.reachable.trans (ih hwa hwu)
      exact hwalk p hxa hxu
  have hcs_eq : ∀ w, w ≠ a → w ≠ u → (st.eraseIsolated a u).childSum w = st.childSum w := by
    intro w hwa hwu
    rw [ForestMCMState.childSum_eq, ForestMCMState.childSum_eq]
    dsimp only [ForestMCMState.eraseIsolated]
    rw [hinv.edges_eq]
    refine Finset.sum_congr ?_ fun c _ ↦ ?_
    · ext c
      change c ∈ (activeVertsFinset L').filter (fun c ↦ st.parent c = some w) ↔
        c ∈ (activeVertsFinset L).filter (fun c ↦ st.parent c = some w)
      simp only [Finset.mem_filter, mem_activeVertsFinset_iff, hact']
      constructor
      · rintro ⟨⟨hc, _, _⟩, hcw⟩; exact ⟨hc, hcw⟩
      · rintro ⟨hc, hcw⟩
        refine ⟨⟨hc, fun h ↦ ?_, fun h ↦ ?_⟩, hcw⟩
        · subst h; rw [(hinv.iso_vert_props c hvt_a).2.1] at hcw; simp at hcw
        · subst h; rw [(hinv.iso_vert_props c hvt_u).2.1] at hcw; simp at hcw
    · have hne : s(w, c) ≠ s(a, u) := fun h ↦ by
        have hw : w ∈ s(a, u) := h ▸ by simp
        rw [Sym2.mem_iff] at hw; exact hw.elim hwa hwu
      exact Function.update_of_ne hne 0 st.x
  refine ⟨hL'_for, ?_, ha_not, hu_not⟩
  refine ⟨by simp [ForestMCMState.eraseIsolated, hinv.edges_eq, L'], ?_, ?_, hinv.α_grid, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, hinv.parent_asymm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- feasible
    refine ⟨fun e ↦ ?_, fun e he ↦ ?_, fun w ↦ ?_⟩
    · dsimp only [ForestMCMState.eraseIsolated]
      by_cases h : e = s(a, u)
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]; exact hinv.feasible.nonneg e
    · dsimp only [ForestMCMState.eraseIsolated]
      by_cases h : e = s(a, u)
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
        exact hinv.feasible.zero_of_notMem e fun hm ↦ he ((hmem_L' e).mpr ⟨hm, h⟩)
    · dsimp only [ForestMCMState.eraseIsolated]; rw [hinc_L' w]
      split_ifs
      · norm_num
      · exact hinv.feasible.incident_le_one w
  · -- x_grid
    intro e; dsimp only [ForestMCMState.eraseIsolated]
    by_cases h : e = s(a, u)
    · rw [h, Function.update_self]; exact isEighthGrid_zero
    · rw [Function.update_of_ne h]; exact hinv.x_grid e
  · -- α_zero_inactive
    intro v hv
    by_cases hva : v = a
    · subst hva; exact (hinv.iso_vert_props v hvt_a).1
    · by_cases hvu : v = u
      · subst hvu; exact (hinv.iso_vert_props v hvt_u).1
      · exact hinv.α_zero_inactive v fun h ↦ hv ((hact' v).mpr ⟨h, hva, hvu⟩)
  · -- β_zero_notMem
    intro e he
    by_cases h : e = s(a, u)
    · rw [h]; exact (hinv.iso_edge_x s(a, u) hiso).2.1
    · exact hinv.β_zero_notMem e fun hm ↦ he ((hmem_L' e).mpr ⟨hm, h⟩)
  · -- vtype_inactive
    intro v; dsimp only [ForestMCMState.eraseIsolated]
    by_cases hvu : v = u
    · subst hvu; simp [hu_not]
    · rw [Function.update_of_ne hvu]
      by_cases hva : v = a
      · subst hva; simp [ha_not]
      · rw [Function.update_of_ne hva, hinv.vtype_inactive v, hact' v]
        simp [hva, hvu]
  · -- vtype_isolated
    intro v; dsimp only [ForestMCMState.eraseIsolated]
    by_cases hvu : v = u
    · subst hvu; simp only [Function.update_self, reduceCtorEq, false_iff]
      rintro ⟨e, hve, hi⟩; exact hu_not (mem_activeVerts_iff.mpr ⟨e, hi.mem, hve⟩)
    · rw [Function.update_of_ne hvu]
      by_cases hva : v = a
      · subst hva; simp only [Function.update_self, reduceCtorEq, false_iff]
        rintro ⟨e, hve, hi⟩; exact ha_not (mem_activeVerts_iff.mpr ⟨e, hi.mem, hve⟩)
      · rw [Function.update_of_ne hva, hinv.vtype_isolated v]
        constructor
        · rintro ⟨e, hve, hi⟩
          have hne : e ≠ s(a, u) := fun h ↦ by
            rw [h, Sym2.mem_iff] at hve; exact hve.elim hva hvu
          exact ⟨e, hve, (hiso_eq e).mpr ⟨hi, hne⟩⟩
        · rintro ⟨e, hve, hi⟩; exact ⟨e, hve, ((hiso_eq e).mp hi).1⟩
  · -- iso_edge_x
    intro e hi; obtain ⟨hiL, hne⟩ := (hiso_eq e).mp hi
    dsimp only [ForestMCMState.eraseIsolated]; rw [Function.update_of_ne hne]
    exact hinv.iso_edge_x e hiL
  · -- iso_vert_props
    intro v hv; dsimp only [ForestMCMState.eraseIsolated] at hv ⊢
    by_cases hvu : v = u
    · subst hvu; simp at hv
    · rw [Function.update_of_ne hvu] at hv
      by_cases hva : v = a
      · subst hva; simp at hv
      · rw [Function.update_of_ne hva] at hv; exact hinv.iso_vert_props v hv
  · -- leaf_props
    intro v hv; dsimp only [ForestMCMState.eraseIsolated] at hv ⊢
    have hvu : v ≠ u := fun h ↦ by subst h; simp at hv
    have hva : v ≠ a := fun h ↦ by subst h; simp [hau] at hv
    rw [Function.update_of_ne hvu, Function.update_of_ne hva] at hv
    obtain ⟨h1, h2, p, hp1, hp2, hp3, hp4⟩ := hinv.leaf_props v hv
    have hne : s(p, v) ≠ s(a, u) := fun h ↦ by
      have hv_in : v ∈ s(a, u) := h ▸ by simp
      rw [Sym2.mem_iff] at hv_in; exact hv_in.elim hva hvu
    exact ⟨h1, h2, p, hp1, (hmem_L' _).mpr ⟨hp2, hne⟩, hp3,
      fun e he hve ↦ hp4 e ((hmem_L' e).mp he).1 hve⟩
  · -- root_props
    intro r hr; obtain ⟨h1, h2⟩ := hinv.root_props r hr
    have hru : r ≠ u := fun h ↦ by subst h; rw [hvt_u] at h1; simp at h1
    have hra : r ≠ a := fun h ↦ by subst h; rw [hvt_a] at h1; simp at h1
    dsimp only [ForestMCMState.eraseIsolated]
    rw [Function.update_of_ne hru, Function.update_of_ne hra]; exact ⟨h1, h2⟩
  · -- parent_spec
    intro c p hcp; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.parent_spec c p hcp
    have hcu : c ≠ u := fun h ↦ by subst h; exact h6 hvt_u
    have hca : c ≠ a := fun h ↦ by subst h; exact h6 hvt_a
    have hpu : p ≠ u := fun h ↦ by
      subst h; rcases h4 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
    have hpa : p ≠ a := fun h ↦ by
      subst h; rcases h4 with h4 | h4 <;> rw [hvt_a] at h4 <;> simp at h4
    have hne : s(p, c) ≠ s(a, u) := fun h ↦ by
      have hc : c ∈ s(a, u) := h ▸ by simp
      rw [Sym2.mem_iff] at hc; exact hc.elim hca hcu
    dsimp only [ForestMCMState.eraseIsolated]
    rw [Function.update_of_ne hpu, Function.update_of_ne hpa,
      Function.update_of_ne hcu, Function.update_of_ne hca]
    exact ⟨h1, (hmem_L' _).mpr ⟨h2, hne⟩, h3, h4, h5, h6⟩
  · -- growing_edge_oriented
    intro e he hg; exact hinv.growing_edge_oriented e ((hmem_L' e).mp he).1 hg
  · -- merging_edge_props
    intro e he hg hni
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    have hniL : ¬ IsIsolatedEdge L e := fun hi ↦ hni ((hiso_eq e).mpr ⟨hi, hne⟩)
    obtain ⟨x, y, rfl, hx, hy, hpos⟩ := hinv.merging_edge_props e heL hg hniL
    have hxu : x ≠ u := fun h ↦ by
      subst h; rcases hx with hx | hx <;> rw [hvt_u] at hx <;> simp at hx
    have hxa : x ≠ a := fun h ↦ by
      subst h; rcases hx with hx | hx <;> rw [hvt_a] at hx <;> simp at hx
    have hyu : y ≠ u := fun h ↦ by
      subst h; rcases hy with hy | hy <;> rw [hvt_u] at hy <;> simp at hy
    have hya : y ≠ a := fun h ↦ by
      subst h; rcases hy with hy | hy <;> rw [hvt_a] at hy <;> simp at hy
    refine ⟨x, y, rfl, ?_, ?_, ?_⟩
    · dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hxu, Function.update_of_ne hxa]; exact hx
    · dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hyu, Function.update_of_ne hya]; exact hy
    · dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hne, Function.update_of_ne hxu, Function.update_of_ne hxa,
        Function.update_of_ne hyu, Function.update_of_ne hya]
      exact hpos
  · -- nonroot_typeA_has_parent
    intro w hw hnr; dsimp only [ForestMCMState.eraseIsolated] at hw ⊢
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    exact hinv.nonroot_typeA_has_parent w hw hnr
  · -- typeA_no_pos_merging
    intro w hw e he hwe hg; dsimp only [ForestMCMState.eraseIsolated] at hw ⊢
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    rw [Function.update_of_ne hne]
    exact hinv.typeA_no_pos_merging w hw e heL hwe hg
  · -- typeA_parent_only
    intro w hw; dsimp only [ForestMCMState.eraseIsolated] at hw
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    rw [hcs_eq w hwa hwu]; exact hinv.typeA_parent_only w hw
  · -- typeA_inv
    intro w hw; dsimp only [ForestMCMState.eraseIsolated] at hw
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    obtain ⟨h1, h2⟩ := hinv.typeA_inv w hw
    refine ⟨h1, fun ⟨c, hcw, hcl⟩ ↦ h2 ⟨c, hcw, ?_⟩⟩
    dsimp only [ForestMCMState.eraseIsolated] at hcl
    have hcu : c ≠ u := fun h ↦ by subst h; simp at hcl
    have hca : c ≠ a := fun h ↦ by subst h; simp [hau] at hcl
    rwa [Function.update_of_ne hcu, Function.update_of_ne hca] at hcl
  · -- unstable_spec
    intro c p hcp hx
    have hps := hinv.parent_spec c p hcp
    have hcu : c ≠ u := fun h ↦ by subst h; exact hps.2.2.2.2.2 hvt_u
    have hca : c ≠ a := fun h ↦ by subst h; exact hps.2.2.2.2.2 hvt_a
    have hpu : p ≠ u := fun h ↦ by
      subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_u] at h4 <;> simp at h4
    have hpa : p ≠ a := fun h ↦ by
      subst h; rcases hps.2.2.2.1 with h4 | h4 <;> rw [hvt_a] at h4 <;> simp at h4
    have hne : s(p, c) ≠ s(a, u) := fun h ↦ by
      have hc : c ∈ s(a, u) := h ▸ by simp
      rw [Sym2.mem_iff] at hc; exact hc.elim hca hcu
    dsimp only [ForestMCMState.eraseIsolated] at hx
    rw [Function.update_of_ne hne] at hx
    obtain ⟨hc_l, hp_A, hdisj⟩ := hinv.unstable_spec c p hcp hx
    have hc_l' : (st.eraseIsolated a u).vtype c = .leaf := by
      dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hcu, Function.update_of_ne hca]; exact hc_l
    have hp_A' : (st.eraseIsolated a u).vtype p = .typeA := by
      dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hpu, Function.update_of_ne hpa]; exact hp_A
    refine ⟨hc_l', hp_A', ?_⟩
    rcases hdisj with ⟨hr, hx4, c', hne', hc'p, hall, hc'case⟩ | ⟨hnr, hcase⟩
    · left
      have hps' := hinv.parent_spec c' p hc'p
      have hc'u : c' ≠ u := fun h ↦ by subst h; exact hps'.2.2.2.2.2 hvt_u
      have hc'a : c' ≠ a := fun h ↦ by subst h; exact hps'.2.2.2.2.2 hvt_a
      have hne_c' : s(p, c') ≠ s(a, u) := fun h ↦ by
        have hc' : c' ∈ s(a, u) := h ▸ by simp
        rw [Sym2.mem_iff] at hc'; exact hc'.elim hc'a hc'u
      have hx4' : (st.eraseIsolated a u).x s(p, c) = 4 / 8 := by
        dsimp only [ForestMCMState.eraseIsolated]; rw [Function.update_of_ne hne]; exact hx4
      refine ⟨hr, hx4', c', hne', hc'p, hall, ?_⟩
      dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hc'u, Function.update_of_ne hc'a, Function.update_of_ne hne_c']
      exact hc'case
    · right
      refine ⟨hnr, ?_⟩
      rw [hcs_eq p hpa hpu]
      dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hne]
      exact hcase
  · -- typeB_inv
    intro w hw; dsimp only [ForestMCMState.eraseIsolated] at hw
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    obtain ⟨h1, h2, h3⟩ := hinv.typeB_inv w hw
    refine ⟨h1, fun e he hwe hg ↦ ?_, h3⟩
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    dsimp only [ForestMCMState.eraseIsolated]; rw [Function.update_of_ne hne]
    exact h2 e heL hwe hg
  · -- β_spec
    intro e he; obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    rcases hinv.β_spec e heL with h0 | ⟨hb, hg, hni, hx, x, y, rfl, hxB, hyB⟩
    · exact Or.inl h0
    · right
      have hxu : x ≠ u := fun h ↦ by subst h; rw [hvt_u] at hxB; simp at hxB
      have hxa : x ≠ a := fun h ↦ by subst h; rw [hvt_a] at hxB; simp at hxB
      have hyu : y ≠ u := fun h ↦ by subst h; rw [hvt_u] at hyB; simp at hyB
      have hya : y ≠ a := fun h ↦ by subst h; rw [hvt_a] at hyB; simp at hyB
      dsimp only [ForestMCMState.eraseIsolated]
      rw [Function.update_of_ne hne]
      refine ⟨hb, hg, fun hi ↦ hni ((hiso_eq _).mp hi).1, hx, x, y, rfl, ?_, ?_⟩
      · rw [Function.update_of_ne hxu, Function.update_of_ne hxa]; exact hxB
      · rw [Function.update_of_ne hyu, Function.update_of_ne hya]; exact hyB
  · -- β_disjoint
    intro e₁ h1 e₂ h2
    exact hinv.β_disjoint e₁ ((hmem_L' e₁).mp h1).1 e₂ ((hmem_L' e₂).mp h2).1
  · -- unsafe_spec
    intro w hw; dsimp only [ForestMCMState.eraseIsolated] at hw ⊢
    have hwu : w ≠ u := fun h ↦ by subst h; simp at hw
    have hwa : w ≠ a := fun h ↦ by subst h; simp [hau] at hw
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hw
    rw [hinc_L' w, ite_eq_right (by push Not; exact ⟨hwa, hwu⟩)]
    rcases hinv.unsafe_spec w hw with hs | ⟨hα, hinc, e, heL, hwe, hb⟩
    · exact Or.inl hs
    · have hne : e ≠ s(a, u) := fun h ↦ by
        rw [h, Sym2.mem_iff] at hwe; exact hwe.elim hwa hwu
      exact Or.inr ⟨hα, hinc, e, (hmem_L' e).mpr ⟨heL, hne⟩, hwe, hb⟩
  · -- reps_valid
    intro r hr; obtain ⟨hrA, hrNI⟩ := hinv.reps_valid r hr
    have hru : r ≠ u := fun h ↦ hrNI (h ▸ hvt_u)
    have hra : r ≠ a := fun h ↦ hrNI (h ▸ hvt_a)
    dsimp only [ForestMCMState.eraseIsolated]
    rw [Function.update_of_ne hru, Function.update_of_ne hra]
    exact ⟨(hact' r).mpr ⟨hrA, hra, hru⟩, hrNI⟩
  · -- reps_disj
    intro r₁ h1 r₂ h2 hne
    have hr1 := hinv.reps_valid r₁ h1
    have h1a : r₁ ≠ a := fun h ↦ hr1.2 (h ▸ hvt_a)
    have h1u : r₁ ≠ u := fun h ↦ hr1.2 (h ▸ hvt_u)
    rw [hreach_L' r₁ r₂ h1a h1u]; exact hinv.reps_disj r₁ h1 r₂ h2 hne
  · -- reps_cover
    intro w hw hni
    obtain ⟨hwL, hwa, hwu⟩ := (hact' w).mp hw
    dsimp only [ForestMCMState.eraseIsolated] at hni
    rw [Function.update_of_ne hwu, Function.update_of_ne hwa] at hni
    obtain ⟨r, hr, hreach⟩ := hinv.reps_cover w hwL hni
    exact ⟨r, hr, (hreach_L' w r hwa hwu).mpr hreach⟩
  · -- surplus
    dsimp only [ForestMCMState.eraseIsolated]
    have ha_in : a ∈ activeVertsFinset L :=
      mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by simp⟩)
    have hu_in : u ∈ (activeVertsFinset L).erase a :=
      Finset.mem_erase.mpr ⟨hau.symm,
        mem_activeVertsFinset_iff.mpr (mem_activeVerts_iff.mpr ⟨s(a, u), hiso.mem, by simp⟩)⟩
    have hsum_α : ∑ v ∈ activeVertsFinset L', st.α v = ∑ v ∈ activeVertsFinset L, st.α v := by
      rw [hactF_L', Finset.sum_erase_eq_sub hu_in, Finset.sum_erase_eq_sub ha_in,
        (hinv.iso_vert_props a hvt_a).1, (hinv.iso_vert_props u hvt_u).1]
      ring
    have hsum_β : ∑ e ∈ L'.toFinset, st.β e = ∑ e ∈ L.toFinset, st.β e := by
      rw [htoF_L', Finset.sum_erase_eq_sub (List.mem_toFinset.mpr hiso.mem),
        (hinv.iso_edge_x s(a, u) hiso).2.1]
      ring
    have hiso_card : ((isolatedEdgesFinset L').card : ℝ) =
        ((isolatedEdgesFinset L).card : ℝ) - 1 := by
      have hm : s(a, u) ∈ isolatedEdgesFinset L := mem_isolatedEdgesFinset.mpr hiso
      rw [hisoF_L', Finset.card_erase_of_mem hm]
      have hpos : 1 ≤ (isolatedEdgesFinset L).card := Finset.card_pos.mpr ⟨s(a, u), hm⟩
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hfc : fracCard L' (Function.update st.x s(a, u) 0) = fracCard L st.x - 1 := by
      rw [fracCard_eq_sum, fracCard_eq_sum, htoF_L']
      have hcongr : ∑ e ∈ L.toFinset.erase s(a, u), Function.update st.x s(a, u) 0 e =
          ∑ e ∈ L.toFinset.erase s(a, u), st.x e :=
        Finset.sum_congr rfl fun e he ↦ Function.update_of_ne (Finset.mem_erase.mp he).1 0 st.x
      rw [hcongr, Finset.sum_erase_eq_sub (List.mem_toFinset.mpr hiso.mem),
        (hinv.iso_edge_x s(a, u) hiso).1]
    rw [hsum_α, hsum_β, hiso_card, hfc]
    linarith [hinv.surplus]
  · -- dual_feas
    intro e he hni x y heq
    obtain ⟨heL, hne⟩ := (hmem_L' e).mp he
    exact hinv.dual_feas e heL (fun hi ↦ hni ((hiso_eq e).mpr ⟨hi, hne⟩)) x y heq

end ForestMCMDefinitions

end Papers.arxiv_2410_21727

end
