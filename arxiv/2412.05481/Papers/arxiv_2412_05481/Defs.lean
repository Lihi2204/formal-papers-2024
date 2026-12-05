module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjie Wang, Denis Deratani Mauá, Guy Van
   den Broeck, YooJung Choi, "A Compositional Atlas for Algebraic Circuits", arXiv:2412.05481,
   https://arxiv.org/abs/2412.05481. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05481.Semirings

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.GetD

/-!
# Algebraic Circuits and Structural Properties

This module formalizes algebraic circuits and their structural properties from
*"A Compositional Atlas for Algebraic Circuits"* (`arXiv:2412.05481`, Sections 2–4):

- Rooted DAG algebraic circuits (`AlgCircuit`, Definition 2) with scopes, recursive
  semantics, edge count `|C|`, node count, reachability, and univariate/constant inputs.
- Structural circuit properties: smoothness, decomposability (Definition 3),
  `X`-support (Definition 4), `X`-determinism (Definition 5), `X`-compatibility (Definition 6,
  both literal and `X`-splitting forms), `X`-support-compatibility (Definition 7), and
  `X`-firstness (Definition 8).
- Linear-size multiplication of a smooth, decomposable circuit by a fully factorized function
  (`factorizedMul`).
-/

public section

namespace Papers.arxiv_2412_05481

open scoped BigOperators

/-! ## Algebraic Circuits (Definition 2) -/

/-- Node syntax of an algebraic circuit (`main.tex:307-311`): an input node with a finite scope
and local function, a nonempty sum node `+_{i=1}^k α_i`, or a binary product node `α₁ × α₂`. -/
inductive NodeKind (ι : Type*) (Dom : ι → Type*) (S N : Type*) where
  /-- Input (leaf) node with variable scope `scope` and function `fn` depending only on `scope`. -/
  | input (scope : Finset ι) (fn : (∀ i, Dom i) → S)
      (dep : ∀ x y, (∀ i ∈ scope, x i = y i) → fn x = fn y)
  /-- Sum node `+_{i=1}^k α_i` with `k ≥ 1` children (`nonempty`). -/
  | sum (children : List N) (nonempty : children ≠ [])
  /-- Binary product node `α₁ × α₂`. -/
  | prod (left right : N)

/-- An algebraic circuit over variables `ι` (with finite domains `Dom`), commutative semiring `S`,
and finite node set `N` (`main.tex:302-318`). Acyclicity is witnessed by the topological
ordering `rank : N → ℕ`. -/
structure AlgCircuit (ι : Type*) [DecidableEq ι] (Dom : ι → Type*)
    (S : Type*) [CommSemiring S] (N : Type*) [Fintype N] where
  /-- Node classification (input, sum, or binary product). -/
  kind : N → NodeKind ι Dom S N
  /-- Topological rank certifying acyclicity of the DAG. -/
  rank : N → ℕ
  /-- Distinguished root node of the circuit. -/
  root : N
  /-- Every child of a sum node has strictly smaller rank. -/
  sum_lt : ∀ u cs hne v, kind u = .sum cs hne → v ∈ cs → rank v < rank u
  /-- Both children of a product node have strictly smaller rank. -/
  prod_lt : ∀ u l r, kind u = .prod l r → rank l < rank u ∧ rank r < rank u

namespace AlgCircuit

variable {ι : Type*} [DecidableEq ι] {Dom : ι → Type*}
  {S : Type*} [CommSemiring S] {N : Type*} [Fintype N]

/-- Out-degree of a node in the circuit DAG. -/
def outDegree (C : AlgCircuit ι Dom S N) (u : N) : ℕ :=
  match C.kind u with
  | .input _ _ _ => 0
  | .sum cs _ => cs.length
  | .prod _ _ => 2

theorem outDegree_input (C : AlgCircuit ι Dom S N) {u : N} {s : Finset ι}
    {fn : (∀ i, Dom i) → S} {dep} (h : C.kind u = .input s fn dep) :
    C.outDegree u = 0 := by
  unfold outDegree; rw [h]

theorem outDegree_sum (C : AlgCircuit ι Dom S N) {u : N} {cs : List N} {hne : cs ≠ []}
    (h : C.kind u = .sum cs hne) :
    C.outDegree u = cs.length := by
  unfold outDegree; rw [h]

theorem outDegree_prod (C : AlgCircuit ι Dom S N) {u l r : N} (h : C.kind u = .prod l r) :
    C.outDegree u = 2 := by
  unfold outDegree; rw [h]

/-- Size `|C|` of an algebraic circuit, defined as the number of edges in the DAG
(`main.tex:317`). -/
def numEdges (C : AlgCircuit ι Dom S N) : ℕ :=
  ∑ u : N, C.outDegree u

theorem numEdges_eq (C : AlgCircuit ι Dom S N) : C.numEdges = ∑ u : N, C.outDegree u := by
  unfold numEdges; rfl

/-- Number of nodes in the circuit DAG. -/
def numNodes (_C : AlgCircuit ι Dom S N) : ℕ :=
  Fintype.card N

theorem numNodes_eq (C : AlgCircuit ι Dom S N) : C.numNodes = Fintype.card N := by
  unfold numNodes; rfl

/-- Variable scope `vars(α)` of a circuit node `α` (`main.tex:310-312`). -/
def scope (C : AlgCircuit ι Dom S N) (u : N) : Finset ι :=
  match hk : C.kind u with
  | .input s _ _ => s
  | .sum cs hne =>
      (cs.attach.map fun ⟨v, hv⟩ ↦
        have : C.rank v < C.rank u := C.sum_lt u cs hne v hk hv
        C.scope v).foldr (· ∪ ·) ∅
  | .prod l r =>
      have : C.rank l < C.rank u := (C.prod_lt u l r hk).1
      have : C.rank r < C.rank u := (C.prod_lt u l r hk).2
      C.scope l ∪ C.scope r
termination_by C.rank u

/-- Scope of the root node (the variable set `V` of the circuit). -/
def vars (C : AlgCircuit ι Dom S N) : Finset ι :=
  C.scope C.root

theorem vars_eq (C : AlgCircuit ι Dom S N) : C.vars = C.scope C.root := by
  unfold vars; rfl

/-- Recursive evaluation `p_α(v)` of a node `α` on a total assignment `v` (`main.tex:313-317`). -/
def eval (C : AlgCircuit ι Dom S N) (u : N) (x : ∀ i, Dom i) : S :=
  match hk : C.kind u with
  | .input _ fn _ => fn x
  | .sum cs hne =>
      (cs.attach.map fun ⟨v, hv⟩ ↦
        have : C.rank v < C.rank u := C.sum_lt u cs hne v hk hv
        C.eval v x).sum
  | .prod l r =>
      have : C.rank l < C.rank u := (C.prod_lt u l r hk).1
      have : C.rank r < C.rank u := (C.prod_lt u l r hk).2
      C.eval l x * C.eval r x
termination_by C.rank u

/-- The function `p_C` represented by the circuit (evaluation at the root node). -/
def evalRoot (C : AlgCircuit ι Dom S N) (x : ∀ i, Dom i) : S :=
  C.eval C.root x

theorem evalRoot_eq (C : AlgCircuit ι Dom S N) (x : ∀ i, Dom i) :
    C.evalRoot x = C.eval C.root x := by
  unfold evalRoot; rfl

/-- Strong induction principle along the topological rank of circuit nodes. -/
theorem induction_on (C : AlgCircuit ι Dom S N) {P : N → Prop}
    (h : ∀ u, (∀ v, C.rank v < C.rank u → P v) → P u) (u : N) : P u := by
  have hrec : ∀ k v, C.rank v < k → P v := by
    intro k
    induction k with
    | zero => intro v hv; exact (Nat.not_lt_zero _ hv).elim
    | succ k ih =>
      intro v hv
      exact h v fun w hw ↦ ih w (Nat.lt_of_lt_of_le hw (Nat.lt_succ_iff.mp hv))
  exact hrec (C.rank u + 1) u (Nat.lt_succ_self _)

theorem scope_input (C : AlgCircuit ι Dom S N) {u : N} {s : Finset ι}
    {fn : (∀ i, Dom i) → S} {dep} (h : C.kind u = .input s fn dep) :
    C.scope u = s := by
  rw [scope]
  split <;> simp_all

theorem scope_prod (C : AlgCircuit ι Dom S N) {u l r : N} (h : C.kind u = .prod l r) :
    C.scope u = C.scope l ∪ C.scope r := by
  rw [scope]
  split <;> simp_all

private theorem foldr_union_map_attach {α : Type*} (l : List α) (f : α → Finset ι) :
    (l.attach.map fun x ↦ f x.1).foldr (· ∪ ·) ∅ = (l.map f).foldr (· ∪ ·) ∅ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, List.foldr_cons]
    congr 1

theorem scope_sum (C : AlgCircuit ι Dom S N) {u : N} {cs : List N} {hne : cs ≠ []}
    (h : C.kind u = .sum cs hne) :
    C.scope u = (cs.map C.scope).foldr (· ∪ ·) ∅ := by
  rw [scope]
  split
  · simp_all
  · rename_i cs' hne' hk'
    rw [h] at hk'
    cases hk'
    exact foldr_union_map_attach cs C.scope
  · simp_all

theorem mem_foldr_union_iff {l : List (Finset ι)} {x : ι} :
    x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ l, x ∈ s := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem mem_scope_sum_iff (C : AlgCircuit ι Dom S N) {u : N} {cs : List N} {hne : cs ≠ []}
    (h : C.kind u = .sum cs hne) {i : ι} :
    i ∈ C.scope u ↔ ∃ v ∈ cs, i ∈ C.scope v := by
  rw [C.scope_sum h, mem_foldr_union_iff]
  simp

theorem eval_input (C : AlgCircuit ι Dom S N) {u : N} {s : Finset ι}
    {fn : (∀ i, Dom i) → S} {dep} (h : C.kind u = .input s fn dep) (x : ∀ i, Dom i) :
    C.eval u x = fn x := by
  rw [eval]
  split <;> simp_all

theorem eval_prod (C : AlgCircuit ι Dom S N) {u l r : N} (h : C.kind u = .prod l r)
    (x : ∀ i, Dom i) :
    C.eval u x = C.eval l x * C.eval r x := by
  rw [eval]
  split <;> simp_all

private theorem sum_map_attach {α : Type*} (l : List α) (f : α → S) :
    (l.attach.map fun x ↦ f x.1).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, List.sum_cons]
    congr 1

theorem eval_sum (C : AlgCircuit ι Dom S N) {u : N} {cs : List N} {hne : cs ≠ []}
    (h : C.kind u = .sum cs hne) (x : ∀ i, Dom i) :
    C.eval u x = (cs.map fun v ↦ C.eval v x).sum := by
  rw [eval]
  split
  · simp_all
  · rename_i cs' hne' hk'
    rw [h] at hk'
    cases hk'
    exact sum_map_attach cs (fun v ↦ C.eval v x)
  · simp_all

/-- Every node's evaluation depends only on assignments to variables in its scope. -/
theorem eval_congr (C : AlgCircuit ι Dom S N) (u : N) {x y : ∀ i, Dom i}
    (h : ∀ i ∈ C.scope u, x i = y i) : C.eval u x = C.eval u y := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      rw [C.eval_input hk, C.eval_input hk]
      rw [C.scope_input hk] at h
      exact dep x y h
    | prod l r =>
      rw [C.eval_prod hk, C.eval_prod hk]
      rw [C.scope_prod hk] at h
      have hlt := C.prod_lt u l r hk
      rw [ih l hlt.1 (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
          ih r hlt.2 (fun i hi ↦ h i (Finset.mem_union_right _ hi))]
    | sum cs hne =>
      rw [C.eval_sum hk, C.eval_sum hk]
      congr 1
      apply List.map_congr_left
      intro v hv
      exact ih v (C.sum_lt u cs hne v hk hv) fun i hi ↦
        h i ((C.mem_scope_sum_iff hk).mpr ⟨v, hv, hi⟩)

/-- Reachability of a node from the circuit root. -/
inductive Reachable (C : AlgCircuit ι Dom S N) : N → Prop
  | root : Reachable C C.root
  | sum {u cs hne v} : Reachable C u → C.kind u = .sum cs hne → v ∈ cs → Reachable C v
  | prod_left {u l r} : Reachable C u → C.kind u = .prod l r → Reachable C l
  | prod_right {u l r} : Reachable C u → C.kind u = .prod l r → Reachable C r

/-- A circuit is reachable when every node in `N` is reachable from the root. -/
def IsReachable (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u : N, C.Reachable u

theorem isReachable_iff (C : AlgCircuit ι Dom S N) :
    C.IsReachable ↔ ∀ u : N, C.Reachable u := by
  unfold IsReachable; rfl

/-- Every reachable node has scope contained in `C.vars`. -/
theorem scope_subset_vars_of_reachable (C : AlgCircuit ι Dom S N) {u : N}
    (hu : C.Reachable u) : C.scope u ⊆ C.vars := by
  induction hu with
  | root => exact Finset.Subset.refl _
  | @sum u cs hne v _ hk hv ih =>
    intro i hi
    exact ih ((C.mem_scope_sum_iff hk).mpr ⟨v, hv, hi⟩)
  | @prod_left u l r _ hk ih =>
    intro i hi
    exact ih (by rw [C.scope_prod hk]; exact Finset.mem_union_left _ hi)
  | @prod_right u l r _ hk ih =>
    intro i hi
    exact ih (by rw [C.scope_prod hk]; exact Finset.mem_union_right _ hi)

/-- Any set of reachable non-root nodes has cardinality at most `C.numEdges`. -/
theorem card_le_numEdges_of_reachable (C : AlgCircuit ι Dom S N) (T : Finset N)
    (hT : ∀ u ∈ T, C.Reachable u ∧ u ≠ C.root) : T.card ≤ C.numEdges := by
  classical
  let Edge := Σ u : N, Fin (C.outDegree u)
  have hcardE : Fintype.card Edge = C.numEdges := by
    simp [Edge, numEdges, Fintype.card_sigma]
  let target : Edge → Option N := fun e ↦
    match hk : C.kind e.1 with
    | .input _ _ _ => none
    | .sum cs _ => some (cs.get (e.2.cast (by simp [outDegree, hk])))
    | .prod l r => some (if e.2.1 = 0 then l else r)
  have hsurj : ∀ u ∈ T, ∃ e : Edge, target e = some u := by
    intro u hu
    obtain ⟨hreach, hne⟩ := hT u hu
    cases hreach with
    | root => exact (hne rfl).elim
    | @sum p cs hne_cs _ _ hk hmem =>
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hmem
      refine ⟨⟨p, idx.cast (by simp [outDegree, hk])⟩, ?_⟩
      dsimp only [target]
      split
      · rename_i s fn dep hk'; rw [hk] at hk'; cases hk'
      · rename_i cs' hne' hk'; rw [hk] at hk'; cases hk'; rfl
      · rename_i l r hk'; rw [hk] at hk'; cases hk'
    | @prod_left p l r _ hk =>
      refine ⟨⟨p, ⟨0, by simp [outDegree, hk]⟩⟩, ?_⟩
      dsimp only [target]
      split
      · rename_i s fn dep hk'; rw [hk] at hk'; cases hk'
      · rename_i cs' hne' hk'; rw [hk] at hk'; cases hk'
      · rename_i l' r' hk'; rw [hk] at hk'; cases hk'; rfl
    | @prod_right p l r _ hk =>
      refine ⟨⟨p, ⟨1, by simp [outDegree, hk]⟩⟩, ?_⟩
      dsimp only [target]
      split
      · rename_i s fn dep hk'; rw [hk] at hk'; cases hk'
      · rename_i cs' hne' hk'; rw [hk] at hk'; cases hk'
      · rename_i l' r' hk'; rw [hk] at hk'; cases hk'; rfl
  let f : ↥T → Edge := fun u ↦ (hsurj u.1 u.2).choose
  have hfinj : Function.Injective f := by
    intro u₁ u₂ heq
    have h1 : target (f u₁) = some u₁.1 := (hsurj u₁.1 u₁.2).choose_spec
    have h2 : target (f u₂) = some u₂.1 := (hsurj u₂.1 u₂.2).choose_spec
    rw [heq] at h1
    exact Subtype.ext (Option.some.inj (h1.symm.trans h2))
  calc
    T.card = Fintype.card ↥T := (Fintype.card_coe T).symm
    _ ≤ Fintype.card Edge := Fintype.card_le_of_injective f hfinj
    _ = C.numEdges := hcardE

/-- In a reachable circuit, the number of nodes is at most `numEdges + 1`. -/
theorem numNodes_le_numEdges_add_one (C : AlgCircuit ι Dom S N) (hreach : C.IsReachable) :
    C.numNodes ≤ C.numEdges + 1 := by
  classical
  let T : Finset N := Finset.univ.erase C.root
  have hT : T.card ≤ C.numEdges :=
    C.card_le_numEdges_of_reachable T fun u hu ↦
      ⟨hreach u, (Finset.mem_erase.mp hu).1⟩
  have hcard : T.card + 1 = C.numNodes := by
    simp only [T, numNodes, Finset.card_erase_of_mem (Finset.mem_univ C.root), Finset.card_univ]
    have hpos : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨C.root⟩
    omega
  omega

/-- Every input node has scope of cardinality at most `1` (univariate or constant input). -/
def IsUnivariate (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u s fn dep, C.kind u = .input s fn dep → s.card ≤ 1

theorem isUnivariate_iff (C : AlgCircuit ι Dom S N) :
    C.IsUnivariate ↔ ∀ u s fn dep, C.kind u = .input s fn dep → s.card ≤ 1 := by
  unfold IsUnivariate; rfl

/-! ## Structural Circuit Properties (Definitions 3–8) -/

/-- Smoothness (`main.tex:389-391`): for every sum node `+_{i=1}^k α_i`, all children have
the same scope. -/
def IsSmooth (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u cs hne, C.kind u = .sum cs hne → ∀ v ∈ cs, ∀ w ∈ cs, C.scope v = C.scope w

theorem isSmooth_iff (C : AlgCircuit ι Dom S N) :
    C.IsSmooth ↔
      ∀ u cs hne, C.kind u = .sum cs hne → ∀ v ∈ cs, ∀ w ∈ cs, C.scope v = C.scope w := by
  unfold IsSmooth; rfl

/-- In a smooth circuit, every child of a sum node has the same scope as the sum node itself. -/
theorem scope_child_eq_of_smooth (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth)
    {u : N} {cs : List N} {hne : cs ≠ []} (hk : C.kind u = .sum cs hne)
    {v : N} (hv : v ∈ cs) : C.scope v = C.scope u := by
  ext i
  rw [C.mem_scope_sum_iff hk]
  constructor
  · intro hi; exact ⟨v, hv, hi⟩
  · rintro ⟨w, hw, hi⟩
    rwa [hsm u cs hne hk v hv w hw]

/-- Decomposability (`main.tex:389-391`): for every product node `α₁ × α₂`, its children have
disjoint scopes. -/
def IsDecomposable (C : AlgCircuit ι Dom S N) : Prop :=
  ∀ u l r, C.kind u = .prod l r → Disjoint (C.scope l) (C.scope r)

theorem isDecomposable_iff (C : AlgCircuit ι Dom S N) :
    C.IsDecomposable ↔ ∀ u l r, C.kind u = .prod l r → Disjoint (C.scope l) (C.scope r) := by
  unfold IsDecomposable; rfl

/-- The `X`-support of a node `α` (`main.tex:397-403`): the projection of its nonzero support
onto `X ∩ vars(α)`. -/
def xSupport (C : AlgCircuit ι Dom S N) (X : Finset ι) (u : N) :
    Set (Assign Dom (X ∩ C.scope u)) :=
  { x | ∃ y : ∀ i, Dom i, (∀ i (hi : i ∈ X ∩ C.scope u), y i = x ⟨i, hi⟩) ∧ C.eval u y ≠ 0 }

/-- Cast-free characterization of disjoint `X`-supports for nodes sharing the same `X`-scope. -/
theorem disjoint_xSupport_iff {N' : Type*} [Fintype N']
    {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N')
    (X : Finset ι) (u : N) (u' : N')
    (hscope : C.scope u ∩ X = C'.scope u' ∩ X) :
    (∀ y₁ y₂ : ∀ i, Dom i, (∀ i ∈ C.scope u ∩ X, y₁ i = y₂ i) →
      C.eval u y₁ ≠ 0 → C'.eval u' y₂ = 0) ↔
    ∀ x : Assign Dom (X ∩ C.scope u),
      ¬(x ∈ C.xSupport X u ∧
        assignCongr (by rw [Finset.inter_comm, hscope, Finset.inter_comm]) x ∈
          C'.xSupport X u') := by
  constructor
  · intro h x ⟨⟨y₁, hy₁, hne₁⟩, ⟨y₂, hy₂, hne₂⟩⟩
    apply hne₂
    refine h y₁ y₂ (fun i hi ↦ ?_) hne₁
    have hi1 : i ∈ X ∩ C.scope u := Finset.inter_comm (C.scope u) X ▸ hi
    have hi2 : i ∈ X ∩ C'.scope u' := by
      rw [Finset.inter_comm, ← hscope]; exact hi
    rw [hy₁ i hi1, hy₂ i hi2, assignCongr_eval]
  · intro h y₁ y₂ heq hne₁
    by_contra hne₂
    let x : Assign Dom (X ∩ C.scope u) := restrict (X ∩ C.scope u) y₁
    apply h x
    refine ⟨⟨y₁, fun i hi ↦ (restrict_eval _ y₁ ⟨i, hi⟩).symm, hne₁⟩,
      ⟨y₂, fun i hi ↦ ?_, hne₂⟩⟩
    rw [assignCongr_eval]
    dsimp only [x]
    rw [restrict_eval]
    have hi' : i ∈ C.scope u ∩ X := by
      rw [hscope, Finset.inter_comm]; exact hi
    exact (heq i hi').symm

/-- `X`-determinism (`main.tex:406-410`): for every sum node `+_{i=1}^k α_i`, either
`vars(α) ∩ X = ∅`, or the `X`-supports of distinct children `α_i, α_j` (`i ≠ j`) are disjoint. -/
def IsXDeterministic (C : AlgCircuit ι Dom S N) (X : Finset ι) : Prop :=
  ∀ u cs hne, C.kind u = .sum cs hne →
    Disjoint (C.scope u) X ∨
    ∀ (i j : Fin cs.length), i ≠ j →
      ∀ y₁ y₂ : ∀ k, Dom k,
        (∀ k ∈ C.scope (cs.get i) ∩ X, y₁ k = y₂ k) →
        C.eval (cs.get i) y₁ ≠ 0 → C.eval (cs.get j) y₂ = 0

theorem isXDeterministic_iff (C : AlgCircuit ι Dom S N) (X : Finset ι) :
    C.IsXDeterministic X ↔
      ∀ u cs hne, C.kind u = .sum cs hne →
        Disjoint (C.scope u) X ∨
        ∀ (i j : Fin cs.length), i ≠ j →
          ∀ y₁ y₂ : ∀ k, Dom k,
            (∀ k ∈ C.scope (cs.get i) ∩ X, y₁ k = y₂ k) →
            C.eval (cs.get i) y₁ ≠ 0 → C.eval (cs.get j) y₂ = 0 := by
  unfold IsXDeterministic; rfl

/-- Determinism (`main.tex:412`): `V`-determinism where `V = C.vars`. -/
def IsDeterministic (C : AlgCircuit ι Dom S N) : Prop :=
  C.IsXDeterministic C.vars

theorem isDeterministic_iff (C : AlgCircuit ι Dom S N) :
    C.IsDeterministic ↔ C.IsXDeterministic C.vars := by
  unfold IsDeterministic; rfl

/-- In a smooth, `X`-deterministic circuit, at a sum node with `vars(u) ∩ X ≠ ∅`, distinct
children have disjoint `X`-supports in the literal `Set (Assign Dom (X ∩ scope))` sense. -/
theorem disjoint_xSupport_of_isXDeterministic
    (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth) {X : Finset ι}
    (hdet : C.IsXDeterministic X) {u : N} {cs : List N} {hne : cs ≠ []}
    (hk : C.kind u = .sum cs hne) (hnonempty : (C.scope u ∩ X).Nonempty)
    {i j : Fin cs.length} (hij : i ≠ j) :
    ∀ x : Assign Dom (X ∩ C.scope (cs.get i)),
      ¬(x ∈ C.xSupport X (cs.get i) ∧
        assignCongr (by
          rw [hsm u cs hne hk (cs.get i) (List.get_mem _ _) (cs.get j) (List.get_mem _ _)]) x ∈
          C.xSupport X (cs.get j)) := by
  have hndisj : ¬Disjoint (C.scope u) X := by
    rw [Finset.not_disjoint_iff]
    obtain ⟨v, hv⟩ := hnonempty
    exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
  have hbranch := (hdet u cs hne hk).resolve_left hndisj
  have hsc : C.scope (cs.get i) ∩ X = C.scope (cs.get j) ∩ X := by
    rw [hsm u cs hne hk (cs.get i) (List.get_mem _ _) (cs.get j) (List.get_mem _ _)]
  exact (disjoint_xSupport_iff C C X (cs.get i) (cs.get j) hsc).mp (hbranch i j hij)

/-- Literal `X`-compatibility (`main.tex:493-496`), quantifying over all product nodes
including those where one child has empty intersection with `X`. Note that Proposition 1
requires the `X`-splitting refinement `IsXCompatible` below (see `Formalization Notes`). -/
def IsXCompatibleLiteral {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) : Prop :=
  C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
  X ⊆ C.vars ∩ C'.vars ∧
  ∀ u l r, C.kind u = .prod l r →
  ∀ u' l' r', C'.kind u' = .prod l' r' →
    C.scope u ∩ X = C'.scope u' ∩ X →
    C.scope l ∩ X = C'.scope l' ∩ X ∧ C.scope r ∩ X = C'.scope r' ∩ X

theorem isXCompatibleLiteral_iff {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) :
    C.IsXCompatibleLiteral C' X ↔
      C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
      X ⊆ C.vars ∩ C'.vars ∧
      ∀ u l r, C.kind u = .prod l r →
      ∀ u' l' r', C'.kind u' = .prod l' r' →
        C.scope u ∩ X = C'.scope u' ∩ X →
        C.scope l ∩ X = C'.scope l' ∩ X ∧ C.scope r ∩ X = C'.scope r' ∩ X := by
  unfold IsXCompatibleLiteral; rfl

/-- A product node `u = l × r` *splits* `X` when both children have scopes intersecting `X`. -/
def Splits (C : AlgCircuit ι Dom S N) (X : Finset ι) (l r : N) : Prop :=
  (C.scope l ∩ X).Nonempty ∧ (C.scope r ∩ X).Nonempty

theorem splits_iff (C : AlgCircuit ι Dom S N) (X : Finset ι) (l r : N) :
    C.Splits X l r ↔ (C.scope l ∩ X).Nonempty ∧ (C.scope r ∩ X).Nonempty := by
  unfold Splits; rfl

/-- `X`-compatibility (vtree / `X`-splitting form of Definition 6, `main.tex:493-496`):
smooth and decomposable circuits `C, C'` with `X ⊆ C.vars ∩ C'.vars` whose `X`-splitting
product nodes partition equal `X`-scopes identically. -/
def IsXCompatible {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) : Prop :=
  C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
  X ⊆ C.vars ∩ C'.vars ∧
  ∀ u l r, C.kind u = .prod l r → C.Splits X l r →
  ∀ u' l' r', C'.kind u' = .prod l' r' → C'.Splits X l' r' →
    C.scope u ∩ X = C'.scope u' ∩ X →
    C.scope l ∩ X = C'.scope l' ∩ X ∧ C.scope r ∩ X = C'.scope r' ∩ X

theorem isXCompatible_iff {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) :
    C.IsXCompatible C' X ↔
      C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
      X ⊆ C.vars ∩ C'.vars ∧
      ∀ u l r, C.kind u = .prod l r → C.Splits X l r →
      ∀ u' l' r', C'.kind u' = .prod l' r' → C'.Splits X l' r' →
        C.scope u ∩ X = C'.scope u' ∩ X →
        C.scope l ∩ X = C'.scope l' ∩ X ∧ C.scope r ∩ X = C'.scope r' ∩ X := by
  unfold IsXCompatible; rfl

/-- Compatibility of two circuits (`main.tex:495`): `(V ∩ V')`-compatibility. -/
def IsCompatible {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') : Prop :=
  C.IsXCompatible C' (C.vars ∩ C'.vars)

theorem isCompatible_iff {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') :
    C.IsCompatible C' ↔ C.IsXCompatible C' (C.vars ∩ C'.vars) := by
  unfold IsCompatible; rfl

/-- Structured decomposability (`main.tex:506`): compatibility of a circuit with itself. -/
def IsStructuredDecomposable (C : AlgCircuit ι Dom S N) : Prop :=
  C.IsCompatible C

theorem isStructuredDecomposable_iff (C : AlgCircuit ι Dom S N) :
    C.IsStructuredDecomposable ↔ C.IsCompatible C := by
  unfold IsStructuredDecomposable; rfl

/-- Symmetry of `X`-compatibility. -/
theorem IsXCompatible.symm {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'} {X : Finset ι}
    (h : C.IsXCompatible C' X) : C'.IsXCompatible C X := by
  obtain ⟨hsm, hdec, hsm', hdec', hX, hcmp⟩ := h
  refine ⟨hsm', hdec', hsm, hdec, by rwa [Finset.inter_comm], ?_⟩
  intro u' l' r' hk' hsp' u l r hk hsp hsc
  have ⟨hl, hr⟩ := hcmp u l r hk hsp u' l' r' hk' hsp' hsc.symm
  exact ⟨hl.symm, hr.symm⟩

/-- An `X`-support-compatibility isomorphism `ι : C[X] ≃ C'[X]` (`main.tex:515-518`). -/
structure XSupportIso {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) where
  /-- Bijection between nodes of `C` and `C'` whose scopes intersect `X`. -/
  equiv : { u : N // (C.scope u ∩ X).Nonempty } ≃ { u' : N' // (C'.scope u' ∩ X).Nonempty }
  /-- Condition (i): corresponding nodes share the same `X`-scope. -/
  scope_eq : ∀ u, C.scope u.1 ∩ X = C'.scope (equiv u).1 ∩ X
  /-- Root correspondence when `X` intersects the roots. -/
  root_eq : ∀ (hr : (C.scope C.root ∩ X).Nonempty) (hr' : (C'.scope C'.root ∩ X).Nonempty),
    equiv ⟨C.root, hr⟩ = ⟨C'.root, hr'⟩
  /-- Input nodes map to input nodes. -/
  map_input : ∀ u s fn dep, C.kind u.1 = .input s fn dep →
    ∃ s' fn' dep', C'.kind (equiv u).1 = .input s' fn' dep'
  /-- Product nodes map to product nodes preserving ordered children in the restricted DAG. -/
  map_prod : ∀ u l r, C.kind u.1 = .prod l r →
    ∃ l' r', C'.kind (equiv u).1 = .prod l' r' ∧
      (∀ hl : (C.scope l ∩ X).Nonempty,
        ∃ hl' : (C'.scope l' ∩ X).Nonempty, equiv ⟨l, hl⟩ = ⟨l', hl'⟩) ∧
      (∀ hl' : (C'.scope l' ∩ X).Nonempty,
        ∃ hl : (C.scope l ∩ X).Nonempty, equiv ⟨l, hl⟩ = ⟨l', hl'⟩) ∧
      (∀ hr : (C.scope r ∩ X).Nonempty,
        ∃ hr' : (C'.scope r' ∩ X).Nonempty, equiv ⟨r, hr⟩ = ⟨r', hr'⟩) ∧
      (∀ hr' : (C'.scope r' ∩ X).Nonempty,
        ∃ hr : (C.scope r ∩ X).Nonempty, equiv ⟨r, hr⟩ = ⟨r', hr'⟩)
  /-- Sum nodes map to sum nodes of equal arity preserving ordered children and satisfying
  condition (ii): disjoint `X`-supports for distinct indices `i ≠ j`. -/
  map_sum : ∀ u cs hne, C.kind u.1 = .sum cs hne →
    ∃ (cs' : List N') (hne' : cs' ≠ []) (hlen : cs.length = cs'.length),
      C'.kind (equiv u).1 = .sum cs' hne' ∧
      (∀ (i : Fin cs.length) (hi : (C.scope (cs.get i) ∩ X).Nonempty),
        ∃ hi' : (C'.scope (cs'.get (i.cast hlen)) ∩ X).Nonempty,
          equiv ⟨cs.get i, hi⟩ = ⟨cs'.get (i.cast hlen), hi'⟩) ∧
      (∀ (i j : Fin cs.length), i ≠ j →
        ∀ y₁ y₂ : ∀ k, Dom k,
          (∀ k ∈ C.scope (cs.get i) ∩ X, y₁ k = y₂ k) →
          C.eval (cs.get i) y₁ ≠ 0 → C'.eval (cs'.get (j.cast hlen)) y₂ = 0)

/-- `X`-support-compatibility (`main.tex:515-518`): `C` and `C'` are smooth, decomposable,
contain `X` in their shared variables, and admit an `X`-support-compatibility isomorphism. -/
def IsXSupportCompatible {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) : Prop :=
  C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
  X ⊆ C.vars ∩ C'.vars ∧ Nonempty (C.XSupportIso C' X)

theorem isXSupportCompatible_iff {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') (X : Finset ι) :
    C.IsXSupportCompatible C' X ↔
      C.IsSmooth ∧ C.IsDecomposable ∧ C'.IsSmooth ∧ C'.IsDecomposable ∧
      X ⊆ C.vars ∩ C'.vars ∧ Nonempty (C.XSupportIso C' X) := by
  unfold IsXSupportCompatible; rfl

/-- Support-compatibility of two circuits (`main.tex:517`): `(V ∩ V')`-support-compatibility. -/
def IsSupportCompatible {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') : Prop :=
  C.IsXSupportCompatible C' (C.vars ∩ C'.vars)

theorem isSupportCompatible_iff {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C' : AlgCircuit ι Dom S' N') :
    C.IsSupportCompatible C' ↔ C.IsXSupportCompatible C' (C.vars ∩ C'.vars) := by
  unfold IsSupportCompatible; rfl

/-- Symmetry of `XSupportIso` (for smooth circuits). -/
def XSupportIso.symm {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'} {X : Finset ι}
    (hsm : C.IsSmooth) (hsm' : C'.IsSmooth) (ι' : C.XSupportIso C' X) :
    C'.XSupportIso C X where
  equiv := ι'.equiv.symm
  scope_eq u' := by
    have h := ι'.scope_eq (ι'.equiv.symm u')
    simpa using h.symm
  root_eq hr' hr := by
    rw [Equiv.symm_apply_eq]
    exact (ι'.root_eq hr hr').symm
  map_input u' s' fn' dep' hk' := by
    set u := ι'.equiv.symm u' with hu
    have hu' : ι'.equiv u = u' := ι'.equiv.apply_symm_apply u'
    cases hk : C.kind u.1 with
    | input s fn dep => exact ⟨s, fn, dep, rfl⟩
    | prod l r =>
      obtain ⟨l', r', hk'', _⟩ := ι'.map_prod u l r hk
      rw [hu', hk'] at hk''
      cases hk''
    | sum cs hne =>
      obtain ⟨cs', hne', _, hk'', _⟩ := ι'.map_sum u cs hne hk
      rw [hu', hk'] at hk''
      cases hk''
  map_prod u' l' r' hk' := by
    set u := ι'.equiv.symm u' with hu
    have hu' : ι'.equiv u = u' := ι'.equiv.apply_symm_apply u'
    cases hk : C.kind u.1 with
    | input s fn dep =>
      obtain ⟨s', fn', dep', hk''⟩ := ι'.map_input u s fn dep hk
      rw [hu', hk'] at hk''
      cases hk''
    | sum cs hne =>
      obtain ⟨cs', hne', _, hk'', _⟩ := ι'.map_sum u cs hne hk
      rw [hu', hk'] at hk''
      cases hk''
    | prod l r =>
      obtain ⟨l'', r'', hk'', hl1, hl2, hr1, hr2⟩ := ι'.map_prod u l r hk
      rw [hu', hk'] at hk''
      cases hk''
      refine ⟨l, r, rfl, ?_, ?_, ?_, ?_⟩
      · intro hl'
        obtain ⟨hl, heq⟩ := hl2 hl'
        exact ⟨hl, by rw [Equiv.symm_apply_eq]; exact heq.symm⟩
      · intro hl
        obtain ⟨hl', heq⟩ := hl1 hl
        exact ⟨hl', by rw [Equiv.symm_apply_eq]; exact heq.symm⟩
      · intro hr'
        obtain ⟨hr, heq⟩ := hr2 hr'
        exact ⟨hr, by rw [Equiv.symm_apply_eq]; exact heq.symm⟩
      · intro hr
        obtain ⟨hr', heq⟩ := hr1 hr
        exact ⟨hr', by rw [Equiv.symm_apply_eq]; exact heq.symm⟩
  map_sum u' cs' hne' hk' := by
    set u := ι'.equiv.symm u' with hu
    have hu' : ι'.equiv u = u' := ι'.equiv.apply_symm_apply u'
    cases hk : C.kind u.1 with
    | input s fn dep =>
      obtain ⟨s', fn', dep', hk''⟩ := ι'.map_input u s fn dep hk
      rw [hu', hk'] at hk''
      cases hk''
    | prod l r =>
      obtain ⟨l', r', hk'', _⟩ := ι'.map_prod u l r hk
      rw [hu', hk'] at hk''
      cases hk''
    | sum cs hne =>
      obtain ⟨cs'', hne'', hlen, hk'', hch, hdisj⟩ := ι'.map_sum u cs hne hk
      rw [hu', hk'] at hk''
      cases hk''
      refine ⟨cs, hne, hlen.symm, rfl, ?_, ?_⟩
      · intro i _
        have hi : (C.scope (cs.get (i.cast hlen.symm)) ∩ X).Nonempty := by
          rw [C.scope_child_eq_of_smooth hsm hk (List.get_mem _ _)]
          exact u.2
        obtain ⟨hi'', heq⟩ := hch (i.cast hlen.symm) hi
        refine ⟨hi, ?_⟩
        rw [Equiv.symm_apply_eq]
        simpa using heq.symm
      · intro i j hij y₁ y₂ hagree hne₁
        by_contra hne₂
        have hsc1 : C.scope (cs.get (j.cast hlen.symm)) ∩ X =
            C'.scope (cs'.get i) ∩ X := by
          rw [C.scope_child_eq_of_smooth hsm hk (List.get_mem _ _),
              C'.scope_child_eq_of_smooth hsm' hk' (List.get_mem _ _),
              ι'.scope_eq u, hu']
        have hneij : j.cast hlen.symm ≠ i.cast hlen.symm := fun h ↦
          hij (Fin.ext (by simpa using (congrArg Fin.val h).symm))
        have hzero := hdisj (j.cast hlen.symm) (i.cast hlen.symm) hneij y₂ y₁
          (fun k hk_mem ↦ (hagree k (hsc1 ▸ hk_mem)).symm) hne₂
        exact hne₁ (by simpa using hzero)

/-- Symmetry of `X`-support-compatibility. -/
theorem IsXSupportCompatible.symm {N' : Type*} [Fintype N'] {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'} {X : Finset ι}
    (h : C.IsXSupportCompatible C' X) : C'.IsXSupportCompatible C X := by
  obtain ⟨hsm, hdec, hsm', hdec', hX, ⟨ι'⟩⟩ := h
  exact ⟨hsm', hdec', hsm, hdec, by rwa [Finset.inter_comm], ⟨ι'.symm hsm hsm'⟩⟩

/-- Any smooth, decomposable, `X`-deterministic circuit is `X`-support-compatible with itself
(`main.tex:521`). -/
def xSupportIsoSelf (C : AlgCircuit ι Dom S N) {X : Finset ι}
    (hdet : C.IsXDeterministic X) : C.XSupportIso C X where
  equiv := Equiv.refl _
  scope_eq _ := rfl
  root_eq _ _ := rfl
  map_input _ s fn dep hk := ⟨s, fn, dep, hk⟩
  map_prod _ l r hk := ⟨l, r, hk, fun h ↦ ⟨h, rfl⟩, fun h ↦ ⟨h, rfl⟩,
    fun h ↦ ⟨h, rfl⟩, fun h ↦ ⟨h, rfl⟩⟩
  map_sum u cs hne hk := by
    refine ⟨cs, hne, rfl, hk, fun i hi ↦ ⟨hi, rfl⟩, ?_⟩
    have hndisj : ¬Disjoint (C.scope u.1) X := by
      rw [Finset.not_disjoint_iff]
      obtain ⟨v, hv⟩ := u.2
      exact ⟨v, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    exact (hdet u.1 cs hne hk).resolve_left hndisj

/-- Any smooth, decomposable, `X`-deterministic circuit (with `X ⊆ C.vars`) is
`X`-support-compatible with itself (`main.tex:521`). -/
theorem isXSupportCompatible_self_of_isXDeterministic (C : AlgCircuit ι Dom S N)
    (hsm : C.IsSmooth) (hdec : C.IsDecomposable) {X : Finset ι}
    (hX : X ⊆ C.vars) (hdet : C.IsXDeterministic X) :
    C.IsXSupportCompatible C X :=
  ⟨hsm, hdec, hsm, hdec, by simpa using hX, ⟨C.xSupportIsoSelf hdet⟩⟩

/-- Every `X`-support-compatible pair of circuits is also `X`-compatible when `C` is
`X`-compatible with itself. -/
theorem IsXSupportCompatible.isXCompatible {N' : Type*} [Fintype N']
    {S' : Type*} [CommSemiring S']
    {C : AlgCircuit ι Dom S N} {C' : AlgCircuit ι Dom S' N'} {X : Finset ι}
    (h : C.IsXSupportCompatible C' X) (hCself : C.IsXCompatible C X) :
    C.IsXCompatible C' X := by
  obtain ⟨hsm, hdec, hsm', hdec', hX, ⟨ι'⟩⟩ := h
  refine ⟨hsm, hdec, hsm', hdec', hX, ?_⟩
  intro u l r hk hsp u' l' r' hk' hsp' hsc
  have hu' : (C'.scope u' ∩ X).Nonempty := by
    obtain ⟨v, hv⟩ := hsp'.1
    exact ⟨v, Finset.mem_inter.mpr
      ⟨by rw [C'.scope_prod hk']; exact Finset.mem_union_left _ (Finset.mem_inter.mp hv).1,
       (Finset.mem_inter.mp hv).2⟩⟩
  set w := ι'.equiv.symm ⟨u', hu'⟩ with hw
  have hw_eq : ι'.equiv w = ⟨u', hu'⟩ := ι'.equiv.apply_symm_apply _
  obtain ⟨wl, wr, hkw, hl1, _, hr1, _⟩ := (ι'.symm hsm hsm').map_prod ⟨u', hu'⟩ l' r' hk'
  have hwl_eq : C.scope wl ∩ X = C'.scope l' ∩ X := by
    obtain ⟨hwl, heq⟩ := hl1 hsp'.1
    have h1 := ι'.scope_eq ⟨wl, hwl⟩
    have h2 : ι'.equiv ⟨wl, hwl⟩ = ⟨l', hsp'.1⟩ := by
      have := congrArg ι'.equiv heq
      simpa [XSupportIso.symm] using this.symm
    simpa [h2] using h1
  have hwr_eq : C.scope wr ∩ X = C'.scope r' ∩ X := by
    obtain ⟨hwr, heq⟩ := hr1 hsp'.2
    have h1 := ι'.scope_eq ⟨wr, hwr⟩
    have h2 : ι'.equiv ⟨wr, hwr⟩ = ⟨r', hsp'.2⟩ := by
      have := congrArg ι'.equiv heq
      simpa [XSupportIso.symm] using this.symm
    simpa [h2] using h1
  have hspw : C.Splits X wl wr := ⟨hwl_eq ▸ hsp'.1, hwr_eq ▸ hsp'.2⟩
  have hscw : C.scope u ∩ X = C.scope w.1 ∩ X := by
    have h1 := ι'.scope_eq w
    rw [hw_eq] at h1
    exact hsc.trans h1.symm
  have ⟨hl, hr⟩ := hCself.2.2.2.2.2 u l r hk hsp w.1 wl wr hkw hspw hscw
  exact ⟨hl.trans hwl_eq, hr.trans hwr_eq⟩

/-- `X`-firstness (`main.tex:677-682`) for a variable partition `(X, Y)`:
every product node `α₁ × α₂` has either (i) each child `X`-only or `Y`-only, or
(ii) one child mixed and the other `X`-only. -/
def IsXFirst (C : AlgCircuit ι Dom S N) (X Y : Finset ι) : Prop :=
  ∀ u l r, C.kind u = .prod l r →
    ((C.scope l ⊆ X ∨ C.scope l ⊆ Y) ∧ (C.scope r ⊆ X ∨ C.scope r ⊆ Y)) ∨
    (¬(C.scope l ⊆ X) ∧ ¬(C.scope l ⊆ Y) ∧ C.scope r ⊆ X) ∨
    (¬(C.scope r ⊆ X) ∧ ¬(C.scope r ⊆ Y) ∧ C.scope l ⊆ X)

/-- Equivalent characterization of `X`-firstness: at every product node `l × r`, either both
children are contained in `Y`, or at least one child is contained in `X`. -/
theorem isXFirst_iff (C : AlgCircuit ι Dom S N) (X Y : Finset ι) :
    C.IsXFirst X Y ↔
      ∀ u l r, C.kind u = .prod l r →
        C.scope l ⊆ X ∨ C.scope r ⊆ X ∨ (C.scope l ⊆ Y ∧ C.scope r ⊆ Y) := by
  constructor
  · intro h u l r hk
    rcases h u l r hk with ⟨hl, hr⟩ | ⟨_, _, hr⟩ | ⟨_, _, hl⟩
    · rcases hl with hl | hl <;> rcases hr with hr | hr
      · exact Or.inl hl
      · exact Or.inl hl
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hl, hr⟩)
    · exact Or.inr (Or.inl hr)
    · exact Or.inl hl
  · intro h u l r hk
    rcases h u l r hk with hl | hr | ⟨hl, hr⟩
    · by_cases hrX : C.scope r ⊆ X
      · exact Or.inl ⟨Or.inl hl, Or.inl hrX⟩
      · by_cases hrY : C.scope r ⊆ Y
        · exact Or.inl ⟨Or.inl hl, Or.inr hrY⟩
        · exact Or.inr (Or.inr ⟨hrX, hrY, hl⟩)
    · by_cases hlX : C.scope l ⊆ X
      · exact Or.inl ⟨Or.inl hlX, Or.inl hr⟩
      · by_cases hlY : C.scope l ⊆ Y
        · exact Or.inl ⟨Or.inr hlY, Or.inl hr⟩
        · exact Or.inr (Or.inl ⟨hlX, hlY, hr⟩)
    · exact Or.inl ⟨Or.inr hl, Or.inr hr⟩

/-! ## Linear-Size Multiplication by a Fully Factorized Function -/

/-- Multiply a circuit `C` by a fully factorized function `ω(W)(x) = ∏_{v ∈ W} ω_v(x v)`
by absorbing each factor `ω_v` into input nodes whose scope contains `v`.
For smooth, decomposable circuits with `W ⊆ C.vars`, this runs in `O(|C|)` preserving the
exact DAG topology, scopes, and node count. -/
def factorizedMul (C : AlgCircuit ι Dom S N) (W : Finset ι) (ω : ∀ i, Dom i → S) :
    AlgCircuit ι Dom S N where
  kind u :=
    match C.kind u with
    | .input s fn dep =>
        .input s (fun x ↦ fn x * ∏ i ∈ W ∩ s, ω i (x i)) fun x y hxy ↦ by
          rw [dep x y hxy]
          congr 1
          apply Finset.prod_congr rfl
          intro i hi
          rw [hxy i (Finset.mem_inter.mp hi).2]
    | .sum cs hne => .sum cs hne
    | .prod l r => .prod l r
  rank := C.rank
  root := C.root
  sum_lt u cs hne v hk hv := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | prod _ _ => rw [hku] at hk; cases hk
    | sum cs' hne' =>
      rw [hku] at hk; cases hk
      exact C.sum_lt u cs hne v hku hv
  prod_lt u l r hk := by
    cases hku : C.kind u with
    | input _ _ _ => rw [hku] at hk; cases hk
    | sum _ _ => rw [hku] at hk; cases hk
    | prod l' r' =>
      rw [hku] at hk; cases hk
      exact C.prod_lt u l r hku

theorem factorizedMul_numEdges (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).numEdges = C.numEdges := by
  apply Finset.sum_congr rfl
  intro u _
  cases hku : C.kind u <;> simp [outDegree, factorizedMul, hku]

theorem factorizedMul_numNodes (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).numNodes = C.numNodes := by
  unfold numNodes; rfl

theorem factorizedMul_root (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).root = C.root := by
  unfold factorizedMul; rfl

theorem factorizedMul_kind_input (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) {u : N} {s : Finset ι} {fn : (∀ i, Dom i) → S} {dep}
    (hk : C.kind u = .input s fn dep) :
    ∃ d, (C.factorizedMul W ω).kind u =
      .input s (fun x ↦ fn x * ∏ i ∈ W ∩ s, ω i (x i)) d := by
  refine ⟨fun x y hxy ↦ ?_, by unfold factorizedMul; dsimp only; rw [hk]⟩
  rw [dep x y hxy]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [hxy i (Finset.mem_inter.mp hi).2]

theorem factorizedMul_kind_prod (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) {u l r : N} (hk : C.kind u = .prod l r) :
    (C.factorizedMul W ω).kind u = .prod l r := by
  unfold factorizedMul; dsimp only; rw [hk]

theorem factorizedMul_kind_sum (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) {u : N} {cs : List N} {hne : cs ≠ []}
    (hk : C.kind u = .sum cs hne) :
    (C.factorizedMul W ω).kind u = .sum cs hne := by
  unfold factorizedMul; dsimp only; rw [hk]

theorem factorizedMul_scope (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) (u : N) :
    (C.factorizedMul W ω).scope u = C.scope u := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨d, hk'⟩ := C.factorizedMul_kind_input W ω hk
      rw [(C.factorizedMul W ω).scope_input hk', C.scope_input hk]
    | prod l r =>
      have hk' := C.factorizedMul_kind_prod W ω hk
      rw [(C.factorizedMul W ω).scope_prod hk', C.scope_prod hk]
      have hlt := C.prod_lt u l r hk
      rw [ih l hlt.1, ih r hlt.2]
    | sum cs hne =>
      have hk' := C.factorizedMul_kind_sum W ω hk
      rw [(C.factorizedMul W ω).scope_sum hk', C.scope_sum hk]
      congr 1
      apply List.map_congr_left
      intro v hv
      exact ih v (C.sum_lt u cs hne v hk hv)

theorem factorizedMul_vars (C : AlgCircuit ι Dom S N) (W : Finset ι)
    (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).vars = C.vars := by
  unfold vars
  rw [C.factorizedMul_root, C.factorizedMul_scope]

theorem factorizedMul_isSmooth (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth)
    (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsSmooth := by
  intro u cs hne hk v hv w hw
  cases hku : C.kind u with
  | input _ _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | prod _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | sum cs' hne' =>
    simp only [factorizedMul, hku] at hk; cases hk
    rw [C.factorizedMul_scope, C.factorizedMul_scope]
    exact hsm u cs hne hku v hv w hw

theorem factorizedMul_isDecomposable (C : AlgCircuit ι Dom S N) (hdec : C.IsDecomposable)
    (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsDecomposable := by
  intro u l r hk
  cases hku : C.kind u with
  | input _ _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | sum _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | prod l' r' =>
    simp only [factorizedMul, hku] at hk; cases hk
    rw [C.factorizedMul_scope, C.factorizedMul_scope]
    exact hdec u l r hku

theorem factorizedMul_isUnivariate (C : AlgCircuit ι Dom S N) (huni : C.IsUnivariate)
    (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsUnivariate := by
  intro u s fn dep hk
  cases hku : C.kind u with
  | sum _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | prod _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | input s' fn' dep' =>
    simp only [factorizedMul, hku] at hk; cases hk
    exact huni u s fn' dep' hku

theorem factorizedMul_isXFirst (C : AlgCircuit ι Dom S N) {X Y : Finset ι}
    (hxf : C.IsXFirst X Y) (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsXFirst X Y := by
  intro u l r hk
  cases hku : C.kind u with
  | input _ _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | sum _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | prod l' r' =>
    simp only [factorizedMul, hku] at hk; cases hk
    simpa only [C.factorizedMul_scope] using hxf u l r hku

/-- Semantic correctness of `factorizedMul` at every node of a smooth, decomposable circuit. -/
theorem factorizedMul_eval (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth)
    (hdec : C.IsDecomposable) (W : Finset ι) (ω : ∀ i, Dom i → S) (u : N)
    (x : ∀ i, Dom i) :
    (C.factorizedMul W ω).eval u x = C.eval u x * factorizedFn (W ∩ C.scope u) ω x := by
  induction u using C.induction_on with
  | h u ih =>
    cases hk : C.kind u with
    | input s fn dep =>
      obtain ⟨d, hk'⟩ := C.factorizedMul_kind_input W ω hk
      rw [(C.factorizedMul W ω).eval_input hk', C.eval_input hk, C.scope_input hk,
        factorizedFn_eq_prod]
    | prod l r =>
      have hk' := C.factorizedMul_kind_prod W ω hk
      have hlt := C.prod_lt u l r hk
      rw [(C.factorizedMul W ω).eval_prod hk', C.eval_prod hk,
          ih l hlt.1, ih r hlt.2, C.scope_prod hk]
      have hdisj : Disjoint (W ∩ C.scope l) (W ∩ C.scope r) :=
        (hdec u l r hk).mono Finset.inter_subset_right Finset.inter_subset_right
      have hunion : W ∩ (C.scope l ∪ C.scope r) = (W ∩ C.scope l) ∪ (W ∩ C.scope r) :=
        Finset.inter_union_distrib_left W (C.scope l) (C.scope r)
      rw [hunion, factorizedFn_union hdisj]
      ac_rfl
    | sum cs hne =>
      have hk' : (C.factorizedMul W ω).kind u = .sum cs hne := by
        simp [factorizedMul, hk]
      rw [(C.factorizedMul W ω).eval_sum hk', C.eval_sum hk]
      have hmap : cs.map (fun v ↦ (C.factorizedMul W ω).eval v x) =
          cs.map (fun v ↦ C.eval v x * factorizedFn (W ∩ C.scope u) ω x) := by
        apply List.map_congr_left
        intro v hv
        rw [ih v (C.sum_lt u cs hne v hk hv), C.scope_child_eq_of_smooth hsm hk hv]
      rw [hmap]
      clear hmap ih hk hk' hne
      induction cs with
      | nil => simp
      | cons a l ihl =>
        simp only [List.map_cons, List.sum_cons, ihl, add_mul]

/-- Semantic correctness of `factorizedMul` at the root when `W ⊆ C.vars`. -/
theorem factorizedMul_evalRoot (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth)
    (hdec : C.IsDecomposable) {W : Finset ι} (hW : W ⊆ C.vars)
    (ω : ∀ i, Dom i → S) (x : ∀ i, Dom i) :
    (C.factorizedMul W ω).evalRoot x = prodFn C.evalRoot (factorizedFn W ω) x := by
  unfold evalRoot
  have hW' : W ∩ C.scope C.root = W := Finset.inter_eq_left.mpr hW
  rw [prodFn_eq, C.factorizedMul_root, C.factorizedMul_eval hsm hdec W ω C.root x, hW']

/-- `factorizedMul` preserves `X`-determinism for any variable subset `X`. -/
theorem factorizedMul_isXDeterministic (C : AlgCircuit ι Dom S N) (hsm : C.IsSmooth)
    (hdec : C.IsDecomposable) {X : Finset ι} (hdet : C.IsXDeterministic X)
    (W : Finset ι) (ω : ∀ i, Dom i → S) :
    (C.factorizedMul W ω).IsXDeterministic X := by
  intro u cs hne hk
  cases hku : C.kind u with
  | input _ _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | prod _ _ => simp only [factorizedMul, hku] at hk; cases hk
  | sum cs' hne' =>
    simp only [factorizedMul, hku] at hk; cases hk
    rcases hdet u cs hne hku with hdisj | hsupp
    · exact Or.inl (by rwa [C.factorizedMul_scope])
    · right
      intro i j hij y₁ y₂ heq hne₁
      rw [C.factorizedMul_eval hsm hdec W ω] at hne₁ ⊢
      have h1 : C.eval (cs.get i) y₁ ≠ 0 := left_ne_zero_of_mul hne₁
      have heq' : ∀ k ∈ C.scope (cs.get i) ∩ X, y₁ k = y₂ k := by
        simpa only [C.factorizedMul_scope] using heq
      rw [hsupp i j hij y₁ y₂ heq' h1, zero_mul]

/-- `factorizedMul` preserves `X`-support-compatibility with any `C_other`. -/
theorem factorizedMul_isXSupportCompatible {N' : Type*} [Fintype N']
    {S' : Type*} [CommSemiring S']
    (C : AlgCircuit ι Dom S N) (C_other : AlgCircuit ι Dom S' N') {X : Finset ι}
    (h : C_other.IsXSupportCompatible C X) (W : Finset ι) (ω : ∀ i, Dom i → S) :
    C_other.IsXSupportCompatible (C.factorizedMul W ω) X := by
  obtain ⟨hsmO, hdecO, hsm, hdec, hX, ⟨ι'⟩⟩ := h
  let e : { u : N // (C.scope u ∩ X).Nonempty } ≃
      { u : N // ((C.factorizedMul W ω).scope u ∩ X).Nonempty } :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [C.factorizedMul_scope] using hu⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, by simpa only [C.factorizedMul_scope] using hu⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_val : ∀ u, ((ι'.equiv.trans e) u).1 = (ι'.equiv u).1 := fun _ ↦ rfl
  refine ⟨hsmO, hdecO, C.factorizedMul_isSmooth hsm W ω,
    C.factorizedMul_isDecomposable hdec W ω, ?_, ⟨?_⟩⟩
  · simpa only [C.factorizedMul_vars] using hX
  · refine
      { equiv := ι'.equiv.trans e
        scope_eq := fun u ↦ by
          rw [he_val, C.factorizedMul_scope]
          exact ι'.scope_eq u
        root_eq := fun hr hr' ↦ by
          have hr'' : (C.scope C.root ∩ X).Nonempty := by
            simpa only [C.factorizedMul_root, C.factorizedMul_scope] using hr'
          have h1 := congrArg Subtype.val (ι'.root_eq hr hr'')
          apply Subtype.ext
          change ((ι'.equiv.trans e) ⟨C_other.root, hr⟩).1 = (C.factorizedMul W ω).root
          rw [he_val, C.factorizedMul_root]
          exact h1
        map_input := fun u s fn dep hk ↦ by
          obtain ⟨s', fn', dep', hk'⟩ := ι'.map_input u s fn dep hk
          obtain ⟨d, hk''⟩ := C.factorizedMul_kind_input W ω hk'
          refine ⟨s', fun x ↦ fn' x * ∏ i ∈ W ∩ s', ω i (x i), d, ?_⟩
          rw [he_val]
          exact hk''
        map_prod := fun u l r hk ↦ by
          obtain ⟨l', r', hk', hl1, hl2, hr1, hr2⟩ := ι'.map_prod u l r hk
          refine ⟨l', r', by rw [he_val]; exact C.factorizedMul_kind_prod W ω hk',
            ?_, ?_, ?_, ?_⟩
          · intro hl
            obtain ⟨hl', heq⟩ := hl1 hl
            refine ⟨by simpa only [C.factorizedMul_scope] using hl',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hl'
            obtain ⟨hl, heq⟩ := hl2 (by simpa only [C.factorizedMul_scope] using hl')
            exact ⟨hl, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr
            obtain ⟨hr', heq⟩ := hr1 hr
            refine ⟨by simpa only [C.factorizedMul_scope] using hr',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro hr'
            obtain ⟨hr, heq⟩ := hr2 (by simpa only [C.factorizedMul_scope] using hr')
            exact ⟨hr, Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
        map_sum := fun u cs hne hk ↦ by
          obtain ⟨cs', hne', hlen, hk', hch, hdisj⟩ := ι'.map_sum u cs hne hk
          refine ⟨cs', hne', hlen, by rw [he_val]; exact C.factorizedMul_kind_sum W ω hk',
            ?_, ?_⟩
          · intro i hi
            obtain ⟨hi', heq⟩ := hch i hi
            refine ⟨by simpa only [C.factorizedMul_scope] using hi',
              Subtype.ext (by rw [he_val]; exact congrArg Subtype.val heq)⟩
          · intro i j hij y₁ y₂ heq hne₁
            rw [C.factorizedMul_eval hsm hdec W ω]
            rw [hdisj i j hij y₁ y₂ heq hne₁, zero_mul] }

end AlgCircuit

end Papers.arxiv_2412_05481
