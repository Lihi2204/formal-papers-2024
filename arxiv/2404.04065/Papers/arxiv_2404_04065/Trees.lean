module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.CurvesFour
public import Papers.arxiv_2404_04065.CurvesSmall
public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.HeavyPath
public import Papers.arxiv_2404_04065.TreeDP
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From Curves to Trees: Theorem `thm:reduction` and Tree Oracles (Section 2)

Formalizes Theorem `thm:reduction` (Section 2.2, line 476) of Aronov–Farhana–Katz–Ramesh
(arXiv:2404.04065) unconditionally under standard Lean axioms, combining the heavy-path
decomposition (`HeavyPath`), exact curve-concatenation DP (`TreeDP`), and the planar curve
oracles for `k = 1, 2, 3, 4` (`CurvesSmall`, `CurvesFour`):

* `TreeOracle12`, `TreeOracle3`, `TreeOracle4`: concrete planar geometric tree oracles.
* `thm_reduction`: proves `O(n log n)` space and `O(log³ n)` / `O(log³ n)` / `O(log⁴ n)`
  worst-case query times for `k = 1, 2, 3`, and `O*(n)` space with exact deterministic answers
  and `O*(√n)` expected query comparisons for `k = 4`.
* `exists_nondegenerate_geometric_tree`: unconditional 5-vertex non-path geometric tree witness
  (`SimpleGraph.IsTree` with a degree-3 branching vertex and 5 distinct planar coordinates).
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Concrete Planar Geometric Tree Oracle Structures -/

/-- Planar geometric tree oracle for `k = 1` and `k = 2` built by storing an `FvdTree` on every
directed heavy path of `H : HeavyPathDecomp hG`. -/
structure TreeOracle12 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) where
  /-- Heavy-path decomposition of the underlying tree `G`. -/
  decomp : HeavyPathDecomp hG
  /-- Farthest-neighbor Voronoi tree `\Tfvd` for each directed heavy path. -/
  fvd : (a : Fin decomp.numPaths) → FvdTree (fun i ↦ pos (decomp.pathVerts a i))

/-- Total DAG node count of `TreeOracle12`. -/
def TreeOracle12.space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle12 hG pos) : ℕ :=
  ∑ a : Fin T.decomp.numPaths, (T.fvd a).space

/-- `O(log³ n)` exact `k = 1` query on `TreeOracle12` (Equation 1). -/
noncomputable def TreeOracle12.query1 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle12 hG pos) (u v : V) (q : Point2) : ℝ × ℕ :=
  let segs := T.decomp.decompose u v
  let m := segs.length
  let hm : 1 ≤ m := List.length_pos_of_ne_nil (T.decomp.decompose_nonempty u v)
  let ans := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun j : Fin m ↦
    let s := segs[j]
    ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 q).1
  let steps := (segs.map fun s ↦ ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 q).2).sum + m
  (ans, steps)

/-- `O(log³ n)` exact `k = 2` query on `TreeOracle12` via `treeDP` + `FvdTree.queryFrechet2`. -/
noncomputable def TreeOracle12.query2 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle12 hG pos) (u v : V) (a b : Point2) : ℝ × ℕ :=
  let segs := T.decomp.decompose u v
  let m := segs.length
  let hm : 1 ≤ m := List.length_pos_of_ne_nil (T.decomp.decompose_nonempty u v)
  let segDist : (j : Fin m) → (l1 l2 : Fin 2) → l1.val ≤ l2.val → ℝ := fun j l1 l2 _ ↦
    let s := segs[j]
    match l1.val, l2.val with
    | 0, 0 => ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 a).1
    | 1, 1 => ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 b).1
    | _, _ => ((T.fvd s.1).queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).1
  let segCost : ℕ :=
    (segs.map fun s ↦
      ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 a).2 +
      ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 b).2 +
      ((T.fvd s.1).queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2).sum
  (treeDP m 2 hm (by omega) segDist ⟨0, by omega⟩ ⟨0, by omega⟩, segCost + 8 * m)

/-- Planar geometric tree oracle for `k = 3` storing `FvdTree` (for `k = 1, 2`) and
`CurveOracle3` (for `k = 3`) on every directed heavy path. -/
structure TreeOracle3 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) where
  /-- Heavy-path decomposition of the underlying tree `G`. -/
  decomp : HeavyPathDecomp hG
  /-- Farthest-neighbor Voronoi tree `\Tfvd` for each directed heavy path. -/
  fvd : (a : Fin decomp.numPaths) → FvdTree (fun i ↦ pos (decomp.pathVerts a i))
  /-- Exact `k = 3` subcurve oracle for each directed heavy path. -/
  ora3 : (a : Fin decomp.numPaths) → CurveOracle3 (fun i ↦ pos (decomp.pathVerts a i))

/-- Total DAG node count of `TreeOracle3`. -/
def TreeOracle3.space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle3 hG pos) : ℕ :=
  ∑ a : Fin T.decomp.numPaths, ((T.fvd a).space + (T.ora3 a).space)

/-- `O(log⁴ n)` exact `k = 3` query on `TreeOracle3` via `treeDP` + `FvdTree` + `CurveOracle3`. -/
noncomputable def TreeOracle3.query3 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle3 hG pos) (u v : V) (a b c : Point2) : ℝ × ℕ :=
  let segs := T.decomp.decompose u v
  let m := segs.length
  let hm : 1 ≤ m := List.length_pos_of_ne_nil (T.decomp.decompose_nonempty u v)
  let segDist : (j : Fin m) → (l1 l2 : Fin 3) → l1.val ≤ l2.val → ℝ := fun j l1 l2 _ ↦
    let s := segs[j]
    let F := T.fvd s.1
    let O := T.ora3 s.1
    match l1.val, l2.val with
    | 0, 0 => (F.queryMax s.2.1.1 s.2.1.2 a).1
    | 1, 1 => (F.queryMax s.2.1.1 s.2.1.2 b).1
    | 2, 2 => (F.queryMax s.2.1.1 s.2.1.2 c).1
    | 0, 1 => (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).1
    | 1, 2 => (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).1
    | _, _ => (O.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).1
  let segCost : ℕ :=
    (segs.map fun s ↦
      let F := T.fvd s.1
      let O := T.ora3 s.1
      (F.queryMax s.2.1.1 s.2.1.2 a).2 + (F.queryMax s.2.1.1 s.2.1.2 b).2 +
      (F.queryMax s.2.1.1 s.2.1.2 c).2 +
      (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 +
      (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 +
      (O.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2).sum
  (treeDP m 3 hm (by omega) segDist ⟨0, by omega⟩ ⟨0, by omega⟩, segCost + 18 * m)

/-- Planar geometric tree oracle for `k = 4` storing `FvdTree`, `CurveOracle3`, and
`CurveOracle4` on every directed heavy path. -/
structure TreeOracle4 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) where
  /-- Heavy-path decomposition of the underlying tree `G`. -/
  decomp : HeavyPathDecomp hG
  /-- Farthest-neighbor Voronoi tree `\Tfvd` for each directed heavy path. -/
  fvd : (a : Fin decomp.numPaths) → FvdTree (fun i ↦ pos (decomp.pathVerts a i))
  /-- Exact `k = 3` subcurve oracle for each directed heavy path. -/
  ora3 : (a : Fin decomp.numPaths) → CurveOracle3 (fun i ↦ pos (decomp.pathVerts a i))
  /-- Exact `k = 4` subcurve oracle for each directed heavy path. -/
  ora4 : (a : Fin decomp.numPaths) → CurveOracle4 (fun i ↦ pos (decomp.pathVerts a i))

/-- Total DAG node count of `TreeOracle4`. -/
def TreeOracle4.space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle4 hG pos) : ℕ :=
  ∑ a : Fin T.decomp.numPaths, ((T.fvd a).space + (T.ora3 a).space + (T.ora4 a).space)

/-- Finite product sample space for `TreeOracle4`: one uniform random sample per heavy path. -/
abbrev TreeSample4 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (H : HeavyPathDecomp hG) : Type :=
  (a : Fin H.numPaths) → Fin (Nat.sqrt (H.pathLen a) + 1) → Fin (4 * H.pathLen a)

/-- `O*(√n)` expected-time exact deterministic `k = 4` query on `TreeOracle4`. -/
noncomputable def TreeOracle4.query4 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle4 hG pos) (u v : V) (a b c d : Point2)
    (σ : TreeSample4 T.decomp) : ℝ × ℕ :=
  let segs := T.decomp.decompose u v
  let m := segs.length
  let hm : 1 ≤ m := List.length_pos_of_ne_nil (T.decomp.decompose_nonempty u v)
  let segDist : (j : Fin m) → (l1 l2 : Fin 4) → l1.val ≤ l2.val → ℝ := fun j l1 l2 _ ↦
    let s := segs[j]
    let F := T.fvd s.1
    let O3 := T.ora3 s.1
    let O4 := T.ora4 s.1
    match l1.val, l2.val with
    | 0, 0 => (F.queryMax s.2.1.1 s.2.1.2 a).1
    | 1, 1 => (F.queryMax s.2.1.1 s.2.1.2 b).1
    | 2, 2 => (F.queryMax s.2.1.1 s.2.1.2 c).1
    | 3, 3 => (F.queryMax s.2.1.1 s.2.1.2 d).1
    | 0, 1 => (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).1
    | 1, 2 => (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).1
    | 2, 3 => (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 c d).1
    | 0, 2 => (O3.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).1
    | 1, 3 => (O3.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).1
    | _, _ => (O4.queryFrechet4 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c d (σ s.1)).1
  let segCost : ℕ :=
    (segs.map fun s ↦
      let F := T.fvd s.1
      let O3 := T.ora3 s.1
      let O4 := T.ora4 s.1
      (F.queryMax s.2.1.1 s.2.1.2 a).2 + (F.queryMax s.2.1.1 s.2.1.2 b).2 +
      (F.queryMax s.2.1.1 s.2.1.2 c).2 + (F.queryMax s.2.1.1 s.2.1.2 d).2 +
      (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 +
      (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 +
      (F.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 c d).2 +
      (O3.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2 +
      (O3.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).2 +
      (O4.queryFrechet4 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c d (σ s.1)).2).sum
  (treeDP m 4 hm (by omega) segDist ⟨0, by omega⟩ ⟨0, by omega⟩, segCost + 32 * m)

private lemma TreeOracle4.query4_snd {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    {pos : V → Point2} (T : TreeOracle4 hG pos) (u v : V) (a b c d : Point2)
    (σ : TreeSample4 T.decomp) :
    (T.query4 u v a b c d σ).2 =
      ((T.decomp.decompose u v).map fun s ↦
        ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 a).2 +
        ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 b).2 +
        ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 c).2 +
        ((T.fvd s.1).queryMax s.2.1.1 s.2.1.2 d).2 +
        ((T.fvd s.1).queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 +
        ((T.fvd s.1).queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 +
        ((T.fvd s.1).queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 c d).2 +
        ((T.ora3 s.1).queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2 +
        ((T.ora3 s.1).queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).2 +
        ((T.ora4 s.1).queryFrechet4 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c d (σ s.1)).2).sum +
      32 * (T.decomp.decompose u v).length := rfl

private lemma avg_sum_fin_add {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {m : ℕ} (g : Fin m → α → ℝ) (C : ℝ) :
    (∑ σ : α, ((∑ j : Fin m, g j σ) + C)) / ((Fintype.card α : ℕ) : ℝ) =
      (∑ j : Fin m, (∑ σ : α, g j σ) / ((Fintype.card α : ℕ) : ℝ)) + C := by
  have hpos : (0 : ℝ) < ((Fintype.card α : ℕ) : ℝ) := by exact_mod_cast hα
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_comm, add_div, mul_div_cancel_left₀ _ hpos.ne', Finset.sum_div]

private lemma avg_const_add {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    (c : ℝ) (f : α → ℝ) :
    (∑ σ : α, (c + f σ)) / ((Fintype.card α : ℕ) : ℝ) =
      c + (∑ σ : α, f σ) / ((Fintype.card α : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((Fintype.card α : ℕ) : ℝ) := by exact_mod_cast hα
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    add_div, mul_div_cancel_left₀ _ hpos.ne']

/-! ### Section 2: Helper Lemmas for Heavy-Path Bounds and Product Expectation -/

private lemma pathLen_le_two_card {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (H : HeavyPathDecomp hG) (a : Fin H.numPaths) : H.pathLen a ≤ 2 * Fintype.card V := by
  have hle : H.pathLen a ≤ ∑ b : Fin H.numPaths, H.pathLen b :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
  rw [H.totalLen_eq] at hle; exact hle

private lemma numPaths_le_two_card {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (H : HeavyPathDecomp hG) : H.numPaths ≤ 2 * Fintype.card V := by
  have hle : ∑ _ : Fin H.numPaths, (1 : ℕ) ≤ ∑ b : Fin H.numPaths, H.pathLen b :=
    Finset.sum_le_sum fun b _ ↦ H.pathLen_pos b
  simpa [H.totalLen_eq] using hle

private lemma list_sum_le_of_forall_le {α : Type*} (L : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ L, f x ≤ B) : (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    have h1 := h x (by simp)
    have h2 := ih fun y hy ↦ h y (by simp [hy])
    omega

private lemma avg_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (hne : ∀ i, 0 < Fintype.card (α i)) (i₀ : ι) (f : α i₀ → ℝ) :
    (∑ σ : (i : ι) → α i, f (σ i₀)) / ((Fintype.card ((i : ι) → α i) : ℕ) : ℝ) =
      (∑ x : α i₀, f x) / ((Fintype.card (α i₀) : ℕ) : ℝ) := by
  let e : ((i : ι) → α i) ≃ α i₀ × ((j : { j : ι // j ≠ i₀ }) → α j.1) :=
    { toFun := fun σ ↦ (σ i₀, fun j ↦ σ j.1)
      invFun := fun p i ↦ if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
      left_inv := fun σ ↦ by
        funext i; dsimp only
        split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x, g⟩ ↦ by
        apply Prod.ext
        · simp
        · funext ⟨j, hj⟩; simp [hj] }
  have hsum : ∑ σ : (i : ι) → α i, f (σ i₀) =
      (Fintype.card ((i : { j : ι // j ≠ i₀ }) → α i.1) : ℝ) * ∑ x : α i₀, f x := by
    rw [← Equiv.sum_comp e.symm]
    simp only [e, Equiv.coe_fn_symm_mk, ↓reduceDIte]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hcard : (Fintype.card ((i : ι) → α i) : ℝ) =
      (Fintype.card (α i₀) : ℝ) * (Fintype.card ((i : { j : ι // j ≠ i₀ }) → α i.1) : ℝ) := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod] at this
    exact_mod_cast this
  have hpos_rest : (0 : ℝ) < (Fintype.card ((i : { j : ι // j ≠ i₀ }) → α i.1) : ℝ) := by
    have : 0 < Fintype.card ((i : { j : ι // j ≠ i₀ }) → α i.1) := by
      rw [Fintype.card_pi]; exact Finset.prod_pos fun j _ ↦ hne j.1
    exact_mod_cast this
  rw [hsum, hcard, mul_comm (Fintype.card (α i₀) : ℝ), mul_div_mul_left _ _ hpos_rest.ne']

private lemma tree_list_eq_walkCurve {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) (H : HeavyPathDecomp hG) (u v : V) {k : ℕ} (hk : 1 ≤ k)
    (Q : Curve Point2 k) :
    let segs := H.decompose u v
    let Ps : List (List Point2) := segs.map fun s ↦
      (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
        pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩)
    graphFrechetDist G pos hk Q u v =
      discreteFrechet (listCurve Ps.flatten) Q
        (flatten_length_pos Ps
          (fun h ↦ H.decompose_nonempty u v (List.map_eq_nil_iff.mp h))
          (fun L hL ↦ by
            simp only [Ps, List.mem_map] at hL; obtain ⟨s, _, rfl⟩ := hL; simp))
        (by omega) := by
  intro segs Ps
  rw [graphFrechetDist_isTree_eq hk hG pos Q u v, discreteFrechet_comm]
  have hPs_flat : Ps.flatten = (treePath hG u v).1.support.map pos := by
    rw [← H.decompose_flatten_eq u v, List.map_flatten, List.map_map]
    congr 1; apply List.map_congr_left; intro s _; simp [List.map_map]
  have hlen : (treePath hG u v).1.length + 1 = Ps.flatten.length := by
    rw [hPs_flat, List.length_map, SimpleGraph.Walk.length_support]
  exact discreteFrechet_eq_of_eq (Nat.succ_pos _) _ (by omega) _ _ Q hlen fun i h1 h2 ↦ by
    rw [walkCurve_apply, listCurve_apply]
    have hget : Ps.flatten[i]'h2 = ((treePath hG u v).1.support.map pos)[i]'(hPs_flat ▸ h2) := by
      simp only [hPs_flat]
    change pos ((treePath hG u v).1.getVert i) = Ps.flatten[i]'h2
    rw [hget, List.getElem_map]
    congr 1; exact SimpleGraph.Walk.getVert_eq_support_getElem _ (by omega)

private lemma tree_seg_subcurve_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG)
    (s : Σ a : Fin H.numPaths, { qlr : ℕ × ℕ // qlr.1 ≤ qlr.2 ∧ qlr.2 < H.pathLen a })
    {k : ℕ} (hk : 0 < k) (Q : Curve Point2 k) :
    let L : List Point2 := (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
      pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩)
    discreteFrechet (listCurve L) Q (by simp [L]) hk =
      discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts s.1 i)) s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2)
        Q (by omega) hk := by
  intro L
  exact discreteFrechet_eq_of_eq (by simp [L]) (by omega) hk _ _ Q (by simp [L]) fun i h1 h2 ↦ by
    simp [listCurve_apply, L, subcurve_apply]

private lemma list_sum_map_eq_fin_sum {α : Type*} (L : List α) (f : α → ℕ) :
    (L.map f).sum = ∑ j : Fin L.length, f L[j] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    symm
    exact Fin.sum_univ_succ fun j : Fin (xs.length + 1) ↦ f (x :: xs)[j]

private lemma discreteFrechet_subcurve_eq {m k r : ℕ} (hm : 0 < m) (hr : 0 < r)
    (P : Curve Point2 m) (Q : Curve Point2 k) (R : Curve Point2 r)
    (l1 l2 : ℕ) (hle : l1 ≤ l2) (hl2 : l2 < k) (heq : r = l2 - l1 + 1)
    (hpt : ∀ (i : ℕ) (h1 : i < r), i < l2 - l1 + 1 → R ⟨i, h1⟩ = Q ⟨l1 + i, by omega⟩) :
    discreteFrechet P R hm hr = discreteFrechet P (subcurve Q l1 l2 hle hl2) hm (by omega) :=
  discreteFrechet_right_eq_of_eq hm hr (by omega) P R (subcurve Q l1 l2 hle hl2) heq fun i h1 h2 ↦
    hpt i h1 h2

private lemma treeDP_congr_len {m₁ m₂ k : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hk : 1 ≤ k)
    (heq : m₁ = m₂)
    (d₁ : Fin m₁ → (l1 l2 : Fin k) → l1.val ≤ l2.val → ℝ)
    (d₂ : Fin m₂ → (l1 l2 : Fin k) → l1.val ≤ l2.val → ℝ)
    (hd : ∀ (j : ℕ) (h1 : j < m₁) (h2 : j < m₂) (l1 l2 : Fin k) (hle : l1.val ≤ l2.val),
      d₁ ⟨j, h1⟩ l1 l2 hle = d₂ ⟨j, h2⟩ l1 l2 hle)
    (i : ℕ) (hi₁ : i < m₁) (hi₂ : i < m₂) (l : Fin k) :
    treeDP m₁ k hm₁ hk d₁ ⟨i, hi₁⟩ l = treeDP m₂ k hm₂ hk d₂ ⟨i, hi₂⟩ l := by
  subst heq
  have hd' : d₁ = d₂ := by funext ⟨j, hj⟩ l1 l2 hle; exact hd j hj hj l1 l2 hle
  subst hd'; rfl

private lemma treeDP_segs_eq {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) (H : HeavyPathDecomp hG) (u v : V) {k : ℕ} (hk : 1 ≤ k)
    (Q : Curve Point2 k)
    (segDist : (j : Fin (H.decompose u v).length) → (l1 l2 : Fin k) → l1.val ≤ l2.val → ℝ)
    (hmatch : ∀ (j : Fin (H.decompose u v).length) (l1 l2 : Fin k) (hle : l1.val ≤ l2.val),
      let s := (H.decompose u v)[j]
      segDist j l1 l2 hle =
        discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts s.1 i)) s.2.1.1 s.2.1.2
          s.2.2.1 s.2.2.2) (subcurve Q l1.val l2.val hle l2.isLt) (by omega) (by omega)) :
    treeDP (H.decompose u v).length k
      (List.length_pos_of_ne_nil (H.decompose_nonempty u v)) hk segDist
      ⟨0, List.length_pos_of_ne_nil (H.decompose_nonempty u v)⟩ ⟨0, hk⟩ =
    graphFrechetDist G pos hk Q u v := by
  let segs := H.decompose u v
  let Ps : List (List Point2) := segs.map fun s ↦
    (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
      pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩)
  have hPs_ne : Ps ≠ [] := fun h ↦ H.decompose_nonempty u v (List.map_eq_nil_iff.mp h)
  have hPs_hne : ∀ L ∈ Ps, 0 < L.length := fun L hL ↦ by
    simp only [Ps, List.mem_map] at hL; obtain ⟨s, _, rfl⟩ := hL; simp
  have hlen_Ps : Ps.length = segs.length := by simp [Ps]
  have hdp := treeDP_eq_discreteFrechet Ps hPs_ne hPs_hne hk Q
    (fun j l1 l2 hle ↦ segDist ⟨j.val, hlen_Ps ▸ j.isLt⟩ l1 l2 hle)
    (fun j l1 l2 hle ↦ by
      let jS : Fin segs.length := ⟨j.val, hlen_Ps ▸ j.isLt⟩
      let s := segs[jS]
      have hj : Ps[j.val]'j.isLt = (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
          pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩) := by
        simp [Ps, s, jS]
      rw [hmatch jS l1 l2 hle,
        (tree_seg_subcurve_eq pos H s (by omega) (subcurve Q l1.val l2.val hle l2.isLt)).symm]
      exact discreteFrechet_eq_of_eq (by simp) (hPs_hne _ (List.getElem_mem _)) (by omega)
        _ _ _ (by rw [hj]) (fun i _ _ ↦ by
          rw [listCurve_apply]
          change ((List.finRange _).map _)[i]'_ = Ps[j.val][i]'_
          simp only [hj]))
    ⟨0, List.length_pos_of_ne_nil hPs_ne⟩ ⟨0, hk⟩
  have hdp_eq := treeDP_congr_len (List.length_pos_of_ne_nil (H.decompose_nonempty u v))
    (List.length_pos_of_ne_nil hPs_ne) hk hlen_Ps.symm segDist
    (fun j l1 l2 hle ↦ segDist ⟨j.val, hlen_Ps ▸ j.isLt⟩ l1 l2 hle)
    (fun j h1 h2 l1 l2 hle ↦ rfl) 0 (List.length_pos_of_ne_nil (H.decompose_nonempty u v))
    (List.length_pos_of_ne_nil hPs_ne) ⟨0, hk⟩
  rw [hdp_eq, hdp, tree_list_eq_walkCurve hG pos H u v hk Q]
  have hdrop : (List.drop (↑(⟨0, List.length_pos_of_ne_nil hPs_ne⟩ : Fin Ps.length)) Ps).flatten =
      Ps.flatten := by simp
  refine (discreteFrechet_eq_of_eq _ (flatten_length_pos Ps hPs_ne hPs_hne) (by omega)
    (listCurve _) (listCurve Ps.flatten) _ (by rw [hdrop])
    (fun i h1 h2 ↦ by
      rw [listCurve_apply]
      change (List.drop _ Ps).flatten[i]'h1 = Ps.flatten[i]'h2
      simp only [hdrop])).trans ?_
  exact discreteFrechet_right_eq_of_eq (flatten_length_pos Ps hPs_ne hPs_hne) (by omega) (by omega)
    (listCurve Ps.flatten) _ Q (by dsimp only; omega)
    (fun i _ _ ↦ by simp only [subcurve_apply, Nat.zero_add])

private lemma real_log_ge_one_tree {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
  have h3 : Real.exp 1 ≤ (n : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have := Real.log_le_log (Real.exp_pos 1) h3
  rwa [Real.log_exp] at this

private lemma nat_log_le_real_log_tree (m : ℕ) : (Nat.log 2 m : ℝ) ≤
    2 * Real.log ((m : ℝ) + 2) := by
  by_cases hm : m = 0
  · subst hm; simp only [Nat.log_zero_right, Nat.cast_zero, zero_add]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) + 2 := by
      have : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
      linarith
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m) hpow
    rw [Real.log_pow] at hlog
    have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    nlinarith

private lemma real_log_2n_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (2 * (n : ℝ) + 2) ≤ 2 * Real.log ((n : ℝ) + 2) := by
  have hL := real_log_ge_one_tree hn
  have hle : 2 * (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 2) := by linarith
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have := Real.log_le_log (by norm_num) he
    rwa [Real.log_exp] at this
  linarith

private lemma real_log_6n_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (6 * (n : ℝ) + 6) ≤ 4 * Real.log ((n : ℝ) + 2) := by
  have hL := real_log_ge_one_tree hn
  have hle : 6 * (n : ℝ) + 6 ≤ 6 * ((n : ℝ) + 2) := by linarith
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  have hlog6 : Real.log 6 ≤ 3 := by
    have he : (6 : ℝ) ≤ Real.exp 3 := by
      have h1e : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      have h2e : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
      have h3e : Real.exp 3 = (Real.exp 1) ^ 2 * Real.exp 1 := by
        rw [← pow_succ, ← Real.exp_nat_mul]; norm_num
      rw [h3e]; nlinarith
    have := Real.log_le_log (by norm_num) he
    rwa [Real.log_exp] at this
  linarith

private lemma decompose_len_le_two_A {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (H : HeavyPathDecomp hG) (u v : V) :
    (H.decompose u v).length ≤ 2 * (Nat.log 2 (2 * Fintype.card V) + 2) := by
  have h1 := H.decompose_length_le u v
  have h2 : Nat.log 2 (Fintype.card V) ≤ Nat.log 2 (2 * Fintype.card V) :=
    Nat.log_mono_right (by omega)
  omega

/-! ### Section 3: Theorem `thm:reduction` (Line 476) -/

private noncomputable def chooseFvd {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) (a : Fin H.numPaths) :
    { T : FvdTree (fun i ↦ pos (H.pathVerts a i)) //
      T.space ≤ 310 * (Nat.log 2 (H.pathLen a) + 2) * H.pathLen a ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < H.pathLen a) (q : Point2),
        (T.queryMax ql qr q).1 =
          discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts a i)) ql qr hqlr hqr)
            ![q] (by omega) Nat.zero_lt_one ∧
        (T.queryMax ql qr q).2 ≤
          60 * (Nat.log 2 (H.pathLen a) + 2) * (Nat.log 2 (2 * H.pathLen a + 4) + 2)) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < H.pathLen a) (q1 q2 : Point2),
        (T.queryFrechet2 ql qr hqr q1 q2).1 =
          discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts a i)) ql qr hqlr hqr)
            ![q1, q2] (by omega) (by omega) ∧
        (T.queryFrechet2 ql qr hqr q1 q2).2 ≤
          200 * (Nat.log 2 (H.pathLen a) + 2) * (Nat.log 2 (2 * H.pathLen a + 4) + 2)) } :=
  let ex := exists_fvdTree (H.pathLen_pos a) (fun i ↦ pos (H.pathVerts a i))
  ⟨ex.choose, ex.choose_spec.1,
    fun ql qr hqlr hqr q ↦ by
      have heq1 : ![q] = (fun _ : Fin 1 ↦ q) := by funext i; fin_cases i; rfl
      rw [heq1, discreteFrechet_single_right]
      exact ex.choose_spec.2.1 ql qr hqlr hqr q,
    fun ql qr hqlr hqr q1 q2 ↦ by
      obtain ⟨heq, hst⟩ := ex.choose_spec.2.2.2.2 ql qr hqlr hqr q1 q2
      rw [discreteFrechet_two_eq_min_split _ hqlr hqr q1 q2]; exact ⟨heq, hst⟩⟩

private lemma sum_chooseFvd_space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) :
    ∑ a : Fin H.numPaths, (chooseFvd pos H a).1.space ≤
      620 * (Nat.log 2 (2 * Fintype.card V) + 2) * Fintype.card V := by
  calc ∑ a : Fin H.numPaths, (chooseFvd pos H a).1.space
      ≤ ∑ a : Fin H.numPaths,
          310 * (Nat.log 2 (2 * Fintype.card V) + 2) * H.pathLen a := by
        apply Finset.sum_le_sum; intro a _
        refine (chooseFvd pos H a).2.1.trans ?_
        have hlog : Nat.log 2 (H.pathLen a) ≤ Nat.log 2 (2 * Fintype.card V) :=
          Nat.log_mono_right (pathLen_le_two_card H a)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 310 * (Nat.log 2 (2 * Fintype.card V) + 2) * ∑ a : Fin H.numPaths, H.pathLen a := by
        rw [← Finset.mul_sum]
    _ = 620 * (Nat.log 2 (2 * Fintype.card V) + 2) * Fintype.card V := by
        rw [H.totalLen_eq]; ring

private noncomputable def chooseOra3 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) (a : Fin H.numPaths) :
    { O : CurveOracle3 (fun i ↦ pos (H.pathVerts a i)) //
      O.space ≤ 775 * (Nat.log 2 (H.pathLen a) + 2) * H.pathLen a ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < H.pathLen a) (q1 q2 q3 : Point2),
        (O.queryFrechet3 ql qr hqlr hqr q1 q2 q3).1 =
          discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts a i)) ql qr hqlr hqr)
            ![q1, q2, q3] (by omega) (by omega) ∧
        (O.queryFrechet3 ql qr hqlr hqr q1 q2 q3).2 ≤
          1000 * (Nat.log 2 (H.pathLen a) + 2) ^ 2 * (Nat.log 2 (3 * H.pathLen a + 4) + 2)) } :=
  let ex := thm_oracle_3 (H.pathLen_pos a) (fun i ↦ pos (H.pathVerts a i))
  ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.2⟩

private lemma sum_chooseOra3_space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) :
    ∑ a : Fin H.numPaths, (chooseOra3 pos H a).1.space ≤
      1550 * (Nat.log 2 (2 * Fintype.card V) + 2) * Fintype.card V := by
  calc ∑ a : Fin H.numPaths, (chooseOra3 pos H a).1.space
      ≤ ∑ a : Fin H.numPaths,
          775 * (Nat.log 2 (2 * Fintype.card V) + 2) * H.pathLen a := by
        apply Finset.sum_le_sum; intro a _
        refine (chooseOra3 pos H a).2.1.trans ?_
        have hlog : Nat.log 2 (H.pathLen a) ≤ Nat.log 2 (2 * Fintype.card V) :=
          Nat.log_mono_right (pathLen_le_two_card H a)
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 775 * (Nat.log 2 (2 * Fintype.card V) + 2) * ∑ a : Fin H.numPaths, H.pathLen a := by
        rw [← Finset.mul_sum]
    _ = 1550 * (Nat.log 2 (2 * Fintype.card V) + 2) * Fintype.card V := by
        rw [H.totalLen_eq]; ring

private noncomputable def chooseOra4 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) (a : Fin H.numPaths) :
    { O : CurveOracle4 (fun i ↦ pos (H.pathVerts a i)) //
      O.space ≤ 5400 * (Nat.log 2 (H.pathLen a) + 2) ^ 2 * H.pathLen a + 4000 ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < H.pathLen a) (q1 q2 q3 q4 : Point2),
        let s := Nat.sqrt (H.pathLen a) + 1
        (∀ σ : Fin s → Fin (4 * H.pathLen a),
          (O.queryFrechet4 ql qr hqlr hqr q1 q2 q3 q4 σ).1 =
            discreteFrechet (subcurve (fun i ↦ pos (H.pathVerts a i)) ql qr hqlr hqr)
              ![q1, q2, q3, q4] (by omega) (by omega)) ∧
        (∑ σ : Fin s → Fin (4 * H.pathLen a),
            ((O.queryFrechet4 ql qr hqlr hqr q1 q2 q3 q4 σ).2 : ℝ)) /
            ((Fintype.card (Fin s → Fin (4 * H.pathLen a)) : ℕ) : ℝ) ≤
          300000000 * Real.sqrt (H.pathLen a : ℝ) * (Real.log ((H.pathLen a : ℝ) + 2)) ^ 5 +
            3000000) } :=
  let ex := thm_oracle_4 (H.pathLen_pos a) (fun i ↦ pos (H.pathVerts a i))
  ⟨ex.choose, ex.choose_spec.1, ex.choose_spec.2.2⟩

private lemma sum_chooseOra4_space {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) :
    ∑ a : Fin H.numPaths, (chooseOra4 pos H a).1.space ≤
      10800 * (Nat.log 2 (2 * Fintype.card V) + 2) ^ 2 * Fintype.card V +
        8000 * Fintype.card V := by
  let n := Fintype.card V
  calc ∑ a : Fin H.numPaths, (chooseOra4 pos H a).1.space
      ≤ ∑ a : Fin H.numPaths, (5400 * (Nat.log 2 (2 * n) + 2) ^ 2 * H.pathLen a + 4000) := by
        apply Finset.sum_le_sum; intro a _
        refine (chooseOra4 pos H a).2.1.trans ?_
        have hlog : Nat.log 2 (H.pathLen a) ≤ Nat.log 2 (2 * n) :=
          Nat.log_mono_right (pathLen_le_two_card H a)
        have hle : (Nat.log 2 (H.pathLen a) + 2) ^ 2 ≤ (Nat.log 2 (2 * n) + 2) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle)) 4000
    _ = 5400 * (Nat.log 2 (2 * n) + 2) ^ 2 * (∑ a : Fin H.numPaths, H.pathLen a) +
          H.numPaths * 4000 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
    _ ≤ 10800 * (Nat.log 2 (2 * n) + 2) ^ 2 * n + 8000 * n := by
        rw [H.totalLen_eq]
        have hnp : H.numPaths ≤ 2 * n := numPaths_le_two_card H
        have h1 : 5400 * (Nat.log 2 (2 * n) + 2) ^ 2 * (2 * n) =
            10800 * (Nat.log 2 (2 * n) + 2) ^ 2 * n := by ring
        rw [h1]
        exact Nat.add_le_add_left (by omega) _

private lemma thm_reduction_k12 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) :
    let n := Fintype.card V
    ∃ T12 : TreeOracle12 hG pos,
      T12.space ≤ 620 * (Nat.log 2 (2 * n) + 2) * n ∧
      (∀ (u v : V) (q : Point2),
        (T12.query1 u v q).1 = graphFrechetDist G pos (by omega) ![q] u v ∧
        (T12.query1 u v q).2 ≤
          200 * (Nat.log 2 (2 * n) + 2) ^ 2 * (Nat.log 2 (4 * n + 4) + 2)) ∧
      (∀ (u v : V) (a b : Point2),
        (T12.query2 u v a b).1 = graphFrechetDist G pos (by omega) ![a, b] u v ∧
        (T12.query2 u v a b).2 ≤
          1000 * (Nat.log 2 (2 * n) + 2) ^ 2 * (Nat.log 2 (4 * n + 4) + 2)) := by
  classical
  intro n
  obtain ⟨H⟩ := exists_heavyPathDecomp hG
  let fvdChoice := chooseFvd pos H
  refine ⟨⟨H, fun a ↦ (fvdChoice a).1⟩, sum_chooseFvd_space pos H, ?_, ?_⟩
  · -- `k = 1` query correctness and `O(log³ n)` worst-case step count.
    intro u v q
    dsimp only [TreeOracle12.query1]
    set segs := H.decompose u v
    let Ps : List (List Point2) := segs.map fun s ↦
      (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
        pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩)
    have hPs_ne : Ps ≠ [] := fun h ↦ H.decompose_nonempty u v (List.map_eq_nil_iff.mp h)
    have hPs_hne : ∀ L ∈ Ps, 0 < L.length := fun L hL ↦ by
      simp only [Ps, List.mem_map] at hL; obtain ⟨s, _, rfl⟩ := hL; simp
    have hlen_Ps : Ps.length = segs.length := by simp [Ps]
    constructor
    · rw [tree_list_eq_walkCurve hG pos H u v (by omega) ![q]]
      rw [tree_base_case_eq Ps hPs_ne hPs_hne q]
      apply le_antisymm
      · apply Finset.sup'_le; intro j _
        let s := segs[j]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 q).1,
          (tree_seg_subcurve_eq pos H s Nat.zero_lt_one ![q]).symm]
        let j' : Fin Ps.length := ⟨j.val, hlen_Ps.symm ▸ j.isLt⟩
        have hj' : Ps[j'.val]'j'.isLt = (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
            pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩) := by
          simp [Ps, j', s]
        have hle := Finset.le_sup' (f := fun idx : Fin Ps.length ↦
          discreteFrechet (listCurve Ps[idx]) ![q] (hPs_hne _ (List.getElem_mem _)) Nat.zero_lt_one)
          (Finset.mem_univ j')
        refine le_trans ?_ hle
        exact (discreteFrechet_eq_of_eq (by simp) (hPs_hne _ (List.getElem_mem _)) Nat.zero_lt_one
          _ _ ![q] (by rw [hj']) (fun i _ _ ↦ by
            rw [listCurve_apply]
            change ((List.finRange _).map _)[i]'_ = Ps[j'.val][i]'_
            simp only [hj'])).le
      · apply Finset.sup'_le; intro j' _
        let j : Fin segs.length := ⟨j'.val, hlen_Ps ▸ j'.isLt⟩
        let s := segs[j]
        have hj' : Ps[j'.val]'j'.isLt = (List.finRange (s.2.1.2 - s.2.1.1 + 1)).map fun i ↦
            pos (H.pathVerts s.1 ⟨s.2.1.1 + i.val, by have := s.2.2; omega⟩) := by
          simp [Ps, j, s]
        have hle := Finset.le_sup' (f := fun idx : Fin segs.length ↦
          ((fvdChoice segs[idx].1).1.queryMax segs[idx].2.1.1 segs[idx].2.1.2 q).1)
          (Finset.mem_univ j)
        refine le_trans ?_ hle
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 q).1,
          (tree_seg_subcurve_eq pos H s Nat.zero_lt_one ![q]).symm]
        exact (discreteFrechet_eq_of_eq (hPs_hne _ (List.getElem_mem _)) (by simp) Nat.zero_lt_one
          _ _ ![q] (by rw [hj']) (fun i _ _ ↦ by
            rw [listCurve_apply]
            change Ps[j'.val][i]'_ = ((List.finRange _).map _)[i]'_
            simp only [hj'])).le
    · set A := Nat.log 2 (2 * n) + 2
      set B := Nat.log 2 (4 * n + 4) + 2
      have hA : 2 ≤ A := by omega
      have hB : 2 ≤ B := by omega
      have hsum_le : (segs.map fun s ↦ ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 q).2).sum ≤
          segs.length * (60 * A * B) := by
        apply list_sum_le_of_forall_le; intro s _
        refine ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 q).2.trans ?_
        have h1 : Nat.log 2 (H.pathLen s.1) + 2 ≤ A := by
          have := Nat.log_mono_right (b := 2) (pathLen_le_two_card H s.1)
          dsimp [A, n]; omega
        have h2 : Nat.log 2 (2 * H.pathLen s.1 + 4) + 2 ≤ B := by
          have := pathLen_le_two_card H s.1
          have := Nat.log_mono_right (b := 2) (show 2 * H.pathLen s.1 + 4 ≤ 4 * n + 4 by omega)
          dsimp [B]; omega
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 60 h1) h2
      have hlen_le : segs.length ≤ 2 * A := decompose_len_le_two_A H u v
      have hmul : segs.length * (60 * A * B) ≤ 120 * (A ^ 2 * B) :=
        (Nat.mul_le_mul_right _ hlen_le).trans (by rw [show 2 * A * (60 * A * B) =
          120 * (A ^ 2 * B) by ring])
      have hAB : 2 * A ≤ 2 * (A ^ 2 * B) := by
        have h1 : 1 ≤ A * B := Nat.mul_pos (by omega) (by omega)
        have h2 : A ≤ A * (A * B) := Nat.le_mul_of_pos_right A h1
        have h3 : A * (A * B) = A ^ 2 * B := by ring
        omega
      have heq2 : 200 * A ^ 2 * B = 200 * (A ^ 2 * B) := by ring
      dsimp only [segs] at hsum_le hlen_le hmul
      rw [heq2]; omega
  · -- `k = 2` query correctness and `O(log³ n)` worst-case step count.
    intro u v a b
    dsimp only [TreeOracle12.query2]
    constructor
    · apply treeDP_segs_eq hG pos H u v (by omega) ![a, b]
      intro j l1 l2 hle
      let s := (H.decompose u v)[j]
      fin_cases l1 <;> fin_cases l2
      · simp only [Fin.zero_eta, Fin.val_zero]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b] ![a] 0 0 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b] ![a, b] 0 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp only [Fin.mk_one, Fin.val_one]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b] ![b] 1 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
    · set segs := H.decompose u v
      set A := Nat.log 2 (2 * n) + 2
      set B := Nat.log 2 (4 * n + 4) + 2
      have hA : 2 ≤ A := by omega
      have hB : 2 ≤ B := by omega
      have hsum_le : (segs.map fun s ↦
            ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 +
            ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 +
            ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2).sum ≤
          segs.length * (320 * A * B) := by
        apply list_sum_le_of_forall_le; intro s _
        have h1 : Nat.log 2 (H.pathLen s.1) + 2 ≤ A := by
          have := Nat.log_mono_right (b := 2) (pathLen_le_two_card H s.1)
          dsimp [A, n]; omega
        have h2 : Nat.log 2 (2 * H.pathLen s.1 + 4) + 2 ≤ B := by
          have := pathLen_le_two_card H s.1
          have := Nat.log_mono_right (b := 2) (show 2 * H.pathLen s.1 + 4 ≤ 4 * n + 4 by omega)
          dsimp [B]; omega
        have hmulAB := Nat.mul_le_mul h1 h2
        have ha : ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 ≤ 60 * (A * B) :=
          ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmulAB)
        have hb : ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 ≤ 60 * (A * B) :=
          ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmulAB)
        have hab : ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 ≤
            200 * (A * B) :=
          ((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmulAB)
        have h320 : 320 * A * B = 320 * (A * B) := by ring
        omega
      have hlen_le : segs.length ≤ 2 * A := decompose_len_le_two_A H u v
      have hmul : segs.length * (320 * A * B) ≤ 640 * (A ^ 2 * B) :=
        (Nat.mul_le_mul_right _ hlen_le).trans
          (by rw [show 2 * A * (320 * A * B) = 640 * (A ^ 2 * B) by ring])
      have hAB : 8 * (2 * A) ≤ 16 * (A ^ 2 * B) := by
        have h1 : 1 ≤ A * B := Nat.mul_pos (by omega) (by omega)
        have h2 : A ≤ A * (A * B) := Nat.le_mul_of_pos_right A h1
        have h3 : A * (A * B) = A ^ 2 * B := by ring
        omega
      have heq2 : 1000 * A ^ 2 * B = 1000 * (A ^ 2 * B) := by ring
      rw [heq2]; omega

private lemma thm_reduction_k3 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) :
    let n := Fintype.card V
    ∃ T3 : TreeOracle3 hG pos,
      T3.space ≤ 2200 * (Nat.log 2 (2 * n) + 2) * n ∧
      (∀ (u v : V) (a b c : Point2),
        (T3.query3 u v a b c).1 = graphFrechetDist G pos (by omega) ![a, b, c] u v ∧
        (T3.query3 u v a b c).2 ≤
          4000 * (Nat.log 2 (2 * n) + 2) ^ 3 * (Nat.log 2 (6 * n + 4) + 2)) := by
  classical
  intro n
  obtain ⟨H⟩ := exists_heavyPathDecomp hG
  let fvdChoice := chooseFvd pos H
  let ora3Choice := chooseOra3 pos H
  refine ⟨⟨H, fun a ↦ (fvdChoice a).1, fun a ↦ (ora3Choice a).1⟩, ?_, ?_⟩
  · dsimp only [TreeOracle3.space]
    rw [Finset.sum_add_distrib]
    have h1 := sum_chooseFvd_space pos H
    have h2 := sum_chooseOra3_space pos H
    have heq : 620 * (Nat.log 2 (2 * n) + 2) * n + 1550 * (Nat.log 2 (2 * n) + 2) * n =
        2170 * ((Nat.log 2 (2 * n) + 2) * n) := by ring
    have heq2 : 2200 * (Nat.log 2 (2 * n) + 2) * n =
        2200 * ((Nat.log 2 (2 * n) + 2) * n) := by ring
    dsimp only [fvdChoice, ora3Choice, n] at heq heq2 ⊢; omega
  · intro u v a b c
    dsimp only [TreeOracle3.query3]
    constructor
    · apply treeDP_segs_eq hG pos H u v (by omega) ![a, b, c]
      intro j l1 l2 hle
      let s := (H.decompose u v)[j]
      fin_cases l1 <;> fin_cases l2
      · simp only [Fin.zero_eta, Fin.val_zero]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c] ![a] 0 0 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c] ![a, b] 0 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.val_zero, Fin.val_two]
        rw [((ora3Choice s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c] ![a, b, c] 0 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp only [Fin.mk_one, Fin.val_one]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c] ![b] 1 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.val_one, Fin.val_two]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c] ![b, c] 1 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp at hle
      · simp only [Fin.reduceFinMk, Fin.val_two]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c] ![c] 2 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
    · set segs := H.decompose u v
      set A := Nat.log 2 (2 * n) + 2
      set C := Nat.log 2 (6 * n + 4) + 2
      have hA : 2 ≤ A := by omega
      have hC : 2 ≤ C := by omega
      have hA_le_A2 : A * C ≤ A ^ 2 * C :=
        Nat.mul_le_mul_right C (by nlinarith)
      have hsum_le : (segs.map fun s ↦
            ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 +
            ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 +
            ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 c).2 +
            ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 +
            ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 +
            ((ora3Choice s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2).sum ≤
          segs.length * (1580 * (A ^ 2 * C)) := by
        apply list_sum_le_of_forall_le; intro s _
        have h1 : Nat.log 2 (H.pathLen s.1) + 2 ≤ A := by
          have := Nat.log_mono_right (b := 2) (pathLen_le_two_card H s.1)
          dsimp [A, n]; omega
        have h2 : Nat.log 2 (2 * H.pathLen s.1 + 4) + 2 ≤ C := by
          have := pathLen_le_two_card H s.1
          have := Nat.log_mono_right (b := 2) (show 2 * H.pathLen s.1 + 4 ≤ 6 * n + 4 by omega)
          dsimp [C]; omega
        have h3 : Nat.log 2 (3 * H.pathLen s.1 + 4) + 2 ≤ C := by
          have := pathLen_le_two_card H s.1
          have := Nat.log_mono_right (b := 2) (show 3 * H.pathLen s.1 + 4 ≤ 6 * n + 4 by omega)
          dsimp [C]; omega
        have hsq : (Nat.log 2 (H.pathLen s.1) + 2) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left h1 2
        have hmul1 : (Nat.log 2 (H.pathLen s.1) + 2) * (Nat.log 2 (2 * H.pathLen s.1 + 4) + 2) ≤
            A ^ 2 * C := (Nat.mul_le_mul h1 h2).trans hA_le_A2
        have ha : ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 ≤ 60 * (A ^ 2 * C) :=
          ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
        have hb : ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 ≤ 60 * (A ^ 2 * C) :=
          ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
        have hc : ((fvdChoice s.1).1.queryMax s.2.1.1 s.2.1.2 c).2 ≤ 60 * (A ^ 2 * C) :=
          ((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
        have hab : ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 ≤
            200 * (A ^ 2 * C) :=
          ((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmul1)
        have hbc : ((fvdChoice s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 ≤
            200 * (A ^ 2 * C) :=
          ((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmul1)
        have habc : ((ora3Choice s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2 ≤
            1000 * (A ^ 2 * C) :=
          ((ora3Choice s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2.trans (by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hsq h3))
        omega
      have hlen_le : segs.length ≤ 2 * A := decompose_len_le_two_A H u v
      have hmul : segs.length * (1580 * (A ^ 2 * C)) ≤ 3160 * (A ^ 3 * C) :=
        (Nat.mul_le_mul_right _ hlen_le).trans
          (by rw [show 2 * A * (1580 * (A ^ 2 * C)) = 3160 * (A ^ 3 * C) by ring])
      have hAC : 18 * (2 * A) ≤ 36 * (A ^ 3 * C) := by
        have h1 : 1 ≤ A ^ 2 * C := Nat.mul_pos (by positivity) (by omega)
        have h2 : A ≤ A * (A ^ 2 * C) := Nat.le_mul_of_pos_right A h1
        have h3 : A * (A ^ 2 * C) = A ^ 3 * C := by ring
        omega
      have heq2 : 4000 * A ^ 3 * C = 4000 * (A ^ 3 * C) := by ring
      rw [heq2]; omega

private lemma sqrt_log5_le_of_le_two_n {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hle : m ≤ 2 * n) :
    Real.sqrt (m : ℝ) * (Real.log ((m : ℝ) + 2)) ^ 5 ≤
      26 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 5 := by
  set L := Real.log ((n : ℝ) + 2)
  have hL1 : (1 : ℝ) ≤ L := real_log_ge_one_tree hn
  have hsq : Real.sqrt (m : ℝ) ≤ (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
    have h1 : (m : ℝ) ≤ (9 / 4 : ℝ) * (n : ℝ) := by
      have : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hle
      linarith
    calc Real.sqrt (m : ℝ) ≤ Real.sqrt ((9 / 4 : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (9 / 4 : ℝ) * Real.sqrt (n : ℝ) := Real.sqrt_mul (by norm_num) _
      _ = (3 / 2 : ℝ) * Real.sqrt (n : ℝ) := by
          rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog_tight : Real.log ((m : ℝ) + 2) ≤ (7 / 4 : ℝ) * L := by
    have h1 : (m : ℝ) + 2 ≤ 2 * ((n : ℝ) + 2) := by
      have : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hle
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity)] at h2
    have hlog2 : Real.log 2 ≤ 3 / 4 := by linarith [Real.log_two_lt_d9]
    linarith only [h2, hlog2, hL1]
  have hnn : 0 ≤ Real.log ((m : ℝ) + 2) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog5 : (Real.log ((m : ℝ) + 2)) ^ 5 ≤ 17 * L ^ 5 := by
    have hpow := pow_le_pow_left₀ hnn hlog_tight 5
    have h17 : ((7 / 4 : ℝ) * L) ^ 5 ≤ 17 * L ^ 5 := by
      rw [mul_pow]; nlinarith [pow_nonneg (by linarith only [hL1] : (0 : ℝ) ≤ L) 5]
    exact hpow.trans h17
  have h1 := mul_le_mul hsq hlog5 (pow_nonneg hnn 5) (by positivity)
  have h2 : ((3 / 2 : ℝ) * Real.sqrt (n : ℝ)) * (17 * L ^ 5) ≤
      26 * Real.sqrt (n : ℝ) * L ^ 5 := by
    nlinarith [show (0 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 5 by positivity]
  exact h1.trans h2

private noncomputable def detCost4 {V : Type*} [Fintype V] {G : SimpleGraph V} {hG : G.IsTree}
    (pos : V → Point2) (H : HeavyPathDecomp hG) (a b c d : Point2)
    (s : Σ idx : Fin H.numPaths, { qlr : ℕ × ℕ // qlr.1 ≤ qlr.2 ∧ qlr.2 < H.pathLen idx }) : ℕ :=
  ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 +
  ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 +
  ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 c).2 +
  ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 d).2 +
  ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 +
  ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 +
  ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 c d).2 +
  ((chooseOra3 pos H s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2 +
  ((chooseOra3 pos H s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).2

private lemma detCost4_le {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) (H : HeavyPathDecomp hG) (a b c d : Point2)
    (s : Σ idx : Fin H.numPaths, { qlr : ℕ × ℕ // qlr.1 ≤ qlr.2 ∧ qlr.2 < H.pathLen idx }) :
    (detCost4 pos H a b c d s : ℝ) ≤ 1100000 * (Real.log ((Fintype.card V : ℝ) + 2)) ^ 3 := by
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr (SimpleGraph.isTree_iff_existsUnique_path.mp hG).1
  set L := Real.log ((n : ℝ) + 2)
  have hL1 : (1 : ℝ) ≤ L := real_log_ge_one_tree hn
  have hA_real : ((Nat.log 2 (2 * n) + 2 : ℕ) : ℝ) ≤ 6 * L := by
    push_cast
    have h1 := nat_log_le_real_log_tree (2 * n)
    have h2 := real_log_2n_le hn
    push_cast at h1; linarith
  have hC_real : ((Nat.log 2 (6 * n + 4) + 2 : ℕ) : ℝ) ≤ 10 * L := by
    push_cast
    have h1 := nat_log_le_real_log_tree (6 * n + 4)
    have h2 := real_log_6n_le hn
    push_cast at h1
    rw [show 6 * (n : ℝ) + 4 + 2 = 6 * (n : ℝ) + 6 by ring] at h1
    linarith
  set A := Nat.log 2 (2 * n) + 2
  set C := Nat.log 2 (6 * n + 4) + 2
  have h1 : Nat.log 2 (H.pathLen s.1) + 2 ≤ A := by
    have := Nat.log_mono_right (b := 2) (pathLen_le_two_card H s.1)
    dsimp [A, n]; omega
  have h2 : Nat.log 2 (2 * H.pathLen s.1 + 4) + 2 ≤ C := by
    have := pathLen_le_two_card H s.1
    have := Nat.log_mono_right (b := 2) (show 2 * H.pathLen s.1 + 4 ≤ 6 * n + 4 by omega)
    dsimp [C]; omega
  have h3 : Nat.log 2 (3 * H.pathLen s.1 + 4) + 2 ≤ C := by
    have := pathLen_le_two_card H s.1
    have := Nat.log_mono_right (b := 2) (show 3 * H.pathLen s.1 + 4 ≤ 6 * n + 4 by omega)
    dsimp [C]; omega
  have hsq : (Nat.log 2 (H.pathLen s.1) + 2) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left h1 2
  have hA2 : A ≤ A ^ 2 := by nlinarith [show 2 ≤ A by omega]
  have hmul1 : (Nat.log 2 (H.pathLen s.1) + 2) * (Nat.log 2 (2 * H.pathLen s.1 + 4) + 2) ≤
      A ^ 2 * C := (Nat.mul_le_mul h1 h2).trans (Nat.mul_le_mul_right C hA2)
  have hdet_nat : detCost4 pos H a b c d s ≤ 2840 * (A ^ 2 * C) := by
    have ha : ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 a).2 ≤ 60 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
    have hb : ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 b).2 ≤ 60 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
    have hc : ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 c).2 ≤ 60 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
    have hd : ((chooseFvd pos H s.1).1.queryMax s.2.1.1 s.2.1.2 d).2 ≤ 60 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 d).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 60 hmul1)
    have hab : ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 a b).2 ≤
        200 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmul1)
    have hbc : ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 b c).2 ≤
        200 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmul1)
    have hcd : ((chooseFvd pos H s.1).1.queryFrechet2 s.2.1.1 s.2.1.2 s.2.2.2 c d).2 ≤
        200 * (A ^ 2 * C) :=
      ((chooseFvd pos H s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c d).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 200 hmul1)
    have habc : ((chooseOra3 pos H s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2 ≤
        1000 * (A ^ 2 * C) :=
      ((chooseOra3 pos H s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hsq h3))
    have hbcd : ((chooseOra3 pos H s.1).1.queryFrechet3 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).2 ≤
        1000 * (A ^ 2 * C) :=
      ((chooseOra3 pos H s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).2.trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hsq h3))
    dsimp only [detCost4]; omega
  have hcast : (detCost4 pos H a b c d s : ℝ) ≤ 2840 * ((A : ℝ) ^ 2 * (C : ℝ)) := by
    exact_mod_cast hdet_nat
  have hA2_r : (A : ℝ) ^ 2 ≤ (6 * L) ^ 2 := by
    have : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
    nlinarith only [hA_real, this, hL1]
  have hmul_r : (A : ℝ) ^ 2 * (C : ℝ) ≤ (6 * L) ^ 2 * (10 * L) :=
    mul_le_mul hA2_r hC_real (by positivity) (by positivity)
  have h360 : 2840 * ((6 * L) ^ 2 * (10 * L)) = 1022400 * L ^ 3 := by ring
  have hL3 : (0 : ℝ) ≤ L ^ 3 := by positivity
  linarith only [hcast, hmul_r, h360, hL3]

private lemma thm_reduction_k4_expected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.IsTree) (pos : V → Point2) (H : HeavyPathDecomp hG) (u v : V) (a b c d : Point2) :
    let n := Fintype.card V
    let T4 : TreeOracle4 hG pos :=
      ⟨H, fun i ↦ (chooseFvd pos H i).1, fun i ↦ (chooseOra3 pos H i).1,
        fun i ↦ (chooseOra4 pos H i).1⟩
    (∑ σ : TreeSample4 H, ((T4.query4 u v a b c d σ).2 : ℝ)) /
        ((Fintype.card (TreeSample4 H) : ℕ) : ℝ) ≤
      50000000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 6 + 200000000 := by
  intro n T4
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr (SimpleGraph.isTree_iff_existsUnique_path.mp hG).1
  let ora4Choice := chooseOra4 pos H
  set segs := H.decompose u v
  have hcard_each_pos : ∀ idx : Fin H.numPaths,
      0 < Fintype.card (Fin (Nat.sqrt (H.pathLen idx) + 1) → Fin (4 * H.pathLen idx)) := by
    intro idx; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos (by have := H.pathLen_pos idx; omega) _
  have hcard_pos : 0 < Fintype.card (TreeSample4 H) := by
    rw [Fintype.card_pi]; exact Finset.prod_pos fun idx _ ↦ hcard_each_pos idx
  set L := Real.log ((n : ℝ) + 2)
  have hL1 : (1 : ℝ) ≤ L := real_log_ge_one_tree hn
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  let g : Fin segs.length → TreeSample4 H → ℝ := fun j σ ↦
    (detCost4 pos H a b c d segs[j] : ℝ) +
      (((ora4Choice segs[j].1).1.queryFrechet4 segs[j].2.1.1 segs[j].2.1.2
        segs[j].2.2.1 segs[j].2.2.2 a b c d (σ segs[j].1)).2 : ℝ)
  have hcost_eq : ∀ σ : TreeSample4 H,
      ((T4.query4 u v a b c d σ).2 : ℝ) =
      (∑ j : Fin segs.length, g j σ) + 32 * (segs.length : ℝ) := by
    intro σ
    rw [TreeOracle4.query4_snd]
    dsimp only [T4]
    rw [Nat.cast_add, list_sum_map_eq_fin_sum, Nat.cast_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro j _
      dsimp only [g, detCost4, ora4Choice, segs]
      rw [Nat.cast_add]
    · push_cast; rfl
  rw [Finset.sum_congr rfl (fun σ _ ↦ hcost_eq σ), avg_sum_fin_add hcard_pos g]
  have hL_le : L ^ 3 ≤ Real.sqrt (n : ℝ) * L ^ 5 := by
    have h2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL1
    have h1 : L ^ 3 ≤ L ^ 5 := by
      nlinarith only [h2, pow_nonneg (by linarith only [hL1] : (0 : ℝ) ≤ L) 3,
        show L ^ 5 = L ^ 3 * L ^ 2 by ring]
    nlinarith only [h1, hsq_ge1, pow_nonneg (by linarith only [hL1] : (0 : ℝ) ≤ L) 5]
  have hL1_le : L ≤ Real.sqrt (n : ℝ) * L ^ 6 := by
    have h1 : (1 : ℝ) ≤ L ^ 5 := one_le_pow₀ hL1
    have h2 : L ≤ L ^ 6 := by
      nlinarith only [h1, hL1, show L ^ 6 = L * L ^ 5 by ring]
    nlinarith only [h2, hsq_ge1, hL1]
  have hsegs_tight : (segs.length : ℝ) ≤ 6 * L := by
    have h1 : (segs.length : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) + 2 := by
      exact_mod_cast H.decompose_length_le u v
    have h2 := nat_log_le_real_log_tree n
    linarith only [h1, h2, hL1]
  have hseg_exp_tight : ∀ j : Fin segs.length,
      (∑ σ : TreeSample4 H, g j σ) / ((Fintype.card (TreeSample4 H) : ℕ) : ℝ) ≤
      1100000 * L ^ 3 + 7800000000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000 := by
    intro j
    dsimp only [g]
    rw [avg_const_add hcard_pos]
    rw [avg_pi_coord hcard_each_pos segs[j].1 fun τ ↦
      (((ora4Choice segs[j].1).1.queryFrechet4 segs[j].2.1.1 segs[j].2.1.2
        segs[j].2.2.1 segs[j].2.2.2 a b c d τ).2 : ℝ)]
    have h4b := ((ora4Choice segs[j].1).2.2 segs[j].2.1.1 segs[j].2.1.2
      segs[j].2.2.1 segs[j].2.2.2 a b c d).2
    have hprod' : Real.sqrt (H.pathLen segs[j].1 : ℝ) *
        (Real.log ((H.pathLen segs[j].1 : ℝ) + 2)) ^ 5 ≤
        26 * Real.sqrt (n : ℝ) * L ^ 5 :=
      sqrt_log5_le_of_le_two_n (H.pathLen_pos segs[j].1) hn (pathLen_le_two_card H segs[j].1)
    have hdet_j : (detCost4 pos H a b c d segs[j] : ℝ) ≤ 1100000 * L ^ 3 :=
      detCost4_le hG pos H a b c d segs[j]
    have hpos5 : (0 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 5 := by positivity
    have h300 : 300000000 * Real.sqrt (H.pathLen segs[j].1 : ℝ) *
        (Real.log ((H.pathLen segs[j].1 : ℝ) + 2)) ^ 5 ≤
        7800000000 * Real.sqrt (n : ℝ) * L ^ 5 := by
      nlinarith only [hprod', hpos5]
    linarith only [h4b, h300, hdet_j]
  have hsum_tight : (∑ j : Fin segs.length,
        (∑ σ : TreeSample4 H, g j σ) / ((Fintype.card (TreeSample4 H) : ℕ) : ℝ)) ≤
      (segs.length : ℝ) *
        (1100000 * L ^ 3 + 7800000000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000) := by
    calc _ ≤ ∑ _ : Fin segs.length,
          (1100000 * L ^ 3 + 7800000000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000) :=
          Finset.sum_le_sum fun j _ ↦ hseg_exp_tight j
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul_tight : (segs.length : ℝ) *
        (1100000 * L ^ 3 + 7800000000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000) ≤
      (6 * L) * (7801100000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000) := by
    apply mul_le_mul hsegs_tight (by linarith only [hL_le]) (by positivity) (by positivity)
  have hexp_tight : (6 * L) * (7801100000 * Real.sqrt (n : ℝ) * L ^ 5 + 3000000) =
      46806600000 * Real.sqrt (n : ℝ) * L ^ 6 + 18000000 * L := by ring
  have hpos6 : (0 : ℝ) ≤ Real.sqrt (n : ℝ) * L ^ 6 := by positivity
  linarith only [hsum_tight, hmul_tight, hexp_tight, hsegs_tight, hL1_le, hpos6]

private lemma thm_reduction_k4 {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) :
    let n := Fintype.card V
    ∃ T4 : TreeOracle4 hG pos,
      T4.space ≤ 13000 * (Nat.log 2 (2 * n) + 2) ^ 2 * n + 8000 * n ∧
      (∀ (u v : V) (a b c d : Point2),
        (∀ σ : TreeSample4 T4.decomp,
          (T4.query4 u v a b c d σ).1 = graphFrechetDist G pos (by omega) ![a, b, c, d] u v) ∧
        (∑ σ : TreeSample4 T4.decomp, ((T4.query4 u v a b c d σ).2 : ℝ)) /
            ((Fintype.card (TreeSample4 T4.decomp) : ℕ) : ℝ) ≤
          50000000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 6 + 200000000) := by
  intro n
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr (SimpleGraph.isTree_iff_existsUnique_path.mp hG).1
  obtain ⟨H⟩ := exists_heavyPathDecomp hG
  let fvdChoice := chooseFvd pos H
  let ora3Choice := chooseOra3 pos H
  let ora4Choice := chooseOra4 pos H
  refine ⟨⟨H, fun a ↦ (fvdChoice a).1, fun a ↦ (ora3Choice a).1, fun a ↦ (ora4Choice a).1⟩, ?_, ?_⟩
  · dsimp only [TreeOracle4.space]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsp1 := sum_chooseFvd_space pos H
    have hsp3 := sum_chooseOra3_space pos H
    have hsp4 := sum_chooseOra4_space pos H
    have hA : 2 ≤ Nat.log 2 (2 * n) + 2 := by omega
    have h1 : (Nat.log 2 (2 * n) + 2) * n ≤ (Nat.log 2 (2 * n) + 2) ^ 2 * n :=
      Nat.mul_le_mul_right n (by nlinarith)
    have h620 : 620 * (Nat.log 2 (2 * n) + 2) * n ≤ 620 * ((Nat.log 2 (2 * n) + 2) ^ 2 * n) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 620 h1
    have h1550 : 1550 * (Nat.log 2 (2 * n) + 2) * n ≤
        1550 * ((Nat.log 2 (2 * n) + 2) ^ 2 * n) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1550 h1
    have h10800 : 10800 * (Nat.log 2 (2 * n) + 2) ^ 2 * n =
        10800 * ((Nat.log 2 (2 * n) + 2) ^ 2 * n) := by ring
    have h13000 : 13000 * (Nat.log 2 (2 * n) + 2) ^ 2 * n =
        13000 * ((Nat.log 2 (2 * n) + 2) ^ 2 * n) := by ring
    dsimp only [fvdChoice, ora3Choice, ora4Choice, n] at h620 h1550 h10800 h13000 ⊢
    omega
  · intro u v a b c d
    constructor
    · intro σ
      dsimp only [TreeOracle4.query4]
      apply treeDP_segs_eq hG pos H u v (by omega) ![a, b, c, d]
      intro j l1 l2 hle
      let s := (H.decompose u v)[j]
      fin_cases l1 <;> fin_cases l2
      · simp only [Fin.zero_eta, Fin.val_zero]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c, d] ![a] 0 0 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![a, b] 0 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.val_zero, Fin.val_two]
        rw [((ora3Choice s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![a, b, c] 0 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.val_zero]
        rw [((ora4Choice s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 a b c d).1 (σ s.1)]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![a, b, c, d] 0 3
          hle (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp only [Fin.mk_one, Fin.val_one]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c, d] ![b] 1 1 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.val_one, Fin.val_two]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![b, c] 1 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.val_one]
        rw [((ora3Choice s.1).2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 b c d).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![b, c, d] 1 3 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp at hle
      · simp only [Fin.reduceFinMk, Fin.val_two]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c, d] ![c] 2 2 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
      · simp only [Fin.reduceFinMk, Fin.val_two]
        rw [((fvdChoice s.1).2.2.2 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 c d).1]
        exact discreteFrechet_subcurve_eq (by omega) (by omega) _ ![a, b, c, d] ![c, d] 2 3 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i <;> rfl)
      · simp at hle
      · simp at hle
      · simp at hle
      · simp only [Fin.reduceFinMk]
        rw [((fvdChoice s.1).2.2.1 s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 d).1]
        exact discreteFrechet_subcurve_eq (by omega) Nat.zero_lt_one _ ![a, b, c, d] ![d] 3 3 hle
          (by omega) rfl (fun i h1 _ ↦ by interval_cases i; rfl)
    · exact thm_reduction_k4_expected hG pos H u v a b c d

/-- **Theorem `thm:reduction`** (Section 2.2, line 476): For any planar geometric tree `(G, pos)` on
`n = Fintype.card V` vertices (`G.IsTree`):
1. `k = 1, 2` (`TreeOracle12`): `O(n log n)` space, exact `O(log³ n)` worst-case query for both
   `k = 1` and `k = 2`.
2. `k = 3` (`TreeOracle3`): `O(n log n)` space, exact `O(log⁴ n)` worst-case query.
3. `k = 4` (`TreeOracle4`): `O*(n)` space (`≤ O(n log² n)`), exact deterministic query for EVERY
   random sample `σ` with `O*(√n)` expected comparisons (`≤ C * √n * log⁶(n + 2) + C'`). -/
theorem thm_reduction {V : Type*} [Fintype V] {G : SimpleGraph V} (hG : G.IsTree)
    (pos : V → Point2) :
    let n := Fintype.card V
    (∃ T12 : TreeOracle12 hG pos,
      T12.space ≤ 620 * (Nat.log 2 (2 * n) + 2) * n ∧
      (∀ (u v : V) (q : Point2),
        (T12.query1 u v q).1 = graphFrechetDist G pos (by omega) ![q] u v ∧
        (T12.query1 u v q).2 ≤
          200 * (Nat.log 2 (2 * n) + 2) ^ 2 * (Nat.log 2 (4 * n + 4) + 2)) ∧
      (∀ (u v : V) (a b : Point2),
        (T12.query2 u v a b).1 = graphFrechetDist G pos (by omega) ![a, b] u v ∧
        (T12.query2 u v a b).2 ≤
          1000 * (Nat.log 2 (2 * n) + 2) ^ 2 * (Nat.log 2 (4 * n + 4) + 2))) ∧
    (∃ T3 : TreeOracle3 hG pos,
      T3.space ≤ 2200 * (Nat.log 2 (2 * n) + 2) * n ∧
      (∀ (u v : V) (a b c : Point2),
        (T3.query3 u v a b c).1 = graphFrechetDist G pos (by omega) ![a, b, c] u v ∧
        (T3.query3 u v a b c).2 ≤
          4000 * (Nat.log 2 (2 * n) + 2) ^ 3 * (Nat.log 2 (6 * n + 4) + 2))) ∧
    (∃ T4 : TreeOracle4 hG pos,
      T4.space ≤ 13000 * (Nat.log 2 (2 * n) + 2) ^ 2 * n + 8000 * n ∧
      (∀ (u v : V) (a b c d : Point2),
        (∀ σ : TreeSample4 T4.decomp,
          (T4.query4 u v a b c d σ).1 = graphFrechetDist G pos (by omega) ![a, b, c, d] u v) ∧
        (∑ σ : TreeSample4 T4.decomp, ((T4.query4 u v a b c d σ).2 : ℝ)) /
            ((Fintype.card (TreeSample4 T4.decomp) : ℕ) : ℝ) ≤
          50000000000 * Real.sqrt (n : ℝ) * (Real.log ((n : ℝ) + 2)) ^ 6 + 200000000)) :=
  ⟨thm_reduction_k12 hG pos, thm_reduction_k3 hG pos, thm_reduction_k4 hG pos⟩

/-! ### Section 4: Non-Degenerate Joint-Hypothesis Non-Vacuity Witness (`SimpleGraph.IsTree`) -/

/-- Unconditional non-degenerate intended-domain witness: a 5-vertex non-path geometric tree on
`Fin 5` (edges `0-1, 1-2, 1-3, 3-4`, so vertex `1` has degree `3`) with 5 distinct planar points,
showing `thm_reduction` applies non-vacuously beyond trivial paths. -/
theorem exists_nondegenerate_geometric_tree :
    ∃ (G : SimpleGraph (Fin 5)) (pos : Fin 5 → Point2),
      G.IsTree ∧ Function.Injective pos ∧ G.Adj 1 0 ∧ G.Adj 1 2 ∧ G.Adj 1 3 := by
  let adj : Fin 5 → Fin 5 → Prop := fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
  let G : SimpleGraph (Fin 5) :=
    { Adj := adj
      symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [adj]⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp_all [adj]⟩ }
  let _inst : DecidableRel G.Adj := fun u v ↦ by
    dsimp only [G, adj]; infer_instance
  let pos : Fin 5 → Point2 := ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(1 : ℝ), 0],
    WithLp.toLp 2 ![(1 : ℝ), 1], WithLp.toLp 2 ![(2 : ℝ), 0], WithLp.toLp 2 ![(3 : ℝ), 0]]
  have hreach1 : ∀ u : Fin 5, G.Reachable u 1 := fun u ↦ by
    fin_cases u
    · exact SimpleGraph.Adj.reachable (show G.Adj 0 1 by decide)
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (show G.Adj 2 1 by decide)
    · exact SimpleGraph.Adj.reachable (show G.Adj 3 1 by decide)
    · exact (SimpleGraph.Adj.reachable (show G.Adj 4 3 by decide)).trans
        (SimpleGraph.Adj.reachable (show G.Adj 3 1 by decide))
  have hconn : G.Connected := ⟨fun u v ↦ (hreach1 u).trans (hreach1 v).symm⟩
  have hedge_card : Nat.card G.edgeSet = 4 := by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card G.edgeSet]
    decide
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨hconn, by rw [hedge_card, Nat.card_eq_fintype_card, Fintype.card_fin]⟩
  have hinj : Function.Injective pos := by
    intro u v h
    fin_cases u <;> fin_cases v <;> first
    | rfl
    | (exfalso; have h0 := congrArg (fun p : Point2 ↦ p 0) h;
       have h1 := congrArg (fun p : Point2 ↦ p 1) h;
       simp [pos] at h0 h1)
  exact ⟨G, pos, htree, hinj, by decide, by decide, by decide⟩

end Papers.arxiv_2404_04065
