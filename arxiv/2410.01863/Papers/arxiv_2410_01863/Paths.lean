module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Abbes, "Convergence of distributions
   on paths", arXiv:2410.01863, https://arxiv.org/abs/2410.01863, DOI:
   https://doi.org/10.1007/978-3-031-43587-4_1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01863.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Finite and Infinite Paths, Path Spaces, and Path Distributions

Defines finite paths `FinPath`, infinite paths `InfPathFrom`, the compact path space `PathSpace`,
cylinder sets (`UpCylinder`, `upInfCylinder`, `upFinCylinder`), path weight sums `Z_{x,y}(k)` and
`Z_x(k)` with the matrix-power identity `Z_{x,y}(k) = (F^k)_{x,y}`, cocycle measures, and the
Boltzmann and uniform probability measures on paths.

## Main declarations

* `FinPath`, `FinPath.initial`, `FinPath.final`, `FinPath.pathWeight`, `FinPath.single`,
  `FinPath.ofEdge`, `FinPath.append`, `FinPath.IsPrefix`.
* `FinPathFrom`, `FinPathBetween`, `FinPathFromLen`, `FinPathBetweenLen`,
  `finPathBetweenLenEquiv`, `finPathFromLenEquiv`.
* `pathWeightSumBetween`, `pathWeightSumFrom`, `pathWeightSumBetween_eq_pow_adjMatrix`,
  `pathWeightSumFrom_eq_sum_between`, `pathWeightSumFrom_eq_sum_pow`.
* `InfPathFrom`, `PathSpace`, `ofFinPath`, `ofInfPath`, `UpCylinder`, `upInfCylinder`,
  `upFinCylinder`.
* `WeightedDigraph.IsCocycleMeasure`, `WeightedDigraph.IsCompleteCocycleMeasure`,
  `WeightedDigraph.boltzmannGenFun`, `WeightedDigraph.boltzmannMeasure`,
  `WeightedDigraph.uniformMeasure`.

## Source correspondence

Corresponds to `2024-FCT-arxiv.tex` (`arXiv:2410.01863`),
Section `\label{sec:preliminaries}`: `\label{def:3}`, equation `\label{eq:10}`.
-/

public section

open Filter Matrix MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2410_01863

/-! ### 1. Finite paths, concatenation, and prefixes -/

section Paths

variable {V : Type*}

/-- A finite path `u = (x₀, …, x_k)` in a weighted digraph `W`. -/
@[ext]
structure FinPath (W : WeightedDigraph V) where
  /-- Length `ℓ(u) = k` (number of edges). -/
  length : ℕ
  /-- Vertex sequence `(x₀, …, x_k)`. -/
  vertex : Fin (length + 1) → V
  /-- Every consecutive pair is an edge of `W`. -/
  isEdge : ∀ i : Fin length, W.Edge (vertex i.castSucc) (vertex i.succ)

namespace FinPath

variable {W : WeightedDigraph V}

/-- Initial vertex `ι(u) = x₀` of a finite path `u`. -/
def initial (u : FinPath W) : V :=
  u.vertex 0

/-- Final vertex `κ(u) = x_k` of a finite path `u`. -/
def final (u : FinPath W) : V :=
  u.vertex (Fin.last u.length)

/-- Multiplicative weight `w(u) = ∏_{i < k} w(x_i, x_{i+1})` of a finite path `u`. -/
def pathWeight (u : FinPath W) : ℝ :=
  ∏ i : Fin u.length, W.weight (u.vertex i.castSucc) (u.vertex i.succ)

theorem initial_def (u : FinPath W) : u.initial = u.vertex 0 := by rfl
theorem final_def (u : FinPath W) : u.final = u.vertex (Fin.last u.length) := by rfl

theorem pathWeight_def (u : FinPath W) :
    u.pathWeight = ∏ i : Fin u.length, W.weight (u.vertex i.castSucc) (u.vertex i.succ) := by rfl

theorem pathWeight_pos (u : FinPath W) : 0 < u.pathWeight :=
  Finset.prod_pos fun i _ ↦ (W.edge_iff _ _).mp (u.isEdge i)

theorem pathWeight_nonneg (u : FinPath W) : 0 ≤ u.pathWeight :=
  u.pathWeight_pos.le

theorem hasAccess_initial_final (u : FinPath W) : W.HasAccess u.initial u.final := by
  have h : ∀ j : Fin (u.length + 1), W.HasAccess u.initial (u.vertex j) := by
    intro ⟨j, hj⟩
    induction j with
    | zero => exact W.hasAccess_refl _
    | succ k ih =>
      have hk : k < u.length := Nat.lt_of_succ_lt_succ hj
      exact (ih (Nat.lt_trans hk (Nat.lt_succ_self _))).trans
        (W.hasAccess_of_edge (u.isEdge ⟨k, hk⟩))
  exact h (Fin.last u.length)

/-- Trivial length-0 path `(x)` at a vertex `x`. -/
def single (W : WeightedDigraph V) (x : V) : FinPath W where
  length := 0
  vertex := fun _ ↦ x
  isEdge := fun i ↦ Fin.elim0 i

@[simp]
theorem single_length (W : WeightedDigraph V) (x : V) : (single W x).length = 0 := by rfl

@[simp]
theorem single_initial (W : WeightedDigraph V) (x : V) : (single W x).initial = x := by rfl

@[simp]
theorem single_final (W : WeightedDigraph V) (x : V) : (single W x).final = x := by rfl

@[simp]
theorem single_pathWeight (W : WeightedDigraph V) (x : V) : (single W x).pathWeight = 1 := by
  simp [pathWeight]

/-- Length-1 edge path `(x, y)` for an edge `W.Edge x y`. -/
def ofEdge {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) : FinPath W where
  length := 1
  vertex := fun i ↦ if i.1 = 0 then x else y
  isEdge := fun i ↦ by
    fin_cases i
    simpa using h

@[simp]
theorem ofEdge_length {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) :
    (ofEdge h).length = 1 := by rfl

@[simp]
theorem ofEdge_initial {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) :
    (ofEdge h).initial = x := by rfl

@[simp]
theorem ofEdge_final {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) :
    (ofEdge h).final = y := by rfl

@[simp]
theorem ofEdge_pathWeight {W : WeightedDigraph V} {x y : V} (h : W.Edge x y) :
    (ofEdge h).pathWeight = W.weight x y := by
  rw [pathWeight_def]
  change (∏ i : Fin 1, W.weight ((ofEdge h).vertex i.castSucc) ((ofEdge h).vertex i.succ)) =
    W.weight x y
  rw [Fin.prod_univ_one]
  rfl

/-- Concatenation `u · v` of two finite paths with `κ(u) = ι(v)`. -/
def append (u v : FinPath W) (h : u.final = v.initial) : FinPath W where
  length := u.length + v.length
  vertex := fun i ↦
    if hi : i.1 ≤ u.length then u.vertex ⟨i.1, Nat.lt_succ_of_le hi⟩
    else v.vertex ⟨i.1 - u.length, by omega⟩
  isEdge := fun i ↦ by
    by_cases hi : i.1 < u.length
    · have h1 : i.1 ≤ u.length := Nat.le_of_lt hi
      have h2 : i.1 + 1 ≤ u.length := hi
      simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      exact u.isEdge ⟨i.1, hi⟩
    · by_cases heq : i.1 = u.length
      · have h1 : i.1 ≤ u.length := Nat.le_of_eq heq
        have h2 : ¬ (i.1 + 1 ≤ u.length) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        have hu : u.vertex ⟨i.1, Nat.lt_succ_of_le h1⟩ = v.vertex 0 := by
          have hu1 : u.vertex ⟨i.1, Nat.lt_succ_of_le h1⟩ = u.final :=
            congrArg u.vertex (Fin.ext heq)
          exact hu1.trans h
        rw [hu]
        have hidx : (⟨i.1 + 1 - u.length, by omega⟩ : Fin (v.length + 1)) =
            (⟨0, by omega⟩ : Fin v.length).succ := by
          ext; simp [heq]
        rw [hidx]
        exact v.isEdge ⟨0, by omega⟩
      · have h1 : ¬ (i.1 ≤ u.length) := by omega
        have h2 : ¬ (i.1 + 1 ≤ u.length) := by omega
        simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
        have hlt : i.1 - u.length < v.length := by omega
        have hidx1 : (⟨i.1 - u.length, by omega⟩ : Fin (v.length + 1)) =
            (⟨i.1 - u.length, hlt⟩ : Fin v.length).castSucc := by
          ext; rfl
        have hidx2 : (⟨i.1 + 1 - u.length, by omega⟩ : Fin (v.length + 1)) =
            (⟨i.1 - u.length, hlt⟩ : Fin v.length).succ := by
          ext; dsimp; omega
        rw [hidx1, hidx2]
        exact v.isEdge ⟨i.1 - u.length, hlt⟩

@[simp]
theorem append_length (u v : FinPath W) (h : u.final = v.initial) :
    (u.append v h).length = u.length + v.length := by rfl

@[simp]
theorem append_initial (u v : FinPath W) (h : u.final = v.initial) :
    (u.append v h).initial = u.initial := by
  simp [append, initial]

@[simp]
theorem append_final (u v : FinPath W) (h : u.final = v.initial) :
    (u.append v h).final = v.final := by
  simp only [append, final, Fin.val_last]
  by_cases hv : v.length = 0
  · have hle : u.length + v.length ≤ u.length := by omega
    simp only [hle, ↓reduceDIte]
    have h1 : (⟨u.length + v.length, Nat.lt_succ_of_le hle⟩ : Fin (u.length + 1)) =
        Fin.last u.length := by ext; simp [hv]
    rw [h1]
    exact h.trans (congrArg v.vertex (by ext; simp [hv]))
  · have hgt : ¬ (u.length + v.length ≤ u.length) := by omega
    simp only [hgt, ↓reduceDIte]
    exact congrArg v.vertex (by ext; simp)

theorem append_pathWeight (u v : FinPath W) (h : u.final = v.initial) :
    (u.append v h).pathWeight = u.pathWeight * v.pathWeight := by
  rw [pathWeight_def, pathWeight_def, pathWeight_def]
  change (∏ i : Fin (u.length + v.length),
      W.weight ((u.append v h).vertex i.castSucc) ((u.append v h).vertex i.succ)) = _
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h1 : (Fin.castAdd v.length i).castSucc.1 ≤ u.length := by
      simp [Nat.le_of_lt i.2]
    have h2 : (Fin.castAdd v.length i).succ.1 ≤ u.length := by
      simp [i.2]
    simp only [append, h1, h2, ↓reduceDIte]
    rfl
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 = 0
    · have h1 : (Fin.natAdd u.length j).castSucc.1 ≤ u.length := by simp [hj]
      have h2 : ¬ ((Fin.natAdd u.length j).succ.1 ≤ u.length) := by simp
      simp only [append, h1, h2, ↓reduceDIte]
      have hu : u.vertex ⟨(Fin.natAdd u.length j).castSucc.1, Nat.lt_succ_of_le h1⟩ =
          v.vertex j.castSucc := by
        have hlast : u.vertex ⟨(Fin.natAdd u.length j).castSucc.1, Nat.lt_succ_of_le h1⟩ =
            u.final :=
          congrArg u.vertex (by ext; simp [hj])
        rw [hlast, h]
        exact congrArg v.vertex (by ext; simp [hj])
      rw [hu]
      congr 2
      ext; simp; omega
    · have h1 : ¬ ((Fin.natAdd u.length j).castSucc.1 ≤ u.length) := by simp; omega
      have h2 : ¬ ((Fin.natAdd u.length j).succ.1 ≤ u.length) := by simp
      simp only [append, h1, h2, ↓reduceDIte]
      congr 1
      · congr 1; ext; simp
      · congr 1; ext; simp; omega

/-- Prefix relation `u ≤ v` on finite paths. -/
def IsPrefix (u v : FinPath W) : Prop :=
  ∃ h : u.length ≤ v.length, ∀ i : Fin (u.length + 1), v.vertex ⟨i.1, by omega⟩ = u.vertex i

theorem isPrefix_def (u v : FinPath W) :
    u.IsPrefix v ↔
      ∃ h : u.length ≤ v.length, ∀ i : Fin (u.length + 1), v.vertex ⟨i.1, by omega⟩ = u.vertex i :=
  by rfl

theorem isPrefix_append (u v : FinPath W) (h : u.final = v.initial) :
    u.IsPrefix (u.append v h) := by
  refine ⟨Nat.le_add_right _ _, fun i ↦ ?_⟩
  have hi : i.1 ≤ u.length := Nat.le_of_lt_succ i.2
  simp [append, hi]

end FinPath

/-! ### 2. Path subtypes and path-weight sums -/

/-- The set `O_x` of finite paths starting at `x`. -/
abbrev FinPathFrom (W : WeightedDigraph V) (x : V) :=
  {u : FinPath W // u.initial = x}

/-- The set `O_{x,y}` of finite paths from `x` to `y`. -/
abbrev FinPathBetween (W : WeightedDigraph V) (x y : V) :=
  {u : FinPath W // u.initial = x ∧ u.final = y}

/-- The set `O_x(k)` of finite paths of length `k` starting at `x`. -/
abbrev FinPathFromLen (W : WeightedDigraph V) (x : V) (k : ℕ) :=
  {u : FinPath W // u.initial = x ∧ u.length = k}

/-- The set `O_{x,y}(k)` of finite paths of length `k` from `x` to `y`. -/
abbrev FinPathBetweenLen (W : WeightedDigraph V) (x y : V) (k : ℕ) :=
  {u : FinPath W // u.initial = x ∧ u.final = y ∧ u.length = k}

/-- Equivalence between length-`k` paths from `x` to `y` and valid vertex tuples `Fin (k + 1) → V`.
-/
def finPathBetweenLenEquiv (W : WeightedDigraph V) (x y : V) (k : ℕ) :
    FinPathBetweenLen W x y k ≃
      {f : Fin (k + 1) → V //
        f 0 = x ∧ f (Fin.last k) = y ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)} where
  toFun u :=
    ⟨fun i ↦ u.1.vertex (i.cast (by rw [u.2.2.2])), by
      refine ⟨?_, ?_, ?_⟩
      · simpa [FinPath.initial] using u.2.1
      · convert u.2.2.1 using 1
        exact congrArg u.1.vertex (by ext; simp [u.2.2.2])
      · intro i
        simpa using u.1.isEdge (i.cast u.2.2.2.symm)⟩
  invFun f :=
    ⟨⟨k, f.1, f.2.2.2⟩, f.2.1, f.2.2.1, rfl⟩
  left_inv u := by
    ext
    · exact u.2.2.2.symm
    · refine Function.hfunext (by rw [u.2.2.2]) fun i j hij ↦ ?_
      have h : i.cast (by rw [u.2.2.2]) = j := by
        ext
        exact (Fin.heq_ext_iff (congrArg (· + 1) u.2.2.2.symm)).mp hij
      exact heq_of_eq (congrArg u.1.vertex h)
  right_inv f := by
    ext i; rfl

/-- Equivalence between length-`k` paths from `x` and valid vertex tuples `Fin (k + 1) → V`. -/
def finPathFromLenEquiv (W : WeightedDigraph V) (x : V) (k : ℕ) :
    FinPathFromLen W x k ≃
      {f : Fin (k + 1) → V // f 0 = x ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)} where
  toFun u :=
    ⟨fun i ↦ u.1.vertex (i.cast (by rw [u.2.2])), by
      refine ⟨?_, ?_⟩
      · simpa [FinPath.initial] using u.2.1
      · intro i
        simpa using u.1.isEdge (i.cast u.2.2.symm)⟩
  invFun f :=
    ⟨⟨k, f.1, f.2.2⟩, f.2.1, rfl⟩
  left_inv u := by
    ext
    · exact u.2.2.symm
    · refine Function.hfunext (by rw [u.2.2]) fun i j hij ↦ ?_
      have h : i.cast (by rw [u.2.2]) = j := by
        ext
        exact (Fin.heq_ext_iff (congrArg (· + 1) u.2.2.symm)).mp hij
      exact heq_of_eq (congrArg u.1.vertex h)
  right_inv f := by
    ext i; rfl

/-- Total weight `Z_{x,y}(k) = ∑_{u ∈ O_{x,y}(k)} w(u)` of length-`k` paths from `x` to `y`. -/
noncomputable def pathWeightSumBetween (W : WeightedDigraph V) (x y : V) (k : ℕ) : ℝ :=
  ∑' u : FinPathBetweenLen W x y k, u.1.pathWeight

theorem pathWeightSumBetween_def (W : WeightedDigraph V) (x y : V) (k : ℕ) :
    pathWeightSumBetween W x y k = ∑' u : FinPathBetweenLen W x y k, u.1.pathWeight := by rfl

/-- Total weight `Z_x(k) = ∑_{u ∈ O_x(k)} w(u)` of length-`k` paths starting at `x`. -/
noncomputable def pathWeightSumFrom (W : WeightedDigraph V) (x : V) (k : ℕ) : ℝ :=
  ∑' u : FinPathFromLen W x k, u.1.pathWeight

theorem pathWeightSumFrom_def (W : WeightedDigraph V) (x : V) (k : ℕ) :
    pathWeightSumFrom W x k = ∑' u : FinPathFromLen W x k, u.1.pathWeight := by rfl

private theorem pathWeightSumBetween_eq_sum_tuple
    (W : WeightedDigraph V) (x y : V) (k : ℕ)
    [Fintype {f : Fin (k + 1) → V //
      f 0 = x ∧ f (Fin.last k) = y ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)}] :
    pathWeightSumBetween W x y k =
      ∑ f : {f : Fin (k + 1) → V //
          f 0 = x ∧ f (Fin.last k) = y ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)},
        ∏ i : Fin k, W.weight (f.1 i.castSucc) (f.1 i.succ) := by
  let _ : Fintype (FinPathBetweenLen W x y k) :=
    Fintype.ofEquiv _ (finPathBetweenLenEquiv W x y k).symm
  rw [pathWeightSumBetween_def, tsum_fintype]
  refine Fintype.sum_equiv (finPathBetweenLenEquiv W x y k) _ _ fun u ↦ ?_
  simp only [FinPath.pathWeight, finPathBetweenLenEquiv, Equiv.coe_fn_mk]
  exact Fintype.prod_equiv (finCongr u.2.2.2) _ _ fun _ ↦ rfl

private theorem pathWeightSumFrom_eq_sum_tuple
    (W : WeightedDigraph V) (x : V) (k : ℕ)
    [Fintype {f : Fin (k + 1) → V //
      f 0 = x ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)}] :
    pathWeightSumFrom W x k =
      ∑ f : {f : Fin (k + 1) → V //
          f 0 = x ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)},
        ∏ i : Fin k, W.weight (f.1 i.castSucc) (f.1 i.succ) := by
  let _ : Fintype (FinPathFromLen W x k) :=
    Fintype.ofEquiv _ (finPathFromLenEquiv W x k).symm
  rw [pathWeightSumFrom_def, tsum_fintype]
  refine Fintype.sum_equiv (finPathFromLenEquiv W x k) _ _ fun u ↦ ?_
  simp only [FinPath.pathWeight, finPathFromLenEquiv, Equiv.coe_fn_mk]
  exact Fintype.prod_equiv (finCongr u.2.2) _ _ fun _ ↦ rfl

theorem pathWeightSumBetween_eq_pow_adjMatrix [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) (x y : V) (k : ℕ) :
    pathWeightSumBetween W x y k = (W.adjMatrix ^ k) x y := by
  classical
  induction k generalizing x y with
  | zero =>
    rw [pathWeightSumBetween_eq_sum_tuple]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy
      have huniq : Unique {f : Fin 1 → V // f 0 = x} :=
        { default := ⟨fun _ ↦ x, rfl⟩
          uniq := fun ⟨f, hf0⟩ ↦ by ext i; fin_cases i; exact hf0 }
      simp [Fintype.card_unique]
    · have hemp : IsEmpty {f : Fin 1 → V // f 0 = x ∧ f 0 = y} :=
        ⟨fun ⟨f, hf0, hfl⟩ ↦ hxy (hf0.symm.trans hfl)⟩
      simp [hxy, Fintype.card_eq_zero]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [← ih x, pathWeightSumBetween_eq_sum_tuple]
    let T (a b : V) (n : ℕ) :=
      {f : Fin (n + 1) → V //
        f 0 = a ∧ f (Fin.last n) = b ∧ ∀ i : Fin n, W.Edge (f i.castSucc) (f i.succ)}
    let wt (n : ℕ) (f : Fin (n + 1) → V) : ℝ :=
      ∏ i : Fin n, W.weight (f i.castSucc) (f i.succ)
    have hpart :
        ∑ f : T x y (m + 1), wt (m + 1) f.1 =
          ∑ z : V, ∑ f : {f : T x y (m + 1) // f.1 (Fin.last m).castSucc = z},
            wt (m + 1) f.1.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun f : T x y (m + 1) ↦ f.1 (Fin.last m).castSucc)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      exact Finset.sum_subtype
        (p := fun f : T x y (m + 1) ↦ f.1 (Fin.last m).castSucc = z)
        (Finset.univ.filter fun f : T x y (m + 1) ↦ f.1 (Fin.last m).castSucc = z)
        (fun _ ↦ by simp) (fun f ↦ wt (m + 1) f.1)
    change ∑ f : T x y (m + 1), wt (m + 1) f.1 =
      ∑ z : V, (∑ f : T x z m, wt m f.1) * W.adjMatrix z y
    rw [hpart]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hzy : W.Edge z y
    · let e : {f : T x y (m + 1) // f.1 (Fin.last m).castSucc = z} ≃ T x z m :=
        { toFun := fun ⟨⟨f, hf0, _, hfe⟩, hfz⟩ ↦
            ⟨fun i ↦ f i.castSucc, hf0, hfz, fun i ↦ hfe i.castSucc⟩
          invFun := fun ⟨g, hg0, hgl, hge⟩ ↦
            ⟨⟨Fin.snoc g y, by simpa using hg0, by simp, fun i ↦ by
              refine Fin.lastCases ?_ ?_ i
              · simpa [Fin.snoc_castSucc, Fin.snoc_last, hgl] using hzy
              · intro j
                rw [show j.castSucc.succ = j.succ.castSucc from by ext; simp,
                  Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact hge j⟩, by simp [hgl]⟩
          left_inv := fun ⟨⟨f, _, hfl, _⟩, _⟩ ↦ by
            ext i
            refine Fin.lastCases ?_ ?_ i
            · simpa using hfl.symm
            · intro j; simp
          right_inv := fun ⟨g, _, _, _⟩ ↦ by ext i; simp }
      rw [Fintype.sum_equiv e _ (fun g ↦ wt m g.1 * W.weight z y)]
      · rw [← Finset.sum_mul, WeightedDigraph.adjMatrix_apply]
      · intro ⟨⟨f, hf0, hfl, hfe⟩, hfz⟩
        dsimp only at hfz
        simp only [wt, e, Equiv.coe_fn_mk, Fin.prod_univ_castSucc]
        congr 1
        rw [hfz, show (Fin.last m).succ = Fin.last (m + 1) from rfl, hfl]
    · have hw0 : W.weight z y = 0 :=
        le_antisymm (not_lt.mp ((W.edge_iff z y).not.mp hzy)) (W.weight_nonneg z y)
      have hemp : IsEmpty {f : T x y (m + 1) // f.1 (Fin.last m).castSucc = z} :=
        ⟨fun ⟨⟨f, _, hfl, hfe⟩, hfz⟩ ↦ hzy (by
          dsimp only at hfz
          have := hfe (Fin.last m)
          rwa [hfz, show (Fin.last m).succ = Fin.last (m + 1) from rfl, hfl] at this)⟩
      simp [hw0]

theorem pathWeightSumFrom_eq_sum_between [Fintype V]
    (W : WeightedDigraph V) (x : V) (k : ℕ) :
    pathWeightSumFrom W x k = ∑ y : V, pathWeightSumBetween W x y k := by
  classical
  rw [pathWeightSumFrom_eq_sum_tuple]
  simp_rw [pathWeightSumBetween_eq_sum_tuple]
  let F := {f : Fin (k + 1) → V // f 0 = x ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)}
  let B (y : V) :=
    {f : Fin (k + 1) → V //
      f 0 = x ∧ f (Fin.last k) = y ∧ ∀ i : Fin k, W.Edge (f i.castSucc) (f i.succ)}
  let wt (f : Fin (k + 1) → V) : ℝ := ∏ i : Fin k, W.weight (f i.castSucc) (f i.succ)
  change ∑ f : F, wt f.1 = ∑ y : V, ∑ f : B y, wt f.1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : F ↦ f.1 (Fin.last k))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.sum_subtype (p := fun f : F ↦ f.1 (Fin.last k) = y)
    (Finset.univ.filter fun f : F ↦ f.1 (Fin.last k) = y) (fun _ ↦ by simp) (fun f ↦ wt f.1)]
  refine Fintype.sum_equiv
    { toFun := fun ⟨⟨f, hf0, hfe⟩, hfl⟩ ↦ ⟨f, hf0, hfl, hfe⟩
      invFun := fun ⟨f, hf0, hfl, hfe⟩ ↦ ⟨⟨f, hf0, hfe⟩, hfl⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)

theorem pathWeightSumFrom_eq_sum_pow [Fintype V] [DecidableEq V]
    (W : WeightedDigraph V) (x : V) (k : ℕ) :
    pathWeightSumFrom W x k = ∑ y : V, (W.adjMatrix ^ k) x y := by
  rw [pathWeightSumFrom_eq_sum_between]
  simp_rw [pathWeightSumBetween_eq_pow_adjMatrix]

/-! ### 3. Infinite paths, compact path space, and cylinders -/

/-- The space `Ω_x` of infinite paths in `W` starting at `x`. -/
abbrev InfPathFrom (W : WeightedDigraph V) (x : V) :=
  {ω : ℕ → V // ω 0 = x ∧ ∀ n : ℕ, W.Edge (ω n) (ω (n + 1))}

/-- The compact path space `Ō_x` of all finite and infinite paths starting at `x`, embedded as a
closed subset of `ℕ → V ⊕ Unit` (`Sum.inl v` at visited vertices, `Sum.inr ()` after termination).
-/
abbrev PathSpace (W : WeightedDigraph V) (x : V) :=
  {f : ℕ → V ⊕ Unit //
    f 0 = Sum.inl x ∧
    (∀ n : ℕ, f n = Sum.inr () → f (n + 1) = Sum.inr ()) ∧
    (∀ (n : ℕ) (a b : V), f n = Sum.inl a → f (n + 1) = Sum.inl b → W.Edge a b)}

/-- Canonical embedding of a finite path `u ∈ O_x` into `Ō_x`. -/
def ofFinPath {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) : PathSpace W x :=
  ⟨fun n ↦ if h : n ≤ u.1.length then Sum.inl (u.1.vertex ⟨n, Nat.lt_succ_of_le h⟩) else Sum.inr (),
    by
      refine ⟨?_, ?_, ?_⟩
      · simp only [Nat.zero_le, ↓reduceDIte]
        exact congrArg Sum.inl u.2
      · intro n hn
        have hgt : ¬ (n ≤ u.1.length) := by
          intro hle; simp [hle] at hn
        have hgt' : ¬ (n + 1 ≤ u.1.length) := by omega
        simp [hgt']
      · intro n a b ha hb
        by_cases h1 : n ≤ u.1.length
        · by_cases h2 : n + 1 ≤ u.1.length
          · simp only [h1, ↓reduceDIte, Sum.inl.injEq] at ha
            simp only [h2, ↓reduceDIte, Sum.inl.injEq] at hb
            rw [← ha, ← hb]
            exact u.1.isEdge ⟨n, h2⟩
          · simp [h2] at hb
        · simp [h1] at ha⟩

@[simp]
theorem ofFinPath_apply {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) (n : ℕ) :
    (ofFinPath u).1 n =
      if h : n ≤ u.1.length then Sum.inl (u.1.vertex ⟨n, Nat.lt_succ_of_le h⟩) else Sum.inr () :=
  by rfl

theorem ofFinPath_injective {W : WeightedDigraph V} {x : V} :
    Function.Injective (ofFinPath (W := W) (x := x)) := by
  intro u v huv
  have hval : ∀ n, (ofFinPath u).1 n = (ofFinPath v).1 n :=
    fun n ↦ congrFun (congrArg Subtype.val huv) n
  have hlen : u.1.length = v.1.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := hval (u.1.length + 1)
      have h1 : ¬ (u.1.length + 1 ≤ u.1.length) := by omega
      have h2 : u.1.length + 1 ≤ v.1.length := hlt
      simp [h1, h2] at h
    · have h := hval (v.1.length + 1)
      have h1 : v.1.length + 1 ≤ u.1.length := hgt
      have h2 : ¬ (v.1.length + 1 ≤ v.1.length) := by omega
      simp [h1, h2] at h
  apply Subtype.ext
  apply FinPath.ext hlen
  refine Function.hfunext (by rw [hlen]) fun i j hij ↦ ?_
  have hi : i.1 ≤ u.1.length := Nat.le_of_lt_succ i.2
  have heqi : i.1 = j.1 := (Fin.heq_ext_iff (by rw [hlen])).mp hij
  have h := hval i.1
  have hji : i.1 ≤ v.1.length := by omega
  simp only [ofFinPath_apply, hi, hji, ↓reduceDIte, Sum.inl.injEq] at h
  exact heq_of_eq (by
    convert h using 2
    ext; exact heqi.symm)

/-- Canonical embedding of an infinite path `ω ∈ Ω_x` into `Ō_x`. -/
def ofInfPath {W : WeightedDigraph V} {x : V} (ω : InfPathFrom W x) : PathSpace W x :=
  ⟨fun n ↦ Sum.inl (ω.1 n), by
    refine ⟨congrArg Sum.inl ω.2.1, fun n hn ↦ by simp at hn, fun n a b ha hb ↦ ?_⟩
    simp only [Sum.inl.injEq] at ha hb
    rw [← ha, ← hb]
    exact ω.2.2 n⟩

@[simp]
theorem ofInfPath_apply {W : WeightedDigraph V} {x : V} (ω : InfPathFrom W x) (n : ℕ) :
    (ofInfPath ω).1 n = Sum.inl (ω.1 n) := by rfl

theorem ofInfPath_injective {W : WeightedDigraph V} {x : V} :
    Function.Injective (ofInfPath (W := W) (x := x)) := by
  intro ω₁ ω₂ h
  ext n
  have := congrFun (congrArg Subtype.val h) n
  simpa using this

/-- The cylinder `⇑ u = {ξ ∈ Ō_x | u ≤ ξ}` in `Ō_x`. -/
def UpCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) : Set (PathSpace W x) :=
  {ξ : PathSpace W x | ∀ i : Fin (u.1.length + 1), ξ.1 i.1 = Sum.inl (u.1.vertex i)}

theorem upCylinder_def {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    UpCylinder u =
      {ξ : PathSpace W x | ∀ i : Fin (u.1.length + 1), ξ.1 i.1 = Sum.inl (u.1.vertex i)} := by rfl

@[simp]
theorem mem_upCylinder_iff {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x)
    (ξ : PathSpace W x) :
    ξ ∈ UpCylinder u ↔ ∀ i : Fin (u.1.length + 1), ξ.1 i.1 = Sum.inl (u.1.vertex i) := by rfl

/-- The cylinder `↑ u = {ω ∈ Ω_x | u ≤ ω}` in `Ω_x`. -/
def upInfCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) : Set (InfPathFrom W x) :=
  {ω : InfPathFrom W x | ∀ i : Fin (u.1.length + 1), ω.1 i.1 = u.1.vertex i}

theorem upInfCylinder_def {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    upInfCylinder u =
      {ω : InfPathFrom W x | ∀ i : Fin (u.1.length + 1), ω.1 i.1 = u.1.vertex i} := by rfl

@[simp]
theorem mem_upInfCylinder_iff {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x)
    (ω : InfPathFrom W x) :
    ω ∈ upInfCylinder u ↔ ∀ i : Fin (u.1.length + 1), ω.1 i.1 = u.1.vertex i := by rfl

theorem preimage_ofInfPath_upCylinder {W : WeightedDigraph V} {x : V} (u : FinPathFrom W x) :
    ofInfPath ⁻¹' UpCylinder u = upInfCylinder u := by
  ext ω
  simp [UpCylinder, upInfCylinder]

/-- The finite-length cylinder `↑^k u = {v ∈ O_x(k) | u ≤ v}`. -/
def upFinCylinder {W : WeightedDigraph V} {x : V} (k : ℕ) (u : FinPathFrom W x) :
    Set (FinPathFromLen W x k) :=
  {v : FinPathFromLen W x k | u.1.IsPrefix v.1}

theorem upFinCylinder_def {W : WeightedDigraph V} {x : V} (k : ℕ) (u : FinPathFrom W x) :
    upFinCylinder k u = {v : FinPathFromLen W x k | u.1.IsPrefix v.1} := by rfl

@[simp]
theorem mem_upFinCylinder_iff {W : WeightedDigraph V} {x : V} (k : ℕ) (u : FinPathFrom W x)
    (v : FinPathFromLen W x k) :
    v ∈ upFinCylinder k u ↔ u.1.IsPrefix v.1 := by rfl

end Paths

/-! ### 4. Cocycle measures, Boltzmann distributions, and uniform distributions -/

section MeasureDefs

variable {V : Type*}

namespace WeightedDigraph

/-- Boltzmann generating function `G_x(s) = ∑_{u ∈ O_x} w(u) s^{ℓ(u)}` (Definition 2.4). -/
noncomputable def boltzmannGenFun (W : WeightedDigraph V) (x : V) (s : ℝ) : ℝ :=
  ∑' u : FinPathFrom W x, u.1.pathWeight * s ^ u.1.length

theorem boltzmannGenFun_def (W : WeightedDigraph V) (x : V) (s : ℝ) :
    W.boltzmannGenFun x s = ∑' u : FinPathFrom W x, u.1.pathWeight * s ^ u.1.length := by rfl

section WithMeasurable

variable [MeasurableSpace V]

/-- A cocycle measure `μ = (μ_x)_{x ∈ V}` on `W` (Definition 2.6, eq. (10)). -/
def IsCocycleMeasure (W : WeightedDigraph V)
    (μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)) : Prop :=
  ∃ (ρ : ℝ) (Γ : V → V → ℝ), 0 < ρ ∧ W.IsCocycle Γ ∧
    ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final

theorem isCocycleMeasure_def (W : WeightedDigraph V)
    (μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)) :
    W.IsCocycleMeasure μ ↔
      ∃ (ρ : ℝ) (Γ : V → V → ℝ), 0 < ρ ∧ W.IsCocycle Γ ∧
        ∀ (x : V) (u : FinPathFrom W x),
          (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
            ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final := by rfl

/-- A complete cocycle measure on `W`: a cocycle measure whose cocycle `Γ` is strictly positive
on `[[⇒]]` (Definition 2.6). -/
def IsCompleteCocycleMeasure (W : WeightedDigraph V)
    (μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)) : Prop :=
  ∃ (ρ : ℝ) (Γ : V → V → ℝ), 0 < ρ ∧ W.IsPositiveCocycle Γ ∧
    ∀ (x : V) (u : FinPathFrom W x),
      (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
        ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final

theorem isCompleteCocycleMeasure_def (W : WeightedDigraph V)
    (μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)) :
    W.IsCompleteCocycleMeasure μ ↔
      ∃ (ρ : ℝ) (Γ : V → V → ℝ), 0 < ρ ∧ W.IsPositiveCocycle Γ ∧
        ∀ (x : V) (u : FinPathFrom W x),
          (μ x : Measure (InfPathFrom W x)).real (upInfCylinder u) =
            ρ ^ (-(u.1.length : ℤ)) * u.1.pathWeight * Γ x u.1.final := by rfl

theorem IsCompleteCocycleMeasure.isCocycleMeasure {W : WeightedDigraph V}
    {μ : (x : V) → ProbabilityMeasure (InfPathFrom W x)}
    (h : W.IsCompleteCocycleMeasure μ) : W.IsCocycleMeasure μ := by
  rcases h with ⟨ρ, Γ, hρ, hΓ, hμ⟩
  exact ⟨ρ, Γ, hρ, ((W.isPositiveCocycle_def Γ).mp hΓ).1, hμ⟩

/-- The Boltzmann distribution `θ_{x, s}` on `Ō_x` as a `Measure (PathSpace W x)`
(Definition 2.4). -/
noncomputable def boltzmannMeasure (W : WeightedDigraph V) (x : V) (s : ℝ) :
    Measure (PathSpace W x) :=
  Measure.sum fun u : FinPathFrom W x ↦
    ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length)) •
      Measure.dirac (ofFinPath u)

theorem boltzmannMeasure_def (W : WeightedDigraph V) (x : V) (s : ℝ) :
    W.boltzmannMeasure x s =
      Measure.sum fun u : FinPathFrom W x ↦
        ENNReal.ofReal ((W.boltzmannGenFun x s)⁻¹ * (u.1.pathWeight * s ^ u.1.length)) •
          Measure.dirac (ofFinPath u) := by rfl

/-- The uniform distribution `μ_{x, k}` on `O_x(k) ⊆ Ō_x` as a `Measure (PathSpace W x)`
(Definition 2.4). -/
noncomputable def uniformMeasure (W : WeightedDigraph V) (x : V) (k : ℕ) :
    Measure (PathSpace W x) :=
  Measure.sum fun u : FinPathFromLen W x k ↦
    ENNReal.ofReal ((pathWeightSumFrom W x k)⁻¹ * u.1.pathWeight) •
      Measure.dirac (ofFinPath ⟨u.1, u.2.1⟩)

theorem uniformMeasure_def (W : WeightedDigraph V) (x : V) (k : ℕ) :
    W.uniformMeasure x k =
      Measure.sum fun u : FinPathFromLen W x k ↦
        ENNReal.ofReal ((pathWeightSumFrom W x k)⁻¹ * u.1.pathWeight) •
          Measure.dirac (ofFinPath ⟨u.1, u.2.1⟩) := by rfl

end WithMeasurable

end WeightedDigraph

end MeasureDefs

end Papers.arxiv_2410_01863
