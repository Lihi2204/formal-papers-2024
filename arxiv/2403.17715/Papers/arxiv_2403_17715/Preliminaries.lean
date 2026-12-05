module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarula Chang, Jianxi Li, Yirong Zheng, "A
   characterization on trees $T$ with $m(T, \lambda)=p(T)-2$", arXiv:2403.17715,
   https://arxiv.org/abs/2403.17715. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17715.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Preliminaries: Connected-Component Additivity, Cauchy Interlacing, and Lemma 2.2

This module formalizes the connected-component eigenspace decomposition, vertex-deletion eigenspace
and Cauchy interlacing theory, and Lemma 2.2 (`\label{2.2}`) from
Section 2 of Sarula Chang, Jianxi Li, and Yirong Zheng,
*"A characterization on trees $T$ with $m(T, \lambda)=p(T)-2$"* (`arXiv:2403.17715v1`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_17715

open SimpleGraph
open scoped Matrix Papers.arxiv_2403_17715

universe u

/-! ### 1. Connected-Component Eigenspace Decomposition and Multiplicity Additivity -/

section ConnectedComponents

variable {V : Type u}

/-- Finite vertex type instance for a connected component `C` of a finite simple graph `G`. -/
scoped instance instFintypeConnectedComponent
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : G.ConnectedComponent) :
    Fintype C :=
  inferInstanceAs (Fintype {v : V // v ∈ C.supp})

variable [Fintype V] [DecidableEq V]

theorem sum_neighborFinset_toSimpleGraph
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    (x : V → ℝ) (u : C) :
    ∑ b ∈ C.toSimpleGraph.neighborFinset u, x b.1 = ∑ v ∈ G.neighborFinset u.1, x v := by
  refine Finset.sum_bij (fun (b : C) _ ↦ b.1) ?_ ?_ ?_ ?_
  · intro b hb
    rw [mem_neighborFinset] at hb ⊢
    exact hb
  · intro b₁ _ b₂ _ h
    exact Subtype.ext h
  · intro v hv
    rw [mem_neighborFinset] at hv
    have hvC : v ∈ C := C.mem_supp_of_adj_mem_supp u.2 hv
    refine ⟨⟨v, hvC⟩, ?_, rfl⟩
    rw [mem_neighborFinset]
    exact hv
  · intro b _
    rfl

theorem mem_eigenspace_iff_forall_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (x : V → ℝ) :
    x ∈ G.eigenspace lam ↔
      ∀ C : G.ConnectedComponent, (fun u : C ↦ x u.1) ∈ C.toSimpleGraph.eigenspace lam := by
  simp_rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset, sum_neighborFinset_toSimpleGraph]
  constructor
  · intro hx C u
    exact hx u.1
  · intro hx v
    exact hx (G.connectedComponentMk v) ⟨v, ConnectedComponent.connectedComponentMk_mem⟩

private lemma assemble_connectedComponent_apply
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (y : ∀ C : G.ConnectedComponent, C.toSimpleGraph.eigenspace lam)
    (C : G.ConnectedComponent) (u : C) :
    (y (G.connectedComponentMk u.1)).1 ⟨u.1, ConnectedComponent.connectedComponentMk_mem⟩ =
      (y C).1 u := by
  rcases u with ⟨v, hv⟩
  have hC : G.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
  subst hC
  rfl

/-- The eigenspace of `G` for `lam` decomposes as the direct product of the eigenspaces of the
connected components of `G`. -/
noncomputable def eigenspaceEquivPiConnectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    G.eigenspace lam ≃ₗ[ℝ] ∀ C : G.ConnectedComponent, C.toSimpleGraph.eigenspace lam where
  toFun x C :=
    ⟨fun u : C ↦ x.1 u.1,
      (mem_eigenspace_iff_forall_connectedComponent G lam x.1).mp x.2 C⟩
  map_add' x₁ x₂ := by
    ext C u
    rfl
  map_smul' r x := by
    ext C u
    rfl
  invFun y :=
    ⟨fun v : V ↦
      (y (G.connectedComponentMk v)).1 ⟨v, ConnectedComponent.connectedComponentMk_mem⟩, by
      rw [mem_eigenspace_iff_forall_connectedComponent]
      intro C
      have heq :
          (fun u : C ↦
            (y (G.connectedComponentMk u.1)).1 ⟨u.1, ConnectedComponent.connectedComponentMk_mem⟩) =
          (y C).1 := by
        ext u
        exact assemble_connectedComponent_apply G lam y C u
      rw [heq]
      exact (y C).2⟩
  left_inv x := by
    ext v
    rfl
  right_inv y := by
    ext C u
    exact assemble_connectedComponent_apply G lam y C u

@[simp]
theorem eigenspaceEquivPiConnectedComponent_apply
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (x : G.eigenspace lam) (C : G.ConnectedComponent) (u : C) :
    (eigenspaceEquivPiConnectedComponent G lam x C).1 u = x.1 u.1 := by
  rfl

@[simp]
theorem eigenspaceEquivPiConnectedComponent_symm_apply
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ)
    (y : ∀ C : G.ConnectedComponent, C.toSimpleGraph.eigenspace lam)
    (C : G.ConnectedComponent) (u : C) :
    ((eigenspaceEquivPiConnectedComponent G lam).symm y).1 u.1 = (y C).1 u :=
  assemble_connectedComponent_apply G lam y C u

/-- The eigenvalue multiplicity of `lam` in a finite simple graph `G` equals the sum of its
eigenvalue multiplicities across all connected components of `G`. -/
theorem eigenvalueMultiplicity_eq_sum_connectedComponent
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    G.eigenvalueMultiplicity lam =
      ∑ C : G.ConnectedComponent, C.toSimpleGraph.eigenvalueMultiplicity lam := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity lam,
    (eigenspaceEquivPiConnectedComponent G lam).finrank_eq,
    Module.finrank_pi_fintype ℝ]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  exact C.toSimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity lam

end ConnectedComponents

/-! ### 2. Vertex-Deletion Eigenspace Decomposition and Cauchy Interlacing -/

section VertexDeletionInterlacing

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The linear evaluation map `x ↦ x(w)` on `G.eigenspace lam`. -/
noncomputable def evalAtVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    G.eigenspace lam →ₗ[ℝ] ℝ where
  toFun x := x.1 w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem evalAtVertex_apply
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) (x : G.eigenspace lam) :
    evalAtVertex G lam w x = x.1 w := by
  rfl

/-- The neighbor-sum linear functional `y ↦ ∑_{u ~ w} y(u)` on `(deleteVertex G w).eigenspace lam`.
-/
noncomputable def neighborSumFunctional
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    (deleteVertex G w).eigenspace lam →ₗ[ℝ] ℝ where
  toFun y := ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y.1 u
  map_add' y₁ y₂ := by
    change ∑ u : {v : V // v ≠ w} with G.Adj w u.1, (y₁.1 u + y₂.1 u) = _
    exact Finset.sum_add_distrib
  map_smul' r y := by
    change ∑ u : {v : V // v ≠ w} with G.Adj w u.1, r * y.1 u = _
    simp [← Finset.mul_sum]

@[simp]
theorem neighborSumFunctional_apply
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V)
    (y : (deleteVertex G w).eigenspace lam) :
    neighborSumFunctional G lam w y = ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y.1 u := by
  rfl

private lemma sum_filter_adj_eq_sum_neighborFinset
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (f : V → ℝ) :
    ∑ u : {v : V // v ≠ w} with G.Adj w u.1, f u.1 = ∑ v ∈ G.neighborFinset w, f v := by
  refine Finset.sum_bij (fun (u : {v : V // v ≠ w}) _ ↦ u.1) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [mem_neighborFinset]
    exact hu.2
  · intro u₁ _ u₂ _ h
    exact Subtype.ext h
  · intro v hv
    rw [mem_neighborFinset] at hv
    refine ⟨⟨v, G.ne_of_adj hv.symm⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hv⟩
  · intro u _
    rfl

private lemma sum_neighborFinset_eq_ite_add_sum_deleteVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (f : V → ℝ) (u : {v : V // v ≠ w}) :
    ∑ v ∈ G.neighborFinset u.1, f v =
      (if G.Adj w u.1 then f w else 0) + ∑ b ∈ (deleteVertex G w).neighborFinset u, f b.1 := by
  have hL : ∑ v ∈ G.neighborFinset u.1, f v = ∑ v : V, if G.Adj u.1 v then f v else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v
    simp [mem_neighborFinset]
  have hR : ∑ b ∈ (deleteVertex G w).neighborFinset u, f b.1 =
      ∑ b : {v : V // v ≠ w}, if G.Adj u.1 b.1 then f b.1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext b
    simp [mem_neighborFinset]
  rw [hL, hR, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w)]
  congr 1
  · simp [G.adj_comm]
  · refine (Finset.sum_bij (fun (b : {v : V // v ≠ w}) _ ↦ b.1) ?_ ?_ ?_ ?_).symm
    · intro b _
      exact Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩
    · intro b₁ _ b₂ _ h
      exact Subtype.ext h
    · intro v hv
      exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩
    · intro b _
      rfl

private lemma restrict_mem_eigenspace_deleteVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V)
    {x : V → ℝ} (hx : x ∈ G.eigenspace lam) (hxw : x w = 0) :
    (fun u : {v : V // v ≠ w} ↦ x u.1) ∈ (deleteVertex G w).eigenspace lam := by
  rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset] at hx ⊢
  intro u
  have hsum := sum_neighborFinset_eq_ite_add_sum_deleteVertex G w x u
  rw [hxw, ite_self, zero_add] at hsum
  rw [← hsum, hx u.1]

private lemma extendZero_mem_eigenspace
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V)
    {y : {v : V // v ≠ w} → ℝ} (hy : y ∈ (deleteVertex G w).eigenspace lam)
    (hysum : ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y u = 0) :
    (fun v : V ↦ if h : v ≠ w then y ⟨v, h⟩ else 0) ∈ G.eigenspace lam := by
  let x : V → ℝ := fun v ↦ if h : v ≠ w then y ⟨v, h⟩ else 0
  have hxw : x w = 0 := by simp [x]
  have hxu : ∀ u : {v : V // v ≠ w}, x u.1 = y u := fun u ↦ by
    dsimp only [x]
    exact dite_eq_left_of_eq_true (eq_true u.2)
  rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset] at hy ⊢
  intro v
  by_cases hv : v ≠ w
  · let u : {v : V // v ≠ w} := ⟨v, hv⟩
    have hsum := sum_neighborFinset_eq_ite_add_sum_deleteVertex G w x u
    rw [hxw, ite_self, zero_add] at hsum
    change ∑ b ∈ G.neighborFinset u.1, x b = lam * x u.1
    rw [hsum, hxu u, ← hy u]
    refine Finset.sum_congr rfl fun b _ ↦ hxu b
  · have hvw : v = w := not_ne_iff.mp hv
    subst v
    change ∑ b ∈ G.neighborFinset w, x b = lam * x w
    rw [← sum_filter_adj_eq_sum_neighborFinset G w x, hxw, mul_zero]
    rw [← hysum]
    refine Finset.sum_congr rfl fun u _ ↦ hxu u

/-- The kernel of `evalAtVertex G lam w` is linearly equivalent to the kernel of
`neighborSumFunctional G lam w`. -/
noncomputable def kerEvalAtVertexEquivKerNeighborSum
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    LinearMap.ker (evalAtVertex G lam w) ≃ₗ[ℝ]
      LinearMap.ker (neighborSumFunctional G lam w) where
  toFun x :=
    ⟨⟨fun u : {v : V // v ≠ w} ↦ x.1.1 u.1,
      restrict_mem_eigenspace_deleteVertex G lam w x.1.2 x.2⟩, by
      change ∑ u : {v : V // v ≠ w} with G.Adj w u.1, x.1.1 u.1 = 0
      rw [sum_filter_adj_eq_sum_neighborFinset]
      have hx := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset G lam x.1.1).mp x.1.2 w
      have hxw : x.1.1 w = 0 := x.2
      rw [hx, hxw, mul_zero]⟩
  map_add' _ _ := by
    ext u
    rfl
  map_smul' _ _ := by
    ext u
    rfl
  invFun y :=
    ⟨⟨fun v : V ↦ if h : v ≠ w then y.1.1 ⟨v, h⟩ else 0,
      extendZero_mem_eigenspace G lam w y.1.2 y.2⟩, by
      change (if h : w ≠ w then y.1.1 ⟨w, h⟩ else 0) = 0
      simp⟩
  left_inv x := by
    ext v
    change (if h : v ≠ w then x.1.1 v else 0) = x.1.1 v
    by_cases hv : v ≠ w
    · exact dite_eq_left_of_eq_true (eq_true hv)
    · have hvw : v = w := not_ne_iff.mp hv
      subst v
      have hxw : x.1.1 w = 0 := x.2
      simp [hxw]
  right_inv y := by
    ext u
    change (if h : u.1 ≠ w then y.1.1 ⟨u.1, h⟩ else 0) = y.1.1 u
    exact dite_eq_left_of_eq_true (eq_true u.2)

theorem finrank_ker_evalAtVertex_eq_finrank_ker_neighborSumFunctional
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    Module.finrank ℝ (LinearMap.ker (evalAtVertex G lam w)) =
      Module.finrank ℝ (LinearMap.ker (neighborSumFunctional G lam w)) :=
  (kerEvalAtVertexEquivKerNeighborSum G lam w).finrank_eq

/-- Orthogonality identity between vertex evaluation on `G.eigenspace lam` and the neighbor-sum
functional on `(deleteVertex G w).eigenspace lam`. -/
theorem evalAtVertex_mul_neighborSumFunctional_eq_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V)
    (x : G.eigenspace lam) (y : (deleteVertex G w).eigenspace lam) :
    x.1 w * neighborSumFunctional G lam w y = 0 := by
  have hx := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset G lam x.1).mp x.2
  have hy := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset (deleteVertex G w) lam y.1).mp y.2
  have h1 :
      ∑ u : {v : V // v ≠ w}, y.1 u * (lam * x.1 u.1) =
        x.1 w * neighborSumFunctional G lam w y +
          ∑ u : {v : V // v ≠ w},
            y.1 u * ∑ b ∈ (deleteVertex G w).neighborFinset u, x.1 b.1 := by
    have hstep :
        ∑ u : {v : V // v ≠ w}, y.1 u * (lam * x.1 u.1) =
          ∑ u : {v : V // v ≠ w},
            (y.1 u * (if G.Adj w u.1 then x.1 w else 0) +
              y.1 u * ∑ b ∈ (deleteVertex G w).neighborFinset u, x.1 b.1) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hx u.1, sum_neighborFinset_eq_ite_add_sum_deleteVertex G w x.1 u, mul_add]
    rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [neighborSumFunctional_apply, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hadj : G.Adj w u.1
    · simp [hadj, mul_comm]
    · simp [hadj]
  have h2 :
      ∑ u : {v : V // v ≠ w},
          y.1 u * ∑ b ∈ (deleteVertex G w).neighborFinset u, x.1 b.1 =
        ∑ u : {v : V // v ≠ w}, y.1 u * (lam * x.1 u.1) := by
    have hL :
        (∑ u : {v : V // v ≠ w},
          y.1 u * ∑ b ∈ (deleteVertex G w).neighborFinset u, x.1 b.1) =
        ∑ u : {v : V // v ≠ w}, ∑ b : {v : V // v ≠ w},
          if (deleteVertex G w).Adj u b then y.1 u * x.1 b.1 else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext b
      simp [mem_neighborFinset]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hinner :
        (∑ u : {v : V // v ≠ w},
          if (deleteVertex G w).Adj u b then y.1 u * x.1 b.1 else 0) =
        x.1 b.1 * ∑ u ∈ (deleteVertex G w).neighborFinset b, y.1 u := by
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun u _ ↦ mul_comm (y.1 u) (x.1 b.1)
      ext u
      simp [mem_neighborFinset, G.adj_comm]
    rw [hinner, hy b]
    ring
  linarith

private lemma finrank_range_linearFunctional_eq_zero
    {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] ℝ)
    (hf : ∀ m : M, f m = 0) :
    Module.finrank ℝ (LinearMap.range f) = 0 := by
  have hbot : LinearMap.range f = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨m, rfl⟩
    exact hf m
  rw [hbot, finrank_bot]

private lemma finrank_range_linearFunctional_eq_one
    {M : Type*} [AddCommGroup M] [Module ℝ M] (f : M →ₗ[ℝ] ℝ)
    (hf : ∃ m : M, f m ≠ 0) :
    Module.finrank ℝ (LinearMap.range f) = 1 := by
  rcases hf with ⟨m, hm⟩
  have htop : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro r
    refine ⟨(r / f m) • m, ?_⟩
    simp [smul_eq_mul, div_mul_cancel₀ r hm]
  rw [htop, finrank_top, Module.finrank_self]

private lemma eigenvalueMultiplicity_eq_range_add_ker_evalAtVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    G.eigenvalueMultiplicity lam =
      Module.finrank ℝ (LinearMap.range (evalAtVertex G lam w)) +
        Module.finrank ℝ (LinearMap.ker (evalAtVertex G lam w)) := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity lam,
    ← LinearMap.finrank_range_add_finrank_ker (evalAtVertex G lam w)]

private lemma eigenvalueMultiplicity_deleteVertex_eq_range_add_ker
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    (deleteVertex G w).eigenvalueMultiplicity lam =
      Module.finrank ℝ (LinearMap.range (neighborSumFunctional G lam w)) +
        Module.finrank ℝ (LinearMap.ker (evalAtVertex G lam w)) := by
  rw [← (deleteVertex G w).finrank_eigenspace_eq_eigenvalueMultiplicity lam,
    ← LinearMap.finrank_range_add_finrank_ker (neighborSumFunctional G lam w),
    finrank_ker_evalAtVertex_eq_finrank_ker_neighborSumFunctional]

/-- Trichotomy of vertex deletion for eigenspaces and eigenvalue multiplicities:
- Either some eigenvector of `G` has a nonzero entry at `w`, in which case the neighbor-sum
  functional on `G - w` vanishes identically and `m(G - w, lam) + 1 = m(G, lam)`;
- Or some eigenvector of `G - w` has a nonzero neighbor sum at `w`, in which case every eigenvector
  of `G` vanishes at `w` and `m(G - w, lam) = m(G, lam) + 1`;
- Or both functionals vanish identically and `m(G - w, lam) = m(G, lam)`. -/
theorem deleteVertex_multiplicity_cases
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    ((∃ x ∈ G.eigenspace lam, x w ≠ 0) ∧
        (∀ y ∈ (deleteVertex G w).eigenspace lam,
          ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y u = 0) ∧
        (deleteVertex G w).eigenvalueMultiplicity lam + 1 = G.eigenvalueMultiplicity lam) ∨
      ((∃ y ∈ (deleteVertex G w).eigenspace lam,
          ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y u ≠ 0) ∧
        (∀ x ∈ G.eigenspace lam, x w = 0) ∧
        (deleteVertex G w).eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam + 1) ∨
      ((∀ x ∈ G.eigenspace lam, x w = 0) ∧
        (∀ y ∈ (deleteVertex G w).eigenspace lam,
          ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y u = 0) ∧
        (deleteVertex G w).eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam) := by
  have hG := eigenvalueMultiplicity_eq_range_add_ker_evalAtVertex G lam w
  have hGw := eigenvalueMultiplicity_deleteVertex_eq_range_add_ker G lam w
  by_cases hex : ∃ x : G.eigenspace lam, evalAtVertex G lam w x ≠ 0
  · left
    rcases hex with ⟨x, hx⟩
    have hy0 : ∀ y : (deleteVertex G w).eigenspace lam, neighborSumFunctional G lam w y = 0 := by
      intro y
      have horth := evalAtVertex_mul_neighborSumFunctional_eq_zero G lam w x y
      exact (mul_eq_zero.mp horth).resolve_left hx
    have hr1 : Module.finrank ℝ (LinearMap.range (evalAtVertex G lam w)) = 1 :=
      finrank_range_linearFunctional_eq_one _ ⟨x, hx⟩
    have hr2 : Module.finrank ℝ (LinearMap.range (neighborSumFunctional G lam w)) = 0 :=
      finrank_range_linearFunctional_eq_zero _ hy0
    refine ⟨⟨x.1, x.2, hx⟩, fun y hy ↦ hy0 ⟨y, hy⟩, by omega⟩
  · push Not at hex
    have hr1 : Module.finrank ℝ (LinearMap.range (evalAtVertex G lam w)) = 0 :=
      finrank_range_linearFunctional_eq_zero _ hex
    by_cases hey : ∃ y : (deleteVertex G w).eigenspace lam, neighborSumFunctional G lam w y ≠ 0
    · right
      left
      rcases hey with ⟨y, hy⟩
      have hr2 : Module.finrank ℝ (LinearMap.range (neighborSumFunctional G lam w)) = 1 :=
        finrank_range_linearFunctional_eq_one _ ⟨y, hy⟩
      refine ⟨⟨y.1, y.2, hy⟩, fun x hx ↦ hex ⟨x, hx⟩, by omega⟩
    · right
      right
      push Not at hey
      have hr2 : Module.finrank ℝ (LinearMap.range (neighborSumFunctional G lam w)) = 0 :=
        finrank_range_linearFunctional_eq_zero _ hey
      refine ⟨fun x hx ↦ hex ⟨x, hx⟩, fun y hy ↦ hey ⟨y, hy⟩, by omega⟩

/-- Cauchy interlacing lower/upper bound: `m(G, lam) ≤ m(G - w, lam) + 1`. -/
theorem eigenvalueMultiplicity_le_deleteVertex_add_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    G.eigenvalueMultiplicity lam ≤ (deleteVertex G w).eigenvalueMultiplicity lam + 1 := by
  rcases deleteVertex_multiplicity_cases G lam w with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- Cauchy interlacing upper bound: `m(G - w, lam) ≤ m(G, lam) + 1`. -/
theorem eigenvalueMultiplicity_deleteVertex_le_add_one
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    (deleteVertex G w).eigenvalueMultiplicity lam ≤ G.eigenvalueMultiplicity lam + 1 := by
  rcases deleteVertex_multiplicity_cases G lam w with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

/-- Down-interlacing characterization: `m(G - w, lam) + 1 = m(G, lam)` if and only if some
eigenvector of `G` for `lam` is nonzero at `w`. -/
theorem eigenvalueMultiplicity_deleteVertex_add_one_eq_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    (deleteVertex G w).eigenvalueMultiplicity lam + 1 = G.eigenvalueMultiplicity lam ↔
      ∃ x ∈ G.eigenspace lam, x w ≠ 0 := by
  rcases deleteVertex_multiplicity_cases G lam w with
    ⟨hex, _, h⟩ | ⟨_, hne, h⟩ | ⟨hne, _, h⟩
  · exact ⟨fun _ ↦ hex, fun _ ↦ h⟩
  · refine ⟨fun h1 ↦ (by omega : False).elim, fun ⟨x, hx, hxw⟩ ↦ (hxw (hne x hx)).elim⟩
  · refine ⟨fun h1 ↦ (by omega : False).elim, fun ⟨x, hx, hxw⟩ ↦ (hxw (hne x hx)).elim⟩

/-- Up-interlacing characterization: `m(G - w, lam) = m(G, lam) + 1` if and only if some
eigenvector of `G - w` for `lam` has a nonzero sum over the neighbors of `w`. -/
theorem eigenvalueMultiplicity_deleteVertex_eq_add_one_iff
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) (w : V) :
    (deleteVertex G w).eigenvalueMultiplicity lam = G.eigenvalueMultiplicity lam + 1 ↔
      ∃ y ∈ (deleteVertex G w).eigenspace lam,
        ∑ u : {v : V // v ≠ w} with G.Adj w u.1, y u ≠ 0 := by
  rcases deleteVertex_multiplicity_cases G lam w with
    ⟨_, hne, h⟩ | ⟨hey, _, h⟩ | ⟨_, hne, h⟩
  · refine ⟨fun h1 ↦ (by omega : False).elim, fun ⟨y, hy, hys⟩ ↦ (hys (hne y hy)).elim⟩
  · exact ⟨fun _ ↦ hey, fun _ ↦ h⟩
  · refine ⟨fun h1 ↦ (by omega : False).elim, fun ⟨y, hy, hys⟩ ↦ (hys (hne y hy)).elim⟩

end VertexDeletionInterlacing

/-! ### 3. Lemma 2.2: Vertex Deletion in Trees -/

section Lemma2_2

variable {V : Type u}

/-- Every connected component of `deleteVertex T w` for a tree `T` is itself a tree. -/
theorem isTree_connectedComponent_deleteVertex
    {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    C.toSimpleGraph.IsTree := by
  have hacyc : (deleteVertex T w).IsAcyclic := by
    rw [deleteVertex_def]
    exact hT.isAcyclic.induce {v : V | v ≠ w}
  exact hacyc.isTree_connectedComponent C

private lemma exists_neighbor_in_component_aux
    {T : SimpleGraph V} {w : V}
    (C : (deleteVertex T w).ConnectedComponent) :
    ∀ {a : V} (_ : T.Walk a w) (ha : a ≠ w), ⟨a, ha⟩ ∈ C →
      ∃ u : C, T.Adj w u.1.1
  | _, .nil, ha, _ => (ha rfl).elim
  | a, .cons (v := b) hadj q, ha, haC => by
      by_cases hb : b = w
      · subst hb
        exact ⟨⟨⟨a, ha⟩, haC⟩, hadj.symm⟩
      · have hadj' : (deleteVertex T w).Adj ⟨a, ha⟩ ⟨b, hb⟩ :=
          (deleteVertex_adj T w ⟨a, ha⟩ ⟨b, hb⟩).mpr hadj
        have hbC : ⟨b, hb⟩ ∈ C := C.mem_supp_of_adj_mem_supp haC hadj'
        exact exists_neighbor_in_component_aux C q hb hbC

private lemma walk_support_head {G : SimpleGraph V} {x y : V} (r : G.Walk x y) :
    r.support = x :: r.support.tail := by
  cases r <;> rfl

/-- In a tree `T`, for any vertex `w` and any connected component `C` of `deleteVertex T w`, `w` has
a unique neighbor in `C` (`p-2-0325.tex:367-368`). -/
theorem existsUnique_neighbor_in_component_of_isTree
    {T : SimpleGraph V} (hT : T.IsTree) (w : V)
    (C : (deleteVertex T w).ConnectedComponent) :
    ∃! u : C, T.Adj w u.1.1 := by
  obtain ⟨⟨⟨a, ha⟩, haC⟩⟩ := C.connected_toSimpleGraph.nonempty
  obtain ⟨p⟩ := hT.connected.preconnected a w
  obtain ⟨u, hu⟩ := exists_neighbor_in_component_aux C p ha haC
  refine ⟨u, hu, fun u' hu' ↦ ?_⟩
  obtain ⟨q, hq⟩ := (C.reachable_of_mem_supp u'.2 u.2).exists_isPath
  let f : deleteVertex T w ↪g T :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_rel_iff' := by
        intro x y
        exact (deleteVertex_adj T w x y).symm }
  have hqf : (q.map f.toHom).IsPath := hq.map f.injective
  have hw_not_mem : w ∉ (q.map f.toHom).support := by
    rw [Walk.support_map]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨x, _, hxw⟩
    exact x.2 hxw
  let P₁ : T.Path w u.1.1 := ⟨Walk.cons hu' (q.map f.toHom), hqf.cons hw_not_mem⟩
  let P₂ : T.Path w u.1.1 := Path.singleton hu
  have hP : P₁.1 = P₂.1 :=
    congrArg Subtype.val ((hT.isAcyclic.subsingleton_path w u.1.1).elim P₁ P₂)
  have hsupp : P₁.1.support = P₂.1.support := congrArg Walk.support hP
  simp only [P₁, P₂, Path.singleton, Walk.support_cons, Walk.support_nil] at hsupp
  rw [walk_support_head (q.map f.toHom)] at hsupp
  have hval : u'.1.1 = u.1.1 := (List.cons.inj (List.cons.inj hsupp).2).1
  exact Subtype.ext (Subtype.ext hval)

variable [Fintype V] [DecidableEq V]

private lemma exists_neighborSum_ne_zero_iff_exists_component_of_isTree
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (lam : ℝ) (w : V) :
    (∃ y ∈ (deleteVertex T w).eigenspace lam,
        ∑ u : {v : V // v ≠ w} with T.Adj w u.1, y u ≠ 0) ↔
      ∃ (C : (deleteVertex T w).ConnectedComponent) (u : C),
        T.Adj w u.1.1 ∧ ∃ z ∈ C.toSimpleGraph.eigenspace lam, z u ≠ 0 := by
  classical
  constructor
  · rintro ⟨y, hy, hysum⟩
    obtain ⟨u₀, hu₀, hyu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hysum
    rw [Finset.mem_filter] at hu₀
    let C : (deleteVertex T w).ConnectedComponent := (deleteVertex T w).connectedComponentMk u₀
    let u : C := ⟨u₀, ConnectedComponent.connectedComponentMk_mem⟩
    refine ⟨C, u, hu₀.2, fun a : C ↦ y a.1, ?_, hyu₀⟩
    exact (mem_eigenspace_iff_forall_connectedComponent (deleteVertex T w) lam y).mp hy C
  · rintro ⟨C, u, hadj, z, hz, hzu⟩
    let y : {v : V // v ≠ w} → ℝ := fun x ↦ if hx : x ∈ C then z ⟨x, hx⟩ else 0
    have hy : y ∈ (deleteVertex T w).eigenspace lam := by
      rw [mem_eigenspace_iff_forall_connectedComponent]
      intro C'
      by_cases hC' : C' = C
      · subst hC'
        have heq : (fun a : C' ↦ y a.1) = z := by
          ext a
          change (if hx : a.1 ∈ C' then z ⟨a.1, hx⟩ else 0) = z a
          split_ifs with hx
          · rfl
          · exact (hx a.2).elim
        rw [heq]
        exact hz
      · have heq : (fun a : C' ↦ y a.1) = 0 := by
          ext a
          change (if hx : a.1 ∈ C then z ⟨a.1, hx⟩ else 0) = 0
          split_ifs with haC
          · exfalso
            apply hC'
            rw [← (C'.mem_supp_iff a.1).mp a.2, (C.mem_supp_iff a.1).mp haC]
          · rfl
        rw [heq]
        exact Submodule.zero_mem _
    refine ⟨y, hy, ?_⟩
    obtain ⟨u₁, hu₁, hunique⟩ := existsUnique_neighbor_in_component_of_isTree hT w C
    have hu_eq : u = u₁ := hunique u hadj
    have hsum : (∑ v : {v : V // v ≠ w} with T.Adj w v.1, y v) = y u.1 := by
      refine Finset.sum_eq_single u.1 ?_ ?_
      · intro v hv hvu
        rw [Finset.mem_filter] at hv
        change (if hx : v ∈ C then z ⟨v, hx⟩ else 0) = 0
        split_ifs with hvC
        · have hv_eq : (⟨v, hvC⟩ : C) = u := by
            rw [hunique ⟨v, hvC⟩ hv.2, hu_eq]
          exact (hvu (congrArg Subtype.val hv_eq)).elim
        · rfl
      · intro hu_not_mem
        rw [Finset.mem_filter] at hu_not_mem
        exact (hu_not_mem ⟨Finset.mem_univ _, hadj⟩).elim
    rw [hsum]
    change (if hx : u.1 ∈ C then z ⟨u.1, hx⟩ else 0) ≠ 0
    split_ifs with hx
    · exact hzu
    · exact (hx u.2).elim

/-- **Lemma 2.2** (`\label{2.2}`, `p-2-0325.tex:366-368`, addition form):
For a tree `T`, a vertex `w` of `T`, and `lam : ℝ`, we have
`m(T - w, lam) = m(T, lam) + 1` if and only if there is a connected component `C` of `T - w` and a
neighbor `u : C` of `w` in `C` such that `m(C - u, lam) + 1 = m(C, lam)`. -/
theorem lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) (lam : ℝ) :
    (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ↔
      ∃ (C : (deleteVertex T w).ConnectedComponent) (u : C),
        T.Adj w u.1.1 ∧
          (deleteVertex C.toSimpleGraph u).eigenvalueMultiplicity lam + 1 =
            C.toSimpleGraph.eigenvalueMultiplicity lam := by
  rw [eigenvalueMultiplicity_deleteVertex_eq_add_one_iff T lam w,
    exists_neighborSum_ne_zero_iff_exists_component_of_isTree hT lam w]
  refine exists_congr fun C ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
  exact (eigenvalueMultiplicity_deleteVertex_add_one_eq_iff C.toSimpleGraph lam u).symm

/-- **Lemma 2.2** (`\label{2.2}`, `p-2-0325.tex:366-368`, subtraction form):
For a tree `T` with vertex `w`, `m(T - w, lam) = m(T, lam) + 1` if and only if there is a connected
component `C` of `T - w` with `lam` as an eigenvalue of `C` (`0 < m(C, lam)`) and
`m(C - u, lam) = m(C, lam) - 1`, where `u` is the unique neighbor of `w` lying in `C`. -/
theorem lemma2_2
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) (lam : ℝ) :
    (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ↔
      ∃ (C : (deleteVertex T w).ConnectedComponent) (u : C),
        T.Adj w u.1.1 ∧
          (∀ u' : C, T.Adj w u'.1.1 → u' = u) ∧
          IsEigenvalue C.toSimpleGraph lam ∧
          (deleteVertex C.toSimpleGraph u).eigenvalueMultiplicity lam =
            C.toSimpleGraph.eigenvalueMultiplicity lam - 1 := by
  rw [lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff hT w lam]
  refine exists_congr fun C ↦ exists_congr fun u ↦ ?_
  rw [isEigenvalue_iff_pos_eigenvalueMultiplicity]
  obtain ⟨u₀, hu₀, hunique⟩ := existsUnique_neighbor_in_component_of_isTree hT w C
  constructor
  · rintro ⟨hadj, hmult⟩
    have hu : u = u₀ := hunique u hadj
    refine ⟨hadj, fun u' hu' ↦ (hunique u' hu').trans hu.symm, by omega, by omega⟩
  · rintro ⟨hadj, _, hpos, hsub⟩
    exact ⟨hadj, by omega⟩

/-- Branch-attachment corollary of Lemma 2.2: if some connected component `C₁` of `T - w` with
attachment neighbor `u₁ : C₁` (`T.Adj w u₁.1.1`) satisfies `m(C₁ - u₁, lam) + 1 = m(C₁, lam)`, then
`m(T - w, lam) = m(T, lam) + 1` and `m(T, lam) = (∑ C, m(C, lam)) - 1`. -/
theorem eigenvalueMultiplicity_eq_sum_connectedComponent_sub_one_of_branch
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (w : V) (lam : ℝ)
    (C₁ : (deleteVertex T w).ConnectedComponent) (u₁ : C₁) (hadj : T.Adj w u₁.1.1)
    (hbranch :
      (deleteVertex C₁.toSimpleGraph u₁).eigenvalueMultiplicity lam + 1 =
        C₁.toSimpleGraph.eigenvalueMultiplicity lam) :
    (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 ∧
      T.eigenvalueMultiplicity lam =
        (∑ C : (deleteVertex T w).ConnectedComponent,
          C.toSimpleGraph.eigenvalueMultiplicity lam) - 1 := by
  have h1 : (deleteVertex T w).eigenvalueMultiplicity lam = T.eigenvalueMultiplicity lam + 1 :=
    (lemma2_2_eigenvalueMultiplicity_deleteVertex_eq_add_one_iff hT w lam).mpr
      ⟨C₁, u₁, hadj, hbranch⟩
  have hsum := eigenvalueMultiplicity_eq_sum_connectedComponent (deleteVertex T w) lam
  exact ⟨h1, by omega⟩

end Lemma2_2

end Papers.arxiv_2403_17715
