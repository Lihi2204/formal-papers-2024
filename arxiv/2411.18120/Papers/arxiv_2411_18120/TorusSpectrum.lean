module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. D. Mednykh, I. A. Mednykh, G. K.
   Sokolova, "One can hear a discrete rectangular torus", arXiv:2411.18120 (v1),
   https://arxiv.org/abs/2411.18120v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18120.CycleSpectrum
public import Papers.arxiv_2411_18120.DiscreteTorus

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Heat-Kernel Theta Function and Spectrum of Discrete Rectangular Tori

Formalization of Sections 2.1, 2.3, and 2.5 of A. D. Mednykh, I. A. Mednykh, and G. K. Sokolova,
"One can hear a discrete rectangular torus" (`arXiv:2411.18120v1`):

1. **Laplacian decomposition and theta-function spectral uniqueness
   (`isospectral_iff_thetaSeries_eq`, Lemma 1)**:
   - On any loopless finite-edge multigraph `G`, `L(G) = D(G) - A(G)`
     (`lapMatrix_eq_degMatrix_sub_adjMatrix`).
   - Two finite multigraphs `G₁` and `G₂` are isospectral if and only if
     `G₁.thetaSeries t = G₂.thetaSeries t` for all `t : ℝ`.
2. **Kronecker-sum action and box-product spectral laws (`boxProd_kronSum`,
   `thetaSeries_boxProd`, `algebraicConnectivity_boxProd`, Lemma 2)**:
   - For any finite multigraphs `G₁` and `G₂`, the combinatorial Laplacian `L(G₁ □ G₂)` acts as the
     Kronecker sum of `L(G₁)` and `L(G₂)`, giving multiplicative heat-kernel theta series
     `Θ_{G₁ □ G₂}(t) = Θ_{G₁}(t) * Θ_{G₂}(t)` and Fiedler's algebraic connectivity law
     `a(G₁ □ G₂) = min a(G₁) a(G₂)` whenever `|V(G₁)| ≥ 2` and `|V(G₂)| ≥ 2`.
3. **Spectrum, theta function, and algebraic connectivity of discrete tori**:
   - Characteristic and signed Laplacian polynomial factorizations (`charpoly_discreteTorus`,
     `laplacianPoly_discreteTorus`), multiplicative theta series
     `thetaSeries_discreteTorus_eq_prod`, and explicit trigonometric expansion
     `thetaSeries_discreteTorus`.
   - Algebraic connectivity formula `algebraicConnectivity_discreteTorus_succ`: for a sorted
     torus `T_{m₁,...,m_p}` with `1 < m₁ ≤ ... ≤ m_p`, `a(T) = 4 * sin²(π / m_p)`.

## Main declarations

* `Papers.arxiv_2411_18120.lapMatrix_eq_degMatrix_sub_adjMatrix`,
  `Papers.arxiv_2411_18120.isospectral_iff_thetaSeries_eq` (Lemma `\ref{isolemma}`).
* `Papers.arxiv_2411_18120.boxProd_kronSum`,
  `Papers.arxiv_2411_18120.charpoly_boxProd`,
  `Papers.arxiv_2411_18120.thetaSeries_boxProd` (Lemma `\ref{thetalemma}`),
  `Papers.arxiv_2411_18120.algebraicConnectivity_boxProd`.
* `Papers.arxiv_2411_18120.charpoly_discreteTorus`,
  `Papers.arxiv_2411_18120.laplacianPoly_discreteTorus`,
  `Papers.arxiv_2411_18120.thetaSeries_discreteTorus_eq_prod`,
  `Papers.arxiv_2411_18120.thetaSeries_discreteTorus`,
  `Papers.arxiv_2411_18120.algebraicConnectivity_discreteTorus_eq_inf`,
  `Papers.arxiv_2411_18120.algebraicConnectivity_discreteTorus_succ`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Graph Matrix Polynomial

namespace Papers.arxiv_2411_18120

/-! ### 1. Laplacian Decomposition and Theta Function (Section 2.1 & Lemma 1) -/

/-- **Section 2.1 (`L(G) = D(G) - A(G)`)**: On any loopless finite-edge multigraph `G`, the
combinatorial Laplacian `G.lapMatrix` equals `D(G) - A(G)`, where `D(G)` is the diagonal valency
matrix (`d_{v, v} = G.degree v`) and `A(G)` is the edge-multiplicity adjacency matrix
(`a_{u, v} = {e | G.IsLink e u v}.ncard`). -/
theorem lapMatrix_eq_degMatrix_sub_adjMatrix {α β : Type*} (G : Graph α β)
    [DecidableEq V(G)] [Finite E(G)] [G.Loopless] :
    G.lapMatrix =
      Matrix.diagonal (fun v : V(G) ↦ (G.degree v.1 : ℝ)) -
        Matrix.of (fun u v : V(G) ↦ ({e | G.IsLink e u.1 v.1}.ncard : ℝ)) := by
  ext u v
  rw [Matrix.sub_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    rw [G.lapMatrix_apply_self_of_loopless u, Matrix.diagonal_apply_eq]
    have hloop : G.loopSet u.1 = ∅ := by
      ext e
      simp only [Graph.mem_loopSet, Set.mem_empty_iff_false, iff_false]
      exact G.not_isLoopAt e u.1
    have hdeg : G.degree u.1 = G.incidenceCount u.1 := by
      rw [G.degree_eq_ncard_add_ncard_of_finite u.1, hloop, Set.ncard_empty, add_zero,
        G.incidenceCount_def]
    have hself : {e | G.IsLink e u.1 u.1} = ∅ := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact G.not_isLoopAt e u.1
    rw [hdeg, hself, Set.ncard_empty, Nat.cast_zero, sub_zero]
  · rw [G.lapMatrix_apply_of_ne huv, Matrix.diagonal_apply_ne _ huv, zero_sub]

/-- **Lemma 1 (`\label{isolemma}`, Section 2.3)**: Two finite multigraphs `G₁` and `G₂` are
isospectral if and only if `G₁.thetaSeries t = G₂.thetaSeries t` for all `t : ℝ`. -/
theorem isospectral_iff_thetaSeries_eq {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) [Fintype V(G₁)] (G₂ : Graph α₂ β₂) [Fintype V(G₂)] :
    G₁.Isospectral G₂ ↔ ∀ t : ℝ, G₁.thetaSeries t = G₂.thetaSeries t :=
  Graph.isospectral_iff_thetaSeries_eq G₁ G₂

/-! ### 2. Kronecker-Sum Action and Theta Multiplicativity on Box Products (Lemma 2) -/

/-- For any two finite multigraphs `G₁` and `G₂`, the combinatorial Laplacian `(G₁ □ G₂).lapMatrix`
acts on product vectors `u ⊗ w` along `Graph.boxProdVertexEquiv G₁ G₂` as the Kronecker sum
`L(G₁) ⊗ I + I ⊗ L(G₂)`. -/
theorem boxProd_kronSum {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Finite E(G₁)] [Fintype V(G₂)] [Finite E(G₂)]
    (u : V(G₁) → ℝ) (w : V(G₂) → ℝ) (x₁ : V(G₁)) (x₂ : V(G₂)) :
    ((G₁ □ G₂).lapMatrix *ᵥ
        (fun v ↦ u (Graph.boxProdVertexEquiv G₁ G₂ v).1 *
          w (Graph.boxProdVertexEquiv G₁ G₂ v).2))
        ((Graph.boxProdVertexEquiv G₁ G₂).symm (x₁, x₂)) =
      (G₁.lapMatrix *ᵥ u) x₁ * w x₂ + u x₁ * (G₂.lapMatrix *ᵥ w) x₂ := by
  classical
  let _ : Fintype E(G₁ □ G₂) := Fintype.ofFinite E(G₁ □ G₂)
  let e := Graph.boxProdVertexEquiv G₁ G₂
  let f : V(G₁ □ G₂) → ℝ := fun v ↦ u (e v).1 * w (e v).2
  change ((G₁ □ G₂).lapMatrix *ᵥ f) (e.symm (x₁, x₂)) = _
  rw [(G₁ □ G₂).lapMatrix_mulVec_apply f (e.symm (x₁, x₂)),
    ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ y₁ : V(G₁), ∀ y₂ : V(G₂),
      ({e₀ | (G₁ □ G₂).IsLink e₀ (e.symm (x₁, x₂)).1 (e.symm (y₁, y₂)).1}.ncard : ℝ) *
          (f (e.symm (x₁, x₂)) - f (e.symm (y₁, y₂))) =
        (if x₂ = y₂ then
          ({e₁ | G₁.IsLink e₁ x₁.1 y₁.1}.ncard : ℝ) * (u x₁ - u y₁) * w x₂ else 0) +
        (if x₁ = y₁ then
          u x₁ * (({e₂ | G₂.IsLink e₂ x₂.1 y₂.1}.ncard : ℝ) * (w x₂ - w y₂)) else 0) := by
    intro y₁ y₂
    let S : Set ((β₁ × α₂) ⊕ (α₁ × β₂)) :=
      {e₀ | (G₁ □ G₂).IsLink e₀ (x₁.1, x₂.1) (y₁.1, y₂.1)}
    let S₁ : Set ((β₁ × α₂) ⊕ (α₁ × β₂)) :=
      {e₀ | ∃ e₁, e₀ = Sum.inl (e₁, x₂.1) ∧ G₁.IsLink e₁ x₁.1 y₁.1 ∧ x₂ = y₂}
    let S₂ : Set ((β₁ × α₂) ⊕ (α₁ × β₂)) :=
      {e₀ | ∃ e₂, e₀ = Sum.inr (x₁.1, e₂) ∧ x₁ = y₁ ∧ G₂.IsLink e₂ x₂.1 y₂.1}
    have hSub : S ⊆ E(G₁ □ G₂) := fun e₀ he₀ ↦ he₀.edge_mem
    have hFinS : S.Finite := (Set.toFinite E(G₁ □ G₂)).subset hSub
    have hS_eq : S = S₁ ∪ S₂ := by
      ext e₀
      simp only [S, S₁, S₂, Set.mem_union, Set.mem_ofPred_eq]
      rcases e₀ with ⟨e₁, b⟩ | ⟨a, e₂⟩
      · rw [Graph.boxProd_isLink_inl]
        refine ⟨fun ⟨h2, h3, _, h1⟩ ↦ ?_, ?_⟩
        · dsimp only at h1 h2 h3
          exact Or.inl ⟨e₁, by rw [h2], h1, Subtype.ext (h2.trans h3.symm)⟩
        · rintro (⟨e₁', h_eq, h1, rfl⟩ | ⟨e₂', h_eq, _⟩)
          · cases h_eq
            exact ⟨rfl, rfl, x₂.2, h1⟩
          · cases h_eq
      · rw [Graph.boxProd_isLink_inr]
        refine ⟨fun ⟨h1, h2, _, h4⟩ ↦ ?_, ?_⟩
        · dsimp only at h1 h2 h4
          exact Or.inr ⟨e₂, by rw [h1], Subtype.ext (h1.trans h2.symm), h4⟩
        · rintro (⟨e₁', h_eq, _⟩ | ⟨e₂', h_eq, rfl, h4⟩)
          · cases h_eq
          · cases h_eq
            exact ⟨rfl, rfl, x₁.2, h4⟩
    have hDisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun e₀ h1 h2 ↦ by
      rcases h1 with ⟨_, rfl, _⟩; rcases h2 with ⟨_, h_eq, _⟩; cases h_eq
    have hFin₁ : S₁.Finite := hFinS.subset (hS_eq ▸ Set.subset_union_left)
    have hFin₂ : S₂.Finite := hFinS.subset (hS_eq ▸ Set.subset_union_right)
    have hncard : (S.ncard : ℝ) = (S₁.ncard : ℝ) + (S₂.ncard : ℝ) := by
      rw [hS_eq, Set.ncard_union_eq hDisj hFin₁ hFin₂, Nat.cast_add]
    have hnc₁ : (S₁.ncard : ℝ) =
        if x₂ = y₂ then ({e₁ | G₁.IsLink e₁ x₁.1 y₁.1}.ncard : ℝ) else 0 := by
      by_cases hx2 : x₂ = y₂
      · subst hx2
        have himg : S₁ = (fun e₁ : β₁ ↦ Sum.inl (e₁, x₂.1)) '' {e₁ | G₁.IsLink e₁ x₁.1 y₁.1} := by
          ext e₀; simp only [S₁, Set.mem_image, Set.mem_ofPred_eq]; tauto
        rw [himg, Set.ncard_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1),
          ite_eq_left rfl]
      · have hemp : S₁ = ∅ := by ext e₀; simp [S₁, hx2]
        rw [hemp, Set.ncard_empty, Nat.cast_zero, ite_eq_right hx2]
    have hnc₂ : (S₂.ncard : ℝ) =
        if x₁ = y₁ then ({e₂ | G₂.IsLink e₂ x₂.1 y₂.1}.ncard : ℝ) else 0 := by
      by_cases hx1 : x₁ = y₁
      · subst hx1
        have himg : S₂ = (fun e₂ : β₂ ↦ Sum.inr (x₁.1, e₂)) '' {e₂ | G₂.IsLink e₂ x₂.1 y₂.1} := by
          ext e₀; simp only [S₂, Set.mem_image, Set.mem_ofPred_eq]; tauto
        rw [himg, Set.ncard_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp (Sum.inr.inj h)).2),
          ite_eq_left rfl]
      · have hemp : S₂ = ∅ := by ext e₀; simp [S₂, hx1]
        rw [hemp, Set.ncard_empty, Nat.cast_zero, ite_eq_right hx1]
    have hf_eq : f (e.symm (x₁, x₂)) - f (e.symm (y₁, y₂)) =
        u x₁ * w x₂ - u y₁ * w y₂ := rfl
    change (S.ncard : ℝ) * (f (e.symm (x₁, x₂)) - f (e.symm (y₁, y₂))) = _
    rw [hf_eq, hncard, hnc₁, hnc₂, add_mul]
    congr 1
    · by_cases hx2 : x₂ = y₂
      · subst hx2; simp only [↓reduceIte]; ring
      · simp [hx2]
    · by_cases hx1 : x₁ = y₁
      · subst hx1; simp only [↓reduceIte]; ring
      · simp [hx1]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · have hswap :
        (∑ y₁ : V(G₁), ∑ y₂ : V(G₂),
          if x₂ = y₂ then ({e₁ | G₁.IsLink e₁ x₁.1 y₁.1}.ncard : ℝ) * (u x₁ - u y₁) * w x₂ else 0) =
        ∑ y₁ : V(G₁), ({e₁ | G₁.IsLink e₁ x₁.1 y₁.1}.ncard : ℝ) * (u x₁ - u y₁) * w x₂ := by
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      rw [Finset.sum_eq_single x₂ (fun y₂ _ hy₂ ↦ by simp [hy₂.symm]) (by simp)]
      simp
    rw [hswap, ← Finset.sum_mul, G₁.lapMatrix_mulVec_apply u x₁]
  · rw [Finset.sum_comm]
    have hswap :
        (∑ y₂ : V(G₂), ∑ y₁ : V(G₁),
          if x₁ = y₁ then
            u x₁ * (({e₂ | G₂.IsLink e₂ x₂.1 y₂.1}.ncard : ℝ) * (w x₂ - w y₂))
          else 0) =
        ∑ y₂ : V(G₂), u x₁ * (({e₂ | G₂.IsLink e₂ x₂.1 y₂.1}.ncard : ℝ) * (w x₂ - w y₂)) := by
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [Finset.sum_eq_single x₁ (fun y₁ _ hy₁ ↦ by simp [hy₁.symm]) (by simp)]
      simp
    rw [hswap, ← Finset.mul_sum, G₂.lapMatrix_mulVec_apply w x₂]

/-- Characteristic polynomial factorization for the Cartesian box product of two finite
multigraphs `G₁` and `G₂`. -/
theorem charpoly_boxProd {α₁ β₁ α₂ β₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Finite E(G₁)]
    [Fintype V(G₂)] [Finite E(G₂)] :
    (G₁ □ G₂).lapMatrix.charpoly =
      ∏ p : V(G₁) × V(G₂),
        (Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues p.1 +
            G₂.isHermitian_lapMatrix.eigenvalues p.2)) :=
  Graph.charpoly_eq_prod_add_of_kronSum (Graph.boxProdVertexEquiv G₁ G₂) (boxProd_kronSum G₁ G₂)

/-- **Lemma 2 (`\label{thetalemma}`, Section 2.3)**: For any two finite multigraphs `G₁` and `G₂`,
the heat-kernel theta function of `G₁ □ G₂` satisfies
`(G₁ □ G₂).thetaSeries t = G₁.thetaSeries t * G₂.thetaSeries t`. -/
theorem thetaSeries_boxProd {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Finite E(G₁)] [Fintype V(G₂)] [Finite E(G₂)] (t : ℝ) :
    (G₁ □ G₂).thetaSeries t = G₁.thetaSeries t * G₂.thetaSeries t :=
  Graph.thetaSeries_eq_mul_of_kronSum (Graph.boxProdVertexEquiv G₁ G₂) (boxProd_kronSum G₁ G₂) t

/-- **Fiedler's Product Formula (Section 2.5)**: For any two finite multigraphs `G₁` and `G₂` with
at least two vertices each,
`(G₁ □ G₂).algebraicConnectivity = min G₁.algebraicConnectivity G₂.algebraicConnectivity`. -/
theorem algebraicConnectivity_boxProd {α₁ β₁ α₂ β₂ : Type*}
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Finite E(G₁)] [Fintype V(G₂)] [Finite E(G₂)]
    (hcard₁ : 2 ≤ Fintype.card V(G₁)) (hcard₂ : 2 ≤ Fintype.card V(G₂)) :
    (G₁ □ G₂).algebraicConnectivity =
      min G₁.algebraicConnectivity G₂.algebraicConnectivity :=
  Graph.algebraicConnectivity_eq_min_of_kronSum (Graph.boxProdVertexEquiv G₁ G₂)
    (boxProd_kronSum G₁ G₂) hcard₁ hcard₂

/-! ### 3. Spectrum, Theta Series, and Algebraic Connectivity of Discrete Tori -/

private noncomputable instance instFintypeVertexSetNoEdgeSingleton :
    Fintype V(Graph.noEdge ({()} : Set Unit) Empty) :=
  Fintype.ofEquiv Unit
    { toFun := fun _ ↦ ⟨(), Set.mem_singleton ()⟩
      invFun := fun _ ↦ ()
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

private lemma thetaSeries_noEdge_singleton (t : ℝ) :
    (Graph.noEdge ({()} : Set Unit) Empty).thetaSeries t = 1 := by
  let U := Graph.noEdge ({()} : Set Unit) Empty
  have hcard : Fintype.card V(U) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨(), Set.mem_singleton ()⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext (Set.mem_singleton_iff.mp hx).symm⟩
  have h0 : U.ascLapEigenvalue ⟨0, by omega⟩ = 0 :=
    @Graph.ascLapEigenvalue_zero _ _ U _ _ ⟨⟨(), Set.mem_singleton ()⟩⟩
  rw [Graph.thetaSeries_def]
  refine (Fintype.sum_equiv (Fin.castOrderIso hcard).toEquiv _
    (fun _ : Fin 1 ↦ (1 : ℝ)) fun i ↦ ?_).trans (by simp)
  have hi : i = ⟨0, by omega⟩ := by ext; omega
  rw [hi, h0]
  simp

private lemma roots_prod_X_sub_C {κ : Type*} [Fintype κ] (g : κ → ℝ) :
    (∏ k : κ, (Polynomial.X - Polynomial.C (g k))).roots = Multiset.map g Finset.univ.val := by
  rw [Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private lemma multiset_roots_of_charpoly_eq_prod {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ι → ℝ)
    (hchar : A.charpoly = ∏ a : ι, (Polynomial.X - Polynomial.C (f a))) :
    Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map f Finset.univ.val := by
  have h1 : A.charpoly = ∏ v : n, (Polynomial.X - Polynomial.C (hA.eigenvalues v)) := by
    simpa using hA.charpoly_eq
  calc Multiset.map hA.eigenvalues Finset.univ.val
      = (∏ v : n, (Polynomial.X - Polynomial.C (hA.eigenvalues v))).roots :=
        (roots_prod_X_sub_C hA.eigenvalues).symm
    _ = A.charpoly.roots := by rw [← h1]
    _ = (∏ a : ι, (Polynomial.X - Polynomial.C (f a))).roots := by rw [hchar]
    _ = Multiset.map f Finset.univ.val := roots_prod_X_sub_C f

private lemma prod_X_sub_C_boxProd_of_charpoly {α₁ β₁ α₂ β₂ ι₁ ι₂ : Type*}
    [DecidableEq α₁] [DecidableEq α₂]
    (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    [Fintype V(G₁)] [Finite E(G₁)]
    [Fintype V(G₂)] [Finite E(G₂)]
    [Fintype ι₁] [Fintype ι₂]
    (f₁ : ι₁ → ℝ) (f₂ : ι₂ → ℝ)
    (h₁ : G₁.lapMatrix.charpoly = ∏ a₁ : ι₁, (Polynomial.X - Polynomial.C (f₁ a₁)))
    (h₂ : G₂.lapMatrix.charpoly = ∏ a₂ : ι₂, (Polynomial.X - Polynomial.C (f₂ a₂))) :
    (G₁ □ G₂).lapMatrix.charpoly =
      ∏ p : ι₁ × ι₂, (Polynomial.X - Polynomial.C (f₁ p.1 + f₂ p.2)) := by
  have hm₁ := multiset_roots_of_charpoly_eq_prod G₁.isHermitian_lapMatrix f₁ h₁
  have hm₂ := multiset_roots_of_charpoly_eq_prod G₂.isHermitian_lapMatrix f₂ h₂
  rw [charpoly_boxProd G₁ G₂, Fintype.prod_prod_type]
  have hstep₂ : ∀ v₁ : V(G₁),
      (∏ v₂ : V(G₂), (Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues v₁ +
            G₂.isHermitian_lapMatrix.eigenvalues v₂))) =
        ∏ a₂ : ι₂, (Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues v₁ + f₂ a₂)) := fun v₁ ↦ by
    simpa [Finset.prod_val, Multiset.map_map] using
      congrArg (fun s : Multiset ℝ ↦
        (s.map fun r ↦ Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues v₁ + r)).prod) hm₂
  simp_rw [hstep₂]
  have hstep₁ :
      (∏ v₁ : V(G₁), ∏ a₂ : ι₂, (Polynomial.X - Polynomial.C
          (G₁.isHermitian_lapMatrix.eigenvalues v₁ + f₂ a₂))) =
        ∏ a₁ : ι₁, ∏ a₂ : ι₂, (Polynomial.X - Polynomial.C (f₁ a₁ + f₂ a₂)) := by
    simpa [Finset.prod_val, Multiset.map_map] using
      congrArg (fun s : Multiset ℝ ↦
        (s.map fun r ↦ ∏ a₂ : ι₂, (Polynomial.X - Polynomial.C (r + f₂ a₂))).prod) hm₁
  rw [hstep₁]
  exact (Fintype.prod_prod_type fun p : ι₁ × ι₂ ↦
    Polynomial.X - Polynomial.C (f₁ p.1 + f₂ p.2)).symm

/-- Explicit Laplacian characteristic polynomial of `discreteTorus m` (`∀ i, 2 ≤ m i`,
Section 2.5): the Laplacian eigenvalues of `T_{m₁,...,m_p}` are given with multiplicity by all
sums `∑ i : Fin p, 4 * sin²(π j_i / m_i)` for `j : ∀ i : Fin p, Fin (m i)`. -/
theorem charpoly_discreteTorus :
    ∀ {p : ℕ} {m : Fin p → ℕ}, (∀ i, 2 ≤ m i) →
      (discreteTorus m).lapMatrix.charpoly =
        ∏ j : (∀ i : Fin p, Fin (m i)),
          (Polynomial.X - Polynomial.C
            (∑ i : Fin p, 4 * Real.sin (Real.pi * ((j i).val : ℝ) / (m i : ℝ)) ^ 2))
  | 0, m, _ => by
    have hcard : Fintype.card V(discreteTorus m) = 1 := by
      rw [fintype_card_vertexSet_discreteTorus, Fin.prod_univ_zero]
    have h0 : (discreteTorus m).ascLapEigenvalue ⟨0, by omega⟩ = 0 := by
      have _ : Nonempty V(discreteTorus m) := ⟨⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
      exact (discreteTorus m).ascLapEigenvalue_zero
    rw [(discreteTorus m).charpoly_lapMatrix_eq_prod_ascLapEigenvalue]
    have hlhs : (∏ i : Fin (Fintype.card V(discreteTorus m)),
        (Polynomial.X - Polynomial.C ((discreteTorus m).ascLapEigenvalue i))) = Polynomial.X := by
      refine (Fintype.prod_equiv (Fin.castOrderIso hcard).toEquiv _
        (fun _ : Fin 1 ↦ Polynomial.X) fun i ↦ ?_).trans (by simp)
      have hi : i = ⟨0, by omega⟩ := by ext; omega
      rw [hi, h0]; simp
    have hrhs : (∏ j : (∀ i : Fin 0, Fin (m i)),
        (Polynomial.X - Polynomial.C
          (∑ i : Fin 0, 4 * Real.sin (Real.pi * ((j i).val : ℝ) / (m i : ℝ)) ^ 2))) =
        Polynomial.X := by
      simp [Finset.univ_unique]
    rw [hlhs, hrhs]
  | p + 1, m, hm => by
    have Φ := discreteTorusSuccIso m
    rw [Φ.lapMatrix_conj,
      prod_X_sub_C_boxProd_of_charpoly (discreteTorus (Fin.init m))
        (cycleMultigraph (m (Fin.last p)))
        (fun j : (∀ i : Fin p, Fin (Fin.init m i)) ↦
          ∑ i : Fin p, 4 * Real.sin (Real.pi * ((j i).val : ℝ) / (Fin.init m i : ℝ)) ^ 2)
        (fun j_last : Fin (m (Fin.last p)) ↦
          4 * Real.sin (Real.pi * (j_last.val : ℝ) / (m (Fin.last p) : ℝ)) ^ 2)
        (charpoly_discreteTorus fun i ↦ hm i.castSucc)
        (charpoly_cycleMultigraph (hm (Fin.last p)))]
    let e : ((∀ i : Fin p, Fin (Fin.init m i)) × Fin (m (Fin.last p))) ≃
        (∀ i : Fin (p + 1), Fin (m i)) :=
      { toFun := fun q ↦ Fin.snoc (α := fun k ↦ Fin (m k)) q.1 q.2
        invFun := fun j ↦ (Fin.init j, j (Fin.last p))
        left_inv := fun ⟨q₁, q₂⟩ ↦ Prod.ext
          (funext fun i ↦ Fin.snoc_castSucc (α := fun k ↦ Fin (m k)) q₂ q₁ i)
          (Fin.snoc_last (α := fun k ↦ Fin (m k)) q₂ q₁)
        right_inv := fun j ↦ funext fun i ↦ by
          induction i using Fin.lastCases <;> simp [Fin.init] }
    refine Fintype.prod_equiv e _ _ fun ⟨q₁, q₂⟩ ↦ ?_
    have he_cast : ∀ i : Fin p, (e (q₁, q₂) i.castSucc).val = (q₁ i).val := fun i ↦
      congrArg Fin.val (Fin.snoc_castSucc (α := fun k ↦ Fin (m k)) q₂ q₁ i)
    have he_last : (e (q₁, q₂) (Fin.last p)).val = q₂.val :=
      congrArg Fin.val (Fin.snoc_last (α := fun k ↦ Fin (m k)) q₂ q₁)
    congr 2
    rw [Fin.sum_univ_castSucc, he_last]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he_cast i]
    rfl

/-- Signed Laplacian polynomial `χ(T, λ) = det (L(T) - λ I)` of `discreteTorus m`
(`∀ i, 2 ≤ m i`, Sections 2.1 & 2.5):
`χ(T, X) = ∏ j : (∀ i : Fin p, Fin (m i)), (C (∑ i, 4 * sin²(π j_i / m_i)) - X)`. -/
theorem laplacianPoly_discreteTorus {p : ℕ} {m : Fin p → ℕ} (hm : ∀ i, 2 ≤ m i) :
    (discreteTorus m).laplacianPoly =
      ∏ j : (∀ i : Fin p, Fin (m i)),
        (Polynomial.C
          (∑ i : Fin p, 4 * Real.sin (Real.pi * ((j i).val : ℝ) / (m i : ℝ)) ^ 2) -
            Polynomial.X) := by
  rw [Graph.laplacianPoly_eq_neg_one_pow_mul_charpoly, fintype_card_vertexSet_discreteTorus,
    charpoly_discreteTorus hm]
  have hcard : Fintype.card (∀ i : Fin p, Fin (m i)) = ∏ i : Fin p, m i := by
    simp
  have hneg : (-1 : ℝ[X]) ^ (∏ i : Fin p, m i) =
      ∏ _j : (∀ i : Fin p, Fin (m i)), (-1 : ℝ[X]) := by
    rw [Finset.prod_const, Finset.card_univ, hcard]
  rw [hneg, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Multiplicative factorization of the heat-kernel theta function of a discrete rectangular torus:
`(discreteTorus m).thetaSeries t = ∏ i : Fin p, (cycleMultigraph (m i)).thetaSeries t`. -/
theorem thetaSeries_discreteTorus_eq_prod :
    ∀ {p : ℕ} (m : Fin p → ℕ) (t : ℝ),
      (discreteTorus m).thetaSeries t = ∏ i : Fin p, (cycleMultigraph (m i)).thetaSeries t
  | 0, m, t => by
    have Φ : discreteTorus m ≃g Graph.noEdge ({()} : Set Unit) Empty :=
      Graph.piBoxProdFinZeroIso (fun i : Fin 0 ↦ cycleMultigraph (m i))
    have hiso : (discreteTorus m).Isospectral (Graph.noEdge ({()} : Set Unit) Empty) :=
      Φ.isospectral
    rw [(isospectral_iff_thetaSeries_eq _ _).mp hiso t, thetaSeries_noEdge_singleton,
      Fin.prod_univ_zero]
  | p + 1, m, t => by
    have Φ := discreteTorusSuccIso m
    have hiso : (discreteTorus m).Isospectral
        (discreteTorus (Fin.init m) □ cycleMultigraph (m (Fin.last p))) :=
      Φ.isospectral
    rw [(isospectral_iff_thetaSeries_eq _ _).mp hiso t,
      thetaSeries_boxProd (discreteTorus (Fin.init m)) (cycleMultigraph (m (Fin.last p))) t,
      thetaSeries_discreteTorus_eq_prod (Fin.init m) t, Fin.prod_univ_castSucc]
    rfl

/-- Explicit trigonometric formula for the heat-kernel theta function of `discreteTorus m`
(`∀ i, 2 ≤ m i`, Section 2.5):
`Θ_T(t) = ∏ i : Fin p, ∑ j : Fin (m i), exp(-4 * sin²(π j / m_i) * t)`. -/
theorem thetaSeries_discreteTorus {p : ℕ} {m : Fin p → ℕ} (hm : ∀ i, 2 ≤ m i) (t : ℝ) :
    (discreteTorus m).thetaSeries t =
      ∏ i : Fin p, ∑ j : Fin (m i),
        Real.exp (-(4 * Real.sin (Real.pi * (j.val : ℝ) / (m i : ℝ)) ^ 2) * t) := by
  rw [thetaSeries_discreteTorus_eq_prod m t]
  exact Finset.prod_congr rfl fun i _ ↦ thetaSeries_cycleMultigraph (hm i) t

/-- Algebraic connectivity of `discreteTorus m` (`∀ i, 2 ≤ m i`, `p + 1` factors) expressed as the
minimum over all factors `i : Fin (p + 1)` of `4 * sin²(π / m_i)`. -/
theorem algebraicConnectivity_discreteTorus_eq_inf :
    ∀ {p : ℕ} {m : Fin (p + 1) → ℕ}, (∀ i, 2 ≤ m i) →
      (discreteTorus m).algebraicConnectivity =
        Finset.univ.inf' Finset.univ_nonempty
          fun i : Fin (p + 1) ↦ 4 * Real.sin (Real.pi / (m i : ℝ)) ^ 2
  | 0, m, hm => by
    have Φ : discreteTorus m ≃g cycleMultigraph (m 0) :=
      Graph.piBoxProdFinOneIso (fun i : Fin 1 ↦ cycleMultigraph (m i))
    rw [Φ.algebraicConnectivity_eq, algebraicConnectivity_cycleMultigraph (hm 0)]
    simp
  | p + 1, m, hm => by
    have hm_init : ∀ i : Fin (p + 1), 2 ≤ Fin.init m i := fun i ↦ hm i.castSucc
    have hcard₁ : 2 ≤ Fintype.card V(discreteTorus (Fin.init m)) := by
      rw [fintype_card_vertexSet_discreteTorus]
      calc 2 ≤ Fin.init m 0 := hm_init 0
        _ ≤ ∏ i : Fin (p + 1), Fin.init m i :=
          Finset.single_le_prod (fun i _ ↦ Nat.one_le_of_lt (hm_init i)) (Finset.mem_univ 0)
    have hcard₂ : 2 ≤ Fintype.card V(cycleMultigraph (m (Fin.last (p + 1)))) := by
      rw [fintype_card_vertexSet_cycleMultigraph]
      exact hm (Fin.last (p + 1))
    have Φ := discreteTorusSuccIso m
    rw [Φ.algebraicConnectivity_eq,
      algebraicConnectivity_boxProd (discreteTorus (Fin.init m))
        (cycleMultigraph (m (Fin.last (p + 1)))) hcard₁ hcard₂,
      algebraicConnectivity_discreteTorus_eq_inf hm_init,
      algebraicConnectivity_cycleMultigraph (hm (Fin.last (p + 1)))]
    let f : Fin (p + 2) → ℝ := fun i ↦ 4 * Real.sin (Real.pi / (m i : ℝ)) ^ 2
    change min (Finset.univ.inf' Finset.univ_nonempty fun i : Fin (p + 1) ↦ f i.castSucc)
        (f (Fin.last (p + 1))) =
      Finset.univ.inf' Finset.univ_nonempty f
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun j _ ↦ ?_
      induction j using Fin.lastCases with
      | last => exact min_le_right _ _
      | cast i =>
        exact le_trans (min_le_left _ _)
          (Finset.inf'_le (fun k : Fin (p + 1) ↦ f k.castSucc) (Finset.mem_univ i))
    · refine le_min ?_ (Finset.inf'_le f (Finset.mem_univ (Fin.last (p + 1))))
      exact Finset.le_inf' _ _ fun i _ ↦ Finset.inf'_le f (Finset.mem_univ i.castSucc)

/-- **Algebraic Connectivity of Sorted Discrete Torus (Section 2.5)**: For any sorted discrete
rectangular torus `T = T_{m₀,...,m_p}` with `1 < m₀ ≤ m₁ ≤ ... ≤ m_p`,
`a(T) = 4 * sin²(π / m_p)`. -/
theorem algebraicConnectivity_discreteTorus_succ {p : ℕ} {m : Fin (p + 1) → ℕ}
    (hm : ∀ i, 2 ≤ m i) (hsort : Monotone m) :
    (discreteTorus m).algebraicConnectivity =
      4 * Real.sin (Real.pi / (m (Fin.last p) : ℝ)) ^ 2 := by
  rw [algebraicConnectivity_discreteTorus_eq_inf hm]
  refine le_antisymm ?_ ?_
  · exact Finset.inf'_le _ (Finset.mem_univ (Fin.last p))
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    have hi_le : m i ≤ m (Fin.last p) := hsort (Fin.le_last i)
    have hmi2 : 2 ≤ m i := hm i
    have hmp2 : 2 ≤ m (Fin.last p) := hm (Fin.last p)
    have hmi_pos : (0 : ℝ) < (m i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmp_pos : (0 : ℝ) < (m (Fin.last p) : ℝ) := Nat.cast_pos.mpr (by omega)
    have harg_le : Real.pi / (m (Fin.last p) : ℝ) ≤ Real.pi / (m i : ℝ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le hmi_pos (by exact_mod_cast hi_le)
    have harg_pi2 : Real.pi / (m i : ℝ) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hmi_pos (by norm_num)]
      have : (2 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi2
      nlinarith [Real.pi_pos]
    have hle_sin : Real.sin (Real.pi / (m (Fin.last p) : ℝ)) ≤
        Real.sin (Real.pi / (m i : ℝ)) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hmp_pos], le_trans harg_le harg_pi2⟩
        ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hmi_pos], harg_pi2⟩ harg_le
    have hsin_nn : 0 ≤ Real.sin (Real.pi / (m (Fin.last p) : ℝ)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m (Fin.last p))))
    have hsq : Real.sin (Real.pi / (m (Fin.last p) : ℝ)) ^ 2 ≤
        Real.sin (Real.pi / (m i : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith) hle_sin
    linarith

end Papers.arxiv_2411_18120
