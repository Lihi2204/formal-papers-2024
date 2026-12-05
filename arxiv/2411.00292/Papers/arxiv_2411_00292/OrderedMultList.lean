module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2411_00292.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2411_00292.SpectrumIEPL
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Ordered Multiplicity Lists for Generalized Laplacian Matrices

Formalization of the first part of Section 3 of Fallat, Gupta, and Lin (`arXiv:2411.00292`):
realizability of `(1, ..., 1)` for every connected graph (`thm:discretespec`), simplicity of the
largest eigenvalue for connected bipartite graphs (`prop:bipspec`), and the ordered multiplicity
list characterization for complete graphs $K_n$ (`thm:knoml`).

Star, path, and 4-vertex ordered multiplicity list theorems appear in
`Papers.arxiv_2411_00292.StarSmallOML`.

## Main declarations

- `isOrderedMultListRealizable_replicate_one`: every connected finite graph realizes `(1, ..., 1)`
  (`thm:discretespec`).
- `MemGenLaplacian.count_max_eigenvalue_eq_one_of_bipartite`,
  `MemGenLaplacian.orderedMultList_getLast?_of_bipartite`: for a connected bipartite graph, the
  largest eigenvalue of every $A \in \mathcal{S}_L(G)$ is simple (`prop:bipspec`).
- `isOrderedMultListRealizable_top_iff`: ordered multiplicity lists of $K_n$ (`thm:knoml`).
- `maxMult_le_sub_two_of_connected_ne_top`: general upper bound $M(G) \le n - 2$ for connected
  non-complete graphs.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_00292

open Finset Matrix Polynomial SimpleGraph

/-! ### Shared spectral and sorted-list helpers -/

section SharedHelpers

/-- A strictly increasing list with the same elements as a finite set `s : Finset ℝ` equals
`s.sort (· ≤ ·)`. -/
theorem sort_toFinset_eq_of_pairwise_lt {s : Finset ℝ} {L : List ℝ}
    (hL : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ L ↔ x ∈ s) : s.sort (· ≤ ·) = L :=
  ((List.perm_ext_iff_of_nodup (s.sort_nodup (· ≤ ·)) (hL.imp fun h ↦ ne_of_lt h)).mpr fun x ↦
    (Finset.mem_sort (r := (· ≤ ·))).trans (hmem x).symm).eq_of_pairwise'
    (s.pairwise_sort (· ≤ ·)) (hL.imp fun h ↦ le_of_lt h)

/-- If `E` is a strictly increasing list of eigenvalues of a real Hermitian matrix `A` whose
multiplicities sum to `Fintype.card V`, then `orderedMultList A` is the list of multiplicities
along `E`. -/
theorem orderedMultList_eq_of_sum_count {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) {E : List ℝ} (hE : E.Pairwise (· < ·))
    (hpos : ∀ x ∈ E, 0 < A.charpoly.roots.count x)
    (hsum : (E.map A.charpoly.roots.count).sum = Fintype.card V) :
    orderedMultList A = E.map A.charpoly.roots.count := by
  classical
  have hsub : E.toFinset ⊆ A.charpoly.roots.toFinset := fun x hx ↦
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (hpos x (List.mem_toFinset.mp hx)))
  have heq : E.toFinset = A.charpoly.roots.toFinset := by_contra fun hne ↦ by
    obtain ⟨y, hyA, hyE⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    have hlt := Finset.sum_lt_sum_of_subset (f := A.charpoly.roots.count) hsub hyA hyE
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hyA)) (fun _ _ _ ↦ Nat.zero_le _)
    rw [List.sum_toFinset _ (hE.imp fun h ↦ ne_of_lt h), hsum,
      Multiset.toFinset_sum_count_eq, card_charpoly_roots hA] at hlt
    omega
  rw [orderedMultList_def,
    sort_toFinset_eq_of_pairwise_lt hE fun x ↦ by rw [← heq, List.mem_toFinset]]

/-- A full family of nonzero pairwise orthogonal eigenvectors determines `A.charpoly.roots`. -/
theorem charpoly_roots_of_orthogonal_eigenvectors {V ι : Type*}
    [Fintype V] [DecidableEq V] [Fintype ι] (hcard : Fintype.card ι = Fintype.card V)
    {A : Matrix V V ℝ} (v : ι → (V → ℝ)) (μ : ι → ℝ)
    (hne : ∀ i, v i ≠ 0) (horth : Pairwise fun i j ↦ v i ⬝ᵥ v j = 0)
    (heig : ∀ i, A *ᵥ v i = μ i • v i) : A.charpoly.roots = Finset.univ.val.map μ := by
  classical
  have hli : LinearIndependent ℝ v := Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp (hne j)
    have hdot : 0 < v j ⬝ᵥ v j :=
      Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨x, Finset.mem_univ x, mul_self_pos.mpr hx⟩
    have h0 : (∑ i : ι, c i • v i) ⬝ᵥ v j = 0 := by rw [hc, zero_dotProduct]
    rw [sum_dotProduct, Finset.sum_eq_single j (fun i _ hij ↦ by
      rw [smul_dotProduct, smul_eq_mul, horth hij, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h), smul_dotProduct, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_right hdot.ne'
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli (by rw [Module.finrank_pi, hcard])
  have htoMat : LinearMap.toMatrix b b A.toLin' = diagonal μ := by
    ext i j
    have hbj : b j = v j := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank']
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, hbj, heig j, ← hbj, map_smul, b.repr_self,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix (f := A.toLin') b, htoMat,
    Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Multiplicity of `r` in `A.charpoly.roots` expressed via `hA.eigenvalues₀`. -/
theorem count_charpoly_roots_eq_card_eigenvalues₀ {V : Type*}
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (r : ℝ) :
    A.charpoly.roots.count r =
      (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ hA.eigenvalues₀ i = r).card := by
  rw [hA.roots_charpoly_eq_eigenvalues₀]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map, Finset.card_def]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- Membership in `A.charpoly.roots` expressed via `hA.eigenvalues₀`. -/
theorem mem_charpoly_roots_iff_exists_eigenvalues₀ {V : Type*}
    [Fintype V] [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {r : ℝ} :
    r ∈ A.charpoly.roots ↔ ∃ i : Fin (Fintype.card V), hA.eigenvalues₀ i = r := by
  rw [hA.roots_charpoly_eq_eigenvalues₀]
  simp

end SharedHelpers

/-! ### Theorem `thm:discretespec`: realizability of `(1, ..., 1)` -/

section DiscreteSpec

private theorem eigenvalues₀_eq_zero_iff_of_memGenLaplacian {V : Type*}
    [Fintype V] [DecidableEq V] {H : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian H A) {k : ℕ} (hk : k ≤ Fintype.card V)
    (hcomp : Nat.card H.ConnectedComponent = Fintype.card V - k)
    (i : Fin (Fintype.card V)) : hA.isHermitian.eigenvalues₀ i = 0 ↔ k ≤ i.val := by
  let n := Fintype.card V
  have hge : ∀ a ≤ n, (Finset.univ.filter fun j : Fin n ↦ a ≤ j.val).card = n - a := fun a ha ↦ by
    symm
    rw [← Fintype.card_fin (n - a), ← Finset.card_univ]
    exact Finset.card_bij (fun (t : Fin (n - a)) _ ↦ (⟨a + t.val, by omega⟩ : Fin n))
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ ⟨⟨j.val - a, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
        Fin.ext (by have := (Finset.mem_filter.mp hj).2; dsimp; omega)⟩)
  have hcnt : (Finset.univ.filter fun j : Fin n ↦ hA.isHermitian.eigenvalues₀ j = 0).card = n - k :=
    by rw [← count_charpoly_roots_eq_card_eigenvalues₀ hA.isHermitian 0,
      hA.count_zero_charpoly_roots, hcomp]
  have hsub : (Finset.univ.filter fun j : Fin n ↦ hA.isHermitian.eigenvalues₀ j = 0) ⊆
      Finset.univ.filter fun j : Fin n ↦ k ≤ j.val := fun j hj ↦ by
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ j, by_contra fun hlt ↦ ?_⟩
    have hle := Finset.card_le_card (s := Finset.univ.filter fun t : Fin n ↦ j.val ≤ t.val)
      (t := Finset.univ.filter fun t : Fin n ↦ hA.isHermitian.eigenvalues₀ t = 0) fun t ht ↦ by
        rw [Finset.mem_filter] at ht ⊢
        exact ⟨Finset.mem_univ t, le_antisymm ((hA.isHermitian.eigenvalues₀_antitone ht.2).trans_eq
          hj.2) (hA.posSemidef.eigenvalues₀_nonneg t)⟩
    rw [hge j.val j.isLt.le, hcnt] at hle
    omega
  simpa using congrArg (i ∈ ·)
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcnt, hge k hk]))

private theorem exists_pert_strictAnti_prefix {V : Type*} [Fintype V] [DecidableEq V]
    {A E : Matrix V V ℝ} (hA : A.IsHermitian) {k : ℕ}
    (hpos : ∀ i : Fin (Fintype.card V), i.val < k → 0 < hA.eigenvalues₀ i)
    (hstrict : ∀ i j : Fin (Fintype.card V), i < j → j.val < k →
      hA.eigenvalues₀ j < hA.eigenvalues₀ i)
    (hzero : ∀ j : Fin (Fintype.card V), k ≤ j.val → hA.eigenvalues₀ j = 0) :
    ∃ w : ℝ, 0 < w ∧ ∀ (hB : (A + w • E).IsHermitian) (i j : Fin (Fintype.card V)),
      i < j → j.val < k + 1 → hB.eigenvalues₀ j < hB.eigenvalues₀ i := by
  classical
  let _ := Matrix.frobeniusNormedAddCommGroup (m := V) (n := V) (α := ℝ)
  let _ := Matrix.frobeniusNormedSpace (m := V) (n := V) (R := ℝ) (α := ℝ)
  let n := Fintype.card V
  let T : Finset ℝ :=
    ((Finset.univ.filter fun i : Fin n ↦ i.val < k).image hA.eigenvalues₀) ∪
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ p.2.val < k).image
        fun p ↦ hA.eigenvalues₀ p.1 - hA.eigenvalues₀ p.2)
  set δ := (insert (1 : ℝ) T).min' (Finset.insert_nonempty 1 T)
  have hδ : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, T] at hx
    rcases hx with rfl | ⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, ⟨hij, hj⟩, rfl⟩
    · exact zero_lt_one
    · exact hpos i hi
    · exact sub_pos.mpr (hstrict i j hij hj)
  set w := δ / (3 * (‖E‖ + 1))
  have hw : 0 < w := div_pos hδ (by positivity)
  refine ⟨w, hw, fun hB i j hij hj ↦ ?_⟩
  have hpert : ∀ t : Fin n, |hB.eigenvalues₀ t - hA.eigenvalues₀ t| < δ / 3 := fun t ↦ by
    have hhw : ∑ r : Fin n, (hB.eigenvalues₀ r - hA.eigenvalues₀ r) ^ 2 ≤ ‖(A + w • E) - A‖ ^ 2 :=
      by open scoped Matrix.Norms.Frobenius in
         exact hB.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hA
    have hsq : |hB.eigenvalues₀ t - hA.eigenvalues₀ t| ^ 2 ≤ ‖w • E‖ ^ 2 := by
      rw [sq_abs]
      simpa [add_sub_cancel_left] using (Finset.single_le_sum (f := fun r ↦
        (hB.eigenvalues₀ r - hA.eigenvalues₀ r) ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ t)).trans hhw
    have habs : |hB.eigenvalues₀ t - hA.eigenvalues₀ t| ≤ ‖w • E‖ := by
      nlinarith [abs_nonneg (hB.eigenvalues₀ t - hA.eigenvalues₀ t), norm_nonneg (w • E)]
    refine habs.trans_lt ?_
    rw [norm_smul, Real.norm_of_nonneg hw.le,
      show w * ‖E‖ = (δ / 3) * (‖E‖ / (‖E‖ + 1)) by dsimp only [w]; field_simp]
    nlinarith [(div_lt_one (by positivity : (0 : ℝ) < ‖E‖ + 1)).mpr (by linarith)]
  have hi_p := abs_lt.mp (hpert i)
  have hj_p := abs_lt.mp (hpert j)
  by_cases hjk : j.val < k
  · have := Finset.min'_le (insert 1 T) _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩, rfl⟩)))
    linarith
  · have := Finset.min'_le (insert 1 T) _ (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have : i.val < j.val := hij; omega⟩, rfl⟩)))
    linarith [hzero j (by omega)]

private def addSingleEdge {V : Type*} (H : SimpleGraph V) (u v : V) (huv : u ≠ v) :
    SimpleGraph V where
  Adj x y := H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨fun _ _ h ↦ by rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto⟩
  loopless := ⟨fun x h ↦ h.elim (H.loopless.irrefl x) fun h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ huv (h1.symm.trans h2)) fun ⟨h1, h2⟩ ↦ huv (h2.symm.trans h1)⟩

private theorem card_connectedComponent_addSingleEdge {V : Type*} [Finite V]
    (H : SimpleGraph V) {u v : V} (huv : ¬H.Reachable u v) :
    Nat.card (addSingleEdge H u v
      (fun h ↦ huv (h ▸ SimpleGraph.Reachable.refl u))).ConnectedComponent =
      Nat.card H.ConnectedComponent - 1 := by
  classical
  have := Fintype.ofFinite V
  let H' := addSingleEdge H u v (fun h ↦ huv (h ▸ SimpleGraph.Reachable.refl u))
  have hle : H ≤ H' := fun _ _ h ↦ Or.inl h
  have hreach : ∀ {x y : V}, H'.Walk x y → H.Reachable x y ∨
      ((H.Reachable x u ∨ H.Reachable x v) ∧ (H.Reachable y u ∨ H.Reachable y v)) := fun w ↦ by
    induction w with
    | nil => exact Or.inl (.refl _)
    | @cons a _ _ hab _ ih =>
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.elim (fun h ↦ Or.inl (hab.reachable.trans h)) fun ⟨hb, hc⟩ ↦
          Or.inr ⟨hb.elim (fun h ↦ Or.inl (hab.reachable.trans h))
            (fun h ↦ Or.inr (hab.reachable.trans h)), hc⟩
      · exact Or.inr ⟨Or.inl (.refl a), ih.elim (fun h ↦ Or.inr h.symm) (·.2)⟩
      · exact Or.inr ⟨Or.inr (.refl a), ih.elim (fun h ↦ Or.inl h.symm) (·.2)⟩
  let f : {c : H.ConnectedComponent // c ≠ H.connectedComponentMk v} → H'.ConnectedComponent :=
    fun c ↦ SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle) c.1
  have hbij : Function.Bijective f := ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq ↦ Subtype.ext <| by
    induction c₁ using SimpleGraph.ConnectedComponent.ind with | h x =>
    induction c₂ using SimpleGraph.ConnectedComponent.ind with | h y =>
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact heq
    exact SimpleGraph.ConnectedComponent.eq.mpr ((hreach w).elim id fun ⟨hx, hy⟩ ↦
      (hx.resolve_right fun h ↦ hc₁ (SimpleGraph.ConnectedComponent.eq.mpr h)).trans
        (hy.resolve_right fun h ↦ hc₂ (SimpleGraph.ConnectedComponent.eq.mpr h)).symm),
    fun d ↦ by
      induction d using SimpleGraph.ConnectedComponent.ind with | h x =>
      exact if hx : H.connectedComponentMk x = H.connectedComponentMk v then
        ⟨⟨H.connectedComponentMk u, fun h ↦ huv (SimpleGraph.ConnectedComponent.exact h)⟩,
          SimpleGraph.ConnectedComponent.eq.mpr ((SimpleGraph.Adj.reachable (Or.inr (Or.inl
            ⟨rfl, rfl⟩))).trans ((SimpleGraph.ConnectedComponent.exact hx).symm.mono hle))⟩
      else ⟨⟨H.connectedComponentMk x, hx⟩, rfl⟩⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.ofBijective f hbij), Fintype.card_subtype_compl]
  simp

private theorem memGenLaplacian_add_disjoint {V : Type*} [Fintype V]
    {G₁ G₂ : SimpleGraph V} {A₁ A₂ : Matrix V V ℝ}
    (h₁ : MemGenLaplacian G₁ A₁) (h₂ : MemGenLaplacian G₂ A₂)
    (hdisj : ∀ i j, ¬(G₁.Adj i j ∧ G₂.Adj i j)) : MemGenLaplacian (G₁ ⊔ G₂) (A₁ + A₂) :=
  memGenLaplacian_iff.mpr ⟨h₁.isSymm.add h₂.isSymm, fun i j hij ↦ hij.elim
    (fun h ↦ by
      rw [Matrix.add_apply, h₂.zero_of_not_adj (G₁.ne_of_adj h) fun h2 ↦ hdisj i j ⟨h, h2⟩,
        add_zero]
      exact h₁.neg_of_adj h)
    (fun h ↦ by
      rw [Matrix.add_apply, h₁.zero_of_not_adj (G₂.ne_of_adj h) fun h1 ↦ hdisj i j ⟨h1, h⟩,
        zero_add]
      exact h₂.neg_of_adj h),
    fun i j hne hnot ↦ by
      rw [Matrix.add_apply, h₁.zero_of_not_adj hne fun h ↦ hnot (Or.inl h),
        h₂.zero_of_not_adj hne fun h ↦ hnot (Or.inr h), add_zero],
    fun i ↦ by
      simp_rw [Matrix.add_apply]
      rw [Finset.sum_add_distrib, h₁.row_sum_eq_zero, h₂.row_sum_eq_zero, add_zero]⟩

/-- Every connected finite graph realizes the ordered multiplicity list `(1, ..., 1)`
(`thm:discretespec`). -/
theorem isOrderedMultListRealizable_replicate_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) :
    IsOrderedMultListRealizable G (List.replicate (Fintype.card V) 1) := by
  classical
  let n := Fintype.card V
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr hG.nonempty
  have hforest : ∀ k : ℕ, k ≤ n - 1 →
      ∃ H : SimpleGraph V, H ≤ G ∧ Nat.card H.ConnectedComponent = n - k ∧
        ∃ A : Matrix V V ℝ, ∃ hA : MemGenLaplacian H A, ∀ i j : Fin n, i < j → j.val < k →
          hA.isHermitian.eigenvalues₀ j < hA.isHermitian.eigenvalues₀ i := fun k ↦ by
    induction k with
    | zero =>
      intro _
      refine ⟨⊥, bot_le, ?_, 0, memGenLaplacian_iff.mpr ⟨Matrix.isSymm_zero,
        fun _ _ h ↦ False.elim h, fun _ _ _ _ ↦ rfl, fun _ ↦ by simp⟩, fun _ _ _ hj ↦ by omega⟩
      let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent := Equiv.ofBijective
        (⊥ : SimpleGraph V).connectedComponentMk ⟨fun _ _ h ↦ by
          obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
          cases w with | nil => rfl | cons h _ => exact False.elim h,
        fun c ↦ by
          induction c using SimpleGraph.ConnectedComponent.ind with
          | h v => exact ⟨v, rfl⟩⟩
      rw [Nat.card_eq_fintype_card, ← Fintype.card_congr e, Nat.sub_zero]
    | succ k ih =>
      intro hk
      obtain ⟨H, hHG, hcomp, A, hA, hstrict⟩ := ih (by omega)
      have : Nontrivial H.ConnectedComponent := Fintype.one_lt_card_iff_nontrivial.mp (by
        rw [← Nat.card_eq_fintype_card, hcomp]; omega)
      obtain ⟨c₁, c₂, hcne⟩ := exists_pair_ne H.ConnectedComponent
      obtain ⟨a, rfl⟩ := Quot.exists_rep c₁
      obtain ⟨b, rfl⟩ := Quot.exists_rep c₂
      obtain ⟨u, v, huvG, huvH⟩ : ∃ u v : V, G.Adj u v ∧ ¬H.Reachable u v := by
        have hwalk : ∀ {x y : V} (p : G.Walk x y), H.Reachable a x → ¬H.Reachable a y →
            ∃ u v : V, G.Adj u v ∧ ¬H.Reachable u v := fun p ↦ by
          induction p with
          | nil => exact fun hx hny ↦ absurd hx hny
          | @cons x z _ hxz _ ihp =>
            intro hx hny
            by_cases hz : H.Reachable a z
            · exact ihp hz hny
            · exact ⟨x, z, hxz, fun h ↦ hz (hx.trans h)⟩
        exact hwalk (hG a b).some (.refl a) fun h ↦ hcne (SimpleGraph.ConnectedComponent.eq.mpr h)
      have huv_ne : u ≠ v := G.ne_of_adj huvG
      let H' := addSingleEdge H u v huv_ne
      have hzero_iff := eigenvalues₀_eq_zero_iff_of_memGenLaplacian hA (by omega) hcomp
      let L := (addSingleEdge ⊥ u v huv_ne).lapMatrix ℝ
      obtain ⟨w, hw_pos, hpert⟩ := exists_pert_strictAnti_prefix (E := L) hA.isHermitian (k := k)
        (fun i hi ↦ lt_of_le_of_ne (hA.posSemidef.eigenvalues₀_nonneg i)
          (fun h0 ↦ by have := (hzero_iff i).mp h0.symm; omega))
        hstrict fun j hj ↦ (hzero_iff j).mpr hj
      have hA' : MemGenLaplacian H' (A + w • L) := by
        rw [show H' = H ⊔ addSingleEdge ⊥ u v huv_ne by ext x y; simp [H', addSingleEdge]]
        exact memGenLaplacian_add_disjoint hA ((lapMatrix_memGenLaplacian _).smul_pos hw_pos)
          fun _ _ ⟨h1, h2⟩ ↦ h2.elim False.elim fun h ↦
            h.elim (fun ⟨rfl, rfl⟩ ↦ huvH h1.reachable) fun ⟨rfl, rfl⟩ ↦ huvH h1.symm.reachable
      exact ⟨H', fun _ _ h ↦ h.elim (fun h ↦ hHG h) fun h ↦
          h.elim (fun ⟨rfl, rfl⟩ ↦ huvG) fun ⟨rfl, rfl⟩ ↦ huvG.symm,
        by rw [card_connectedComponent_addSingleEdge H huvH, hcomp]; omega,
        A + w • L, hA', hpert hA'.isHermitian⟩
  obtain ⟨H, hHG, hcomp, A, hA, hstrict_pos⟩ := hforest (n - 1) le_rfl
  have hzero_last := eigenvalues₀_eq_zero_iff_of_memGenLaplacian hA (Nat.sub_le n 1) hcomp
  let R : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ ¬H.Adj x y
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h2 ↦ h.2 h2.symm⟩⟩
      loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩ }
  obtain ⟨ε, hε_pos, hpert⟩ := exists_pert_strictAnti_prefix (E := R.lapMatrix ℝ) hA.isHermitian
    (k := n - 1) (fun i hi ↦ lt_of_le_of_ne (hA.posSemidef.eigenvalues₀_nonneg i)
      (fun h0 ↦ by have := (hzero_last i).mp h0.symm; omega))
    hstrict_pos fun j hj ↦ (hzero_last j).mpr hj
  have hB : MemGenLaplacian G (A + ε • R.lapMatrix ℝ) := by
    have hHR : H ⊔ R = G := by
      ext x y
      exact ⟨fun h ↦ h.elim (fun h ↦ hHG h) (·.1),
        fun h ↦ if hH : H.Adj x y then Or.inl hH else Or.inr ⟨h, hH⟩⟩
    have hB0 : MemGenLaplacian (H ⊔ R) (A + ε • R.lapMatrix ℝ) :=
      memGenLaplacian_add_disjoint hA ((lapMatrix_memGenLaplacian R).smul_pos hε_pos)
        fun _ _ ⟨h1, _, h2⟩ ↦ h2 h1
    exact Eq.mp (congrArg (fun K ↦ MemGenLaplacian K (A + ε • R.lapMatrix ℝ)) hHR) hB0
  have hB_strict : StrictAnti hB.isHermitian.eigenvalues₀ := fun i j hij ↦
    hpert hB.isHermitian i j hij (by omega)
  exact isOrderedMultListRealizable_iff.mpr ⟨A + ε • R.lapMatrix ℝ, hB,
    (orderedMultList_eq_replicate_one_iff hB.isHermitian).mpr (by
      rw [hB.isHermitian.roots_charpoly_eq_eigenvalues₀]
      simpa [RCLike.ofReal_real_eq_id] using
        Multiset.Nodup.map hB_strict.injective Finset.univ.nodup)⟩

end DiscreteSpec

/-! ### Proposition `prop:bipspec`: simplicity of the largest eigenvalue for bipartite graphs -/

section BipartiteSpec

/-- For a connected bipartite graph `G`, the largest eigenvalue of every `A ∈ S_L(G)` is simple
(`prop:bipspec`). -/
theorem MemGenLaplacian.count_max_eigenvalue_eq_one_of_bipartite {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hG : G.Connected) (hbip : G.IsBipartite) (hA : MemGenLaplacian G A) :
    A.charpoly.roots.count
      (hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩) = 1 := by
  classical
  have : Nonempty V := hG.nonempty
  set mu := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  by_cases hcard : Fintype.card V = 1
  · have hpos : 0 < A.charpoly.roots.count mu := Multiset.count_pos.mpr
      ((mem_charpoly_roots_iff_exists_eigenvalues₀ hA.isHermitian).mpr ⟨⟨0, Fintype.card_pos⟩, rfl⟩)
    have hle : A.charpoly.roots.count mu ≤ 1 := (Multiset.count_le_card mu _).trans
      (by rw [card_charpoly_roots hA.isHermitian, hcard])
    omega
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
      (by have := Fintype.card_pos (α := V); omega)
    obtain ⟨X, Y, hXY⟩ := hbip.exists_isBipartiteWith
    let d : V → ℝ := fun v ↦ if v ∈ X then 1 else -1
    let D : Matrix V V ℝ := diagonal d
    let B : Matrix V V ℝ := D * A * D
    have hD2 : D * D = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; by_cases hi : i ∈ X <;> simp [D, d, hi]
      · simp [D, hij]
    have hB_apply : ∀ i j, B i j = d i * A i j * d j := fun i j ↦ by
      simp [B, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hB_symm : B.IsSymm := by
      ext i j
      simp only [transpose_apply, hB_apply, hA.isSymm.apply j i]
      ring
    have hB_charpoly : B.charpoly = A.charpoly := by
      rw [show B = D * (A * D) from Matrix.mul_assoc _ _ _, Matrix.charpoly_mul_comm,
        Matrix.mul_assoc, hD2, Matrix.mul_one]
    have hB_adj_pos : ∀ i j, G.Adj i j → 0 < B i j := fun i j hij ↦ by
      have hsign : d i * d j = -1 := (hXY.mem_of_adj hij).elim
        (fun ⟨hi, hj⟩ ↦ by simp [d, hi, Set.disjoint_right.mp hXY.disjoint hj])
        (fun ⟨hi, hj⟩ ↦ by simp [d, Set.disjoint_right.mp hXY.disjoint hi, hj])
      rw [hB_apply]
      nlinarith [hA.neg_of_adj hij]
    have hB_diag_pos : ∀ i, 0 < B i i := fun i ↦ by
      have hd2 : d i * d i = 1 := by by_cases hi : i ∈ X <;> simp [d, hi]
      rw [show B i i = A i i by rw [hB_apply]; linear_combination A i i * hd2,
        hA.diag_eq_neg_sum_neighborFinset, ← Finset.sum_neg_distrib]
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨w⟩ := hG i j
      obtain ⟨k, hik⟩ : ∃ k, G.Adj i k := by
        cases w with | nil => exact absurd rfl hj.symm | cons h _ => exact ⟨_, h⟩
      exact Finset.sum_pos'
        (fun t ht ↦ neg_nonneg.mpr (hA.neg_of_adj ((G.mem_neighborFinset i t).mp ht)).le)
        ⟨k, (G.mem_neighborFinset i k).mpr hik, neg_pos.mpr (hA.neg_of_adj hik)⟩
    have hB_nonneg : ∀ i j, 0 ≤ B i j := fun i j ↦
      if hij : i = j then hij ▸ (hB_diag_pos i).le
      else if hadj : G.Adj i j then (hB_adj_pos i j hadj).le
      else by rw [hB_apply, hA.zero_of_not_adj hij hadj, mul_zero, zero_mul]
    have hBirr : B.IsIrreducible := ⟨hB_nonneg, fun i j ↦ by
      let _ : Quiver V := B.toQuiver
      have hwp : ∀ {a b : V}, G.Walk a b → @Quiver.Path V B.toQuiver a b := fun w ↦ by
        induction w with
        | nil => exact .nil
        | @cons x y _ hxy _ ih => exact (Quiver.Hom.toPath (PLift.up (hB_adj_pos x y hxy))).comp ih
      obtain ⟨w⟩ := hG i j
      exact ⟨(Quiver.Hom.toPath (PLift.up (hB_diag_pos i))).comp (hwp w), by
        rw [Quiver.Path.length_comp]; change 0 < 1 + (hwp w).length; omega⟩⟩
    obtain ⟨r, _, v, hv_pos, hBv⟩ := hBirr.exists_mulVec_eq_smul
    have hcount_r : A.charpoly.roots.count r = 1 := by
      rw [← hB_charpoly, Polynomial.count_roots, hBirr.rootMultiplicity_charpoly_eq_one hv_pos hBv]
    have hr_le : r ≤ mu := by
      obtain ⟨k, hk⟩ := (mem_charpoly_roots_iff_exists_eigenvalues₀ hA.isHermitian).mp
        (Multiset.count_pos.mp (by rw [hcount_r]; exact zero_lt_one))
      exact hk ▸ hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le k)
    have hmu_le : mu ≤ r := by
      have := Module.nontrivial_of_finrank_pos (by
        rw [← count_charpoly_roots_eq_finrank_ker (isHermitian_iff_isSymm.mpr hB_symm) mu]
        exact Multiset.count_pos.mpr (hB_charpoly ▸
          (mem_charpoly_roots_iff_exists_eigenvalues₀ hA.isHermitian).mpr
            ⟨⟨0, Fintype.card_pos⟩, rfl⟩))
      obtain ⟨⟨u, hu_ker⟩, hu_ne⟩ := exists_ne (0 : LinearMap.ker
        (B - mu • (1 : Matrix V V ℝ)).toLin')
      have hBu : B *ᵥ u = mu • u := by
        simpa [LinearMap.mem_ker, sub_mulVec, smul_mulVec, sub_eq_zero] using hu_ker
      let au : V → ℝ := fun i ↦ |u i|
      have hdot_le : |mu| * (v ⬝ᵥ au) ≤ r * (v ⬝ᵥ au) := by
        have h1 : |mu| * (v ⬝ᵥ au) ≤ v ⬝ᵥ (B *ᵥ au) := by
          rw [dotProduct, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hpt : |mu| * au i ≤ (B *ᵥ au) i :=
            (by rw [hBu, Pi.smul_apply, smul_eq_mul, abs_mul] :
                |mu| * au i = |(B *ᵥ u) i|).trans_le
              ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hB_nonneg i j)]))
          nlinarith [mul_le_mul_of_nonneg_left hpt (hv_pos i).le]
        have h2 : v ⬝ᵥ (B *ᵥ au) = r * (v ⬝ᵥ au) := by
          rw [dotProduct_mulVec, ← mulVec_transpose, hB_symm.eq, hBv, smul_dotProduct, smul_eq_mul]
        linarith
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hu_ne (Subtype.ext h))
      exact (le_abs_self mu).trans (le_of_mul_le_mul_right hdot_le
        (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hv_pos i).le (abs_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (hv_pos i₀) (abs_pos.mpr hi₀)⟩))
    rwa [le_antisymm hmu_le hr_le]

/-- For a connected bipartite graph `G`, the last entry of `orderedMultList A` for `A ∈ S_L(G)`
is `1` (`prop:bipspec`). -/
theorem MemGenLaplacian.orderedMultList_getLast?_of_bipartite {V : Type*}
    [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hG : G.Connected) (hbip : G.IsBipartite) (hA : MemGenLaplacian G A) :
    (orderedMultList A).getLast? = some 1 := by
  have : Nonempty V := hG.nonempty
  set lmax := hA.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩
  set s := A.charpoly.roots.toFinset
  have hmax_mem : lmax ∈ s := Multiset.mem_toFinset.mpr
    ((mem_charpoly_roots_iff_exists_eigenvalues₀ hA.isHermitian).mpr ⟨⟨0, Fintype.card_pos⟩, rfl⟩)
  have hne : s.sort (· ≤ ·) ≠ [] := fun h ↦ by
    have := (Finset.mem_sort (r := (· ≤ ·))).mpr hmax_mem
    simp [h] at this
  have hlast_eq : (s.sort (· ≤ ·)).getLast hne = lmax := le_antisymm
    (by
      obtain ⟨i, hi⟩ := (mem_charpoly_roots_iff_exists_eigenvalues₀ hA.isHermitian).mp
        (Multiset.mem_toFinset.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (List.getLast_mem hne)))
      exact hi ▸ hA.isHermitian.eigenvalues₀_antitone (Fin.zero_le i))
    (by
      have hpw := s.pairwise_sort (· ≤ ·)
      have hc := (List.dropLast_append_getLast hne).symm
      rw [hc, List.pairwise_append] at hpw
      exact (List.mem_append.mp (hc ▸ (Finset.mem_sort (r := (· ≤ ·))).mpr hmax_mem)).elim
        (fun h ↦ hpw.2.2 lmax h _ (List.mem_singleton_self _)) fun h ↦
          (List.mem_singleton.mp h).le)
  rw [orderedMultList_def]
  change ((s.sort (· ≤ ·)).map fun r ↦ A.charpoly.roots.count r).getLast? = _
  rw [List.getLast?_map, List.getLast?_eq_some_getLast hne, hlast_eq]
  simp only [Option.map_some, lmax, hA.count_max_eigenvalue_eq_one_of_bipartite hG hbip]

end BipartiteSpec

/-! ### Theorem `thm:knoml`: ordered multiplicity lists for complete graphs $K_n$ -/

section CompleteGraphOML

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(K_n)$ for `1 ≤ n`
(`thm:knoml`), following from Theorem `thm:kn`. -/
theorem isOrderedMultListRealizable_top_iff {n : ℕ} (hn : 1 ≤ n) {l : List ℕ} :
    IsOrderedMultListRealizable (⊤ : SimpleGraph (Fin n)) l ↔
      l.head? = some 1 ∧ (∀ m ∈ l, 0 < m) ∧ l.sum = n := by
  classical
  have htop_conn : (⊤ : SimpleGraph (Fin n)).Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact SimpleGraph.Connected.mk fun u v ↦
      if h : u = v then h ▸ .refl u else SimpleGraph.Adj.reachable h
  rw [isOrderedMultListRealizable_iff]
  refine ⟨fun ⟨A, hA, hl⟩ ↦ hl ▸ ⟨hA.orderedMultList_head? htop_conn,
    fun _ hm ↦ orderedMultList_pos_of_mem hm,
    by rw [orderedMultList_sum_eq_card hA.isHermitian, Fintype.card_fin]⟩, ?_⟩
  rintro ⟨hhead, hpos, hsum⟩
  cases l with
  | nil => simp at hhead
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    by_cases hn1 : n = 1
    · subst hn1
      have ht_nil : t = [] := by
        cases t with
        | nil => rfl
        | cons b bs =>
          have hb := hpos b (List.mem_cons_of_mem 1 List.mem_cons_self)
          simp only [List.sum_cons] at hsum
          omega
      subst ht_nil
      simpa [Fintype.card_fin] using isOrderedMultListRealizable_iff.mp
        (isOrderedMultListRealizable_replicate_one htop_conn)
    · have hn2 : 2 ≤ n := by omega
      let vals : List ℝ :=
        (List.finRange t.length).flatMap fun i ↦ List.replicate t[i.val] ((i.val : ℝ) + 1)
      have hvals_len : vals.length = n - 1 := by
        simp only [vals, List.length_flatMap, List.length_replicate, List.map_getElem_finRange]
        simp only [List.sum_cons] at hsum
        omega
      have hvals_pos : ∀ x ∈ vals, 0 < x := fun _ hx ↦ by
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
        rw [(List.mem_replicate.mp hi).2]
        positivity
      obtain ⟨A, hA, hA_roots⟩ := isLaplacianRealizable_iff.mp
        (isLaplacianRealizable_top_of_pos hn2 (S := (vals : Multiset ℝ))
          (by simpa using hvals_len) (fun x hx ↦ hvals_pos x (Multiset.mem_coe.mp hx)))
      have hA_list : A.charpoly.roots = ↑(0 :: vals) := by
        simpa [Multiset.cons_coe] using hA_roots
      let L : List ℝ := 0 :: (List.finRange t.length).map fun i ↦ (i.val : ℝ) + 1
      have hL_pw : L.Pairwise (· < ·) := List.pairwise_cons.mpr
        ⟨fun _ hx ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; positivity,
         List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by
           simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
           have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
           linarith⟩
      have hcnt_vals : ∀ i : Fin t.length, vals.count ((i.val : ℝ) + 1) = t[i.val] := fun i ↦ by
        have hcf : ∀ (M : List (Fin t.length)) (x : ℝ),
            (M.flatMap fun j ↦ List.replicate t[j.val] ((j.val : ℝ) + 1)).count x =
              (M.map fun j ↦ (List.replicate t[j.val] ((j.val : ℝ) + 1)).count x).sum :=
          fun M x ↦ by
            induction M with
            | nil => simp
            | cons a M ih => simp [List.count_append, ih]
        rw [hcf, ← List.sum_toFinset _ (List.nodup_finRange _),
          Finset.sum_eq_single i (fun j _ hji ↦ List.count_eq_zero.mpr fun h ↦ by
            have hval := (List.mem_replicate.mp h).2
            have hcast : (j.val : ℝ) = (i.val : ℝ) := by linarith
            exact hji (Fin.ext (Nat.cast_injective hcast)))
            (fun h ↦ absurd (by simp) h)]
        simp
      have hmap : L.map A.charpoly.roots.count = 1 :: t := by
        rw [hA_list]
        simp only [L, List.map_cons, List.map_map]
        congr 1
        · rw [Multiset.coe_count, List.count_cons_self,
            List.count_eq_zero.mpr fun h ↦ lt_irrefl 0 (hvals_pos 0 h)]
        · refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Function.comp_def,
            Multiset.coe_count, List.count_cons, beq_iff_eq]
          have hne0 : (i : ℝ) + 1 ≠ 0 := by positivity
          rw [ite_eq_right hne0.symm, add_zero]
          exact hcnt_vals ⟨i, hi₂⟩
      exact ⟨A, hA, (orderedMultList_eq_of_sum_count hA.isHermitian hL_pw
        (fun _ hx ↦ hpos _ (hmap ▸ List.mem_map_of_mem hx))
        (by rw [hmap, hsum, Fintype.card_fin])).trans hmap⟩

end CompleteGraphOML

/-! ### General maximum multiplicity bound for non-complete connected graphs -/

section MaxMultBound

/-- Any connected non-complete graph `G` on `n ≥ 2` vertices has `maxMult G ≤ n - 2`. -/
theorem maxMult_le_sub_two_of_connected_ne_top {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (hne : G ≠ ⊤) :
    maxMult G ≤ Fintype.card V - 2 := by
  classical
  refine maxMult_le_of_forall fun A hA μ ↦ ?_
  by_contra hgt
  let B : Matrix V V ℝ := A - μ • (1 : Matrix V V ℝ)
  have hB : B.IsHermitian :=
    isHermitian_iff_isSymm.mpr ((memSymmGraph_iff.mp hA).1.sub (Matrix.isSymm_one.smul μ))
  have hnull := LinearMap.finrank_range_add_finrank_ker B.toLin'
  have hker : A.charpoly.roots.count μ = Module.finrank ℝ (LinearMap.ker B.toLin') :=
    count_charpoly_roots_eq_finrank_ker (isHermitian_iff_isSymm.mpr (memSymmGraph_iff.mp hA).1) μ
  have hdim : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  rw [hdim] at hnull
  have hrank : B.rank ≤ 1 := by
    have : B.rank = Module.finrank ℝ (LinearMap.range B.toLin') := rfl
    omega
  rw [hB.rank_eq_card_non_zero_eigs, Fintype.card_subtype] at hrank
  let S : Finset V := Finset.univ.filter fun k : V ↦ hB.eigenvalues k ≠ 0
  have hS_le : S.card ≤ 1 := hrank
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hex_adj : ∀ x : V, ∃ y : V, G.Adj x y := fun x ↦ by
    obtain ⟨z, hzx⟩ := exists_ne x
    obtain ⟨w⟩ := hG x z
    cases w with | nil => exact absurd rfl hzx.symm | cons hxy _ => exact ⟨_, hxy⟩
  apply hne
  ext i j
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun hij ↦ by_contra fun hnot ↦ ?_⟩
  have hBij : B i j = 0 := by
    simp [B, Matrix.sub_apply, Matrix.one_apply_ne hij, (memSymmGraph_iff.mp hA).2.2 i j hij hnot]
  by_cases hS0 : S.card = 0
  · obtain ⟨y, hxy⟩ := hex_adj i
    have hBxy : B i y = 0 := by
      rw [hB.apply_eq_sum_eigenvalues]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk0 : hB.eigenvalues k = 0 := by_contra fun hne0 ↦ by
        have := Finset.card_pos.mpr ⟨k, show k ∈ S from by simp [S, hne0]⟩; omega
      simp [hk0]
    exact (memSymmGraph_iff.mp hA).2.1 i y hxy
      (by simpa [B, Matrix.sub_apply, Matrix.one_apply_ne (G.ne_of_adj hxy)] using hBxy)
  · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have hk₀_ne : hB.eigenvalues k₀ ≠ 0 :=
      (Finset.mem_filter.mp (hk₀ ▸ Finset.mem_singleton_self k₀ : k₀ ∈ S)).2
    let U : Matrix V V ℝ := (hB.eigenvectorUnitary : Matrix V V ℝ)
    have hB_r1 : ∀ x y : V, B x y = hB.eigenvalues k₀ * U x k₀ * U y k₀ := fun x y ↦ by
      rw [hB.apply_eq_sum_eigenvalues, Finset.sum_eq_single k₀ (fun k _ hkk0 ↦ by
        have hk0 : hB.eigenvalues k = 0 := by_contra fun hne0 ↦
          hkk0 (Finset.mem_singleton.mp (hk₀ ▸ (show k ∈ S from by simp [S, hne0])))
        simp [hk0]) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
      simp [U]
    have hU_ne : ∀ x : V, U x k₀ ≠ 0 := fun x hx0 ↦ by
      obtain ⟨y, hxy⟩ := hex_adj x
      exact (memSymmGraph_iff.mp hA).2.1 x y hxy (by
        simpa [B, Matrix.sub_apply, Matrix.one_apply_ne (G.ne_of_adj hxy)] using
          show B x y = 0 by rw [hB_r1, hx0, mul_zero, zero_mul])
    exact mul_ne_zero (mul_ne_zero hk₀_ne (hU_ne i)) (hU_ne j) (hB_r1 i j ▸ hBij)

end MaxMultBound

end Papers.arxiv_2411_00292
