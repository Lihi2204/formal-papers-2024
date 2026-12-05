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

public import PaperLib.Combinatorics.SpectralGraph.IncidenceRank
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.RingTheory.Polynomial.Vieta
public import Papers.arxiv_2411_00292.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Inverse Eigenvalue Problem for Generalized Laplacian Matrices

Formalizes Section 2 (`\label{sec:iepl}`, lines 181–385) of Fallat, Gupta, and Lin
(`arXiv:2411.00292`): $\mathcal{S}_L(G)$ spectra for $K_2$ (`obs:k2`), oriented incidence
identities (`rem:NNW`, reusing `SimpleGraph.orientedIncMatrix`, `SimpleGraph.IsGraphOrientation`,
and `SimpleGraph.IsGraphOrientation.orientedIncMatrix_mul_transpose_eq_lapMatrix` from
`PaperLib.Combinatorics.SpectralGraph.IncidenceRank`), $P_3$ (`prop:p3`), graph joins
(`lem:join`), complete graphs $K_n$ (`thm:kn`), stars $K_{1, n-1}$ (`thm:stars`), and the
$K_{1,2}$/$K_{1,3}$ examples and cubic discriminant remark.

## Main declarations

- `memGenLaplacian_top_fin_two_iff`, `charpoly_roots_k2_laplacian`,
  `isLaplacianRealizable_top_fin_two_iff` (`obs:k2`).
- `orientedIncMatrix_mul_diagonal_mul_transpose`, `orientedIncMatrix_mul_transpose`,
  `weightedLaplacian_charpoly_roots_filter_ne_zero`,
  `charpoly_sqrt_mul_transpose_mul_self_mul_sqrt`,
  `charpoly_transpose_mul_self_orientedIncMatrix_eq` (`rem:NNW`).
- `memGenLaplacian_pathGraph_three_iff`, `charpoly_pathGraph_three_laplacian`,
  `isLaplacianRealizable_pathGraph_three_iff` (`prop:p3`).
- `joinLaplacian`, `joinLaplacian_memGenLaplacian`, `charpoly_roots_joinLaplacian` (`lem:join`).
- `isLaplacianRealizable_top_of_pos`, `eq_top_of_connected_of_forall_isLaplacianRealizable`
  (`thm:kn`).
- `starSpecPoly`, `isLaplacianRealizable_star_iff_roots_card`, `isLaplacianRealizable_star_iff`,
  `isLaplacianRealizable_starGraph_iff` (`thm:stars`).
- `starSpecPoly_fin_two_eval_neg`, `isLaplacianRealizable_star_three_iff`,
  `starSpecPoly_fin_three_eval_neg_first`, `starSpecPoly_fin_three_eval_neg_second`,
  `isLaplacianRealizable_star_four_iff_discrim` (Examples and Remark, lines 356–385).
-/

public section

namespace Papers.arxiv_2411_00292

open Finset Matrix Polynomial SimpleGraph

private lemma count_map_eq_card_filter {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (x : β) : (univ.val.map f).count x = (univ.filter fun a ↦ f a = x).card := by
  rw [Multiset.count_map, Finset.card_def, filter_val]
  congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-! ### Observation `obs:k2`: Complete graph $K_2$ -/
section K2

/-- Every matrix in $\mathcal{S}_L(K_2)$ has the form `![![a, -a], ![-a, a]]` with `a > 0`
(`obs:k2`). -/
theorem memGenLaplacian_top_fin_two_iff (A : Matrix (Fin 2) (Fin 2) ℝ) :
    MemGenLaplacian (⊤ : SimpleGraph (Fin 2)) A ↔
      ∃ a : ℝ, 0 < a ∧ A = Matrix.of ![![a, -a], ![-a, a]] := by
  constructor
  · intro hA; refine ⟨-A 0 1, neg_pos.mpr (hA.neg_of_adj (by decide)), ?_⟩
    have h0 : A 0 0 + A 0 1 = 0 := by simpa [Fin.sum_univ_two] using hA.row_sum_eq_zero 0
    have h1 : A 1 0 + A 1 1 = 0 := by simpa [Fin.sum_univ_two] using hA.row_sum_eq_zero 1
    have hs : A 1 0 = A 0 1 := hA.isSymm.apply 0 1
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, ha, rfl⟩
    exact memGenLaplacian_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
      fun i j hne hn ↦ absurd ((top_adj i j).mpr hne) hn,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two]⟩

/-- The spectrum of `![![a, -a], ![-a, a]]` is `{0, 2 * a}` (`obs:k2`). -/
theorem charpoly_roots_k2_laplacian (a : ℝ) :
    (Matrix.of ![![a, -a], ![-a, a]]).charpoly.roots = {0, 2 * a} := by
  have hcp : (Matrix.of ![![a, -a], ![-a, a]]).charpoly = X * (X - C (2 * a)) := by
    rw [charpoly_fin_two, show (Matrix.of ![![a, -a], ![-a, a]]).trace = 2 * a by
        simp [Matrix.trace, Fin.sum_univ_two]; ring,
      show (Matrix.of ![![a, -a], ![-a, a]]).det = 0 by simp [det_fin_two],
      map_zero, add_zero]; ring
  rw [hcp, roots_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)), roots_X, roots_X_sub_C]; rfl

/-- Realizability criterion for $K_2$: `{0, lam₂}` is realizable iff `0 < lam₂` (`obs:k2`). -/
theorem isLaplacianRealizable_top_fin_two_iff (lam₂ : ℝ) :
    IsLaplacianRealizable (⊤ : SimpleGraph (Fin 2)) {0, lam₂} ↔ 0 < lam₂ := by
  rw [isLaplacianRealizable_iff]; constructor
  · rintro ⟨A, hA, hspec⟩; obtain ⟨a, ha, rfl⟩ := (memGenLaplacian_top_fin_two_iff A).mp hA
    rw [charpoly_roots_k2_laplacian] at hspec
    have := Multiset.singleton_inj.mp ((Multiset.cons_inj_right 0).mp hspec); linarith
  · intro hlam
    refine ⟨Matrix.of ![![lam₂ / 2, -(lam₂ / 2)], ![-(lam₂ / 2), lam₂ / 2]],
      (memGenLaplacian_top_fin_two_iff _).mpr ⟨lam₂ / 2, by linarith, rfl⟩, ?_⟩
    rw [charpoly_roots_k2_laplacian, show 2 * (lam₂ / 2) = lam₂ by ring]

end K2

/-! ### Remark `rem:NNW`: Oriented incidence matrix and nonzero-eigenvalue coincidences -/
section OrientedIncidence

private lemma isGraphOrientation_of_edgeSet {V : Type*} {G : SimpleGraph V} {o : G.edgeSet → V × V}
    (ho : ∀ e : G.edgeSet, s((o e).1, (o e).2) = (e : Sym2 V)) :
    SimpleGraph.IsGraphOrientation G (fun e ↦ (o e).1) (fun e ↦ (o e).2) :=
  ⟨fun e ↦ G.mem_edgeSet.mp ((ho e).symm ▸ e.2),
   fun e₁ e₂ h ↦ Subtype.ext ((ho e₁).symm.trans (h.trans (ho e₂))),
   fun u v huv ↦ let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩; ⟨e, Sym2.eq_iff.mp (ho e)⟩⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any edge weight vector `w`, `N * diagonal w * Nᵀ = weightedLaplacian G w` (`rem:NNW`). -/
theorem orientedIncMatrix_mul_diagonal_mul_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    {o : G.edgeSet → V × V} (ho : ∀ e : G.edgeSet, s((o e).1, (o e).2) = e.1)
    (w : G.edgeSet → ℝ) :
    SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2) * Matrix.diagonal w *
        (SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2))ᵀ =
      weightedLaplacian G w := by
  classical
  have hor := isGraphOrientation_of_edgeSet ho
  let N := SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2)
  change N * Matrix.diagonal w * Nᵀ = weightedLaplacian G w
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [show ∀ e : G.edgeSet,
    N i e * (Matrix.diagonal w * Nᵀ) e j = N i e * N j e * w e from fun e ↦ by
    rw [diagonal_mul, transpose_apply]; ring]
  by_cases hij : i = j
  · subst hij; rw [weightedLaplacian_apply_diag]
    have hsq : ∀ e : G.edgeSet, N i e * N i e * w e =
        if i ∈ (e : Sym2 V) then w e else 0 := fun e ↦ by
      have hne := hor.src_ne_tgt e
      simp only [N, ← ho e, Sym2.mem_iff, SimpleGraph.orientedIncMatrix_apply]
      by_cases h1 : i = (o e).1 <;>
        [simp [h1, hne]; by_cases h2 : i = (o e).2 <;> [simp [h2, hne.symm]; simp [h1, h2]]]
    simp_rw [hsq, ← sum_filter]
    rw [show (∑ k : V, if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0) =
        ∑ k ∈ univ.filter (G.Adj i),
          if h : G.Adj i k then w ⟨s(i, k), G.mem_edgeSet.mpr h⟩ else 0 by
      rw [sum_filter]; exact sum_congr rfl fun k _ ↦ by by_cases h : G.Adj i k <;> simp [h]]
    let other (e : G.edgeSet) : V := if i = (o e).1 then (o e).2 else (o e).1
    have hsym_o : ∀ e : G.edgeSet, i ∈ (e : Sym2 V) → s(i, other e) = e.1 := fun e hi ↦ by
      rw [← ho e, Sym2.mem_iff] at hi; rw [← ho e]; dsimp only [other]
      by_cases h1 : i = (o e).1; · simp [h1]
      simp [hi.resolve_left h1, (hor.src_ne_tgt e).symm, Sym2.eq_swap]
    refine sum_bij' (fun e _ ↦ other e)
      (fun k hk ↦ ⟨s(i, k), G.mem_edgeSet.mpr (Finset.mem_filter.mp hk).2⟩)
      (fun e he ↦ Finset.mem_filter.mpr
        ⟨mem_univ _, G.mem_edgeSet.mp ((hsym_o e (Finset.mem_filter.mp he).2).symm ▸ e.2)⟩)
      (fun _ _ ↦ by simp) (fun e he ↦ Subtype.ext (hsym_o e (Finset.mem_filter.mp he).2))
      (fun k hk ↦ ?_) (fun e he ↦ ?_)
    · have hadj := (Finset.mem_filter.mp hk).2
      let e : G.edgeSet := ⟨s(i, k), G.mem_edgeSet.mpr hadj⟩; have heq := ho e
      rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
      change (if i = (o e).1 then (o e).2 else (o e).1) = k
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [simp [h1, h2]; simp [h1, G.ne_of_adj hadj]]
    · have hse := hsym_o e (Finset.mem_filter.mp he).2
      simp only [G.mem_edgeSet.mp (hse.symm ▸ e.2), ↓reduceDIte]
      exact congrArg w (Subtype.ext hse.symm)
  · have hprod : ∀ e : G.edgeSet, N i e * N j e * w e =
        if s(i, j) = e.1 then -w e else 0 := fun e ↦ by
      have hne := hor.src_ne_tgt e
      have hsym : s(i, j) = e.1 ↔ (i = (o e).1 ∧ j = (o e).2) ∨ (i = (o e).2 ∧ j = (o e).1) := by
        rw [← ho e, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq]
      simp only [N, SimpleGraph.orientedIncMatrix_apply, hsym]; by_cases h1 : i = (o e).1
      · by_cases h2 : j = (o e).2 <;> [simp [h1, h2, hne, hne.symm];
          simp [h1, h2, hne, show j ≠ (o e).1 from fun h ↦ hij (h1.trans h.symm)]]
      · by_cases h2 : i = (o e).2
        · by_cases h3 : j = (o e).1 <;> [simp [h2, h3, hne, hne.symm];
            simp [h2, h3, show j ≠ (o e).2 from fun h ↦ hij (h2.trans h.symm)]]
        · simp [h1, h2]
    simp_rw [hprod]; by_cases hadj : G.Adj i j
    · rw [weightedLaplacian_apply_of_adj G w hadj]
      let e₀ : G.edgeSet := ⟨s(i, j), G.mem_edgeSet.mpr hadj⟩
      rw [sum_eq_single e₀ (fun e _ hne ↦ by
        simp [show s(i, j) ≠ e.1 from fun h ↦ hne (Subtype.ext h.symm)])
        (fun h ↦ absurd (mem_univ e₀) h)]; simp [e₀]
    · rw [weightedLaplacian_apply_of_not_adj G w hij hadj]
      exact sum_eq_zero fun e _ ↦ by
        simp [show s(i, j) ≠ e.1 from fun h ↦ hadj (G.mem_edgeSet.mp (h.symm ▸ e.2))]

/-- The combinatorial Laplacian equals `N * Nᵀ` for any orientation `o` (`rem:NNW`). -/
theorem orientedIncMatrix_mul_transpose (G : SimpleGraph V) [DecidableRel G.Adj]
    {o : G.edgeSet → V × V} (ho : ∀ e : G.edgeSet, s((o e).1, (o e).2) = e.1) :
    SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2) *
        (SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2))ᵀ =
      G.lapMatrix ℝ :=
  (isGraphOrientation_of_edgeSet ho).orientedIncMatrix_mul_transpose_eq_lapMatrix ℝ

private lemma diag_sqrt_sq {α : Type*} [Fintype α] [DecidableEq α] {w : α → ℝ}
    (hw : ∀ e, 0 ≤ w e) : Matrix.diagonal (fun e ↦ Real.sqrt (w e)) *
      Matrix.diagonal (fun e ↦ Real.sqrt (w e)) = Matrix.diagonal w := by
  rw [diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun e ↦ Real.mul_self_sqrt (hw e))

/-- For positive `w`, `weightedLaplacian G w` and `W^{1/2} Nᵀ N W^{1/2}` share the same multiset
of nonzero eigenvalues (`rem:NNW`). -/
theorem weightedLaplacian_charpoly_roots_filter_ne_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {o : G.edgeSet → V × V} (ho : ∀ e : G.edgeSet, s((o e).1, (o e).2) = e.1)
    {w : G.edgeSet → ℝ} (hw : ∀ e, 0 < w e) :
    (weightedLaplacian G w).charpoly.roots.filter (· ≠ 0) =
      (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) *
        (SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2))ᵀ *
        SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2) *
        Matrix.diagonal (fun e ↦ Real.sqrt (w e))).charpoly.roots.filter (· ≠ 0) := by
  classical
  let N := SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2)
  let D := Matrix.diagonal (fun e : G.edgeSet ↦ Real.sqrt (w e)); let B := N * D
  have hDsq : D * D = Matrix.diagonal w := diag_sqrt_sq fun e ↦ (hw e).le
  have hBh : Bᴴ = D * Nᵀ := by simp [B, D, conjTranspose_eq_transpose_of_trivial]
  have hBB : B * Bᴴ = weightedLaplacian G w := by
    rw [hBh, show B * (D * Nᵀ) = N * (D * D) * Nᵀ by simp [B, Matrix.mul_assoc], hDsq,
      orientedIncMatrix_mul_diagonal_mul_transpose G ho w]
  have h1 := (isHermitian_mul_conjTranspose_self B).roots_charpoly_eq_eigenvalues
  have h2 := (isHermitian_conjTranspose_mul_self B).roots_charpoly_eq_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at h1 h2
  rw [← hBB, show D * Nᵀ * N * D = Bᴴ * B by rw [hBh]; simp [B, Matrix.mul_assoc], h1, h2]
  exact (filter_map_eigenvalues_conjTranspose_mul_self B).symm

/-- `W^{1/2} Nᵀ N W^{1/2}` and `Nᵀ N W` have the same characteristic polynomial (`rem:NNW`). -/
theorem charpoly_sqrt_mul_transpose_mul_self_mul_sqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    (o : G.edgeSet → V × V) {w : G.edgeSet → ℝ} (hw : ∀ e, 0 ≤ w e) :
    (Matrix.diagonal (fun e ↦ Real.sqrt (w e)) *
      (SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2))ᵀ *
      SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2) *
      Matrix.diagonal (fun e ↦ Real.sqrt (w e))).charpoly =
      ((SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2))ᵀ *
        SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2) *
        Matrix.diagonal w).charpoly := by
  classical
  let N := SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o e).1) (fun e ↦ (o e).2)
  let D := Matrix.diagonal (fun e : G.edgeSet ↦ Real.sqrt (w e))
  rw [show D * Nᵀ * N * D = D * (Nᵀ * N * D) by simp [Matrix.mul_assoc], charpoly_mul_comm,
    Matrix.mul_assoc, diag_sqrt_sq hw]

/-- The spectrum of `Nᵀ * N` is independent of the edge orientation (`rem:NNW`). -/
theorem charpoly_transpose_mul_self_orientedIncMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {o₁ o₂ : G.edgeSet → V × V} (ho₁ : ∀ e : G.edgeSet, s((o₁ e).1, (o₁ e).2) = e.1)
    (ho₂ : ∀ e : G.edgeSet, s((o₂ e).1, (o₂ e).2) = e.1) :
    ((SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₁ e).1) (fun e ↦ (o₁ e).2))ᵀ *
      SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₁ e).1) (fun e ↦ (o₁ e).2)).charpoly =
      ((SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₂ e).1) (fun e ↦ (o₂ e).2))ᵀ *
        SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₂ e).1) (fun e ↦ (o₂ e).2)).charpoly := by
  classical
  let N₁ := SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₁ e).1) (fun e ↦ (o₁ e).2)
  let N₂ := SimpleGraph.orientedIncMatrix ℝ (fun e ↦ (o₂ e).1) (fun e ↦ (o₂ e).2)
  let s : G.edgeSet → ℝ := fun e ↦ if o₁ e = o₂ e then 1 else -1; let D := Matrix.diagonal s
  have hDD : D * D = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg Matrix.diagonal (funext fun e ↦ by by_cases h : o₁ e = o₂ e <;> simp [s, h])
  have hN : N₁ = N₂ * D := by
    ext v e; rw [mul_diagonal]; have hne₂ := (isGraphOrientation_of_edgeSet ho₂).src_ne_tgt e
    have heq := (ho₁ e).trans (ho₂ e).symm
    rw [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [N₁, N₂, s, Prod.ext h1 h2]
    · simp only [N₁, N₂, s, show o₁ e ≠ o₂ e from fun h ↦ hne₂ (by rw [← h1, h]), ↓reduceIte,
        mul_neg, mul_one, SimpleGraph.orientedIncMatrix_apply, h1, h2]; ring
  rw [show N₁ᵀ * N₁ = D * (N₂ᵀ * N₂ * D) by
      rw [hN, transpose_mul, diagonal_transpose]; simp only [Matrix.mul_assoc]; rfl,
    charpoly_mul_comm, Matrix.mul_assoc, hDD, Matrix.mul_one]

end OrientedIncidence

/-! ### Proposition `prop:p3`: Path on three vertices $P_3$ -/
section P3

/-- Every matrix in $\mathcal{S}_L(P_3)$ has the form
`![![a, -a, 0], ![-a, a + b, -b], ![0, -b, b]]` with `a, b > 0` (`prop:p3`). -/
theorem memGenLaplacian_pathGraph_three_iff (A : Matrix (Fin 3) (Fin 3) ℝ) :
    MemGenLaplacian (pathGraph 3) A ↔
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ A = Matrix.of ![![a, -a, 0], ![-a, a + b, -b], ![0, -b, b]] := by
  constructor
  · intro hA
    have hA02 : A 0 2 = 0 := hA.zero_of_not_adj (by decide) (by simp [pathGraph_adj])
    have hA20 : A 2 0 = 0 := by rw [hA.isSymm.apply 0 2, hA02]
    have h10 := hA.isSymm.apply 0 1; have h21 := hA.isSymm.apply 1 2
    have hr := fun i ↦ by simpa [Fin.sum_univ_three] using hA.row_sum_eq_zero i
    have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2
    refine ⟨-A 0 1, -A 1 2, neg_pos.mpr (hA.neg_of_adj (by simp [pathGraph_adj])),
      neg_pos.mpr (hA.neg_of_adj (by simp [pathGraph_adj])), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact memGenLaplacian_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp,
      fun i j hij ↦ by rw [pathGraph_adj] at hij; fin_cases i <;> fin_cases j <;> simp_all,
      fun i j hne hn ↦ by rw [pathGraph_adj] at hn; fin_cases i <;> fin_cases j <;> simp_all,
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_three]⟩

/-- Characteristic polynomial of a generalized Laplacian of $P_3$ (`prop:p3`). -/
theorem charpoly_pathGraph_three_laplacian (a b : ℝ) :
    (Matrix.of ![![a, -a, 0], ![-a, a + b, -b], ![0, -b, b]]).charpoly =
      X * (X ^ 2 - C (2 * a + 2 * b) * X + C (3 * a * b)) := by
  simp only [Matrix.charpoly, det_fin_three, charmatrix_apply, diagonal_apply, of_apply,
    Fin.isValue, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    map_zero, map_neg, map_add, map_mul, map_ofNat]; ring

/-- Proposition `prop:p3`: `{0, lam₂, lam₃}` (`0 < lam₂ ≤ lam₃`) is realizable for $P_3$ iff
`3 * lam₂ ≤ lam₃`. -/
theorem isLaplacianRealizable_pathGraph_three_iff {lam₂ lam₃ : ℝ} (h₂ : 0 < lam₂)
    (h₂₃ : lam₂ ≤ lam₃) :
    IsLaplacianRealizable (pathGraph 3) {0, lam₂, lam₃} ↔ 3 * lam₂ ≤ lam₃ := by
  rw [isLaplacianRealizable_iff]; constructor
  · rintro ⟨A, hA, hspec⟩; obtain ⟨a, b, _, _, rfl⟩ := (memGenLaplacian_pathGraph_three_iff A).mp hA
    have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _)
      (by rw [hspec, charpoly_natDegree_eq_dim]; simp)
    rw [hspec, charpoly_pathGraph_three_laplacian] at hfac
    have hq : X ^ 2 - C (lam₂ + lam₃) * X + C (lam₂ * lam₃) =
        X ^ 2 - C (2 * a + 2 * b) * X + C (3 * a * b) := mul_left_cancel₀ X_ne_zero (by
      calc X * (X ^ 2 - C (lam₂ + lam₃) * X + C (lam₂ * lam₃))
          = X * (X - C lam₂) * (X - C lam₃) := by simp only [map_add, map_mul]; ring
        _ = _ := by simpa [mul_assoc, sub_zero] using hfac)
    have hc1 := congrArg (fun p ↦ p.coeff 1) hq; have hc0 := congrArg (fun p ↦ p.coeff 0) hq
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1 hc0
    norm_num at hc1 hc0; nlinarith [sq_nonneg (a - b)]
  · intro h3; let s := (lam₂ + lam₃) / 2; let p := lam₂ * lam₃ / 3
    have hsq_nn : 0 ≤ s ^ 2 - 4 * p := by
      rw [show s ^ 2 - 4 * p = (lam₃ - 3 * lam₂) * (3 * lam₃ - lam₂) / 12 by simp only [s, p]; ring]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    let d := Real.sqrt (s ^ 2 - 4 * p); let a := (s + d) / 2; let b := (s - d) / 2
    have hab_mul : a * b = p := by
      rw [show a * b = (s ^ 2 - d ^ 2) / 4 by simp only [a, b]; ring, Real.sq_sqrt hsq_nn]; ring
    have ha : 0 < a := by have := Real.sqrt_nonneg (s ^ 2 - 4 * p); simp only [a, s]; linarith
    have hb : 0 < b := by have : 0 < p := by have := h₂.trans_le h₂₃; simp only [p]; positivity
                          nlinarith
    refine ⟨Matrix.of ![![a, -a, 0], ![-a, a + b, -b], ![0, -b, b]],
      (memGenLaplacian_pathGraph_three_iff _).mpr ⟨a, b, ha, hb, rfl⟩, ?_⟩
    rw [charpoly_pathGraph_three_laplacian,
      show X * (X ^ 2 - C (2 * a + 2 * b) * X + C (3 * a * b)) =
          X * ((X - C lam₂) * (X - C lam₃)) by
        rw [show 2 * a + 2 * b = lam₂ + lam₃ by simp only [a, b, s]; ring,
          show 3 * a * b = lam₂ * lam₃ by simp only [p] at hab_mul; linarith]
        simp only [map_add, map_mul]; ring,
      roots_mul (mul_ne_zero X_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))),
      roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X, roots_X_sub_C,
      roots_X_sub_C]; rfl

end P3

/-! ### Lemma `lem:join`: Generalized Laplacian join -/
section Join

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]

/-- The join generalized Laplacian matrix
`M = [A + ρ q I, -ρ J_{p,q}; -ρ J_{q,p}, B + ρ p I]` (`lem:join`). -/
def joinLaplacian (A : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) (ρ : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ
    := fromBlocks (A + (ρ * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ)) (Matrix.of fun _ _ ↦ -ρ)
    (Matrix.of fun _ _ ↦ -ρ) (B + (ρ * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ))

/-- Definitional equation for `joinLaplacian`. -/
theorem joinLaplacian_def (A : Matrix V₁ V₁ ℝ) (B : Matrix V₂ V₂ ℝ) (ρ : ℝ) : joinLaplacian A B ρ =
    fromBlocks (A + (ρ * (Fintype.card V₂ : ℝ)) • (1 : Matrix V₁ V₁ ℝ)) (Matrix.of fun _ _ ↦ -ρ)
      (Matrix.of fun _ _ ↦ -ρ) (B + (ρ * (Fintype.card V₁ : ℝ)) • (1 : Matrix V₂ V₂ ℝ)) := by rfl

/-- `joinLaplacian A B ρ` belongs to $\mathcal{S}_L(G_1 \vee G_2)$ (`lem:join`). -/
theorem joinLaplacian_memGenLaplacian {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {A : Matrix V₁ V₁ ℝ} {B : Matrix V₂ V₂ ℝ} {ρ : ℝ}
    (hA : MemGenLaplacian G₁ A) (hB : MemGenLaplacian G₂ B) (hρ : 0 < ρ) :
    MemGenLaplacian (G₁.join G₂) (joinLaplacian A B ρ) := by
  refine memGenLaplacian_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, joinLaplacian_def, fromBlocks_transpose]
    simp only [transpose_add, transpose_smul, transpose_one, hA.isSymm.eq, hB.isSymm.eq,
      fromBlocks_inj, true_and, and_true]; constructor <;> (ext; simp)
  · rintro (i | i) (j | j) hxy <;> simp [joinLaplacian_def, hρ]
    · have h := join_adj_inl.mp hxy
      simpa [one_apply_ne (G₁.ne_of_adj h)] using hA.neg_of_adj h
    · have h := join_adj_inr.mp hxy
      simpa [one_apply_ne (G₂.ne_of_adj h)] using hB.neg_of_adj h
  · rintro (i | i) (j | j) hne hn
    · simp [joinLaplacian_def, one_apply_ne (fun h ↦ hne (congrArg Sum.inl h)),
        hA.zero_of_not_adj (fun h ↦ hne (congrArg Sum.inl h)) fun h ↦ hn (join_adj_inl.mpr h)]
    · exact absurd (join_adj_inl_inr i j) hn
    · exact absurd (join_adj_inr_inl i j) hn
    · simp [joinLaplacian_def, one_apply_ne (fun h ↦ hne (congrArg Sum.inr h)),
        hB.zero_of_not_adj (fun h ↦ hne (congrArg Sum.inr h)) fun h ↦ hn (join_adj_inr.mpr h)]
  · rintro (i | i) <;> rw [Fintype.sum_sum_type] <;>
      simp [joinLaplacian_def, sum_add_distrib, hA.row_sum_eq_zero, hB.row_sum_eq_zero,
        Matrix.one_apply] <;> ring

private noncomputable abbrev avgMat (V : Type*) [Fintype V] : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ) / Fintype.card V

private lemma charpoly_mul_of_mul_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M₁ M₂ : Matrix ι ι ℝ} (h : M₁ * M₂ = 0) :
    M₁.charpoly * M₂.charpoly = X ^ Fintype.card ι * (M₁ + M₂).charpoly := by
  have hcm : M₁.charmatrix * M₂.charmatrix = Matrix.scalar ι X * (M₁ + M₂).charmatrix := by
    have hcomm : (C : ℝ →+* ℝ[X]).mapMatrix M₁ * Matrix.scalar ι X =
        Matrix.scalar ι X * (C : ℝ →+* ℝ[X]).mapMatrix M₁ := by
      refine Matrix.ext fun i j ↦ ?_; rw [scalar_apply, mul_diagonal, diagonal_mul, mul_comm]
    simp only [Matrix.charmatrix, mul_sub, sub_mul, map_add, mul_add, ← map_mul, h, map_zero,
      hcomm]; abel
  calc M₁.charpoly * M₂.charpoly = (M₁.charmatrix * M₂.charmatrix).det := (det_mul _ _).symm
    _ = (Matrix.scalar ι X * (M₁ + M₂).charmatrix).det := by rw [hcm]
    _ = X ^ Fintype.card ι * (M₁ + M₂).charpoly := by
      rw [det_mul, scalar_apply, det_diagonal]; simp [Matrix.charpoly]

private lemma charpoly_rank_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (u : Matrix ι Unit ℝ) (v : Matrix Unit ι ℝ) :
    (u * v).charpoly = X ^ (Fintype.card ι - 1) * (X - C (∑ i : ι, u i () * v () i)) := by
  have h := charpoly_mul_comm_of_le u v (by simp [Nat.succ_le_of_lt Fintype.card_pos])
  simp only [Fintype.card_unit] at h; rw [h]; congr 1
  simp [Matrix.charpoly, det_unique, Matrix.mul_apply, mul_comm]

private lemma cancel_X_pow {n : ℕ} (hn : 0 < n) {p q r : ℝ[X]}
    (h : p * (X ^ (n - 1) * q) = X ^ n * r) : p * q = X * r := by
  apply mul_left_cancel₀ (pow_ne_zero (n - 1) X_ne_zero)
  calc X ^ (n - 1) * (p * q) = p * (X ^ (n - 1) * q) := by ring
    _ = X ^ n * r := h
    _ = X ^ (n - 1) * (X * r) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]

private lemma lap_add_proj_row_sum {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemGenLaplacian G A) (c : ℝ) (i : V) :
    ∑ k : V, (A + c • ((1 : Matrix V V ℝ) - avgMat V)) i k = 0 := by
  have hp : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [avgMat, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    of_apply, smul_eq_mul, sum_add_distrib, hA.row_sum_eq_zero, zero_add, ← mul_sum,
    sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hp]; ring

private lemma charpoly_roots_add_smul_one {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (A + c • (1 : Matrix V V ℝ)).charpoly.roots = A.charpoly.roots.map (· + c) := by
  let U := star hA.eigenvectorUnitary
  have hconj : Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (A + c • 1) =
      Matrix.diagonal (fun i ↦ hA.eigenvalues i + c) := by
    rw [map_add, map_smul, map_one, hA.conjStarAlgAut_star_eigenvectorUnitary]
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [show (A + c • 1).charpoly = (Matrix.diagonal (fun i ↦ hA.eigenvalues i + c)).charpoly by
      rw [← hconj, Unitary.conjStarAlgAut_apply, charpoly_mul_comm, ← Matrix.mul_assoc,
        mem_unitaryGroup_iff'.mp U.2, Matrix.one_mul], charpoly_diagonal,
    roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _),
    hA.roots_charpoly_eq_eigenvalues]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map, Function.comp_def,
    RCLike.ofReal_real_eq_id, id_eq]

private lemma multiset_erase_map_add (s : Multiset ℝ) (c : ℝ) :
    (s.map (· + c)).erase c = (s.erase 0).map (· + c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases ha : a = 0; · subst ha; simp
    rw [Multiset.map_cons, Multiset.erase_cons_tail _ fun h ↦ ha (by linarith),
      Multiset.erase_cons_tail _ ha, Multiset.map_cons, ih]

private lemma charpoly_roots_add_proj {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {A : Matrix V V ℝ} (hA : MemGenLaplacian G A) {c : ℝ} (hc : c ≠ 0) :
    (A + c • ((1 : Matrix V V ℝ) - avgMat V)).charpoly.roots =
      0 ::ₘ (A.charpoly.roots.erase 0).map (· + c) := by
  classical
  have hp : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let A₁ : Matrix V V ℝ := A + c • ((1 : Matrix V V ℝ) - avgMat V)
  have hmul0 : A₁ * (c • avgMat V) = 0 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, avgMat, of_apply, smul_eq_mul,
      Matrix.zero_apply, ← sum_mul, A₁, lap_add_proj_row_sum hA c, zero_mul]
  have hEcp : (c • avgMat V).charpoly = X ^ (Fintype.card V - 1) * (X - C c) := by
    let u : Matrix V Unit ℝ := Matrix.of fun _ _ ↦ c / Fintype.card V
    let v : Matrix Unit V ℝ := Matrix.of fun _ _ ↦ 1
    rw [show c • avgMat V = u * v by ext i j; simp [u, v, avgMat, Matrix.mul_apply, div_eq_mul_inv],
      charpoly_rank_one u v]
    congr 2
    simp only [u, v, of_apply, mul_one, sum_const, card_univ, nsmul_eq_mul]; field_simp [hp]
  have hcp := charpoly_mul_of_mul_eq_zero hmul0
  rw [hEcp, show A₁ + c • avgMat V = A + c • 1 by dsimp only [A₁]; rw [smul_sub]; abel] at hcp
  have hr := congrArg Polynomial.roots (cancel_X_pow Fintype.card_pos hcp)
  rw [roots_mul (mul_ne_zero (charpoly_monic _).ne_zero (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_mul (mul_ne_zero X_ne_zero (charpoly_monic _).ne_zero), roots_X,
    charpoly_roots_add_smul_one hA.isHermitian c, Multiset.add_comm] at hr
  have hr2 := congrArg (fun s : Multiset ℝ ↦ s.erase c) hr
  simp only [Multiset.singleton_add, Multiset.erase_cons_head] at hr2
  rw [hr2, Multiset.erase_cons_tail _ (Ne.symm hc), multiset_erase_map_add]

/-- Lemma `lem:join`: the exact spectrum of `joinLaplacian A B ρ` is
`{0, ρ (p + q)} ∪ {μ_i + ρ q} ∪ {τ_j + ρ p}`. -/
theorem charpoly_roots_joinLaplacian [Nonempty V₁] [Nonempty V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {A : Matrix V₁ V₁ ℝ} {B : Matrix V₂ V₂ ℝ}
    {ρ : ℝ} (hA : MemGenLaplacian G₁ A) (hB : MemGenLaplacian G₂ B) (hρ : 0 < ρ) :
    (joinLaplacian A B ρ).charpoly.roots =
      {0, ρ * ((Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ))} +
        (A.charpoly.roots.erase 0).map (· + ρ * (Fintype.card V₂ : ℝ)) +
        (B.charpoly.roots.erase 0).map (· + ρ * (Fintype.card V₁ : ℝ)) := by
  classical
  let p : ℝ := (Fintype.card V₁ : ℝ); let q : ℝ := (Fintype.card V₂ : ℝ)
  have hp : p ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let A₁ : Matrix V₁ V₁ ℝ := A + (ρ * q) • ((1 : Matrix V₁ V₁ ℝ) - avgMat V₁)
  let B₁ : Matrix V₂ V₂ ℝ := B + (ρ * p) • ((1 : Matrix V₂ V₂ ℝ) - avgMat V₂)
  let M₁ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ := fromBlocks A₁ 0 0 B₁
  let u : Matrix (V₁ ⊕ V₂) Unit ℝ := Matrix.of fun x _ ↦ Sum.elim (fun _ ↦ ρ / p) (fun _ ↦ -ρ / q) x
  let v : Matrix Unit (V₁ ⊕ V₂) ℝ := Matrix.of fun _ y ↦ Sum.elim (fun _ ↦ q) (fun _ ↦ -p) y
  have hsum : M₁ + u * v = joinLaplacian A B ρ := by
    ext (i | i) (j | j) <;>
      simp only [M₁, A₁, B₁, avgMat, u, v, joinLaplacian_def, Matrix.add_apply, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_add,
        Matrix.mul_apply, Fintype.sum_unique, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
        of_apply, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] <;> field_simp [hp, hq] <;> ring
  have hM₁u : M₁ * u = 0 := by
    ext (i | i) ⟨⟩ <;> rw [Matrix.mul_apply, Fintype.sum_sum_type] <;>
      simp only [M₁, A₁, B₁, u, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, sum_const_zero, add_zero,
        of_apply, Sum.elim_inl, Sum.elim_inr, ← sum_mul, lap_add_proj_row_sum hA (ρ * q),
        lap_add_proj_row_sum hB (ρ * p)]
  have hcp := charpoly_mul_of_mul_eq_zero (show M₁ * (u * v) = 0 by
    rw [← Matrix.mul_assoc, hM₁u, Matrix.zero_mul])
  have huv_cp : (u * v).charpoly = X ^ (Fintype.card (V₁ ⊕ V₂) - 1) * (X - C (ρ * (p + q))) := by
    rw [charpoly_rank_one u v]; congr 3; rw [Fintype.sum_sum_type]
    simp only [u, v, of_apply, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, nsmul_eq_mul]
    change p * (ρ / p * q) + q * (-ρ / q * -p) = ρ * (p + q); field_simp [hp, hq]; ring
  rw [hsum, huv_cp, charpoly_fromBlocks_zero₁₂] at hcp
  have hr := congrArg Polynomial.roots (cancel_X_pow Fintype.card_pos hcp)
  have hne : A₁.charpoly * B₁.charpoly ≠ 0 :=
    mul_ne_zero (charpoly_monic _).ne_zero (charpoly_monic _).ne_zero
  rw [roots_mul (mul_ne_zero hne (X_sub_C_ne_zero _)), roots_mul hne, roots_X_sub_C,
    roots_mul (mul_ne_zero X_ne_zero (charpoly_monic _).ne_zero), roots_X,
    charpoly_roots_add_proj hA (mul_ne_zero hρ.ne' hq),
    charpoly_roots_add_proj hB (mul_ne_zero hρ.ne' hp)] at hr
  exact (Multiset.cons_inj_right 0).mp (by
    rw [← Multiset.singleton_add, ← hr]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.add_cons, p, q]
    congr 2; rw [add_comm, add_assoc])

end Join

/-! ### Theorem `thm:kn`: Complete graphs $K_n$ -/
section CompleteGraph

/-- Theorem `thm:kn` (existence): for every `n ≥ 2` and every multiset `S` of `n - 1` positive
reals, `0 ::ₘ S` is Laplacian realizable for $K_n$. -/
theorem isLaplacianRealizable_top_of_pos {n : ℕ} (hn : 2 ≤ n) {S : Multiset ℝ}
    (hcard : S.card = n - 1) (hpos : ∀ x ∈ S, 0 < x) :
    IsLaplacianRealizable (⊤ : SimpleGraph (Fin n)) (0 ::ₘ S) := by
  classical
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    obtain ⟨lam₂, rfl⟩ := Multiset.card_eq_one.mp hcard
    exact (isLaplacianRealizable_top_fin_two_iff lam₂).mpr
      (hpos lam₂ (Multiset.mem_singleton_self _))
  | succ k hk ih =>
    have hne_fin : S.toFinset.Nonempty := by
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero fun (h : S = 0) ↦ by
        rw [h, Multiset.card_zero] at hcard; omega
      exact ⟨x, Multiset.mem_toFinset.mpr hx⟩
    let m : ℝ := S.toFinset.min' hne_fin
    have hm_mem : m ∈ S := Multiset.mem_toFinset.mp (Finset.min'_mem _ _)
    have hm_le : ∀ x ∈ S, m ≤ x := fun x hx ↦ Finset.min'_le _ _ (Multiset.mem_toFinset.mpr hx)
    let ρ : ℝ := m / ((k + 1 : ℕ) : ℝ); have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hρ_pos : 0 < ρ := div_pos (hpos m hm_mem) hk1_pos
    have hρ_lt : ρ < m := (div_lt_iff₀ hk1_pos).mpr (by
      have : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
      nlinarith [hpos m hm_mem])
    let S' : Multiset ℝ := (S.erase m).map (· - ρ)
    obtain ⟨A, hA, hAspec⟩ := isLaplacianRealizable_iff.mp (ih (S := S')
      (by rw [Multiset.card_map, Multiset.card_erase_of_mem hm_mem, hcard, Nat.pred_eq_sub_one]
          omega) fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
        linarith [hm_le x (Multiset.mem_of_mem_erase hx), hρ_lt])
    have hB : MemGenLaplacian (⊤ : SimpleGraph (Fin 1)) (0 : Matrix (Fin 1) (Fin 1) ℝ) :=
      memGenLaplacian_iff.mpr ⟨by simp,
        fun i j hij ↦ absurd (Subsingleton.elim i j) ((top_adj i j).mp hij),
        fun i j hne _ ↦ absurd (Subsingleton.elim i j) hne, fun _ ↦ by simp⟩
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hMspec' : (joinLaplacian A (0 : Matrix (Fin 1) (Fin 1) ℝ) ρ).charpoly.roots = 0 ::ₘ S := by
      rw [charpoly_roots_joinLaplacian hA hB hρ_pos, hAspec,
        show (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly.roots = {0} by
          rw [show (0 : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X by
            simp [Matrix.charpoly, det_unique], roots_X]]
      simp only [Fintype.card_fin, Nat.cast_one, mul_one, Multiset.erase_cons_head,
        Multiset.erase_singleton, Multiset.map_zero, add_zero]
      rw [show ρ * ((k : ℝ) + 1) = m by
          simp only [ρ, show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
          field_simp [hk1_pos.ne'],
        show S'.map (· + ρ) = S.erase m by
          simp only [S', Multiset.map_map, Function.comp_def, sub_add_cancel, Multiset.map_id'],
        show ({0, m} : Multiset ℝ) + S.erase m = 0 ::ₘ (m ::ₘ S.erase m) by
          simp [Multiset.insert_eq_cons], Multiset.cons_erase hm_mem]
    let e : (⊤ : SimpleGraph (Fin k)).join (⊤ : SimpleGraph (Fin 1)) ≃g
        (⊤ : SimpleGraph (Fin (k + 1))) :=
      { toEquiv := finSumFinEquiv
        map_rel_iff' := by rintro (i | i) (j | j) <;> simp [top_adj, Fin.ext_iff] <;> omega }
    exact (isLaplacianRealizable_iso e).mp (isLaplacianRealizable_iff.mpr ⟨joinLaplacian A 0 ρ,
      joinLaplacian_memGenLaplacian hA hB hρ_pos, hMspec'⟩)

/-- Theorem `thm:kn` (uniqueness): $K_n$ is the only connected graph on `n ≥ 2` vertices that
realizes every spectrum `0 ::ₘ S` with `n - 1` positive reals. -/
theorem eq_top_of_connected_of_forall_isLaplacianRealizable {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hreal : ∀ S : Multiset ℝ, S.card = n - 1 → (∀ x ∈ S, 0 < x) →
      IsLaplacianRealizable G (0 ::ₘ S)) : G = ⊤ := by
  classical
  obtain ⟨L, hL, hspec⟩ := isLaplacianRealizable_iff.mp
    (hreal (Multiset.replicate (n - 1) 1) (Multiset.card_replicate _ _)
      fun x hx ↦ by rw [Multiset.eq_of_mem_replicate hx]; exact zero_lt_one)
  have hroots : L.charpoly.roots = univ.val.map hL.isHermitian.eigenvalues := by
    simpa [RCLike.ofReal_real_eq_id, Function.id_comp] using
      hL.isHermitian.roots_charpoly_eq_eigenvalues
  obtain ⟨k₀, -, hk₀⟩ := Multiset.mem_map.mp
    (by rw [← hroots, hspec]; exact Multiset.mem_cons_self 0 _)
  have hmult0 : (univ.filter fun k : Fin n ↦ hL.isHermitian.eigenvalues k = 0).card = 1 := by
    rw [← count_map_eq_card_filter, ← hroots, hspec, Multiset.count_cons_self,
      Multiset.count_replicate]; simp
  have hne0_eq_one : ∀ k : Fin n, k ≠ k₀ → hL.isHermitian.eigenvalues k = 1 := fun k hk ↦ by
    have hk_ne0 : hL.isHermitian.eigenvalues k ≠ 0 := fun hkz ↦ by
      have h2 := Finset.card_le_card (show ({k, k₀} : Finset (Fin n)) ⊆
          univ.filter fun j ↦ hL.isHermitian.eigenvalues j = 0 by
        intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [hkz]
        · rw [Finset.mem_singleton.mp hj']; simp [hk₀])
      rw [card_pair hk, hmult0] at h2; omega
    have hmem : hL.isHermitian.eigenvalues k ∈ L.charpoly.roots := by
      rw [hroots]; exact Multiset.mem_map_of_mem _ (mem_univ k)
    rw [hspec, Multiset.mem_cons] at hmem
    exact Multiset.eq_of_mem_replicate (hmem.resolve_left hk_ne0)
  let U : Matrix (Fin n) (Fin n) ℝ := hL.isHermitian.eigenvectorUnitary
  have hu_const : ∀ i j : Fin n, U i k₀ = U j k₀ := by
    have hu_mulVec : L *ᵥ (fun i ↦ U i k₀) = 0 := by
      change L *ᵥ ⇑(hL.isHermitian.eigenvectorBasis k₀) = 0
      rw [hL.isHermitian.mulVec_eigenvectorBasis k₀, hk₀, zero_smul]
    exact fun i j ↦ (hL.mulVec_eq_zero_iff_forall_reachable _).mp hu_mulVec i j (hG i j)
  have hU_col : ∑ i : Fin n, U i k₀ * U i k₀ = 1 := by
    simpa [U, Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun
      (mem_unitaryGroup_iff'.mp hL.isHermitian.eigenvectorUnitary.2) k₀) k₀
  have hu_pos : ∀ i j : Fin n, 0 < U i k₀ * U j k₀ := fun i j ↦ by
    rw [hu_const j i]; have hsum : (n : ℝ) * (U i k₀ * U i k₀) = 1 := by
      rw [← hU_col, show (n : ℝ) * (U i k₀ * U i k₀) = ∑ _x : Fin n, U i k₀ * U i k₀ by
        simp [sum_const, nsmul_eq_mul]]
      exact sum_congr rfl fun x _ ↦ by rw [hu_const x i]
    have : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  ext i j; rw [top_adj]; refine ⟨G.ne_of_adj, fun hij ↦ ?_⟩; by_contra hna
  have hzero : L i j = 0 := hL.zero_of_not_adj hij hna
  have hU_row : ∑ k : Fin n, U i k * U j k = 0 := by
    simpa [U, Matrix.mul_apply, Matrix.star_apply, one_apply_ne hij] using congrFun (congrFun
      (mem_unitaryGroup_iff.mp hL.isHermitian.eigenvectorUnitary.2) i) j
  have hLij : L i j = -(U i k₀ * U j k₀) := by
    rw [hL.isHermitian.apply_eq_sum_eigenvalues i j]
    simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial]
    rw [← add_sum_erase _ _ (mem_univ k₀), hk₀, zero_mul, zero_mul, zero_add]
    change ∑ k ∈ univ.erase k₀, hL.isHermitian.eigenvalues k * U i k * U j k = _
    rw [sum_congr rfl fun k hk ↦ by rw [hne0_eq_one k (Finset.mem_erase.mp hk).1, one_mul]]
    linarith [add_sum_erase univ (fun k ↦ U i k * U j k) (mem_univ k₀)]
  linarith [hu_pos i j]

end CompleteGraph

/-! ### Theorem `thm:stars`: Stars $K_{1, n-1}$ -/
section Stars

/-- The star-spectrum polynomial
$f(x) = \sum_{k=0}^{m} \frac{\sigma_k}{k+1} x^{m - k}$ (`thm:stars`). -/
noncomputable def starSpecPoly {m : ℕ} (μ : Fin m → ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (m + 1), C ((univ.val.map μ).esymm k / ((k + 1 : ℕ) : ℝ)) * X ^ (m - k)

/-- Definitional equation for `starSpecPoly`. -/
theorem starSpecPoly_def {m : ℕ} (μ : Fin m → ℝ) : starSpecPoly μ =
    ∑ k ∈ Finset.range (m + 1), C ((univ.val.map μ).esymm k / ((k + 1 : ℕ) : ℝ)) * X ^ (m - k) :=
  by rfl

private lemma esymm_univ_map_eq_sum_powersetCard {m : ℕ} (μ : Fin m → ℝ) {k : ℕ} (hk : k ≤ m) :
    (univ.val.map μ).esymm k = ∑ s ∈ (univ : Finset (Fin m)).powersetCard k, ∏ i ∈ s, μ i := by
  have h1 := Multiset.prod_X_add_C_coeff' (univ : Finset (Fin m)).val μ (k := m - k) (by simp)
  have h2 := prod_X_add_C_coeff (univ : Finset (Fin m)) μ (k := m - k) (by simp)
  simp only [card_val, card_univ, Fintype.card_fin, Nat.sub_sub_self hk] at h1 h2
  rw [← h1, ← h2]; rfl

private lemma esymm_univ_map_pos {m : ℕ} {μ : Fin m → ℝ} (hpos : ∀ i, 0 < μ i) {k : ℕ}
    (hk : k ≤ m) : 0 < (univ.val.map μ).esymm k := by
  rw [esymm_univ_map_eq_sum_powersetCard μ hk]
  exact sum_pos (fun _ _ ↦ prod_pos fun i _ ↦ hpos i)
    (powersetCard_nonempty.mpr (by simpa using hk))

private lemma starSpecPoly_coeff {m : ℕ} (μ : Fin m → ℝ) {j : ℕ} (hj : j ≤ m) :
    (starSpecPoly μ).coeff j = (univ.val.map μ).esymm (m - j) / ((m - j + 1 : ℕ) : ℝ) := by
  rw [starSpecPoly_def]; change (lcoeff ℝ j) _ = _; rw [map_sum, sum_eq_single (m - j)]
  · simp [coeff_C_mul, coeff_X_pow, Nat.sub_sub_self hj]
  · intro k hk hne; simp [coeff_C_mul, coeff_X_pow,
      show j ≠ m - k by have := mem_range.mp hk; omega]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

private lemma starSpecPoly_natDegree {m : ℕ} (μ : Fin m → ℝ) : (starSpecPoly μ).natDegree = m :=
  natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [starSpecPoly_def]; change (lcoeff ℝ j) _ = _; rw [map_sum]
    exact sum_eq_zero fun k _ ↦ by simp [coeff_C_mul, coeff_X_pow, show j ≠ m - k by omega])
    (by rw [starSpecPoly_coeff μ le_rfl]; simp)

private lemma starSpecPoly_monic {m : ℕ} (μ : Fin m → ℝ) : (starSpecPoly μ).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, starSpecPoly_natDegree,
    starSpecPoly_coeff μ le_rfl]; simp

private lemma starSpecPoly_eval_pos_of_nonneg {m : ℕ} {μ : Fin m → ℝ} (hpos : ∀ i, 0 < μ i)
    {x : ℝ} (hx : 0 ≤ x) : 0 < (starSpecPoly μ).eval x := by
  rw [starSpecPoly_def]; change 0 < (evalRingHom x) _; rw [map_sum]
  refine sum_pos' (fun k hk ↦ ?_) ⟨m, mem_range.mpr (Nat.lt_succ_self m), ?_⟩
  · simpa using mul_nonneg
      (div_nonneg (esymm_univ_map_pos hpos (by have := mem_range.mp hk; omega)).le (by positivity))
      (pow_nonneg hx _)
  · simpa using div_pos (esymm_univ_map_pos hpos le_rfl) (by positivity)

private lemma det_one_add_allOnes {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ((1 : Matrix ι ι ℝ) + Matrix.of fun _ _ ↦ 1).det = (Fintype.card ι : ℝ) + 1 := by
  let u : Matrix ι Unit ℝ := Matrix.of fun _ _ ↦ 1
  let v : Matrix Unit ι ℝ := Matrix.of fun _ _ ↦ 1
  rw [show (Matrix.of fun (_ _ : ι) ↦ (1 : ℝ)) = u * v by ext i j; simp [u, v, Matrix.mul_apply],
    det_one_add_mul_comm u v,
    show v * u = Matrix.of fun _ _ ↦ (Fintype.card ι : ℝ) by ext i j; simp [u, v, Matrix.mul_apply],
    det_unique]; simp [add_comm]

private def starMatrix {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ :=
  fromBlocks (Matrix.of fun _ _ ↦ ∑ j : Fin m, w j) (Matrix.of fun _ j ↦ -w j)
    (Matrix.of fun i _ ↦ -w i) (Matrix.diagonal w)

private noncomputable def starGram {m : ℕ} (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  let D := Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (w j))
  D * ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ ↦ 1) * D

private lemma memGenLaplacian_star_iff {m : ℕ} (A : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ) :
    MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) A ↔
      ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ A = starMatrix w := by
  constructor
  · intro hA; let w : Fin m → ℝ := fun j ↦ -A (Sum.inl 0) (Sum.inr j)
    refine ⟨w, fun j ↦ neg_pos.mpr (hA.neg_of_adj (by simp [completeBipartiteGraph])), ?_⟩
    ext (a | i) (b | j)
    · rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
      have hrow := hA.row_sum_eq_zero (Sum.inl 0)
      rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hrow
      have hsum : ∑ j : Fin m, A (Sum.inl 0) (Sum.inr j) = -∑ j : Fin m, w j := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ ↦ by simp [w]
      simp only [starMatrix, fromBlocks_apply₁₁, of_apply]; linarith
    · rw [Subsingleton.elim a 0]; simp [starMatrix, w]
    · rw [Subsingleton.elim b 0, hA.isSymm.apply]; simp [starMatrix, w]
    · by_cases hij : i = j
      · subst hij; have hrow := hA.row_sum_eq_zero (Sum.inr i)
        rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hrow
        have hrest : ∑ k : Fin m, A (Sum.inr i) (Sum.inr k) = A (Sum.inr i) (Sum.inr i) :=
          sum_eq_single i (fun k _ hki ↦ hA.zero_of_not_adj (fun h ↦ hki (Sum.inr.inj h).symm)
            (by simp [completeBipartiteGraph])) (fun h ↦ absurd (mem_univ i) h)
        have hsym : A (Sum.inr i) (Sum.inl 0) = -w i := by rw [hA.isSymm.apply]; simp [w]
        simp only [starMatrix, fromBlocks_apply₂₂, diagonal_apply_eq]; linarith
      · rw [hA.zero_of_not_adj (fun h ↦ hij (Sum.inr.inj h)) (by simp [completeBipartiteGraph])]
        simp [starMatrix, diagonal_apply_ne _ hij]
  · rintro ⟨w, hw, rfl⟩; refine memGenLaplacian_iff.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsSymm, starMatrix, fromBlocks_transpose, diagonal_transpose]
      ext (a | i) (b | j) <;> simp
    · rintro (a | i) (b | j) hxy <;> simp [completeBipartiteGraph] at hxy <;> simp [starMatrix, hw]
    · rintro (a | i) (b | j) hne hn
      · exact absurd (Subsingleton.elim a b ▸ rfl) hne
      · simp [completeBipartiteGraph] at hn
      · simp [completeBipartiteGraph] at hn
      · simp [starMatrix, diagonal_apply_ne _ fun h ↦ hne (congrArg Sum.inr h)]
    · rintro (a | i) <;> rw [Fintype.sum_sum_type, Fin.sum_univ_one] <;>
        simp [starMatrix, sum_neg_distrib, diagonal_apply]

private lemma starMatrix_charpoly_and_coeff {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (starMatrix w).charpoly = X * (starGram w).charpoly ∧
      ∀ k ≤ m, (starGram w).charpoly.coeff (m - k) =
        (-1 : ℝ) ^ k * ((k + 1 : ℕ) : ℝ) * (univ.val.map w).esymm k := by
  let N : Matrix (Fin 1 ⊕ Fin m) (Fin m) ℝ :=
    Matrix.of fun x j ↦ Sum.elim (fun _ ↦ 1) (fun i ↦ if i = j then -1 else 0) x
  let D := Matrix.diagonal (fun j : Fin m ↦ Real.sqrt (w j)); let B := N * D
  have hBB : B * Bᵀ = starMatrix w := by
    have hent : ∀ x y, (B * Bᵀ) x y = ∑ k : Fin m, N x k * N y k * w k := fun x y ↦ by
      rw [Matrix.mul_apply]; refine sum_congr rfl fun k _ ↦ ?_
      simp only [B, D, transpose_apply, mul_diagonal]
      rw [show N x k * Real.sqrt (w k) * (N y k * Real.sqrt (w k)) =
        N x k * N y k * (Real.sqrt (w k) * Real.sqrt (w k)) by ring, Real.mul_self_sqrt (hw k)]
    ext (a | i) (b | j) <;> rw [hent]
    · simp [N, starMatrix]
    · simp [N, starMatrix]
    · simp [N, starMatrix]
    · by_cases hij : i = j
      · subst hij; simp [N, starMatrix]
      · simp only [N, starMatrix, fromBlocks_apply₂₂, of_apply, Sum.elim_inr,
          diagonal_apply_ne _ hij]
        exact sum_eq_zero fun k _ ↦ by
          by_cases h1 : i = k; · subst h1; simp [Ne.symm hij]
          simp [h1]
  have hBtB : Bᵀ * B = starGram w := by
    have hNtN : Nᵀ * N = (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun _ _ ↦ 1 := by
      ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [N, transpose_apply, of_apply, Sum.elim_inl, Sum.elim_inr, mul_one,
        Matrix.add_apply, Matrix.one_apply]
      rw [show ∑ k : Fin m, (if k = i then (-1 : ℝ) else 0) * (if k = j then -1 else 0) =
          if i = j then 1 else 0 by
        rw [sum_eq_single i (fun k _ hki ↦ by simp [hki]) (fun h ↦ absurd (mem_univ i) h)]
        by_cases hij : i = j <;> simp [hij], add_comm]
    calc Bᵀ * B = D * (Nᵀ * N) * D := by simp [B, D, transpose_mul, Matrix.mul_assoc]
      _ = starGram w := by rw [hNtN]; rfl
  have hcp : (starMatrix w).charpoly = X * (starGram w).charpoly := by
    have hmul := charpoly_mul_comm_of_le B Bᵀ (by simp)
    rwa [hBB, hBtB, show Fintype.card (Fin 1 ⊕ Fin m) - Fintype.card (Fin m) = 1 by simp, pow_one]
      at hmul
  refine ⟨hcp, fun k hk ↦ ?_⟩; rw [show m - k = Fintype.card (Fin m) - k by simp,
    charpoly_coeff_eq_sum_minors _ k (by simpa using hk), esymm_univ_map_eq_sum_powersetCard w hk,
    mul_assoc]
  simp_rw [mul_sum]; refine sum_congr rfl fun s hs ↦ ?_
  let Ds : Matrix s s ℝ := Matrix.diagonal (fun i : s ↦ Real.sqrt (w i.1))
  have hsubM : (starGram w).submatrix (Subtype.val : s → Fin m) Subtype.val =
      Ds * ((1 : Matrix s s ℝ) + Matrix.of fun _ _ ↦ 1) * Ds := by
    ext i j; simp only [starGram, Ds, submatrix_apply, mul_diagonal, diagonal_mul,
      Matrix.add_apply, Matrix.one_apply, of_apply, Subtype.ext_iff]
  rw [hsubM, det_mul, det_mul, det_one_add_allOnes, det_diagonal, Fintype.card_coe,
    (mem_powersetCard.mp hs).2, mul_right_comm, ← prod_mul_distrib,
    show ∏ i : s, Real.sqrt (w i.1) * Real.sqrt (w i.1) = ∏ i ∈ s, w i by
      rw [← prod_attach s]; exact prod_congr rfl fun i _ ↦ Real.mul_self_sqrt (hw i.1)]
  push_cast; ring

/-- First half of Theorem `thm:stars`: for `m ≥ 1` and positive `μ`, `{0} ∪ μ` is Laplacian
realizable for $K_{1, m}$ iff `starSpecPoly μ` has all `m` roots real. -/
theorem isLaplacianRealizable_star_iff_roots_card {m : ℕ} (hm : 1 ≤ m) {μ : Fin m → ℝ}
    (hpos : ∀ i, 0 < μ i) :
    IsLaplacianRealizable (completeBipartiteGraph (Fin 1) (Fin m)) (0 ::ₘ univ.val.map μ) ↔
      (starSpecPoly μ).roots.card = m := by
  let _ := hm
  have hprod_neg : ∀ k ≤ m, (∏ i : Fin m, (X - C (μ i))).coeff (m - k) =
      (-1 : ℝ) ^ k * (univ.val.map μ).esymm k := fun k hk ↦ by
    have h1 := Multiset.prod_X_add_C_coeff' (univ : Finset (Fin m)).val (fun i ↦ -μ i) (k := m - k)
      (by simp)
    rw [show univ.val.map (fun i ↦ -μ i) = (univ.val.map μ).map (- ·) by
      rw [Multiset.map_map]; rfl, Multiset.esymm_neg] at h1
    change (univ.val.map fun i ↦ X - C (μ i)).prod.coeff (m - k) = _
    simpa only [card_val, card_univ, Fintype.card_fin, Nat.sub_sub_self hk, map_neg,
      sub_eq_add_neg] using h1
  have hpoly_iff : ∀ w : Fin m → ℝ, (∀ i, 0 ≤ w i) → (starSpecPoly μ = ∏ i : Fin m, (X + C (w i)) ↔
      (starGram w).charpoly = ∏ i : Fin m, (X - C (μ i))) := fun w hw ↦ by
    have hdeg_le : ∀ g : Fin m → ℝ, (∏ i : Fin m, (X + C (g i))).natDegree ≤ m :=
      fun g ↦ le_trans (natDegree_prod_le _ _) (by simp)
    have hsub_le : (∏ i : Fin m, (X - C (μ i))).natDegree ≤ m := by
      simpa only [sub_eq_add_neg, ← map_neg] using hdeg_le fun i ↦ -μ i
    simp only [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
    refine forall_congr' fun j ↦ ?_
    by_cases hj : j ≤ m
    · rw [starSpecPoly_coeff μ hj, prod_X_add_C_coeff univ w (by simpa using hj), card_univ,
        Fintype.card_fin, ← esymm_univ_map_eq_sum_powersetCard w (Nat.sub_le m j)]
      conv_rhs => rw [← Nat.sub_sub_self hj]
      rw [(starMatrix_charpoly_and_coeff w hw).2 (m - j) (Nat.sub_le m j),
        hprod_neg (m - j) (Nat.sub_le m j), div_eq_iff (by positivity : ((m - j + 1 : ℕ) : ℝ) ≠ 0)]
      have h2 : (-1 : ℝ) ^ (m - j) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact ⟨fun h ↦ by rw [mul_assoc, mul_comm ((m - j + 1 : ℕ) : ℝ), ← h],
        fun h ↦ (mul_left_cancel₀ h2 (by linarith)).symm⟩
    · have hgt : m < j := not_le.mp hj
      have hgm : (starGram w).charpoly.natDegree < j := by
        rw [charpoly_natDegree_eq_dim]; simp [hgt]
      simp [coeff_eq_zero_of_natDegree_lt ((starSpecPoly_natDegree μ).trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt ((hdeg_le w).trans_lt hgt),
        coeff_eq_zero_of_natDegree_lt hgm, coeff_eq_zero_of_natDegree_lt (hsub_le.trans_lt hgt)]
  rw [isLaplacianRealizable_iff]; constructor
  · rintro ⟨A, hA, hspec⟩; obtain ⟨w, hw, rfl⟩ := (memGenLaplacian_star_iff A).mp hA
    have hMroots : (starGram w).charpoly.roots = univ.val.map μ := by
      have h1 := congrArg Polynomial.roots (starMatrix_charpoly_and_coeff w fun i ↦ (hw i).le).1
      rw [hspec, roots_mul (mul_ne_zero X_ne_zero (charpoly_monic _).ne_zero), roots_X,
        Multiset.singleton_add] at h1
      exact ((Multiset.cons_inj_right 0).mp h1).symm
    have hMcp : (starGram w).charpoly = ∏ i : Fin m, (X - C (μ i)) := by
      have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _)
        (by rw [hMroots, charpoly_natDegree_eq_dim]; simp)
      rw [hMroots, Multiset.map_map] at hfac; exact hfac.symm
    rw [(hpoly_iff w fun i ↦ (hw i).le).mpr hMcp, roots_prod _ _ (prod_ne_zero_iff.mpr fun i _ ↦ by
      rw [show X + C (w i) = X - C (-w i) by simp]; exact X_sub_C_ne_zero _)]
    simp [show ∀ i : Fin m, (X + C (w i)).roots = {-w i} from fun i ↦ by
      rw [show X + C (w i) = X - C (-w i) by simp, roots_X_sub_C]]
  · intro hrcard; let l : List ℝ := (starSpecPoly μ).roots.toList
    have hlen : l.length = m := by rw [Multiset.length_toList, hrcard]
    let w : Fin m → ℝ := fun i ↦ -l[i.val]'(by omega)
    have hw : ∀ i : Fin m, 0 < w i := fun i ↦ by
      have hroot := (mem_roots (starSpecPoly_monic μ).ne_zero).mp
        (Multiset.mem_toList.mp (List.getElem_mem (l := l) (n := i.val) (h := by omega)))
      have hlt : l[i.val]'(by omega) < 0 := by
        by_contra hge; exact (starSpecPoly_eval_pos_of_nonneg hpos (not_lt.mp hge)).ne' hroot
      simp only [w]; linarith
    have hfac : starSpecPoly μ = ∏ i : Fin m, (X + C (w i)) := by
      have hlist : (starSpecPoly μ).roots = univ.val.map (fun i : Fin m ↦ -w i) := by
        have heq : l = List.ofFn (fun i : Fin m ↦ -w i) :=
          List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp [w]
        rw [← Multiset.coe_toList (starSpecPoly μ).roots, show (starSpecPoly μ).roots.toList = l
          from rfl, heq, List.ofFn_eq_map]; rfl
      have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (starSpecPoly_monic μ)
        (by rw [hrcard, starSpecPoly_natDegree])
      rw [hlist, Multiset.map_map] at h1
      change starSpecPoly μ = (univ.val.map fun i : Fin m ↦ X + C (w i)).prod
      simpa only [Function.comp_def, map_neg, sub_neg_eq_add] using h1.symm
    refine ⟨starMatrix w, (memGenLaplacian_star_iff _).mpr ⟨w, hw, rfl⟩, ?_⟩
    rw [(starMatrix_charpoly_and_coeff w fun i ↦ (hw i).le).1, (hpoly_iff w fun i ↦ (hw i).le).mp
      hfac, roots_mul (mul_ne_zero X_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)),
      roots_X, roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
    simp [Multiset.singleton_add]

private lemma monotone_eq_of_map_eq {m : ℕ} {f g : Fin m → ℝ} (hf : Monotone f) (hg : Monotone g)
    (h : univ.val.map f = univ.val.map g) : f = g := by
  have hpw : ∀ {u : Fin m → ℝ}, Monotone u → (List.ofFn u).Pairwise (· ≤ ·) := fun hu ↦
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.length_ofFn] at hi hj
      simpa using hu (show (⟨i, hi⟩ : Fin m) ≤ ⟨j, hj⟩ from hij.le)
  have hperm : (List.ofFn f).Perm (List.ofFn g) := by
    rw [← Multiset.coe_eq_coe, List.ofFn_eq_map, List.ofFn_eq_map]; exact h
  have heq := List.Perm.eq_of_pairwise' (hpw hf) (hpw hg) hperm
  funext i; simpa using congrArg (fun l : List ℝ ↦ l[i.val]?) heq

private lemma rootMultiplicity_derivative_of_isRoot {Q : ℝ[X]} (hQ : Q ≠ 0) {a : ℝ}
    (ha : Q.eval a = 0) : Q.derivative.rootMultiplicity a + 1 = Q.rootMultiplicity a := by
  obtain ⟨R, hQR, hndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ a
  set k := Q.rootMultiplicity a; have hk_pos : 0 < k := (rootMultiplicity_pos hQ).mpr ha
  let S : ℝ[X] := C (k : ℝ) * R + (X - C a) * R.derivative
  have hderiv : Q.derivative = (X - C a) ^ (k - 1) * S := by
    conv_lhs => rw [hQR]
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one,
      show (X - C a) ^ k = (X - C a) ^ (k - 1) * (X - C a) by
        rw [← pow_succ, Nat.sub_add_cancel hk_pos]]
    simp only [S, C_eq_natCast]; ring
  have hSa : S.eval a ≠ 0 := by
    simpa [S] using mul_ne_zero (Nat.cast_ne_zero.mpr hk_pos.ne')
      fun h ↦ hndvd (dvd_iff_isRoot.mpr h)
  rw [hderiv, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
      fun h ↦ hSa (by simp [h])),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hSa, add_zero, Nat.sub_add_cancel hk_pos]

private lemma reverse_prod_X_sub_C {s : Multiset ℝ} (hs : ∀ r ∈ s, r ≠ 0) :
    ((s.map fun r ↦ X - C r).prod).reverse =
      C (s.map (- ·)).prod * (s.map fun r ↦ X - C r⁻¹).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, map_one, mul_one]; rw [← C_1, reverse_C]
  | cons a t ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self _ _)
    have hlin : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
      ext j; rw [coeff_reverse, natDegree_X_sub_C]; rcases j with _ | _ | j
      · simp [revAt_le, mul_inv_cancel₀ ha]
      · simp [revAt_le]
      · simp [revAt_eq_self_of_lt (by omega : 1 < j + 2), coeff_X]
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, hlin,
      ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)]
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]; ring

private lemma roots_card_eq_natDegree_reverse_iff {f : ℝ[X]} (h0 : f.coeff 0 ≠ 0) :
    f.reverse.roots.card = f.natDegree ↔ f.roots.card = f.natDegree := by
  have hrev_deg : f.reverse.natDegree = f.natDegree := by
    rw [reverse_natDegree, natTrailingDegree_eq_zero.mpr (Or.inr h0), Nat.sub_zero]
  have hdir : ∀ g : ℝ[X], g.coeff 0 ≠ 0 → g.roots.card = g.natDegree →
      g.reverse.roots.card = g.natDegree := fun g hg0 hgc ↦ by
    have hgne : g ≠ 0 := fun h ↦ hg0 (by simp [h])
    have hne0 : ∀ r ∈ g.roots, r ≠ 0 := fun r hr h0' ↦ by
      subst h0'; exact hg0 (by simpa [coeff_zero_eq_eval_zero] using (mem_roots hgne).mp hr)
    have hrev : g.reverse =
        C (g.leadingCoeff * (g.roots.map (- ·)).prod) * (g.roots.map fun r ↦ X - C r⁻¹).prod := by
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hgc]
      rw [reverse_mul_of_domain, reverse_C, reverse_prod_X_sub_C hne0, map_mul, mul_assoc]
    have hnot0 : (0 : ℝ[X]) ∉ g.roots.map fun r ↦ X - C r⁻¹ := fun h ↦ by
      obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp h; exact X_sub_C_ne_zero _ hr
    have hcne : g.leadingCoeff * (g.roots.map (- ·)).prod ≠ 0 := mul_ne_zero
      (leadingCoeff_ne_zero.mpr hgne) (Multiset.prod_ne_zero fun h ↦ by
        obtain ⟨r, hr, hr0⟩ := Multiset.mem_map.mp h; exact hne0 r hr (neg_eq_zero.mp hr0))
    rw [hrev, roots_mul (mul_ne_zero (C_ne_zero.mpr hcne) (Multiset.prod_ne_zero hnot0)), roots_C,
      zero_add, roots_multiset_prod _ hnot0]; simp [hgc]
  refine ⟨fun hr ↦ ?_, hdir f h0⟩
  have h2 := hdir f.reverse
    (by rw [coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr fun h ↦ h0 (by simp [h]))
    (by rwa [hrev_deg])
  rwa [Polynomial.reverse, hrev_deg, Polynomial.reverse, reflect_reflect] at h2

private lemma exists_root_Ioo_of_mul_neg {Q : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hneg : Q.eval a * Q.eval b < 0) : ∃ x ∈ Set.Ioo a b, Q.eval x = 0 := by
  have ha : Q.eval a ≠ 0 := fun h ↦ by simp [h] at hneg
  have hb : Q.eval b ≠ 0 := fun h ↦ by simp [h] at hneg
  obtain ⟨x, ⟨hx1, hx2⟩, hxq⟩ : ∃ x ∈ Set.Icc a b, Q.eval x = 0 := by
    rcases lt_or_gt_of_ne ha with h1 | h1
    · exact intermediate_value_Icc hab.le Q.continuousOn ⟨h1.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le Q.continuousOn ⟨by nlinarith, h1.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hx1 fun h ↦ ha (h ▸ hxq), lt_of_le_of_ne hx2 fun h ↦ hb (h ▸ hxq)⟩,
    hxq⟩

private lemma exists_eval_pos_atTop {P : ℝ[X]} (hdeg : 0 < P.natDegree) (hlead : 0 < P.leadingCoeff)
    (B : ℝ) : ∃ M : ℝ, B < M ∧ 0 < P.eval M :=
  ((Filter.eventually_gt_atTop B).and
    ((P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp hdeg)
      hlead.le).eventually (Filter.eventually_gt_atTop (0 : ℝ)))).exists

private lemma interlacing_count_le {k : ℕ} {u : Fin k → ℝ} {v : Fin (k + 1) → ℝ} {a : ℝ}
    (h : ∀ i : Fin k, u i = a → v i.castSucc = a ∧ v i.succ = a) :
    (univ.val.map u).count a ≤ (univ.val.map v).count a - 1 := by
  rw [count_map_eq_card_filter, count_map_eq_card_filter]
  set B := univ.filter fun i : Fin k ↦ u i = a; set A := univ.filter fun j : Fin (k + 1) ↦ v j = a
  by_cases hB : B.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hB
    have hA : A.Nonempty := ⟨i₀.castSucc, by simp [A, (h i₀ (Finset.mem_filter.mp hi₀).2).1]⟩
    have hsub : B.image Fin.castSucc ⊆ A.erase (A.max' hA) := fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; have hi' := h i (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_lt_of_le Fin.castSucc_lt_succ
        (Finset.le_max' A _ (by simp [A, hi'.2]))), by simp [A, hi'.1]⟩
    rw [← card_image_of_injective B (Fin.castSucc_injective k),
      ← card_erase_of_mem (Finset.max'_mem A hA)]; exact Finset.card_le_card hsub
  · rw [not_nonempty_iff_eq_empty.mp hB, Finset.card_empty]; exact Nat.zero_le _

private lemma roots_card_eq_succ_iff_alternating_eval {m : ℕ} (hm : 1 ≤ m)
    {Q : ℝ[X]} (hdeg : Q.natDegree = m + 1) (hlead : 0 < Q.leadingCoeff)
    {c : Fin m → ℝ} (hc_mono : Monotone c) (hderiv : Q.derivative.roots = univ.val.map c) :
    Q.roots.card = m + 1 ↔ ∀ i : Fin m, (-1 : ℝ) ^ (m - 1 - i.val) * Q.eval (c i) ≤ 0 := by
  classical
  have hQ0 : Q ≠ 0 := fun h ↦ by simp [h] at hlead
  have hQd0 : Q.derivative ≠ 0 := fun h ↦ by
    rw [h, roots_zero] at hderiv; have := congrArg Multiset.card hderiv; simp at this; omega
  constructor
  · intro hQcard; let l : List ℝ := Q.roots.sort (· ≤ ·)
    have hllen : l.length = m + 1 := by rw [Multiset.length_sort, hQcard]
    let ρ : Fin (m + 1) → ℝ := fun j ↦ l[j.val]'(by omega)
    have hρ_mono : Monotone ρ := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort Q.roots (· ≤ ·)) i.val j.val
        (by change i.val < l.length; omega) (by change j.val < l.length; omega) hlt
    have hρ_map : univ.val.map ρ = Q.roots := by
      have heq : List.ofFn ρ = l :=
        List.ext_getElem (by simp [hllen]) fun j _ _ ↦ by simp only [List.getElem_ofFn]; rfl
      rw [show univ.val.map ρ = ((List.ofFn ρ : List ℝ) : Multiset ℝ) by
        rw [List.ofFn_eq_map]; rfl, heq]; exact Multiset.sort_eq Q.roots (· ≤ ·)
    have hρ_root : ∀ j, Q.eval (ρ j) = 0 := fun j ↦ (mem_roots hQ0).mp
      (by rw [← hρ_map]; exact Multiset.mem_map_of_mem _ (mem_univ j))
    have hrolle : ∀ i : Fin m, ρ i.castSucc < ρ i.succ →
        ∃ ξ ∈ Set.Ioo (ρ i.castSucc) (ρ i.succ), Q.derivative.eval ξ = 0 := fun i hlt ↦ by
      obtain ⟨ξ, hξ, hd⟩ := exists_deriv_eq_zero hlt Q.continuousOn
        ((hρ_root i.castSucc).trans (hρ_root i.succ).symm)
      exact ⟨ξ, hξ, by rwa [(Q.hasDerivAt ξ).deriv] at hd⟩
    let c' : Fin m → ℝ :=
      fun i ↦ if h : ρ i.castSucc < ρ i.succ then Classical.choose (hrolle i h) else ρ i.castSucc
    have hc'_bounds : ∀ i : Fin m, ρ i.castSucc ≤ c' i ∧ c' i ≤ ρ i.succ := fun i ↦ by
      by_cases h : ρ i.castSucc < ρ i.succ
      · have hs := (Classical.choose_spec (hrolle i h)).1
        simp only [c', h, ↓reduceDIte]; exact ⟨hs.1.le, hs.2.le⟩
      · simp only [c', h, ↓reduceDIte]; exact ⟨le_rfl, hρ_mono (Fin.castSucc_le_succ i)⟩
    have hc'_mono : Monotone c' := fun i j hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      exact (hc'_bounds i).2.trans ((hρ_mono (Nat.succ_le_of_lt hlt)).trans (hc'_bounds j).1)
    have hle_roots : univ.val.map c' ≤ Q.derivative.roots := by
      rw [Multiset.le_iff_count]; intro x; by_cases hx : ∃ j : Fin (m + 1), ρ j = x
      · obtain ⟨j₀, rfl⟩ := hx
        have hcnt_le := interlacing_count_le (u := c') (v := ρ) (a := ρ j₀) fun i hci ↦ by
          have hnotlt : ¬ρ i.castSucc < ρ i.succ := fun hlt ↦ by
            have hξ := (Classical.choose_spec (hrolle i hlt)).1
            rw [show Classical.choose (hrolle i hlt) = ρ j₀ by simpa [c', hlt] using hci] at hξ
            rcases le_or_gt j₀ i.castSucc with h1 | h2
            · linarith [hρ_mono h1, hξ.1]
            · linarith [hρ_mono (show i.succ ≤ j₀ from h2), hξ.2]
          have h1 : ρ i.castSucc = ρ j₀ := by simpa [c', hnotlt] using hci
          exact ⟨h1, le_antisymm (not_lt.mp hnotlt) (hρ_mono (Fin.castSucc_le_succ i)) ▸ h1⟩
        rw [hρ_map, count_roots Q] at hcnt_le; rw [count_roots Q.derivative]
        have hrm := rootMultiplicity_derivative_of_isRoot hQ0 (hρ_root j₀); omega
      · by_cases hx' : ∃ i : Fin m, c' i = x
        · obtain ⟨i₀, hi₀⟩ := hx'
          have hlt_of : ∀ i : Fin m, c' i = x → ρ i.castSucc < ρ i.succ := fun i hci ↦ by
            by_contra hnot; exact hx ⟨i.castSucc, by simpa [c', hnot] using hci⟩
          have hξ : ∀ i : Fin m, c' i = x → x ∈ Set.Ioo (ρ i.castSucc) (ρ i.succ) := fun i hci ↦ by
            rw [← hci]
            simpa [c', hlt_of i hci] using (Classical.choose_spec (hrolle i (hlt_of i hci))).1
          have hcnt1 : (univ.val.map c').count x ≤ 1 := by
            rw [count_map_eq_card_filter]; refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
            have hξi := hξ i (Finset.mem_filter.mp hi).2
            have hξj := hξ j (Finset.mem_filter.mp hj).2
            by_contra hij; rcases lt_or_gt_of_ne hij with h | h
            · linarith [hξi.2, hξj.1, hρ_mono (show i.succ ≤ j.castSucc from h)]
            · linarith [hξj.2, hξi.1, hρ_mono (show j.succ ≤ i.castSucc from h)]
          have hpos' : 1 ≤ Q.derivative.roots.count x := Multiset.count_pos.mpr ((mem_roots
            hQd0).mpr (by rw [← hi₀]; simpa [c', hlt_of i₀ hi₀] using (Classical.choose_spec
            (hrolle i₀ (hlt_of i₀ hi₀))).2))
          omega
        · rw [Multiset.count_eq_zero.mpr fun h ↦ by
            obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h; exact hx' ⟨i, hi⟩]; exact Nat.zero_le _
    have hc_eq : c' = c := monotone_eq_of_map_eq hc'_mono hc_mono
      (by rw [← hderiv]; exact Multiset.eq_of_le_of_card_le hle_roots (by rw [hderiv]; simp))
    have hfac : Q = C Q.leadingCoeff * ∏ j : Fin (m + 1), (X - C (ρ j)) := by
      have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hQcard, hdeg])
      rw [← hρ_map, Multiset.map_map] at h1; exact h1.symm
    intro i; have hci : ρ i.castSucc ≤ c i ∧ c i ≤ ρ i.succ := hc_eq ▸ hc'_bounds i
    rw [hfac, eval_mul, eval_C, eval_prod]
    let R := univ.filter fun j : Fin (m + 1) ↦ i.val < j.val
    let L := univ.filter fun j : Fin (m + 1) ↦ ¬i.val < j.val
    have hRcard : R.card = m - i.val := by
      rw [show R = Finset.Ioi i.castSucc by ext j; simp [R, Fin.lt_def], Fin.card_Ioi]
      simp only [Fin.val_castSucc]; omega
    have hprod_split : (∏ j : Fin (m + 1), (X - C (ρ j)).eval (c i)) =
        (-1 : ℝ) ^ (m - i.val) * ((∏ j ∈ L, (c i - ρ j)) * (∏ j ∈ R, (ρ j - c i))) := by
      rw [← prod_filter_mul_prod_filter_not univ (fun j : Fin (m + 1) ↦ i.val < j.val)]
      have hR : ∏ j ∈ R, (X - C (ρ j)).eval (c i) = (-1 : ℝ) ^ (m - i.val) * ∏ j ∈ R, (ρ j - c i) :=
        by rw [← hRcard, ← prod_const (-1 : ℝ), ← prod_mul_distrib]
           exact prod_congr rfl fun j _ ↦ by simp
      change (∏ j ∈ R, (X - C (ρ j)).eval (c i)) * (∏ j ∈ L, (X - C (ρ j)).eval (c i)) = _
      rw [hR]; simp only [eval_sub, eval_X, eval_C]; ring
    have hLnn : 0 ≤ ∏ j ∈ L, (c i - ρ j) := prod_nonneg fun j hj ↦ by
      have hle : j ≤ i.castSucc := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
      linarith [hρ_mono hle, hci.1]
    have hRnn : 0 ≤ ∏ j ∈ R, (ρ j - c i) := prod_nonneg fun j hj ↦ by
      linarith [hρ_mono (show i.succ ≤ j from (Finset.mem_filter.mp hj).2), hci.2]
    have hsign : (-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (m - i.val) = -1 := by
      rw [← pow_add, show m - 1 - i.val + (m - i.val) = 2 * (m - 1 - i.val) + 1 by omega, pow_succ,
        pow_mul]; norm_num
    have hnn := mul_nonneg hlead.le (mul_nonneg hLnn hRnn)
    rw [hprod_split, show (-1 : ℝ) ^ (m - 1 - i.val) * (Q.leadingCoeff * ((-1 : ℝ) ^ (m - i.val) *
        ((∏ j ∈ L, (c i - ρ j)) * (∏ j ∈ R, (ρ j - c i))))) =
        ((-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (m - i.val)) *
          (Q.leadingCoeff * ((∏ j ∈ L, (c i - ρ j)) * (∏ j ∈ R, (ρ j - c i)))) by ring, hsign]
    linarith
  · intro hsign; let P : ℝ[X] := C ((-1 : ℝ) ^ (m + 1)) * Q.comp (-X)
    have hPlead : 0 < P.leadingCoeff := by
      have hc : (Q.comp (-X)).leadingCoeff = (-1 : ℝ) ^ (m + 1) * Q.leadingCoeff := by
        rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, leadingCoeff_comp (by simp)]
        simp [hdeg, mul_comm]
      rw [leadingCoeff_mul, leadingCoeff_C, hc, ← mul_assoc, ← pow_add,
        show m + 1 + (m + 1) = 2 * (m + 1) by omega, pow_mul]; simpa using hlead
    obtain ⟨M₁, hM₁, hPM₁⟩ := exists_eval_pos_atTop (by rw [natDegree_C_mul (pow_ne_zero _ (by
      norm_num)), natDegree_comp, natDegree_neg, natDegree_X]; omega) hPlead (-c ⟨0, hm⟩)
    obtain ⟨M₂, hM₂, hQM₂⟩ := exists_eval_pos_atTop (by omega) hlead (c ⟨m - 1, by omega⟩)
    let b : Fin (m + 2) → ℝ := fun j ↦
      if h0 : j.val = 0 then -M₁ else if hm' : j.val = m + 1 then M₂ else c ⟨j.val - 1, by omega⟩
    have hb_mono : Monotone b := fun j₁ j₂ hij ↦ by
      rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
      dsimp only [b]; split_ifs with h1 hm1 h2 hm2 h2' hm2' <;> try omega
      · linarith [hc_mono (show (⟨0, hm⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from Nat.zero_le _)]
      · linarith [hc_mono (show (⟨0, hm⟩ : Fin m) ≤ ⟨j₂.val - 1, by omega⟩ from Nat.zero_le _)]
      · linarith [hc_mono (show (⟨j₁.val - 1, by omega⟩ : Fin m) ≤ ⟨m - 1, by omega⟩ from by
          simp only [Fin.le_def]; omega)]
      · exact hc_mono (by simp only [Fin.le_def]; omega)
    have hb_sign : ∀ j : Fin (m + 2), 0 ≤ (-1 : ℝ) ^ (m + 1 - j.val) * Q.eval (b j) := fun j ↦ by
      dsimp only [b]; split_ifs with h0 hm'
      · simp only [h0, Nat.sub_zero]; simpa [P, eval_comp] using hPM₁.le
      · simp only [hm', Nat.sub_self, pow_zero, one_mul]; exact hQM₂.le
      · have hi := hsign ⟨j.val - 1, by omega⟩
        rw [show m + 1 - j.val = (m - 1 - (j.val - 1)) + 1 by omega, pow_succ]; nlinarith
    have hex : ∀ k : Fin (m + 1), ∃ x ∈ Set.Icc (b k.castSucc) (b k.succ), Q.eval x = 0 := by
      intro k; by_cases hz1 : Q.eval (b k.castSucc) = 0
      · exact ⟨b k.castSucc, Set.left_mem_Icc.mpr (hb_mono (Fin.castSucc_le_succ k)), hz1⟩
      by_cases hz2 : Q.eval (b k.succ) = 0
      · exact ⟨b k.succ, Set.right_mem_Icc.mpr (hb_mono (Fin.castSucc_le_succ k)), hz2⟩
      have hs1 : 0 < (-1 : ℝ) ^ (m + 1 - k.val) * Q.eval (b k.castSucc) :=
        lt_of_le_of_ne (hb_sign k.castSucc) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz1).symm
      have hs2 : 0 < (-1 : ℝ) ^ (m - k.val) * Q.eval (b k.succ) := by
        simpa [Nat.succ_sub_succ] using
          lt_of_le_of_ne (hb_sign k.succ) (mul_ne_zero (pow_ne_zero _ (by norm_num)) hz2).symm
      have hneg : Q.eval (b k.castSucc) * Q.eval (b k.succ) < 0 := by
        have hpar : (-1 : ℝ) ^ (m + 1 - k.val) * (-1 : ℝ) ^ (m - k.val) = -1 := by
          rw [← pow_add, show m + 1 - k.val + (m - k.val) = 2 * (m - k.val) + 1 by omega, pow_succ,
            pow_mul]; norm_num
        nlinarith [mul_pos hs1 hs2]
      obtain ⟨x, hx, hxq⟩ := exists_root_Ioo_of_mul_neg (lt_of_le_of_ne
        (hb_mono (Fin.castSucc_le_succ k)) fun h ↦ by
          rw [h] at hneg; nlinarith [sq_nonneg (Q.eval (b k.succ))]) hneg
      exact ⟨x, Set.Ioo_subset_Icc_self hx, hxq⟩
    let x : Fin (m + 1) → ℝ := fun k ↦ Classical.choose (hex k)
    have hx_root : ∀ k, Q.eval (x k) = 0 := fun k ↦ (Classical.choose_spec (hex k)).2
    have hx_bounds : ∀ k, b k.castSucc ≤ x k ∧ x k ≤ b k.succ :=
      fun k ↦ (Classical.choose_spec (hex k)).1
    have hc_eq_b : ∀ i : Fin m, c i = b i.castSucc.succ := fun i ↦ by simp [b]; omega
    have hx_le_c : ∀ i : Fin m, x i.castSucc ≤ c i := fun i ↦ hc_eq_b i ▸ (hx_bounds i.castSucc).2
    have hc_le_x : ∀ i : Fin m, c i ≤ x i.succ := fun i ↦ (hc_eq_b i).symm ▸ (hx_bounds i.succ).1
    have hx_mono : Monotone x := Fin.monotone_iff_le_succ.mpr fun i ↦ (hx_le_c i).trans (hc_le_x i)
    have hle_roots : univ.val.map x ≤ Q.roots := by
      rw [Multiset.le_iff_count]; intro a; rw [count_map_eq_card_filter]
      set K := univ.filter fun k : Fin (m + 1) ↦ x k = a; by_cases hK : K.Nonempty
      · let kmax := K.max' hK
        have hkmax : x kmax = a := (Finset.mem_filter.mp (Finset.max'_mem K hK)).2
        let C := univ.filter fun i : Fin m ↦ c i = a
        have hsub : K.erase kmax ⊆ C.image Fin.castSucc := fun k hk ↦ by
          have hkK := (Finset.mem_erase.mp hk).2
          have hlt : k < kmax := lt_of_le_of_ne (Finset.le_max' K k hkK) (Finset.mem_erase.mp hk).1
          let i : Fin m := ⟨k.val, by omega⟩
          have hci : c i = a := le_antisymm
            ((hc_le_x i).trans ((hx_mono (show i.succ ≤ kmax from hlt)).trans hkmax.le))
            (((Finset.mem_filter.mp hkK).2).symm.le.trans (hx_le_c i))
          exact Finset.mem_image.mpr ⟨i, by simp [C, hci], rfl⟩
        have hcard_le : K.card - 1 ≤ Q.derivative.roots.count a := by
          rw [hderiv, count_map_eq_card_filter, ← card_erase_of_mem (Finset.max'_mem K hK),
            ← card_image_of_injective C (Fin.castSucc_injective m)]; exact Finset.card_le_card hsub
        rw [count_roots Q.derivative] at hcard_le; rw [count_roots Q]
        have hrm := rootMultiplicity_derivative_of_isRoot hQ0 (hkmax ▸ hx_root kmax); omega
      · rw [not_nonempty_iff_eq_empty.mp hK, Finset.card_empty]; exact Nat.zero_le _
    exact le_antisymm (hdeg ▸ card_roots' Q) (by simpa using Multiset.card_le_card hle_roots)

private lemma starSpecPoly_roots_card_iff {r : ℕ} {μ : Fin (r + 1) → ℝ} (hmono : Monotone μ)
    (hpos : ∀ i, 0 < μ i) : (starSpecPoly μ).roots.card = r + 1 ↔
      ∀ k : Fin r, (-1 : ℝ) ^ (k.val + 2) * (starSpecPoly μ).eval (-μ ⟨k.val, by omega⟩) ≤ 0 := by
  let m := r + 1; let f : ℝ[X] := starSpecPoly μ
  have hf0 : f.coeff 0 ≠ 0 := by
    rw [starSpecPoly_coeff μ (Nat.zero_le m), Nat.sub_zero]
    exact (div_pos (esymm_univ_map_pos hpos le_rfl) (by positivity)).ne'
  have hfrev_deg : f.reverse.natDegree = m := by
    rw [reverse_natDegree, starSpecPoly_natDegree μ, natTrailingDegree_eq_zero.mpr (Or.inr hf0),
      Nat.sub_zero]
  have hfrev_lead : 0 < f.reverse.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hfrev_deg, coeff_reverse, starSpecPoly_natDegree μ,
      revAt_le le_rfl, Nat.sub_self, starSpecPoly_coeff μ (Nat.zero_le m), Nat.sub_zero]
    exact div_pos (esymm_univ_map_pos hpos le_rfl) (by positivity)
  let Q : ℝ[X] := X * f.reverse
  have hQ_deg : Q.natDegree = m + 1 := by
    rw [natDegree_mul X_ne_zero (leadingCoeff_ne_zero.mp hfrev_lead.ne'), natDegree_X, hfrev_deg,
      add_comm]
  have hQ_lead : 0 < Q.leadingCoeff := by rwa [leadingCoeff_mul, leadingCoeff_X, one_mul]
  let c : Fin m → ℝ := fun i ↦ -(μ i)⁻¹
  have hc_mono : Monotone c := fun i j hij ↦ neg_le_neg (inv_anti₀ (hpos i) (hmono hij))
  have hQ_deriv : Q.derivative = C (∏ i : Fin m, μ i) * ∏ i : Fin m, (X - C (c i)) := by
    have hprod_rev : (∏ i : Fin m, (X + C (μ i))).reverse =
        C (∏ i : Fin m, μ i) * ∏ i : Fin m, (X - C (c i)) := by
      have h1 := reverse_prod_X_sub_C (s := univ.val.map fun i ↦ -μ i) (fun x hx ↦ by
        obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx; exact neg_ne_zero.mpr (hpos i).ne')
      change (univ.val.map fun i ↦ X + C (μ i)).prod.reverse =
        C (univ.val.map fun i ↦ μ i).prod * (univ.val.map fun i ↦ X - C (c i)).prod
      simpa only [Multiset.map_map, Function.comp_def, map_neg, sub_neg_eq_add, neg_neg, inv_neg,
        c] using h1
    rw [← hprod_rev]; ext k; have hpdeg : (∏ i : Fin m, (X + C (μ i))).natDegree = m := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_add_C _)]; simp
    rw [coeff_derivative, coeff_X_mul, coeff_reverse, coeff_reverse,
      starSpecPoly_natDegree μ, hpdeg]
    by_cases hk : k ≤ m
    · rw [revAt_le hk, starSpecPoly_coeff μ (Nat.sub_le m k), Nat.sub_sub_self hk,
        prod_X_add_C_coeff univ μ (by simp [m]), card_univ, Fintype.card_fin, Nat.sub_sub_self hk,
        esymm_univ_map_eq_sum_powersetCard μ hk]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hk1]
    · have h1 := coeff_eq_zero_of_natDegree_lt (p := f.reverse) (n := k) (by omega)
      have h2 := coeff_eq_zero_of_natDegree_lt (p := (∏ i : Fin m, (X + C (μ i))).reverse) (n := k)
        (lt_of_le_of_lt (le_trans (reverse_natDegree_le _) hpdeg.le) (not_le.mp hk))
      rw [coeff_reverse, starSpecPoly_natDegree μ] at h1; rw [coeff_reverse, hpdeg] at h2
      rw [h1, h2, zero_mul]
  have hQd_roots : Q.derivative.roots = univ.val.map c := by
    have hne : (∏ i : Fin m, (X - C (c i))) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _
    rw [hQ_deriv, roots_mul (mul_ne_zero (C_ne_zero.mpr (prod_pos fun i _ ↦ hpos i).ne') hne),
      roots_C, zero_add, roots_prod _ _ hne]; simp
  have hQ_eval : ∀ x : ℝ, x ≠ 0 → Q.eval x = x ^ (m + 1) * f.eval x⁻¹ := fun x hx ↦ by
    let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have h1 := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) x⁻¹ m f (starSpecPoly_natDegree μ).le
    rw [show ⅟x⁻¹ = x by rw [invOf_eq_inv, inv_inv],
      show f.reflect m = f.reverse by rw [Polynomial.reverse, starSpecPoly_natDegree μ],
      Polynomial.eval₂_id, Polynomial.eval₂_id] at h1
    have hrev : f.reverse.eval x = x ^ m * f.eval x⁻¹ := by
      rw [← mul_one (f.reverse.eval x), ← one_pow m, ← inv_mul_cancel₀ hx, mul_pow, ← mul_assoc,
        h1, mul_comm]
    simp only [Q, eval_mul, eval_X, hrev]; ring
  have hQ_last_neg : Q.eval (c ⟨r, Nat.lt_succ_self r⟩) < 0 := by
    have hlt0 : c ⟨r, Nat.lt_succ_self r⟩ < 0 := neg_lt_zero.mpr (inv_pos.mpr (hpos _))
    have hmonoQ : StrictMonoOn (fun t ↦ Q.eval t) (Set.Icc (c ⟨r, Nat.lt_succ_self r⟩) 0) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) Q.continuousOn fun t ht ↦ by
        simp only [interior_Icc, Set.mem_Ioo] at ht
        rw [(Q.hasDerivAt t).deriv, hQ_deriv, eval_mul, eval_C, eval_prod]
        refine mul_pos (prod_pos fun i _ ↦ hpos i) (prod_pos fun i _ ↦ ?_)
        simp only [eval_sub, eval_X, eval_C, sub_pos]
        exact lt_of_le_of_lt (hc_mono (Nat.le_of_lt_succ i.isLt)) ht.1
    simpa [Q] using hmonoQ (Set.left_mem_Icc.mpr hlt0.le) (Set.right_mem_Icc.mpr hlt0.le) hlt0
  have hcard_iff : f.roots.card = m ↔ Q.roots.card = m + 1 := by
    have hdegf : f.natDegree = m := starSpecPoly_natDegree μ
    have hQr : Q.roots = 0 ::ₘ f.reverse.roots := by
      rw [roots_mul (mul_ne_zero X_ne_zero (leadingCoeff_ne_zero.mp hfrev_lead.ne')), roots_X,
        Multiset.singleton_add]
    rw [← hdegf, ← roots_card_eq_natDegree_reverse_iff hf0, hdegf, hQr, Multiset.card_cons]; omega
  change f.roots.card = m ↔ _
  rw [hcard_iff, roots_card_eq_succ_iff_alternating_eval (Nat.succ_pos r) hQ_deg hQ_lead hc_mono
    hQd_roots]
  have hsign_iff : ∀ i : Fin m, (-1 : ℝ) ^ (m - 1 - i.val) * Q.eval (c i) ≤ 0 ↔
      (-1 : ℝ) ^ (i.val + 2) * f.eval (-μ i) ≤ 0 := fun i ↦ by
    rw [hQ_eval (c i) (neg_ne_zero.mpr (inv_ne_zero (hpos i).ne')), show (c i)⁻¹ = -μ i by simp [c],
      show c i ^ (m + 1) = (-1 : ℝ) ^ (m + 1) * (μ i)⁻¹ ^ (m + 1) by simp only [c]; rw [neg_pow]]
    have hpar : (-1 : ℝ) ^ (m - 1 - i.val) * (-1 : ℝ) ^ (m + 1) = (-1 : ℝ) ^ (i.val + 2) := by
      rw [← pow_add, show m - 1 - i.val + (m + 1) = (i.val + 2) + 2 * (m - 1 - i.val) by omega,
        pow_add, pow_mul]; norm_num
    rw [show (-1 : ℝ) ^ (m - 1 - i.val) * ((-1 : ℝ) ^ (m + 1) * (μ i)⁻¹ ^ (m + 1) * f.eval (-μ i)) =
        (μ i)⁻¹ ^ (m + 1) * ((-1 : ℝ) ^ (i.val + 2) * f.eval (-μ i)) by rw [← hpar]; ring]
    have hp := pow_pos (inv_pos.mpr (hpos i)) (m + 1)
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  exact ⟨fun h k ↦ (hsign_iff ⟨k.val, by omega⟩).mp (h ⟨k.val, by omega⟩), fun h i ↦ by
    by_cases hilast : i.val = r
    · rw [show i = ⟨r, Nat.lt_succ_self r⟩ from Fin.ext hilast]; simp [m, hQ_last_neg.le]
    · exact (hsign_iff i).mpr (h ⟨i.val, by omega⟩)⟩

/-- Theorem `thm:stars`: for `n ≥ 2` and `0 < μ 0 ≤ ... ≤ μ (n - 2)`,
`{0, μ 0, ..., μ (n - 2)}` is Laplacian realizable for $K_{1, n-1}$ iff
`(-1)^(k + 2) * (starSpecPoly μ).eval (-μ k) ≤ 0` for all `k : Fin (n - 2)`. -/
theorem isLaplacianRealizable_star_iff {n : ℕ} (hn : 2 ≤ n) {μ : Fin (n - 1) → ℝ}
    (hmono : Monotone μ) (hpos : ∀ i, 0 < μ i) :
    IsLaplacianRealizable (completeBipartiteGraph (Fin 1) (Fin (n - 1))) (0 ::ₘ univ.val.map μ) ↔
      ∀ k : Fin (n - 2),
        (-1 : ℝ) ^ (k.val + 2) * (starSpecPoly μ).eval (-μ ⟨k.val, by omega⟩) ≤ 0 := by
  rcases n with _ | _ | r <;> try omega
  exact (isLaplacianRealizable_star_iff_roots_card (Nat.succ_pos r) hpos).trans
    (starSpecPoly_roots_card_iff hmono hpos)

/-- Corollary of `isLaplacianRealizable_star_iff` transported to
`SimpleGraph.starGraph (⟨0, _⟩ : Fin n)`. -/
theorem isLaplacianRealizable_starGraph_iff {n : ℕ} (hn : 2 ≤ n) {μ : Fin (n - 1) → ℝ}
    (hmono : Monotone μ) (hpos : ∀ i, 0 < μ i) :
    IsLaplacianRealizable (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) (0 ::ₘ univ.val.map μ) ↔
      ∀ k : Fin (n - 2),
        (-1 : ℝ) ^ (k.val + 2) * (starSpecPoly μ).eval (-μ ⟨k.val, by omega⟩) ≤ 0 :=
  (isLaplacianRealizable_iso (starGraphIsoCompleteBipartite n (by omega))).trans
    (isLaplacianRealizable_star_iff hn hmono hpos)

end Stars

/-! ### Examples and Remark (IEPL.tex:356–385): $K_{1,2}$, $K_{1,3}$, and cubic discriminant -/
section StarExamples

private lemma esymm_fin_eq_coeff {m : ℕ} (μ : Fin m → ℝ) (P : ℝ[X])
    (hP : ∏ i : Fin m, (X + C (μ i)) = P) {k : ℕ} (hk : k ≤ m) :
    (univ.val.map μ).esymm k = P.coeff (m - k) := by
  rw [← hP, prod_X_add_C_coeff univ _ (by simp), card_univ, Fintype.card_fin, Nat.sub_sub_self hk,
    esymm_univ_map_eq_sum_powersetCard _ hk]

/-- Example (IEPL.tex:356–362): `f(-lam₂) = (1 / 6) * lam₂ * (3 * lam₂ - lam₃)` for $K_{1,2}$. -/
theorem starSpecPoly_fin_two_eval_neg (lam₂ lam₃ : ℝ) :
    (starSpecPoly ![lam₂, lam₃]).eval (-lam₂) = (1 / 6 : ℝ) * lam₂ * (3 * lam₂ - lam₃) := by
  have hp : ∏ i : Fin 2, (X + C (![lam₂, lam₃] i)) =
      X ^ 2 + C (lam₂ + lam₃) * X + C (lam₂ * lam₃) := by
    rw [Fin.prod_univ_two]; simp only [cons_val_zero, cons_val_one, map_add, map_mul]; ring
  have hc := fun k (hk : k ≤ 2) ↦ esymm_fin_eq_coeff ![lam₂, lam₃] _ hp hk; rw [starSpecPoly_def]
  simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), coeff_add, coeff_C_mul,
    coeff_X_pow, coeff_X, coeff_C]; norm_num; ring

/-- Example (IEPL.tex:356–362): realizability criterion for $K_{1, 2}$ via Theorem `thm:stars`. -/
theorem isLaplacianRealizable_star_three_iff {lam₂ lam₃ : ℝ} (h₂ : 0 < lam₂) (h₂₃ : lam₂ ≤ lam₃) :
    IsLaplacianRealizable (completeBipartiteGraph (Fin 1) (Fin 2)) {0, lam₂, lam₃} ↔
      3 * lam₂ ≤ lam₃ := by
  have hmap : (0 ::ₘ univ.val.map ![lam₂, lam₃]) = {0, lam₂, lam₃} := by
    simp [Fin.univ_succ, Multiset.insert_eq_cons]
  rw [← hmap, isLaplacianRealizable_star_iff (n := 3) (by omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i ↦ by fin_cases i <;> simp [h₂, h₂.trans_le h₂₃])]
  change (∀ k : Fin 1, (-1 : ℝ) ^ (k.val + 2) * (starSpecPoly ![lam₂, lam₃]).eval
    (-![lam₂, lam₃] ⟨k.val, by omega⟩) ≤ 0) ↔ 3 * lam₂ ≤ lam₃
  simp only [Fin.forall_fin_one, Fin.val_zero, zero_add]
  have hev : (starSpecPoly ![lam₂, lam₃]).eval (-![lam₂, lam₃] ⟨0, by omega⟩) =
      (1 / 6 : ℝ) * lam₂ * (3 * lam₂ - lam₃) := starSpecPoly_fin_two_eval_neg lam₂ lam₃
  rw [hev]; norm_num; constructor <;> intro h <;> nlinarith

private lemma prod_X_add_C_fin_three (lam₂ lam₃ lam₄ : ℝ) :
    ∏ i : Fin 3, (X + C (![lam₂, lam₃, lam₄] i)) =
      X ^ 3 + C (lam₂ + lam₃ + lam₄) * X ^ 2 + C (lam₂ * lam₃ + lam₂ * lam₄ + lam₃ * lam₄) * X +
        C (lam₂ * lam₃ * lam₄) := by
  rw [Fin.prod_univ_three]; simp only [cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons, map_add, map_mul]; ring

private lemma starSpecPoly_fin_three_eval (lam₂ lam₃ lam₄ x : ℝ) :
    (starSpecPoly ![lam₂, lam₃, lam₄]).eval x =
      x ^ 3 + (lam₂ + lam₃ + lam₄) / 2 * x ^ 2 +
        (lam₂ * lam₃ + lam₂ * lam₄ + lam₃ * lam₄) / 3 * x + (lam₂ * lam₃ * lam₄) / 4 := by
  have hc := fun k (hk : k ≤ 3) ↦
    esymm_fin_eq_coeff ![lam₂, lam₃, lam₄] _ (prod_X_add_C_fin_three lam₂ lam₃ lam₄) hk
  rw [starSpecPoly_def]
  simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, eval_add, eval_mul, eval_C,
    eval_pow, eval_X, hc 0 (by omega), hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
    coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num

/-- Example (IEPL.tex:364–376): `f(-lam₂)` for $K_{1, 3}$ when `lam₂ + lam₃ + lam₄ = 6`. -/
theorem starSpecPoly_fin_three_eval_neg_first {lam₂ lam₃ lam₄ : ℝ} (hsum : lam₂ + lam₃ + lam₄ = 6) :
    (starSpecPoly ![lam₂, lam₃, lam₄]).eval (-lam₂) =
      (1 / 12 : ℝ) * lam₂ * (-8 * lam₂ ^ 2 + lam₂ * lam₃ + lam₃ ^ 2 + 12 * lam₂ - 6 * lam₃) := by
  rw [starSpecPoly_fin_three_eval, show lam₄ = 6 - lam₂ - lam₃ by linarith]; ring

/-- Example (IEPL.tex:364–376): `f(-lam₃)` for $K_{1, 3}$ when `lam₂ + lam₃ + lam₄ = 6`. -/
theorem starSpecPoly_fin_three_eval_neg_second {lam₂ lam₃ lam₄ : ℝ}
    (hsum : lam₂ + lam₃ + lam₄ = 6) :
    (starSpecPoly ![lam₂, lam₃, lam₄]).eval (-lam₃) =
      (1 / 12 : ℝ) * lam₃ * (lam₂ ^ 2 + lam₂ * lam₃ - 8 * lam₃ ^ 2 - 6 * lam₂ + 12 * lam₃) := by
  rw [starSpecPoly_fin_three_eval, show lam₄ = 6 - lam₂ - lam₃ by linarith]; ring

private lemma roots_card_comp_X_sub_C (p : ℝ[X]) (a : ℝ) :
    (p.comp (X - C a)).roots.card = p.roots.card := by
  have hle : ∀ q : ℝ[X], ∀ b : ℝ, q.roots.card ≤ (q.comp (X - C b)).roots.card := fun q b ↦ by
    by_cases hq : q = 0; · simp [hq]
    have hid : (q.comp (X - C b)).comp (X + C b) = q := by
      rw [comp_assoc]; simp [sub_comp, X_comp, C_comp]
    have hqc : q.comp (X - C b) ≠ 0 := fun h ↦ hq (by rw [← hid, h, zero_comp])
    have hmap : q.roots.map (· + b) ≤ (q.comp (X - C b)).roots := by
      rw [Multiset.le_iff_count]; intro x; rw [count_roots]
      have hcnt : (q.roots.map (· + b)).count x = q.rootMultiplicity (x - b) := by
        rw [← count_roots]; conv_lhs => rw [show x = (x - b) + b by ring]
        exact Multiset.count_map_eq_count' _ _ (add_left_injective b) _
      rw [hcnt]; obtain ⟨R, hqR, _⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq (x - b)
      refine (le_rootMultiplicity_iff hqc).mpr ⟨R.comp (X - C b), ?_⟩; conv_lhs => rw [hqR]
      simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, map_sub]; congr 2; ring
    simpa using Multiset.card_le_card hmap
  refine le_antisymm ?_ (hle p a); have h2 := hle (p.comp (X - C a)) (-a)
  rwa [comp_assoc, sub_comp, X_comp, C_comp, map_neg, sub_neg_eq_add, add_sub_cancel_right, comp_X]
    at h2

private lemma depressed_cubic_roots_card_eq_three_iff (P Q : ℝ) :
    (X ^ 3 + C P * X + C Q : ℝ[X]).roots.card = 3 ↔ 0 ≤ -4 * P ^ 3 - 27 * Q ^ 2 := by
  let q : ℝ[X] := X ^ 3 + C P * X + C Q
  have hlt_deg : (C P * X + C Q).natDegree < (X ^ 3 : ℝ[X]).natDegree := by
    rw [natDegree_X_pow]; exact lt_of_le_of_lt (natDegree_add_le _ _)
      (max_lt (lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)) (by simp))
  have hq_deg : q.natDegree = 3 := by
    rw [show q = X ^ 3 + (C P * X + C Q) by simp [q, add_assoc],
      natDegree_add_eq_left_of_natDegree_lt hlt_deg, natDegree_X_pow]
  have hq_monic : q.Monic := by
    rw [Polynomial.Monic, show q = (C P * X + C Q) + X ^ 3 by simp [q]; ring,
      leadingCoeff_add_of_degree_lt (degree_lt_degree hlt_deg), (monic_X_pow 3).leadingCoeff]
  change q.roots.card = 3 ↔ _; constructor
  · intro hcard
    have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hq_monic (by rw [hcard, hq_deg])
    rcases htl : q.roots.toList with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, _ | _⟩⟩⟩
    all_goals try (have hl := congrArg List.length htl; simp [hcard] at hl; done)
    have hqeq : q = X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X - C (r₁ * r₂ * r₃) := by
      rw [← hfac, ← Multiset.coe_toList q.roots, htl]
      simp only [Multiset.map_coe, List.map_cons, List.map_nil, Multiset.prod_coe, List.prod_cons,
        List.prod_nil, mul_one, map_add, map_mul]; ring
    have hcoeff : ∀ k : ℕ, q.coeff k = (X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X - C (r₁ * r₂ * r₃)).coeff k :=
      fun k ↦ congrArg (fun p ↦ p.coeff k) hqeq
    have hc2 := hcoeff 2; have hc1 := hcoeff 1; have hc0 := hcoeff 0
    simp only [q, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    rw [show -4 * P ^ 3 - 27 * Q ^ 2 = ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 by
      rw [hc1, hc0, show r₃ = -(r₁ + r₂) by linarith]; ring]; exact sq_nonneg _
  · intro hge; rcases lt_or_ge P 0 with hP | hP
    · let u : ℝ := Real.sqrt (-P / 3); have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hu2 : u ^ 2 = -P / 3 := Real.sq_sqrt (by linarith)
      have hqd : q.derivative = C 3 * (X - C (-u)) * (X - C u) := by
        simp only [q, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C, add_zero,
          Nat.cast_ofNat]
        rw [show P = -3 * u ^ 2 by linarith]; simp only [map_neg, map_mul, map_pow, map_ofNat]; ring
      have hqd_roots : q.derivative.roots = univ.val.map ![-u, u] := by
        have hne : (X - C (-u)) * (X - C u) ≠ 0 :=
          mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
        rw [hqd, mul_assoc, roots_mul (mul_ne_zero (by norm_num) hne), roots_C, zero_add,
          roots_mul hne, roots_X_sub_C, roots_X_sub_C]
        change {-u} + {u} = (univ : Finset (Fin 2)).val.map ![-u, u]; simp [Fin.univ_succ]
      have hc_mono : Monotone ![-u, u] := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all; linarith [hu_pos.le]
      rw [roots_card_eq_succ_iff_alternating_eval (m := 2) (by omega) hq_deg
        (by rw [hq_monic.leadingCoeff]; exact zero_lt_one) hc_mono hqd_roots, Fin.forall_fin_two]
      have hev1 : q.eval (-u) = 2 * u ^ 3 + Q := by simp only [q]; simp; nlinarith
      have hev2 : q.eval u = -2 * u ^ 3 + Q := by simp only [q]; simp; nlinarith
      have hu6 : (2 * u ^ 3) ^ 2 = -4 * P ^ 3 / 27 := by
        rw [show (2 * u ^ 3) ^ 2 = 4 * (u ^ 2) ^ 3 by ring, hu2]; ring
      simp only [Fin.val_zero, Fin.val_one, cons_val_zero, cons_val_one, hev1, hev2]
      norm_num; constructor <;> nlinarith [pow_pos hu_pos 3]
    · have hP0 : P = 0 := by
        by_contra hne; have := pow_pos (lt_of_le_of_ne hP (Ne.symm hne)) 3; linarith [sq_nonneg Q]
      have hQ0 : Q = 0 := by subst hP0; nlinarith [sq_nonneg Q]
      subst hP0; subst hQ0; rw [show q = X ^ 3 by simp [q], roots_X_pow]; simp

/-- Remark (IEPL.tex:378–385): under trace normalization `lam₂ + lam₃ + lam₄ = 6`,
`{0, lam₂, lam₃, lam₄}` (`lam₂, lam₃, lam₄ > 0`) is Laplacian realizable for $K_{1, 3}$ iff
`9 * s₂ ^ 2 - 4 * s₂ ^ 3 - 108 * s₃ - 27 * s₃ ^ 2 + 54 * s₂ * s₃ ≥ 0`. -/
theorem isLaplacianRealizable_star_four_iff_discrim {lam₂ lam₃ lam₄ : ℝ} (h₂ : 0 < lam₂)
    (h₃ : 0 < lam₃) (h₄ : 0 < lam₄) (hsum : lam₂ + lam₃ + lam₄ = 6) :
    let s₂ : ℝ := (univ.val.map ![lam₂, lam₃, lam₄]).esymm 2 / 3
    let s₃ : ℝ := (univ.val.map ![lam₂, lam₃, lam₄]).esymm 3 / 4
    IsLaplacianRealizable (completeBipartiteGraph (Fin 1) (Fin 3)) {0, lam₂, lam₃, lam₄} ↔
      0 ≤ 9 * s₂ ^ 2 - 4 * s₂ ^ 3 - 108 * s₃ - 27 * s₃ ^ 2 + 54 * s₂ * s₃ := by
  intro s₂ s₃; have hmap : (0 ::ₘ univ.val.map ![lam₂, lam₃, lam₄]) = {0, lam₂, lam₃, lam₄} := by
    simp [Fin.univ_succ, Multiset.insert_eq_cons]
  rw [← hmap, isLaplacianRealizable_star_iff_roots_card (m := 3) (by omega)
    (fun i ↦ by fin_cases i <;> simp [h₂, h₃, h₄])]
  have h1 : (univ.val.map ![lam₂, lam₃, lam₄]).esymm 1 = 6 := by
    rw [esymm_fin_eq_coeff ![lam₂, lam₃, lam₄] _ (prod_X_add_C_fin_three lam₂ lam₃ lam₄) (by omega),
      ← hsum]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hf_eq : starSpecPoly ![lam₂, lam₃, lam₄] = X ^ 3 + C 3 * X ^ 2 + C s₂ * X + C s₃ := by
    rw [starSpecPoly_def]
    simp only [sum_range_succ, Finset.range_zero, sum_empty, zero_add, Multiset.esymm_zero, h1]
    change C (1 / ((0 + 1 : ℕ) : ℝ)) * X ^ 3 + C (6 / ((1 + 1 : ℕ) : ℝ)) * X ^ 2 +
      C ((univ.val.map ![lam₂, lam₃, lam₄]).esymm 2 / ((2 + 1 : ℕ) : ℝ)) * X ^ 1 +
      C ((univ.val.map ![lam₂, lam₃, lam₄]).esymm 3 / ((3 + 1 : ℕ) : ℝ)) * X ^ 0 = _
    simp only [s₂, s₃]; norm_num
  have hcomp : (starSpecPoly ![lam₂, lam₃, lam₄]).comp (X - C 1) =
      X ^ 3 + C (s₂ - 3) * X + C (s₃ - s₂ + 2) := by
    rw [hf_eq]; simp only [add_comp, mul_comp, pow_comp, X_comp, C_comp]; simp only [map_add,
      map_sub, map_ofNat, map_one]; ring
  rw [← roots_card_comp_X_sub_C _ 1, hcomp, depressed_cubic_roots_card_eq_three_iff,
    show -4 * (s₂ - 3) ^ 3 - 27 * (s₃ - s₂ + 2) ^ 2 =
      9 * s₂ ^ 2 - 4 * s₂ ^ 3 - 108 * s₃ - 27 * s₃ ^ 2 + 54 * s₂ * s₃ by ring]

end StarExamples

end Papers.arxiv_2411_00292
