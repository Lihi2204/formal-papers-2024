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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2411_00292.Defs

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Case of Three Distinct Eigenvalues

Formalizes Subsection 3.2 (`\label{subs:3evals}`, lines 578–874) of Fallat, Gupta, and Lin
(`arXiv:2411.00292`): the uniqueness of the $(1, n - 2, 1)$ ordered multiplicity list for stars
$K_{1, n-1}$ ($n \ge 4$), the general unit-vector characterization of three-eigenvalue spectra
$\{0, \lambda^{(n-2)}, \mu\}$ (`prop:3evals`), the $n = 4$ off-diagonal extremum reformulation
(`rem:4u`), the quadratic system criterion (`obs:agmg`), and the complete three-eigenvalue
characterizations for $\mathrm{Paw}$ (`thm:paw3`), $C_4$ (`thm:c43`), and $K_4 - e$ (`thm:k4e3`).

## Main declarations

- `charpoly_roots_smul_starGraph_lapMatrix`, `memGenLaplacian_starGraph_and_orderedMultList_iff`,
  `charpoly_roots_smul_completeBipartite_star_lapMatrix`,
  `memGenLaplacian_completeBipartite_star_and_orderedMultList_iff` (unlabeled theorem,
  `IEPL.tex:585–590`).
- `isLaplacianRealizable_three_eigenvalues_iff` (`prop:3evals`).
- `isLaplacianRealizable_four_gt_one_iff`, `isLaplacianRealizable_four_lt_one_iff` (`rem:4u`).
- `exists_pos_sq_add_sq_mul_iff` (`obs:agmg`).
- `isLaplacianRealizable_pawGraph_three_iff` (`thm:paw3`).
- `isLaplacianRealizable_cycleGraph_four_three_iff` (`thm:c43`).
- `isLaplacianRealizable_k4MinusEdge_three_iff` (`thm:k4e3`).
-/

public section

namespace Papers.arxiv_2411_00292

open Finset Matrix Polynomial SimpleGraph

/-! ### Private spectral and algebraic helpers -/

private lemma reindex_smul_eq {V W : Type*} (e : V ≃ W) (c : ℝ) (A : Matrix V V ℝ) :
    (c • A).reindex e e = c • A.reindex e e := by
  ext i j; simp

section SpectralHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_filter_eigenvalues_eq {A : Matrix V V ℝ} (hA : A.IsHermitian) (r : ℝ) :
    (Finset.univ.filter fun k : V ↦ hA.eigenvalues k = r).card = A.charpoly.roots.count r := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map, Finset.card_def]
  congr 1; exact Multiset.filter_congr fun _ _ ↦ eq_comm

private lemma exists_unique_eigenvalue_index {A : Matrix V V ℝ} (hA : A.IsHermitian) {r : ℝ}
    (hc : A.charpoly.roots.count r = 1) :
    ∃ k₀ : V, hA.eigenvalues k₀ = r ∧ ∀ k : V, hA.eigenvalues k = r ↔ k = k₀ := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (by rw [card_filter_eigenvalues_eq hA r, hc])
  have hmem : ∀ k : V, hA.eigenvalues k = r ↔ k = k₀ := fun k ↦ by
    simpa using Finset.ext_iff.mp hk₀ k
  exact ⟨k₀, (hmem k₀).mpr rfl, hmem⟩

private lemma eigenvectorUnitary_mul_transpose_apply {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (i j : V) :
    ∑ k : V, (hA.eigenvectorUnitary : Matrix V V ℝ) i k *
      (hA.eigenvectorUnitary : Matrix V V ℝ) j k = (1 : Matrix V V ℝ) i j := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2) i) j
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, star_trivial] using h

private lemma eigenvectorUnitary_transpose_mul_apply {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (k₁ k₂ : V) :
    ∑ i : V, (hA.eigenvectorUnitary : Matrix V V ℝ) i k₁ *
      (hA.eigenvectorUnitary : Matrix V V ℝ) i k₂ = (1 : Matrix V V ℝ) k₁ k₂ := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2) k₁) k₂
  simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, star_trivial] using h

private lemma mulVec_eigenvectorUnitary_col {A : Matrix V V ℝ} (hA : A.IsHermitian) (k : V) :
    A *ᵥ (fun i ↦ (hA.eigenvectorUnitary : Matrix V V ℝ) i k) =
      hA.eigenvalues k • (fun i ↦ (hA.eigenvectorUnitary : Matrix V V ℝ) i k) := by
  ext i
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hAij : ∀ j : V, A i j = ∑ m : V, hA.eigenvalues m *
      (hA.eigenvectorUnitary : Matrix V V ℝ) i m *
      (hA.eigenvectorUnitary : Matrix V V ℝ) j m := fun j ↦ by
    simpa [star_trivial] using hA.apply_eq_sum_eigenvalues i j
  simp_rw [hAij, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ m : V, ∑ j : V,
      hA.eigenvalues m * (hA.eigenvectorUnitary : Matrix V V ℝ) i m *
        (hA.eigenvectorUnitary : Matrix V V ℝ) j m *
        (hA.eigenvectorUnitary : Matrix V V ℝ) j k =
      hA.eigenvalues m * (hA.eigenvectorUnitary : Matrix V V ℝ) i m *
        (1 : Matrix V V ℝ) m k := fun m ↦ by
    have hmul : ∀ j : V,
        hA.eigenvalues m * (hA.eigenvectorUnitary : Matrix V V ℝ) i m *
          (hA.eigenvectorUnitary : Matrix V V ℝ) j m *
          (hA.eigenvectorUnitary : Matrix V V ℝ) j k =
        (hA.eigenvalues m * (hA.eigenvectorUnitary : Matrix V V ℝ) i m) *
          ((hA.eigenvectorUnitary : Matrix V V ℝ) j m *
            (hA.eigenvectorUnitary : Matrix V V ℝ) j k) := fun j ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum, eigenvectorUnitary_transpose_mul_apply hA m k]
  rw [Finset.sum_congr rfl fun m _ ↦ hinner m]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma sum_eigenvectorUnitary_col_zero_of_ne {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h1 : A *ᵥ (1 : V → ℝ) = 0) {k : V} (hk : hA.eigenvalues k ≠ 0) :
    ∑ i : V, (hA.eigenvectorUnitary : Matrix V V ℝ) i k = 0 := by
  let v : V → ℝ := fun i ↦ (hA.eigenvectorUnitary : Matrix V V ℝ) i k
  have hdot : (1 : V → ℝ) ⬝ᵥ (A *ᵥ v) = 0 := by
    calc
      (1 : V → ℝ) ⬝ᵥ (A *ᵥ v) = (1 ᵥ* A) ⬝ᵥ v := Matrix.dotProduct_mulVec 1 A v
      _ = (Aᵀ *ᵥ (1 : V → ℝ)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ (1 : V → ℝ)) ⬝ᵥ v := by rw [isHermitian_iff_isSymm.mp hA]
      _ = 0 := by rw [h1, zero_dotProduct]
  rw [mulVec_eigenvectorUnitary_col hA k, dotProduct_smul, smul_eq_mul] at hdot
  simpa [dotProduct, v] using (mul_eq_zero.mp hdot).resolve_left hk

private lemma eigenvectorUnitary_zero_prod {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (h1 : A *ᵥ (1 : V → ℝ) = 0) {k₀ : V} (hk₀ : ∀ k : V, hA.eigenvalues k = 0 ↔ k = k₀)
    (i j : V) :
    (hA.eigenvectorUnitary : Matrix V V ℝ) i k₀ *
      (hA.eigenvectorUnitary : Matrix V V ℝ) j k₀ = 1 / (Fintype.card V : ℝ) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let c : ℝ := ∑ m : V, U m k₀
  have hzero : ∀ k : V, k ≠ k₀ → ∑ m : V, U m k = 0 := fun k hk ↦
    sum_eigenvectorUnitary_col_zero_of_ne hA h1 (fun h ↦ hk ((hk₀ k).mp h))
  have hconst : ∀ a : V, U a k₀ * c = 1 := fun a ↦ by
    have hsum : ∑ k : V, U a k * (∑ m : V, U m k) = 1 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hrow : ∀ m : V, ∑ k : V, U a k * U m k = (1 : Matrix V V ℝ) a m :=
        fun m ↦ eigenvectorUnitary_mul_transpose_apply hA a m
      simp [hrow, Matrix.one_apply]
    rw [Finset.sum_eq_single k₀] at hsum
    · exact hsum
    · intro k _ hk; rw [hzero k hk, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  have hc_ne : c ≠ 0 := fun hc0 ↦ by have := hconst i; simp [hc0] at this
  have hUi : ∀ a : V, U a k₀ = c⁻¹ := fun a ↦ by
    have ha := hconst a; field_simp [hc_ne] at ha ⊢; linarith
  have hnorm : ∑ a : V, U a k₀ * U a k₀ = 1 := by
    simpa [U] using eigenvectorUnitary_transpose_mul_apply hA k₀ k₀
  simp_rw [hUi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hnorm
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  change U i k₀ * U j k₀ = _
  rw [hUi i, hUi j]; field_simp [hn_ne, hc_ne] at hnorm ⊢; linarith

private lemma charpoly_roots_smul {A : Matrix V V ℝ} (hA : A.IsHermitian) (c : ℝ) :
    (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  let U := star hA.eigenvectorUnitary
  have hconj : Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) U (c • A) =
      diagonal (fun i ↦ c * hA.eigenvalues i) := by
    rw [map_smul, hA.conjStarAlgAut_star_eigenvectorUnitary]; ext i j; simp [diagonal_apply]
  have hsim : (c • A).charpoly = (diagonal (fun i ↦ c * hA.eigenvalues i)).charpoly := by
    rw [← hconj, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← mul_assoc,
      Matrix.mem_unitaryGroup_iff'.mp U.2, one_mul]
  rw [hsim, Matrix.charpoly_diagonal,
    Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero _),
    hA.roots_charpoly_eq_eigenvalues]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, RCLike.ofReal_real_eq_id,
    Multiset.map_map, Function.comp_def, id_eq]

private lemma mem_three_of_annihilates_three {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {a b c : ℝ} (hann : (M - a • 1) * (M - b • 1) * (M - c • 1) = 0)
    {r : ℝ} (hr : r ∈ M.charpoly.roots) :
    r = a ∨ r = b ∨ r = c := by
  rw [hM.roots_charpoly_eq_eigenvalues] at hr
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and] at hr
  obtain ⟨k, rfl⟩ := hr
  let v : V → ℝ := fun i ↦ (hM.eigenvectorUnitary : Matrix V V ℝ) i k
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hnorm := eigenvectorUnitary_transpose_mul_apply hM k k
    have : ∑ i : V, v i * v i = 0 := by simp [h0]
    simp [v] at hnorm this; linarith
  have hstep : ∀ t : ℝ, (M - t • (1 : Matrix V V ℝ)) *ᵥ v = (hM.eigenvalues k - t) • v :=
    fun t ↦ by
      rw [Matrix.sub_mulVec, mulVec_eigenvectorUnitary_col hM k, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_smul]
  have hmul : ((M - a • 1) * (M - b • 1) * (M - c • 1)) *ᵥ v =
      ((hM.eigenvalues k - a) * (hM.eigenvalues k - b) * (hM.eigenvalues k - c)) • v := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hstep c, Matrix.mulVec_smul, hstep b,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hstep a, smul_smul, smul_smul]
    congr 1; ring
  rw [hann, Matrix.zero_mulVec] at hmul
  have hcoeff := (smul_eq_zero.mp hmul.symm).resolve_right hv_ne
  rcases mul_eq_zero.mp hcoeff with hab | hc
  · rcases mul_eq_zero.mp hab with ha | hb
    · exact Or.inl (sub_eq_zero.mp ha)
    · exact Or.inr (Or.inl (sub_eq_zero.mp hb))
  · exact Or.inr (Or.inr (sub_eq_zero.mp hc))

private lemma multiset_eq_three_replicate {s : Multiset ℝ} {a b c : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hmem : ∀ r ∈ s, r = a ∨ r = b ∨ r = c) :
    s = Multiset.replicate (s.count a) a + Multiset.replicate (s.count b) b +
      Multiset.replicate (s.count c) c := by
  ext r
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases ha : r = a
  · subst ha; simp [hab.symm, hac.symm]
  · by_cases hb : r = b
    · subst hb; simp [hab, hbc.symm]
    · by_cases hc : r = c
      · subst hc; simp [hac, hbc]
      · have h0 : s.count r = 0 := Multiset.count_eq_zero.mpr fun hr ↦ by
          rcases hmem r hr with rfl | rfl | rfl <;> contradiction
        simp [h0, Ne.symm ha, Ne.symm hb, Ne.symm hc]

private lemma charpoly_roots_eq_of_annihilates_three {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hann : (M - a • 1) * (M - b • 1) * (M - c • 1) = 0)
    {na nb nc : ℕ} (hcard : na + nb + nc = Fintype.card V)
    (htr : (na : ℝ) * a + (nb : ℝ) * b + (nc : ℝ) * c = M.trace)
    (htr2 : (na : ℝ) * a ^ 2 + (nb : ℝ) * b ^ 2 + (nc : ℝ) * c ^ 2 = (M ^ 2).trace) :
    M.charpoly.roots =
      Multiset.replicate na a + Multiset.replicate nb b + Multiset.replicate nc c := by
  set ca := M.charpoly.roots.count a
  set cb := M.charpoly.roots.count b
  set cc := M.charpoly.roots.count c
  have hrep : M.charpoly.roots =
      Multiset.replicate ca a + Multiset.replicate cb b + Multiset.replicate cc c :=
    multiset_eq_three_replicate hab hac hbc fun r hr ↦ mem_three_of_annihilates_three hM hann hr
  have h0 : (ca : ℝ) + cb + cc = (na : ℝ) + nb + nc := by
    have h := card_charpoly_roots hM
    rw [hrep] at h
    simp only [Multiset.card_add, Multiset.card_replicate] at h
    exact_mod_cast (h.trans hcard.symm)
  have h1 : (ca : ℝ) * a + cb * b + cc * c = (na : ℝ) * a + nb * b + nc * c := by
    have h := sum_charpoly_roots hM
    rw [hrep] at h
    simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul] at h
    linarith
  have h2 : (ca : ℝ) * a ^ 2 + cb * b ^ 2 + cc * c ^ 2 =
      (na : ℝ) * a ^ 2 + nb * b ^ 2 + nc * c ^ 2 := by
    have h := sum_sq_charpoly_roots hM
    rw [hrep] at h
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add, Multiset.sum_replicate,
      nsmul_eq_mul] at h
    linarith
  have hvand : ∀ (x y z : ℝ) (cx cy cz nx ny nz : ℕ), x ≠ y → x ≠ z →
      (cx : ℝ) + cy + cz = nx + ny + nz →
      (cx : ℝ) * x + cy * y + cz * z = nx * x + ny * y + nz * z →
      (cx : ℝ) * x ^ 2 + cy * y ^ 2 + cz * z ^ 2 = nx * x ^ 2 + ny * y ^ 2 + nz * z ^ 2 →
      cx = nx := fun x y z cx cy cz nx ny nz hxy hxz e0 e1 e2 ↦ by
    have hprod : (x - y) * (x - z) * ((cx : ℝ) - nx) = 0 := by
      have hid : (x - y) * (x - z) * ((cx : ℝ) - nx) =
          ((cx : ℝ) * x ^ 2 + cy * y ^ 2 + cz * z ^ 2 - (nx * x ^ 2 + ny * y ^ 2 + nz * z ^ 2)) -
          (y + z) * ((cx * x + cy * y + cz * z) - (nx * x + ny * y + nz * z)) +
          y * z * ((cx + cy + cz) - (nx + ny + nz)) := by ring
      rw [hid, e0, e1, e2]; ring
    have hne : (x - y) * (x - z) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  have hca : ca = na := hvand a b c ca cb cc na nb nc hab hac h0 h1 h2
  have hcb : cb = nb := hvand b a c cb ca cc nb na nc hab.symm hbc
    (by linarith) (by linarith) (by linarith)
  have hcc : cc = nc := hvand c a b cc ca cb nc na nb hac.symm hbc.symm
    (by linarith) (by linarith) (by linarith)
  rw [hrep, hca, hcb, hcc]

private lemma charpoly_roots_one_sub_avg_add_smul_vecMulVec
    (hn : 2 ≤ Fintype.card V) {g : ℝ} (hg0 : g ≠ 0) (hg1 : 1 + g ≠ 0)
    {u : V → ℝ} (hu_norm : ∑ i : V, u i ^ 2 = 1) (hu_sum : ∑ i : V, u i = 0) :
    let B : Matrix V V ℝ :=
      1 - (Matrix.of fun _ _ ↦ 1 / (Fintype.card V : ℝ)) + g • Matrix.vecMulVec u u
    B.charpoly.roots = 0 ::ₘ (1 + g) ::ₘ Multiset.replicate (Fintype.card V - 2) 1 := by
  dsimp only
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  let P : Matrix V V ℝ := Matrix.of fun _ _ ↦ 1 / (Fintype.card V : ℝ)
  let Q : Matrix V V ℝ := Matrix.vecMulVec u u
  let B : Matrix V V ℝ := 1 - P + g • Q
  have hB_herm : B.IsHermitian := isHermitian_iff_isSymm.mpr (by
    ext i j
    simp only [transpose_apply, B, P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm])
  have hPP : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    field_simp [hnR_pos.ne']
  have hQQ : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hterm : ∀ k : V, u i * u k * (u k * u j) = (u i * u j) * u k ^ 2 := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hu_norm, mul_one]
  have hPQ : P * Q = 0 := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hterm : ∀ k : V, 1 / (Fintype.card V : ℝ) * (u k * u j) =
        (1 / (Fintype.card V : ℝ) * u j) * u k := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hu_sum, mul_zero]
  have hQP : Q * P = 0 := by
    ext i j
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    have hterm : ∀ k : V, u i * u k * (1 / (Fintype.card V : ℝ)) =
        (u i * (1 / (Fintype.card V : ℝ))) * u k := fun k ↦ by ring
    simp_rw [hterm, ← Finset.mul_sum, hu_sum, mul_zero]
  have hBB1 : B * (B - 1) = (g + g ^ 2) • Q := by
    have h1 : B - 1 = -P + g • Q := by simp only [B]; abel
    rw [h1]; dsimp only [B]
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_neg, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, hPP, hQQ, hPQ, hQP, smul_zero, neg_zero, smul_smul, ← sq, add_smul]
    abel
  have hann : (B - (0 : ℝ) • 1) * (B - (1 : ℝ) • 1) * (B - (1 + g) • 1) = 0 := by
    simp only [zero_smul, sub_zero, one_smul]
    rw [hBB1]
    have h2 : B - (1 + g) • (1 : Matrix V V ℝ) = -(g • 1) - P + g • Q := by
      simp only [B, add_smul, one_smul]; abel
    rw [h2, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, hQP, hQQ, sub_zero, neg_add_cancel, smul_zero]
  have hBsq : B ^ 2 = 1 - P + (2 * g + g ^ 2) • Q := by
    rw [sq]; dsimp only [B]
    rw [Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mul,
      hPP, hQQ, hPQ, hQP, smul_zero, smul_smul, ← sq, add_smul, two_mul, add_smul]
    abel
  have htrP : P.trace = 1 := by
    simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    exact mul_one_div_cancel hnR_pos.ne'
  have htrQ : Q.trace = 1 := by
    simpa [Matrix.trace, Matrix.diag, Q, Matrix.vecMulVec_apply, sq] using hu_norm
  have htr1 : (1 : Matrix V V ℝ).trace = (Fintype.card V : ℝ) := by simp [Matrix.trace, Matrix.diag]
  have htrB : B.trace = (Fintype.card V : ℝ) - 1 + g := by
    simp only [B, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, htrP,
      htrQ, mul_one]
  have htrB2 : (B ^ 2).trace = (Fintype.card V : ℝ) - 1 + 2 * g + g ^ 2 := by
    rw [hBsq]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1, htrP,
      htrQ, mul_one]
    ring
  have hroots := charpoly_roots_eq_of_annihilates_three hB_herm
    (by norm_num : (0 : ℝ) ≠ 1) hg1.symm (fun h ↦ hg0 (by linarith)) hann
    (na := 1) (nb := Fintype.card V - 2) (nc := 1) (by omega)
    (by rw [htrB, Nat.cast_one, Nat.cast_sub hn]; push_cast; ring)
    (by rw [htrB2, Nat.cast_one, Nat.cast_sub hn]; push_cast; ring)
  rw [hroots, Multiset.replicate_one, Multiset.replicate_one, Multiset.singleton_add, add_comm,
    Multiset.singleton_add, Multiset.cons_swap]

private lemma orderedMultList_eq_three_of_roots {A : Matrix V V ℝ} {r₁ r₂ r₃ : ℝ}
    {m₁ m₂ m₃ : ℕ} (h12 : r₁ < r₂) (h23 : r₂ < r₃) (hm1 : 0 < m₁) (hm2 : 0 < m₂) (hm3 : 0 < m₃)
    (hroots : A.charpoly.roots =
      Multiset.replicate m₁ r₁ + Multiset.replicate m₂ r₂ + Multiset.replicate m₃ r₃) :
    orderedMultList A = [m₁, m₂, m₃] := by
  have h13 : r₁ < r₃ := h12.trans h23
  have hfin : A.charpoly.roots.toFinset = {r₁, r₂, r₃} := by
    ext x
    simp only [hroots, Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_replicate,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl ⟨hm1.ne', rfl⟩)
      · exact Or.inl (Or.inr ⟨hm2.ne', rfl⟩)
      · exact Or.inr ⟨hm3.ne', rfl⟩
  have hsort : ({r₁, r₂, r₃} : Finset ℝ).sort (· ≤ ·) = [r₁, r₂, r₃] := by
    have hperm : List.Perm (({r₁, r₂, r₃} : Finset ℝ).sort (· ≤ ·)) [r₁, r₂, r₃] := by
      refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun x ↦ ?_
      · simp [h12.ne, h13.ne, h23.ne]
      · simp
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) (by simp [h12.le, h13.le, h23.le])
  rw [orderedMultList_def, hfin, hsort]
  simp only [hroots, List.map_cons, List.map_nil, Multiset.count_add, Multiset.count_replicate,
    ↓reduceIte, ite_eq_right h12.ne, ite_eq_right h12.ne', ite_eq_right h13.ne,
    ite_eq_right h13.ne', ite_eq_right h23.ne, ite_eq_right h23.ne', add_zero, zero_add]

private lemma eq_top_of_memGenLaplacian_two_eigenvalues {G : SimpleGraph V} {A : Matrix V V ℝ}
    (hA : MemGenLaplacian G A) {lam : ℝ} (hlam : lam ≠ 0)
    (hspec : A.charpoly.roots = 0 ::ₘ Multiset.replicate (Fintype.card V - 1) lam) :
    G = ⊤ := by
  have h0 : A.charpoly.roots.count 0 = 1 := by
    rw [hspec, Multiset.count_cons_self, Multiset.count_replicate, ite_eq_right hlam]
  obtain ⟨k₀, hk₀_eq, hk₀⟩ := exists_unique_eigenvalue_index hA.isHermitian h0
  have hrest : ∀ k : V, k ≠ k₀ → hA.isHermitian.eigenvalues k = lam := fun k hk ↦ by
    have hmem : hA.isHermitian.eigenvalues k ∈ A.charpoly.roots := by
      rw [hA.isHermitian.roots_charpoly_eq_eigenvalues]
      simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.mem_map, Finset.mem_val,
        Finset.mem_univ, true_and]
      exact ⟨k, rfl⟩
    rw [hspec, Multiset.mem_cons, Multiset.mem_replicate] at hmem
    rcases hmem with h | ⟨_, h⟩
    · exact absurd ((hk₀ k).mp h) hk
    · exact h
  ext i j
  simp only [SimpleGraph.top_adj]
  refine ⟨G.ne_of_adj, fun hij ↦ ?_⟩
  by_contra hnot
  have hzero : A i j = 0 := hA.zero_of_not_adj hij hnot
  let U : Matrix V V ℝ := hA.isHermitian.eigenvectorUnitary
  have hdiff : A i j - lam * (1 : Matrix V V ℝ) i j =
      ∑ k : V, (hA.isHermitian.eigenvalues k - lam) * U i k * U j k := by
    have h1 : A i j = ∑ k : V, hA.isHermitian.eigenvalues k * U i k * U j k := by
      simpa [U, star_trivial] using hA.isHermitian.apply_eq_sum_eigenvalues i j
    have h2 : lam * (1 : Matrix V V ℝ) i j = ∑ k : V, lam * U i k * U j k := by
      rw [← eigenvectorUnitary_mul_transpose_apply hA.isHermitian i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [Finset.sum_eq_single k₀] at hdiff
  · rw [hzero, Matrix.one_apply_ne hij, mul_zero, sub_zero, hk₀_eq, zero_sub] at hdiff
    have hprod := eigenvectorUnitary_zero_prod hA.isHermitian hA.mulVec_one_eq_zero hk₀ i j
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
    have hval : (-lam) * (1 / (Fintype.card V : ℝ)) = 0 := by
      have : (-lam) * U i k₀ * U j k₀ = (-lam) * (U i k₀ * U j k₀) := by ring
      rw [this, hprod] at hdiff; exact hdiff.symm
    rcases mul_eq_zero.mp hval with h1 | h2
    · exact hlam (neg_eq_zero.mp h1)
    · exact (one_div_pos.mpr hn_pos).ne' h2
  · intro k _ hk; rw [hrest k hk, sub_self, zero_mul, zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

private lemma lapMatrix_reindex_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv = H.lapMatrix ℝ := by
  ext i j
  simp only [reindex_apply, submatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.of_apply, ite_eq_right (G.loopless.irrefl _), sub_zero,
      lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.of_apply, ite_eq_right (H.loopless.irrefl _), sub_zero]
    exact congrArg Nat.cast (e.symm.degree_eq i)
  · have hne : e.symm i ≠ e.symm j := e.symm.injective.ne hij
    have hadj : G.Adj (e.symm i) (e.symm j) ↔ H.Adj i j := e.symm.map_adj_iff
    change G.degMatrix ℝ (e.symm i) (e.symm j) - G.adjMatrix ℝ (e.symm i) (e.symm j) =
      H.degMatrix ℝ i j - H.adjMatrix ℝ i j
    simp [degMatrix, adjMatrix, hne, hij, hadj]

end SpectralHelpers

/-! ### Unlabeled Star Theorem (`IEPL.tex:585–590`) -/

section StarUniqueness

private lemma starGraph_lapMatrix_apply {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    (SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)).lapMatrix ℝ i j =
      if i = j then (if i.val = 0 then ((n - 1 : ℕ) : ℝ) else 1)
      else if (i.val = 0 ∧ j.val ≠ 0) ∨ (j.val = 0 ∧ i.val ≠ 0) then -1 else 0 := by
  let z0 : Fin n := ⟨0, hn⟩
  by_cases hij : i = j
  · subst hij
    rw [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      Matrix.of_apply, ite_eq_right ((SimpleGraph.starGraph z0).loopless.irrefl i), sub_zero]
    simp only [↓reduceIte]
    by_cases hi : i.val = 0
    · obtain rfl : i = z0 := Fin.ext hi
      simp [z0, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    · simp only [hi, ↓reduceIte]
      rw [SimpleGraph.degree_starGraph_of_ne_center (fun h ↦ hi (congrArg Fin.val h)), Nat.cast_one]
  · simp only [hij, ↓reduceIte]
    rw [lapMatrix, degMatrix, adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
      zero_sub, Matrix.of_apply]
    by_cases hadj : (SimpleGraph.starGraph z0).Adj i j
    · rw [ite_eq_left hadj]; rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj with ⟨hne, rfl | rfl⟩
      · simp [z0, show j.val ≠ 0 from fun h ↦ hne (Fin.ext h.symm)]
      · simp [z0, show i.val ≠ 0 from fun h ↦ hne (Fin.ext h)]
    · rw [ite_eq_right hadj, neg_zero]; rw [SimpleGraph.starGraph_adj] at hadj
      simp [show i.val ≠ 0 from fun h ↦ hadj ⟨hij, Or.inl (Fin.ext h)⟩,
        show j.val ≠ 0 from fun h ↦ hadj ⟨hij, Or.inr (Fin.ext h)⟩]

private lemma starGraph_lapMatrix_charpoly_roots {n : ℕ} (hn : 2 ≤ n) :
    ((SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ (n : ℝ) ::ₘ Multiset.replicate (n - 2) 1 := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let z0 : Fin n := ⟨0, hn1⟩
  let s1 : ℝ := Real.sqrt (((n : ℝ) - 1) / (n : ℝ))
  let s2 : ℝ := Real.sqrt ((n : ℝ) * ((n : ℝ) - 1))
  let u : Fin n → ℝ := fun i ↦ if i = z0 then s1 else -1 / s2
  have hcard_erase : (Finset.univ.erase z0).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]
  have hsq1 : s1 ^ 2 = ((n : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt (by positivity)
  have hsq2 : s2 ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hpos2 : 0 < s2 := Real.sqrt_pos.mpr (by positivity)
  have hcross : s1 / s2 = 1 / (n : ℝ) := by
    rw [div_eq_div_iff hpos2.ne' hn_pos.ne', one_mul]
    have hsq : (s1 * (n : ℝ)) ^ 2 = s2 ^ 2 := by rw [mul_pow, hsq1, hsq2]; field_simp [hn_pos.ne']
    have hs1_nn : 0 ≤ s1 := Real.sqrt_nonneg _
    nlinarith only [hsq, mul_nonneg hs1_nn hn_pos.le, hpos2]
  have hprod : s1 * s2 = (n : ℝ) - 1 := by
    have h1 : s1 = s2 / (n : ℝ) := by
      rw [div_eq_div_iff hpos2.ne' hn_pos.ne', one_mul] at hcross
      rw [eq_div_iff hn_pos.ne']; exact hcross
    rw [h1, div_mul_eq_mul_div, ← sq, hsq2]; field_simp [hn_pos.ne']
  have hu_norm : ∑ i : Fin n, u i ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ Finset.univ.erase z0, u i ^ 2 = 1 / (n : ℝ) := by
      have hterm : ∀ i ∈ Finset.univ.erase z0, u i ^ 2 = 1 / ((n : ℝ) * ((n : ℝ) - 1)) :=
        fun i hi ↦ by
          simp only [u, (Finset.mem_erase.mp hi).1, ↓reduceIte, div_pow, neg_one_sq, hsq2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_erase, nsmul_eq_mul,
        Nat.cast_sub hn1, Nat.cast_one]
      field_simp [hn_pos.ne', hm_pos.ne']
    simp only [u, ↓reduceIte, hsq1] at hrest ⊢
    rw [hrest]; field_simp [hn_pos.ne']; ring
  have hu_sum : ∑ i : Fin n, u i = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ Finset.univ.erase z0, u i = -((n : ℝ) - 1) / s2 := by
      have hterm : ∀ i ∈ Finset.univ.erase z0, u i = -1 / s2 := fun i hi ↦ by
        simp [u, (Finset.mem_erase.mp hi).1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_erase, nsmul_eq_mul,
        Nat.cast_sub hn1, Nat.cast_one]; ring
    rw [hrest]; simp only [u, ↓reduceIte]; field_simp [hpos2.ne']; linarith
  have hL_eq : (SimpleGraph.starGraph z0).lapMatrix ℝ =
      1 - (Matrix.of fun _ _ ↦ 1 / (Fintype.card (Fin n) : ℝ)) +
        ((n : ℝ) - 1) • Matrix.vecMulVec u u := by
    have hmul_cross : s1 * (-1 / s2) = -(1 / (n : ℝ)) := by rw [← hcross]; ring
    ext i j
    rw [starGraph_lapMatrix_apply hn1 i j]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, Fintype.card_fin]
    by_cases hi : i = z0 <;> by_cases hj : j = z0
    · subst hi; subst hj
      simp only [z0, u, ↓reduceIte, Nat.cast_sub hn1, Nat.cast_one]
      rw [← sq, hsq1]; field_simp [hn_pos.ne']; ring
    · subst hi
      have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp only [u, ↓reduceIte, hj, Ne.symm hj, show z0.val = 0 from rfl, hjv, ne_eq,
        not_false_eq_true, and_self, true_or, hmul_cross]
      field_simp [hn_pos.ne']; ring
    · subst hj
      have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp only [u, ↓reduceIte, hi, show z0.val = 0 from rfl, hiv, ne_eq, not_false_eq_true,
        and_self, or_true]
      rw [mul_comm (-1 / s2) s1, hmul_cross]; field_simp [hn_pos.ne']; ring
    · have hiv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have hjv : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hpr : u i * u j = 1 / ((n : ℝ) * ((n : ℝ) - 1)) := by
        simp only [u, hi, hj, ↓reduceIte]; rw [← sq, div_pow, neg_one_sq, hsq2]
      by_cases hij : i = j
      · subst hij; simp only [hiv, ↓reduceIte, hpr]; field_simp [hn_pos.ne', hm_pos.ne']; ring
      · simp only [hij, hiv, hjv, false_and, or_self, ↓reduceIte, hpr]
        field_simp [hn_pos.ne', hm_pos.ne']; ring
  have hroots := charpoly_roots_one_sub_avg_add_smul_vecMulVec
    (V := Fin n) (by rw [Fintype.card_fin]; exact hn)
    hm_pos.ne' (by linarith : 1 + ((n : ℝ) - 1) ≠ 0) hu_norm hu_sum
  dsimp only at hroots
  rw [hL_eq, hroots, Fintype.card_fin, show (1 : ℝ) + ((n : ℝ) - 1) = (n : ℝ) by ring]

/-- For `2 ≤ n`, the spectrum of `k • (SimpleGraph.starGraph (⟨0, _⟩ : Fin n)).lapMatrix ℝ` is
`{0, k^{(n-2)}, k * n}` (`IEPL.tex:585–590`). -/
theorem charpoly_roots_smul_starGraph_lapMatrix {n : ℕ} (hn : 2 ≤ n) (k : ℝ) :
    (k • (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ (k * (n : ℝ)) ::ₘ Multiset.replicate (n - 2) k := by
  rw [charpoly_roots_smul
      (lapMatrix_memGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n))).isHermitian k,
    starGraph_lapMatrix_charpoly_roots hn]
  simp [Multiset.map_replicate]

/-- For `2 ≤ n`, the spectrum of `k • (completeBipartiteGraph (Fin 1) (Fin (n - 1))).lapMatrix ℝ`
is `{0, k^{(n-2)}, k * n}` (`IEPL.tex:585–590`). -/
theorem charpoly_roots_smul_completeBipartite_star_lapMatrix {n : ℕ} (hn : 2 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj] (k : ℝ) :
    (k • (completeBipartiteGraph (Fin 1) (Fin (n - 1))).lapMatrix ℝ).charpoly.roots =
      0 ::ₘ (k * (n : ℝ)) ::ₘ Multiset.replicate (n - 2) k := by
  let e := starGraphIsoCompleteBipartite n (by omega)
  have hre : (k • (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ).reindex
        e.toEquiv e.toEquiv =
      k • (completeBipartiteGraph (Fin 1) (Fin (n - 1))).lapMatrix ℝ := by
    rw [reindex_smul_eq, lapMatrix_reindex_iso e]
  rw [← hre, Matrix.charpoly_reindex, charpoly_roots_smul_starGraph_lapMatrix hn k]

/-- Unlabeled Star Theorem (`IEPL.tex:585–590`): for `4 ≤ n`, the unique matrices in
$\mathcal{S}_L(K_{1, n-1})$ achieving the ordered multiplicity list `(1, n - 2, 1)` are the
positive scalar multiples `k • (SimpleGraph.starGraph (⟨0, _⟩ : Fin n)).lapMatrix ℝ` (`k > 0`). -/
theorem memGenLaplacian_starGraph_and_orderedMultList_iff {n : ℕ} (hn : 4 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    MemGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) A ∧
        orderedMultList A = [1, n - 2, 1] ↔
      ∃ k : ℝ, 0 < k ∧ A = k • (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)).lapMatrix ℝ := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  let z0 : Fin n := ⟨0, hn1⟩
  constructor
  · rintro ⟨hA, hml⟩
    have hmem_ml : n - 2 ∈ orderedMultList A := by rw [hml]; simp
    rw [orderedMultList_def] at hmem_ml
    simp only [List.mem_map, Finset.mem_sort, Multiset.mem_toFinset] at hmem_ml
    obtain ⟨lam, hlam_mem, hlam_cnt⟩ := hmem_ml
    have h0_cnt : A.charpoly.roots.count 0 = 1 :=
      hA.count_zero_eq_one_of_connected (SimpleGraph.connected_starGraph z0)
    have hlam_ne0 : lam ≠ 0 := fun h0 ↦ by rw [h0, h0_cnt] at hlam_cnt; omega
    have hlam_pos : 0 < lam := hA.pos_of_mem_charpoly_roots_ne_zero hlam_mem hlam_ne0
    have hfinrank :
        Module.finrank ℝ (LinearMap.ker (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toLin') =
          n - 2 := by
      rw [← count_charpoly_roots_eq_finrank_ker hA.isHermitian lam, hlam_cnt]
    have hA_off : ∀ i j : Fin n, i ≠ z0 → j ≠ z0 → i ≠ j → A i j = 0 := fun i j hi hj hij ↦
      hA.zero_of_not_adj hij (by
        rw [SimpleGraph.starGraph_adj]
        exact fun h ↦ h.2.elim hi hj)
    have hA_leaf_diag : ∀ j : Fin n, j ≠ z0 → A j j = -A j z0 := fun j hj ↦ by
      have hrow := hA.row_sum_eq_zero j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single j] at hrow
      · linarith
      · intro k hk hkj; exact hA_off j k hj (Finset.mem_erase.mp hk).1 hkj.symm
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem
    have hA_leaf_pos : ∀ j : Fin n, j ≠ z0 → 0 < A j j := fun j hj ↦ by
      rw [hA_leaf_diag j hj]
      exact neg_pos.mpr (hA.neg_of_adj (SimpleGraph.starGraph_adj.mpr ⟨hj, Or.inr rfl⟩))
    have hker_leaf : ∀ (x : LinearMap.ker (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toLin')
        (j : Fin n), j ≠ z0 → (A j j - lam) * x.1 j = A j j * x.1 z0 := fun x j hj ↦ by
      have hx : ((A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.1) j = 0 :=
        congrFun (LinearMap.mem_ker.mp x.2) j
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hx
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] at hx
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), Finset.sum_eq_single j] at hx
      · rw [hA_leaf_diag j hj] at hx ⊢; linarith
      · intro k hk hkj; rw [hA_off j k hj (Finset.mem_erase.mp hk).1 hkj.symm, zero_mul]
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) hmem
    have hall : ∀ j : Fin n, j ≠ z0 → A j j = lam := by
      by_contra hnot; push Not at hnot
      obtain ⟨j₁, hj₁_ne, hj₁_val⟩ := hnot
      by_cases hex : ∃ j₀ : Fin n, j₀ ≠ z0 ∧ A j₀ j₀ = lam
      · obtain ⟨j₀, hj₀_ne, hj₀_val⟩ := hex
        have hj01 : j₀ ≠ j₁ := fun h ↦ hj₁_val (h ▸ hj₀_val)
        let T : Finset (Fin n) := Finset.univ \ {z0, j₁, j₀}
        have hTcard : Fintype.card T = n - 3 := by
          rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, Finset.card_insert_of_notMem (by simp [hj₁_ne.symm, hj₀_ne.symm]),
            Finset.card_insert_of_notMem (by simp [hj01.symm]), Finset.card_singleton]
        let res : LinearMap.ker (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toLin' →ₗ[ℝ]
            (T → ℝ) :=
          { toFun := fun x i ↦ x.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hres_inj : Function.Injective res := by
          rw [injective_iff_map_eq_zero]; intro x hx
          have hxT : ∀ i : Fin n, i ≠ z0 → i ≠ j₁ → i ≠ j₀ → x.1 i = 0 := fun i hi0 hi1 hi2 ↦
            congrFun hx ⟨i, by simp [T, hi0, hi1, hi2]⟩
          have hxz0 : x.1 z0 = 0 := by
            have h0 := hker_leaf x j₀ hj₀_ne; rw [hj₀_val, sub_self, zero_mul] at h0
            exact (mul_eq_zero.mp h0.symm).resolve_left hlam_ne0
          have hxj1 : x.1 j₁ = 0 := by
            have h1 := hker_leaf x j₁ hj₁_ne; rw [hxz0, mul_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hj₁_val)
          have hxj0 : x.1 j₀ = 0 := by
            have hrow0 : ((A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.1) z0 = 0 :=
              congrFun (LinearMap.mem_ker.mp x.2) z0
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hrow0
            simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxz0, mul_zero, sub_zero, mulVec,
              dotProduct] at hrow0
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0), hxz0, mul_zero, zero_add,
              Finset.sum_eq_single j₀] at hrow0
            · have hAz0j0 : A z0 j₀ = -A j₀ j₀ := by
                linarith [hA.isSymm.apply j₀ z0, hA_leaf_diag j₀ hj₀_ne]
              rw [hAz0j0] at hrow0
              exact (mul_eq_zero.mp hrow0).resolve_left
                (neg_ne_zero.mpr (hA_leaf_pos j₀ hj₀_ne).ne')
            · intro k hk hkj0
              by_cases hkj1 : k = j₁
              · subst hkj1; rw [hxj1, mul_zero]
              · rw [hxT k (Finset.mem_erase.mp hk).1 hkj1 hkj0, mul_zero]
            · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩) hmem
          apply Subtype.ext; ext i
          by_cases hi0 : i = z0; · exact hi0 ▸ hxz0
          by_cases hi1 : i = j₁; · exact hi1 ▸ hxj1
          by_cases hi2 : i = j₀; · exact hi2 ▸ hxj0
          exact hxT i hi0 hi1 hi2
        have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
        rw [hfinrank, Module.finrank_pi ℝ, hTcard] at hle; omega
      · push Not at hex
        let eval0 : LinearMap.ker (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toLin' →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ x.1 z0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have heval_inj : Function.Injective eval0 := by
          rw [injective_iff_map_eq_zero]; intro x hx; apply Subtype.ext; ext i
          by_cases hi0 : i = z0; · exact hi0 ▸ hx
          have hi := hker_leaf x i hi0; rw [show x.1 z0 = 0 from hx, mul_zero] at hi
          exact (mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr (hex i hi0))
        have hle := LinearMap.finrank_le_finrank_of_injective heval_inj
        rw [hfinrank, Module.finrank_self ℝ] at hle; omega
    have hAz0 : ∀ j : Fin n, j ≠ z0 → A j z0 = -lam := fun j hj ↦ by
      linarith [hA_leaf_diag j hj, hall j hj]
    refine ⟨lam, hlam_pos, ?_⟩
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, starGraph_lapMatrix_apply hn1 i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      by_cases hi0 : i = z0
      · subst hi0
        have hrow := hA.row_sum_eq_zero z0
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)] at hrow
        have hsum : ∑ k ∈ Finset.univ.erase z0, A z0 k = -(((n - 1 : ℕ) : ℝ) * lam) := by
          have hterm : ∀ k ∈ Finset.univ.erase z0, A z0 k = -lam := fun k hk ↦ by
            rw [hA.isSymm.apply, hAz0 k (Finset.mem_erase.mp hk).1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
        simp only [show z0.val = 0 from rfl, ↓reduceIte]; linarith
      · simp only [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h), ↓reduceIte, mul_one]
        exact hall i hi0
    · simp only [hij, ↓reduceIte]
      by_cases hi0 : i = z0
      · subst hi0
        simp only [show z0.val = 0 from rfl, show j.val ≠ 0 from fun h ↦ hij (Fin.ext h.symm),
          ne_eq, not_false_eq_true, and_self, true_or, ↓reduceIte]
        rw [hA.isSymm.apply, hAz0 j (Ne.symm hij)]; ring
      · by_cases hj0 : j = z0
        · subst hj0
          simp only [show z0.val = 0 from rfl, show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
            ne_eq, not_false_eq_true, and_self, or_true, ↓reduceIte]
          rw [hAz0 i hi0]; ring
        · simp only [show i.val ≠ 0 from fun h ↦ hi0 (Fin.ext h),
            show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h), false_and, or_self, ↓reduceIte, mul_zero]
          exact hA_off i j hi0 hj0 hij
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(lapMatrix_memGenLaplacian (SimpleGraph.starGraph z0)).smul_pos hk, ?_⟩
    have hrep : (k • (SimpleGraph.starGraph z0).lapMatrix ℝ).charpoly.roots =
        Multiset.replicate 1 0 + Multiset.replicate (n - 2) k +
          Multiset.replicate 1 (k * (n : ℝ)) := by
      rw [charpoly_roots_smul_starGraph_lapMatrix hn2 k, Multiset.replicate_one,
        Multiset.replicate_one, Multiset.singleton_add, add_comm, Multiset.singleton_add,
        Multiset.cons_swap]
    have hkn : k < k * (n : ℝ) := by
      have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith only [hk, h2]
    exact orderedMultList_eq_three_of_roots hk hkn zero_lt_one (by omega) zero_lt_one hrep

/-- Unlabeled Star Theorem (`IEPL.tex:585–590`) stated on Mathlib's
`completeBipartiteGraph (Fin 1) (Fin (n - 1))`: for `4 ≤ n`, the unique matrices achieving the
ordered multiplicity list `(1, n - 2, 1)` are `k • L` with `k > 0`. -/
theorem memGenLaplacian_completeBipartite_star_and_orderedMultList_iff {n : ℕ} (hn : 4 ≤ n)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Adj]
    (A : Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ) :
    MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin (n - 1))) A ∧
        orderedMultList A = [1, n - 2, 1] ↔
      ∃ k : ℝ, 0 < k ∧
        A = k • (completeBipartiteGraph (Fin 1) (Fin (n - 1))).lapMatrix ℝ := by
  let e := starGraphIsoCompleteBipartite n (by omega)
  let B : Matrix (Fin n) (Fin n) ℝ := A.reindex e.symm.toEquiv e.symm.toEquiv
  have hAB : B.reindex e.toEquiv e.toEquiv = A := by
    ext i j
    simp only [B, reindex_apply, submatrix_apply]
    exact congrArg₂ A (e.apply_symm_apply i) (e.apply_symm_apply j)
  have hmem : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin (n - 1))) A ↔
      MemGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) B :=
    ⟨fun h ↦ h.reindex_iso e.symm, fun h ↦ hAB ▸ h.reindex_iso e⟩
  have hml : orderedMultList A = orderedMultList B :=
    orderedMultList_eq_of_charpoly_eq (Matrix.charpoly_reindex e.symm.toEquiv A).symm
  rw [hmem, hml, memGenLaplacian_starGraph_and_orderedMultList_iff hn B]
  constructor
  · rintro ⟨k, hk, hB⟩
    exact ⟨k, hk, by rw [← hAB, hB, reindex_smul_eq, lapMatrix_reindex_iso e]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, by simp only [B, reindex_smul_eq, lapMatrix_reindex_iso e.symm]⟩

end StarUniqueness

/-! ### Proposition `prop:3evals`: Three-eigenvalue characterization -/

section Prop3Evals

/-- Proposition `prop:3evals` (`IEPL.tex:594–621`): for a graph `G` on `n ≥ 3` vertices and
distinct positive reals `lam, mu`, a matrix `A ∈ S_L(G)` exists with spectrum
`{0, lam^{(n-2)}, mu}` iff there exists a unit vector `u` orthogonal to `1` such that
`g * (u i * u j) = 1 / n` on distinct non-edges and `< 1 / n` on edges, where
`g = (mu - lam) / lam`. -/
theorem isLaplacianRealizable_three_eigenvalues_iff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hn : 3 ≤ Fintype.card V) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hlam_mu : lam ≠ mu) :
    IsLaplacianRealizable G (0 ::ₘ mu ::ₘ Multiset.replicate (Fintype.card V - 2) lam) ↔
      let g : ℝ := (mu - lam) / lam
      ∃ u : V → ℝ,
        (∑ i : V, u i ^ 2 = 1) ∧
        (∑ i : V, u i = 0) ∧
        (∀ i j : V, i ≠ j → ¬G.Adj i j → g * (u i * u j) = 1 / (Fintype.card V : ℝ)) ∧
        (∀ i j : V, G.Adj i j → g * (u i * u j) < 1 / (Fintype.card V : ℝ)) := by
  dsimp only
  rw [isLaplacianRealizable_iff]
  set g : ℝ := (mu - lam) / lam
  have hnR_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card V)
  constructor
  · rintro ⟨A, hA, hspec⟩
    have h0_cnt : A.charpoly.roots.count 0 = 1 := by
      rw [hspec, Multiset.count_cons_self, Multiset.count_cons_of_ne hmu.ne,
        Multiset.count_replicate, ite_eq_right hlam.ne']
    have hmu_cnt : A.charpoly.roots.count mu = 1 := by
      rw [hspec, Multiset.count_cons_of_ne hmu.ne', Multiset.count_cons_self,
        Multiset.count_replicate, ite_eq_right hlam_mu]
    obtain ⟨k₀, hk₀_eq, hk₀⟩ := exists_unique_eigenvalue_index hA.isHermitian h0_cnt
    obtain ⟨k₁, hk₁_eq, hk₁⟩ := exists_unique_eigenvalue_index hA.isHermitian hmu_cnt
    have hk01 : k₀ ≠ k₁ := fun h ↦ hmu.ne (hk₀_eq.symm.trans (h ▸ hk₁_eq))
    have hrest : ∀ k : V, k ≠ k₀ → k ≠ k₁ → hA.isHermitian.eigenvalues k = lam :=
      fun k h0 h1 ↦ by
        have hmem : hA.isHermitian.eigenvalues k ∈ A.charpoly.roots := by
          rw [hA.isHermitian.roots_charpoly_eq_eigenvalues]
          simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.mem_map, Finset.mem_val,
            Finset.mem_univ, true_and]
          exact ⟨k, rfl⟩
        rw [hspec, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_replicate] at hmem
        rcases hmem with h | h | ⟨_, h⟩
        · exact absurd ((hk₀ k).mp h) h0
        · exact absurd ((hk₁ k).mp h) h1
        · exact h
    let U : Matrix V V ℝ := hA.isHermitian.eigenvectorUnitary
    let u : V → ℝ := fun i ↦ U i k₁
    have hAij_off : ∀ i j : V, i ≠ j →
        A i j = lam * (g * (u i * u j) - 1 / (Fintype.card V : ℝ)) := fun i j hij ↦ by
      have hdiff : A i j - lam * (1 : Matrix V V ℝ) i j =
          ∑ k : V, (hA.isHermitian.eigenvalues k - lam) * U i k * U j k := by
        have h1 : A i j = ∑ k : V, hA.isHermitian.eigenvalues k * U i k * U j k := by
          simpa [U, star_trivial] using hA.isHermitian.apply_eq_sum_eigenvalues i j
        have h2 : lam * (1 : Matrix V V ℝ) i j = ∑ k : V, lam * U i k * U j k := by
          rw [← eigenvectorUnitary_mul_transpose_apply hA.isHermitian i j, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [h1, h2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      have hpair : ∑ k : V, (hA.isHermitian.eigenvalues k - lam) * U i k * U j k =
          (-lam) * (U i k₀ * U j k₀) + (mu - lam) * (u i * u j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), Finset.sum_eq_single k₁]
        · rw [hk₀_eq, hk₁_eq]; simp only [u]; ring
        · intro k hk hkk1
          rw [hrest k (Finset.mem_erase.mp hk).1 hkk1, sub_self, zero_mul, zero_mul]
        · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨hk01.symm, Finset.mem_univ k₁⟩) hmem
      rw [hpair, eigenvectorUnitary_zero_prod hA.isHermitian hA.mulVec_one_eq_zero hk₀ i j,
        Matrix.one_apply_ne hij, mul_zero, sub_zero] at hdiff
      rw [hdiff, show g = (mu - lam) / lam from rfl]; field_simp [hlam.ne']; ring
    refine ⟨u, ?_, ?_, ?_, ?_⟩
    · simpa [u, U, sq] using eigenvectorUnitary_transpose_mul_apply hA.isHermitian k₁ k₁
    · exact sum_eigenvectorUnitary_col_zero_of_ne hA.isHermitian hA.mulVec_one_eq_zero
        (by rw [hk₁_eq]; exact hmu.ne')
    · intro i j hij hnot
      have hzero : lam * (g * (u i * u j) - 1 / (Fintype.card V : ℝ)) = 0 := by
        rw [← hAij_off i j hij, hA.zero_of_not_adj hij hnot]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hlam.ne')
    · intro i j hadj
      have hneg : lam * (g * (u i * u j) - 1 / (Fintype.card V : ℝ)) < 0 := by
        rw [← hAij_off i j (G.ne_of_adj hadj)]; exact hA.neg_of_adj hadj
      nlinarith only [hneg, hlam]
  · rintro ⟨u, hu_norm, hu_sum, hnon, hadj⟩
    let B : Matrix V V ℝ :=
      1 - (Matrix.of fun _ _ ↦ 1 / (Fintype.card V : ℝ)) + g • Matrix.vecMulVec u u
    have hB_mem : MemGenLaplacian G B := by
      refine memGenLaplacian_iff.mpr ⟨?_, fun i j h ↦ ?_, fun i j hij hnot ↦ ?_, fun i ↦ ?_⟩
      · ext i j
        simp only [transpose_apply, B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]
      · simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne (G.ne_of_adj h), Matrix.of_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, zero_sub]
        linarith [hadj i j h]
      · simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul, zero_sub]
        linarith [hnon i j hij hnot]
      · simp only [B, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [Finset.mem_univ, ↓reduceIte]
        have h1 : (Fintype.card V : ℝ) * (1 / (Fintype.card V : ℝ)) = 1 :=
          mul_one_div_cancel hnR_pos.ne'
        have h2 : ∑ j : V, g * (u i * u j) = 0 := by
          have : ∀ j : V, g * (u i * u j) = (g * u i) * u j := fun j ↦ by ring
          simp_rw [this, ← Finset.mul_sum, hu_sum, mul_zero]
        rw [h1, h2]; ring
    have hg_ne0 : g ≠ 0 := div_ne_zero (sub_ne_zero.mpr hlam_mu.symm) hlam.ne'
    have h1g_eq : 1 + g = mu / lam := by
      rw [show g = (mu - lam) / lam from rfl]; field_simp [hlam.ne']; ring
    have h1g_ne0 : 1 + g ≠ 0 := by rw [h1g_eq]; exact div_ne_zero hmu.ne' hlam.ne'
    have hB_roots : B.charpoly.roots =
        0 ::ₘ (1 + g) ::ₘ Multiset.replicate (Fintype.card V - 2) 1 :=
      charpoly_roots_one_sub_avg_add_smul_vecMulVec (by omega) hg_ne0 h1g_ne0 hu_norm hu_sum
    have hscaled := (isLaplacianRealizable_iff.mpr ⟨B, hB_mem, hB_roots⟩).smul_pos hlam
    have hmap : (0 ::ₘ (1 + g) ::ₘ Multiset.replicate (Fintype.card V - 2) 1).map (lam * ·) =
        0 ::ₘ mu ::ₘ Multiset.replicate (Fintype.card V - 2) lam := by
      simp only [Multiset.map_cons, mul_zero, Multiset.map_replicate, mul_one, h1g_eq,
        mul_div_cancel₀ _ hlam.ne']
    exact isLaplacianRealizable_iff.mp (hmap ▸ hscaled)

end Prop3Evals

/-! ### Remark `rem:4u` and Observation `obs:agmg` (`IEPL.tex:634–658`) -/

section FourVertexHelpers

private lemma multiset_three_four (lam mu : ℝ) :
    (0 ::ₘ mu ::ₘ Multiset.replicate (Fintype.card (Fin 4) - 2) lam) = {0, lam, lam, mu} := by
  rw [Fintype.card_fin]
  change 0 ::ₘ mu ::ₘ lam ::ₘ lam ::ₘ 0 = 0 ::ₘ lam ::ₘ lam ::ₘ mu ::ₘ 0
  congr 1; rw [Multiset.cons_swap]; congr 1
  exact (Multiset.cons_swap lam mu 0).symm

private lemma isLaplacianRealizable_four_iff_unit {G : SimpleGraph (Fin 4)}
    {lam mu : ℝ} (hlam : 0 < lam) :
    IsLaplacianRealizable G {0, lam, lam, mu} ↔ IsLaplacianRealizable G {0, 1, 1, mu / lam} := by
  constructor
  · intro h
    have h1 := h.smul_pos (inv_pos.mpr hlam)
    have hmap : ({0, lam, lam, mu} : Multiset ℝ).map (lam⁻¹ * ·) = {0, 1, 1, mu / lam} := by
      simp [inv_mul_cancel₀ hlam.ne', div_eq_inv_mul]
    rwa [hmap] at h1
  · intro h
    have h1 := h.smul_pos hlam
    have hmap : ({0, 1, 1, mu / lam} : Multiset ℝ).map (lam * ·) = {0, lam, lam, mu} := by
      simp [mul_div_cancel₀ _ hlam.ne']
    rwa [hmap] at h1

private lemma isLaplacianRealizable_four_three_iff_exists_vec {G : SimpleGraph (Fin 4)}
    {mu : ℝ} (hmu : 0 < mu) (hne1 : mu ≠ 1) :
    IsLaplacianRealizable G {0, 1, 1, mu} ↔
      ∃ u : Fin 4 → ℝ,
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) ∧
        (u 0 + u 1 + u 2 + u 3 = 0) ∧
        (∀ i j : Fin 4, i ≠ j → ¬G.Adj i j → (mu - 1) * (u i * u j) = 1 / 4) ∧
        (∀ i j : Fin 4, G.Adj i j → (mu - 1) * (u i * u j) < 1 / 4) := by
  rw [← multiset_three_four 1 mu,
    isLaplacianRealizable_three_eigenvalues_iff (by rw [Fintype.card_fin]; omega)
      zero_lt_one hmu hne1.symm]
  simp only [div_one, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_four]

private lemma pos_and_ne_one_of_isLaplacianRealizable_four {G : SimpleGraph (Fin 4)}
    (hconn : G.Connected) (hne : G ≠ ⊤) {mu : ℝ}
    (h : IsLaplacianRealizable G {0, 1, 1, mu}) :
    0 < mu ∧ mu ≠ 1 := by
  obtain ⟨A, hA, hspec⟩ := isLaplacianRealizable_iff.mp h
  have hmu_ne0 : mu ≠ 0 := fun h0 ↦ by
    have hc := hA.count_zero_eq_one_of_connected hconn
    rw [hspec, h0] at hc
    have hcnt : ({0, 1, 1, 0} : Multiset ℝ).count 0 = 2 := by simp
    omega
  have hmu_pos : 0 < mu := hA.pos_of_mem_charpoly_roots_ne_zero (by rw [hspec]; simp) hmu_ne0
  refine ⟨hmu_pos, fun hmu1 ↦ hne (eq_top_of_memGenLaplacian_two_eigenvalues hA one_ne_zero ?_)⟩
  rw [hspec, hmu1, Fintype.card_fin]; rfl

private lemma exists_non_edge_of_ne_top {V : Type*} {G : SimpleGraph V} (hne : G ≠ ⊤) :
    ∃ i j : V, i ≠ j ∧ ¬G.Adj i j := by
  by_contra h; push Not at h; apply hne; ext i j; exact ⟨G.ne_of_adj, h i j⟩

/-- Remark `rem:4u` (`IEPL.tex:634–641`), case `1 < mu`: for a non-complete 4-vertex graph `G`
and `1 < mu`, `{0, 1, 1, mu}` is Laplacian realizable iff there exists `u : Fin 4 → ℝ` satisfying
`eq:4u` whose maximum off-diagonal outer-product entry equals `1 / (4 * (mu - 1))` (which is
positive) and is achieved precisely on the non-edges of `G`. -/
theorem isLaplacianRealizable_four_gt_one_iff {G : SimpleGraph (Fin 4)} (hne : G ≠ ⊤)
    {mu : ℝ} (hmu : 1 < mu) :
    IsLaplacianRealizable G {0, 1, 1, mu} ↔
      ∃ u : Fin 4 → ℝ,
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) ∧
        (u 0 + u 1 + u 2 + u 3 = 0) ∧
        IsGreatest {r : ℝ | ∃ i j : Fin 4, i ≠ j ∧ u i * u j = r} (1 / (4 * (mu - 1))) ∧
        (∀ i j : Fin 4, i ≠ j → (u i * u j = 1 / (4 * (mu - 1)) ↔ ¬G.Adj i j)) := by
  rw [isLaplacianRealizable_four_three_iff_exists_vec (by linarith) (by linarith)]
  have hsub_pos : 0 < mu - 1 := sub_pos.mpr hmu
  constructor
  · rintro ⟨u, hsq, hsum, hnon, hadj⟩
    obtain ⟨i₀, j₀, hij₀, hnot₀⟩ := exists_non_edge_of_ne_top hne
    have hval_non : ∀ i j : Fin 4, i ≠ j → ¬G.Adj i j → u i * u j = 1 / (4 * (mu - 1)) :=
      fun i j hij hn ↦ by have h := hnon i j hij hn; field_simp [hsub_pos.ne'] at h ⊢; linarith
    have hval_adj : ∀ i j : Fin 4, G.Adj i j → u i * u j < 1 / (4 * (mu - 1)) :=
      fun i j ha ↦ by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (mu - 1))]; linarith [hadj i j ha]
    refine ⟨u, hsq, hsum, ⟨⟨i₀, j₀, hij₀, hval_non i₀ j₀ hij₀ hnot₀⟩, ?_⟩, ?_⟩
    · rintro r ⟨i, j, hij, rfl⟩
      by_cases ha : G.Adj i j
      · exact (hval_adj i j ha).le
      · exact (hval_non i j hij ha).le
    · exact fun i j hij ↦ ⟨fun heq ha ↦ (hval_adj i j ha).ne heq, hval_non i j hij⟩
  · rintro ⟨u, hsq, hsum, ⟨_, hmax⟩, hiff⟩
    refine ⟨u, hsq, hsum, fun i j hij hn ↦ ?_, fun i j ha ↦ ?_⟩
    · rw [(hiff i j hij).mpr hn]; field_simp [hsub_pos.ne']
    · have hij : i ≠ j := G.ne_of_adj ha
      have hlt : u i * u j < 1 / (4 * (mu - 1)) :=
        lt_of_le_of_ne (hmax ⟨i, j, hij, rfl⟩) fun h ↦ (hiff i j hij).mp h ha
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (mu - 1))] at hlt; linarith

/-- Remark `rem:4u` (`IEPL.tex:643–648`), case `0 < mu < 1`: for a non-complete 4-vertex graph `G`
and `0 < mu < 1`, `{0, 1, 1, mu}` is Laplacian realizable iff there exists `u : Fin 4 → ℝ`
satisfying `eq:4u` whose minimum off-diagonal outer-product entry equals `1 / (4 * (mu - 1))`
(which is negative) and is achieved precisely on the non-edges of `G`. -/
theorem isLaplacianRealizable_four_lt_one_iff {G : SimpleGraph (Fin 4)} (hne : G ≠ ⊤)
    {mu : ℝ} (hmu0 : 0 < mu) (hmu1 : mu < 1) :
    IsLaplacianRealizable G {0, 1, 1, mu} ↔
      ∃ u : Fin 4 → ℝ,
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 = 1) ∧
        (u 0 + u 1 + u 2 + u 3 = 0) ∧
        IsLeast {r : ℝ | ∃ i j : Fin 4, i ≠ j ∧ u i * u j = r} (1 / (4 * (mu - 1))) ∧
        (∀ i j : Fin 4, i ≠ j → (u i * u j = 1 / (4 * (mu - 1)) ↔ ¬G.Adj i j)) := by
  rw [isLaplacianRealizable_four_three_iff_exists_vec hmu0 (by linarith)]
  have hsub_neg : mu - 1 < 0 := sub_neg.mpr hmu1
  constructor
  · rintro ⟨u, hsq, hsum, hnon, hadj⟩
    obtain ⟨i₀, j₀, hij₀, hnot₀⟩ := exists_non_edge_of_ne_top hne
    have hval_non : ∀ i j : Fin 4, i ≠ j → ¬G.Adj i j → u i * u j = 1 / (4 * (mu - 1)) :=
      fun i j hij hn ↦ by have h := hnon i j hij hn; field_simp [hsub_neg.ne] at h ⊢; linarith
    have hval_adj : ∀ i j : Fin 4, G.Adj i j → 1 / (4 * (mu - 1)) < u i * u j :=
      fun i j ha ↦ by
        rw [div_lt_iff_of_neg (by linarith : 4 * (mu - 1) < 0)]; linarith [hadj i j ha]
    refine ⟨u, hsq, hsum, ⟨⟨i₀, j₀, hij₀, hval_non i₀ j₀ hij₀ hnot₀⟩, ?_⟩, ?_⟩
    · rintro r ⟨i, j, hij, rfl⟩
      by_cases ha : G.Adj i j
      · exact (hval_adj i j ha).le
      · exact (hval_non i j hij ha).ge
    · exact fun i j hij ↦ ⟨fun heq ha ↦ (hval_adj i j ha).ne' heq, hval_non i j hij⟩
  · rintro ⟨u, hsq, hsum, ⟨_, hmin⟩, hiff⟩
    refine ⟨u, hsq, hsum, fun i j hij hn ↦ ?_, fun i j ha ↦ ?_⟩
    · rw [(hiff i j hij).mpr hn]; field_simp [hsub_neg.ne]
    · have hij : i ≠ j := G.ne_of_adj ha
      have hlt : 1 / (4 * (mu - 1)) < u i * u j :=
        lt_of_le_of_ne (hmin ⟨i, j, hij, rfl⟩) fun h ↦ (hiff i j hij).mp h.symm ha
      rw [div_lt_iff_of_neg (by linarith : 4 * (mu - 1) < 0)] at hlt; linarith

private lemma exists_pos_le_sq_add_sq_mul {alpha beta : ℝ} (hbeta : 0 < beta)
    (hle : 2 * beta ≤ alpha) :
    ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p ≤ q ∧ p ^ 2 + q ^ 2 = alpha ∧ p * q = beta := by
  have h1 : 0 ≤ alpha - 2 * beta := sub_nonneg.mpr hle
  have h2 : 0 ≤ alpha + 2 * beta := by linarith
  let s : ℝ := Real.sqrt (alpha + 2 * beta)
  let d : ℝ := Real.sqrt (alpha - 2 * beta)
  have hds : d < s := Real.sqrt_lt_sqrt h1 (by linarith)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = alpha + 2 * beta := Real.sq_sqrt h2
  have hd2 : d ^ 2 = alpha - 2 * beta := Real.sq_sqrt h1
  refine ⟨(s - d) / 2, (s + d) / 2, by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
    nlinarith only [hs2, hd2]

/-- Observation `obs:agmg` (`IEPL.tex:650–658`): for `beta > 0`, the system `p ^ 2 + q ^ 2 = alpha`
and `p * q = beta` admits a positive real solution `p, q > 0` iff `2 * beta ≤ alpha`. -/
theorem exists_pos_sq_add_sq_mul_iff {alpha beta : ℝ} (hbeta : 0 < beta) :
    (∃ p q : ℝ, 0 < p ∧ 0 < q ∧ p ^ 2 + q ^ 2 = alpha ∧ p * q = beta) ↔ 2 * beta ≤ alpha := by
  constructor
  · rintro ⟨p, q, _, _, hsum, hmul⟩; nlinarith only [sq_nonneg (p - q), hsum, hmul]
  · intro hle
    obtain ⟨p, q, hp, hq, _, hsum, hmul⟩ := exists_pos_le_sq_add_sq_mul hbeta hle
    exact ⟨p, q, hp, hq, hsum, hmul⟩

end FourVertexHelpers

/-! ### Theorem `thm:paw3`: Three-eigenvalue spectra of $\mathrm{Paw}$ (`IEPL.tex:700–755`) -/

section PawThree

private lemma pawGraph_connected : SimpleGraph.pawGraph.Connected :=
  SimpleGraph.isTree_pawSpanningTree.connected.mono SimpleGraph.pawSpanningTree_le_pawGraph

private lemma pawGraph_ne_top : SimpleGraph.pawGraph ≠ ⊤ := fun h ↦ by
  have : SimpleGraph.pawGraph.Adj 0 3 := h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3)
  simp [SimpleGraph.pawGraph_adj] at this

private lemma pawGraph_vec_check {g x z w : ℝ} (hxz : g * (x * z) = 1 / 4)
    (hxx : g * (x * x) < 1 / 4) (hxw : g * (x * w) < 1 / 4) (hzw : g * (z * w) < 1 / 4) :
    let u : Fin 4 → ℝ := fun | 0 => x | 1 => x | 2 => w | 3 => z
    (∀ i j : Fin 4, i ≠ j → ¬SimpleGraph.pawGraph.Adj i j → g * (u i * u j) = 1 / 4) ∧
    (∀ i j : Fin 4, SimpleGraph.pawGraph.Adj i j → g * (u i * u j) < 1 / 4) := by
  refine ⟨fun i j hij hn ↦ ?_, fun i j ha ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        exact absurd (SimpleGraph.pawGraph_adj _ _ |>.mpr (by decide)) hn |
        simpa [mul_comm] using hxz
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd ((SimpleGraph.pawGraph_adj _ _).mp ha) (by decide) |
        simpa [mul_comm] using hxx | simpa [mul_comm] using hxw | simpa [mul_comm] using hzw

/-- Theorem `thm:paw3` (`IEPL.tex:700–755`): for `lam > 0`, the multiset `{0, lam, lam, mu}` is
Laplacian realizable for `SimpleGraph.pawGraph` iff `(2 + √3) * lam ≤ mu` or
`0 < mu ∧ mu ≤ (2 - √3) * lam`. -/
theorem isLaplacianRealizable_pawGraph_three_iff {lam mu : ℝ} (hlam : 0 < lam) :
    IsLaplacianRealizable SimpleGraph.pawGraph {0, lam, lam, mu} ↔
      (2 + Real.sqrt 3) * lam ≤ mu ∨ (0 < mu ∧ mu ≤ (2 - Real.sqrt 3) * lam) := by
  rw [isLaplacianRealizable_four_iff_unit hlam]
  set mu' : ℝ := mu / lam
  have hrhs : ((2 + Real.sqrt 3) * lam ≤ mu ∨ (0 < mu ∧ mu ≤ (2 - Real.sqrt 3) * lam)) ↔
      (2 + Real.sqrt 3 ≤ mu' ∨ (0 < mu' ∧ mu' ≤ 2 - Real.sqrt 3)) := by
    simp only [mu', le_div_iff₀ hlam, div_pos_iff_of_pos_right hlam, div_le_iff₀ hlam]
  rw [hrhs]
  set g : ℝ := mu' - 1
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by nlinarith only [hsqrt3_sq, hsqrt3_pos]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt6_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt62 : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
    have hsq : (Real.sqrt 6 * Real.sqrt 2) ^ 2 = (2 * Real.sqrt 3) ^ 2 := by
      nlinarith only [hsqrt2_sq, hsqrt6_sq, hsqrt3_sq]
    nlinarith only [hsq, mul_pos hsqrt6_pos hsqrt2_pos, hsqrt3_pos]
  constructor
  · intro hreal
    obtain ⟨hmu'_pos, hmu'_ne1⟩ :=
      pos_and_ne_one_of_isLaplacianRealizable_four pawGraph_connected pawGraph_ne_top hreal
    obtain ⟨u, hsq, hsum, hnon, _⟩ :=
      (isLaplacianRealizable_four_three_iff_exists_vec hmu'_pos hmu'_ne1).mp hreal
    set x := u 0; set y := u 1; set w := u 2; set z := u 3
    have hxz : g * (x * z) = 1 / 4 :=
      hnon 0 3 (by decide) (by rw [SimpleGraph.pawGraph_adj]; decide)
    have hyz : g * (y * z) = 1 / 4 :=
      hnon 1 3 (by decide) (by rw [SimpleGraph.pawGraph_adj]; decide)
    have hg_ne0 : g ≠ 0 := sub_ne_zero.mpr hmu'_ne1
    have hz_ne0 : z ≠ 0 := fun hz0 ↦ by simp [hz0] at hxz
    have hxy : y = x := by
      have : g * z * (y - x) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hg_ne0 hz_ne0))
    have heq4 : g * (6 * x ^ 2 + 2 * z ^ 2) = g - 1 := by
      have hw : w = -(2 * x + z) := by linarith
      have h62 : 6 * x ^ 2 + 2 * z ^ 2 + 4 * (x * z) = 1 := by
        rw [hxy, hw] at hsq; linarith
      have h62g : g * (6 * x ^ 2 + 2 * z ^ 2 + 4 * (x * z)) = g * 1 := congrArg (g * ·) h62
      linarith
    rcases lt_or_gt_of_ne hg_ne0 with hg_neg | hg_pos
    · right; refine ⟨hmu'_pos, ?_⟩
      have hexp : 0 ≤ 6 * x ^ 2 + 2 * z ^ 2 + 4 * Real.sqrt 3 * (x * z) := by
        have h := sq_nonneg (Real.sqrt 6 * x + Real.sqrt 2 * z)
        have : (Real.sqrt 6 * x + Real.sqrt 2 * z) ^ 2 =
            Real.sqrt 6 ^ 2 * x ^ 2 + Real.sqrt 2 ^ 2 * z ^ 2 +
              2 * (Real.sqrt 6 * Real.sqrt 2) * (x * z) := by ring
        rw [this, hsqrt6_sq, hsqrt2_sq, hsqrt62] at h; linarith
      have hineq := mul_nonpos_of_nonpos_of_nonneg hg_neg.le hexp
      have hmul : g * (6 * x ^ 2 + 2 * z ^ 2 + 4 * Real.sqrt 3 * (x * z)) =
          g * (6 * x ^ 2 + 2 * z ^ 2) + 4 * Real.sqrt 3 * (g * (x * z)) := by ring
      rw [hmul, heq4, hxz] at hineq; linarith
    · left
      have hexp : 0 ≤ 6 * x ^ 2 + 2 * z ^ 2 - 4 * Real.sqrt 3 * (x * z) := by
        have h := sq_nonneg (Real.sqrt 6 * x - Real.sqrt 2 * z)
        have : (Real.sqrt 6 * x - Real.sqrt 2 * z) ^ 2 =
            Real.sqrt 6 ^ 2 * x ^ 2 + Real.sqrt 2 ^ 2 * z ^ 2 -
              2 * (Real.sqrt 6 * Real.sqrt 2) * (x * z) := by ring
        rw [this, hsqrt6_sq, hsqrt2_sq, hsqrt62] at h; linarith
      have hineq := mul_nonneg hg_pos.le hexp
      have hmul : g * (6 * x ^ 2 + 2 * z ^ 2 - 4 * Real.sqrt 3 * (x * z)) =
          g * (6 * x ^ 2 + 2 * z ^ 2) - 4 * Real.sqrt 3 * (g * (x * z)) := by ring
      rw [hmul, heq4, hxz] at hineq; linarith
  · rintro (hbig | ⟨hmu'_pos, hsmall⟩)
    · have hg_pos : 0 < g := by linarith
      rw [isLaplacianRealizable_four_three_iff_exists_vec (by linarith) (by linarith)]
      have hle : 2 * (Real.sqrt 3 / (2 * g)) ≤ 1 - 1 / g := by
        have hdiff : (1 - 1 / g) - 2 * (Real.sqrt 3 / (2 * g)) =
            (g - 1 - Real.sqrt 3) / g := by field_simp [hg_pos.ne']
        linarith [div_nonneg (by linarith : 0 ≤ g - 1 - Real.sqrt 3) hg_pos.le]
      obtain ⟨p, q, hp, hq, hpq, hsum_pq, hmul_pq⟩ :=
        exists_pos_le_sq_add_sq_mul (by positivity : 0 < Real.sqrt 3 / (2 * g)) hle
      let x : ℝ := p / Real.sqrt 6; let z : ℝ := q / Real.sqrt 2; let w : ℝ := -(2 * x + z)
      have hx_pos : 0 < x := div_pos hp hsqrt6_pos
      have hz_pos : 0 < z := div_pos hq hsqrt2_pos
      have hx_lt_z : x < z :=
        lt_of_le_of_lt (div_le_div_of_nonneg_right hpq hsqrt6_pos.le)
          (div_lt_div_of_pos_left hq hsqrt2_pos (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
      have hw_neg : w < 0 := by simp only [w]; linarith
      have h6x2 : 6 * x ^ 2 = p ^ 2 := by simp only [x, div_pow, hsqrt6_sq]; ring
      have h2z2 : 2 * z ^ 2 = q ^ 2 := by simp only [z, div_pow, hsqrt2_sq]; ring
      have hxz : x * z = 1 / (4 * g) := by
        have h1 : x * z = (p * q) / (Real.sqrt 6 * Real.sqrt 2) := by simp only [x, z]; ring
        rw [h1, hmul_pq, hsqrt62]; field_simp [hg_pos.ne', hsqrt3_pos.ne']; norm_num
      have hgxz : g * (x * z) = 1 / 4 := by rw [hxz]; field_simp [hg_pos.ne']
      obtain ⟨hnon, hadj⟩ := pawGraph_vec_check (w := w) hgxz
        (by nlinarith only [show x * x < x * z by nlinarith only [hx_pos, hx_lt_z], hgxz, hg_pos])
        (by nlinarith only [mul_neg_of_pos_of_neg hx_pos hw_neg, hg_pos])
        (by nlinarith only [mul_neg_of_pos_of_neg hz_pos hw_neg, hg_pos])
      refine ⟨fun | 0 => x | 1 => x | 2 => w | 3 => z, ?_, by simp only [w]; ring, hnon, hadj⟩
      have h1 : x ^ 2 + x ^ 2 + w ^ 2 + z ^ 2 = 6 * x ^ 2 + 2 * z ^ 2 + 4 * (x * z) := by
        simp only [w]; ring
      rw [h1, h6x2, h2z2, hsum_pq, hxz]; field_simp [hg_pos.ne']; ring
    · have hg_neg : g < 0 := by linarith
      rw [isLaplacianRealizable_four_three_iff_exists_vec hmu'_pos (by linarith)]
      have hle : 2 * (-Real.sqrt 3 / (2 * g)) ≤ 1 - 1 / g := by
        have hdiff : (1 - 1 / g) - 2 * (-Real.sqrt 3 / (2 * g)) =
            (g - 1 + Real.sqrt 3) / g := by field_simp [hg_neg.ne]; ring
        linarith [div_nonneg_of_nonpos (by linarith : g - 1 + Real.sqrt 3 ≤ 0) hg_neg.le]
      obtain ⟨p, q, hp, hq, hpq, hsum_pq, hmul_pq⟩ :=
        exists_pos_le_sq_add_sq_mul
          (div_pos_of_neg_of_neg (neg_neg_of_pos hsqrt3_pos) (by linarith)) hle
      let x : ℝ := p / Real.sqrt 6; let z : ℝ := -(q / Real.sqrt 2); let w : ℝ := -(2 * x + z)
      have hx_pos : 0 < x := div_pos hp hsqrt6_pos
      have hz_neg : z < 0 := neg_lt_zero.mpr (div_pos hq hsqrt2_pos)
      have hx_lt_nz : x < -z := by
        simp only [z, neg_neg]
        exact lt_of_le_of_lt (div_le_div_of_nonneg_right hpq hsqrt6_pos.le)
          (div_lt_div_of_pos_left hq hsqrt2_pos (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)))
      have h6x2 : 6 * x ^ 2 = p ^ 2 := by simp only [x, div_pow, hsqrt6_sq]; ring
      have h2z2 : 2 * z ^ 2 = q ^ 2 := by simp only [z, neg_sq, div_pow, hsqrt2_sq]; ring
      have hxz : x * z = 1 / (4 * g) := by
        have h1 : x * z = -(p * q) / (Real.sqrt 6 * Real.sqrt 2) := by simp only [x, z]; ring
        rw [h1, hmul_pq, hsqrt62]; field_simp [hg_neg.ne, hsqrt3_pos.ne']; norm_num
      have hgxz : g * (x * z) = 1 / 4 := by rw [hxz]; field_simp [hg_neg.ne]
      have hw2_lt : w ^ 2 < x ^ 2 := by
        have hw2 : w ^ 2 = x ^ 2 + (1 + 1 / g) / 2 := by
          have : w ^ 2 = x ^ 2 + (6 * x ^ 2 + 2 * z ^ 2) / 2 + 4 * (x * z) := by
            simp only [w]; ring
          rw [this, h6x2, h2z2, hsum_pq, hxz]; field_simp [hg_neg.ne]; ring
        have h1g : 1 + 1 / g < 0 := by
          rw [show 1 + 1 / g = (g + 1) / g by field_simp [hg_neg.ne]]
          exact div_neg_of_pos_of_neg (by linarith) hg_neg
        linarith
      have hw_gt : -x < w := by nlinarith only [hw2_lt, hx_pos]
      have hw_lt : w < x := by nlinarith only [hw2_lt, hx_pos]
      obtain ⟨hnon, hadj⟩ := pawGraph_vec_check (w := w) hgxz
        (by nlinarith only [show x * z < x * x by nlinarith only [hx_pos, hz_neg], hgxz, hg_neg])
        (by nlinarith only [show x * z < x * w by nlinarith only [hx_pos, hx_lt_nz, hw_gt],
          hgxz, hg_neg])
        (by nlinarith only [show x * z < z * w by nlinarith only [hz_neg, hw_lt], hgxz, hg_neg])
      refine ⟨fun | 0 => x | 1 => x | 2 => w | 3 => z, ?_, by simp only [w]; ring, hnon, hadj⟩
      have h1 : x ^ 2 + x ^ 2 + w ^ 2 + z ^ 2 = 6 * x ^ 2 + 2 * z ^ 2 + 4 * (x * z) := by
        simp only [w]; ring
      rw [h1, h6x2, h2z2, hsum_pq, hxz]; field_simp [hg_neg.ne]; ring

end PawThree

/-! ### Theorem `thm:c43`: Three-eigenvalue spectra of $C_4$ (`IEPL.tex:760–790`) -/

section CycleFourThree

private lemma cycleGraph_four_connected : (SimpleGraph.cycleGraph 4).Connected :=
  SimpleGraph.Connected.mk SimpleGraph.preconnected_cycleGraph

private lemma cycleGraph_four_ne_top : SimpleGraph.cycleGraph 4 ≠ ⊤ := fun h ↦ by
  have hadj : (SimpleGraph.cycleGraph 4).Adj 0 2 :=
    h.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 2)
  rw [SimpleGraph.cycleGraph_adj] at hadj; revert hadj; decide

private lemma cycleGraph_four_vec_check {g x y : ℝ} (hxy : g * (x * y) = 1 / 4)
    (hxx : g * (x * -x) < 1 / 4) (hxy' : g * (x * -y) < 1 / 4) (hyy : g * (y * -y) < 1 / 4) :
    let u : Fin 4 → ℝ := fun | 0 => x | 1 => -x | 2 => y | 3 => -y
    (∀ i j : Fin 4, i ≠ j → ¬(SimpleGraph.cycleGraph 4).Adj i j → g * (u i * u j) = 1 / 4) ∧
    (∀ i j : Fin 4, (SimpleGraph.cycleGraph 4).Adj i j → g * (u i * u j) < 1 / 4) := by
  have hnyx : g * (-x * y) < 1 / 4 := by
    have : -x * y = x * -y := by ring
    rwa [this]
  refine ⟨fun i j hij hn ↦ ?_, fun i j ha ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        exact absurd (by rw [SimpleGraph.cycleGraph_adj]; decide : (cycleGraph 4).Adj _ _) hn |
        simpa [mul_comm] using hxy
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd (SimpleGraph.cycleGraph_adj.mp ha) (by decide) |
        simpa [mul_comm] using hxx | simpa [mul_comm] using hxy' |
        simpa [mul_comm] using hnyx | simpa [mul_comm] using hyy

/-- Theorem `thm:c43` (`IEPL.tex:760–790`): for `lam > 0`, the multiset `{0, lam, lam, mu}` is
Laplacian realizable for `SimpleGraph.cycleGraph 4` iff `2 * lam ≤ mu`. -/
theorem isLaplacianRealizable_cycleGraph_four_three_iff {lam mu : ℝ} (hlam : 0 < lam) :
    IsLaplacianRealizable (SimpleGraph.cycleGraph 4) {0, lam, lam, mu} ↔ 2 * lam ≤ mu := by
  rw [isLaplacianRealizable_four_iff_unit hlam]
  set mu' : ℝ := mu / lam
  have hrhs : (2 * lam ≤ mu) ↔ (2 ≤ mu') := by simp only [mu', le_div_iff₀ hlam]
  rw [hrhs]
  set g : ℝ := mu' - 1
  constructor
  · intro hreal
    obtain ⟨hmu'_pos, hmu'_ne1⟩ :=
      pos_and_ne_one_of_isLaplacianRealizable_four cycleGraph_four_connected
        cycleGraph_four_ne_top hreal
    obtain ⟨u, hsq, hsum, hnon, _⟩ :=
      (isLaplacianRealizable_four_three_iff_exists_vec hmu'_pos hmu'_ne1).mp hreal
    set x := u 0; set z := u 1; set y := u 2; set w := u 3
    have hxy : g * (x * y) = 1 / 4 :=
      hnon 0 2 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have hzw : g * (z * w) = 1 / 4 :=
      hnon 1 3 (by decide) (by rw [SimpleGraph.cycleGraph_adj]; decide)
    have hzw_sq : z ^ 2 + w ^ 2 = (x + y) ^ 2 - 2 * (z * w) := by
      have h1 : (z + w) ^ 2 = (x + y) ^ 2 := by
        rw [show z + w = -(x + y) by linarith]; ring
      linarith
    have hpos_g : 0 < g := by
      have h1 : 2 * (x + y) ^ 2 - 2 * (x * y) - 2 * (z * w) = 1 := by
        have : x ^ 2 + y ^ 2 = (x + y) ^ 2 - 2 * (x * y) := by ring
        linarith
      have h1g : g * (2 * (x + y) ^ 2 - 2 * (x * y) - 2 * (z * w)) = g * 1 := congrArg (g * ·) h1
      have hid : 2 * g * (x + y) ^ 2 = g + 1 := by linarith
      nlinarith only [hid, sq_nonneg (x + y), hmu'_pos]
    have hxy_eq_zw : x * y = z * w := by
      have : g * (x * y - z * w) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hpos_g.ne')
    have h2xy : x ^ 2 + y ^ 2 = 1 / 2 := by
      have : z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 := by nlinarith only [hzw_sq, hxy_eq_zw]
      linarith
    have hineq : 2 * (x * y) ≤ 1 / 2 := by nlinarith only [sq_nonneg (x - y), h2xy]
    nlinarith only [hineq, hxy, hpos_g]
  · intro hge
    have hg_pos : 0 < g := by linarith
    rw [isLaplacianRealizable_four_three_iff_exists_vec (by linarith) (by linarith)]
    have hbeta_pos : 0 < 1 / (4 * g) := by positivity
    have hle : 2 * (1 / (4 * g)) ≤ 1 / 2 := by
      have hdiff : 1 / 2 - 2 * (1 / (4 * g)) = (g - 1) / (2 * g) := by
        field_simp [hg_pos.ne']; ring
      have hnn : 0 ≤ (g - 1) / (2 * g) := div_nonneg (by linarith) (by linarith)
      linarith
    obtain ⟨x, y, hx, hy, _, hsum_xy, hmul_xy⟩ := exists_pos_le_sq_add_sq_mul hbeta_pos hle
    have hgxy : g * (x * y) = 1 / 4 := by rw [hmul_xy]; field_simp [hg_pos.ne']
    have hneg_lt : ∀ a b : ℝ, 0 < a → 0 < b → g * (a * -b) < 1 / 4 := fun a b ha hb ↦ by
      have h1 : a * -b < 0 := by nlinarith only [ha, hb]
      nlinarith only [h1, hg_pos]
    obtain ⟨hnon, hadj⟩ := cycleGraph_four_vec_check hgxy
      (hneg_lt x x hx hx) (hneg_lt x y hx hy) (hneg_lt y y hy hy)
    refine ⟨fun | 0 => x | 1 => -x | 2 => y | 3 => -y, ?_, by ring, hnon, hadj⟩
    nlinarith only [hsum_xy]

end CycleFourThree

/-! ### Theorem `thm:k4e3`: Three-eigenvalue spectra of $K_4 - e$ (`IEPL.tex:795–869`) -/

section K4MinusEdgeThree

private lemma diamondGraph_connected : SimpleGraph.diamondGraph.Connected :=
  SimpleGraph.Connected.mk fun u v ↦
    have h1 : ∀ x : Fin 4, SimpleGraph.diamondGraph.Reachable x 1 := fun x ↦ by
      fin_cases x <;> first | exact SimpleGraph.Reachable.refl 1 |
        exact SimpleGraph.Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
    (h1 u).trans (h1 v).symm

private lemma k4MinusEdge_vec_check {g x y z w : ℝ} (hxy : g * (x * y) = 1 / 4)
    (hxz : g * (x * z) < 1 / 4) (hxw : g * (x * w) < 1 / 4) (hyz : g * (y * z) < 1 / 4)
    (hyw : g * (y * w) < 1 / 4) (hzw : g * (z * w) < 1 / 4) :
    let u : Fin 4 → ℝ := fun | 0 => x | 1 => w | 2 => z | 3 => y
    (∀ i j : Fin 4, i ≠ j → ¬SimpleGraph.diamondGraph.Adj i j → g * (u i * u j) = 1 / 4) ∧
    (∀ i j : Fin 4, SimpleGraph.diamondGraph.Adj i j → g * (u i * u j) < 1 / 4) := by
  refine ⟨fun i j hij hn ↦ ?_, fun i j ha ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij |
        exact absurd (SimpleGraph.diamondGraph_adj.mpr (by decide)) hn |
        simpa [mul_comm] using hxy
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd (SimpleGraph.diamondGraph_adj.mp ha) (by decide) |
        simpa [mul_comm] using hxz | simpa [mul_comm] using hxw |
        simpa [mul_comm] using hyz | simpa [mul_comm] using hyw | simpa [mul_comm] using hzw

/-- Theorem `thm:k4e3` (`IEPL.tex:795–869`): for `lam > 0`, the multiset `{0, lam, lam, mu}` is
Laplacian realizable for $K_4 - e$ (`SimpleGraph.diamondGraph`) iff `2 * lam < mu` or
`0 < mu ∧ mu ≤ (1 / 2) * lam`. -/
theorem isLaplacianRealizable_k4MinusEdge_three_iff {lam mu : ℝ} (hlam : 0 < lam) :
    IsLaplacianRealizable SimpleGraph.diamondGraph {0, lam, lam, mu} ↔
      2 * lam < mu ∨ (0 < mu ∧ mu ≤ (1 / 2) * lam) := by
  rw [isLaplacianRealizable_four_iff_unit hlam]
  set mu' : ℝ := mu / lam
  have hrhs : (2 * lam < mu ∨ (0 < mu ∧ mu ≤ (1 / 2) * lam)) ↔
      (2 < mu' ∨ (0 < mu' ∧ mu' ≤ 1 / 2)) := by
    simp only [mu', lt_div_iff₀ hlam, div_le_iff₀ hlam, zero_mul]
  rw [hrhs]
  set g : ℝ := mu' - 1
  constructor
  · intro hreal
    obtain ⟨hmu'_pos, hmu'_ne1⟩ :=
      pos_and_ne_one_of_isLaplacianRealizable_four diamondGraph_connected
        SimpleGraph.diamondGraph_ne_top hreal
    obtain ⟨u, hsq, hsum, hnon, hadj⟩ :=
      (isLaplacianRealizable_four_three_iff_exists_vec hmu'_pos hmu'_ne1).mp hreal
    set x := u 0; set w := u 1; set z := u 2; set y := u 3
    have hxy : g * (x * y) = 1 / 4 :=
      hnon 0 3 (by decide) (by rw [SimpleGraph.diamondGraph_adj]; decide)
    have hzw : g * (z * w) < 1 / 4 :=
      hadj 2 1 (SimpleGraph.diamondGraph_adj.mpr (by decide))
    set eps : ℝ := x * y - z * w
    have hzw_sq_id : z ^ 2 + w ^ 2 = x ^ 2 + y ^ 2 + 2 * eps := by
      have h1 : (z + w) ^ 2 = (x + y) ^ 2 := by
        rw [show z + w = -(x + y) by linarith]; ring
      linarith
    have hxy_sq : x ^ 2 + y ^ 2 = 1 / 2 - eps := by linarith
    have hzw_sq : z ^ 2 + w ^ 2 = 1 / 2 + eps := by linarith
    have hg_ne0 : g ≠ 0 := sub_ne_zero.mpr hmu'_ne1
    rcases lt_or_gt_of_ne hg_ne0 with hg_neg | hg_pos
    · right
      refine ⟨hmu'_pos, ?_⟩
      have heps_ge : -(1 / 2) ≤ eps := by nlinarith only [sq_nonneg z, sq_nonneg w, hzw_sq]
      have hle : -2 * (x * y) ≤ 1 := by nlinarith only [sq_nonneg (x + y), hxy_sq, heps_ge]
      nlinarith only [hle, hxy, hg_neg]
    · left
      have heps_pos : 0 < eps := by
        have : 0 < g * eps := by linarith
        nlinarith only [this, hg_pos]
      have hlt : 2 * (x * y) < 1 / 2 := by nlinarith only [sq_nonneg (x - y), hxy_sq, heps_pos]
      nlinarith only [hlt, hxy, hg_pos]
  · rintro (hbig | ⟨hmu'_pos, hsmall⟩)
    · have hg_pos : 0 < g := by linarith
      rw [isLaplacianRealizable_four_three_iff_exists_vec (by linarith) (by linarith)]
      let eps : ℝ := min (1 / 2 - 1 / (2 * g)) (1 / (8 * g))
      have hhalf : 1 / (2 * g) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have heps_pos : 0 < eps := lt_min (by linarith) (by positivity)
      have heps_le : eps ≤ 1 / 2 - 1 / (2 * g) := min_le_left _ _
      have heps_lt : eps < 1 / (4 * g) := by
        have h1 : eps ≤ 1 / (8 * g) := min_le_right _ _
        have h2 : 1 / (8 * g) < 1 / (4 * g) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith
      have hbeta1_pos : 0 < 1 / (4 * g) := by positivity
      have hle1 : 2 * (1 / (4 * g)) ≤ 1 / 2 - eps := by
        have : 2 * (1 / (4 * g)) = 1 / (2 * g) := by field_simp [hg_pos.ne']; ring
        linarith
      obtain ⟨x, y, hx, hy, _, hsum_xy, hmul_xy⟩ := exists_pos_le_sq_add_sq_mul hbeta1_pos hle1
      have hbeta2_pos : 0 < 1 / (4 * g) - eps := sub_pos.mpr heps_lt
      have hle2 : 2 * (1 / (4 * g) - eps) ≤ 1 / 2 + eps := by
        have : 2 * (1 / (4 * g) - eps) = 1 / (2 * g) - 2 * eps := by field_simp [hg_pos.ne']; ring
        linarith
      obtain ⟨p, q, hp, hq, _, hsum_pq, hmul_pq⟩ := exists_pos_le_sq_add_sq_mul hbeta2_pos hle2
      have hsum_eq : p + q = x + y := by
        have hsq_eq : (p + q) ^ 2 = (x + y) ^ 2 := by
          nlinarith only [hsum_xy, hmul_xy, hsum_pq, hmul_pq]
        nlinarith only [hsq_eq, hx, hy, hp, hq]
      have hgxy : g * (x * y) = 1 / 4 := by rw [hmul_xy]; field_simp [hg_pos.ne']
      have hgpq : g * (-p * -q) < 1 / 4 := by
        rw [neg_mul_neg, hmul_pq, mul_sub]
        have : g * (1 / (4 * g)) = 1 / 4 := by field_simp [hg_pos.ne']
        nlinarith only [this, hg_pos, heps_pos]
      have hneg_lt : ∀ a b : ℝ, 0 < a → 0 < b → g * (a * -b) < 1 / 4 := fun a b ha hb ↦ by
        have h1 : a * -b < 0 := by nlinarith only [ha, hb]
        nlinarith only [h1, hg_pos]
      obtain ⟨hnon, hadj⟩ := k4MinusEdge_vec_check hgxy
        (hneg_lt x p hx hp) (hneg_lt x q hx hq) (hneg_lt y p hy hp) (hneg_lt y q hy hq) hgpq
      refine ⟨fun | 0 => x | 1 => -q | 2 => -p | 3 => y,
        by nlinarith only [hsum_xy, hsum_pq], by linarith, hnon, hadj⟩
    · have hg_neg : g < 0 := by linarith
      rw [isLaplacianRealizable_four_three_iff_exists_vec hmu'_pos (by linarith)]
      let eps : ℝ := 1 / (6 * g) - 1 / 6
      have hbeta_pos : 0 < -(1 / (4 * g)) :=
        neg_pos.mpr (div_neg_of_pos_of_neg one_pos (by linarith))
      have hle : 2 * (-(1 / (4 * g))) ≤ 1 / 2 - eps := by
        have hdiff : (1 / 2 - eps) - 2 * (-(1 / (4 * g))) = (2 * g + 1) / (3 * g) := by
          simp only [eps]; field_simp [hg_neg.ne]; ring
        have hnn : 0 ≤ (2 * g + 1) / (3 * g) := div_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      obtain ⟨x, ny, hx, hny, hx_le_ny, hsum_xy, hmul_xy⟩ :=
        exists_pos_le_sq_add_sq_mul hbeta_pos hle
      let y : ℝ := -ny
      have hy_neg : y < 0 := neg_lt_zero.mpr hny
      have hrad_nn : 0 ≤ 1 / (12 * g) + 1 / 6 := by
        rw [show 1 / (12 * g) + 1 / 6 = (2 * g + 1) / (12 * g) by field_simp [hg_neg.ne]; ring]
        exact div_nonneg_of_nonpos (by linarith) (by linarith)
      let r : ℝ := Real.sqrt (1 / (12 * g) + 1 / 6)
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = 1 / (12 * g) + 1 / 6 := Real.sq_sqrt hrad_nn
      have hxy_prod : x * y = 1 / (4 * g) := by simp only [y]; linarith
      have hgxy : g * (x * y) = 1 / 4 := by rw [hxy_prod]; field_simp [hg_neg.ne]
      have hsum_zero : x + r + r + y = 0 := by
        have hsq : (r + r) ^ 2 = (ny - x) ^ 2 := by
          have h1 : (r + r) ^ 2 = 4 * (1 / (12 * g) + 1 / 6) := by nlinarith only [hr2]
          have h2 : (ny - x) ^ 2 = (1 / 2 - eps) - 2 * (-(1 / (4 * g))) := by
            have : (ny - x) ^ 2 = x ^ 2 + ny ^ 2 - 2 * (x * ny) := by ring
            rw [this, hsum_xy, hmul_xy]
          rw [h1, h2]; simp only [eps]; field_simp [hg_neg.ne]; ring
        have heq : r + r = ny - x := by nlinarith only [hsq, hr_nn, hx_le_ny]
        simp only [y]; linarith
      have hr_lt_x : r < x := by
        have h12gr2 : 12 * g * r ^ 2 = 2 * g + 1 := by rw [hr2]; field_simp [hg_neg.ne]; ring
        have h4g : 4 * g * (x ^ 2 + 2 * x * r) = -1 := by
          have hy_eq : y = -(x + 2 * r) := by linarith
          rw [hy_eq] at hgxy; linarith
        have hfac : (4 * g * (x + 3 * r)) * (x - r) = -2 * (g + 1) := by
          have : (4 * g * (x + 3 * r)) * (x - r) =
              4 * g * (x ^ 2 + 2 * x * r) - 12 * g * r ^ 2 := by ring
          linarith
        have hneg_coeff : 4 * g * (x + 3 * r) < 0 := by
          have hx3r : 0 < x + 3 * r := by linarith
          nlinarith only [hg_neg, hx3r]
        have hg1_pos : 0 < g + 1 := by linarith
        nlinarith only [hfac, hneg_coeff, hg1_pos]
      have hxr : g * (x * r) < 1 / 4 := by
        have hnn : 0 ≤ x * r := mul_nonneg hx.le hr_nn
        nlinarith only [hnn, hg_neg]
      have hrr : g * (r * r) < 1 / 4 := by
        have hnn : 0 ≤ r * r := mul_self_nonneg r
        nlinarith only [hnn, hg_neg]
      have hyr : g * (y * r) < 1 / 4 := by
        have hlt : x * y < y * r := by nlinarith only [hy_neg, hr_lt_x]
        nlinarith only [hlt, hgxy, hg_neg]
      obtain ⟨hnon, hadj⟩ := k4MinusEdge_vec_check hgxy hxr hxr hyr hyr hrr
      refine ⟨fun | 0 => x | 1 => r | 2 => r | 3 => y, ?_, hsum_zero, hnon, hadj⟩
      simp only [y, neg_sq]
      rw [show x ^ 2 + r ^ 2 + r ^ 2 + ny ^ 2 = (x ^ 2 + ny ^ 2) + 2 * r ^ 2 by ring,
        hsum_xy, hr2]
      simp only [eps]; field_simp [hg_neg.ne]; ring

end K4MinusEdgeThree

end Papers.arxiv_2411_00292
