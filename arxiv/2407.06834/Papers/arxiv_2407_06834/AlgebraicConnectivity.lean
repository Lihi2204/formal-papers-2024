module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Miniguano-Trujillo, John W.
   Pearson, Benjamin D. Goddard, "Efficient nonlocal linear image denoising: Bilevel
   optimization with Nonequispaced Fast Fourier Transform and matrix-free preconditioning",
   arXiv:2407.06834 (v2), https://arxiv.org/abs/2407.06834v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06834.GraphLaplacianSpectrum

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Algebraic Connectivity Bounds for Nonlocal Graph Laplacians

This module formalizes under standard Lean axioms the algebraic-connectivity upper and lower
bounds from the second half of Section 4.2 of Miniguano-Trujillo, Pearson,
and Goddard (`arXiv:2407.06834v2`):

1. **Algebraic connectivity characterization**: `algebraicConnectivity`,
   `algebraicConnectivity_le_rayleigh_of_orth_ones`, and
   `algebraicConnectivity_nonlocalSystem_eq` (`a(A) = λ + μ a(L)`).
2. **Upper bound and complete-graph sharpness**:
   `algebraicConnectivity_le` (`a(L) ≤ (n / (n - 1)) min η`) and `completeGraphKernel` with
   `algebraicConnectivity_completeGraph_eq` (`a(L(K_n)) = n = (n / (n - 1)) min η`).
3. **Lower bound on the deflated block and system**:
   `min_eigenvalue_deflatedBlock_ge` (`Σ(E) ≥ min_{i ∈ ⟦2,n⟧} Γ_{i,1}`) and
   `algebraicConnectivity_nonlocalSystem_ge` (`a(A) ≥ μ min_{i ∈ ⟦2,n⟧} Γ_{i,1} + λ` as well as
   `a(A) ≥ μ min_{i ∈ ⟦1,n⟧} Γ_{i,1} + λ`).

## Main declarations

* `Papers.arxiv_2407_06834.algebraicConnectivity`
* `Papers.arxiv_2407_06834.algebraicConnectivity_nonlocalSystem_eq`
* `Papers.arxiv_2407_06834.algebraicConnectivity_le`
* `Papers.arxiv_2407_06834.completeGraphKernel`
* `Papers.arxiv_2407_06834.algebraicConnectivity_completeGraph_eq`
* `Papers.arxiv_2407_06834.min_eigenvalue_deflatedBlock_ge`,
  `Papers.arxiv_2407_06834.isLeast_eigenvalue_deflatedLaplacianBlock`
* `Papers.arxiv_2407_06834.algebraicConnectivity_nonlocalSystem_ge`

## Source correspondence

* `\label{lemma:UpperConnectivity}` (`ex_article.tex:1316–1335`):
  `algebraicConnectivity_le`, `completeGraphKernel`, `algebraicConnectivity_completeGraph_eq`.
* `\label{lem:lower_bound_algebraic_connectivity}`, `\label{eq:AlgCon_LB_on_A}`
  (`ex_article.tex:1337–1361`): `min_eigenvalue_deflatedBlock_ge`,
  `isLeast_eigenvalue_deflatedLaplacianBlock`, `algebraicConnectivity_nonlocalSystem_ge`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2407_06834

/-- Canonical `Fin (Fintype.card (Fin (m + 1)))` index from `Fin (m + 1)`. -/
private def finToCard' {m : ℕ} (i : Fin (m + 1)) : Fin (Fintype.card (Fin (m + 1))) :=
  finCongr (Fintype.card_fin (m + 1)).symm i

private lemma finToCard'_val_le_pred {m : ℕ} [NeZero m]
    {k : Fin (Fintype.card (Fin (m + 1)))}
    (hk : k ≠ finToCard' (Fin.last m)) :
    (k : ℕ) ≤ finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1)) := by
  have hk_lt : (k : ℕ) < Fintype.card (Fin (m + 1)) := k.isLt
  have hval_ne : (k : ℕ) ≠ m := fun h ↦ hk (Fin.ext (by simpa [finToCard'] using h))
  simp only [finToCard', finCongr_apply, Fin.val_cast]
  simp only [Fintype.card_fin] at hk_lt
  omega

/-- Algebraic connectivity `a(A) = λ₂(A)` (second smallest eigenvalue of a real Hermitian matrix
on `Fin (m + 1)` with `0 < m`). In decreasing order `eigenvalues₀`, this is index `m - 1`. -/
noncomputable def algebraicConnectivity {m : ℕ} [NeZero m]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ (finToCard' ⟨m - 1, by have := NeZero.pos m; omega⟩)

theorem algebraicConnectivity_def {m : ℕ} [NeZero m]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) :
    algebraicConnectivity hA =
      hA.eigenvalues₀ (finCongr (Fintype.card_fin (m + 1)).symm
        ⟨m - 1, by have := NeZero.pos m; omega⟩) := by
  rfl

theorem minEig_le_algebraicConnectivity {m : ℕ} [NeZero m]
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) :
    minEig hA ≤ algebraicConnectivity hA := by
  exact minEig_le_eigenvalues₀ hA _

private lemma mulVec_eigenvector_of_isHermitian' {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian)
    (i : Fin (Fintype.card (Fin (m + 1)))) :
    let j := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1)))) i
    let v := hA.eigenvectorBasis j
    A *ᵥ WithLp.ofLp v = hA.eigenvalues₀ i • WithLp.ofLp v ∧
      (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = 1 := by
  intro j v
  have hv := hA.mulVec_eigenvectorBasis j
  rw [hA.eigenvalues_apply_equivOfCardEq i] at hv
  refine ⟨hv, ?_⟩
  have h1 : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 j
  have h2 : (WithLp.ofLp v) ⬝ᵥ (WithLp.ofLp v) = ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [dotProduct, sq]
  rw [h2, h1, one_pow]

/-- The smallest eigenvalue of the connected nonlocal graph Laplacian `L` is `0`. -/
theorem laplacianMatrix_minEig_eq_zero {m : ℕ} (G : GraphLaplacianKernel m) :
    minEig (isHermitian_laplacianMatrix G) = 0 := by
  have hL := isHermitian_laplacianMatrix G
  have hge0 : 0 ≤ minEig hL := by
    rw [minEig_def]
    exact (laplacianMatrix_posSemidef G).eigenvalues₀_nonneg _
  have hle0 : minEig hL ≤ 0 := by
    have hq := (minEig_mul_le_dotProduct_mulVec_le_maxEig hL (onesVec m)).1
    rw [laplacianMatrix_mulVec_ones G, dotProduct_zero] at hq
    have h1pos : 0 < onesVec m ⬝ᵥ onesVec m := by
      have h1 : onesVec m ⬝ᵥ onesVec m = (m + 1 : ℝ) := by simp [dotProduct]
      rw [h1]
      positivity
    exact nonpos_of_mul_nonpos_left hq h1pos
  exact le_antisymm hle0 hge0

/-- Rayleigh quotient lower bound `a(L) ≤ xᵀ L x / xᵀ x` for every `x` orthogonal to `1_n`. -/
theorem algebraicConnectivity_le_rayleigh_of_orth_ones {m : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m) {x : Fin (m + 1) → ℝ} (horth : onesVec m ⬝ᵥ x = 0) :
    algebraicConnectivity (isHermitian_laplacianMatrix G) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) := by
  have hL := isHermitian_laplacianMatrix G
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let idxLast := finToCard' (Fin.last m)
  let iLast := e idxLast
  have hL_eigLast : hL.eigenvalues iLast = 0 := by
    rw [hL.eigenvalues_apply_equivOfCardEq]
    dsimp only [idxLast, finToCard']
    rw [← minEig_def]
    exact laplacianMatrix_minEig_eq_zero G
  have hvLast_mul : laplacianMatrix G.mat *ᵥ WithLp.ofLp (hL.eigenvectorBasis iLast) = 0 := by
    have hlin := hL.mulVec_eigenvectorBasis iLast
    rw [hL_eigLast, zero_smul] at hlin
    exact hlin
  obtain ⟨c0, hc0⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp hvLast_mul
  let xE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 x
  let b := hL.eigenvectorBasis
  have hcoeff_last : b.repr xE iLast = 0 := by
    have hinner : @inner ℝ _ _ (b iLast) xE = 0 := by
      rw [PiLp.inner_apply]
      have h1 : ∀ k, (b iLast).ofLp k = c0 * onesVec m k := fun k ↦ congr_fun hc0 k
      calc
        ∑ k : Fin (m + 1), inner ℝ ((b iLast).ofLp k) (xE.ofLp k)
            = ∑ k : Fin (m + 1), (c0 * onesVec m k) * x k := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              simp [h1 k, inner, mul_comm, xE]
        _ = c0 * (onesVec m ⬝ᵥ x) := by
              rw [dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := by rw [horth, mul_zero]
    simpa [b.repr_apply_apply] using hinner
  have hnorm : x ⬝ᵥ x = ∑ j : Fin (m + 1), (b.repr xE j) ^ 2 := by
    have h1 : x ⬝ᵥ x = ‖xE‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [xE, dotProduct, sq]
    have h2 : ‖xE‖ ^ 2 = ‖b.repr xE‖ ^ 2 := by rw [b.repr.norm_map xE]
    rw [h1, h2, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  have hspec : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) =
      ∑ j : Fin (m + 1), hL.eigenvalues j * (b.repr xE j) ^ 2 := by
    have hlin : x ⬝ᵥ (laplacianMatrix G.mat *ᵥ x) =
        @inner ℝ _ _ xE (Matrix.toEuclideanLin (laplacianMatrix G.mat) xE) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change x i * (laplacianMatrix G.mat *ᵥ x) i =
        inner ℝ (xE i) ((WithLp.toLp 2 (laplacianMatrix G.mat *ᵥ x)) i)
      simp [xE, inner, mul_comm]
    have hsum : xE = ∑ j : Fin (m + 1), (b.repr xE j) • b j :=
      (b.sum_repr xE).symm
    have hmap : Matrix.toEuclideanLin (laplacianMatrix G.mat) xE =
        ∑ j : Fin (m + 1), (b.repr xE j * hL.eigenvalues j) • b j := by
      nth_rw 1 [hsum]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heig : (Matrix.toEuclideanLin (laplacianMatrix G.mat)) (b j) =
          hL.eigenvalues j • b j :=
        congrArg (WithLp.toLp 2) (hL.mulVec_eigenvectorBasis j)
      rw [heig, smul_smul, mul_comm]
    rw [hlin, hmap]
    nth_rw 1 [hsum]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      b.inner_eq_ite]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [sq]; ring
    · intro k _ hkj; simp [hkj]
    · intro hk; exact absurd (Finset.mem_univ j) hk
  rw [hnorm, hspec, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = iLast
  · subst hj
    simp [hcoeff_last]
  · have hsymm_ne : e.symm j ≠ idxLast := fun h ↦ hj (by
      calc j = e (e.symm j) := (Equiv.apply_symm_apply e j).symm
        _ = e idxLast := congrArg e h)
    have hm_pos : 0 < m := NeZero.pos m
    have hlt_m : (e.symm j).1 < m := by
      have hle_m : (e.symm j).1 ≤ m :=
        Nat.le_of_lt_succ (by simpa [Fintype.card_fin] using (e.symm j).2)
      refine lt_of_le_of_ne hle_m fun heq ↦ hsymm_ne (Fin.ext ?_)
      simp [idxLast, finToCard', heq]
    have heig_ge : algebraicConnectivity hL ≤ hL.eigenvalues j := by
      have hrew : hL.eigenvalues j = hL.eigenvalues₀ (e.symm j) := by
        rw [← hL.eigenvalues_apply_equivOfCardEq, Equiv.apply_symm_apply]
      rw [hrew, algebraicConnectivity]
      refine hL.eigenvalues₀_antitone ?_
      change (e.symm j).1 ≤ (finToCard' ⟨m - 1, by omega⟩).1
      simp [finToCard']
      omega
    exact mul_le_mul_of_nonneg_right heig_ge (sq_nonneg _)

/-- Exact shift identity `eigenvalues₀ (lam I + μ L) i = lam + μ * eigenvalues₀ L i` for
`μ ≥ 0`. -/
theorem eigenvalues₀_nonlocalSystemMatrix {m : ℕ} (G : GraphLaplacianKernel m)
    {lam μ : ℝ} (hμ : 0 ≤ μ) (i : Fin (Fintype.card (Fin (m + 1)))) :
    (isHermitian_nonlocalSystemMatrix G lam μ).eigenvalues₀ i =
      lam + μ * (isHermitian_laplacianMatrix G).eigenvalues₀ i := by
  have hA := isHermitian_nonlocalSystemMatrix G lam μ
  have hL := isHermitian_laplacianMatrix G
  let lamI : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := lam • 1
  have hI : lamI.IsHermitian :=
    (Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul (isSelfAdjoint_iff.mpr rfl)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  have hI_eig : ∀ k : Fin (Fintype.card (Fin (m + 1))), hI.eigenvalues₀ k = lam := by
    intro k
    let wk := hI.eigenvectorBasis (e k)
    have hlin := hI.mulVec_eigenvectorBasis (e k)
    rw [hI.eigenvalues_apply_equivOfCardEq] at hlin
    have hmul : lamI *ᵥ WithLp.ofLp wk = lam • WithLp.ofLp wk := by
      ext r; simp [lamI, Matrix.smul_mulVec]
    have hnorm : ‖wk‖ = 1 := hI.eigenvectorBasis.orthonormal.1 (e k)
    have hwk_ne : WithLp.ofLp wk ≠ 0 := by
      intro h0
      have : wk = 0 := PiLp.ext fun r ↦ congr_fun h0 r
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hwk_ne
    have hr_eq := congr_fun (hmul.symm.trans hlin) r
    simp only [Pi.smul_apply, smul_eq_mul] at hr_eq
    exact (mul_right_cancel₀ hr hr_eq).symm
  have hμL : (μ • laplacianMatrix G.mat).IsHermitian := hL.smul (isSelfAdjoint_iff.mpr rfl)
  have hμL_eig : ∀ k : Fin (Fintype.card (Fin (m + 1))),
      hμL.eigenvalues₀ k = μ * hL.eigenvalues₀ k := by
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · intro k
      rw [zero_mul]
      let wk := hμL.eigenvectorBasis (e k)
      have hlin := hμL.mulVec_eigenvectorBasis (e k)
      rw [hμL.eigenvalues_apply_equivOfCardEq] at hlin
      have hnorm : ‖wk‖ = 1 := hμL.eigenvectorBasis.orthonormal.1 (e k)
      have hwk_ne : WithLp.ofLp wk ≠ 0 := by
        intro h0; have : wk = 0 := PiLp.ext fun r ↦ congr_fun h0 r
        rw [this, norm_zero] at hnorm; norm_num at hnorm
      obtain ⟨r, hr⟩ := Function.ne_iff.mp hwk_ne
      have hr' : wk.ofLp r ≠ 0 := hr
      have hlin_r : (((0 : ℝ) • laplacianMatrix G.mat) *ᵥ wk.ofLp) r =
          (hμL.eigenvalues₀ k • wk.ofLp) r := congr_fun hlin r
      have h0_lhs : (((0 : ℝ) • laplacianMatrix G.mat) *ᵥ wk.ofLp) r = 0 := by simp
      rw [h0_lhs, Pi.smul_apply, smul_eq_mul] at hlin_r
      exact (mul_eq_zero.mp hlin_r.symm).resolve_right hr'
    · intro k
      have hchar : (μ • laplacianMatrix G.mat).charpoly =
          ∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (μ * hL.eigenvalues j)) := by
        let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := hL.eigenvectorUnitary
        have hU1 : star U * U = 1 := hL.eigenvectorUnitary.2.1
        have hspec : laplacianMatrix G.mat = U * Matrix.diagonal hL.eigenvalues * star U := by
          simpa [U, Unitary.conjStarAlgAut_apply] using hL.spectral_theorem
        have hdiag : μ • Matrix.diagonal hL.eigenvalues =
            Matrix.diagonal fun j ↦ μ * hL.eigenvalues j := by
          ext r c; by_cases h : r = c <;> simp [h]
        have hmulU : μ • laplacianMatrix G.mat =
            (U * Matrix.diagonal fun j ↦ μ * hL.eigenvalues j) * star U := by
          nth_rw 1 [hspec]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
        rw [hmulU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul,
          Matrix.charpoly_diagonal]
      have hroots_eq : (μ • laplacianMatrix G.mat).charpoly.roots =
          (Multiset.ofList (List.ofFn fun j : Fin (Fintype.card (Fin (m + 1))) ↦
            μ * hL.eigenvalues₀ j)) := by
        rw [hchar]
        have hne :
            (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (μ * hL.eigenvalues j))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
        rw [Polynomial.roots_prod _ Finset.univ hne]
        simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
        rw [← Multiset.map_univ_val_equiv e]
        simp only [Multiset.map_map, Function.comp_def]
        dsimp only [e]
        simp_rw [hL.eigenvalues_apply_equivOfCardEq]
        rw [Fin.univ_def]
        exact congrArg Multiset.ofList List.ofFn_eq_map.symm
      have hL1 := hμL.sort_roots_charpoly_eq_eigenvalues₀
      have hL2 : (Multiset.ofList (List.ofFn fun j : Fin (Fintype.card (Fin (m + 1))) ↦
          μ * hL.eigenvalues₀ j)).sort (· ≥ ·) =
          List.ofFn fun j : Fin (Fintype.card (Fin (m + 1))) ↦ μ * hL.eigenvalues₀ j := by
        refine (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
          (Multiset.pairwise_sort _ _) ?_
        rw [List.pairwise_ofFn]
        intro a b hab
        exact mul_le_mul_of_nonneg_left (hL.eigenvalues₀_antitone hab.le) hμ_pos.le
      rw [hroots_eq] at hL1
      simp only [RCLike.re_to_real, Multiset.map_id'] at hL1
      rw [hL2] at hL1
      exact (congr_fun (List.ofFn_inj.mp hL1) k).symm
  have hupper := hI.eigenvalues₀_add_le hμL (i := 0) (j := i) (k := i) (by simp)
  have hlower := hI.le_eigenvalues₀_add hμL (i := finToCard' (Fin.last m)) (j := i) (k := i) (by
    simp [finToCard', Fintype.card_fin]
    omega)
  have hA_eq : nonlocalSystemMatrix lam μ G.mat = lamI + μ • laplacianMatrix G.mat := by
    ext r c
    simp [nonlocalSystemMatrix_def, scaledLaplacian_apply, lamI]
  have h_eq : hA.eigenvalues₀ i = (hI.add hμL).eigenvalues₀ i := by
    revert hA
    rw [hA_eq]
    intro _
    rfl
  rw [h_eq]
  rw [hI_eig 0, hμL_eig i] at hupper
  rw [hI_eig (finToCard' (Fin.last m)), hμL_eig i] at hlower
  exact le_antisymm hupper hlower

theorem algebraicConnectivity_nonlocalSystem_eq {m : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m) {lam μ : ℝ} (hμ : 0 ≤ μ) :
    algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ) =
      lam + μ * algebraicConnectivity (isHermitian_laplacianMatrix G) := by
  exact eigenvalues₀_nonlocalSystemMatrix G hμ _

/-- Algebraic-connectivity upper bound: for any valid graph Laplacian `L = diag(η) - Γ` on
`n = m + 1 ≥ 2` vertices, `a(L) ≤ (n / (n - 1)) min η`. -/
theorem algebraicConnectivity_le {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m) :
    algebraicConnectivity (isHermitian_laplacianMatrix G) ≤
      ((m + 1 : ℝ) / (m : ℝ)) * vecMin G.etaVec := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  let aL := algebraicConnectivity (isHermitian_laplacianMatrix G)
  let D := (aL / (m + 1 : ℝ)) • onesMatrix m + nonlocalSystemMatrix 1 1 G.mat
  have hones_symm : (onesMatrix m).IsSymm := by
    ext i j; simp [onesMatrix_apply]
  have hD_herm : D.IsHermitian := by
    have h1 : ((aL / (m + 1 : ℝ)) • onesMatrix m).IsHermitian := by
      ext i j; simp [onesMatrix_apply]
    exact h1.add (isHermitian_nonlocalSystemMatrix G 1 1)
  have hD_min : 1 + aL ≤ minEig hD_herm := by
    have hD_pos : (D - (1 + aL) • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hD_herm.sub ((Matrix.isHermitian_one (n := Fin (m + 1)) (α := ℝ)).smul
        (isSelfAdjoint_iff.mpr rfl)), fun x ↦ ?_⟩
      let c : ℝ := (onesVec m ⬝ᵥ x) / (m + 1 : ℝ)
      let y : Fin (m + 1) → ℝ := x - c • onesVec m
      have h11 : onesVec m ⬝ᵥ onesVec m = (m + 1 : ℝ) := by simp [dotProduct]
      have horth : onesVec m ⬝ᵥ y = 0 := by
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, h11]
        dsimp [c]
        field_simp
        ring
      have hxy : x = c • onesVec m + y := by simp [y]
      have h1M : onesMatrix m *ᵥ y = 0 := by
        ext i
        simpa [Matrix.mulVec, dotProduct] using horth
      have h1M_ones : onesMatrix m *ᵥ onesVec m = (m + 1 : ℝ) • onesVec m := by
        ext i
        simp [Matrix.mulVec, dotProduct]
      have hL_orth : onesVec m ⬝ᵥ (laplacianMatrix G.mat *ᵥ y) = 0 := by
        calc
          onesVec m ⬝ᵥ (laplacianMatrix G.mat *ᵥ y)
              = (onesVec m ᵥ* laplacianMatrix G.mat) ⬝ᵥ y :=
                Matrix.dotProduct_mulVec (onesVec m) (laplacianMatrix G.mat) y
          _ = (laplacianMatrix G.mat *ᵥ onesVec m) ⬝ᵥ y := by
                nth_rw 1 [← (isSymm_laplacianMatrix G).eq]
                rw [Matrix.vecMul_transpose]
          _ = 0 := by rw [laplacianMatrix_mulVec_ones G, zero_dotProduct]
      have hy_ineq : aL * (y ⬝ᵥ y) ≤ y ⬝ᵥ (laplacianMatrix G.mat *ᵥ y) :=
        algebraicConnectivity_le_rayleigh_of_orth_ones G horth
      have hy1 : y ⬝ᵥ onesVec m = 0 := by rw [dotProduct_comm, horth]
      have hxx : x ⬝ᵥ x = c ^ 2 * (m + 1 : ℝ) + y ⬝ᵥ y := by
        rw [hxy, dotProduct_add, add_dotProduct, add_dotProduct, dotProduct_smul, smul_dotProduct,
          dotProduct_smul, smul_dotProduct, horth, hy1, h11]
        ring
      have hDx :
          x ⬝ᵥ (D *ᵥ x) = (1 + aL) * (c ^ 2 * (m + 1 : ℝ)) +
            (y ⬝ᵥ y + y ⬝ᵥ (laplacianMatrix G.mat *ᵥ y)) := by
        have h1x : onesMatrix m *ᵥ x = (c * (m + 1 : ℝ)) • onesVec m := by
          nth_rw 1 [hxy]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, h1M_ones, h1M, add_zero, smul_smul]
        have hAx : nonlocalSystemMatrix 1 1 G.mat *ᵥ x =
            c • onesVec m + (y + laplacianMatrix G.mat *ᵥ y) := by
          nth_rw 1 [hxy]
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, nonlocalSystemMatrix_mulVec_ones G,
            one_smul, nonlocalSystemMatrix_def, scaledLaplacian_def, Matrix.add_mulVec, one_smul,
            one_smul, Matrix.one_mulVec]
        dsimp [D]
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, h1x, hAx, hxy]
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          h11, horth, hy1, hL_orth, mul_zero, zero_add, add_zero]
        field_simp
        ring
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, hDx, hxx, sub_nonneg]
      linarith
    obtain ⟨hDv, hv_norm⟩ :=
      mulVec_eigenvector_of_isHermitian' hD_herm (finToCard' (Fin.last m))
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let vL := hD_herm.eigenvectorBasis (e (finToCard' (Fin.last m)))
    have hq := hD_pos.dotProduct_mulVec_nonneg (WithLp.ofLp vL)
    have hmin : hD_herm.eigenvalues₀ (finToCard' (Fin.last m)) = minEig hD_herm :=
      (minEig_def hD_herm).symm
    rw [hmin] at hDv
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hDv,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hv_norm, smul_eq_mul, smul_eq_mul,
      mul_one, mul_one, sub_nonneg] at hq
    exact hq
  obtain ⟨i₀, hi₀⟩ := exists_eq_vecMin G.etaVec
  have hhad := (hadamard_loewner_bounds (Matrix.PosSemidef.one (n := Fin (m + 1)) (R := ℝ))
    hD_herm).1
  have hquad := hhad.dotProduct_mulVec_nonneg (Pi.single i₀ (1 : ℝ))
  have h1D :
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) ⊙ D =
        Matrix.diagonal (fun i ↦ aL / (m + 1 : ℝ) + 1 + G.etaVec i) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.hadamard_apply, Matrix.one_apply_eq, one_mul, Matrix.add_apply,
        Matrix.smul_apply, onesMatrix_apply, smul_eq_mul, mul_one, nonlocalSystemMatrix_def,
        scaledLaplacian_apply, laplacianMatrix_apply, ↓reduceIte, G.diag_zero i, sub_zero,
        Matrix.diagonal_apply_eq, GraphLaplacianKernel.etaVec_apply, etaVec_apply]
      ring
    · simp [hij]
  have hdiag1 : Matrix.diag (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = fun _ ↦ 1 := by
    ext i; simp
  rw [h1D, hdiag1, Matrix.diagonal_one, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  have hlhs :
      (Pi.single i₀ (1 : ℝ)) ⬝ᵥ
          (Matrix.diagonal (fun i ↦ aL / (m + 1 : ℝ) + 1 + G.etaVec i) *ᵥ
            Pi.single i₀ (1 : ℝ)) =
        aL / (m + 1 : ℝ) + 1 + vecMin G.etaVec := by
    rw [← hi₀]
    simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
  have hrhs : (Pi.single i₀ (1 : ℝ)) ⬝ᵥ Pi.single i₀ (1 : ℝ) = 1 := by
    simp [dotProduct, Pi.single_apply]
  rw [hlhs, hrhs, mul_one] at hquad
  have h1 : 1 + aL ≤ aL / (m + 1 : ℝ) + 1 + vecMin G.etaVec := le_trans hD_min hquad
  have h2 : aL * (m : ℝ) / (m + 1 : ℝ) ≤ vecMin G.etaVec := by
    have : aL - aL / (m + 1 : ℝ) = aL * (m : ℝ) / (m + 1 : ℝ) := by
      field_simp; ring
    linarith
  calc
    aL = ((m + 1 : ℝ) / (m : ℝ)) * (aL * (m : ℝ) / (m + 1 : ℝ)) := by field_simp
    _ ≤ ((m + 1 : ℝ) / (m : ℝ)) * vecMin G.etaVec :=
          mul_le_mul_of_nonneg_left h2 (by positivity)

/-- Unweighted complete graph `K_{m+1}` (`m ≥ 1`) with unit off-diagonal weights and zero
diagonal. -/
def completeGraphKernel (m : ℕ) [NeZero m] : GraphLaplacianKernel m where
  mat := Matrix.of fun i j ↦ if i = j then 0 else 1
  symm := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  entry_nonneg i j := by by_cases hij : i = j <;> simp [hij]
  entry_le_one i j := by by_cases hij : i = j <;> simp [hij]
  diag_zero i := by simp
  row_nonempty i := by
    have hm := NeZero.pos m
    by_cases hi : i = 0
    · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
      · subst hi; simp [Fin.ext_iff]
      · simp [hi, Fin.ext_iff]
    · refine ⟨0, Ne.symm hi, ?_⟩
      simp [hi]
  connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun i j ↦ ?_, ⟨0⟩⟩
    by_cases hij : i = j
    · subst hij; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((supportSimpleGraph_adj _ _ i j).mpr ⟨hij, by simp [hij]⟩)

@[simp, grind =]
theorem completeGraphKernel_mat_apply {m : ℕ} [NeZero m] (i j : Fin (m + 1)) :
    (completeGraphKernel m).mat i j = if i = j then 0 else 1 := by
  rfl

/-- Exact attainment of the algebraic-connectivity upper bound on the unweighted complete graph
`K_{m+1}`: `a(L(K_{m+1})) = m + 1 = ((m + 1) / m) min η`. -/
theorem algebraicConnectivity_completeGraph_eq {m : ℕ} [NeZero m] :
    algebraicConnectivity (isHermitian_laplacianMatrix (completeGraphKernel m)) = (m + 1 : ℝ) ∧
      ((m + 1 : ℝ) / (m : ℝ)) * vecMin (completeGraphKernel m).etaVec = (m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have heta : ∀ i : Fin (m + 1), (completeGraphKernel m).etaVec i = m := by
    intro i
    rw [GraphLaplacianKernel.etaVec_apply]
    have h1 : ∀ j : Fin (m + 1),
        (completeGraphKernel m).mat i j = (1 : ℝ) - if i = j then 1 else 0 := fun j ↦ by
      by_cases hij : i = j <;> simp [hij]
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hmin : vecMin (completeGraphKernel m).etaVec = m := by
    have heq : (completeGraphKernel m).etaVec = fun _ ↦ (m : ℝ) := funext heta
    rw [vecMin_def, heq]
    exact Finset.inf'_const Finset.univ_nonempty _
  have hratio : ((m + 1 : ℝ) / (m : ℝ)) * vecMin (completeGraphKernel m).etaVec = (m + 1 : ℝ) := by
    rw [hmin]; field_simp
  refine ⟨?_, hratio⟩
  have hle := (algebraicConnectivity_le (completeGraphKernel m)).trans hratio.le
  refine le_antisymm hle ?_
  have hL := isHermitian_laplacianMatrix (completeGraphKernel m)
  let idxLast := finToCard' (Fin.last m)
  let idxAlg := finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let jLast := e idxLast
  let jAlg := e idxAlg
  have hj_ne : jAlg ≠ jLast := by
    intro h
    have := congrArg Fin.val (e.injective h)
    simp [idxAlg, idxLast, finToCard'] at this
    have := NeZero.pos m
    omega
  have hLast_eig : hL.eigenvalues jLast = 0 := by
    rw [hL.eigenvalues_apply_equivOfCardEq]
    dsimp only [idxLast, finToCard']
    rw [← minEig_def]
    exact laplacianMatrix_minEig_eq_zero (completeGraphKernel m)
  obtain ⟨c0, hc0⟩ := (laplacianMatrix_mulVec_eq_zero_iff (completeGraphKernel m) _).mp (by
    have hlin := hL.mulVec_eigenvectorBasis jLast
    rw [hLast_eig, zero_smul] at hlin
    exact hlin)
  have hc0_ne : c0 ≠ 0 := by
    intro h0
    have hv0 : hL.eigenvectorBasis jLast = 0 := PiLp.ext fun k ↦ by
      simpa [h0] using congr_fun hc0 k
    have hn := hL.eigenvectorBasis.orthonormal.1 jLast
    rw [hv0, norm_zero] at hn
    norm_num at hn
  let w := hL.eigenvectorBasis jAlg
  have hLw : laplacianMatrix (completeGraphKernel m).mat *ᵥ WithLp.ofLp w =
      algebraicConnectivity hL • WithLp.ofLp w := by
    have hlin := hL.mulVec_eigenvectorBasis jAlg
    rw [hL.eigenvalues_apply_equivOfCardEq] at hlin
    exact hlin
  have horth_1 : onesVec m ⬝ᵥ WithLp.ofLp w = 0 := by
    have horth := hL.eigenvectorBasis.orthonormal.2 hj_ne.symm
    have h1 : ∀ k, (hL.eigenvectorBasis jLast).ofLp k = c0 * onesVec m k := fun k ↦
      congr_fun hc0 k
    have hsum :
        c0 * (onesVec m ⬝ᵥ WithLp.ofLp w) =
          @inner ℝ _ _ (hL.eigenvectorBasis jLast) w := by
      rw [PiLp.inner_apply, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [h1 k, inner, mul_comm]
    rw [horth] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hc0_ne
  have heig_all :
      laplacianMatrix (completeGraphKernel m).mat *ᵥ WithLp.ofLp w =
        (m + 1 : ℝ) • WithLp.ofLp w := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have hsplit :
        ∑ j : Fin (m + 1), laplacianMatrix (completeGraphKernel m).mat i j * w j =
          (m + 1 : ℝ) * w i - ∑ j : Fin (m + 1), w j := by
      have hterm : ∀ j : Fin (m + 1),
          laplacianMatrix (completeGraphKernel m).mat i j * w j =
            (if j = i then (m + 1 : ℝ) * w i else 0) - w j := fun j ↦ by
        by_cases hij : j = i
        · subst hij
          have heta' : etaVec (completeGraphKernel m).mat j = m := by
            rw [etaVec_apply, ← GraphLaplacianKernel.etaVec_apply, heta j]
          simp only [laplacianMatrix_apply, heta', (completeGraphKernel m).diag_zero j,
            sub_zero, ↓reduceIte]
          ring
        · simp [laplacianMatrix_apply, hij, Ne.symm hij]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hsum0 : ∑ j : Fin (m + 1), w j = 0 := by
      simpa [onesVec_apply, dotProduct] using horth_1
    rw [hsplit, hsum0, sub_zero]
    rfl
  have hw_ne : WithLp.ofLp w ≠ 0 := by
    have hn := hL.eigenvectorBasis.orthonormal.1 jAlg
    intro h0
    have hw0 : hL.eigenvectorBasis jAlg = 0 := PiLp.ext fun k ↦ congr_fun h0 k
    rw [hw0, norm_zero] at hn
    norm_num at hn
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hw_ne
  have hreq := congr_fun (hLw.symm.trans heig_all) r
  simp only [Pi.smul_apply, smul_eq_mul] at hreq
  exact (mul_right_cancel₀ hr hreq).symm.le

/-- Lower bound on eigenvalues of the deflated Laplacian block: for
`E = L_{2:n,2:n} + Γ_{2:n,1} 1_{n-1}ᵀ` on `m ≥ 1` (`n = m + 1 ≥ 2`), every real eigenvalue
`μEig` of `E` satisfies `min_{i ∈ ⟦2,n⟧} Γ_{i,1} ≤ μEig`. -/
theorem min_eigenvalue_deflatedBlock_ge {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m)
    {μEig : ℝ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (deflatedLaplacianBlock G.mat)) μEig) :
    Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) ≤ μEig := by
  let S : Matrix (Fin m) (Fin m) ℝ := (laplacianMatrix G.mat).submatrix Fin.succ Fin.succ
  have hS_symm : S.IsSymm := by
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.submatrix_apply, laplacianMatrix_apply,
      G.symm.apply j.succ i.succ]
    by_cases hij : j = i
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hS_symm, fun x hx ↦ ?_⟩
    let x' : Fin (m + 1) → ℝ := Fin.cases 0 x
    have hx'_ne : x' ≠ 0 := by
      intro h0
      apply hx
      ext i
      simpa [x'] using congr_fun h0 i.succ
    have hq_eq : x ⬝ᵥ (S *ᵥ x) = x' ⬝ᵥ (laplacianMatrix G.mat *ᵥ x') := by
      simp only [dotProduct, Matrix.mulVec, S, Matrix.submatrix_apply, x', Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]
    rw [star_trivial, hq_eq, dotProduct_laplacianMatrix_mulVec G]
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        G.mat i j * (x' i - x' j) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (G.entry_nonneg i j) (sq_nonneg _))
    refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
    have hsum0 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), G.mat i j * (x' i - x' j) ^ 2 = 0 := by
      linarith
    have hadj : ∀ i j : Fin (m + 1), G.supportGraph.Adj i j → x' i = x' j := by
      intro i j hij
      have hi : ∑ k : Fin (m + 1), G.mat i k * (x' i - x' k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.entry_nonneg a b) (sq_nonneg _)).mp
          hsum0 i (Finset.mem_univ i)
      have h0 : G.mat i j * (x' i - x' j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
          mul_nonneg (G.entry_nonneg i b) (sq_nonneg _)).mp hi j (Finset.mem_univ j)
      have hij_pos : 0 < G.mat i j := ((G.supportGraph_adj i j).mp hij).2
      have hsq : (x' i - x' j) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hij_pos.ne'
      linarith [sq_eq_zero_iff.mp hsq]
    have hreach : ∀ i j : Fin (m + 1), G.supportGraph.Reachable i j → x' i = x' j := by
      rintro i j ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    apply hx'_ne
    ext i
    rw [Pi.zero_apply, hreach i 0 (G.supportGraph_connected i 0)]
    rfl
  let F : Matrix (Fin m) (Fin m) ℝ := 1 + Matrix.of fun _ _ ↦ 1
  have hS_ones : S *ᵥ (fun _ : Fin m ↦ 1) = fun i : Fin m ↦ G.mat i.succ 0 := by
    ext i
    have h0 := congr_fun (laplacianMatrix_mulVec_ones G) i.succ
    simp only [Matrix.mulVec, dotProduct, onesVec_apply, mul_one, Pi.zero_apply,
      Fin.sum_univ_succ] at h0
    have hL0 : laplacianMatrix G.mat i.succ 0 = -G.mat i.succ 0 := by
      simp [laplacianMatrix_apply]
    rw [hL0] at h0
    simp only [Matrix.mulVec, dotProduct, S, Matrix.submatrix_apply, mul_one]
    linarith
  have hE_eq : deflatedLaplacianBlock G.mat = S * F := by
    ext i j
    rw [deflatedLaplacianBlock_def, Matrix.add_apply, Matrix.vecMulVec_apply, mul_one,
      Matrix.mul_apply]
    have hsum :
        ∑ k : Fin m, S i k * F k j = S i j + ∑ k : Fin m, S i k := by
      have hterm : ∀ k : Fin m, S i k * F k j = (if k = j then S i k else 0) + S i k := fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp [F]; ring
        · simp [F, hkj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      simp
    have hrow : ∑ k : Fin m, S i k = G.mat i.succ 0 := by
      simpa [Matrix.mulVec, dotProduct] using congr_fun hS_ones i
    rw [hsum, hrow]
  obtain ⟨v, hv_eig, hv_ne⟩ := hμ.exists_hasEigenvector
  have hv_mul : deflatedLaplacianBlock G.mat *ᵥ v = μEig • v := by
    simpa [Matrix.toLin'_apply] using Module.End.mem_eigenspace_iff.mp hv_eig
  rw [hE_eq, ← Matrix.mulVec_mulVec] at hv_mul
  set w := F *ᵥ v
  have hSw : w ⬝ᵥ (S *ᵥ w) = μEig * (v ⬝ᵥ w) := by
    calc
      w ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (μEig • v) := by rw [hv_mul]
      _ = μEig * (w ⬝ᵥ v) := by rw [dotProduct_smul, smul_eq_mul]
      _ = μEig * (v ⬝ᵥ w) := by rw [dotProduct_comm w v]
  let s : ℝ := ∑ i : Fin m, v i
  have hw_apply : ∀ i : Fin m, w i = v i + s := fun i ↦ by
    have hterm : ∀ k : Fin m, F i k * v k = (if k = i then v i else 0) + v k := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [F]; ring
      · simp [F, hki, Ne.symm hki]
    simp only [w, Matrix.mulVec, dotProduct, s]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hvv_pos : 0 < v ⬝ᵥ v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    have hle : v i * v i ≤ ∑ k : Fin m, v k * v k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (v k)) (Finset.mem_univ i)
    exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
  have hvw_eq : v ⬝ᵥ w = v ⬝ᵥ v + s ^ 2 := by
    simp only [dotProduct, hw_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, s]
    ring
  have hww_eq : w ⬝ᵥ w = v ⬝ᵥ v + (m + 2 : ℝ) * s ^ 2 := by
    simp only [dotProduct, hw_apply]
    have hsum : ∑ i : Fin m, (v i + s) * (v i + s) =
        (∑ i : Fin m, v i * v i) + 2 * s * (∑ i : Fin m, v i) + (∑ _ : Fin m, s * s) := by
      calc
        ∑ i : Fin m, (v i + s) * (v i + s)
            = ∑ i : Fin m, ((v i * v i + 2 * s * v i) + s * s) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin m, (v i * v i + 2 * s * v i)) + ∑ _ : Fin m, s * s :=
              Finset.sum_add_distrib
        _ = (∑ i : Fin m, v i * v i) + 2 * s * (∑ i : Fin m, v i) + ∑ _ : Fin m, s * s := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum]
    have hcard : (∑ _ : Fin m, s * s) = (m : ℝ) * s ^ 2 := by
      simp [sq]
    have hs' : ∑ i : Fin m, v i = s := rfl
    rw [hcard, hs']
    ring
  have hvw_pos : 0 < v ⬝ᵥ w := by
    rw [hvw_eq]
    exact add_pos_of_pos_of_nonneg hvv_pos (sq_nonneg s)
  have hvw_le_ww : v ⬝ᵥ w ≤ w ⬝ᵥ w := by
    rw [hvw_eq, hww_eq]
    nlinarith [sq_nonneg s, show (0 : ℝ) ≤ m from by positivity]
  have hSw_ge : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) * (w ⬝ᵥ w) ≤
      w ⬝ᵥ (S *ᵥ w) := by
    let x' : Fin (m + 1) → ℝ := Fin.cases 0 w
    have hq_eq : w ⬝ᵥ (S *ᵥ w) = x' ⬝ᵥ (laplacianMatrix G.mat *ᵥ x') := by
      simp only [dotProduct, Matrix.mulVec, S, Matrix.submatrix_apply, x', Fin.sum_univ_succ,
        Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, zero_add]
    rw [hq_eq, dotProduct_laplacianMatrix_mulVec G, Fin.sum_univ_succ]
    have h0term :
        ∑ j : Fin (m + 1), G.mat 0 j * (x' 0 - x' j) ^ 2 =
          ∑ j : Fin m, G.mat j.succ 0 * w j ^ 2 := by
      rw [Fin.sum_univ_succ, G.diag_zero 0, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← G.symm.apply j.succ 0]
      simp [x']
    have hother :
        ∑ i : Fin m, ∑ j : Fin (m + 1), G.mat i.succ j * (x' i.succ - x' j) ^ 2 =
          (∑ i : Fin m, G.mat i.succ 0 * w i ^ 2) +
            ∑ i : Fin m, ∑ j : Fin m, G.mat i.succ j.succ * (w i - w j) ^ 2 := by
      have hsplit : ∀ i : Fin m,
          ∑ j : Fin (m + 1), G.mat i.succ j * (x' i.succ - x' j) ^ 2 =
            G.mat i.succ 0 * w i ^ 2 + ∑ j : Fin m, G.mat i.succ j.succ * (w i - w j) ^ 2 := by
        intro i
        rw [Fin.sum_univ_succ]
        simp [x']
      simp_rw [hsplit, Finset.sum_add_distrib]
    have hnonneg_tail : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, G.mat i.succ j.succ * (w i - w j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (G.entry_nonneg _ _) (sq_nonneg _)
    rw [h0term, hother]
    have hquad_ge : ∑ i : Fin m, G.mat i.succ 0 * w i ^ 2 ≤
        (1 / 2 : ℝ) * ((∑ j : Fin m, G.mat j.succ 0 * w j ^ 2) +
          ((∑ i : Fin m, G.mat i.succ 0 * w i ^ 2) +
            ∑ i : Fin m, ∑ j : Fin m, G.mat i.succ j.succ * (w i - w j) ^ 2)) := by
      linarith
    have hmin_le :
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) * (w ⬝ᵥ w) ≤
          ∑ i : Fin m, G.mat i.succ 0 * w i ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    exact hmin_le.trans hquad_ge
  have hmin_nonneg :
      0 ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) := by
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0)
    rw [hi₀]
    exact G.entry_nonneg i₀.succ 0
  have hfinal :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) * (v ⬝ᵥ w) ≤
        μEig * (v ⬝ᵥ w) := by
    calc
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) * (v ⬝ᵥ w)
          ≤ Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) * (w ⬝ᵥ w) :=
            mul_le_mul_of_nonneg_left hvw_le_ww hmin_nonneg
      _ ≤ w ⬝ᵥ (S *ᵥ w) := hSw_ge
      _ = μEig * (v ⬝ᵥ w) := hSw
  exact le_of_mul_le_mul_right hfinal hvw_pos

/-- Algebraic-connectivity lower bound `μ min_{i ∈ ⟦2,n⟧} Γ_{i,1} + λ ≤ a(A)` on the regularized
nonlocal system `A = λ I + μ L`. -/
theorem algebraicConnectivity_nonlocalSystem_ge {m : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m) {lam μ : ℝ} (hμ : 0 < μ) :
    μ * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) + lam ≤
      algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ) := by
  have haL_ge :
      Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) ≤
        algebraicConnectivity (isHermitian_laplacianMatrix G) := by
    have hL := isHermitian_laplacianMatrix G
    let idxLast := finToCard' (Fin.last m)
    let idxAlg := finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1))
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
    let jLast := e idxLast
    let jAlg := e idxAlg
    have hj_ne : jAlg ≠ jLast := by
      intro h
      have := congrArg Fin.val (e.injective h)
      simp [idxAlg, idxLast, finToCard'] at this
      have := NeZero.pos m
      omega
    have hLast_eig : hL.eigenvalues jLast = 0 := by
      rw [hL.eigenvalues_apply_equivOfCardEq]
      dsimp only [idxLast, finToCard']
      rw [← minEig_def]
      exact laplacianMatrix_minEig_eq_zero G
    obtain ⟨c0, hc0⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp (by
      have hlin := hL.mulVec_eigenvectorBasis jLast
      rw [hLast_eig, zero_smul] at hlin
      exact hlin)
    have hc0_ne : c0 ≠ 0 := by
      intro h0
      have hv0 : hL.eigenvectorBasis jLast = 0 := PiLp.ext fun k ↦ by
        simpa [h0] using congr_fun hc0 k
      have hn := hL.eigenvectorBasis.orthonormal.1 jLast
      rw [hv0, norm_zero] at hn
      norm_num at hn
    let w := hL.eigenvectorBasis jAlg
    have hLw : laplacianMatrix G.mat *ᵥ WithLp.ofLp w =
        algebraicConnectivity hL • WithLp.ofLp w := by
      have hlin := hL.mulVec_eigenvectorBasis jAlg
      rw [hL.eigenvalues_apply_equivOfCardEq] at hlin
      exact hlin
    have horth_1 : onesVec m ⬝ᵥ WithLp.ofLp w = 0 := by
      have horth := hL.eigenvectorBasis.orthonormal.2 hj_ne.symm
      have h1 : ∀ k, (hL.eigenvectorBasis jLast).ofLp k = c0 * onesVec m k := fun k ↦
        congr_fun hc0 k
      have hsum :
          c0 * (onesVec m ⬝ᵥ WithLp.ofLp w) =
            @inner ℝ _ _ (hL.eigenvectorBasis jLast) w := by
        rw [PiLp.inner_apply, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [h1 k, inner, mul_comm]
      rw [horth] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hc0_ne
    let y := onesBasisMatrixQInv m *ᵥ WithLp.ofLp w
    have hy0 : y 0 = 0 := by
      simp only [y, onesBasisMatrixQInv_eq_formula, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_diagonal, Fin.cases_zero, zero_mul, sub_zero,
        smul_eq_mul]
      have h1w : (onesMatrix m *ᵥ WithLp.ofLp w) 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, onesMatrix_apply, onesVec_apply] using horth_1
      rw [h1w, mul_zero]
    let y' : Fin m → ℝ := fun i ↦ y i.succ
    have hy'_ne : y' ≠ 0 := by
      intro h0
      have hy_zero : y = 0 := by
        ext i
        refine Fin.cases hy0 (fun i' ↦ congr_fun h0 i') i
      have hw_zero : WithLp.ofLp w = 0 := by
        calc
          WithLp.ofLp w = (onesBasisMatrixQ m * onesBasisMatrixQInv m) *ᵥ WithLp.ofLp w := by
            rw [onesBasisMatrixQ_mul_inv, Matrix.one_mulVec]
          _ = onesBasisMatrixQ m *ᵥ y := by rw [← Matrix.mulVec_mulVec]
          _ = 0 := by rw [hy_zero, Matrix.mulVec_zero]
      have hn := hL.eigenvectorBasis.orthonormal.1 jAlg
      have hw0 : hL.eigenvectorBasis jAlg = 0 := PiLp.ext fun k ↦ congr_fun hw_zero k
      rw [hw0, norm_zero] at hn
      norm_num at hn
    have hQy : onesBasisMatrixQ m *ᵥ y = WithLp.ofLp w := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, onesBasisMatrixQ_mul_inv, Matrix.one_mulVec]
    have hEy' : deflatedLaplacianBlock G.mat *ᵥ y' = algebraicConnectivity hL • y' := by
      have hblock : (onesBasisMatrixQInv m * laplacianMatrix G.mat * onesBasisMatrixQ m) *ᵥ y =
          algebraicConnectivity hL • y := by
        calc
          (onesBasisMatrixQInv m * laplacianMatrix G.mat * onesBasisMatrixQ m) *ᵥ y
              = (onesBasisMatrixQInv m * laplacianMatrix G.mat) *ᵥ (onesBasisMatrixQ m *ᵥ y) := by
                rw [← Matrix.mulVec_mulVec]
          _ = onesBasisMatrixQInv m *ᵥ (laplacianMatrix G.mat *ᵥ WithLp.ofLp w) := by
                rw [hQy, ← Matrix.mulVec_mulVec]
          _ = algebraicConnectivity hL • y := by
                rw [hLw, Matrix.mulVec_smul]
      rw [onesBasisMatrixQInv_mul_laplacian_mul_Q] at hblock
      ext i
      have hi := congr_fun hblock i.succ
      simpa [blockDiagScalar_succ_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hy0,
        blockDiagScalar_succ_zero, y'] using hi
    refine min_eigenvalue_deflatedBlock_ge G ?_
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    apply hy'_ne
    have hy'_mem : y' ∈ Module.End.eigenspace (Matrix.toLin' (deflatedLaplacianBlock G.mat))
        (algebraicConnectivity hL) := by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hEy'
    rw [hbot] at hy'_mem
    exact hy'_mem
  rw [algebraicConnectivity_nonlocalSystem_eq G hμ.le]
  linarith [mul_le_mul_of_nonneg_left haL_ge hμ.le]

/-- Full-column algebraic-connectivity lower bound `μ min_{i ∈ ⟦1,n⟧} Γ_{i,1} + λ ≤ a(A)` on
`A = λ I + μ L`. -/
theorem algebraicConnectivity_nonlocalSystem_ge_fullCol {m : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m) {lam μ : ℝ} (hμ : 0 ≤ μ) :
    μ * vecMin (fun i : Fin (m + 1) ↦ G.mat i 0) + lam ≤
      algebraicConnectivity (isHermitian_nonlocalSystemMatrix G lam μ) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [zero_mul, zero_add, algebraicConnectivity_nonlocalSystem_eq G le_rfl, zero_mul, add_zero]
  · have hle :
        vecMin (fun i : Fin (m + 1) ↦ G.mat i 0) ≤
          Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) := by
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0)
      rw [hi₀]
      exact vecMin_le (fun i : Fin (m + 1) ↦ G.mat i 0) i₀.succ
    have haL_ge :
        Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) ≤
          algebraicConnectivity (isHermitian_laplacianMatrix G) := by
      have h1 := algebraicConnectivity_nonlocalSystem_ge G (lam := 1) hμ_pos
      rw [algebraicConnectivity_nonlocalSystem_eq G hμ_pos.le] at h1
      have hmul : μ * Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0) ≤
          μ * algebraicConnectivity (isHermitian_laplacianMatrix G) := by linarith
      exact le_of_mul_le_mul_left hmul hμ_pos
    rw [algebraicConnectivity_nonlocalSystem_eq G hμ_pos.le]
    linarith [mul_le_mul_of_nonneg_left (hle.trans haL_ge) hμ_pos.le]

/-- If a real Hermitian `(m + 1) × (m + 1)` matrix `H` (`m ≥ 1`) satisfies
`minEig hH < algebraicConnectivity hH`, then `minEig hH` is a simple root of `H.charpoly`. -/
theorem rootMultiplicity_minEig_eq_one_of_lt_algebraicConnectivity {m : ℕ} [NeZero m]
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hH : H.IsHermitian)
    (hlt : minEig hH < algebraicConnectivity hH) :
    Polynomial.rootMultiplicity (minEig hH) H.charpoly = 1 := by
  classical
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let idxLast := finToCard' (Fin.last m)
  let idxAlg := finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1))
  rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp, Multiset.count_map, ← Finset.filter_val,
    Finset.card_val]
  refine Finset.card_eq_one.mpr ⟨e idxLast, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hj_ne
    have hidx_ne : e.symm j ≠ idxLast := fun h ↦ hj_ne (by rw [← h, Equiv.apply_symm_apply])
    have hk_le : (e.symm j : ℕ) ≤ idxAlg := finToCard'_val_le_pred hidx_ne
    have hge : algebraicConnectivity hH ≤ hH.eigenvalues j := by
      have hanti := hH.eigenvalues₀_antitone hk_le
      have heq := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
      rw [Equiv.apply_symm_apply] at heq
      rw [algebraicConnectivity_def]
      dsimp only [idxAlg, finToCard'] at hanti
      linarith
    linarith
  · rintro rfl
    rw [hH.eigenvalues_apply_equivOfCardEq, minEig_def]
    rfl

/-- If a real Hermitian `(m + 1) × (m + 1)` matrix `H` (`m ≥ 1`) satisfies `minEig hH = 0`,
`0 < algebraicConnectivity hH`, and `H.charpoly = X * B₂.charpoly`, then `B₂.charpoly` splits over
`ℝ`, `spectrum ℝ B₂ = spectrum ℝ H \ {0}`, and `algebraicConnectivity hH` is the strictly positive
least real eigenvalue of `B₂`. -/
theorem isLeast_eigenvalue_of_isHermitian_charpoly_zero_factor {m : ℕ} [NeZero m]
    {H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hH : H.IsHermitian)
    (hmin : minEig hH = 0) (halg : 0 < algebraicConnectivity hH)
    {B₂ : Matrix (Fin m) (Fin m) ℝ}
    (hchar : H.charpoly = Polynomial.X * B₂.charpoly) :
    B₂.charpoly.Splits ∧
      spectrum ℂ (B₂.map (algebraMap ℝ ℂ)) = algebraMap ℝ ℂ '' spectrum ℝ B₂ ∧
      spectrum ℝ B₂ = spectrum ℝ H \ {0} ∧
      IsLeast {μEig : ℝ | Module.End.HasEigenvalue (Matrix.toLin' B₂) μEig}
        (algebraicConnectivity hH) := by
  have hchar0 : H.charpoly = (Polynomial.X - Polynomial.C 0) * B₂.charpoly := by
    simpa using hchar
  have hrm : Polynomial.rootMultiplicity 0 H.charpoly = 1 := by
    rw [← hmin]
    exact rootMultiplicity_minEig_eq_one_of_lt_algebraicConnectivity hH (hmin ▸ halg)
  have hsp := splits_and_spectrum_of_isHermitian_charpoly_factor hH hchar0
  have hdiff := spectrum_eq_diff_of_isHermitian_charpoly_factor hH hchar0 hrm
  refine ⟨hsp.1, hsp.2.1, hdiff, ?_⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  let idxLast := finToCard' (Fin.last m)
  let idxAlg := finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1))
  have hset_eq :
      {μEig : ℝ | Module.End.HasEigenvalue (Matrix.toLin' B₂) μEig} = spectrum ℝ H \ {0} := by
    ext μEig
    change Module.End.HasEigenvalue (Matrix.toLin' B₂) μEig ↔ μEig ∈ spectrum ℝ H \ {0}
    rw [hasEigenvalue_toLin'_iff_mem_spectrum, hdiff]
  rw [hset_eq]
  refine ⟨⟨?_, halg.ne'⟩, ?_⟩
  · rw [hH.spectrum_real_eq_range_eigenvalues]
    exact ⟨e idxAlg, by rw [hH.eigenvalues_apply_equivOfCardEq]; rfl⟩
  · rintro μEig ⟨hmem, hne0⟩
    rw [hH.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨j, rfl⟩ := hmem
    have hidx_ne : e.symm j ≠ idxLast := by
      intro h
      apply hne0
      have hj : j = e idxLast := by rw [← h, Equiv.apply_symm_apply]
      rw [Set.mem_singleton_iff, hj, hH.eigenvalues_apply_equivOfCardEq]
      dsimp only [idxLast, finToCard']
      rw [← minEig_def]
      exact hmin
    have hk_le : (e.symm j : ℕ) ≤ idxAlg := finToCard'_val_le_pred hidx_ne
    have hanti := hH.eigenvalues₀_antitone hk_le
    have heq := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [Equiv.apply_symm_apply] at heq
    rw [heq]
    exact hanti

/-- Strict positivity `0 < a(L)` of the algebraic connectivity of a connected graph Laplacian on
`m + 1 ≥ 2` vertices. -/
theorem algebraicConnectivity_laplacian_pos {m : ℕ} [NeZero m] (G : GraphLaplacianKernel m) :
    0 < algebraicConnectivity (isHermitian_laplacianMatrix G) := by
  refine lt_of_le_of_ne ((laplacianMatrix_posSemidef G).eigenvalues₀_nonneg _) ?_
  intro h0
  let hL := isHermitian_laplacianMatrix G
  let idxLast := finToCard' (Fin.last m)
  let idxAlg := finToCard' (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1))
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (m + 1))))
  have hj_ne : e idxAlg ≠ e idxLast := by
    intro h
    have := congrArg Fin.val (e.injective h)
    simp only [idxAlg, idxLast, finToCard', finCongr_apply, Fin.val_cast, Fin.val_last] at this
    have := NeZero.pos m
    omega
  have hLast_eig : hL.eigenvalues (e idxLast) = 0 := by
    rw [hL.eigenvalues_apply_equivOfCardEq]
    dsimp only [idxLast, finToCard']
    rw [← minEig_def]
    exact laplacianMatrix_minEig_eq_zero G
  obtain ⟨c0, hc0⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp (by
    have hlin := hL.mulVec_eigenvectorBasis (e idxLast)
    rw [hLast_eig, zero_smul] at hlin
    exact hlin)
  have hc0_ne : c0 ≠ 0 := by
    intro hc
    have hv0 : hL.eigenvectorBasis (e idxLast) = 0 := PiLp.ext fun k ↦ by
      simpa [hc] using congr_fun hc0 k
    have hn := hL.eigenvectorBasis.orthonormal.1 (e idxLast)
    rw [hv0, norm_zero] at hn
    norm_num at hn
  have hAlg_eig : hL.eigenvalues (e idxAlg) = 0 := by
    rw [hL.eigenvalues_apply_equivOfCardEq]
    exact h0.symm
  obtain ⟨c1, hc1⟩ := (laplacianMatrix_mulVec_eq_zero_iff G _).mp (by
    have hlin := hL.mulVec_eigenvectorBasis (e idxAlg)
    rw [hAlg_eig, zero_smul] at hlin
    exact hlin)
  have hc1_ne : c1 ≠ 0 := by
    intro hc
    have hv0 : hL.eigenvectorBasis (e idxAlg) = 0 := PiLp.ext fun k ↦ by
      simpa [hc] using congr_fun hc1 k
    have hn := hL.eigenvectorBasis.orthonormal.1 (e idxAlg)
    rw [hv0, norm_zero] at hn
    norm_num at hn
  have horth := hL.eigenvectorBasis.orthonormal.2 hj_ne
  dsimp only at horth
  rw [PiLp.inner_apply] at horth
  have hsum :
      (∑ k : Fin (m + 1), @inner ℝ _ _ ((hL.eigenvectorBasis (e idxAlg)).ofLp k)
        ((hL.eigenvectorBasis (e idxLast)).ofLp k)) =
        (c1 * c0) * (m + 1 : ℝ) := by
    have h1 : ∀ k, (hL.eigenvectorBasis (e idxAlg)).ofLp k = c1 := fun k ↦ by
      simpa [onesVec_apply] using congr_fun hc1 k
    have h2 : ∀ k, (hL.eigenvectorBasis (e idxLast)).ofLp k = c0 := fun k ↦ by
      simpa [onesVec_apply] using congr_fun hc0 k
    simp only [h1, h2, inner, RCLike.re_to_real, star_trivial, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum] at horth
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero hc1_ne hc0_ne) hm1 horth

/-- Characteristic polynomial factorization `(laplacianMatrix G.mat).charpoly = X * E.charpoly`. -/
theorem charpoly_laplacianMatrix_eq_X_mul_deflatedLaplacianBlock {m : ℕ}
    (G : GraphLaplacianKernel m) :
    (laplacianMatrix G.mat).charpoly =
      Polynomial.X * (deflatedLaplacianBlock G.mat).charpoly := by
  have hQ_unit : IsUnit (onesBasisMatrixQ m) :=
    IsUnit.of_mul_eq_one (onesBasisMatrixQInv m) (onesBasisMatrixQ_mul_inv m)
  have hQ_inv : (onesBasisMatrixQ m)⁻¹ = onesBasisMatrixQInv m :=
    Matrix.inv_eq_left_inv (onesBasisMatrixQInv_mul m)
  have hsim : similarityTransform (onesBasisMatrixQ m) (laplacianMatrix G.mat) =
      blockDiagScalar 0 (deflatedLaplacianBlock G.mat) := by
    rw [similarityTransform_def, hQ_inv]
    exact onesBasisMatrixQInv_mul_laplacian_mul_Q G
  rw [← charpoly_similarityTransform hQ_unit (laplacianMatrix G.mat), hsim,
    charpoly_blockDiagScalar]
  simp

/-- Complete real splitting, complex-spectrum reality, and minimum real eigenvalue `a(L)` for the
non-symmetric deflated Laplacian block `E = deflatedLaplacianBlock G.mat`: all complex eigenvalues
of `E` are real, `spectrum ℝ E = spectrum ℝ L \ {0}`, and `a(L) ≥ min_{i ∈ ⟦2,n⟧} Γ_{i,1}` is the
least eigenvalue of `E`. -/
theorem isLeast_eigenvalue_deflatedLaplacianBlock {m : ℕ} [NeZero m]
    (G : GraphLaplacianKernel m) :
    (deflatedLaplacianBlock G.mat).charpoly.Splits ∧
      spectrum ℂ ((deflatedLaplacianBlock G.mat).map (algebraMap ℝ ℂ)) =
        algebraMap ℝ ℂ '' spectrum ℝ (deflatedLaplacianBlock G.mat) ∧
      spectrum ℝ (deflatedLaplacianBlock G.mat) = spectrum ℝ (laplacianMatrix G.mat) \ {0} ∧
      IsLeast {μEig : ℝ |
          Module.End.HasEigenvalue (Matrix.toLin' (deflatedLaplacianBlock G.mat)) μEig}
        (algebraicConnectivity (isHermitian_laplacianMatrix G)) ∧
      (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ G.mat i.succ 0)) ≤
        algebraicConnectivity (isHermitian_laplacianMatrix G) := by
  have hmain := isLeast_eigenvalue_of_isHermitian_charpoly_zero_factor
    (isHermitian_laplacianMatrix G) (laplacianMatrix_minEig_eq_zero G)
    (algebraicConnectivity_laplacian_pos G)
    (charpoly_laplacianMatrix_eq_X_mul_deflatedLaplacianBlock G)
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2,
    min_eigenvalue_deflatedBlock_ge G hmain.2.2.2.1⟩

end Papers.arxiv_2407_06834

end
