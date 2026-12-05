module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Clare, Chi-Kwong Li, Edward Poon,
   Eric Swartz, "Noncommutative distances on graphs: An explicit approach via Birkhoff-James
   orthogonality", arXiv:2409.04146, https://arxiv.org/abs/2409.04146v1, DOI:
   https://doi.org/10.1016/j.geomphys.2025.105483. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2409_04146.PathWeights

import PaperLib.Analysis.Matrix.BirkhoffOrthogonality
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Irreducible Positive-Weight Maximum Formula on Path Graphs

This module formalizes the Perron--Frobenius and Birkhoff--James analysis of positive maximizers
`z : Fin (n - 1) → ℝ` on path graphs from Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`,
Section 3.1, Proposition `\ref{P:irred}` and the norm-one criterion used in Theorem
`\ref{thm:maxatviabledecomp}`):

1. **Irreducibility**: `pathLMatrix n d z` (and `pathDiracMatrix n d`) is irreducible whenever
   `2 ≤ n`, `∀ i, 0 < d i`, and `∀ i, 0 < z i`.
2. **Singular-pair spectral characterization**: via the parity-shuffle block similarity, a positive
   singular pair `(x, y)` for `1` forces `‖pathTMatrix n d z‖ = 1`, and conversely when
   `‖pathTMatrix n d z‖ = 1` there is a unique positive unit singular pair `(x, y)` (up to
   simultaneous sign `±(x, y)` among all unit pairs attaining `u ⬝ᵥ (T *ᵥ v) = 1`).
3. **Birkhoff--James optimality and Proposition `\ref{P:irred}`**: at a positive maximizer `z` of
   `∑ i, z i` subject to `‖pathTMatrix n d z‖ = 1`, `pathTMatrix n d z` is Birkhoff--James
   orthogonal to `R_j - R_{j+1}`, forcing `x = pathUnitX n d`, `y = pathUnitY n d`, and
   `∑ i, z i = ‖μ(d)‖ * ‖ν(d)‖ / d 0`.

## Main declarations

- `Papers.arxiv_2409_04146.pathLMatrix_nonneg`,
  `Papers.arxiv_2409_04146.isIrreducible_pathLMatrix`,
  `Papers.arxiv_2409_04146.isIrreducible_pathDiracMatrix`
- `Papers.arxiv_2409_04146.pathLMatrix_mulVec_parityShuffle_iff`,
  `Papers.arxiv_2409_04146.l2_opNorm_pathTMatrix_eq_one_of_pos_singular_pair`,
  `Papers.arxiv_2409_04146.exists_unique_pos_unit_singular_pair_of_pos`
- `Papers.arxiv_2409_04146.pathTMatrix_mulVec_pathUnitY_of_pos_maximizer`,
  `Papers.arxiv_2409_04146.pathTMatrix_transpose_mulVec_pathUnitX_of_pos_maximizer`,
  `Papers.arxiv_2409_04146.sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec`,
  `Papers.arxiv_2409_04146.prop_irred`,
  `Papers.arxiv_2409_04146.prop_irred_sqrt`

## Source correspondence

Corresponds to `NC_distance_arxiv_v1.tex` (`arXiv:2409.04146v1`),
Section `\label{sect:path}`:
- Irreducibility of `L(z)` when `z > 0`: `isIrreducible_pathLMatrix`.
- Norm-one criterion from a positive singular pair (used in `\label{thm:maxatviabledecomp}` (ii)):
  `l2_opNorm_pathTMatrix_eq_one_of_pos_singular_pair`.
- Uniqueness of the positive unit singular pair and Birkhoff--James proof of `\label{P:irred}`
  and `\label{E:max-irred}`: `exists_unique_pos_unit_singular_pair_of_pos`,
  `pathTMatrix_mulVec_pathUnitY_of_pos_maximizer`,
  `pathTMatrix_transpose_mulVec_pathUnitX_of_pos_maximizer`, `prop_irred`, `prop_irred_sqrt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_04146

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

/-! ### 1. Irreducibility of `pathLMatrix` and `pathDiracMatrix` -/

section Irreducibility

/-- Every entry of `pathLMatrix n d z` is nonnegative when `d` and `z` are entrywise
nonnegative. -/
theorem pathLMatrix_nonneg {n : ℕ} {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hz : ∀ i, 0 ≤ z i) (i j : Fin n) :
    0 ≤ pathLMatrix n d z i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [pathLMatrix_apply_self]
  · by_cases h1 : i.1 + 1 = j.1
    · let k : Fin (n - 1) := ⟨i.1, by omega⟩
      rw [(congrArg₂ (pathLMatrix n d z) (Fin.ext rfl : i = ⟨k.1, by omega⟩)
          (Fin.ext (by dsimp [k]; omega) : j = ⟨k.1 + 1, by omega⟩)), pathLMatrix_apply_succ]
      exact mul_nonneg (hd k) (hz k)
    · by_cases h2 : j.1 + 1 = i.1
      · let k : Fin (n - 1) := ⟨j.1, by omega⟩
        rw [(congrArg₂ (pathLMatrix n d z) (Fin.ext (by dsimp [k]; omega) : i = ⟨k.1 + 1, by omega⟩)
            (Fin.ext rfl : j = ⟨k.1, by omega⟩)), pathLMatrix_apply_pred]
        exact mul_nonneg (hd k) (hz k)
      · rw [pathLMatrix_eq_zero_of_dist_gt_one d z hij h1 h2]

/-- For `2 ≤ n` and entrywise positive `d` and `z`, the matrix `pathLMatrix n d z` is
irreducible. -/
theorem isIrreducible_pathLMatrix {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i) : (pathLMatrix n d z).IsIrreducible := by
  refine ⟨pathLMatrix_nonneg (fun i ↦ (hd i).le) (fun i ↦ (hz i).le), ?_⟩
  let : Quiver (Fin n) := (pathLMatrix n d z).toQuiver
  have stepUp : ∀ {k : ℕ} (hk : k + 1 < n), (⟨k, by omega⟩ : Fin n) ⟶ ⟨k + 1, hk⟩ :=
    fun {k} hk ↦ PLift.up <| by
      change 0 < pathLMatrix n d z ⟨(⟨k, by omega⟩ : Fin (n - 1)).1, by omega⟩
        ⟨(⟨k, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩
      rw [pathLMatrix_apply_succ]; exact mul_pos (hd _) (hz _)
  have stepDown : ∀ {k : ℕ} (hk : k + 1 < n), (⟨k + 1, hk⟩ : Fin n) ⟶ ⟨k, by omega⟩ :=
    fun {k} hk ↦ PLift.up <| by
      change 0 < pathLMatrix n d z ⟨(⟨k, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩
        ⟨(⟨k, by omega⟩ : Fin (n - 1)).1, by omega⟩
      rw [pathLMatrix_apply_pred]; exact mul_pos (hd _) (hz _)
  let rec pathFromZero : ∀ (k : ℕ) (hk : k < n),
      Quiver.Path (⟨0, by omega⟩ : Fin n) ⟨k, hk⟩
    | 0, _ => Quiver.Path.nil
    | k + 1, hk => (pathFromZero k (by omega)).cons (stepUp hk)
  let rec pathToZero : ∀ (k : ℕ) (hk : k < n),
      Quiver.Path ⟨k, hk⟩ (⟨0, by omega⟩ : Fin n)
    | 0, _ => Quiver.Path.nil
    | k + 1, hk => (stepDown hk).toPath.comp (pathToZero k (by omega))
  have hsc : Quiver.IsStronglyConnected (Fin n) := fun i j ↦
    ⟨(pathToZero i.1 i.2).comp (pathFromZero j.1 j.2)⟩
  exact hsc.isSStronglyConnected_of_hom (stepUp (k := 0) (by omega))

/-- For `2 ≤ n` and entrywise positive `d`, the path Dirac matrix `pathDiracMatrix n d` is
irreducible. -/
theorem isIrreducible_pathDiracMatrix {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) : (pathDiracMatrix n d).IsIrreducible := by
  rw [← pathLMatrix_one]
  exact isIrreducible_pathLMatrix hn hd (fun _ ↦ zero_lt_one)

end Irreducibility

/-! ### 2. Parity-Shuffle Eigenvectors and Unique Singular Pairs -/

section SingularPairs

private lemma fromBlocks_offDiag_mulVec_sumElim {X Y : Type*} [Fintype X] [Fintype Y]
    (B : Matrix X Y ℝ) (x : X → ℝ) (y : Y → ℝ) :
    fromBlocks (0 : Matrix X X ℝ) B Bᵀ (0 : Matrix Y Y ℝ) *ᵥ Sum.elim x y =
      Sum.elim (B *ᵥ y) (Bᵀ *ᵥ x) := by
  ext a; rcases a with r | c <;> simp [mulVec, dotProduct, Fintype.sum_sum_type]

private lemma reindex_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A : Matrix α α ℝ) (u : β → ℝ) :
    Matrix.reindex e e A *ᵥ u = (A *ᵥ (u ∘ e)) ∘ e.symm := by
  ext b
  simp only [mulVec, dotProduct, Matrix.reindex_apply, submatrix_apply, Function.comp_apply]
  simpa only [Equiv.apply_symm_apply] using
    Equiv.sum_comp e.symm (fun a ↦ A (e.symm b) a * u (e a))

private lemma pathLMatrix_mulVec_parityShuffle {n : ℕ} (d z : Fin (n - 1) → ℝ)
    (x : Fin ((n + 1) / 2) → ℝ) (y : Fin (n / 2) → ℝ) :
    pathLMatrix n d z *ᵥ (Sum.elim x y ∘ parityShuffleEquiv n) =
      Sum.elim (pathTMatrix n d z *ᵥ y) ((pathTMatrix n d z)ᵀ *ᵥ x) ∘
        parityShuffleEquiv n := by
  have h1 := reindex_mulVec (parityShuffleEquiv n) (pathLMatrix n d z) (Sum.elim x y)
  rw [pathLMatrix_reindex_parityShuffleEquiv, fromBlocks_offDiag_mulVec_sumElim] at h1
  ext i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    (congrFun h1 (parityShuffleEquiv n i)).symm

/-- Parity-shuffle eigenvector correspondence: `Sum.elim x y ∘ parityShuffleEquiv n` is an
`r`-eigenvector of `pathLMatrix n d z` if and only if `T *ᵥ y = r • x` and `Tᵀ *ᵥ x = r • y`. -/
theorem pathLMatrix_mulVec_parityShuffle_iff {n : ℕ} (d z : Fin (n - 1) → ℝ) (r : ℝ)
    (x : Fin ((n + 1) / 2) → ℝ) (y : Fin (n / 2) → ℝ) :
    pathLMatrix n d z *ᵥ (Sum.elim x y ∘ parityShuffleEquiv n) =
        r • (Sum.elim x y ∘ parityShuffleEquiv n) ↔
      pathTMatrix n d z *ᵥ y = r • x ∧ (pathTMatrix n d z)ᵀ *ᵥ x = r • y := by
  rw [pathLMatrix_mulVec_parityShuffle]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · ext k; simpa using congrFun h ((parityShuffleEquiv n).symm (Sum.inl k))
  · ext k; simpa using congrFun h ((parityShuffleEquiv n).symm (Sum.inr k))
  · ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rcases parityShuffleEquiv n i with k | k
    · simp [h1]
    · simp [h2]

/-- **Norm-one criterion for a positive singular pair**: if `2 ≤ n`, `d` and `z` are positive, and
positive vectors `x`, `y` satisfy `pathTMatrix n d z *ᵥ y = x` and `(pathTMatrix n d z)ᵀ *ᵥ x = y`,
then `‖pathTMatrix n d z‖ = 1`. -/
theorem l2_opNorm_pathTMatrix_eq_one_of_pos_singular_pair {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    {x : Fin ((n + 1) / 2) → ℝ} {y : Fin (n / 2) → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hTy : pathTMatrix n d z *ᵥ y = x) (hTtx : (pathTMatrix n d z)ᵀ *ᵥ x = y) :
    ‖pathTMatrix n d z‖ = 1 := by
  let v : Fin n → ℝ := Sum.elim x y ∘ parityShuffleEquiv n
  have hv_pos : ∀ i, 0 < v i := fun i ↦ by
    dsimp [v]; rcases parityShuffleEquiv n i with k | k <;> [exact hx k; exact hy k]
  have hLv : pathLMatrix n d z *ᵥ v = (1 : ℝ) • v :=
    (pathLMatrix_mulVec_parityShuffle_iff d z 1 x y).mpr
      ⟨by rw [one_smul]; exact hTy, by rw [one_smul]; exact hTtx⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsp := Matrix.spectralRadius_eq_of_mulVec_eq_smul
    (pathLMatrix_nonneg (fun i ↦ (hd i).le) (fun i ↦ (hz i).le)) hv_pos hLv
  have hrad : (pathLMatrix n d z).realSpectralRadius = 1 := by
    rw [realSpectralRadius_def]
    change (spectralRadius ℂ ((pathLMatrix n d z).map (↑) : Matrix (Fin n) (Fin n) ℂ)).toReal = 1
    rw [hsp, ENNReal.toReal_ofReal zero_le_one]
  rw [← realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix, hrad]

private lemma mulVec_eq_of_l2_opNorm_eq_one {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (hB : ‖B‖ = 1) {u : Fin p → ℝ} {v : Fin q → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ (B *ᵥ v) = 1) :
    B *ᵥ v = u := by
  have hBv_sq : (B *ᵥ v) ⬝ᵥ (B *ᵥ v) ≤ 1 := by
    have hop := B.l2_opNorm_mulVec (WithLp.toLp 2 v)
    have hv_norm : ‖WithLp.toLp 2 v‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, one_pow]; simpa only [dotProduct, sq] using hv
    rw [hB, hv_norm, mul_one] at hop
    have hnorm_eq : ‖(EuclideanSpace.equiv (Fin p) ℝ).symm (B *ᵥ v)‖ ^ 2 =
        (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      change ‖WithLp.toLp 2 (B *ᵥ v)‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    linarith [hnorm_eq, pow_le_pow_left₀ (norm_nonneg _) hop 2]
  have hdiff_zero : ∑ i : Fin p, (u i - (B *ᵥ v) i) ^ 2 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hexp : ∑ i : Fin p, (u i - (B *ᵥ v) i) ^ 2 =
        u ⬝ᵥ u - 2 * (u ⬝ᵥ (B *ᵥ v)) + (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := by
      simp only [dotProduct, sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← sq]
    linarith [hexp, hu, huv, hBv_sq]
  ext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (u j - (B *ᵥ v) j))).mp
    hdiff_zero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hi)).symm

private lemma mulVec_eq_of_dotProduct_eq_one {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ)
    (hB : ‖B‖ = 1) {u : Fin p → ℝ} {v : Fin q → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ (B *ᵥ v) = 1) :
    B *ᵥ v = u ∧ Bᵀ *ᵥ u = v := by
  refine ⟨mulVec_eq_of_l2_opNorm_eq_one B hB hu hv huv, ?_⟩
  have hBt : ‖Bᵀ‖ = 1 := by
    have hconj : Bᴴ = Bᵀ := by ext i j; simp [conjTranspose_apply]
    simpa [hconj, hB] using Matrix.l2_opNorm_conjTranspose B
  have hvu : v ⬝ᵥ (Bᵀ *ᵥ u) = 1 := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]; exact huv
  exact mulVec_eq_of_l2_opNorm_eq_one Bᵀ hBt hv hu hvu

/-- **Existence and uniqueness of the positive unit singular pair**: for `2 ≤ n`, positive `d`
and `z`, and `‖pathTMatrix n d z‖ = 1`, there exists a pair `(x, y)` of positive unit vectors
satisfying `T *ᵥ y = x` and `Tᵀ *ᵥ x = y`, and any unit pair `(u, v)` attaining
`u ⬝ᵥ (T *ᵥ v) = 1` equals `(x, y)` or `(-x, -y)`. -/
theorem exists_unique_pos_unit_singular_pair_of_pos {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    (hnorm : ‖pathTMatrix n d z‖ = 1) :
    ∃ x : Fin ((n + 1) / 2) → ℝ, ∃ y : Fin (n / 2) → ℝ,
      (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧ x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧
      pathTMatrix n d z *ᵥ y = x ∧ (pathTMatrix n d z)ᵀ *ᵥ x = y ∧
      ∀ (u : Fin ((n + 1) / 2) → ℝ) (v : Fin (n / 2) → ℝ),
        u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 → u ⬝ᵥ (pathTMatrix n d z *ᵥ v) = 1 →
        (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) := by
  have hirr : (pathLMatrix n d z).IsIrreducible := isIrreducible_pathLMatrix hn hd hz
  obtain ⟨r, hr_pos, v₀, hv₀_pos, hLv₀⟩ := hirr.exists_mulVec_eq_smul
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsp := Matrix.spectralRadius_eq_of_mulVec_eq_smul hirr.nonneg hv₀_pos hLv₀
  have hr_eq : r = 1 := by
    have hrad : (pathLMatrix n d z).realSpectralRadius = r := by
      rw [realSpectralRadius_def]
      change (spectralRadius ℂ ((pathLMatrix n d z).map (↑) : Matrix (Fin n) (Fin n) ℂ)).toReal =
        r
      rw [hsp, ENNReal.toReal_ofReal hr_pos.le]
    rw [realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix, hnorm] at hrad
    exact hrad.symm
  subst hr_eq
  let x₀ : Fin ((n + 1) / 2) → ℝ := fun k ↦ v₀ ((parityShuffleEquiv n).symm (Sum.inl k))
  let y₀ : Fin (n / 2) → ℝ := fun k ↦ v₀ ((parityShuffleEquiv n).symm (Sum.inr k))
  have hv₀_eq : Sum.elim x₀ y₀ ∘ parityShuffleEquiv n = v₀ := by
    ext i
    rw [Function.comp_apply]
    rcases h : parityShuffleEquiv n i with k | k
    · change v₀ ((parityShuffleEquiv n).symm (Sum.inl k)) = v₀ i
      rw [← h, Equiv.symm_apply_apply]
    · change v₀ ((parityShuffleEquiv n).symm (Sum.inr k)) = v₀ i
      rw [← h, Equiv.symm_apply_apply]
  have hxy₀ := (pathLMatrix_mulVec_parityShuffle_iff d z 1 x₀ y₀).mp (by rw [hv₀_eq]; exact hLv₀)
  rw [one_smul, one_smul] at hxy₀
  have hnorm_eq : x₀ ⬝ᵥ x₀ = y₀ ⬝ᵥ y₀ := calc
    x₀ ⬝ᵥ x₀ = x₀ ⬝ᵥ (pathTMatrix n d z *ᵥ y₀) := by rw [hxy₀.1]
    _ = (x₀ ᵥ* pathTMatrix n d z) ⬝ᵥ y₀ := dotProduct_mulVec _ _ _
    _ = ((pathTMatrix n d z)ᵀ *ᵥ x₀) ⬝ᵥ y₀ := by rw [mulVec_transpose]
    _ = y₀ ⬝ᵥ y₀ := by rw [hxy₀.2]
  have hx₀_sq_pos : 0 < x₀ ⬝ᵥ x₀ := by
    let k₀ : Fin ((n + 1) / 2) := ⟨0, by omega⟩
    exact (mul_pos (hv₀_pos _) (hv₀_pos _)).trans_le
      (Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x₀ k)) (Finset.mem_univ k₀))
  let s : ℝ := Real.sqrt (x₀ ⬝ᵥ x₀)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx₀_sq_pos
  have hs_sq : s ^ 2 = x₀ ⬝ᵥ x₀ := Real.sq_sqrt hx₀_sq_pos.le
  let x : Fin ((n + 1) / 2) → ℝ := s⁻¹ • x₀
  let y : Fin (n / 2) → ℝ := s⁻¹ • y₀
  have hx_pos : ∀ i, 0 < x i := fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv₀_pos _)
  have hy_pos : ∀ i, 0 < y i := fun i ↦ mul_pos (inv_pos.mpr hs_pos) (hv₀_pos _)
  have hx_unit : x ⬝ᵥ x = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hs_sq]
    field_simp [hs_pos.ne']
  have hy_unit : y ⬝ᵥ y = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hnorm_eq, ← hs_sq]
    field_simp [hs_pos.ne']
  have hTy : pathTMatrix n d z *ᵥ y = x := by rw [mulVec_smul, hxy₀.1]
  have hTtx : (pathTMatrix n d z)ᵀ *ᵥ x = y := by rw [mulVec_smul, hxy₀.2]
  refine ⟨x, y, hx_pos, hy_pos, hx_unit, hy_unit, hTy, hTtx, ?_⟩
  intro u v hu hv huv
  obtain ⟨hTv, hTtu⟩ := mulVec_eq_of_dotProduct_eq_one (pathTMatrix n d z) hnorm hu hv huv
  let w : Fin n → ℝ := Sum.elim u v ∘ parityShuffleEquiv n
  let w₀ : Fin n → ℝ := Sum.elim x y ∘ parityShuffleEquiv n
  have hw₀_pos : ∀ i, 0 < w₀ i := fun i ↦ by
    dsimp [w₀]; rcases parityShuffleEquiv n i with k | k <;> [exact hx_pos k; exact hy_pos k]
  have hLw₀ : pathLMatrix n d z *ᵥ w₀ = (1 : ℝ) • w₀ :=
    (pathLMatrix_mulVec_parityShuffle_iff d z 1 x y).mpr
      ⟨by rw [one_smul]; exact hTy, by rw [one_smul]; exact hTtx⟩
  have hLw : pathLMatrix n d z *ᵥ w = (1 : ℝ) • w :=
    (pathLMatrix_mulVec_parityShuffle_iff d z 1 u v).mpr
      ⟨by rw [one_smul]; exact hTv, by rw [one_smul]; exact hTtu⟩
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_of_mulVec_eq_smul hw₀_pos hLw₀ hLw
  have hux : u = c • x := by
    ext k; simpa [w, w₀] using congrFun hc ((parityShuffleEquiv n).symm (Sum.inl k))
  have hvy : v = c • y := by
    ext k; simpa [w, w₀] using congrFun hc ((parityShuffleEquiv n).symm (Sum.inr k))
  have hc_sq : c ^ 2 = 1 := by
    have h1 : (c • x) ⬝ᵥ (c • x) = 1 := hux ▸ hu
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx_unit, mul_one, ← sq] at h1
    exact h1
  rcases sq_eq_one_iff.mp hc_sq with rfl | rfl <;> simp [hux, hvy]

end SingularPairs

/-! ### 3. Birkhoff--James Optimality and Proposition `\ref{P:irred}` -/

section BirkhoffOptimality

private lemma pathTMatrix_sub {n : ℕ} (d z₁ z₂ : Fin (n - 1) → ℝ) :
    pathTMatrix n d (z₁ - z₂) = pathTMatrix n d z₁ - pathTMatrix n d z₂ := by
  rw [sub_eq_add_neg, pathTMatrix_add, show -z₂ = (-1 : ℝ) • z₂ from (neg_one_smul ℝ z₂).symm,
    pathTMatrix_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma eq_inv_norm_smul_of_smul {m : ℕ} {x v : Fin m → ℝ} {c : ℝ}
    (hc : 0 < c) (hxv : x = c • v) (hx : x ⬝ᵥ x = 1) (hv_pos : 0 < ‖WithLp.toLp 2 v‖) :
    x = (‖WithLp.toLp 2 v‖)⁻¹ • v := by
  have hv_sq : v ⬝ᵥ v = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  have hmul_sq : (c * ‖WithLp.toLp 2 v‖) ^ 2 = 1 := by
    have h1 : (c • v) ⬝ᵥ (c • v) = 1 := hxv ▸ hx
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hv_sq] at h1
    linarith [h1]
  have hprod : c * ‖WithLp.toLp 2 v‖ = 1 :=
    (sq_eq_one_iff.mp hmul_sq).resolve_right (by linarith [mul_pos hc hv_pos])
  rw [hxv, eq_inv_of_mul_eq_one_left hprod]

private lemma dotProduct_pathRMatrix_mulVec_of_eq {n : ℕ} {d : Fin (n - 1) → ℝ}
    {u : Fin ((n + 1) / 2) → ℝ} {v : Fin (n / 2) → ℝ} {j : Fin (n - 1)}
    {r : Fin ((n + 1) / 2)} {c : Fin (n / 2)}
    (hr : r.1 = (j.1 + 1) / 2) (hc : c.1 = j.1 / 2) :
    u ⬝ᵥ (pathRMatrix n d j *ᵥ v) = d j * u r * v c := by
  rw [dotProduct_pathRMatrix_mulVec]
  exact congrArg₂ (· * ·) (congrArg _ (congrArg u (Fin.ext hr.symm)))
    (congrArg v (Fin.ext hc.symm))

private lemma isBirkhoffOrthogonal_pathTMatrix_sub_pathRMatrix_of_pos_maximizer
    {n : ℕ} {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i)
    {j : ℕ} (hj : j + 1 < n - 1) :
    NormedSpace.IsBirkhoffOrthogonal ℝ (pathTMatrix n d z)
      (pathRMatrix n d ⟨j, by omega⟩ - pathRMatrix n d ⟨j + 1, hj⟩) := by
  let j₀ : Fin (n - 1) := ⟨j, by omega⟩
  let j₁ : Fin (n - 1) := ⟨j + 1, hj⟩
  have hj_ne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  rw [NormedSpace.isBirkhoffOrthogonal_iff_eventually_norm_le]
  refine ⟨min (z j₀) (z j₁), lt_min (hz j₀) (hz j₁), fun t ht ↦ ?_⟩
  rw [Real.norm_eq_abs] at ht
  let z' : Fin (n - 1) → ℝ := z + t • (Pi.single j₀ (1 : ℝ) - Pi.single j₁ (1 : ℝ))
  have hz'_j₀ : z' j₀ = z j₀ + t := by simp [z', hj_ne]
  have hz'_j₁ : z' j₁ = z j₁ - t := by simp [z', hj_ne.symm, sub_eq_add_neg]
  have hz'_pos_j₀ : 0 < z' j₀ := by linarith [(abs_lt.mp ht).1, min_le_left (z j₀) (z j₁)]
  have hz'_pos_j₁ : 0 < z' j₁ := by linarith [(abs_lt.mp ht).2, min_le_right (z j₀) (z j₁)]
  have hz'_nonneg : ∀ i, 0 ≤ z' i := fun i ↦ by
    by_cases hi0 : i = j₀; · exact hi0 ▸ hz'_pos_j₀.le
    by_cases hi1 : i = j₁; · exact hi1 ▸ hz'_pos_j₁.le
    simp [z', hi0, hi1, (hz i).le]
  have hT_eq : pathTMatrix n d z' =
      pathTMatrix n d z + t • (pathRMatrix n d j₀ - pathRMatrix n d j₁) := by
    rw [pathTMatrix_add, pathTMatrix_smul, pathTMatrix_sub, pathTMatrix_single, pathTMatrix_single]
  have hsum_z' : ∑ i : Fin (n - 1), z' i = ∑ i : Fin (n - 1), z i := by
    simp only [z', Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero]
  let δ : ℝ := ‖pathTMatrix n d z'‖
  have hδ_pos : 0 < δ := (mul_pos (hd j₀) hz'_pos_j₀).trans_le
    ((le_abs_self _).trans (abs_mul_le_l2_opNorm_pathTMatrix d z' j₀))
  rw [← hT_eq, hnorm]
  by_contra! hδ_lt
  let w : Fin (n - 1) → ℝ := δ⁻¹ • z'
  have hw_norm : ‖pathTMatrix n d w‖ = 1 := by
    rw [pathTMatrix_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
    exact inv_mul_cancel₀ hδ_pos.ne'
  have hle := hmax w (fun i ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) (hz'_nonneg i)) hw_norm
  have hw_sum : ∑ i : Fin (n - 1), w i = δ⁻¹ * ∑ i : Fin (n - 1), z i := by
    simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum_z']
  let i₀ : Fin (n - 1) := ⟨0, by omega⟩
  have hz_sum_pos : 0 < ∑ i : Fin (n - 1), z i :=
    (hz i₀).trans_le (Finset.single_le_sum (fun i _ ↦ (hz i).le) (Finset.mem_univ i₀))
  linarith [lt_mul_of_one_lt_left hz_sum_pos ((one_lt_inv₀ hδ_pos).mpr hδ_lt)]

private lemma singular_pair_eq_pathUnit_of_pos_maximizer {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d ∧
      (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d := by
  obtain ⟨x, y, hx_pos, hy_pos, hx_unit, hy_unit, hTy, hTtx, huniq⟩ :=
    exists_unique_pos_unit_singular_pair_of_pos hn hd hz hnorm
  have hAne : pathTMatrix n d z ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hR_eq : ∀ {j : ℕ} (hj : j + 1 < n - 1),
      x ⬝ᵥ (pathRMatrix n d ⟨j, by omega⟩ *ᵥ y) =
        x ⬝ᵥ (pathRMatrix n d ⟨j + 1, hj⟩ *ᵥ y) := by
    intro j hj
    have hBJ := isBirkhoffOrthogonal_pathTMatrix_sub_pathRMatrix_of_pos_maximizer
      hd hz hnorm hmax hj
    rw [Matrix.isBirkhoffOrthogonal_real_iff_exists_unit_dotProduct_eq_l2_opNorm hAne] at hBJ
    obtain ⟨u, v, hu, hv, huTv, huBv⟩ := hBJ
    rw [hnorm] at huTv
    rw [← sub_eq_zero, ← dotProduct_sub, ← sub_mulVec]
    rcases huniq u v hu hv huTv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huBv
    · simpa [neg_dotProduct, mulVec_neg, dotProduct_neg] using huBv
  have hx_rec : ∀ (k : ℕ) (hk : k < (n + 1) / 2),
      x ⟨k, hk⟩ = x ⟨0, by omega⟩ * pathMu n d ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rw [pathMu_zero (by omega), mul_one]
    | succ k ih =>
      intro hk
      have hj : 2 * k + 1 < n - 1 := by omega
      have hR := hR_eq hj
      rw [dotProduct_pathRMatrix_mulVec_of_eq (r := ⟨k, by omega⟩) (c := ⟨k, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        dotProduct_pathRMatrix_mulVec_of_eq (r := ⟨k + 1, hk⟩) (c := ⟨k, by omega⟩)
          (by dsimp; omega) (by dsimp; omega)] at hR
      have hstep : x ⟨k + 1, hk⟩ =
          x ⟨k, by omega⟩ * (d ⟨2 * k, by omega⟩ / d ⟨2 * k + 1, hj⟩) := by
        rw [← mul_div_assoc, eq_div_iff (hd _).ne']
        linarith [mul_right_cancel₀ (hy_pos ⟨k, by omega⟩).ne' hR]
      rw [hstep, ih (by omega), pathMu_succ d hk, mul_assoc]
  have hy_rec : ∀ (k : ℕ) (hk : k < n / 2),
      y ⟨k, hk⟩ = y ⟨0, by omega⟩ * pathNu n d ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; rw [pathNu_zero hn, mul_one]
    | succ k ih =>
      intro hk
      have hj : (2 * k + 1) + 1 < n - 1 := by omega
      have hR := hR_eq hj
      rw [dotProduct_pathRMatrix_mulVec_of_eq (r := ⟨k + 1, by omega⟩) (c := ⟨k, by omega⟩)
          (by dsimp; omega) (by dsimp; omega),
        dotProduct_pathRMatrix_mulVec_of_eq (r := ⟨k + 1, by omega⟩) (c := ⟨k + 1, hk⟩)
          (by dsimp; omega) (by dsimp; omega)] at hR
      have hcancel : d ⟨2 * k + 1, by omega⟩ * y ⟨k, by omega⟩ =
          d ⟨2 * k + 2, by omega⟩ * y ⟨k + 1, hk⟩ :=
        mul_right_cancel₀ (hx_pos ⟨k + 1, by omega⟩).ne' (by linear_combination hR)
      have hstep : y ⟨k + 1, hk⟩ =
          y ⟨k, by omega⟩ * (d ⟨2 * k + 1, by omega⟩ / d ⟨2 * k + 2, by omega⟩) := by
        rw [← mul_div_assoc, eq_div_iff (hd _).ne']
        linarith [hcancel]
      rw [hstep, ih (by omega), pathNu_succ d hk, mul_assoc]
  have hx_eq : x = pathUnitX n d := by
    rw [pathUnitX_def]
    exact eq_inv_norm_smul_of_smul (hx_pos ⟨0, by omega⟩) (funext fun k ↦ hx_rec k.1 k.2)
      hx_unit (pathMu_norm_pos (by omega) d)
  have hy_eq : y = pathUnitY n d := by
    rw [pathUnitY_def]
    exact eq_inv_norm_smul_of_smul (hy_pos ⟨0, by omega⟩) (funext fun k ↦ hy_rec k.1 k.2)
      hy_unit (pathNu_norm_pos hn d)
  rw [← hx_eq, ← hy_eq]
  exact ⟨hTy, hTtx⟩

/-- At a positive maximizer `z` of `∑ i, w i` subject to `‖pathTMatrix n d w‖ = 1`, the right
normalized weight vector `pathUnitY n d` is mapped by `pathTMatrix n d z` to `pathUnitX n d`. -/
theorem pathTMatrix_mulVec_pathUnitY_of_pos_maximizer {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d :=
  (singular_pair_eq_pathUnit_of_pos_maximizer hn hd hz hnorm hmax).1

/-- At a positive maximizer `z` of `∑ i, w i` subject to `‖pathTMatrix n d w‖ = 1`, the left
normalized weight vector `pathUnitX n d` is mapped by `(pathTMatrix n d z)ᵀ` to `pathUnitY n d`. -/
theorem pathTMatrix_transpose_mulVec_pathUnitX_of_pos_maximizer {n : ℕ} (hn : 2 ≤ n)
    {d z : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i)
    (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    (pathTMatrix n d z)ᵀ *ᵥ pathUnitX n d = pathUnitY n d :=
  (singular_pair_eq_pathUnit_of_pos_maximizer hn hd hz hnorm hmax).2

/-- Whenever `pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d` for `2 ≤ n` and nonzero `d`,
the sum of entries of `z` equals `‖pathMu n d‖ * ‖pathNu n d‖ / d 0`. -/
theorem sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec {n : ℕ} (hn : 2 ≤ n)
    {d : Fin (n - 1) → ℝ} (hd : ∀ i, d i ≠ 0) (z : Fin (n - 1) → ℝ)
    (hTy : pathTMatrix n d z *ᵥ pathUnitY n d = pathUnitX n d) :
    ∑ i : Fin (n - 1), z i =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ := by
  have h1 : pathUnitX n d ⬝ᵥ (pathTMatrix n d z *ᵥ pathUnitY n d) = 1 := by
    rw [hTy, pathUnitX_dotProduct_self (by omega) d]
  rw [pathUnitX_dotProduct_pathTMatrix_mulVec_pathUnitY hn hd z] at h1
  have hmu : ‖WithLp.toLp 2 (pathMu n d)‖ ≠ 0 := (pathMu_norm_pos (by omega) d).ne'
  have hnu : ‖WithLp.toLp 2 (pathNu n d)‖ ≠ 0 := (pathNu_norm_pos hn d).ne'
  rw [div_eq_iff (mul_ne_zero hmu hnu), one_mul] at h1
  exact (eq_div_iff (hd ⟨0, by omega⟩)).mpr (by linear_combination h1)

/-- **Maximum value in the irreducible case** (Proposition `\ref{P:irred}`): when the maximum of
`∑ i, w i` subject to `0 ≤ w` and `‖pathTMatrix n d w‖ = 1` is attained at a strictly positive
vector `z`, its value equals `‖μ(d)‖ * ‖ν(d)‖ / d 0`. -/
theorem prop_irred {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i) (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    ∑ i : Fin (n - 1), z i =
      ‖WithLp.toLp 2 (pathMu n d)‖ * ‖WithLp.toLp 2 (pathNu n d)‖ / d ⟨0, by omega⟩ :=
  sum_eq_norm_pathMu_mul_norm_pathNu_div_of_mulVec hn (fun i ↦ (hd i).ne') z
    (pathTMatrix_mulVec_pathUnitY_of_pos_maximizer hn hd hz hnorm hmax)

/-- **Explicit square-root form of Proposition `\ref{P:irred}`**: under the
hypotheses of `prop_irred`,
`∑ i, z i = (1 / d 0) * √(∑ k, (pathMu n d k)^2) * √(∑ k, (pathNu n d k)^2)`. -/
theorem prop_irred_sqrt {n : ℕ} (hn : 2 ≤ n) {d z : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 < z i) (hnorm : ‖pathTMatrix n d z‖ = 1)
    (hmax : ∀ w : Fin (n - 1) → ℝ, (∀ i, 0 ≤ w i) → ‖pathTMatrix n d w‖ = 1 →
      ∑ i, w i ≤ ∑ i, z i) :
    ∑ i : Fin (n - 1), z i =
      (1 / d ⟨0, by omega⟩) * Real.sqrt (∑ k : Fin ((n + 1) / 2), (pathMu n d k) ^ 2) *
        Real.sqrt (∑ k : Fin (n / 2), (pathNu n d k) ^ 2) := by
  rw [prop_irred hn hd hz hnorm hmax]
  have hnorm_sq : ∀ {m : ℕ} (v : Fin m → ℝ),
      ‖WithLp.toLp 2 v‖ = Real.sqrt (∑ k : Fin m, (v k) ^ 2) := fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_sq (pathMu n d), hnorm_sq (pathNu n d)]; ring

end BirkhoffOptimality

end Papers.arxiv_2409_04146
