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

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2409_04146.GraphDistance
public import Papers.arxiv_2409_04146.PathWeights

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Equivalent Characterizations on Paths, Subpath Invariance, and Schur Perturbation

Formalizes Lemma `\ref{L:equiv}`, induced-subpath invariance, and the isolated-vertex perturbation
step from Clare--Li--Poon--Swartz (`arXiv:2409.04146v1`, Section 3).
-/

public section

open Matrix
open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2409_04146

/-! ### 1. Submatrix Bounds and Unitary, Sign-Flip, and Reversal Congruences -/

section Congruences

private lemma pathLMatrix_apply_of_succ {n : ℕ} (d z : Fin (n - 1) → ℝ) {r c : Fin n}
    (h : r.1 + 1 = c.1) : pathLMatrix n d z r c = d ⟨r.1, by omega⟩ * z ⟨r.1, by omega⟩ :=
  (congrArg₂ (pathLMatrix n d z) rfl (Fin.ext h.symm)).trans
    (pathLMatrix_apply_succ d z ⟨r.1, by omega⟩)

private lemma pathLMatrix_apply_of_pred {n : ℕ} (d z : Fin (n - 1) → ℝ) {r c : Fin n}
    (h : c.1 + 1 = r.1) : pathLMatrix n d z r c = d ⟨c.1, by omega⟩ * z ⟨c.1, by omega⟩ :=
  (congrArg₂ (pathLMatrix n d z) (Fin.ext h.symm) rfl).trans
    (pathLMatrix_apply_pred d z ⟨c.1, by omega⟩)

private lemma pathDiracMatrix_apply_of_succ {n : ℕ} (d : Fin (n - 1) → ℝ) {r c : Fin n}
    (h : r.1 + 1 = c.1) : pathDiracMatrix n d r c = d ⟨r.1, by omega⟩ :=
  (congrArg₂ (pathDiracMatrix n d) rfl (Fin.ext h.symm)).trans
    (pathDiracMatrix_apply_succ d ⟨r.1, by omega⟩)

private lemma pathDiracMatrix_apply_of_pred {n : ℕ} (d : Fin (n - 1) → ℝ) {r c : Fin n}
    (h : c.1 + 1 = r.1) : pathDiracMatrix n d r c = d ⟨c.1, by omega⟩ :=
  (congrArg₂ (pathDiracMatrix n d) (Fin.ext h.symm) rfl).trans
    (pathDiracMatrix_apply_pred d ⟨c.1, by omega⟩)

private lemma diagonal_mem_unitary {R : Type*} [CommRing R] [StarRing R] {n : ℕ} {q : Fin n → R}
    (hq : ∀ k, star (q k) * q k = 1) : Matrix.diagonal q ∈ unitary (Matrix (Fin n) (Fin n) R) := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  constructor <;> ext r c <;> by_cases h : r = c
  · subst h; rw [Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; exact hq r
  · simp [h]
  · subst h; rw [Matrix.diagonal_mul, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_comm]
    exact hq r
  · simp [h]

private lemma l2_opNorm_submatrix_injective_le {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) (M : Matrix (Fin n) (Fin n) ℝ) : ‖M.submatrix f f‖ ≤ ‖M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Function.extend f x.ofLp (0 : Fin n → ℝ))
  have hyf : ∀ r : Fin m, y (f r) = x r := fun r ↦ hf.extend_apply x.ofLp (0 : Fin n → ℝ) r
  have hy0 : ∀ k : Fin n, k ∉ Finset.univ.image f → y k = 0 := fun k hk ↦
    Function.extend_apply' x.ofLp (0 : Fin n → ℝ) k (by simpa using hk)
  have hy_norm : ‖y‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun k _ hk ↦ by simp [hy0 k hk]), Finset.sum_image fun _ _ _ _ h ↦ hf h]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [hyf r]
  have hmul : ∀ r : Fin m, ((M.submatrix f f).toEuclideanLin x) r = (M.toEuclideanLin y) (f r) := by
    intro r; change ((M.submatrix f f) *ᵥ x.ofLp) r = (M *ᵥ y.ofLp) (f r)
    simp only [mulVec, dotProduct, Matrix.submatrix_apply]; symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun k _ hk ↦ by simp [hy0 k hk]), Finset.sum_image fun _ _ _ _ h ↦ hf h]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hyf c]
  have hle : ‖(M.submatrix f f).toEuclideanLin x‖ ≤ ‖M.toEuclideanLin y‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        show ∑ r : Fin m, (((M.submatrix f f).toEuclideanLin x) r) ^ 2 =
          ∑ k ∈ Finset.univ.image f, ((M.toEuclideanLin y) k) ^ 2 by
            rw [Finset.sum_image fun _ _ _ _ h ↦ hf h]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [hmul r]]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hop : ‖M.toEuclideanLin y‖ ≤ ‖M‖ * ‖y‖ := by
    rw [Matrix.l2_opNorm_def]; exact (LinearMap.toContinuousLinearMap M.toEuclideanLin).le_opNorm y
  exact hle.trans (hop.trans_eq (by rw [hy_norm]))

/-- Complex diagonal unitary equivalence between `[diag a, D]` and `L(d, z)` on a path graph. -/
theorem l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix {n : ℕ}
    (d : Fin (n - 1) → ℝ) (a : Fin n → ℝ) :
    ‖Matrix.diagonal a * pathDiracMatrix n d - pathDiracMatrix n d * Matrix.diagonal a‖ =
      ‖pathLMatrix n d (fun j ↦ a ⟨j.1, by omega⟩ - a ⟨j.1 + 1, by omega⟩)‖ := by
  let z : Fin (n - 1) → ℝ := fun j ↦ a ⟨j.1, by omega⟩ - a ⟨j.1 + 1, by omega⟩
  let C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal a * pathDiracMatrix n d - pathDiracMatrix n d * Matrix.diagonal a
  let q : Fin n → ℂ := fun k ↦ Complex.I ^ (k.1 + 1)
  have hq : ∀ k : Fin n, star (q k) * q k = 1 := fun k ↦ by
    simp only [q, star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_mul,
      Complex.I_mul_I, neg_neg, one_pow]
  let uQ : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨Matrix.diagonal q, diagonal_mem_unitary hq⟩
  have hconj : (-Complex.I) • ((star uQ : Matrix (Fin n) (Fin n) ℂ) * C.map Complex.ofReal *
      (uQ : Matrix (Fin n) (Fin n) ℂ)) = (pathLMatrix n d z).map Complex.ofReal := by
    ext r c
    rw [show ((-Complex.I) • ((star uQ : Matrix (Fin n) (Fin n) ℂ) * C.map Complex.ofReal *
        (uQ : Matrix (Fin n) (Fin n) ℂ))) r c = (-Complex.I) * star (q r) * q c * (C r c : ℂ) by
      simp only [Matrix.smul_apply, smul_eq_mul, uQ, Matrix.star_eq_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.map_apply, Pi.star_apply]; ring, Matrix.map_apply]
    by_cases hrc : r = c
    · subst hrc; simp [C]
    · by_cases h1 : r.1 + 1 = c.1
      · have hph : (-Complex.I) * star (q r) * q c = 1 := by
          rw [show q c = q r * Complex.I by simp only [q, ← h1, pow_succ],
            show (-Complex.I) * star (q r) * (q r * Complex.I) =
              (star (q r) * q r) * ((-Complex.I) * Complex.I) by ring, hq r]; simp
        rw [hph, one_mul]; dsimp only [C]
        rw [commutator_diagonal_apply, pathDiracMatrix_apply_of_succ d h1,
          pathLMatrix_apply_of_succ d z h1,
          show a c = a ⟨r.1 + 1, by omega⟩ from congrArg a (Fin.ext h1.symm)]
        simp only [z, show (⟨r.1, r.2⟩ : Fin n) = r from rfl, Complex.ofReal_mul,
          Complex.ofReal_sub]; ring
      · by_cases h2 : c.1 + 1 = r.1
        · have hph : (-Complex.I) * star (q r) * q c = -1 := by
            have hqr : star (q r) = star (q c) * (-Complex.I) := by
              rw [show q r = q c * Complex.I by simp only [q, ← h2, pow_succ],
                star_mul, Complex.star_def, Complex.conj_I, mul_comm]
            rw [hqr, show (-Complex.I) * (star (q c) * (-Complex.I)) * q c =
              (star (q c) * q c) * (Complex.I * Complex.I) by ring, hq c]; simp
          rw [hph]; dsimp only [C]
          rw [commutator_diagonal_apply, pathDiracMatrix_apply_of_pred d h2,
            pathLMatrix_apply_of_pred d z h2,
            show a r = a ⟨c.1 + 1, by omega⟩ from congrArg a (Fin.ext h2.symm)]
          simp only [z, show (⟨c.1, c.2⟩ : Fin n) = c from rfl, Complex.ofReal_mul,
            Complex.ofReal_sub]; ring
        · dsimp only [C]
          rw [commutator_diagonal_apply, pathDiracMatrix_eq_zero_of_dist_gt_one d hrc h1 h2,
            pathLMatrix_eq_zero_of_dist_gt_one d z hrc h1 h2]; simp
  calc ‖C‖ = ‖((star uQ : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) *
          C.map Complex.ofReal * (uQ : Matrix (Fin n) (Fin n) ℂ)‖ := by
        rw [CStarRing.norm_mul_coe_unitary _ uQ, CStarRing.norm_coe_unitary_mul (star uQ),
          l2_opNorm_map_ofReal]
    _ = ‖(-Complex.I) • ((star uQ : Matrix (Fin n) (Fin n) ℂ) * C.map Complex.ofReal *
          (uQ : Matrix (Fin n) (Fin n) ℂ))‖ := by
        rw [Unitary.coe_star, norm_smul, norm_neg, Complex.norm_I, one_mul]
    _ = ‖pathLMatrix n d z‖ := by rw [hconj, l2_opNorm_map_ofReal]

private noncomputable def pathSignAux {n : ℕ} (z : Fin (n - 1) → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    if h : k < n - 1 then if 0 ≤ z ⟨k, h⟩ then pathSignAux z k else -pathSignAux z k
    else pathSignAux z k

private lemma pathSignAux_mul_self {n : ℕ} (z : Fin (n - 1) → ℝ) :
    ∀ k : ℕ, pathSignAux z k * pathSignAux z k = 1
  | 0 => by simp [pathSignAux]
  | k + 1 => by simp only [pathSignAux]; split_ifs <;> simp [pathSignAux_mul_self z k]

private lemma pathSignAux_mul_succ_mul {n : ℕ} (z : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    pathSignAux z j.1 * pathSignAux z (j.1 + 1) * z j = |z j| := by
  simp only [pathSignAux, j.2, ↓reduceDIte]; split_ifs with hpos
  · rw [pathSignAux_mul_self, one_mul, abs_of_nonneg hpos]
  · rw [mul_neg, pathSignAux_mul_self, neg_one_mul, abs_of_neg (lt_of_not_ge hpos)]

/-- Sign-flip orthogonal invariance of `‖pathLMatrix n d z‖`. -/
theorem l2_opNorm_pathLMatrix_abs {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    ‖pathLMatrix n d (fun j ↦ |z j|)‖ = ‖pathLMatrix n d z‖ := by
  let g : Fin n → ℝ := fun k ↦ pathSignAux z k.1
  let uG : unitary (Matrix (Fin n) (Fin n) ℝ) :=
    ⟨Matrix.diagonal g, diagonal_mem_unitary fun r ↦ pathSignAux_mul_self z r.1⟩
  have hconj : (uG : Matrix (Fin n) (Fin n) ℝ) * pathLMatrix n d z *
      (uG : Matrix (Fin n) (Fin n) ℝ) = pathLMatrix n d (fun j ↦ |z j|) := by
    ext r c
    rw [show ((uG : Matrix (Fin n) (Fin n) ℝ) * pathLMatrix n d z *
        (uG : Matrix (Fin n) (Fin n) ℝ)) r c = g r * pathLMatrix n d z r c * g c by
      simp [uG, Matrix.diagonal_mul, Matrix.mul_diagonal]]
    by_cases hrc : r = c
    · subst hrc; simp
    · by_cases h1 : r.1 + 1 = c.1
      · rw [pathLMatrix_apply_of_succ d z h1, pathLMatrix_apply_of_succ d _ h1]
        dsimp only [g]; rw [← h1]
        linear_combination d ⟨r.1, by omega⟩ * pathSignAux_mul_succ_mul z ⟨r.1, by omega⟩
      · by_cases h2 : c.1 + 1 = r.1
        · rw [pathLMatrix_apply_of_pred d z h2, pathLMatrix_apply_of_pred d _ h2]
          dsimp only [g]; rw [← h2]
          linear_combination d ⟨c.1, by omega⟩ * pathSignAux_mul_succ_mul z ⟨c.1, by omega⟩
        · rw [pathLMatrix_eq_zero_of_dist_gt_one d z hrc h1 h2,
            pathLMatrix_eq_zero_of_dist_gt_one d _ hrc h1 h2]; ring
  rw [← hconj, CStarRing.norm_mul_coe_unitary _ uG, CStarRing.norm_coe_unitary_mul uG]

/-- Sign-flip invariance of `‖pathTMatrix n d z‖`. -/
theorem l2_opNorm_pathTMatrix_abs {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    ‖pathTMatrix n d (fun j ↦ |z j|)‖ = ‖pathTMatrix n d z‖ := by
  rw [← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix,
    ← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix, l2_opNorm_pathLMatrix_abs]

/-- Reversing the edge order via `Fin.rev` preserves `‖pathLMatrix n d z‖`. -/
theorem l2_opNorm_pathLMatrix_rev {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    ‖pathLMatrix n (d ∘ Fin.rev) (z ∘ Fin.rev)‖ = ‖pathLMatrix n d z‖ := by
  have hsub : (pathLMatrix n d z).submatrix Fin.rev Fin.rev =
      pathLMatrix n (d ∘ Fin.rev) (z ∘ Fin.rev) := by
    ext r c; rw [Matrix.submatrix_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · by_cases h1 : r.1 + 1 = c.1
      · have hp : c.rev.1 + 1 = r.rev.1 := by simp [Fin.val_rev]; omega
        rw [pathLMatrix_apply_of_pred d z hp,
          pathLMatrix_apply_of_succ (d ∘ Fin.rev) (z ∘ Fin.rev) h1,
          show (⟨c.rev.1, by omega⟩ : Fin (n - 1)) = (⟨r.1, by omega⟩ : Fin (n - 1)).rev from
            Fin.ext (by simp [Fin.val_rev]; omega)]; rfl
      · by_cases h2 : c.1 + 1 = r.1
        · have hs : r.rev.1 + 1 = c.rev.1 := by simp [Fin.val_rev]; omega
          rw [pathLMatrix_apply_of_succ d z hs,
            pathLMatrix_apply_of_pred (d ∘ Fin.rev) (z ∘ Fin.rev) h2,
            show (⟨r.rev.1, by omega⟩ : Fin (n - 1)) = (⟨c.1, by omega⟩ : Fin (n - 1)).rev from
              Fin.ext (by simp [Fin.val_rev]; omega)]; rfl
        · rw [pathLMatrix_eq_zero_of_dist_gt_one d z (fun h ↦ hrc (Fin.rev_injective h))
              (by simp [Fin.val_rev]; omega) (by simp [Fin.val_rev]; omega),
            pathLMatrix_eq_zero_of_dist_gt_one _ _ hrc h1 h2]
  refine le_antisymm (hsub ▸ l2_opNorm_submatrix_injective_le Fin.rev_injective _) ?_
  have h2 := l2_opNorm_submatrix_injective_le Fin.rev_injective
    ((pathLMatrix n d z).submatrix Fin.rev Fin.rev)
  rwa [Matrix.submatrix_submatrix, show (Fin.rev ∘ Fin.rev : Fin n → Fin n) = id from
    funext Fin.rev_rev, Matrix.submatrix_id_id, hsub] at h2

end Congruences

/-! ### 2. Path Connectivity and Lemma `\ref{L:equiv}` -/

section LemmaEquiv

/-- Every nonempty path graph `SimpleGraph.pathGraph n` (`1 ≤ n`) is connected. -/
theorem connected_pathGraph_add_one {n : ℕ} (hn : 1 ≤ n) : (SimpleGraph.pathGraph n).Connected := by
  have hreach0 : ∀ k : ℕ, (hk : k < n) →
      (SimpleGraph.pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk; exact (ih (by omega)).trans
        (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
          (SimpleGraph.pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩).reachable
  exact { preconnected := fun u v ↦ (hreach0 u.1 u.2).symm.trans (hreach0 v.1 v.2)
          nonempty := ⟨⟨0, by omega⟩⟩ }

private lemma pathDiracMatrix_ne_zero_of_adj {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i)
    (u v : Fin n) (hadj : (SimpleGraph.pathGraph n).Adj u v) :
    pathDiracMatrix n d u v ≠ 0 := by
  rcases SimpleGraph.pathGraph_adj.mp hadj with h | h
  · rw [pathDiracMatrix_apply_of_succ d h]; exact (hd _).ne'
  · rw [pathDiracMatrix_apply_of_pred d h]; exact (hd _).ne'

/-- The complexified path Dirac matrix `(pathDiracMatrix n d).map Complex.ofReal` is a valid
Dirac operator (`IsDiracCompatible`) for `SimpleGraph.pathGraph n`. -/
theorem isDiracCompatible_pathDiracMatrix (n : ℕ) (d : Fin (n - 1) → ℝ) :
    IsDiracCompatible (SimpleGraph.pathGraph n) ((pathDiracMatrix n d).map Complex.ofReal) := by
  rw [isDiracCompatible_iff]
  refine ⟨?_, fun i j hij hadj ↦ ?_⟩
  · ext u v
    simp [Matrix.conjTranspose_apply, (isSymm_pathDiracMatrix n d).apply v u]
  · simp [pathDiracMatrix_compat_pathGraph n d hij hadj]

private lemma sum_sub_succ {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℝ) :
    ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ - a ⟨j.1 + 1, by omega⟩) =
      a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < n then a ⟨k, hk⟩ else 0
  calc ∑ j : Fin (n - 1), (a ⟨j.1, by omega⟩ - a ⟨j.1 + 1, by omega⟩)
      = ∑ k ∈ Finset.range (n - 1), (f k - f (k + 1)) :=
          (Finset.sum_congr rfl fun j _ ↦ by
            simp [f, show j.1 < n by omega, show j.1 + 1 < n by omega]).trans
          (Fin.sum_univ_eq_sum_range (fun k ↦ f k - f (k + 1)) (n - 1))
    _ = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ := by
          rw [Finset.sum_range_sub' f (n - 1)]
          simp [f, show 0 < n by omega, show n - 1 < n by omega]

private def pathPotential {n : ℕ} (z : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun k ↦ ∑ i : Fin (n - 1), if k.1 ≤ i.1 then z i else 0

private lemma pathPotential_sub_succ {n : ℕ} (z : Fin (n - 1) → ℝ) (j : Fin (n - 1)) :
    pathPotential z ⟨j.1, by omega⟩ - pathPotential z ⟨j.1 + 1, by omega⟩ = z j := by
  simp only [pathPotential, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    split_ifs <;> first | omega | ring
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma pathPotential_zero_sub_last {n : ℕ} (hn : 1 ≤ n) (z : Fin (n - 1) → ℝ) :
    pathPotential z ⟨0, by omega⟩ - pathPotential z ⟨n - 1, by omega⟩ = ∑ i : Fin (n - 1), z i := by
  rw [← sum_sub_succ hn (pathPotential z)]
  exact Finset.sum_congr rfl fun j _ ↦ pathPotential_sub_succ z j

/-- For `2 ≤ n` and positive path edge weights `d`, `ncDistance` between endpoints equals
`ENNReal.ofReal` of `ncDistanceReal`. -/
theorem ncDistance_path_eq_ofReal {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    ncDistance ((pathDiracMatrix n d).map Complex.ofReal) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
      ENNReal.ofReal (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :=
  ncDistance_ofReal_eq_ofReal_ncDistanceReal (connected_pathGraph_add_one (by omega))
    (isSymm_pathDiracMatrix n d) (pathDiracMatrix_ne_zero_of_adj hd) ⟨0, by omega⟩ ⟨n - 1, by omega⟩

/-- **Lemma `\ref{L:equiv}` (commutator attainment)**: for `2 ≤ n` and positive `d`,
`ncDistanceReal` between endpoints is attained at `a : Fin n → ℝ` with `‖[diag a, D]‖ = 1`. -/
theorem lemma_equiv_commutator {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ a : Fin n → ℝ,
      ‖Matrix.diagonal a * pathDiracMatrix n d - pathDiracMatrix n d * Matrix.diagonal a‖ = 1 ∧
        r = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) :=
  isGreatest_ncDistanceReal_commutator_eq_one (connected_pathGraph_add_one (by omega))
    (pathDiracMatrix_ne_zero_of_adj hd) (Fin.ne_of_val_ne (by dsimp; omega))

private lemma pathT_sum_le_ncDistanceReal {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) {z : Fin (n - 1) → ℝ} (hT : ‖pathTMatrix n d z‖ ≤ 1) :
    ∑ j : Fin (n - 1), z j ≤
      ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  have hcomm : ‖Matrix.diagonal (pathPotential z) * pathDiracMatrix n d -
      pathDiracMatrix n d * Matrix.diagonal (pathPotential z)‖ ≤ 1 := by
    rwa [l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix,
      show (fun j : Fin (n - 1) ↦ pathPotential z ⟨j.1, by omega⟩ -
        pathPotential z ⟨j.1 + 1, by omega⟩) = z from funext (pathPotential_sub_succ z),
      l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix]
  exact (isGreatest_ncDistanceReal_commutator_le_one (connected_pathGraph_add_one (by omega))
    (pathDiracMatrix_ne_zero_of_adj hd) ⟨0, by omega⟩ ⟨n - 1, by omega⟩).2
    ⟨pathPotential z, hcomm, (pathPotential_zero_sub_last (by omega) z).symm⟩

/-- **Lemma `\ref{L:equiv}` (`‖T(z)‖ = 1` form)**: `ncDistanceReal` between path endpoints is the
achieved maximum of `∑ z_j` over nonnegative `z` with `‖pathTMatrix n d z‖ = 1`. -/
theorem lemma_equiv_norm_T {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
      (∀ j, 0 ≤ z j) ∧ ‖pathTMatrix n d z‖ = 1 ∧ r = ∑ j, z j }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  obtain ⟨⟨a, ha_norm, ha_eq⟩, _⟩ := lemma_equiv_commutator hn hd
  let z : Fin (n - 1) → ℝ := fun j ↦ |a ⟨j.1, by omega⟩ - a ⟨j.1 + 1, by omega⟩|
  have hz_norm : ‖pathTMatrix n d z‖ = 1 := by
    rw [← l2_opNorm_pathLMatrix_eq_l2_opNorm_pathTMatrix, l2_opNorm_pathLMatrix_abs,
      ← l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix]; exact ha_norm
  exact ⟨⟨z, fun _ ↦ abs_nonneg _, hz_norm, le_antisymm
      (by rw [ha_eq, ← sum_sub_succ (by omega) a]; exact Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
      (pathT_sum_le_ncDistanceReal hn hd hz_norm.le)⟩,
    fun r ⟨w, _, hwT, hr⟩ ↦ hr ▸ pathT_sum_le_ncDistanceReal hn hd hwT.le⟩

/-- **Lemma `\ref{L:equiv}` (`‖T(z)‖ ≤ 1` form)**: `ncDistanceReal` between path endpoints is the
achieved maximum of `∑ z_j` over nonnegative `z` with `‖pathTMatrix n d z‖ ≤ 1`. -/
theorem lemma_equiv_norm_T_le {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
      (∀ j, 0 ≤ z j) ∧ ‖pathTMatrix n d z‖ ≤ 1 ∧ r = ∑ j, z j }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  obtain ⟨⟨z, hz0, hzT, hzeq⟩, _⟩ := lemma_equiv_norm_T hn hd
  exact ⟨⟨z, hz0, hzT.le, hzeq⟩, fun r ⟨w, _, hwT, hr⟩ ↦ hr ▸ pathT_sum_le_ncDistanceReal hn hd hwT⟩

/-- **Lemma `\ref{L:equiv}` (`ρ(L(z)) = 1` form)**: `ncDistanceReal` between path endpoints is the
achieved maximum of `∑ z_j` over nonnegative `z` with `(pathLMatrix n d z).realSpectralRadius = 1`.
-/
theorem lemma_equiv_rho_L {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ}
    (hd : ∀ i, 0 < d i) :
    IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
      (∀ j, 0 ≤ z j) ∧ (pathLMatrix n d z).realSpectralRadius = 1 ∧ r = ∑ j, z j }
      (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) := by
  convert lemma_equiv_norm_T hn hd using 2
  ext r; simp only [realSpectralRadius_pathLMatrix_eq_l2_opNorm_pathTMatrix]

/-- **Lemma `\ref{L:equiv}` (combined formulation)**: endpoint noncommutative distance equals the
achieved maxima over commutator vectors (`‖[diag a, D]‖ = 1`), nonnegative vectors with
`ρ(L(z)) = 1`, and nonnegative vectors with `‖T(z)‖ = 1`. -/
theorem lemma_equiv {n : ℕ} (hn : 2 ≤ n) {d : Fin (n - 1) → ℝ} (hd : ∀ i, 0 < d i) :
    ncDistance ((pathDiracMatrix n d).map Complex.ofReal) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        ENNReal.ofReal (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ∧
      IsGreatest { r : ℝ | ∃ a : Fin n → ℝ,
        ‖Matrix.diagonal a * pathDiracMatrix n d -
          pathDiracMatrix n d * Matrix.diagonal a‖ = 1 ∧
        r = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ }
        (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ∧
      IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
        (∀ j, 0 ≤ z j) ∧ (pathLMatrix n d z).realSpectralRadius = 1 ∧ r = ∑ j, z j }
        (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ∧
      IsGreatest { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
        (∀ j, 0 ≤ z j) ∧ ‖pathTMatrix n d z‖ = 1 ∧ r = ∑ j, z j }
        (ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩) ∧
      ncDistanceReal (pathDiracMatrix n d) ⟨0, by omega⟩ ⟨n - 1, by omega⟩ =
        sSup { r : ℝ | ∃ a : Fin n → ℝ,
          ‖Matrix.diagonal a * pathDiracMatrix n d -
            pathDiracMatrix n d * Matrix.diagonal a‖ = 1 ∧
          r = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ } ∧
      sSup { r : ℝ | ∃ a : Fin n → ℝ,
          ‖Matrix.diagonal a * pathDiracMatrix n d -
            pathDiracMatrix n d * Matrix.diagonal a‖ = 1 ∧
          r = a ⟨0, by omega⟩ - a ⟨n - 1, by omega⟩ } =
        sSup { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
          (∀ j, 0 ≤ z j) ∧ (pathLMatrix n d z).realSpectralRadius = 1 ∧ r = ∑ j, z j } ∧
      sSup { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
          (∀ j, 0 ≤ z j) ∧ (pathLMatrix n d z).realSpectralRadius = 1 ∧ r = ∑ j, z j } =
        sSup { r : ℝ | ∃ z : Fin (n - 1) → ℝ,
          (∀ j, 0 ≤ z j) ∧ ‖pathTMatrix n d z‖ = 1 ∧ r = ∑ j, z j } := by
  have h1 := lemma_equiv_commutator hn hd
  have h2 := lemma_equiv_rho_L hn hd
  have h3 := lemma_equiv_norm_T hn hd
  exact ⟨ncDistance_path_eq_ofReal hn hd, h1, h2, h3, h1.csSup_eq.symm,
    h1.csSup_eq.trans h2.csSup_eq.symm, h2.csSup_eq.trans h3.csSup_eq.symm⟩

end LemmaEquiv

/-! ### 3. Induced-Subpath Invariance on Path Graphs -/

section SubpathInvariance

private lemma l2_opNorm_eq_submatrix_of_support {m n : ℕ} {f : Fin m → Fin n}
    (hf : Function.Injective f) (M : Matrix (Fin n) (Fin n) ℝ)
    (hzero : ∀ u v : Fin n, u ∉ Set.range f ∨ v ∉ Set.range f → M u v = 0) :
    ‖M‖ = ‖M.submatrix f f‖ := by
  refine le_antisymm ?_ (l2_opNorm_submatrix_injective_le hf M)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (y.ofLp ∘ f)
  have hx_le : ‖x‖ ≤ ‖y‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact (Finset.sum_image (f := fun k ↦ (y k) ^ 2) fun _ _ _ _ h ↦ hf h).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _)
  have hmul : ∀ r : Fin m, (M.toEuclideanLin y) (f r) = ((M.submatrix f f).toEuclideanLin x) r := by
    intro r; change (M *ᵥ y.ofLp) (f r) = ((M.submatrix f f) *ᵥ x.ofLp) r
    simp only [mulVec, dotProduct, Matrix.submatrix_apply, x, Function.comp_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))
        (fun k _ hk ↦ by rw [hzero (f r) k (Or.inr (by simpa using hk)), zero_mul]),
      Finset.sum_image fun _ _ _ _ h ↦ hf h]
  have hMy_eq : ‖M.toEuclideanLin y‖ = ‖(M.submatrix f f).toEuclideanLin x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun k _ hk ↦ by
          have h0 : ∑ v : Fin n, M k v * y.ofLp v = 0 :=
            Finset.sum_eq_zero fun v _ ↦ by rw [hzero k v (Or.inl (by simpa using hk)), zero_mul]
          change (∑ v : Fin n, M k v * y.ofLp v) ^ 2 = 0; rw [h0, zero_pow two_ne_zero]),
        Finset.sum_image fun _ _ _ _ h ↦ hf h]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hmul r]
  have hop : ‖(M.submatrix f f).toEuclideanLin x‖ ≤ ‖M.submatrix f f‖ * ‖x‖ := by
    rw [Matrix.l2_opNorm_def]
    exact (LinearMap.toContinuousLinearMap (M.submatrix f f).toEuclideanLin).le_opNorm x
  exact hMy_eq.trans_le (hop.trans (mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)))

/-- **Induced-subpath invariance (`ncDistanceReal`)**: on a path graph with positive edge weights
`d`, `ncDistanceReal` between `i < j` equals the endpoint distance on the induced subpath. -/
theorem ncDistanceReal_path_eq_subpath {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ k, 0 < d k)
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    ncDistanceReal (pathDiracMatrix n d) ⟨i, by omega⟩ ⟨j, by omega⟩ =
      ncDistanceReal (pathDiracMatrix (j - i + 1) (sliceEdgeWeights d i (j - i) (by omega)))
        ⟨0, by omega⟩ ⟨j - i, by omega⟩ := by
  let d' : Fin (j - i) → ℝ := sliceEdgeWeights d i (j - i) (by omega)
  let f : Fin (j - i + 1) → Fin n := fun r ↦ ⟨i + r.1, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have hslice_L : ∀ z : Fin (n - 1) → ℝ, (pathLMatrix n d z).submatrix f f =
      pathLMatrix (j - i + 1) d' (fun k ↦ z ⟨i + k.1, by omega⟩) := fun z ↦ by
    ext r c; rw [Matrix.submatrix_apply]
    by_cases hrc : r = c
    · subst hrc; simp
    · by_cases h1 : r.1 + 1 = c.1
      · rw [pathLMatrix_apply_of_succ d z (by dsimp [f]; omega),
          pathLMatrix_apply_of_succ d' _ h1]; dsimp only [d', f]; rw [sliceEdgeWeights_apply]
      · by_cases h2 : c.1 + 1 = r.1
        · rw [pathLMatrix_apply_of_pred d z (by dsimp [f]; omega),
            pathLMatrix_apply_of_pred d' _ h2]; dsimp only [d', f]; rw [sliceEdgeWeights_apply]
        · rw [pathLMatrix_eq_zero_of_dist_gt_one d z (fun h ↦ hrc (hf h))
              (by dsimp [f]; omega) (by dsimp [f]; omega),
            pathLMatrix_eq_zero_of_dist_gt_one d' _ hrc h1 h2]
  have hG := isGreatest_ncDistanceReal_commutator_le_one (connected_pathGraph_add_one (n :=
    n) (by omega))
    (pathDiracMatrix_ne_zero_of_adj hd) ⟨i, by omega⟩ ⟨j, by omega⟩
  have hG' := isGreatest_ncDistanceReal_commutator_le_one
    (connected_pathGraph_add_one (n := j - i + 1) (by omega))
    (pathDiracMatrix_ne_zero_of_adj (sliceEdgeWeights_pos hd i (j - i) (by omega)))
    ⟨0, by omega⟩ ⟨j - i, by omega⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha_le, ha_eq⟩ := hG.1
    let b : Fin (j - i + 1) → ℝ := a ∘ f
    have hb_le : ‖Matrix.diagonal b * pathDiracMatrix (j - i + 1) d' -
        pathDiracMatrix (j - i + 1) d' * Matrix.diagonal b‖ ≤ 1 := by
      rw [l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix,
        show (fun k : Fin (j - i + 1 - 1) ↦ b ⟨k.1, by omega⟩ - b ⟨k.1 + 1, by omega⟩) =
          fun k ↦ a ⟨i + k.1, by omega⟩ - a ⟨(i + k.1) + 1, by omega⟩ from
            funext fun k ↦ congrArg₂ (· - ·) rfl (congrArg a (Fin.ext (by dsimp [f]; omega))),
        ← hslice_L (fun m ↦ a ⟨m.1, by omega⟩ - a ⟨m.1 + 1, by omega⟩)]
      exact (l2_opNorm_submatrix_injective_le hf _).trans
        ((l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix d a).symm.trans_le ha_le)
    exact hG'.2 ⟨b, hb_le, ha_eq.trans (congrArg₂ (· - ·) (congrArg a (Fin.ext (by dsimp [f])))
      (congrArg a (Fin.ext (by dsimp [f]; omega)))).symm⟩
  · obtain ⟨b, hb_le, hb_eq⟩ := hG'.1
    let a : Fin n → ℝ := fun k ↦
      if hk1 : k.1 ≤ i then b ⟨0, by omega⟩
      else if hk2 : k.1 ≤ j then b ⟨k.1 - i, by omega⟩
      else b ⟨j - i, by omega⟩
    let z : Fin (n - 1) → ℝ := fun m ↦ a ⟨m.1, by omega⟩ - a ⟨m.1 + 1, by omega⟩
    have hz_out : ∀ m : Fin (n - 1), ¬ (i ≤ m.1 ∧ m.1 < j) → z m = 0 := fun m hm ↦ by
      by_cases hmi : m.1 < i
      · have h1 : a ⟨m.1, by omega⟩ = b ⟨0, by omega⟩ := by simp [a, show m.1 ≤ i by omega]
        have h2 : a ⟨m.1 + 1, by omega⟩ = b ⟨0, by omega⟩ := by
          by_cases heq : m.1 + 1 = i <;> simp [a, heq, show m.1 + 1 ≤ i by omega]
        simp [z, h1, h2]
      · have h1 : a ⟨m.1, by omega⟩ = b ⟨j - i, by omega⟩ := by
          by_cases heq : m.1 = j
          · simp [a, heq, show ¬ j ≤ i by omega]
          · simp [a, show ¬ m.1 ≤ i by omega, show ¬ m.1 ≤ j by omega]
        have h2 : a ⟨m.1 + 1, by omega⟩ = b ⟨j - i, by omega⟩ := by
          simp only [a, show ¬ m.1 + 1 ≤ i by omega, show ¬ m.1 + 1 ≤ j by omega, ↓reduceDIte]
        simp [z, h1, h2]
    have hzero : ∀ u v : Fin n, u ∉ Set.range f ∨ v ∉ Set.range f →
        pathLMatrix n d z u v = 0 := by
      intro u v hout
      have hmem : ∀ w : Fin n, w ∈ Set.range f ↔ i ≤ w.1 ∧ w.1 ≤ j := fun w ↦
        ⟨fun ⟨r, hr⟩ ↦ by subst hr; dsimp [f]; omega,
          fun hw ↦ ⟨⟨w.1 - i, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩⟩
      rw [hmem, hmem] at hout
      by_cases huv : u = v
      · subst huv; simp
      · by_cases h1 : u.1 + 1 = v.1
        · rw [pathLMatrix_apply_of_succ d z h1, hz_out ⟨u.1, by omega⟩ (by dsimp; omega), mul_zero]
        · by_cases h2 : v.1 + 1 = u.1
          · rw [pathLMatrix_apply_of_pred d z h2, hz_out ⟨v.1, by omega⟩ (by dsimp; omega),
              mul_zero]
          · exact pathLMatrix_eq_zero_of_dist_gt_one d z huv h1 h2
    have ha_le : ‖Matrix.diagonal a * pathDiracMatrix n d -
        pathDiracMatrix n d * Matrix.diagonal a‖ ≤ 1 := by
      rw [l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix,
        l2_opNorm_eq_submatrix_of_support hf _ hzero, hslice_L z,
        show (fun k : Fin (j - i + 1 - 1) ↦ z ⟨i + k.1, by omega⟩) =
          fun k ↦ b ⟨k.1, by omega⟩ - b ⟨k.1 + 1, by omega⟩ from funext fun k ↦ by
            have h1 : a ⟨i + k.1, by omega⟩ = b ⟨k.1, by omega⟩ := by
              by_cases hk0 : k.1 = 0
              · simp [a, hk0]
              · simp only [a, show ¬ i + k.1 ≤ i by omega, show i + k.1 ≤ j by omega, ↓reduceDIte]
                exact congrArg b (Fin.ext (by dsimp; omega))
            have h2 : a ⟨i + k.1 + 1, by omega⟩ = b ⟨k.1 + 1, by omega⟩ := by
              simp only [a, show ¬ i + k.1 + 1 ≤ i by omega, show i + k.1 + 1 ≤ j by omega,
                ↓reduceDIte]
              exact congrArg b (Fin.ext (by dsimp; omega))
            exact congrArg₂ (· - ·) h1 h2,
        ← l2_opNorm_commutator_pathDiracMatrix_eq_pathLMatrix d' b]
      exact hb_le
    exact hG.2 ⟨a, ha_le, hb_eq.trans (by simp [a, show ¬ j ≤ i by omega])⟩

/-- **Induced-subpath invariance (`ncDistance`)**: extended-real counterpart of
`ncDistanceReal_path_eq_subpath`. -/
theorem ncDistance_path_eq_subpath {n : ℕ} {d : Fin (n - 1) → ℝ} (hd : ∀ k, 0 < d k)
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    ncDistance ((pathDiracMatrix n d).map Complex.ofReal) ⟨i, by omega⟩ ⟨j, by omega⟩ =
      ncDistance ((pathDiracMatrix (j - i + 1)
        (sliceEdgeWeights d i (j - i) (by omega))).map Complex.ofReal)
        ⟨0, by omega⟩ ⟨j - i, by omega⟩ := by
  rw [ncDistance_ofReal_eq_ofReal_ncDistanceReal (connected_pathGraph_add_one (by omega))
      (isSymm_pathDiracMatrix n d) (pathDiracMatrix_ne_zero_of_adj hd),
    ncDistance_ofReal_eq_ofReal_ncDistanceReal (connected_pathGraph_add_one (by omega))
      (isSymm_pathDiracMatrix _ _)
      (pathDiracMatrix_ne_zero_of_adj (sliceEdgeWeights_pos hd i (j - i) (by omega))),
    ncDistanceReal_path_eq_subpath hd hij hjn]

end SubpathInvariance

/-! ### 4. Positive-Semidefinite Criterion and Schur-Complement Perturbation -/

section SchurPerturbation

/-- Because the spectrum of `pathLMatrix n d z` is symmetric about `0`, the norm bound
`‖pathLMatrix n d z‖ ≤ 1` is equivalent to `(1 + pathLMatrix n d z).PosSemidef`. -/
theorem l2_opNorm_pathLMatrix_le_one_iff_posSemidef {n : ℕ} (d z : Fin (n - 1) → ℝ) :
    ‖pathLMatrix n d z‖ ≤ 1 ↔ (1 + pathLMatrix n d z).PosSemidef := by
  let A : Matrix (Fin n) (Fin n) ℝ := pathLMatrix n d z
  have hH : A.IsHermitian := isHermitian_pathLMatrix n d z
  constructor
  · intro hle
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.add hH) fun x ↦ ?_
    let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
    have hxx : x ⬝ᵥ x = ‖vx‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [vx, dotProduct, sq]
    have hcs : |x ⬝ᵥ (A *ᵥ x)| ≤ ‖vx‖ ^ 2 := by
      rw [show x ⬝ᵥ (A *ᵥ x) = ⟪vx, A.toEuclideanLin vx⟫_ℝ from by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, vx]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
      calc |⟪vx, A.toEuclideanLin vx⟫_ℝ|
          ≤ ‖vx‖ * ‖A.toEuclideanLin vx‖ := abs_real_inner_le_norm vx _
        _ ≤ ‖vx‖ * (‖A‖ * ‖vx‖) := mul_le_mul_of_nonneg_left
            (by rw [Matrix.l2_opNorm_def]
                exact (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm vx)
            (norm_nonneg _)
        _ ≤ ‖vx‖ * (1 * ‖vx‖) := by gcongr
        _ = ‖vx‖ ^ 2 := by ring
    rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    linarith [hxx, (abs_le.mp hcs).1]
  · intro hpsd
    rw [hH.l2_opNorm_eq_norm_eigenvalues]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    let v : Fin n → ℝ := ⇑(hH.eigenvectorBasis k)
    have hv_norm : v ⬝ᵥ v = 1 := by
      have h1 : ‖hH.eigenvectorBasis k‖ ^ 2 = 1 := by
        rw [hH.eigenvectorBasis.norm_eq_one k, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at h1; simpa only [dotProduct, sq, v] using h1
    have hv_eig : A *ᵥ v = hH.eigenvalues k • v := hH.mulVec_eigenvectorBasis k
    constructor
    · have h1 := hpsd.dotProduct_mulVec_nonneg v
      rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at h1; linarith
    · let u : Fin n → ℝ := gkSignMatrix n ℝ *ᵥ v
      have hu_eig : A *ᵥ u = (-hH.eigenvalues k) • u :=
        pathLMatrix_mulVec_gkSignMatrix_mulVec d z hv_eig
      have hu_norm : u ⬝ᵥ u = 1 := by
        calc u ⬝ᵥ u = ∑ i : Fin n, ((-1 : ℝ) ^ (i : ℕ) * v i) * ((-1 : ℝ) ^ (i : ℕ) * v i) := by
              simp [u, gkSignMatrix_def, dotProduct, mulVec_diagonal]
          _ = ∑ i : Fin n, v i * v i := Finset.sum_congr rfl fun i _ ↦ by
              have hsq : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
                rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
              linear_combination v i * v i * hsq
          _ = 1 := hv_norm
      have h2 := hpsd.dotProduct_mulVec_nonneg u
      rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hu_eig, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at h2; linarith

/-- **Isolated-vertex perturbation (right zero)**: if `2 ≤ m`, `d > 0`, `z > 0`, and
`‖pathLMatrix m d_left z‖ ≤ 1`, then perturbing `(z, 0)` to a strictly positive `w : Fin m → ℝ`
strictly increases `∑ w_i` while keeping `‖pathLMatrix (m + 1) d w‖ ≤ 1`. -/
theorem exists_strictly_larger_sum_of_right_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {z : Fin (m - 1) → ℝ} (hz : ∀ i, 0 < z i)
    (hB : ‖pathLMatrix m (fun i ↦ d ⟨i.1, by omega⟩) z‖ ≤ 1) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ‖pathLMatrix (m + 1) d w‖ ≤ 1 ∧
      (∑ i : Fin (m - 1), z i) < ∑ i : Fin m, w i := by
  let S : ℝ := ∑ i : Fin (m - 1), z i
  let dm : ℝ := d ⟨m - 1, by omega⟩
  let C : ℝ := 4 * dm ^ 2 * S ^ 2
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hz i) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hC_pos : 0 < C := by have := hd ⟨m - 1, by omega⟩; positivity
  let t : ℝ := 1 - (2 + C)⁻¹
  have h1t_eq : 1 - t = (2 + C)⁻¹ := by dsimp [t]; ring
  have h1t_pos : 0 < 1 - t := by rw [h1t_eq]; positivity
  have ht_pos : 0 < t := by linarith [inv_lt_one_of_one_lt₀ (show (1 : ℝ) < 2 + C by linarith)]
  have hC_bound : 4 * (1 - t) * dm ^ 2 * S ^ 2 < 1 := by
    rw [show 4 * (1 - t) * dm ^ 2 * S ^ 2 = (1 - t) * C by dsimp [C]; ring, h1t_eq,
      inv_mul_eq_div, div_lt_one (by linarith)]; linarith
  let r : ℝ := 2 * (1 - t) * S
  let w : Fin m → ℝ := fun i ↦ if h : i.1 < m - 1 then t * z ⟨i.1, h⟩ else r
  refine ⟨w, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [w]; split_ifs with h
    · exact mul_pos ht_pos (hz _)
    · dsimp [r]; positivity
  · rw [l2_opNorm_pathLMatrix_le_one_iff_posSemidef]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_one.add (isHermitian_pathLMatrix (m + 1) d w)) fun x ↦ ?_
    rw [star_trivial]
    let B : Matrix (Fin m) (Fin m) ℝ := pathLMatrix m (fun i ↦ d ⟨i.1, by omega⟩) z
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := pathLMatrix (m + 1) d w
    have hBH : B.IsHermitian := isHermitian_pathLMatrix m _ z
    let b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := hBH.eigenvectorBasis
    let u : Fin m → ℝ := fun i ↦ x i.castSucc
    let u_lp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
    let c : ℝ := x (Fin.last m)
    let y : Fin m → ℝ := fun k ↦ ⟪b k, u_lp⟫_ℝ
    let e : Fin m → ℝ := fun k ↦ (b k) ⟨m - 1, by omega⟩
    let a : ℝ := dm * r
    have hM_tl : ∀ i j : Fin m, M i.castSucc j.castSucc = t * B i j := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [M, B]
      · by_cases h1 : i.1 + 1 = j.1
        · dsimp only [M, B]; rw [pathLMatrix_apply_of_succ (n := m + 1) d w (by simp [h1]),
            pathLMatrix_apply_of_succ (n := m) _ z h1]
          simp only [Fin.val_castSucc, w, show i.1 < m - 1 by omega, ↓reduceDIte]; ring
        · by_cases h2 : j.1 + 1 = i.1
          · dsimp only [M, B]; rw [pathLMatrix_apply_of_pred (n := m + 1) d w (by simp [h2]),
              pathLMatrix_apply_of_pred (n := m) _ z h2]
            simp only [Fin.val_castSucc, w, show j.1 < m - 1 by omega, ↓reduceDIte]; ring
          · dsimp only [M, B]; rw [pathLMatrix_eq_zero_of_dist_gt_one (n := m + 1) d w
              (fun h ↦ hij (Fin.castSucc_injective m h)) h1 h2,
              pathLMatrix_eq_zero_of_dist_gt_one (n := m) _ z hij h1 h2, mul_zero]
    have hM_tr : ∀ i : Fin m, M i.castSucc (Fin.last m) =
        if i = ⟨m - 1, by omega⟩ then a else 0 := fun i ↦ by
      split_ifs with hi
      · subst hi; dsimp only [M, a, dm]
        rw [pathLMatrix_apply_of_succ (n := m + 1) d w (by simp; omega)]; simp [w]
      · have : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext h)
        exact pathLMatrix_eq_zero_of_dist_gt_one (n := m + 1) d w
          (Fin.ne_of_val_ne (by simp; omega)) (by simp; omega) (by simp; omega)
    have hsnoc : x ⬝ᵥ ((1 + M) *ᵥ x) =
        u ⬝ᵥ u + t * (u ⬝ᵥ (B *ᵥ u)) + 2 * a * c * u ⟨m - 1, by omega⟩ + c ^ 2 := by
      have hM_bl : ∀ j : Fin m, M (Fin.last m) j.castSucc = M j.castSucc (Fin.last m) := fun j ↦
        (isSymm_pathLMatrix (m + 1) d w).apply j.castSucc (Fin.last m)
      have hMx : x ⬝ᵥ (M *ᵥ x) = t * (u ⬝ᵥ (B *ᵥ u)) + 2 * a * c * u ⟨m - 1, by omega⟩ := by
        simp only [dotProduct, mulVec, Fin.sum_univ_castSucc]
        have hsum1 : ∑ i : Fin m, x i.castSucc *
            ((∑ j : Fin m, M i.castSucc j.castSucc * x j.castSucc) +
              M i.castSucc (Fin.last m) * x (Fin.last m)) =
            t * (∑ i : Fin m, u i * ∑ j : Fin m, B i j * u j) + a * c * u ⟨m - 1, by omega⟩ := by
          simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show ∑ j : Fin m, M i.castSucc j.castSucc * x j.castSucc =
                t * ∑ j : Fin m, B i j * u j by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [hM_tl i j]; dsimp [u]; ring]
            dsimp [u]; ring
          · rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
            · rw [hM_tr]; simp only [↓reduceIte, u, c]; ring
            · intro i _ hi; rw [hM_tr i]; simp [hi]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hsum2 : x (Fin.last m) * ((∑ j : Fin m, M (Fin.last m) j.castSucc * x j.castSucc) +
              M (Fin.last m) (Fin.last m) * x (Fin.last m)) = a * c * u ⟨m - 1, by omega⟩ := by
          rw [show M (Fin.last m) (Fin.last m) = 0 from pathLMatrix_apply_self (n := m + 1) d w _,
            zero_mul, add_zero, Finset.sum_eq_single ⟨m - 1, by omega⟩]
          · rw [hM_bl, hM_tr]; simp only [↓reduceIte, u, c]; ring
          · intro j _ hj; rw [hM_bl j, hM_tr j]; simp [hj]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1, hsum2]; ring
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
        show x ⬝ᵥ x = u ⬝ᵥ u + c ^ 2 by simp [dotProduct, Fin.sum_univ_castSucc, u, c, sq],
        hMx]; ring
    have hu_fn : u = ∑ k : Fin m, y k • ⇑(b k) := by
      have h := congrArg WithLp.ofLp (b.sum_repr' u_lp).symm; rw [WithLp.ofLp_sum] at h; exact h
    have huu : u ⬝ᵥ u = ∑ k : Fin m, (y k) ^ 2 := by
      have hnorm : ‖u_lp‖ ^ 2 = u ⬝ᵥ u := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [u_lp, dotProduct, sq]
      rw [← hnorm, ← b.sum_sq_inner_right u_lp]
    have huBu : u ⬝ᵥ (B *ᵥ u) = ∑ k : Fin m, hBH.eigenvalues k * (y k) ^ 2 := by
      have hBu : B *ᵥ u = ∑ k : Fin m, (y k * hBH.eigenvalues k) • ⇑(b k) := by
        conv_lhs => rw [hu_fn]
        rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.mulVec_smul, hBH.mulVec_eigenvectorBasis k, smul_smul]
      rw [hBu, dotProduct_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_smul, smul_eq_mul,
        show u ⬝ᵥ ⇑(b k) = y k by simp [y, u_lp, PiLp.inner_apply, dotProduct]]; ring
    have hum : u ⟨m - 1, by omega⟩ = ∑ k : Fin m, e k * y k := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e, mul_comm] using
        congrFun hu_fn ⟨m - 1, by omega⟩
    have he_sq : ∑ k : Fin m, (e k) ^ 2 = 1 := by
      let em : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨m - 1, by omega⟩ 1
      have hsum := b.sum_sq_inner_right em
      rw [show ‖em‖ ^ 2 = 1 by simp [em]] at hsum; rw [← hsum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [em, EuclideanSpace.inner_single_right, e]
    have hterm : ∀ k : Fin m, -(a ^ 2 * c ^ 2 * (e k) ^ 2 / (1 - t)) ≤
        (1 + t * hBH.eigenvalues k) * (y k) ^ 2 + 2 * a * c * (e k * y k) := fun k ↦ by
      have hnk : |hBH.eigenvalues k| ≤ 1 := by
        have hk : ‖hBH.eigenvalues k‖ ≤ ‖hBH.eigenvalues‖ := norm_le_pi_norm _ k
        rw [← hBH.l2_opNorm_eq_norm_eigenvalues, Real.norm_eq_abs] at hk; exact hk.trans hB
      set p : ℝ := 1 + t * hBH.eigenvalues k
      have hp_ge : 1 - t ≤ p := by nlinarith [(abs_le.mp hnk).1]
      have hp_pos : 0 < p := h1t_pos.trans_le hp_ge
      have hexp : p * (y k + a * c * e k / p) ^ 2 =
          p * (y k) ^ 2 + 2 * a * c * (e k * y k) + a ^ 2 * c ^ 2 * (e k) ^ 2 / p := by
        field_simp [hp_pos.ne']; ring
      linarith [mul_nonneg hp_pos.le (sq_nonneg (y k + a * c * e k / p)), hexp,
        div_le_div_of_nonneg_left (show 0 ≤ a ^ 2 * c ^ 2 * (e k) ^ 2 by positivity) h1t_pos hp_ge]
    have hsum_le : -(a ^ 2 * c ^ 2 / (1 - t)) ≤
        ∑ k : Fin m, ((1 + t * hBH.eigenvalues k) * (y k) ^ 2 + 2 * a * c * (e k * y k)) := by
      have h0 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
      rw [Finset.sum_neg_distrib, show ∑ k : Fin m, a ^ 2 * c ^ 2 * (e k) ^ 2 / (1 - t) =
          a ^ 2 * c ^ 2 / (1 - t) by
        simp_rw [show ∀ k : Fin m, a ^ 2 * c ^ 2 * (e k) ^ 2 / (1 - t) =
          (a ^ 2 * c ^ 2 / (1 - t)) * (e k) ^ 2 from fun _ ↦ by ring,
          ← Finset.mul_sum, he_sq, mul_one]] at h0
      exact h0
    have hquad : x ⬝ᵥ ((1 + M) *ᵥ x) =
        (∑ k : Fin m, ((1 + t * hBH.eigenvalues k) * (y k) ^ 2 + 2 * a * c * (e k * y k))) +
          c ^ 2 := by
      rw [hsnoc, huu, huBu, hum]; simp only [Finset.mul_sum]; congr 1
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have ha_div : a ^ 2 / (1 - t) < 1 := by
      rwa [show a ^ 2 / (1 - t) = 4 * (1 - t) * dm ^ 2 * S ^ 2 by
        dsimp [a, r]; field_simp [h1t_pos.ne']; ring]
    rw [show x ⬝ᵥ ((1 + pathLMatrix (m + 1) d w) *ᵥ x) = x ⬝ᵥ ((1 + M) *ᵥ x) from rfl, hquad]
    linarith [mul_nonneg (sq_nonneg c) (show 0 ≤ 1 - a ^ 2 / (1 - t) by linarith),
      show c ^ 2 - a ^ 2 * c ^ 2 / (1 - t) = c ^ 2 * (1 - a ^ 2 / (1 - t)) by ring]
  · let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (by omega)
    have hsum_w : ∑ i : Fin m, w i = (2 - t) * S := by
      rw [← Equiv.sum_comp e w, Fin.sum_univ_castSucc,
        show ∑ j : Fin (m - 1), w (e j.castSucc) = t * S from by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [w, show (e j.castSucc).1 < m - 1 by simp [e, j.2], ↓reduceDIte]
          exact congrArg (t * z ·) (Fin.ext (by simp [e])),
        show w (e (Fin.last (m - 1))) = 2 * (1 - t) * S by
          simp [w, show ¬ ((e (Fin.last (m - 1))).1 < m - 1) by simp [e], r]]; ring
    rw [hsum_w]; nlinarith

/-- **Isolated-vertex perturbation (left zero)**: symmetric counterpart of
`exists_strictly_larger_sum_of_right_zero` obtained by reversing the path via `Fin.rev`. -/
theorem exists_strictly_larger_sum_of_left_zero {m : ℕ} (hm : 2 ≤ m) {d : Fin m → ℝ}
    (hd : ∀ i, 0 < d i) {z : Fin (m - 1) → ℝ} (hz : ∀ i, 0 < z i)
    (hB : ‖pathLMatrix m (fun i ↦ d ⟨i.1 + 1, by omega⟩) z‖ ≤ 1) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧ ‖pathLMatrix (m + 1) d w‖ ≤ 1 ∧
      (∑ i : Fin (m - 1), z i) < ∑ i : Fin m, w i := by
  have hB_rev : ‖pathLMatrix m (fun i ↦ (d ∘ Fin.rev) ⟨i.1, by omega⟩) (z ∘ Fin.rev)‖ ≤ 1 := by
    rwa [show (fun i : Fin (m - 1) ↦ (d ∘ Fin.rev) ⟨i.1, by omega⟩) =
        (fun j : Fin (m - 1) ↦ d ⟨j.1 + 1, by omega⟩) ∘ Fin.rev from
      funext fun i ↦ congrArg d (Fin.ext (by simp [Fin.val_rev]; omega)), l2_opNorm_pathLMatrix_rev]
  obtain ⟨w_rev, hw_pos, hw_norm, hw_sum⟩ := exists_strictly_larger_sum_of_right_zero hm
    (fun i ↦ hd i.rev) (fun i ↦ hz i.rev) hB_rev
  refine ⟨w_rev ∘ Fin.rev, fun i ↦ hw_pos i.rev, ?_, ?_⟩
  · rwa [← l2_opNorm_pathLMatrix_rev (n := m + 1) d (w_rev ∘ Fin.rev),
      show (w_rev ∘ Fin.rev) ∘ Fin.rev = w_rev by ext; simp]
  · have hz_eq : ∑ i : Fin (m - 1), z i.rev = ∑ i : Fin (m - 1), z i :=
      Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ z
    have hw_eq : ∑ i : Fin m, (w_rev ∘ Fin.rev) i = ∑ i : Fin m, w_rev i :=
      Equiv.sum_comp ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ w_rev
    linarith

end SchurPerturbation

end Papers.arxiv_2409_04146
