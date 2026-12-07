module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Miani, Lorenzo Beretta, Søren
   Hauberg, "Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
   information", arXiv:2409.15008 (v2), https://arxiv.org/abs/2409.15008. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Lanczos
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubsampledFourier

import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Lanczos Tridiagonalization, $\ell_2$-Subspace Embeddings, and SRFT Oblivious Guarantees

Formalization of Section 2.2, Section 2.3, and Appendix C of Marco Miani, Lorenzo Beretta, and
Søren Hauberg, *"Sketched Lanczos uncertainty score: a low-memory summary of the Fisher
information"* (`arXiv:2409.15008v2`), under standard Lean axioms.

## Main declarations

- `IsLanczosTridiagDecomp`, `IsArnoldiDecomp.toIsLanczosTridiagDecomp`,
  `lanczos_three_term_recurrence`, `isLanczosTridiagDecomp_lanczos`,
  `range_lanczosQ_eq_krylovSubspace`, `krylovSubspace_le_range_of_isArnoldiDecomp`,
  `range_eq_krylovSubspace_of_subdiag_ne_zero`, `ritz_decomp_of_tridiag_diag`.
- `IsL2SubspaceEmbedding`, `IsL2SubspaceEmbeddingRCLike`,
  `IsSubspaceEmbedding.toIsL2SubspaceEmbedding`, `IsL2SubspaceEmbedding.toIsSubspaceEmbedding`,
  `IsOrthonormalFactorization`, `exists_orthonormalFactorization_of_mulVec_injective`,
  `IsOrthonormalFactorization.isUnit_right`, `IsOrthonormalFactorization.range_eq`,
  `IsOrthonormalFactorization.proj_eq`, `isOrthonormalFactorization_iff_transpose`.
- `unnormalizedDFT`, `rowSelector`, `complexSRFT_eq_inv_sqrt_smul_unnormalizedDFT`,
  `probReal_realSRFT_isL2SubspaceEmbedding`, `probReal_complexSRFT_isL2SubspaceEmbedding`,
  `probReal_realSRFT_isL2SubspaceEmbedding_of_poly_delta`,
  `probReal_complexSRFT_isL2SubspaceEmbedding_of_poly_delta`,
  `exists_lanczosSubspace_witness_fin_two`.

## Source correspondence

- `sections/02background.tex:106-122` & `sections/appendix/lanczos.tex:4-23`: §1 Lanczos
  tridiagonalization, constructive 3-term recurrence, Krylov subspace equality, and Ritz lifting.
- `sections/02background.tex:157-163` & `03method.tex:38`:
  §2 $\ell_2$-subspace embeddings and orthonormal column factorizations.
- `sections/02background.tex:184-192`: §3 Subsampled randomized
  Fourier / Hartley oblivious subspace embedding theorem (both general `log (4 p / δ)` and
  polynomial-`δ` Woodruff `log p` regimes).

## Formalization notes

- `sections/02background.tex:108` (`arXiv:2409.15008v2`): equality $\mathrm{range}(V) =
  \mathcal{K}_k(G, v)$ requires non-breakdown ($\dim \mathcal{K}_k(G, v) = k$, equivalently nonzero
  subdiagonals $T_{j+1, j} \ne 0$ for $j + 1 < k$); see `README.md` (`## Formalization Notes`).
- `sections/02background.tex:184` (`arXiv:2409.15008v2`): the prose writes the SRFT prefactor as
  $1/\sqrt{s p}\, P H D$ rather than $1/\sqrt{s}\, P H_{\mathrm{unnorm}} D =
  \sqrt{p/s}\, P F_p D$; see `complexSRFT_eq_inv_sqrt_smul_unnormalizedDFT` and `README.md`.
- `sections/02background.tex:189-192` (`\label{thm:woodruff subspace}`, `arXiv:2409.15008v2`):
  the sample complexity $s = \Omega((k + \log p)\varepsilon^{-2}\log(k/\delta))$ holds in
  Woodruff's polynomial-failure regime $\delta \ge p^{-\gamma}$ (`_of_poly_delta`), whereas
  unrestricted $\delta \in (0, 1)$ requires $\log(4 p / \delta)$ in place of $\log p$; see
  `README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2409_15008

open MeasureTheory ProbabilityTheory WithLp
open scoped BigOperators InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### 1. Lanczos Tridiagonalization, Constructive 3-Term Recurrence, and Krylov Subspaces -/

/-- A $k$-step Lanczos tridiagonal Galerkin decomposition of symmetric $G$ with $V^\top V = I_k$,
symmetric tridiagonal $T$, and $V^\top G V = T$. -/
def IsLanczosTridiagDecomp {p k : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  G.IsSymm ∧ Vᵀ * V = 1 ∧ T.IsSymm ∧ T.IsTridiagonal ∧ Vᵀ * G * V = T

theorem isLanczosTridiagDecomp_def {p k : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (T : Matrix (Fin k) (Fin k) ℝ) :
    IsLanczosTridiagDecomp G V T ↔
      G.IsSymm ∧ Vᵀ * V = 1 ∧ T.IsSymm ∧ T.IsTridiagonal ∧ Vᵀ * G * V = T := by
  rfl

@[simp] theorem isLanczosTridiagDecomp_iff {p k : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    {V : Matrix (Fin p) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} :
    IsLanczosTridiagDecomp G V T ↔
      G.IsSymm ∧ Vᵀ * V = 1 ∧ T.IsSymm ∧ T.IsTridiagonal ∧ Vᵀ * G * V = T := by
  rfl

/-- Any $k$-step Arnoldi decomposition of symmetric $G$ gives `IsLanczosTridiagDecomp G V T`. -/
theorem IsArnoldiDecomp.toIsLanczosTridiagDecomp {p k : ℕ} {G : Matrix (Fin p) (Fin p) ℝ}
    {V : Matrix (Fin p) (Fin k) ℝ} {T : Matrix (Fin k) (Fin k) ℝ} {β : ℝ}
    {q_next : EuclideanSpace ℝ (Fin p)} (hG : G.IsSymm)
    (hArn : G.IsArnoldiDecomp V T β q_next) : IsLanczosTridiagDecomp G V T := by
  obtain ⟨hQ, -, -, hH, -⟩ := Matrix.isArnoldiDecomp_iff.mp hArn
  have hV : Vᵀ * V = 1 := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hVGV : Vᵀ * G * V = T := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hArn.conjTranspose_mul_mul
  have hTsymm : T.IsSymm := by
    rw [Matrix.IsSymm, ← hVGV]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hG.eq, Matrix.mul_assoc]
  refine ⟨hG, hV, hTsymm, Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_, hVGV⟩
  rcases hij with hij | hji
  · rw [← hTsymm.apply i j]
    exact Matrix.isUpperHessenberg_fin_iff.mp hH j i hij
  · exact Matrix.isUpperHessenberg_fin_iff.mp hH i j hji

/-- Constructive 3-term Lanczos recurrence (`sections/02background.tex:120-122` &
`sections/appendix/lanczos.tex:13-23`): at step $r$, `G.lanczosVec v₀` accesses $G$ solely via the
matrix-vector product `G.toEuclideanLin` and depends only on the three vectors
`G.lanczosVec v₀ (r - 1)`, `G.lanczosVec v₀ r`, and `G.lanczosVec v₀ (r + 1)`. -/
theorem lanczos_three_term_recurrence {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (v₀ : EuclideanSpace ℝ (Fin p)) (r : ℕ) :
    G.toEuclideanLin (G.lanczosVec v₀ r) =
      (if r = 0 then 0 else G.lanczosSubdiag v₀ (r - 1) • G.lanczosVec v₀ (r - 1)) +
        G.lanczosDiag v₀ r • G.lanczosVec v₀ r +
        G.lanczosSubdiag v₀ r • G.lanczosVec v₀ (r + 1) :=
  Matrix.toEuclideanLin_lanczosVec_eq G v₀ r

/-- Constructive realization of `IsLanczosTridiagDecomp`: for symmetric $G$ and initial vector
$v_0$ without breakdown up to step $k$ ($\dim \mathcal{K}_k(G, v_0) = k$), the 3-term Lanczos
output `(G.lanczosQ v₀ k, G.lanczosT v₀ k)` satisfies `IsLanczosTridiagDecomp`. -/
theorem isLanczosTridiagDecomp_lanczos {p k : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm)
    {v₀ : EuclideanSpace ℝ (Fin p)}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace G.toEuclideanLin v₀ k) = k) :
    IsLanczosTridiagDecomp G (G.lanczosQ v₀ k) (G.lanczosT v₀ k) := by
  have hGH : G.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact IsArnoldiDecomp.toIsLanczosTridiagDecomp hG
    (Matrix.isLanczosDecomp_lanczos hGH hdim).isArnoldiDecomp

/-- Under symmetric $G$ and Krylov non-breakdown $\dim \mathcal{K}_k(G, v_0) = k$, the Euclidean
column range of the constructive 3-term Lanczos matrix `G.lanczosQ v₀ k` equals
$\mathcal{K}_k(G, v_0)$. -/
theorem range_lanczosQ_eq_krylovSubspace {p k : ℕ} {G : Matrix (Fin p) (Fin p) ℝ} (hG : G.IsSymm)
    {v₀ : EuclideanSpace ℝ (Fin p)}
    (hdim : Module.finrank ℝ (Module.End.krylovSubspace G.toEuclideanLin v₀ k) = k) :
    LinearMap.range (G.lanczosQ v₀ k).toEuclideanLin =
      Module.End.krylovSubspace G.toEuclideanLin v₀ k := by
  have hGH : G.IsHermitian := by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.span_lanczosVec_eq_krylovSubspace hGH hdim]
  have hcol (r : Fin k) :
      (G.lanczosQ v₀ k).toEuclideanLin (EuclideanSpace.single r 1) = G.lanczosVec v₀ r := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    have hy : y = ∑ r : Fin k, y r • EuclideanSpace.single r 1 := by
      ext r
      simp [Pi.single_apply]
    rw [hy, map_sum]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    rw [map_smul, hcol]
    exact Submodule.smul_mem _ (y r) (Submodule.subset_span ⟨r, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact ⟨EuclideanSpace.single r 1, hcol r⟩

private lemma toEuclideanLin_pow_apply {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) (j : ℕ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ((G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin p))) ^ j) v =
      (G ^ j).toEuclideanLin v := by
  induction j with
  | zero =>
    simp [Matrix.toEuclideanLin]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- In any $k$-step Arnoldi/Lanczos decomposition ($k \ge 1$), $\mathcal{K}_k(G, V e_0) \le
\mathrm{range}(V)$. -/
theorem krylovSubspace_le_range_of_isArnoldiDecomp {p k : ℕ} [NeZero k]
    {G : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin p) (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin k) ℝ} {β : ℝ} {q_next : EuclideanSpace ℝ (Fin p)}
    (hArn : G.IsArnoldiDecomp V T β q_next) :
    Module.End.krylovSubspace (G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin p)))
      (V.toEuclideanLin (EuclideanSpace.single ⟨0, NeZero.pos k⟩ 1)) k ≤
      LinearMap.range V.toEuclideanLin := by
  rw [Module.End.krylovSubspace_def, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  simp only [Set.mem_Iio] at hj
  let v0 : EuclideanSpace ℝ (Fin p) := V.toEuclideanLin (EuclideanSpace.single ⟨0, NeZero.pos k⟩ 1)
  change ((G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin p))) ^ j) v0 ∈
    LinearMap.range V.toEuclideanLin
  rw [toEuclideanLin_pow_apply G j v0]
  refine ⟨WithLp.toLp 2 ((T ^ j) *ᵥ Pi.single ⟨0, NeZero.pos k⟩ 1), ?_⟩
  apply WithLp.ofLp_injective 2
  change V *ᵥ ((T ^ j) *ᵥ Pi.single ⟨0, NeZero.pos k⟩ 1) = (G ^ j) *ᵥ v0.ofLp
  have hv0 : v0.ofLp = V *ᵥ Pi.single ⟨0, NeZero.pos k⟩ 1 := by
    simp [v0, Matrix.toLpLin_apply, PiLp.ofLp_single]
  rw [hv0]
  exact (hArn.pow_mulVec_single_zero hj).symm

private lemma isUpperHessenberg_pow_single_zero_above {k : ℕ} [NeZero k]
    {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsUpperHessenberg) :
    ∀ j : ℕ, ∀ r : Fin k, j < (r : ℕ) → ((T ^ j) *ᵥ Pi.single ⟨0, NeZero.pos k⟩ 1) r = 0
  | 0, r, hr => by
    rw [pow_zero, Matrix.one_mulVec, Pi.single_eq_of_ne fun h ↦ by simp [h] at hr]
  | j + 1, r, hr => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hsr : (s : ℕ) + 1 < (r : ℕ)
    · rw [Matrix.isUpperHessenberg_fin_iff.mp hT r s hsr, zero_mul]
    · rw [isUpperHessenberg_pow_single_zero_above hT j s (by omega), mul_zero]

private lemma isUpperHessenberg_pow_single_zero_diag_ne_zero {k : ℕ} [NeZero k]
    {T : Matrix (Fin k) (Fin k) ℝ} (hT : T.IsUpperHessenberg)
    (hsub : ∀ j : Fin k, ∀ hj : (j : ℕ) + 1 < k, T ⟨(j : ℕ) + 1, hj⟩ j ≠ 0) :
    ∀ (j : ℕ) (hj : j < k), ((T ^ j) *ᵥ Pi.single ⟨0, NeZero.pos k⟩ 1) ⟨j, hj⟩ ≠ 0
  | 0, _ => by
    simp
  | j + 1, hj1 => by
    have hj : j < k := Nat.lt_of_succ_lt hj1
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single (⟨j, hj⟩ : Fin k)]
    · exact mul_ne_zero (hsub ⟨j, hj⟩ hj1)
        (isUpperHessenberg_pow_single_zero_diag_ne_zero hT hsub j hj)
    · intro s _ hs
      rcases lt_or_gt_of_ne (fun hval : (s : ℕ) = j ↦ hs (Fin.ext hval)) with hlt | hgt
      · rw [Matrix.isUpperHessenberg_fin_iff.mp hT ⟨j + 1, hj1⟩ s (Nat.add_lt_add_right hlt 1),
          zero_mul]
      · rw [isUpperHessenberg_pow_single_zero_above hT j s hgt, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Under the non-breakdown subdiagonal condition $T_{j+1, j} \ne 0$ ($j + 1 < k$), the column range
of $V$ equals the Krylov subspace $\mathcal{K}_k(G, V e_0)$. -/
theorem range_eq_krylovSubspace_of_subdiag_ne_zero {p k : ℕ} [NeZero k]
    {G : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin p) (Fin k) ℝ}
    {T : Matrix (Fin k) (Fin k) ℝ} {β : ℝ} {q_next : EuclideanSpace ℝ (Fin p)}
    (hArn : G.IsArnoldiDecomp V T β q_next)
    (hsub : ∀ j : Fin k, ∀ hj : (j : ℕ) + 1 < k, T ⟨(j : ℕ) + 1, hj⟩ j ≠ 0) :
    LinearMap.range V.toEuclideanLin =
      Module.End.krylovSubspace (G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin p)))
        (V.toEuclideanLin (EuclideanSpace.single ⟨0, NeZero.pos k⟩ 1)) k := by
  obtain ⟨-, -, -, hH, -⟩ := Matrix.isArnoldiDecomp_iff.mp hArn
  refine le_antisymm ?_ (krylovSubspace_le_range_of_isArnoldiDecomp hArn)
  let e0 : Fin k → ℝ := Pi.single ⟨0, NeZero.pos k⟩ 1
  let v0 : EuclideanSpace ℝ (Fin p) := V.toEuclideanLin (EuclideanSpace.single ⟨0, NeZero.pos k⟩ 1)
  let M : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j ↦ ((T ^ (j : ℕ)) *ᵥ e0) r
  have htri : M.IsUpperTriangular := fun r j hjr ↦
    isUpperHessenberg_pow_single_zero_above hH j r hjr
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular htri, Finset.prod_ne_zero_iff]
    exact fun j _ ↦ isUpperHessenberg_pow_single_zero_diag_ne_zero hH hsub j.1 j.2
  rintro _ ⟨y, rfl⟩
  let c : Fin k → ℝ := M⁻¹ *ᵥ y.ofLp
  have hy : y = ∑ j : Fin k, c j • WithLp.toLp 2 ((T ^ (j : ℕ)) *ᵥ e0) := by
    have hMc : M *ᵥ c = y.ofLp := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet.isUnit, Matrix.one_mulVec]
    apply WithLp.ofLp_injective 2
    ext r
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using (congrFun hMc r).symm
  rw [hy, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [map_smul]
  refine Submodule.smul_mem _ (c j) ?_
  have hj_eq : V.toEuclideanLin (WithLp.toLp 2 ((T ^ (j : ℕ)) *ᵥ e0)) =
      ((G.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin p))) ^ (j : ℕ)) v0 := by
    rw [toEuclideanLin_pow_apply G (j : ℕ) v0]
    apply WithLp.ofLp_injective 2
    change V *ᵥ ((T ^ (j : ℕ)) *ᵥ e0) = (G ^ (j : ℕ)) *ᵥ v0.ofLp
    have hv0 : v0.ofLp = V *ᵥ e0 := by
      simp [v0, e0, Matrix.toLpLin_apply, PiLp.ofLp_single]
    rw [hv0]
    exact (hArn.pow_mulVec_single_zero j.isLt).symm
  rw [hj_eq]
  exact Module.End.pow_apply_mem_krylovSubspace _ _ j.isLt

/-- Ritz lifting: if $V^\top V = I_k$, $W^\top W = I_k$, and $T = W \mathrm{diag}(\lambda) W^\top$,
then $(V W)^\top (V W) = I_k$ and $V T V^\top = (V W) \mathrm{diag}(\lambda) (V W)^\top$. -/
theorem ritz_decomp_of_tridiag_diag {p k : ℕ} {V : Matrix (Fin p) (Fin k) ℝ}
    {T W : Matrix (Fin k) (Fin k) ℝ} {lam : Fin k → ℝ}
    (hV : Vᵀ * V = 1) (hW : Wᵀ * W = 1) (hT : T = W * Matrix.diagonal lam * Wᵀ) :
    (V * W)ᵀ * (V * W) = 1 ∧ V * T * Vᵀ = (V * W) * Matrix.diagonal lam * (V * W)ᵀ := by
  refine ⟨?_, ?_⟩
  · calc (V * W)ᵀ * (V * W) = Wᵀ * (Vᵀ * V) * W := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [hV, Matrix.mul_one, hW]
  · rw [hT]
    simp only [Matrix.transpose_mul, Matrix.mul_assoc]

/-! ### 2. $\ell_2$-Subspace Embeddings and Orthonormal Column Factorizations -/

/-- A $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding $S$ for the column space of $U$. -/
def IsL2SubspaceEmbedding {s p k : ℕ} (S : Matrix (Fin s) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin k) ℝ) (ε : ℝ) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin k),
    (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
      ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖

theorem isL2SubspaceEmbedding_def {s p k : ℕ} (S : Matrix (Fin s) (Fin p) ℝ)
    (U : Matrix (Fin p) (Fin k) ℝ) (ε : ℝ) : IsL2SubspaceEmbedding S U ε ↔
      ∀ y : EuclideanSpace ℝ (Fin k),
        (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
          ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖ := by
  rfl

@[simp] theorem isL2SubspaceEmbedding_iff {s p k : ℕ} {S : Matrix (Fin s) (Fin p) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} {ε : ℝ} : IsL2SubspaceEmbedding S U ε ↔
      ∀ y : EuclideanSpace ℝ (Fin k),
        (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
          ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖ := by
  rfl

/-- Scalar-polymorphic $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding over `[RCLike 𝕜]`. -/
def IsL2SubspaceEmbeddingRCLike {𝕜 : Type*} [RCLike 𝕜] {s p k : ℕ}
    (S : Matrix (Fin s) (Fin p) 𝕜) (U : Matrix (Fin p) (Fin k) 𝕜) (ε : ℝ) : Prop :=
  ∀ y : EuclideanSpace 𝕜 (Fin k),
    (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
      ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖

theorem isL2SubspaceEmbeddingRCLike_def {𝕜 : Type*} [RCLike 𝕜] {s p k : ℕ}
    (S : Matrix (Fin s) (Fin p) 𝕜) (U : Matrix (Fin p) (Fin k) 𝕜) (ε : ℝ) :
    IsL2SubspaceEmbeddingRCLike S U ε ↔ ∀ y : EuclideanSpace 𝕜 (Fin k),
      (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
        ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖ := by
  rfl

@[simp] theorem isL2SubspaceEmbeddingRCLike_iff {𝕜 : Type*} [RCLike 𝕜] {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) 𝕜} {U : Matrix (Fin p) (Fin k) 𝕜} {ε : ℝ} :
    IsL2SubspaceEmbeddingRCLike S U ε ↔ ∀ y : EuclideanSpace 𝕜 (Fin k),
      (1 - ε) * ‖U.toEuclideanLin y‖ ≤ ‖(S * U).toEuclideanLin y‖ ∧
        ‖(S * U).toEuclideanLin y‖ ≤ (1 + ε) * ‖U.toEuclideanLin y‖ := by
  rfl

theorem isL2SubspaceEmbeddingRCLike_real_iff {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ} {ε : ℝ} :
    IsL2SubspaceEmbeddingRCLike S U ε ↔ IsL2SubspaceEmbedding S U ε := by
  rfl

/-- Any squared-norm subspace embedding `S.IsSubspaceEmbedding (range U) ε` over `𝕜` is a
$(1 \pm \varepsilon)$ $\ell_2$-subspace embedding with zero loss in $\varepsilon$. -/
theorem IsSubspaceEmbedding.toIsL2SubspaceEmbeddingRCLike {𝕜 : Type*} [RCLike 𝕜] {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) 𝕜} {U : Matrix (Fin p) (Fin k) 𝕜} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε) :
    IsL2SubspaceEmbeddingRCLike S U ε := fun y ↦ by
  have h0 : 0 ≤ ε := hS.nonneg
  have h1 : ε < 1 := hS.lt_one
  have hmem : U.toEuclideanLin y ∈ LinearMap.range U.toEuclideanLin := LinearMap.mem_range_self _ y
  have hmul : (S * U).toEuclideanLin y = S.toEuclideanLin (U.toEuclideanLin y) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul]
  have hlo : 1 - ε ≤ Real.sqrt (1 - ε) := by
    rw [Real.le_sqrt (by linarith) (by linarith)]
    nlinarith
  have hhi : Real.sqrt (1 + ε) ≤ 1 + ε := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  exact ⟨(mul_le_mul_of_nonneg_right hlo (norm_nonneg _)).trans (hS.sqrt_mul_norm_le hmem),
    (hS.norm_le_sqrt_mul hmem).trans (mul_le_mul_of_nonneg_right hhi (norm_nonneg _))⟩

/-- Real specialization of `IsSubspaceEmbedding.toIsL2SubspaceEmbeddingRCLike`. -/
theorem IsSubspaceEmbedding.toIsL2SubspaceEmbedding {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ} {ε : ℝ}
    (hS : S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) ε) :
    IsL2SubspaceEmbedding S U ε :=
  IsSubspaceEmbedding.toIsL2SubspaceEmbeddingRCLike hS

/-- Converse bridge over `𝕜` from `IsL2SubspaceEmbeddingRCLike` to `Matrix.IsSubspaceEmbedding`. -/
theorem IsL2SubspaceEmbeddingRCLike.toIsSubspaceEmbedding {𝕜 : Type*} [RCLike 𝕜] {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) 𝕜} {U : Matrix (Fin p) (Fin k) 𝕜} {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε * (2 + ε) < 1) (hL2 : IsL2SubspaceEmbeddingRCLike S U ε) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) (ε * (2 + ε)) := by
  rw [Matrix.isSubspaceEmbedding_iff]
  refine ⟨by positivity, h1, ?_⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨hlo, hhi⟩ := hL2 y
  have hmul : (S * U).toEuclideanLin y = S.toEuclideanLin (U.toEuclideanLin y) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [hmul] at hlo hhi
  have hlo_sq := pow_le_pow_left₀ (mul_nonneg (by nlinarith) (norm_nonneg _)) hlo 2
  have hhi_sq := pow_le_pow_left₀ (norm_nonneg _) hhi 2
  have hnorm_sq : 0 ≤ ‖U.toEuclideanLin y‖ ^ 2 := sq_nonneg _
  exact ⟨by nlinarith, by nlinarith⟩

/-- Real converse bridge from `IsL2SubspaceEmbedding` to `Matrix.IsSubspaceEmbedding`. -/
theorem IsL2SubspaceEmbedding.toIsSubspaceEmbedding {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ} {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε * (2 + ε) < 1) (hL2 : IsL2SubspaceEmbedding S U ε) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) (ε * (2 + ε)) :=
  IsL2SubspaceEmbeddingRCLike.toIsSubspaceEmbedding h0 h1 hL2

/-- Specialization of `IsL2SubspaceEmbedding.toIsSubspaceEmbedding` under $3 \varepsilon < 1$. -/
theorem IsL2SubspaceEmbedding.toIsSubspaceEmbedding_of_three_mul_lt_one {s p k : ℕ}
    {S : Matrix (Fin s) (Fin p) ℝ} {U : Matrix (Fin p) (Fin k) ℝ} {ε : ℝ}
    (h0 : 0 ≤ ε) (h3 : 3 * ε < 1) (hL2 : IsL2SubspaceEmbedding S U ε) :
    S.IsSubspaceEmbedding (LinearMap.range U.toEuclideanLin) (ε * (2 + ε)) :=
  hL2.toIsSubspaceEmbedding h0 (by nlinarith)

/-- Column-orthonormal factorization $V = U R$ with `U.IsOrthonormalCols` ($U^\top U = I_k$). -/
def IsOrthonormalFactorization {m k : ℕ} (V U : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  V = U * R ∧ U.IsOrthonormalCols

theorem isOrthonormalFactorization_def {m k : ℕ} (V U : Matrix (Fin m) (Fin k) ℝ)
    (R : Matrix (Fin k) (Fin k) ℝ) :
    IsOrthonormalFactorization V U R ↔ V = U * R ∧ U.IsOrthonormalCols := by
  rfl

@[simp] theorem isOrthonormalFactorization_iff {m k : ℕ} {V U : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} :
    IsOrthonormalFactorization V U R ↔ V = U * R ∧ U.IsOrthonormalCols := by
  rfl

/-- Equivalent transpose-product form of `IsOrthonormalFactorization`. -/
theorem isOrthonormalFactorization_iff_transpose {m k : ℕ} {V U : Matrix (Fin m) (Fin k) ℝ}
    {R : Matrix (Fin k) (Fin k) ℝ} :
    IsOrthonormalFactorization V U R ↔ V = U * R ∧ Uᵀ * U = 1 := by
  rw [isOrthonormalFactorization_iff, Matrix.isOrthonormalCols_iff]

private lemma posDef_transpose_mul_self_of_mulVec_injective {m k : ℕ}
    {V : Matrix (Fin m) (Fin k) ℝ} (hV : Function.Injective V.mulVec) : (Vᵀ * V).PosDef := by
  have hHerm : (Vᵀ * V).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self V
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h0 : V *ᵥ x = 0 ↦ hx (hV (by simpa using h0)))
  have hdot : star x ⬝ᵥ (Vᵀ * V) *ᵥ x = ∑ j : Fin m, (V *ᵥ x) j ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (pow_two _).symm
  rw [hdot]
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- Every full-column-rank matrix $V$ admits an orthonormal factorization $V = U R$. -/
theorem exists_orthonormalFactorization_of_mulVec_injective {m k : ℕ}
    {V : Matrix (Fin m) (Fin k) ℝ} (hV : Function.Injective V.mulVec) :
    ∃ (U : Matrix (Fin m) (Fin k) ℝ) (R : Matrix (Fin k) (Fin k) ℝ),
      IsOrthonormalFactorization V U R := by
  have hPD : (Vᵀ * V).PosDef := posDef_transpose_mul_self_of_mulVec_injective hV
  let R : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (Vᵀ * V)
  have hsq : R * R = Vᵀ * V := CFC.sqrt_mul_sqrt_self (Vᵀ * V) hPD.posSemidef.nonneg
  have hRsymm : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Vᵀ * V))).isHermitian.eq
  have hdet : R.det ≠ 0 := fun h0 ↦ (lt_irrefl (0 : ℝ)) (by
    have hp := hPD.det_pos
    rwa [← hsq, Matrix.det_mul, h0, mul_zero] at hp)
  have hunit : IsUnit R.det := hdet.isUnit
  refine ⟨V * R⁻¹, R, ?_, Matrix.isOrthonormalCols_iff.mpr ?_⟩
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hunit, Matrix.mul_one]
  · have hinvT : (R⁻¹)ᵀ = R⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hRsymm]
    calc (V * R⁻¹)ᵀ * (V * R⁻¹) = (R⁻¹)ᵀ * (Vᵀ * V) * R⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by
          rw [hinvT, ← hsq]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul R hunit, Matrix.mul_nonsing_inv R hunit, Matrix.mul_one]

/-- If $V$ has injective `mulVec` and $V = U R$ with $U^\top U = I_k$, then `IsUnit R`. -/
theorem IsOrthonormalFactorization.isUnit_right {m k : ℕ}
    {V U : Matrix (Fin m) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hV : Function.Injective V.mulVec) (hF : IsOrthonormalFactorization V U R) : IsUnit R := by
  obtain ⟨hVUR, hUTU⟩ := isOrthonormalFactorization_iff_transpose.mp hF
  have hPD : (Vᵀ * V).PosDef := posDef_transpose_mul_self_of_mulVec_injective hV
  have hRR : Rᵀ * R = Vᵀ * V := by
    calc Rᵀ * R = Rᵀ * (Uᵀ * U) * R := by
          rw [hUTU, Matrix.mul_one]
      _ = Vᵀ * V := by
          simp only [hVUR, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdet : R.det ≠ 0 := fun h0 ↦ (lt_irrefl (0 : ℝ)) (by
    have hp := hPD.det_pos
    rwa [← hRR, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero] at hp)
  exact (Matrix.isUnit_iff_isUnit_det R).mpr hdet.isUnit

/-- If $V$ has injective `mulVec` and `IsOrthonormalFactorization V U R`, then $V$ and $U$ have
equal Euclidean column ranges. -/
theorem IsOrthonormalFactorization.range_eq {m k : ℕ}
    {V U : Matrix (Fin m) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hV : Function.Injective V.mulVec) (hF : IsOrthonormalFactorization V U R) :
    LinearMap.range V.toEuclideanLin = LinearMap.range U.toEuclideanLin := by
  obtain ⟨hVUR, -⟩ := isOrthonormalFactorization_iff.mp hF
  have hRdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp (hF.isUnit_right hV)
  have hU_eq : U = V * R⁻¹ := by
    rw [hVUR, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, rfl⟩
    refine ⟨R.toEuclideanLin y, ?_⟩
    rw [hVUR]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  · rintro _ ⟨y, rfl⟩
    refine ⟨R⁻¹.toEuclideanLin y, ?_⟩
    rw [hU_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Any two orthonormal column factorizations of full-column-rank $V$ have identical orthogonal
projectors $U_1 U_1^\top = U_2 U_2^\top$ and transpose Euclidean norms $\|U_1^\top v\|_2 =
\|U_2^\top v\|_2$. -/
theorem IsOrthonormalFactorization.proj_eq {m k : ℕ}
    {V U₁ U₂ : Matrix (Fin m) (Fin k) ℝ} {R₁ R₂ : Matrix (Fin k) (Fin k) ℝ}
    (hV : Function.Injective V.mulVec) (hF₁ : IsOrthonormalFactorization V U₁ R₁)
    (hF₂ : IsOrthonormalFactorization V U₂ R₂) :
    U₁ * U₁ᵀ = U₂ * U₂ᵀ ∧
      ∀ v : EuclideanSpace ℝ (Fin m), ‖U₁ᵀ.toEuclideanLin v‖ = ‖U₂ᵀ.toEuclideanLin v‖ := by
  obtain ⟨hV₁, hU₁⟩ := isOrthonormalFactorization_iff_transpose.mp hF₁
  obtain ⟨hV₂, hU₂_orth⟩ := isOrthonormalFactorization_iff_transpose.mp hF₂
  have hR₂det : IsUnit R₂.det := (Matrix.isUnit_iff_isUnit_det R₂).mp (hF₂.isUnit_right hV)
  let C : Matrix (Fin k) (Fin k) ℝ := R₁ * R₂⁻¹
  have hU₂ : U₂ = U₁ * C := by
    calc U₂ = U₂ * (R₂ * R₂⁻¹) := by
          rw [Matrix.mul_nonsing_inv R₂ hR₂det, Matrix.mul_one]
      _ = U₁ * C := by
          rw [← Matrix.mul_assoc, ← hV₂, hV₁, Matrix.mul_assoc]
  have hCTC : Cᵀ * C = 1 := by
    calc Cᵀ * C = Cᵀ * (U₁ᵀ * U₁) * C := by
          rw [hU₁, Matrix.mul_one]
      _ = U₂ᵀ * U₂ := by
          rw [hU₂]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := hU₂_orth
  have hproj : U₁ * U₁ᵀ = U₂ * U₂ᵀ := by
    symm
    calc U₂ * U₂ᵀ = U₁ * (C * Cᵀ) * U₁ᵀ := by
          rw [hU₂]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₁ * U₁ᵀ := by
          rw [mul_eq_one_comm.mp hCTC, Matrix.mul_one]
  refine ⟨hproj, fun v ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  have hnorm : ∀ U : Matrix (Fin m) (Fin k) ℝ,
      ‖Uᵀ.toEuclideanLin v‖ ^ 2 = ⟪v, (U * Uᵀ).toEuclideanLin v⟫ := fun U ↦ by
    rw [← real_inner_self_eq_norm_sq, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [Matrix.toEuclideanLin] using
      Matrix.inner_toEuclideanLin_toEuclideanLin Uᴴ (1 : Matrix (Fin k) (Fin k) ℝ) v
  rw [hnorm U₁, hnorm U₂, hproj]

/-! ### 3. SRFT Normalization Bridge and Oblivious Subspace Embedding Guarantees -/

/-- Unnormalized $p \times p$ discrete Fourier transform matrix with $(a, b)$-entry
$\exp(-2\pi i a b / p)$ of unit modulus. -/
def unnormalizedDFT (p : ℕ) : Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun a b ↦ Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (p : ℂ))

theorem unnormalizedDFT_def (p : ℕ) : unnormalizedDFT p = Matrix.of fun (a b : Fin p) ↦
    Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (p : ℂ)) := by
  rfl

@[simp] theorem unnormalizedDFT_apply (p : ℕ) (a b : Fin p) :
    unnormalizedDFT p a b =
      Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (b : ℂ) / (p : ℂ)) := by
  rfl

/-- Unweighted $0$–$1$ row-selection matrix $P_\iota \in \{0, 1\}^{s \times p}$ placing $1$ at
column $\iota_t$ in row $t$. -/
def rowSelector {s p : ℕ} (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (idx : Fin s → Fin p) :
    Matrix (Fin s) (Fin p) 𝕜 :=
  Matrix.of fun t i ↦ if i = idx t then 1 else 0

theorem rowSelector_def {s p : ℕ} (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (idx : Fin s → Fin p) :
    rowSelector 𝕜 idx = Matrix.of fun t i ↦ if i = idx t then 1 else 0 := by
  rfl

@[simp] theorem rowSelector_apply {s p : ℕ} (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (idx : Fin s → Fin p)
    (t : Fin s) (i : Fin p) : rowSelector 𝕜 idx t i = if i = idx t then 1 else 0 := by
  rfl

/-- Exact prefactor identity: with unnormalized DFT $H_{\mathrm{unnorm}} = \sqrt{p} F_p$ and $0$–$1$
row selector $P_\iota$, the isometric `Matrix.complexSRFT` equals
$s^{-1/2} P_\iota H_{\mathrm{unnorm}} D_\sigma$ (the $\sqrt{p}$ and $p^{-1/2}$ factors cancel). -/
theorem complexSRFT_eq_inv_sqrt_smul_unnormalizedDFT {p s : ℕ} [NeZero p]
    (ω : (Fin s → Fin p) × (Fin p → Bool)) :
    Matrix.complexSRFT p s ω = ((Real.sqrt s : ℂ)⁻¹) •
      (rowSelector ℂ ω.1 * unnormalizedDFT p * Matrix.rademacherDiag ω.2) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hprod : (((Real.sqrt ((p : ℝ) / (s : ℝ)) : ℝ) : ℂ)) * ((Real.sqrt p : ℂ)⁻¹) =
      (Real.sqrt s : ℂ)⁻¹ := by
    have hsqrt_ne : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    rw [Real.sqrt_div hp.le, Complex.ofReal_div]
    field_simp [hsqrt_ne]
  have hleft : Matrix.uniformRowSketch (𝕜 := ℂ) ω.1 * Matrix.dftMatrix p =
      ((Real.sqrt s : ℂ)⁻¹) • (rowSelector ℂ ω.1 * unnormalizedDFT p) := by
    ext t b
    simp only [Matrix.mul_apply, Matrix.uniformRowSketch_apply, Matrix.dftMatrix_apply,
      Matrix.smul_apply, rowSelector_apply, unnormalizedDFT_apply, Fintype.card_fin, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs
    · rw [one_mul, ← mul_assoc]
      exact congrArg (· * _) hprod
    · simp
  rw [Matrix.complexSRFT_def, Matrix.srftFromUnitary_def, hleft, Matrix.smul_mul]

/-- Real Hartley SRFT $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding guarantee for any $p \times
k$ matrix $U$ ($k \ge 1$) and arbitrary $\varepsilon, \delta \in (0, 1)$. -/
theorem probReal_realSRFT_isL2SubspaceEmbedding {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    (U : Matrix (Fin p) (Fin k) ℝ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hs : 96 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | IsL2SubspaceEmbedding (Matrix.realSRFT p s ω) U ε} :=
  (Matrix.probReal_realSRFT_isSubspaceEmbedding_range hk U hε0 hε1 hδ0 hδ1 hs).trans_le
    (measureReal_mono fun _ hω ↦ IsSubspaceEmbedding.toIsL2SubspaceEmbedding hω)

/-- Complex DFT SRFT $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding guarantee for any $p \times
k$ matrix $U$ ($k \ge 1$) and arbitrary $\varepsilon, \delta \in (0, 1)$. -/
theorem probReal_complexSRFT_isL2SubspaceEmbedding {p k s : ℕ} [NeZero p] (hk : 1 ≤ k)
    (U : Matrix (Fin p) (Fin k) ℂ) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hs : 48 * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (4 * (p : ℝ) / δ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | IsL2SubspaceEmbeddingRCLike (Matrix.complexSRFT p s ω) U ε} :=
  (Matrix.probReal_complexSRFT_isSubspaceEmbedding_range hk U hε0 hε1 hδ0 hδ1 hs).trans_le
    (measureReal_mono fun _ hω ↦ IsSubspaceEmbedding.toIsL2SubspaceEmbeddingRCLike hω)

/-- Polynomial-failure-probability Woodruff $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding
guarantee for `Matrix.realSRFT` ($p \ge 2$, $p^{-\gamma} \le \delta < 1$). -/
theorem probReal_realSRFT_isL2SubspaceEmbedding_of_poly_delta {p k s : ℕ} (hp : 2 ≤ p)
    (hk : 1 ≤ k) (U : Matrix (Fin p) (Fin k) ℝ) {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 96 * (γ + 3) * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (p : ℝ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | IsL2SubspaceEmbedding (Matrix.realSRFT p s ω) U ε} := by
  have : NeZero p := ⟨by omega⟩
  have hrank : Module.finrank ℝ (LinearMap.range U.toEuclideanLin) ≤ k :=
    U.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace])
  exact (Matrix.probReal_realSRFT_isSubspaceEmbedding_of_poly_delta hp hk hrank hε0 hε1 hδ0 hδ1
    hγ hδ_poly hs).trans_le
    (measureReal_mono fun _ hω ↦ IsSubspaceEmbedding.toIsL2SubspaceEmbedding hω)

/-- Polynomial-failure-probability Woodruff $(1 \pm \varepsilon)$ $\ell_2$-subspace embedding
guarantee for `Matrix.complexSRFT` ($p \ge 2$, $p^{-\gamma} \le \delta < 1$). -/
theorem probReal_complexSRFT_isL2SubspaceEmbedding_of_poly_delta {p k s : ℕ} (hp : 2 ≤ p)
    (hk : 1 ≤ k) (U : Matrix (Fin p) (Fin k) ℂ) {ε δ γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ : 0 < γ) (hδ_poly : (p : ℝ) ^ (-γ) ≤ δ)
    (hs : 48 * (γ + 3) * ε⁻¹ ^ 2 * ((k : ℝ) + Real.log (p : ℝ)) *
      Real.log (8 * (k : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ < (Matrix.srftMeasure (Fin p) s).real
      {ω | IsL2SubspaceEmbeddingRCLike (Matrix.complexSRFT p s ω) U ε} := by
  have : NeZero p := ⟨by omega⟩
  have hrank : Module.finrank ℂ (LinearMap.range U.toEuclideanLin) ≤ k :=
    U.toEuclideanLin.finrank_range_le.trans_eq (by simp [finrank_euclideanSpace])
  exact (Matrix.probReal_complexSRFT_isSubspaceEmbedding_of_poly_delta hp hk hrank hε0 hε1 hδ0 hδ1
    hγ hδ_poly hs).trans_le
    (measureReal_mono fun _ hω ↦ IsSubspaceEmbedding.toIsL2SubspaceEmbeddingRCLike hω)

/-- Concrete non-degenerate `Fin 2` witness jointly inhabiting `IsLanczosTridiagDecomp`,
`IsOrthonormalFactorization`, and `probReal_realSRFT_isL2SubspaceEmbedding_of_poly_delta`. -/
theorem exists_lanczosSubspace_witness_fin_two :
    ∃ (G : Matrix (Fin 2) (Fin 2) ℝ) (V U : Matrix (Fin 2) (Fin 1) ℝ)
      (R T : Matrix (Fin 1) (Fin 1) ℝ) (s : ℕ),
      G ≠ 0 ∧ IsLanczosTridiagDecomp G U T ∧ IsOrthonormalFactorization V U R ∧
        1 / 2 < (Matrix.srftMeasure (Fin 2) s).real
          {ω | IsL2SubspaceEmbedding (Matrix.realSRFT 2 s ω) U (1 / 2)} := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 0]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let R : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let T : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  have hG_ne : G ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M ↦ M 0 0) h0
    simp [G] at h00
  have hUTU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [U, Matrix.mul_apply]
  have hLanczos : IsLanczosTridiagDecomp G U T := by
    refine ⟨Matrix.isSymm_diagonal _, hUTU, ?_, ?_, ?_⟩
    · ext i j
      fin_cases i
      fin_cases j
      rfl
    · refine Matrix.isTridiagonal_iff.mpr fun i j hij ↦ ?_
      fin_cases i
      fin_cases j
      omega
    · ext i j
      fin_cases i
      fin_cases j
      simp [G, U, T, Matrix.mul_apply]
  have hQR : IsOrthonormalFactorization V U R := by
    refine isOrthonormalFactorization_iff_transpose.mpr ⟨?_, hUTU⟩
    ext i j
    fin_cases j
    fin_cases i
    · simp [V, U, R, Matrix.mul_apply]
    · simp [V, U, R, Matrix.mul_apply]
  set B : ℝ := 96 * ((1 : ℝ) + 3) * (1 / 2 : ℝ)⁻¹ ^ 2 *
    (((1 : ℕ) : ℝ) + Real.log ((2 : ℕ) : ℝ)) * Real.log (8 * ((1 : ℕ) : ℝ) / (1 / 2))
  let s : ℕ := Nat.ceil B
  have hpoly : ((2 : ℕ) : ℝ) ^ (-(1 : ℝ)) ≤ (1 / 2 : ℝ) := by
    rw [Nat.cast_ofNat, Real.rpow_neg_one]
    norm_num
  have hprob := probReal_realSRFT_isL2SubspaceEmbedding_of_poly_delta (s := s) (by omega)
    (by omega) U (ε := 1 / 2) (δ := 1 / 2) (γ := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) zero_lt_one hpoly (Nat.le_ceil B)
  exact ⟨G, V, U, R, T, s, hG_ne, hLanczos, hQR, by linarith⟩

end Papers.arxiv_2409_15008
