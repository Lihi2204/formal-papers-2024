module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.GameDefs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Kohn–Serfaty Frame Comparison and Multi-Dimensional Step Estimates

Orthonormal extension, trace identity for the normal projection `(I - e₀ ⊗ e₀) A`, eigenvector
frame construction on `p⊥`, Kohn–Serfaty frame-comparison lemma (`lem:kohn` for `d = 2` and
general `1 ≤ d`), and greedy sign-selection estimates for `arXiv:2403.00358`, under standard Lean
axioms.

## Main declarations

* `spaceHess_isSymm`: symmetry of the Hessian matrix `spaceHess φ x t`.
* `trace_proj_sub_sum_orthonormal`: exact defect `Tr((I - e₀ ⊗ e₀) A) - ∑ ⟪v j, A (v j)⟫`.
* `exists_eigenframe_orthogonal`: orthonormal eigenvector frame of `A` on `(ℝ ∙ ξ)ᗮ`.
* `lem_kohn_general`: multi-dimensional Kohn–Serfaty comparison for all `1 ≤ d`.
* `lem_kohn`: planar `C³` Kohn–Serfaty lemma (`0_main.tex:1954-1968`).
* `exists_subsol_taylor_step`: greedy `J_big` / `J_small` choice for `barU_vis_ineq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Filter Matrix Metric Set Topology
open scoped MatrixOrder RealInnerProductSpace

/-! ### Orthonormal Frame Extension, Trace Identity, and Orthogonal Eigenframes -/

/-- The spatial Hessian matrix `spaceHess φ x t` of a smooth function is symmetric. -/
theorem spaceHess_isSymm {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hφ : ContDiff ℝ ⊤ (Function.uncurry φ)) (x₀ : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ) :
    (spaceHess φ x₀ t₀).IsSymm := by
  have hx : ContDiff ℝ 2 (fun y ↦ φ y t₀) :=
    (hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hlin : (Matrix.toEuclideanLin (𝕜 := ℝ) (spaceHess φ x₀ t₀)).IsSymmetric := by
    intro u v
    change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x₀ t₀) u, v⟫ =
      ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) (spaceHess φ x₀ t₀) v⟫
    rw [spaceHess_def, (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply,
      TauCeti.inner_hessianOperator_left, real_inner_comm, TauCeti.inner_hessianOperator_left]
    exact (hx.contDiffAt.isSymmSndFDerivAt (𝕜 := ℝ) (n := 2) (by simp)).eq u v
  exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hlin)

/-- Completing an orthonormal `(d - 1)`-frame `v` in `ℝ^d` (`1 ≤ d`) by a unit vector `w`
orthogonal to every `v j` to form an orthonormal basis `b` on `Option (Fin (d - 1))`. -/
theorem exists_orthonormalBasis_compl {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) :
    ∃ b : OrthonormalBasis (Option (Fin (d - 1))) ℝ (EuclideanSpace ℝ (Fin d)),
      (∀ j : Fin (d - 1), b (some j) = v j) ∧ ‖b none‖ = 1 ∧
        (∀ j : Fin (d - 1), ⟪b none, v j⟫ = 0) := by
  let v₀ : Option (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun o ↦ match o with
    | none => 0
    | some j => v j
  let s : Set (Option (Fin (d - 1))) := Set.range some
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Fintype.card (Option (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_option, Fintype.card_fin]
    omega
  have hsv : Orthonormal ℝ (s.domRestrict v₀) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    rcases Set.mem_range.mp ha with ⟨ia, hia⟩
    rcases Set.mem_range.mp hb with ⟨ib, hib⟩
    subst hia; subst hib
    simp only [Set.domRestrict_apply, v₀]
    rw [orthonormal_iff_ite.mp hv ia ib]
    simp
  obtain ⟨b, hb⟩ := hsv.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, fun j ↦ hb (some j) ⟨j, rfl⟩, b.orthonormal.1 none, fun j ↦ ?_⟩
  have hbj : b (some j) = v j := hb (some j) ⟨j, rfl⟩
  rw [← hbj]
  exact b.orthonormal.2 (by simp)

/-- Matrix trace equals the sum of diagonal inner products along any orthonormal basis. -/
theorem matrix_trace_eq_sum_orthonormalBasis {d : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin d))) (A : Matrix (Fin d) (Fin d) ℝ) :
    A.trace = ∑ i : ι, ⟪b i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (b i)⟫ := by
  classical
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have htr_e : A.trace = ∑ k : Fin d, ⟪e k, Matrix.toEuclideanCLM (𝕜 := ℝ) A (e k)⟫ := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [e, Matrix.diag_apply, EuclideanSpace.basisFun_apply,
      Matrix.toEuclideanCLM_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]
    simp [PiLp.single_apply]
  have h1 := LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin A) e
  have h2 := LinearMap.trace_eq_sum_inner (Matrix.toEuclideanLin A) b
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanLin A) =
    ∑ k : Fin d, ⟪e k, Matrix.toEuclideanCLM (𝕜 := ℝ) A (e k)⟫ at h1
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (Matrix.toEuclideanLin A) =
    ∑ i : ι, ⟪b i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (b i)⟫ at h2
  linarith [htr_e, h1, h2]

/-- Trace identity `((vecMulVec e e) * A).trace = ⟪e, A e⟫` for symmetric `A`. -/
theorem trace_vecMulVec_mul {d : ℕ} (e : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (Matrix.vecMulVec e.ofLp e.ofLp * A).trace = ⟪e, Matrix.toEuclideanCLM (𝕜 := ℝ) A e⟫ := by
  rw [Matrix.trace_mul_comm, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Matrix.toEuclideanCLM_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct]
  calc ∑ i : Fin d, ∑ k : Fin d, A i k * (e.ofLp k * e.ofLp i)
      = ∑ k : Fin d, ∑ i : Fin d, A k i * (e.ofLp k * e.ofLp i) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hA.apply i k]
    _ = ∑ k : Fin d, e.ofLp k * ∑ i : Fin d, A k i * e.ofLp i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ k : Fin d, (Matrix.mulVec A e.ofLp k) * e.ofLp k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_comm, Matrix.mulVec, dotProduct]

/-- Exact defect between `-mcfOp p A` (projected trace) and `∑ j, ⟪v j, A (v j)⟫`. -/
theorem trace_proj_sub_sum_orthonormal {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hwv : ∀ j, ⟪w, v j⟫ = 0)
    (e₀ : EuclideanSpace ℝ (Fin d)) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ((1 - Matrix.vecMulVec e₀.ofLp e₀.ofLp) * A).trace -
        ∑ j : Fin (d - 1), ⟪v j, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ =
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫ - ⟪e₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀⟫ := by
  let b₀ : Option (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun o ↦ match o with
    | none => w
    | some j => v j
  have hb₀ : Orthonormal ℝ b₀ := by
    rw [orthonormal_iff_ite]
    rintro (_ | i) (_ | j)
    · simp [b₀, hw]
    · simp [b₀, hwv j]
    · simp [b₀, real_inner_comm, hwv i]
    · simp only [b₀, Option.some.injEq]
      exact orthonormal_iff_ite.mp hv i j
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Fintype.card (Option (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_option, Fintype.card_fin]
    omega
  have h_univ : Orthonormal ℝ (Set.univ.domRestrict b₀) :=
    hb₀.comp Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := h_univ.exists_orthonormalBasis_extension_of_card_eq hcard
  have htr := matrix_trace_eq_sum_orthonormalBasis b A
  have hb_sum : (∑ o : Option (Fin (d - 1)), ⟪b o, Matrix.toEuclideanCLM (𝕜 := ℝ) A (b o)⟫) =
      ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫ +
        ∑ j : Fin (d - 1), ⟪v j, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ := by
    rw [Fintype.sum_option]
    have hnone : b none = w := hb none trivial
    have hsome : ∀ j : Fin (d - 1), b (some j) = v j := fun j ↦ hb (some j) trivial
    simp [hnone, hsome]
  have htr_sub : ((1 - Matrix.vecMulVec e₀.ofLp e₀.ofLp) * A).trace =
      A.trace - (Matrix.vecMulVec e₀.ofLp e₀.ofLp * A).trace := by
    rw [sub_mul, one_mul, Matrix.trace_sub]
  rw [htr_sub, htr, hb_sum, trace_vecMulVec_mul e₀ hA]
  ring

/-- Existence of an orthonormal eigenvector `(d - 1)`-frame `v` of a symmetric matrix `A`
orthogonal to a given unit vector `ξ` (so cross terms `⟪v i, A (v j)⟫` vanish for `i ≠ j`). -/
theorem exists_eigenframe_orthogonal {d : ℕ} (hd : 1 ≤ d) (ξ : EuclideanSpace ℝ (Fin d))
    (hξ : ‖ξ‖ = 1) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∃ v : Fin (d - 1) → EuclideanSpace ℝ (Fin d),
      Orthonormal ℝ v ∧ (∀ j, ⟪ξ, v j⟫ = 0) ∧
        (∀ i j, i ≠ j → ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ = 0) := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (ℝ ∙ ξ)ᗮ
  have hξ0 : ξ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hξ; norm_num at hξ
  have hfin : Module.finrank ℝ K = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ξ)
    have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hspan : Module.finrank ℝ (ℝ ∙ ξ) = 1 := finrank_span_singleton hξ0
    change Module.finrank ℝ (ℝ ∙ ξ)ᗮ = d - 1
    omega
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let TK : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ T.toLinearMap ∘ₗ K.subtype
  have hT_symm : ∀ u w, ⟪T u, w⟫ = ⟪u, T w⟫ := fun u w ↦ by
    change ⟪Matrix.toEuclideanLin A u, w⟫ = ⟪u, Matrix.toEuclideanLin A w⟫
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA) u w
  have hTK_symm : TK.IsSymmetric := by
    rintro ⟨u, hu⟩ ⟨w, hw⟩
    change ⟪K.orthogonalProjectionOnto (T u), (⟨w, hw⟩ : K)⟫ =
      ⟪(⟨u, hu⟩ : K), K.orthogonalProjectionOnto (T w)⟫
    rw [K.inner_orthogonalProjectionOnto_eq_of_mem_right ⟨w, hw⟩ (T u),
      K.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨u, hu⟩ (T w)]
    exact hT_symm u w
  let B := hTK_symm.eigenvectorBasis hfin
  let v : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (B j : EuclideanSpace ℝ (Fin d))
  refine ⟨v, ?_, fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [orthonormal_iff_ite]
    intro i j
    exact orthonormal_iff_ite.mp B.orthonormal i j
  · have hj : v j ∈ (ℝ ∙ ξ)ᗮ := (B j).2
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hj
  · have h_eig := hTK_symm.apply_eigenvectorBasis hfin j
    have h_inner_K : ⟪(B i : K), TK (B j)⟫ = 0 := by
      rw [h_eig, inner_smul_right]
      have hbi_j : ⟪B i, B j⟫ = 0 := B.orthonormal.2 hij
      rw [hbi_j, mul_zero]
    change ⟪B i, K.orthogonalProjectionOnto (T (v j))⟫ = 0 at h_inner_K
    rwa [K.inner_orthogonalProjectionOnto_eq_of_mem_left (B i) (T (v j))] at h_inner_K

/-! ### Kohn–Serfaty Lemma (`lem:kohn` for `d = 2` and General `1 ≤ d`) -/

private lemma norm_sub_le_sqrt_two_sum_inner {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ = 1) (hwv : ∀ j, ⟪w, v j⟫ = 0)
    {e₀ : EuclideanSpace ℝ (Fin d)} (he₀ : ‖e₀‖ = 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ‖s • w - e₀‖ ≤ Real.sqrt 2 * ∑ j : Fin (d - 1), |⟪e₀, v j⟫| := by
  let s : ℝ := if 0 ≤ ⟪e₀, w⟫ then 1 else -1
  have hs : s = 1 ∨ s = -1 := by by_cases h : 0 ≤ ⟪e₀, w⟫ <;> simp [s, h]
  have hs_sq : s ^ 2 = 1 := by rcases hs with h1 | h1 <;> rw [h1] <;> norm_num
  have hinner_ge : 0 ≤ ⟪e₀, s • w⟫ := by
    rw [inner_smul_right]
    by_cases h : 0 ≤ ⟪e₀, w⟫
    · simp [s, h]
    · simp only [s, h, ↓reduceIte]
      linarith [not_le.mp h]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) =
      Fintype.card (Option (Fin (d - 1))) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_option, Fintype.card_fin]
    omega
  let b₀ : Option (Fin (d - 1)) → EuclideanSpace ℝ (Fin d) := fun o ↦ match o with
    | none => s • w
    | some j => v j
  have hb₀ : Orthonormal ℝ b₀ := by
    rw [orthonormal_iff_ite]
    rintro (_ | i) (_ | j)
    · have hs1 : ‖s • w‖ = 1 := by
        rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
        rcases hs with h1 | h1 <;> simp [h1]
      simp [b₀, hs1]
    · simp [b₀, inner_smul_left, hwv j]
    · simp [b₀, inner_smul_right, real_inner_comm, hwv i]
    · simp only [b₀, Option.some.injEq]
      exact orthonormal_iff_ite.mp hv i j
  have h_univ : Orthonormal ℝ (Set.univ.domRestrict b₀) :=
    hb₀.comp Subtype.val Subtype.val_injective
  obtain ⟨b, hb⟩ := h_univ.exists_orthonormalBasis_extension_of_card_eq hcard
  have hparseval := b.sum_sq_norm_inner_right e₀
  rw [he₀, one_pow, Fintype.sum_option] at hparseval
  have hinner_sq : ⟪e₀, s • w⟫ ^ 2 + ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 = 1 := by
    have hnone : b none = s • w := hb none trivial
    have hsome : ∀ j : Fin (d - 1), b (some j) = v j := fun j ↦ hb (some j) trivial
    have h1 : ‖⟪b none, e₀⟫‖ ^ 2 = ⟪e₀, s • w⟫ ^ 2 := by
      rw [real_inner_comm]
      simp [hnone, Real.norm_eq_abs]
    have h2 : (∑ j : Fin (d - 1), ‖⟪b (some j), e₀⟫‖ ^ 2) =
        ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm]
      simp [hsome j, Real.norm_eq_abs]
    linarith [hparseval]
  have hinner_le1 : ⟪e₀, s • w⟫ ≤ 1 := by
    have hsum_nn : 0 ≤ ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (⟪e₀, v j⟫)
    have hsq : ⟪e₀, s • w⟫ ^ 2 ≤ 1 := by linarith
    nlinarith
  have hdiff_sq : ‖s • w - e₀‖ ^ 2 ≤ 2 * ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 := by
    have hsw : ‖s • w‖ = 1 := by
      rw [norm_smul, hw, mul_one, Real.norm_eq_abs]
      rcases hs with h1 | h1 <;> simp [h1]
    rw [norm_sub_sq_real, hsw, he₀, one_pow]
    rw [real_inner_comm (s • w) e₀ |>.symm]
    have hfactor : 1 - ⟪e₀, s • w⟫ ≤ 1 - ⟪e₀, s • w⟫ ^ 2 := by
      nlinarith
    linarith
  have hsum_sq : ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 ≤ (∑ j : Fin (d - 1), |⟪e₀, v j⟫|) ^ 2 := by
    have h1 : ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 = ∑ j : Fin (d - 1), |⟪e₀, v j⟫| ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨s, hs, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2)
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg (⟪e₀, v j⟫)))]
  refine Real.sqrt_le_sqrt ?_
  calc ‖s • w - e₀‖ ^ 2 ≤ 2 * ∑ j : Fin (d - 1), ⟪e₀, v j⟫ ^ 2 := hdiff_sq
    _ ≤ 2 * (∑ j : Fin (d - 1), |⟪e₀, v j⟫|) ^ 2 := mul_le_mul_of_nonneg_left hsum_sq zero_le_two
    _ = (Real.sqrt 2 * ∑ j : Fin (d - 1), |⟪e₀, v j⟫|) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]

private lemma trace_proj_sub_abs_le {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {M : ℝ} (hM : ∀ u w, |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫| ≤ M * ‖u‖ * ‖w‖) :
    |((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * A).trace -
        ∑ j : Fin (d - 1), ⟪v j, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫| ≤
      2 * Real.sqrt 2 * M * (∑ j : Fin (d - 1), |⟪p, v j⟫|) / ‖p‖ := by
  obtain ⟨b, _, hw_norm, hwv⟩ := exists_orthonormalBasis_compl hd hv
  set w := b none
  set e₀ := ‖p‖⁻¹ • p
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, norm_inv, hp_pos.ne']
  obtain ⟨s, hs, hsw_bd⟩ := norm_sub_le_sqrt_two_sum_inner hd hv hw_norm hwv he₀
  have hw' : ‖s • w‖ = 1 := by
    rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  have hwv' : ∀ j, ⟪s • w, v j⟫ = 0 := fun j ↦ by rw [inner_smul_left, hwv j, mul_zero]
  have hdef := trace_proj_sub_sum_orthonormal hd hv hw' hwv' e₀ hA
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hT_symm : ∀ u w₁, ⟪T u, w₁⟫ = ⟪u, T w₁⟫ := fun u w₁ ↦ by
    change ⟪Matrix.toEuclideanLin A u, w₁⟫ = ⟪u, Matrix.toEuclideanLin A w₁⟫
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA) u w₁
  have hid : ⟪s • w, T (s • w)⟫ - ⟪e₀, T e₀⟫ =
      ⟪s • w - e₀, T (s • w)⟫ + ⟪e₀, T (s • w - e₀)⟫ := by
    have h1 : ⟪s • w - e₀, T (s • w)⟫ = ⟪s • w, T (s • w)⟫ - ⟪e₀, T (s • w)⟫ := inner_sub_left _ _ _
    have h2 : ⟪e₀, T (s • w - e₀)⟫ = ⟪e₀, T (s • w)⟫ - ⟪e₀, T e₀⟫ := by
      rw [map_sub, inner_sub_right]
    have h3 : ⟪e₀, T (s • w)⟫ = ⟪s • w, T e₀⟫ := by
      rw [← hT_symm, real_inner_comm]
    linarith
  have hbd1 : |⟪s • w - e₀, T (s • w)⟫| ≤ M * ‖s • w - e₀‖ := by
    simpa [hw'] using hM (s • w - e₀) (s • w)
  have hbd2 : |⟪e₀, T (s • w - e₀)⟫| ≤ M * ‖s • w - e₀‖ := by
    simpa [he₀, mul_one] using hM e₀ (s • w - e₀)
  have hM_nonneg : 0 ≤ M := by
    have h0 := hM e₀ e₀
    rw [he₀, mul_one, mul_one] at h0
    exact (abs_nonneg _).trans h0
  have hsum_eq : ∑ j : Fin (d - 1), |⟪e₀, v j⟫| = (∑ j : Fin (d - 1), |⟪p, v j⟫|) / ‖p‖ := by
    have hterm : ∀ j : Fin (d - 1), |⟪e₀, v j⟫| = |⟪p, v j⟫| / ‖p‖ := fun j ↦ by
      rw [show e₀ = ‖p‖⁻¹ • p from rfl, inner_smul_left, RCLike.conj_to_real, abs_mul,
        abs_inv, abs_of_pos hp_pos, inv_mul_eq_div]
    simp_rw [hterm, ← Finset.sum_div]
  rw [hdef, hid]
  calc |⟪s • w - e₀, T (s • w)⟫ + ⟪e₀, T (s • w - e₀)⟫|
      ≤ |⟪s • w - e₀, T (s • w)⟫| + |⟪e₀, T (s • w - e₀)⟫| := abs_add_le _ _
    _ ≤ M * ‖s • w - e₀‖ + M * ‖s • w - e₀‖ := add_le_add hbd1 hbd2
    _ = 2 * M * ‖s • w - e₀‖ := by ring
    _ ≤ 2 * M * (Real.sqrt 2 * ∑ j : Fin (d - 1), |⟪e₀, v j⟫|) :=
        mul_le_mul_of_nonneg_left hsw_bd (by positivity)
    _ = 2 * Real.sqrt 2 * M * (∑ j : Fin (d - 1), |⟪p, v j⟫|) / ‖p‖ := by
        rw [hsum_eq]; ring

private lemma sum_abs_inner_orthonormal_le {d : ℕ}
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v)
    (p : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin (d - 1), |⟪p, v j⟫| ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) * ‖p‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin (d - 1)))
    (fun _ ↦ (1 : ℝ)) (fun j ↦ |⟪p, v j⟫|)
  have h1 : ∑ j : Fin (d - 1), (1 : ℝ) * |⟪p, v j⟫| = ∑ j : Fin (d - 1), |⟪p, v j⟫| := by simp
  have hcard : √(∑ _j : Fin (d - 1), (1 : ℝ) ^ 2) = Real.sqrt ((d - 1 : ℕ) : ℝ) := by simp
  have hbes : ∑ j : Fin (d - 1), |⟪p, v j⟫| ^ 2 ≤ ‖p‖ ^ 2 := by
    have hsq : ∑ j : Fin (d - 1), |⟪p, v j⟫| ^ 2 = ∑ j : Fin (d - 1), ‖⟪v j, p⟫‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.norm_eq_abs, real_inner_comm]
    rw [hsq]
    exact Orthonormal.sum_inner_products_le p hv
  rw [h1, hcard] at hcs
  have hsqrt : √(∑ j : Fin (d - 1), |⟪p, v j⟫| ^ 2) ≤ ‖p‖ := by
    calc √(∑ j : Fin (d - 1), |⟪p, v j⟫| ^ 2) ≤ √(‖p‖ ^ 2) := Real.sqrt_le_sqrt hbes
      _ = ‖p‖ := Real.sqrt_sq (norm_nonneg p)
  exact hcs.trans (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _))

/-- Multi-dimensional Kohn–Serfaty comparison lemma (`1 ≤ d`, `0_main.tex:1954-1968`):
for any nonzero `p`, symmetric matrix `A` with operator bound `M ≥ 0`, `ε ≥ 0`, and orthonormal
`(d - 1)`-frame `v`, setting `C₁ = 2 √2 √(d - 1) M` and `C₂ = 4 √2 √(d - 1) M²` gives
zero-error domination when `√2 ∑ |⟪p, v j⟫| ≥ C₁ ε`, and `C₂ ε³ / ‖p‖` error otherwise. -/
theorem lem_kohn_general {d : ℕ} (hd : 1 ≤ d) {p : EuclideanSpace ℝ (Fin d)} (hp : p ≠ 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ u w, |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫| ≤ M * ‖u‖ * ‖w‖)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) :
    let C₁ := 2 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M
    let C₂ := 4 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2
    let S := ∑ j : Fin (d - 1), |⟪p, v j⟫|
    let proj := ∑ j : Fin (d - 1), ⟪v j, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫
    (C₁ * ε ≤ Real.sqrt 2 * S →
      ε ^ 2 * (-mcfOp p A) ≤ Real.sqrt 2 * ε * S + ε ^ 2 * proj) ∧
    (Real.sqrt 2 * S ≤ C₁ * ε →
      ε ^ 2 * (-mcfOp p A) - C₂ * ε ^ 3 / ‖p‖ ≤ Real.sqrt 2 * ε * S + ε ^ 2 * proj) := by
  intro C₁ C₂ S proj
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hmcf : -mcfOp p A =
      ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * A).trace := by
    rw [mcfOp_eq_unit hp, neg_neg]
  have herr := trace_proj_sub_abs_le hd hv hp hA hM
  have herr' : -mcfOp p A - proj ≤ 2 * Real.sqrt 2 * M * S / ‖p‖ := by
    rw [hmcf]
    exact (abs_le.mp herr).2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  constructor
  · intro hbig
    rcases eq_or_lt_of_le hM_nonneg with rfl | hM_pos
    · have herr0 : -mcfOp p A - proj ≤ 0 := by simpa using herr'
      have h1 : ε ^ 2 * (-mcfOp p A - proj) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) herr0
      nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hε) hS_nonneg]
    · by_cases hd1 : d = 1
      · subst hd1
        have hS0 : S = 0 := by simp [S]
        have herr0 : -mcfOp p A - proj ≤ 0 := by simpa [hS0] using herr'
        rw [hS0, mul_zero, zero_add]
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
      · have hd_gt : 0 < ((d - 1 : ℕ) : ℝ) := by
          norm_cast; omega
        have hsqrt_d : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd_gt
        have hS_le := sum_abs_inner_orthonormal_le hv p
        have hp_ge : 2 * M * ε ≤ ‖p‖ := by
          have h1 : C₁ * ε ≤ Real.sqrt 2 * (Real.sqrt ((d - 1 : ℕ) : ℝ) * ‖p‖) :=
            hbig.trans (mul_le_mul_of_nonneg_left hS_le (Real.sqrt_nonneg 2))
          have hfac : 0 < Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) := by positivity
          have h2 : (Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)) * (2 * M * ε) ≤
              (Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)) * ‖p‖ := by
            simpa only [C₁, mul_assoc] using by linarith
          exact le_of_mul_le_mul_left h2 hfac
        have hcoeff : 2 * Real.sqrt 2 * M * ε ≤ Real.sqrt 2 * ‖p‖ := by
          nlinarith [Real.sqrt_nonneg 2]
        have hdiv : 2 * Real.sqrt 2 * M * ε / ‖p‖ ≤ Real.sqrt 2 :=
          (div_le_iff₀ hp_pos).mpr hcoeff
        have herr_mul : ε ^ 2 * (-mcfOp p A - proj) ≤ 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ := by
          calc ε ^ 2 * (-mcfOp p A - proj) ≤ ε ^ 2 * (2 * Real.sqrt 2 * M * S / ‖p‖) :=
                mul_le_mul_of_nonneg_left herr' (sq_nonneg ε)
            _ = 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ := by ring
        have herr_final : 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ ≤ Real.sqrt 2 * ε * S := by
          rw [show 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ =
            (2 * Real.sqrt 2 * M * ε / ‖p‖) * (ε * S) by ring,
            show Real.sqrt 2 * ε * S = Real.sqrt 2 * (ε * S) by ring]
          exact mul_le_mul_of_nonneg_right hdiv (mul_nonneg hε hS_nonneg)
        linarith
  · intro hsmall
    have hS_bd : S ≤ 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M * ε := by
      have h2 : Real.sqrt 2 * S ≤ Real.sqrt 2 * (2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M * ε) := by
        simpa only [C₁] using by linarith
      exact le_of_mul_le_mul_left h2 (Real.sqrt_pos.mpr zero_lt_two)
    have herr_mul : ε ^ 2 * (-mcfOp p A - proj) ≤ 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ := by
      calc ε ^ 2 * (-mcfOp p A - proj) ≤ ε ^ 2 * (2 * Real.sqrt 2 * M * S / ‖p‖) :=
            mul_le_mul_of_nonneg_left herr' (sq_nonneg ε)
        _ = 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ := by ring
    have herr_bd : 2 * Real.sqrt 2 * M * ε ^ 2 * S / ‖p‖ ≤ C₂ * ε ^ 3 / ‖p‖ := by
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      calc 2 * Real.sqrt 2 * M * ε ^ 2 * S
          ≤ 2 * Real.sqrt 2 * M * ε ^ 2 * (2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M * ε) :=
            mul_le_mul_of_nonneg_left hS_bd (by positivity)
        _ = C₂ * ε ^ 3 := by simp only [C₂]; ring
    have hterm1 : 0 ≤ Real.sqrt 2 * ε * S := by positivity
    linarith

/-- Planar `C³` Kohn–Serfaty lemma (`lem:kohn`, `0_main.tex:1954-1968`): for `ϕ ∈ C³(ℝ²)`, compact
`K`, `x ∈ K` with `∇ϕ(x) ≠ 0`, `ε ≥ 0`, and unit `v`, constants `C₁, C₂` depend only on `(ϕ, K)`
and satisfy the two Kohn–Serfaty bounds with `∇⊥ϕ / |∇ϕ|`. -/
theorem lem_kohn {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiff ℝ 3 φ)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ x ∈ K, gradient φ x ≠ 0 → ∀ ε : ℝ, 0 ≤ ε →
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 →
        let p := gradient φ x
        let A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (TauCeti.hessianOperator φ x)
        let n_perp := ‖p‖⁻¹ • perp2 p
        let rhs := ⟪n_perp, Matrix.toEuclideanCLM (𝕜 := ℝ) A n_perp⟫
        (C₁ * ε ≤ Real.sqrt 2 * |⟪p, v⟫| →
          ε ^ 2 * rhs ≤ Real.sqrt 2 * ε * |⟪p, v⟫| +
            ε ^ 2 * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫) ∧
        (Real.sqrt 2 * |⟪p, v⟫| ≤ C₁ * ε →
          ε ^ 2 * rhs - C₂ * ε ^ 3 / ‖p‖ ≤
            Real.sqrt 2 * ε * |⟪p, v⟫| + ε ^ 2 * ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫) := by
  have hhess_cont : Continuous (fun y ↦ TauCeti.hessianOperator φ y) :=
    (hφ.contDiff_hessianOperator (m := 1) (by norm_num)).continuous
  obtain ⟨M, hM_bd⟩ := (hK.image (continuous_norm.comp hhess_cont)).bddAbove
  have hM_nonneg : 0 ≤ max M 0 := le_max_right M 0
  refine ⟨2 * Real.sqrt 2 * max M 0, 4 * Real.sqrt 2 * (max M 0) ^ 2,
    by positivity, by positivity, fun x hxK hp ε hε v hv ↦ ?_⟩
  set p := gradient φ x
  set T := TauCeti.hessianOperator φ x
  set A := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T
  have hA_symm : A.IsSymm := by
    have hsym : ∀ u w, ⟪T u, w⟫ = ⟪u, T w⟫ := fun u w ↦ by
      dsimp only [T]
      rw [TauCeti.inner_hessianOperator_left, real_inner_comm, TauCeti.inner_hessianOperator_left]
      exact ((hφ.of_le (by norm_num)).contDiffAt.isSymmSndFDerivAt
        (𝕜 := ℝ) (n := 2) (by simp)).eq u w
    have hlin : (Matrix.toEuclideanLin (𝕜 := ℝ) A).IsSymmetric := by
      intro u w
      change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, w⟫ = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫
      rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A = T from
        (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply T]
      exact hsym u w
    exact Matrix.isHermitian_iff_isSymm.mp (Matrix.isSymmetric_toEuclideanLin_iff.mp hlin)
  have hM_op : ∀ u w, |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫| ≤ max M 0 * ‖u‖ * ‖w‖ := by
    intro u w
    have hTM : ‖T‖ ≤ max M 0 := (hM_bd ⟨x, hxK, rfl⟩).trans (le_max_left M 0)
    rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A = T from
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply T]
    calc |⟪u, T w⟫| ≤ ‖u‖ * ‖T w‖ := abs_real_inner_le_norm u (T w)
      _ ≤ ‖u‖ * (‖T‖ * ‖w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w) (norm_nonneg u)
      _ ≤ ‖u‖ * (max M 0 * ‖w‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTM (norm_nonneg w)) (norm_nonneg u)
      _ = max M 0 * ‖u‖ * ‖w‖ := by ring
  have hrhs_eq : -mcfOp p A =
      ⟪‖p‖⁻¹ • perp2 p, Matrix.toEuclideanCLM (𝕜 := ℝ) A (‖p‖⁻¹ • perp2 p)⟫ := by
    rw [mcfOp_fin2 hp A, neg_neg, perp2_smul, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  have hk := lem_kohn_general (by decide : 1 ≤ 2) hp hA_symm hM_nonneg hM_op hε
    ((orthonormal_fin1_iff (fun _ ↦ v)).mpr hv)
  dsimp only at hk
  simpa [Fin.sum_univ_one, hrhs_eq] using hk

/-! ### Greedy Sign Selection for Multi-Dimensional Viscosity Subsolutions -/

private lemma sum_upper_triangle_split {m : ℕ} (c : Fin m → Fin m → ℝ)
    (hc : ∀ i j, c i j = c j i) (σ : Fin m → ℝ) (hσ : ∀ j, σ j ^ 2 = 1) :
    ∑ i : Fin m, ∑ j : Fin m, σ i * σ j * c i j =
      ∑ j : Fin m, c j j + 2 * ∑ j : Fin m, ∑ i ∈ Finset.Iio j, σ i * σ j * c i j := by
  have hdiag : ∀ j : Fin m, σ j * σ j * c j j = c j j := fun j ↦ by
    calc σ j * σ j * c j j = σ j ^ 2 * c j j := by ring
      _ = 1 * c j j := by rw [hσ j]
      _ = c j j := one_mul _
  have hsplit : ∑ i : Fin m, ∑ j : Fin m, σ i * σ j * c i j =
      (∑ j : Fin m, σ j * σ j * c j j) +
      (∑ j : Fin m, ∑ i ∈ Finset.Iio j, σ i * σ j * c i j) +
      (∑ j : Fin m, ∑ i ∈ Finset.Ioi j, σ i * σ j * c i j) := by
    rw [Finset.sum_comm]
    have hsplit_j : ∀ j : Fin m, (∑ i : Fin m, σ i * σ j * c i j) =
        σ j * σ j * c j j +
        (∑ i ∈ Finset.Iio j, σ i * σ j * c i j) +
        (∑ i ∈ Finset.Ioi j, σ i * σ j * c i j) := fun j ↦ by
      have hpart : (Finset.univ : Finset (Fin m)) =
          insert j (Finset.Iio j ∪ Finset.Ioi j) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
          Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy i j with h | rfl | h
        · right; left; exact h
        · left; rfl
        · right; right; exact h
      rw [hpart, Finset.sum_insert (by simp [Finset.mem_Iio, Finset.mem_Ioi]),
        Finset.sum_union (Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          simp only [Finset.mem_Iio, Finset.mem_Ioi] at hi1 hi2; exact (hi1.trans hi2).false)]
      ring
    simp_rw [hsplit_j, Finset.sum_add_distrib]
  have hIoi : (∑ j : Fin m, ∑ i ∈ Finset.Ioi j, σ i * σ j * c i j) =
      ∑ j : Fin m, ∑ i ∈ Finset.Iio j, σ i * σ j * c i j := by
    have h1 : ∀ j : Fin m, ∑ i ∈ Finset.Ioi j, σ i * σ j * c i j =
        ∑ i : Fin m, if j < i then σ j * σ i * c j i else 0 := fun j ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp [Finset.mem_Ioi]) fun i _ ↦ ?_
      rw [hc i j]; ring
    have h2 : ∀ j : Fin m, ∑ i ∈ Finset.Iio j, σ i * σ j * c i j =
        ∑ i : Fin m, if i < j then σ i * σ j * c i j else 0 := fun j ↦ by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp [Finset.mem_Iio]
    simp_rw [h1, h2]
    exact Finset.sum_comm
  rw [hsplit, hIoi]
  simp_rw [hdiag]
  ring

/-- Greedy/threshold choice of signs `b : Fin (d - 1) → Bool` for the multi-dimensional viscosity
subsolution inequality (`0_main.tex:2059-2074`), eliminating `O(ε²)` cross-term error in `d ≥ 3`. -/
theorem exists_subsol_taylor_step {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d))
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ u w, |⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A w⟫| ≤ M * ‖u‖ * ‖w‖)
    {ε : ℝ} (hε : 0 ≤ ε)
    {v : Fin (d - 1) → EuclideanSpace ℝ (Fin d)} (hv : Orthonormal ℝ v) :
    ∃ b : Fin (d - 1) → Bool,
      Real.sqrt 2 * ε * ∑ j : Fin (d - 1), signReal (b j) * ⟪p, v j⟫ +
        ε ^ 2 * ∑ i : Fin (d - 1), ∑ j : Fin (d - 1),
          signReal (b i) * signReal (b j) * ⟪v i, Matrix.toEuclideanCLM (𝕜 := ℝ) A (v j)⟫ ≤
      ε ^ 2 * (-mcfOpLower p A) +
        (if p = 0 then 0 else
          (8 * ((d - 1 : ℕ) : ℝ) ^ 2 + 8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)) *
            M ^ 2 * ε ^ 3 / ‖p‖) := by
  classical
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hT_symm : ∀ i j : Fin (d - 1), ⟪v i, T (v j)⟫ = ⟪v j, T (v i)⟫ := fun i j ↦ by
    have hs : ∀ u w, ⟪T u, w⟫ = ⟪u, T w⟫ := fun u w ↦ by
      change ⟪Matrix.toEuclideanLin A u, w⟫ = ⟪u, Matrix.toEuclideanLin A w⟫
      exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hA) u w
    rw [← hs, real_inner_comm]
  let bigPred : Fin (d - 1) → Prop := fun j ↦
    p ≠ 0 ∧ 4 * ((d - 1 : ℕ) : ℝ) * M * ε ≤ Real.sqrt 2 * |⟪p, v j⟫|
  have hchoose_neg_abs : ∀ r : ℝ, signReal (decide (r ≤ 0)) * r = -|r| := fun r ↦ by
    by_cases h : r ≤ 0
    · simp [h, abs_of_nonpos h]
    · simp only [decide_eq_false h, signReal_false, neg_mul, one_mul]
      rw [abs_of_pos (not_le.mp h)]
  let linFn : Fin (d - 1) → ℝ := fun j ↦ Real.sqrt 2 * ε * ⟪p, v j⟫
  let isBigNat : ℕ → Bool := fun i ↦ if h : i < d - 1 then decide (bigPred ⟨i, h⟩) else false
  let matNat : ℕ → ℕ → ℝ := fun i j ↦
    if hi : i < d - 1 then if hj : j < d - 1 then ⟪v ⟨i, hi⟩, T (v ⟨j, hj⟩)⟫ else 0 else 0
  let stepFn : ∀ k : ℕ, (Fin k → Bool) → (Fin (k + 1) → Bool) := fun k prev ↦
    let sumSmall := ∑ i : Fin k, if isBigNat i.1 then 0 else signReal (prev i) * matNat i.1 k
    let cur := decide (
      (if hk : k < d - 1 then
        if isBigNat k then ⟪p, v ⟨k, hk⟩⟫
        else linFn ⟨k, hk⟩ + 2 * ε ^ 2 * sumSmall
      else 0) ≤ 0)
    Fin.snoc prev cur
  let greedy : ∀ k : ℕ, (Fin k → Bool) := Nat.rec Fin.elim0 stepFn
  have hgreedy_succ : ∀ k, greedy (k + 1) = stepFn k (greedy k) := fun _ ↦ rfl
  have hgreedy_ext : ∀ (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (i : ℕ) (hi : i < k₁),
      greedy k₂ ⟨i, hi.trans_le hk⟩ = greedy k₁ ⟨i, hi⟩ := by
    intro k₁ k₂ hk
    induction hk with
    | refl => intro i hi; rfl
    | @step m hm ih =>
      intro i hi
      rw [hgreedy_succ]
      dsimp only [stepFn]
      rw [show (⟨i, Nat.lt_succ_of_lt (hi.trans_le hm)⟩ : Fin (m + 1)) =
        Fin.castSucc ⟨i, hi.trans_le hm⟩ from rfl, Fin.snoc_castSucc]
      exact ih i hi
  let b : Fin (d - 1) → Bool := fun j ↦ greedy (d - 1) j
  have hb_eq : ∀ (k : ℕ) (hk : k < d - 1) (i : ℕ) (hi : i < k),
      b ⟨i, hi.trans hk⟩ = greedy k ⟨i, hi⟩ := fun k hk i hi ↦
    hgreedy_ext k (d - 1) hk.le i hi
  refine ⟨b, ?_⟩
  let σ : Fin (d - 1) → ℝ := fun j ↦ signReal (b j)
  have hσ_sq : ∀ j, σ j ^ 2 = 1 := fun j ↦ signReal_sq (b j)
  rw [sum_upper_triangle_split (fun i j ↦ ⟪v i, T (v j)⟫) hT_symm σ hσ_sq]
  have hbig_val : ∀ j : Fin (d - 1), bigPred j →
      σ j * ⟪p, v j⟫ = -|⟪p, v j⟫| := fun j hj ↦ by
    have hjb : b j = greedy (j.1 + 1) ⟨j.1, Nat.lt_succ_self _⟩ :=
      hgreedy_ext (j.1 + 1) (d - 1) j.2 j.1 (Nat.lt_succ_self _)
    have hisBig : isBigNat j.1 = true := by
      simp only [isBigNat, j.2, ↓reduceDIte, decide_eq_true_eq]
      exact hj
    have hlast : greedy (j.1 + 1) ⟨j.1, Nat.lt_succ_self _⟩ = decide (⟪p, v j⟫ ≤ 0) := by
      rw [show (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1)) = Fin.last j.1 from rfl,
        hgreedy_succ]
      dsimp only [stepFn]
      rw [Fin.snoc_last]
      simp [j.2, hisBig]
    change signReal (b j) * ⟪p, v j⟫ = -|⟪p, v j⟫|
    rw [hjb, hlast]
    exact hchoose_neg_abs _
  have hsmall_val : ∀ j : Fin (d - 1), ¬ bigPred j →
      σ j * (linFn j + 2 * ε ^ 2 * ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
        σ i * ⟪v i, T (v j)⟫) ≤ 0 := fun j hnj ↦ by
    have hjb : b j = greedy (j.1 + 1) ⟨j.1, Nat.lt_succ_self _⟩ :=
      hgreedy_ext (j.1 + 1) (d - 1) j.2 j.1 (Nat.lt_succ_self _)
    have hnotBig : isBigNat j.1 = false := by
      simp only [isBigNat, j.2, ↓reduceDIte, decide_eq_false_iff_not]
      exact hnj
    have hsum_eq : (∑ i : Fin j.1, if isBigNat i.1 then 0 else
        signReal (greedy j.1 i) * matNat i.1 j.1) =
        ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i), σ i * ⟪v i, T (v j)⟫ := by
      rw [Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ ⟨i.1, i.2.trans j.2⟩)
        (fun i _ ↦ Finset.mem_Iio.mpr i.2) (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i hi ↦ ⟨⟨i.1, Fin.lt_def.mp (Finset.mem_Iio.mp hi)⟩, Finset.mem_univ _,
          Fin.ext rfl⟩)
        (fun i _ ↦ ?_)
      have hi_lt : i.1 < d - 1 := i.2.trans j.2
      have hbi : b ⟨i.1, hi_lt⟩ = greedy j.1 i := hb_eq j.1 j.2 i.1 i.2
      have his : isBigNat i.1 = decide (bigPred ⟨i.1, hi_lt⟩) := by
        simp [isBigNat, hi_lt]
      have hmat : matNat i.1 j.1 = ⟪v ⟨i.1, hi_lt⟩, T (v j)⟫ := by
        simp [matNat, hi_lt, j.2]
      rw [his, hmat, show σ ⟨i.1, hi_lt⟩ = signReal (b ⟨i.1, hi_lt⟩) from rfl, hbi]
      by_cases hb : bigPred ⟨i.1, hi_lt⟩ <;> simp [hb]
    have hlast : greedy (j.1 + 1) ⟨j.1, Nat.lt_succ_self _⟩ =
        decide (linFn j + 2 * ε ^ 2 * ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
          σ i * ⟪v i, T (v j)⟫ ≤ 0) := by
      rw [show (⟨j.1, Nat.lt_succ_self j.1⟩ : Fin (j.1 + 1)) = Fin.last j.1 from rfl,
        hgreedy_succ]
      dsimp only [stepFn]
      rw [Fin.snoc_last]
      simp only [j.2, ↓reduceDIte, hnotBig, Bool.false_eq_true, ↓reduceIte, hsum_eq]
    change signReal (b j) * _ ≤ 0
    rw [hjb, hlast]
    exact hchoose_neg_abs _ ▸ neg_nonpos.mpr (abs_nonneg _)
  have hsmall_sum_le : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j),
      (σ j * linFn j + 2 * ε ^ 2 * ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
        σ i * σ j * ⟪v i, T (v j)⟫) ≤ 0 := by
    refine Finset.sum_nonpos fun j hj ↦ ?_
    have hnj : ¬ bigPred j := (Finset.mem_filter.mp hj).2
    have heq : σ j * (linFn j + 2 * ε ^ 2 * ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
        σ i * ⟪v i, T (v j)⟫) =
        σ j * linFn j + 2 * ε ^ 2 * ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
          σ i * σ j * ⟪v i, T (v j)⟫ := by
      rw [mul_add]
      simp only [Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
    exact heq ▸ hsmall_val j hnj
  have hpair_split : (∑ j : Fin (d - 1), ∑ i ∈ Finset.Iio j, σ i * σ j * ⟪v i, T (v j)⟫) =
      (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j),
        ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i), σ i * σ j * ⟪v i, T (v j)⟫) +
      (∑ j : Fin (d - 1), ∑ i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j),
        σ i * σ j * ⟪v i, T (v j)⟫) := by
    rw [Finset.sum_filter]
    have h1 : ∀ j : Fin (d - 1), (∑ i ∈ Finset.Iio j, σ i * σ j * ⟪v i, T (v j)⟫) =
        (if ¬ bigPred j then ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i),
          σ i * σ j * ⟪v i, T (v j)⟫ else 0) +
        ∑ i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j),
          σ i * σ j * ⟪v i, T (v j)⟫ := fun j ↦ by
      by_cases hbj : bigPred j
      · simp [hbj]
      · have hf1 : (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j) =
            (Finset.Iio j).filter (fun i ↦ bigPred i) := by
          ext i; simp [hbj]
        simp only [hbj, not_false_eq_true, ↓reduceIte, or_false]
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not (Finset.Iio j) bigPred
          (fun i ↦ σ i * σ j * ⟪v i, T (v j)⟫)).symm
    simp_rw [h1, Finset.sum_add_distrib]
  have hlin_split : Real.sqrt 2 * ε * ∑ j : Fin (d - 1), σ j * ⟪p, v j⟫ =
      (∑ j ∈ Finset.univ.filter (fun j ↦ bigPred j), σ j * linFn j) +
      (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), σ j * linFn j) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ bigPred]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by dsimp only [linFn]; ring
  have hbig_pair_bd : 2 * ε ^ 2 * (∑ j : Fin (d - 1),
      ∑ i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j), σ i * σ j * ⟪v i, T (v j)⟫) ≤
      ∑ k ∈ Finset.univ.filter bigPred, 2 * ((d - 1 : ℕ) : ℝ) * M * ε ^ 2 := by
    have hinner_bd : ∀ i j : Fin (d - 1), σ i * σ j * ⟪v i, T (v j)⟫ ≤ M := fun i j ↦ by
      have h1 : |σ i * σ j * ⟪v i, T (v j)⟫| ≤ M := by
        rw [abs_mul, abs_mul]
        have hsi : |σ i| = 1 := abs_signReal (b i)
        have hsj : |σ j| = 1 := abs_signReal (b j)
        rw [hsi, hsj, one_mul, one_mul]
        simpa [hv.1 i, hv.1 j] using hM (v i) (v j)
      exact (le_abs_self _).trans h1
    have hsum_bd : (∑ j : Fin (d - 1), ∑ i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j),
        σ i * σ j * ⟪v i, T (v j)⟫) ≤
        ∑ j : Fin (d - 1), ∑ _i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j), M :=
      Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hinner_bd i j
    have hcard_bd : ∑ j : Fin (d - 1),
        ((Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j)).card ≤
        ∑ _k ∈ Finset.univ.filter bigPred, (d - 1) := by
      calc ∑ j : Fin (d - 1), ((Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j)).card
          ≤ ∑ j : Fin (d - 1), (((Finset.Iio j).filter bigPred).card +
              if bigPred j then (Finset.Iio j).card else 0) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hbj : bigPred j
            · have hsub : (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j) ⊆ Finset.Iio j :=
                Finset.filter_subset _ _
              exact (Finset.card_le_card hsub).trans (by
                simp only [hbj, ↓reduceIte]; exact Nat.le_add_left _ _)
            · have heq : (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j) =
                  (Finset.Iio j).filter bigPred := by ext i; simp [hbj]
              rw [heq]
              simp only [hbj, ↓reduceIte, add_zero, le_refl]
        _ = (∑ j : Fin (d - 1), ((Finset.Iio j).filter bigPred).card) +
            ∑ j : Fin (d - 1), (if bigPred j then (Finset.Iio j).card else 0) :=
            Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.univ.filter bigPred, (Finset.Ioi i).card) +
            ∑ j ∈ Finset.univ.filter bigPred, (Finset.Iio j).card := by
            congr 1
            · have h1 : (∑ j : Fin (d - 1), ((Finset.Iio j).filter bigPred).card) =
                  ∑ j : Fin (d - 1), ∑ i : Fin (d - 1),
                    if i < j then (if bigPred i then 1 else 0) else 0 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hIio : Finset.Iio j = Finset.univ.filter (· < j) := by
                  ext i; simp [Finset.mem_Iio]
                rw [Finset.card_filter, hIio, Finset.sum_filter]
              rw [h1, Finset.sum_comm, Finset.sum_filter]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              change (∑ x : Fin (d - 1), if i < x then if bigPred i then 1 else 0 else 0) =
                if bigPred i then (Finset.Ioi i).card else 0
              by_cases hbi : bigPred i
              · have hIoi : Finset.Ioi i = Finset.univ.filter (i < ·) := by
                  ext j; simp [Finset.mem_Ioi]
                simp only [hbi, ↓reduceIte, hIoi, Finset.card_filter]
              · simp [hbi]
            · rw [Finset.sum_filter]
        _ = ∑ k ∈ Finset.univ.filter bigPred, ((Finset.Ioi k).card + (Finset.Iio k).card) :=
            Finset.sum_add_distrib.symm
        _ ≤ ∑ _k ∈ Finset.univ.filter bigPred, (d - 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hdisj : Disjoint (Finset.Ioi k) (Finset.Iio k) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
                simp only [Finset.mem_Ioi, Finset.mem_Iio] at hx1 hx2
                exact (hx2.trans hx1).false
            rw [← Finset.card_union_of_disjoint hdisj]
            exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin (d - 1))
    have hconst : (∑ j : Fin (d - 1), ∑ _i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j),
        M) = ((∑ j : Fin (d - 1),
          ((Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j)).card : ℕ) : ℝ) * M := by
      simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
    have hconst2 : (∑ k ∈ Finset.univ.filter bigPred, 2 * ((d - 1 : ℕ) : ℝ) * M * ε ^ 2) =
        2 * ε ^ 2 * (((∑ _k ∈ Finset.univ.filter bigPred, (d - 1) : ℕ) : ℝ) * M) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]; ring
    rw [hconst2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hsum_bd.trans (hconst ▸ mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hcard_bd) hM_nonneg)
  have hbig_comb : (∑ j ∈ Finset.univ.filter bigPred, σ j * linFn j) +
      2 * ε ^ 2 * (∑ j : Fin (d - 1), ∑ i ∈ (Finset.Iio j).filter (fun i ↦ bigPred i ∨ bigPred j),
        σ i * σ j * ⟪v i, T (v j)⟫) ≤
      -((1 / 2 : ℝ) * Real.sqrt 2 * ε * ∑ j ∈ Finset.univ.filter bigPred, |⟪p, v j⟫|) := by
    have hbig_lin : ∑ j ∈ Finset.univ.filter bigPred, σ j * linFn j =
        ∑ j ∈ Finset.univ.filter bigPred, -(Real.sqrt 2 * ε * |⟪p, v j⟫|) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have h1 := hbig_val j (Finset.mem_filter.mp hj).2
      dsimp only [linFn]
      calc σ j * (Real.sqrt 2 * ε * ⟪p, v j⟫)
          = Real.sqrt 2 * ε * (σ j * ⟪p, v j⟫) := by ring
        _ = Real.sqrt 2 * ε * (-|⟪p, v j⟫|) := by rw [h1]
        _ = -(Real.sqrt 2 * ε * |⟪p, v j⟫|) := by ring
    have hterm : ∑ j ∈ Finset.univ.filter bigPred, -(Real.sqrt 2 * ε * |⟪p, v j⟫|) +
        ∑ j ∈ Finset.univ.filter bigPred, 2 * ((d - 1 : ℕ) : ℝ) * M * ε ^ 2 ≤
        -((1 / 2 : ℝ) * Real.sqrt 2 * ε * ∑ j ∈ Finset.univ.filter bigPred, |⟪p, v j⟫|) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hbj := (Finset.mem_filter.mp hj).2.2
      have h1 : 2 * ((d - 1 : ℕ) : ℝ) * M * ε ^ 2 ≤ (1 / 2 : ℝ) * Real.sqrt 2 * ε * |⟪p, v j⟫| := by
        nlinarith [mul_le_mul_of_nonneg_left hbj hε]
      linarith
    linarith
  have hcomb : Real.sqrt 2 * ε * ∑ j : Fin (d - 1), σ j * ⟪p, v j⟫ +
      ε ^ 2 * (∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ +
        2 * ∑ j : Fin (d - 1), ∑ i ∈ Finset.Iio j, σ i * σ j * ⟪v i, T (v j)⟫) ≤
      ε ^ 2 * (∑ j : Fin (d - 1), ⟪v j, T (v j)⟫) -
        (1 / 2 : ℝ) * Real.sqrt 2 * ε * ∑ j ∈ Finset.univ.filter bigPred, |⟪p, v j⟫| := by
    rw [hlin_split, hpair_split]
    have hcomb1 : (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), σ j * linFn j) +
        2 * ε ^ 2 * (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j),
          ∑ i ∈ (Finset.Iio j).filter (fun i ↦ ¬ bigPred i), σ i * σ j * ⟪v i, T (v j)⟫) ≤ 0 := by
      simpa only [Finset.mul_sum, Finset.sum_add_distrib] using hsmall_sum_le
    linarith [hbig_comb, hcomb1]
  refine hcomb.trans ?_
  by_cases hp0 : p = 0
  · subst hp0
    simp only [↓reduceIte, add_zero]
    have hS0 : (∑ j ∈ Finset.univ.filter bigPred, |⟪(0 : EuclideanSpace ℝ (Fin d)), v j⟫|) = 0 := by
      simp
    rw [hS0, mul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
    obtain ⟨b, _, hw_norm, hwv⟩ := exists_orthonormalBasis_compl hd hv
    have hw_ne : b none ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw_norm; norm_num at hw_norm
    have hdef := trace_proj_sub_sum_orthonormal hd hv hw_norm hwv (b none) hA
    have hsub : ⟪b none, T (b none)⟫ - ⟪b none, T (b none)⟫ = 0 := sub_self _
    rw [hsub] at hdef
    have hproj : ∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ =
        ((1 - Matrix.vecMulVec (b none).ofLp (b none).ofLp) * A).trace := by linarith
    rw [hproj]
    have hmcf_le : mcfOpLower (0 : EuclideanSpace ℝ (Fin d)) A ≤
        -((1 - Matrix.vecMulVec (b none).ofLp (b none).ofLp) * A).trace := by
      rw [mcfOpLower_zero_eq_sInf hd]
      refine csInf_le ⟨-(2 * ∑ i, ∑ j, |A i j|), ?_⟩ ⟨b none, hw_norm, rfl⟩
      rintro r ⟨ξ, hξ, rfl⟩
      dsimp only
      have hξn : ‖ξ‖ = 1 := hξ
      have hξ0 : ξ ≠ 0 := fun h ↦ by simp [h] at hξn
      have hmcf_eq : -((1 - Matrix.vecMulVec ξ.ofLp ξ.ofLp) * A).trace = mcfOp ξ A := by
        rw [mcfOp_eq_unit hξ0, show ‖ξ‖⁻¹ • ξ = ξ by simp [hξn]]
      rw [hmcf_eq]
      have hbd : |mcfOp ξ A| ≤ 2 * ∑ i : Fin d, ∑ j : Fin d, |A i j| := by
        have he : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by simp [hξn]
        have h1 : |((1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp
            (‖ξ‖⁻¹ • ξ).ofLp) * A).trace| ≤
            ∑ i : Fin d, ∑ j : Fin d,
              |(1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) i j| * |A j i| := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          calc |∑ i : Fin d, ∑ j : Fin d,
                (1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) i j * A j i|
              ≤ ∑ i : Fin d, |∑ j : Fin d,
                  (1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) i j * A j i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin d, ∑ j : Fin d,
                  |(1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) i j * A j i| :=
                Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ = _ := by simp_rw [abs_mul]
        have h2 : ∀ i j,
            |(1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) i j| ≤ 2 := by
          intro i j
          have hcomp : ∀ k : Fin d, |(‖ξ‖⁻¹ • ξ) k| ≤ 1 := fun k ↦
            (PiLp.norm_apply_le _ k).trans_eq he
          have hmul : |(‖ξ‖⁻¹ • ξ).ofLp i * (‖ξ‖⁻¹ • ξ).ofLp j| ≤ 1 := by
            rw [abs_mul]
            nlinarith [abs_nonneg ((‖ξ‖⁻¹ • ξ) i), abs_nonneg ((‖ξ‖⁻¹ • ξ) j), hcomp i, hcomp j]
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.vecMulVec_apply]
            have hm := abs_le.mp hmul
            exact abs_le.mpr ⟨by linarith, by linarith⟩
          · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub,
              Matrix.vecMulVec_apply, abs_neg]
            linarith [hmul]
        calc |mcfOp ξ A|
            = |((1 - Matrix.vecMulVec (‖ξ‖⁻¹ • ξ).ofLp (‖ξ‖⁻¹ • ξ).ofLp) * A).trace| := by
                rw [mcfOp_eq_unit hξ0, abs_neg]
          _ ≤ ∑ i : Fin d, ∑ j : Fin d, 2 * |A j i| :=
              h1.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
                mul_le_mul_of_nonneg_right (h2 i j) (abs_nonneg _))
          _ = 2 * ∑ i : Fin d, ∑ j : Fin d, |A i j| := by
              simp_rw [← Finset.mul_sum]
              rw [Finset.sum_comm]
      exact (abs_le.mp hbd).1
    linarith
  · simp only [hp0, ↓reduceIte]
    have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    have herr := trace_proj_sub_abs_le hd hv hp0 hA hM
    have hmcf_eq : -mcfOpLower p A =
        ((1 - Matrix.vecMulVec (‖p‖⁻¹ • p).ofLp (‖p‖⁻¹ • p).ofLp) * A).trace := by
      rw [mcfOpLower_of_ne_zero hp0, mcfOp_eq_unit hp0, neg_neg]
    have herr' : (∑ j : Fin (d - 1), ⟪v j, T (v j)⟫) - (-mcfOpLower p A) ≤
        2 * Real.sqrt 2 * M * (∑ j : Fin (d - 1), |⟪p, v j⟫|) / ‖p‖ := by
      rw [hmcf_eq]
      rw [abs_sub_comm] at herr
      exact (abs_le.mp herr).2
    have hsplit_S : (∑ j : Fin (d - 1), |⟪p, v j⟫|) =
        (∑ j ∈ Finset.univ.filter bigPred, |⟪p, v j⟫|) +
        (∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), |⟪p, v j⟫|) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ bigPred _).symm
    set S_big := ∑ j ∈ Finset.univ.filter bigPred, |⟪p, v j⟫|
    set S_small := ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), |⟪p, v j⟫|
    have hS_small_bd : Real.sqrt 2 * S_small ≤ 4 * ((d - 1 : ℕ) : ℝ) ^ 2 * M * ε := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), Real.sqrt 2 * |⟪p, v j⟫|
          ≤ ∑ _j ∈ Finset.univ.filter (fun j ↦ ¬ bigPred j), 4 * ((d - 1 : ℕ) : ℝ) * M * ε := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hnj := (Finset.mem_filter.mp hj).2
            simp only [bigPred, hp0, ne_eq, not_false_eq_true, true_and, not_le] at hnj
            exact hnj.le
        _ ≤ (d - 1 : ℕ) * (4 * ((d - 1 : ℕ) : ℝ) * M * ε) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (d - 1))
        _ = 4 * ((d - 1 : ℕ) : ℝ) ^ 2 * M * ε := by ring
    have hS_small_err : 2 * Real.sqrt 2 * M * ε ^ 2 * S_small / ‖p‖ ≤
        8 * ((d - 1 : ℕ) : ℝ) ^ 2 * M ^ 2 * ε ^ 3 / ‖p‖ := by
      refine div_le_div_of_nonneg_right ?_ hp_pos.le
      calc 2 * Real.sqrt 2 * M * ε ^ 2 * S_small
          = 2 * M * ε ^ 2 * (Real.sqrt 2 * S_small) := by ring
        _ ≤ 2 * M * ε ^ 2 * (4 * ((d - 1 : ℕ) : ℝ) ^ 2 * M * ε) :=
            mul_le_mul_of_nonneg_left hS_small_bd (by positivity)
        _ = 8 * ((d - 1 : ℕ) : ℝ) ^ 2 * M ^ 2 * ε ^ 3 := by ring
    have hS_big_err : 2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ -
        (1 / 2 : ℝ) * Real.sqrt 2 * ε * S_big ≤
        8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2 * ε ^ 3 / ‖p‖ := by
      by_cases hp4 : 4 * M * ε ≤ ‖p‖
      · have hS_big_nonneg : 0 ≤ S_big := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        have h1 : 2 * Real.sqrt 2 * M * ε ≤ (1 / 2 : ℝ) * Real.sqrt 2 * ‖p‖ := by
          nlinarith [Real.sqrt_nonneg 2]
        have h2 : 2 * Real.sqrt 2 * M * ε / ‖p‖ ≤ (1 / 2 : ℝ) * Real.sqrt 2 :=
          (div_le_iff₀ hp_pos).mpr h1
        have h3 : 2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ ≤
            (1 / 2 : ℝ) * Real.sqrt 2 * ε * S_big := by
          rw [show 2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ =
            (2 * Real.sqrt 2 * M * ε / ‖p‖) * (ε * S_big) by ring,
            show (1 / 2 : ℝ) * Real.sqrt 2 * ε * S_big =
            ((1 / 2 : ℝ) * Real.sqrt 2) * (ε * S_big) by ring]
          exact mul_le_mul_of_nonneg_right h2 (mul_nonneg hε hS_big_nonneg)
        have h4 : 0 ≤ 8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2 * ε ^ 3 / ‖p‖ := by
          positivity
        linarith
      · push Not at hp4
        have hS_big_le : S_big ≤ Real.sqrt ((d - 1 : ℕ) : ℝ) * ‖p‖ := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun j _ _ ↦ abs_nonneg _).trans (sum_abs_inner_orthonormal_le hv p)
        have hS_big_lt : S_big ≤ 4 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M * ε :=
          hS_big_le.trans ((mul_le_mul_of_nonneg_left hp4.le (Real.sqrt_nonneg _)).trans_eq
            (by ring))
        have hS_big_nonneg : 0 ≤ S_big := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
        have h1 : 2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ ≤
            8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2 * ε ^ 3 / ‖p‖ := by
          refine div_le_div_of_nonneg_right ?_ hp_pos.le
          calc 2 * Real.sqrt 2 * M * ε ^ 2 * S_big
              ≤ 2 * Real.sqrt 2 * M * ε ^ 2 * (4 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M * ε) :=
                mul_le_mul_of_nonneg_left hS_big_lt (by positivity)
            _ = 8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2 * ε ^ 3 := by ring
        have h2 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt 2 * ε * S_big := by positivity
        linarith
    have hmul := mul_le_mul_of_nonneg_left herr' (sq_nonneg ε)
    have hmul' : ε ^ 2 * ∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ - ε ^ 2 * (-mcfOpLower p A) ≤
        2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ +
        2 * Real.sqrt 2 * M * ε ^ 2 * S_small / ‖p‖ := by
      have h1 : ε ^ 2 * (∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ - -mcfOpLower p A) =
          ε ^ 2 * ∑ j : Fin (d - 1), ⟪v j, T (v j)⟫ - ε ^ 2 * (-mcfOpLower p A) := by ring
      have h2 : ε ^ 2 * (2 * Real.sqrt 2 * M * (∑ j : Fin (d - 1), |⟪p, v j⟫|) / ‖p‖) =
          2 * Real.sqrt 2 * M * ε ^ 2 * S_big / ‖p‖ +
          2 * Real.sqrt 2 * M * ε ^ 2 * S_small / ‖p‖ := by rw [hsplit_S]; ring
      linarith [hmul, h1, h2]
    have hrhs_split : (8 * ((d - 1 : ℕ) : ℝ) ^ 2 + 8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ)) *
        M ^ 2 * ε ^ 3 / ‖p‖ =
        8 * ((d - 1 : ℕ) : ℝ) ^ 2 * M ^ 2 * ε ^ 3 / ‖p‖ +
        8 * Real.sqrt 2 * Real.sqrt ((d - 1 : ℕ) : ℝ) * M ^ 2 * ε ^ 3 / ‖p‖ := by ring
    linarith [hmul', hS_small_err, hS_big_err, hrhs_split]

end Papers.arxiv_2403_00358
