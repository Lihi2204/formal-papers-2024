module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Mataigne, P.-A. Absil, Nina Miolane,
   "Bounds on the geodesic distances on the Stiefel manifold for a family of Riemannian
   metrics", arXiv:2408.07072, https://arxiv.org/abs/2408.07072, DOI:
   https://doi.org/10.1016/j.laa.2025.10.003. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.StiefelBetaMetric
public import PaperLib.Geometry.Riemannian.StiefelRowAugmentation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2408_07072.Defs

import PaperLib.Geometry.Riemannian.StiefelEuclideanChord
import PaperLib.Geometry.Riemannian.StiefelGeodesic
import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Papers.arxiv_2408_07072.MatrixExpIdentities
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Upper Bounds on the Euclidean Stiefel Geodesic Distance and Attainment

Formalizes Sections 6.1–6.5 (excluding Section 6.4 diameter and the $k = p$ attainment case,
formalized in `EuclideanGeodesics.lean`) of `Bounds on the geodesic distances on the Stiefel
manifold for a family of Riemannian metrics` (`arXiv:2408.07072v3`), including:

* **Section 6.1 (`inter_bigSphere_littleSphere_subset_capHyperplane`,
  `norm_sub_midpoint_ge_iff_inner_le`)**: hyperplane characterization of the intersection of
  the ambient sphere $\mathbb{S}_{\sqrt{p}}^{n \times p}$ and the diametral sphere
  $\Sigma_{U, \tilde{U}}$.
* **Lemma 6.1 (`lem_augmentedrows_edist`, `lem_augmentedrows`) & Conjecture 6.2
  (`conj_rows_beta_consequence`)**: invariance of $\beta$-geodesic distances under zero-row
  augmentation when $2p \le n$.
* **Lemma 6.3 (`lem_condforsyst`)**: existence of an orthogonal square-root solution when
  $3p \le n$.
* **Theorem 6.4 (`thm_linearbound_edist`, `thm_linearbound`)**: linear upper bound
  $d_{\mathrm{E}}(U, \tilde{U}) \le \frac{\pi}{2} \|\tilde{U} - U\|_{\mathrm{F}}$ for
  $2p \le n$.
* **Theorem 6.5 (`thm_first_upper_bound`)**: sharp nonlinear upper bound
  $d_{\mathrm{E}}(U, \tilde{U}) \le 2 \arcsin(\|\tilde{U} - U\|_{\mathrm{F}} / 2)$ for
  $2p \le n$ and $\|\tilde{U} - U\|_{\mathrm{F}} \le 2$.
* **Lemma 6.7 (`lem_outsideball`, `lem_outsideball_betaCurveLength`, `lem_outsideball_toReal`)**:
  Euclidean length lower bound for $C^1$ curves avoiding the open spherical cap.
* **Theorem 6.8 (`thm_reachlinearbound_of_lt`, `thm_reachlinearbound_subset_of_lt`,
  `thm_reachlinearbound_card_image`)**: exact attainment of the linear upper bound on the
  $2^p$ subset-column-flip family $h_S(U)$ for $|S| < p$.

## Source correspondence

* `Bounds_on_Stiefel_SM_PA_NM_V3.tex` (`arXiv:2408.07072v3`):
  Section 6.1 (`\label{eq:bigsphere}`, `\label{eq:littlesphere}`, `\label{eq:planeofcap}`),
  Section 6.2 (`\label{lem:augmentedrows}`, `\label{conj:rows_beta}`, `\label{lem:condforsyst}`,
  `\label{thm:linearbound}`), Section 6.3 (`\label{thm:first_upper_bound}`), and
  Section 6.5 (`\label{lem:outsideball}`, `\label{thm:reachlinearbound}`).
-/

public section

namespace Papers.arxiv_2408_07072

open Bundle Manifold Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

noncomputable section

private lemma matrix_inner_smul_left {m n : Type*} [Fintype m] [Fintype n]
    (c : ℝ) (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma matrix_inner_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (c : ℝ) (B : Matrix m n ℝ) : ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, matrix_inner_smul_left, real_inner_comm]

/-! ### 1. Ambient hyperspheres and spherical-cap hyperplane (Section 6.1) -/

private lemma midpoint_sphere_identity {n p : ℕ} {U Ũ X : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ bigSphere n p) (hŨ : Ũ ∈ bigSphere n p) (hX : X ∈ bigSphere n p) :
    let C := (1 / 2 : ℝ) • (U + Ũ)
    ⟪X - C, X - C⟫_ℝ - (‖Ũ - U‖ / 2) ^ 2 = 2 * (⟪U, C⟫_ℝ - ⟪X, C⟫_ℝ) := by
  intro C
  have hUU : ⟪U, U⟫_ℝ = (p : ℝ) := (mem_bigSphere_iff).mp hU
  have hŨŨ : ⟪Ũ, Ũ⟫_ℝ = (p : ℝ) := (mem_bigSphere_iff).mp hŨ
  have hXX : ⟪X, X⟫_ℝ = (p : ℝ) := (mem_bigSphere_iff).mp hX
  have hCC : ⟪C, C⟫_ℝ = (p : ℝ) / 2 + ⟪U, Ũ⟫_ℝ / 2 := by
    dsimp only [C]
    rw [matrix_inner_smul_left, matrix_inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, hUU, hŨŨ, real_inner_comm Ũ U]; ring
  have hr2 : (‖Ũ - U‖ / 2) ^ 2 = (p : ℝ) / 2 - ⟪U, Ũ⟫_ℝ / 2 := by
    rw [div_pow, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hŨŨ, hUU, real_inner_comm Ũ U]; ring
  have hUC : ⟪U, C⟫_ℝ = (p : ℝ) / 2 + ⟪U, Ũ⟫_ℝ / 2 := by
    dsimp only [C]; rw [matrix_inner_smul_right, inner_add_right, hUU]; ring
  have hXC : ⟪X - C, X - C⟫_ℝ = (p : ℝ) - 2 * ⟪X, C⟫_ℝ + ⟪C, C⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hXX, real_inner_comm C X]; ring
  linarith

/-- The intersection $\mathbb{S}_{\sqrt{p}}^{n \times p} \cap \Sigma_{U, \tilde{U}}$ lies in the
hyperplane $\Pi_{U, \tilde{U}}$ (Section 6.1, Eq. 6.1–6.3). -/
theorem inter_bigSphere_littleSphere_subset_capHyperplane {n p : ℕ}
    {U Ũ : Matrix (Fin n) (Fin p) ℝ} (hU : U ∈ bigSphere n p) (hŨ : Ũ ∈ bigSphere n p) :
    bigSphere n p ∩ littleSphere U Ũ ⊆ capHyperplane U Ũ := by
  intro X ⟨hX_big, hX_lit⟩
  rw [mem_littleSphere_iff] at hX_lit
  rw [mem_capHyperplane_iff]
  have hid := midpoint_sphere_identity hU hŨ hX_big
  dsimp only at hid
  linarith

/-- For $U, \tilde{U}, X \in \mathbb{S}_{\sqrt{p}}^{n \times p}$, staying outside the open ball
bounded by $\Sigma_{U, \tilde{U}}$ is equivalent to staying outside the open spherical cap. -/
theorem norm_sub_midpoint_ge_iff_inner_le {n p : ℕ} {U Ũ X : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ bigSphere n p) (hŨ : Ũ ∈ bigSphere n p) (hX : X ∈ bigSphere n p) :
    (‖Ũ - U‖ / 2) ^ 2 ≤ ‖X - (1 / 2 : ℝ) • (U + Ũ)‖ ^ 2 ↔
      ⟪X, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ ≤ ⟪U, (1 / 2 : ℝ) • (U + Ũ)⟫_ℝ := by
  have hid := midpoint_sphere_identity hU hŨ hX
  dsimp only at hid
  rw [← real_inner_self_eq_norm_sq]
  constructor <;> intro h <;> linarith

/-! ### 2. Row-augmentation invariance (Lemma 6.1) and Conjecture 6.2 -/

private lemma exp_stiefelTop_eq {m : Type*} [Fintype m] [DecidableEq m]
    {ht : @IsTopologicalRing (Matrix m m ℝ)
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) _} (M : Matrix m m ℝ) :
    @NormedSpace.exp (Matrix m m ℝ) _
      (Stiefel.instMatrixFrobeniusTopologicalSpace m m ℝ) ht M = NormedSpace.exp M := by
  convert rfl; rfl

private lemma exp_transpose_mul_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    (NormedSpace.exp (s • K))ᵀ * NormedSpace.exp (s • K) = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_neg_mul_exp (s • K)

private lemma exp_mul_transpose_self_of_skew {m : Type*} [Fintype m] [DecidableEq m]
    {K : Matrix m m ℝ} (hK : Kᵀ = -K) (s : ℝ) :
    NormedSpace.exp (s • K) * (NormedSpace.exp (s • K))ᵀ = 1 := by
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, hK, smul_neg]
  open scoped Matrix.Norms.Operator in exact Matrix.exp_mul_exp_neg (s • K)

private lemma transpose_fromCols_mul_self_aux {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {p : ℕ} {U : Matrix ι (Fin p) ℝ} {Q : Matrix ι κ ℝ}
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) :
    (Matrix.fromCols U Q)ᵀ * Matrix.fromCols U Q = 1 := by
  have hUQ : Uᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hQU
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hU, hUQ, hQU, hQ,
    Matrix.fromBlocks_one]

private lemma frob_norm_sq_eq_trace_aux {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℝ) : ‖X‖ ^ 2 = (Xᵀ * X).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma transpose_of_orthonormal_mul_self {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {v : κ → EuclideanSpace ℝ ι} (hv : Orthonormal ℝ v) :
    (Matrix.of fun i k ↦ (v k).ofLp i)ᵀ * (Matrix.of fun i k ↦ (v k).ofLp i) = 1 := by
  ext k₁ k₂
  have hk := orthonormal_iff_ite.mp hv k₁ k₂
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hk
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hk

private lemma transpose_cols_mul_matrix_eq_zero {ι κ τ : Type*} [Fintype ι]
    {v : κ → EuclideanSpace ℝ ι} {M : Matrix ι τ ℝ}
    (horth : ∀ k j, ⟪v k, WithLp.toLp 2 fun i ↦ M i j⟫_ℝ = 0) :
    (Matrix.of fun i k ↦ (v k).ofLp i)ᵀ * M = 0 := by
  ext k j
  have hk := horth k j
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hk
  simpa [Matrix.mul_apply, mul_comm] using hk

private lemma exists_orthonormal_cols_orth_two {n q r s : ℕ} (hle : q + r + s ≤ n)
    (A : Matrix (Fin n) (Fin q) ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    ∃ Q : Matrix (Fin n) (Fin s) ℝ, Qᵀ * Q = 1 ∧ Qᵀ * A = 0 ∧ Qᵀ * B = 0 := by
  let colA : Fin q → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ A i j
  let colB : Fin r → EuclideanSpace ℝ (Fin n) := fun j ↦ WithLp.toLp 2 fun i ↦ B i j
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (Set.range (Sum.elim colA colB))
  have hfinS : Module.finrank ℝ S ≤ q + r :=
    (finrank_span_le_card _).trans (by simpa using Fintype.card_range_le (Sum.elim colA colB))
  have hs_le : s ≤ Module.finrank ℝ Sᗮ := by
    have := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at this
    omega
  let b := stdOrthonormalBasis ℝ Sᗮ
  let v : Fin s → EuclideanSpace ℝ (Fin n) := fun k ↦ (b ⟨k.1, k.2.trans_le hs_le⟩ : Sᗮ)
  refine ⟨Matrix.of fun i k ↦ (v k).ofLp i, transpose_of_orthonormal_mul_self <|
      (Sᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal).comp _
        (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
    transpose_cols_mul_matrix_eq_zero fun k j ↦ ?_,
    transpose_cols_mul_matrix_eq_zero fun k j ↦ ?_⟩
  · rw [real_inner_comm]
    exact (S.mem_orthogonal _).mp (b _).2 _ (Submodule.subset_span ⟨Sum.inl j, rfl⟩)
  · rw [real_inner_comm]
    exact (S.mem_orthogonal _).mp (b _).2 _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)

private lemma exists_frame_completion_for_Z {n p N : ℕ} (h2p : 2 * p ≤ n)
    {U Q_top : Matrix (Fin n) (Fin p) ℝ} {Q_bot : Matrix (Fin N) (Fin p) ℝ}
    {Z₂ : Matrix (Fin p) (Fin p) ℝ}
    (hQsum : Q_topᵀ * Q_top + Q_botᵀ * Q_bot = 1) (hQtU : Q_topᵀ * U = 0)
    (hQbotZ : Q_bot * Z₂ = 0) :
    ∃ Q_breve : Matrix (Fin n) (Fin p) ℝ,
      Q_breveᵀ * Q_breve = 1 ∧ Q_breveᵀ * U = 0 ∧ Q_breve * Z₂ = Q_top * Z₂ := by
  let colZ : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ WithLp.toLp 2 fun i ↦ Z₂ i j
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range colZ)
  let q : ℕ := Module.finrank ℝ W
  have hq_le : q ≤ p := by
    calc q ≤ (Set.range colZ).toFinset.card := finrank_span_le_card _
      _ = Fintype.card (Set.range colZ) := Set.toFinset_card _
      _ ≤ Fintype.card (Fin p) := Fintype.card_range_le _
      _ = p := Fintype.card_fin p
  have hW_orth_dim : Module.finrank ℝ Wᗮ = p - q := by
    have := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at this; omega
  let bW : OrthonormalBasis (Fin q) ℝ W := stdOrthonormalBasis ℝ W
  let bWo : OrthonormalBasis (Fin (p - q)) ℝ Wᗮ :=
    (stdOrthonormalBasis ℝ Wᗮ).reindex (finCongr hW_orth_dim)
  let R₁ : Matrix (Fin p) (Fin q) ℝ :=
    Matrix.of fun i k ↦ ((bW k : W) : EuclideanSpace ℝ (Fin p)).ofLp i
  let R₂ : Matrix (Fin p) (Fin (p - q)) ℝ :=
    Matrix.of fun i k ↦ ((bWo k : Wᗮ) : EuclideanSpace ℝ (Fin p)).ofLp i
  have hR₁ : R₁ᵀ * R₁ = 1 :=
    transpose_of_orthonormal_mul_self (W.subtypeₗᵢ.orthonormal_comp_iff.mpr bW.orthonormal)
  have hR₂ : R₂ᵀ * R₂ = 1 :=
    transpose_of_orthonormal_mul_self (Wᗮ.subtypeₗᵢ.orthonormal_comp_iff.mpr bWo.orthonormal)
  have hR₂₁ : R₂ᵀ * R₁ = 0 := transpose_cols_mul_matrix_eq_zero fun k₁ k₂ ↦ by
    rw [real_inner_comm]; exact (W.mem_orthogonal _).mp (bWo k₁).2 _ (bW k₂).2
  have hR_sum : R₁ * R₁ᵀ + R₂ * R₂ᵀ = 1 := by
    have hcard : Fintype.card (Fin q ⊕ Fin (p - q)) = Fintype.card (Fin p) := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    have hMMt := (Matrix.mul_eq_one_comm_of_card_eq (Fin q ⊕ Fin (p - q)) (Fin p) ℝ hcard).mp
      (transpose_fromCols_mul_self_aux hR₁ hR₂ hR₂₁)
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at hMMt
  have hR₂Z : R₂ᵀ * Z₂ = 0 := transpose_cols_mul_matrix_eq_zero fun k j ↦ by
    rw [real_inner_comm]
    exact (W.mem_orthogonal _).mp (bWo k).2 _ (Submodule.subset_span ⟨j, rfl⟩)
  have hQbotR₁ : Q_bot * R₁ = 0 := by
    ext i k
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (bW k).2
    rw [Finsupp.sum_fintype c (fun j a ↦ a • colZ j) fun j ↦ zero_smul ℝ (colZ j)] at hc
    have hk : ∀ l : Fin p, R₁ l k = ∑ j : Fin p, c j * Z₂ l j := fun l ↦ by
      simp [R₁, ← hc, colZ, mul_comm]
    simp_rw [Matrix.mul_apply, hk, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj := congr_fun (congr_fun hQbotZ i) j
    simp only [Matrix.mul_apply, Matrix.zero_apply] at hj
    calc ∑ x : Fin p, Q_bot i x * c j * Z₂ x j
        = c j * ∑ x : Fin p, Q_bot i x * Z₂ x j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = 0 := by rw [hj, mul_zero]
  let Q₁ : Matrix (Fin n) (Fin q) ℝ := Q_top * R₁
  have hQ₁ : Q₁ᵀ * Q₁ = 1 := by
    calc Q₁ᵀ * Q₁ = R₁ᵀ * (Q_topᵀ * Q_top) * R₁ := by
            simp only [Q₁, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = R₁ᵀ * (1 - Q_botᵀ * Q_bot) * R₁ := by rw [eq_sub_of_add_eq hQsum]
      _ = R₁ᵀ * R₁ - (Q_bot * R₁)ᵀ * (Q_bot * R₁) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
              Matrix.mul_assoc]
      _ = 1 := by rw [hR₁, hQbotR₁, Matrix.transpose_zero, Matrix.zero_mul, sub_zero]
  have hQ₁U : Q₁ᵀ * U = 0 := by
    simp only [Q₁, Matrix.transpose_mul, Matrix.mul_assoc, hQtU, Matrix.mul_zero]
  obtain ⟨Q₂, hQ₂, hQ₂U, hQ₂Q₁⟩ :=
    exists_orthonormal_cols_orth_two (by omega : p + q + (p - q) ≤ n) U Q₁
  have hQ₁Q₂ : Q₁ᵀ * Q₂ = 0 := by simpa using congrArg Matrix.transpose hQ₂Q₁
  refine ⟨Q₁ * R₁ᵀ + Q₂ * R₂ᵀ, ?_, ?_, ?_⟩
  · calc (Q₁ * R₁ᵀ + Q₂ * R₂ᵀ)ᵀ * (Q₁ * R₁ᵀ + Q₂ * R₂ᵀ)
        = R₁ * (Q₁ᵀ * Q₁) * R₁ᵀ + R₁ * (Q₁ᵀ * Q₂) * R₂ᵀ +
            (R₂ * (Q₂ᵀ * Q₁) * R₁ᵀ + R₂ * (Q₂ᵀ * Q₂) * R₂ᵀ) := by
            simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
              Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = R₁ * R₁ᵀ + R₂ * R₂ᵀ := by
            simp [hQ₁, hQ₁Q₂, hQ₂Q₁, hQ₂]
      _ = 1 := hR_sum
  · simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.add_mul, Matrix.mul_assoc, hQ₁U, hQ₂U, Matrix.mul_zero, add_zero]
  · calc (Q₁ * R₁ᵀ + Q₂ * R₂ᵀ) * Z₂
        = Q_top * ((R₁ * R₁ᵀ + R₂ * R₂ᵀ) * Z₂) := by
            simp only [Q₁, Matrix.add_mul, Matrix.mul_assoc, hR₂Z, Matrix.mul_zero, add_zero]
      _ = Q_top * Z₂ := by rw [hR_sum, Matrix.one_mul]

private lemma norm_curveVelocity_betaGeodesic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {p : ℕ} {β : ℝ} (hβ : 0 < β) {U : Matrix ι (Fin p) ℝ}
    {Q : Matrix ι κ ℝ} {A : Matrix (Fin p) (Fin p) ℝ} (B : Matrix κ (Fin p) ℝ)
    (hU : Uᵀ * U = 1) (hQ : Qᵀ * Q = 1) (hQU : Qᵀ * U = 0) (hA : Aᵀ = -A) (t : ℝ) :
    ‖TauCeti.Manifold.curveVelocity (Stiefel.modelCorners (EuclideanSpace ℝ ι) p)
        (Stiefel.betaGeodesic hβ B hU hQ hQU hA) t‖ = Real.sqrt (β * ‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  classical
  let γW := Stiefel.betaGeodesic hβ B hU hQ hQU hA
  let x := γW t
  let v := TauCeti.Manifold.curveVelocity (Stiefel.modelCorners (EuclideanSpace ℝ ι) p) γW t
  have hnorm_sq : ‖v‖ ^ 2 = β * ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [Stiefel.norm_sq_withBetaMetric x v]
    let W := Matrix.fromCols U Q * NormedSpace.exp (t • Stiefel.betaGeodesicGenerator A B β)
    let I₀ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows 1 0
    let C₁ : Matrix (Fin p ⊕ κ) (Fin p) ℝ := Matrix.fromRows A B
    let E := NormedSpace.exp (((1 - 2 * β) * t) • A)
    have hW : Wᵀ * W = 1 := by
      simp only [W, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.fromCols U Q)ᵀ,
        transpose_fromCols_mul_self_aux hU hQ hQU, Matrix.one_mul]
      exact exp_transpose_mul_self_of_skew (Stiefel.transpose_betaGeodesicGenerator hA B β) t
    have hEEt : E * Eᵀ = 1 := exp_mul_transpose_self_of_skew hA ((1 - 2 * β) * t)
    have hX_eq : Stiefel.toMatrix x.ofWithMetric = W * I₀ * E := by
      rw [Stiefel.toMatrix_ofWithMetric_betaGeodesic hβ B hU hQ hQU hA t,
        Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq, exp_stiefelTop_eq]
    have hΔ := Stiefel.withBetaTangentToMatrix_curveVelocity_betaGeodesic hβ B hU hQ hQU hA t
    rw [Stiefel.deriv_betaGeodesicMatrix, exp_stiefelTop_eq, exp_stiefelTop_eq] at hΔ
    have hI₀C₁ : I₀ᵀ * C₁ = A := by
      simp [I₀, C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
    have hvert_mat : (Stiefel.toMatrix x.ofWithMetric)ᵀ * Stiefel.withBetaTangentToMatrix x v =
        Eᵀ * A * E := by
      rw [hX_eq, hΔ]
      calc (W * I₀ * E)ᵀ * (W * C₁ * E)
          = Eᵀ * (I₀ᵀ * (Wᵀ * W) * C₁) * E := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Eᵀ * A * E := by rw [hW, Matrix.mul_one, hI₀C₁]
    have hvert_sq : ‖(Stiefel.toMatrix x.ofWithMetric)ᵀ * Stiefel.withBetaTangentToMatrix x v‖ ^ 2 =
        ‖A‖ ^ 2 := by
      rw [hvert_mat, frob_norm_sq_eq_trace_aux, frob_norm_sq_eq_trace_aux]
      calc ((Eᵀ * A * E)ᵀ * (Eᵀ * A * E)).trace
          = (Eᵀ * (Aᵀ * (E * Eᵀ) * A * E)).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((Aᵀ * A * E) * Eᵀ).trace := by rw [hEEt, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (Aᵀ * A).trace := by rw [Matrix.mul_assoc (Aᵀ * A) E Eᵀ, hEEt, Matrix.mul_one]
    have htot_sq : ‖Stiefel.withBetaTangentToMatrix x v‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
      rw [hΔ, frob_norm_sq_eq_trace_aux, frob_norm_sq_eq_trace_aux A,
        frob_norm_sq_eq_trace_aux B]
      have hC₁ : C₁ᵀ * C₁ = Aᵀ * A + Bᵀ * B := by
        simp [C₁, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
      calc ((W * C₁ * E)ᵀ * (W * C₁ * E)).trace
          = (Eᵀ * (C₁ᵀ * (Wᵀ * W) * C₁ * E)).trace := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ((C₁ᵀ * C₁ * E) * Eᵀ).trace := by rw [hW, Matrix.mul_one, Matrix.trace_mul_comm]
        _ = (Aᵀ * A).trace + (Bᵀ * B).trace := by
            rw [Matrix.mul_assoc (C₁ᵀ * C₁) E Eᵀ, hEEt, Matrix.mul_one, hC₁, Matrix.trace_add]
    have hpyth := Stiefel.norm_sq_eq_vertical_add_horizontal
      (Stiefel.transpose_toMatrix_mul_self x.ofWithMetric) (Stiefel.withBetaTangentToMatrix x v)
    have hhoriz_sq : ‖(1 - Stiefel.toMatrix x.ofWithMetric *
        (Stiefel.toMatrix x.ofWithMetric)ᵀ) * Stiefel.withBetaTangentToMatrix x v‖ ^ 2 =
        ‖B‖ ^ 2 := by linarith
    rw [hvert_sq, hhoriz_sq]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **Lemma 6.1 (Extended distance):** when $2p \le n$, appending $N$ zero rows preserves the
extended $\beta$-geodesic distance $d_\beta^{\mathrm{ext}}$ for every $\beta > 0$. -/
theorem lem_augmentedrows_edist {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaEDist (Fin (n + N)) p β hβ (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ) =
      Stiefel.betaEDist (Fin n) p β hβ U Ũ := by
  refine le_antisymm (Stiefel.betaEDist_zeroPadRows_le N hβ U Ũ) ?_
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have hUŨ : U = Ũ := Subtype.ext (funext finZeroElim); simp [hUŨ]
  · have hlt_N : p < Fintype.card (Fin (n + N)) := by simp; omega
    have h2p_N : 2 * p ≤ Fintype.card (Fin (n + N)) := by simp; omega
    obtain ⟨Q, A, B, hQtQ, hQtUN, hA, hexp, hsq⟩ :=
      Stiefel.exists_minimizing_betaGeodesic_fin_of_two_mul_le hlt_N h2p_N hβ
        (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ)
    let M : Matrix (Fin p ⊕ Fin p) (Fin p) ℝ :=
      NormedSpace.exp ((1 : ℝ) • Stiefel.betaGeodesicGenerator A B β) *
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin p) ℝ) *
        NormedSpace.exp (((1 - 2 * β) * 1) • A)
    let Z₁ : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ M (Sum.inl i) j
    let Z₂ : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ M (Sum.inr i) j
    have hM : M = Matrix.fromRows Z₁ Z₂ := by ext (i | i) j <;> rfl
    have hgeo_expand {ι : Type} (X₁ X₂ : Matrix ι (Fin p) ℝ) :
        Stiefel.betaGeodesicMatrix X₁ X₂ A B β 1 = X₁ * Z₁ + X₂ * Z₂ := by
      rw [Stiefel.betaGeodesicMatrix_def, exp_stiefelTop_eq, exp_stiefelTop_eq]
      calc Matrix.fromCols X₁ X₂ * NormedSpace.exp ((1 : ℝ) • Stiefel.betaGeodesicGenerator A B β) *
            Matrix.fromRows 1 0 * NormedSpace.exp (((1 - 2 * β) * 1) • A)
          = Matrix.fromCols X₁ X₂ * M := by simp only [M, Matrix.mul_assoc]
        _ = X₁ * Z₁ + X₂ * Z₂ := by rw [hM, Matrix.fromCols_mul_fromRows]
    let Q_top : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ Q (Fin.castAdd N i) j
    let Q_bot : Matrix (Fin N) (Fin p) ℝ := Matrix.of fun i j ↦ Q (Fin.natAdd n i) j
    have hQsum : Q_topᵀ * Q_top + Q_botᵀ * Q_bot = 1 := by
      rw [← hQtQ]; ext i j; simp [Q_top, Q_bot, Matrix.mul_apply, Fin.sum_univ_add]
    have hQtU : Q_topᵀ * Stiefel.toMatrix U = 0 := by
      ext i j
      simpa [Q_top, Matrix.mul_apply, Fin.sum_univ_add] using congr_fun (congr_fun hQtUN i) j
    rw [hgeo_expand, Stiefel.toMatrix_zeroPadRows, Stiefel.toMatrix_zeroPadRows] at hexp
    have hexp_top : Stiefel.toMatrix U * Z₁ + Q_top * Z₂ = Stiefel.toMatrix Ũ := by
      ext i j
      simpa [Q_top, Matrix.mul_apply] using congr_fun (congr_fun hexp (Fin.castAdd N i)) j
    have hQbotZ : Q_bot * Z₂ = 0 := by
      ext i j
      simpa [Q_bot, Matrix.mul_apply] using congr_fun (congr_fun hexp (Fin.natAdd n i)) j
    obtain ⟨Q_breve, hQb, hQbU, hQbZ⟩ := exists_frame_completion_for_Z h2p hQsum hQtU hQbotZ
    let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦
      (Stiefel.betaGeodesic hβ B (Stiefel.transpose_toMatrix_mul_self U) hQb hQbU hA t).ofWithMetric
    have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
        γ (Icc 0 1) :=
      (TauCeti.WithMetric.contMDiff_ofWithMetric.comp
        (Stiefel.contMDiff_betaGeodesic hβ B (Stiefel.transpose_toMatrix_mul_self U)
          hQb hQbU hA (r := 1))).contMDiffOn
    have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by
      rw [Stiefel.toMatrix_ofWithMetric_betaGeodesic, Stiefel.betaGeodesicMatrix_zero]
    have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by
      rw [Stiefel.toMatrix_ofWithMetric_betaGeodesic, hgeo_expand, hQbZ, hexp_top]
    have hlen : Stiefel.betaPathELength (Fin n) p β hβ γ 0 1 =
        ENNReal.ofReal (Real.sqrt (β * ‖A‖ ^ 2 + ‖B‖ ^ 2)) := by
      rw [Stiefel.betaPathELength_def, show (fun t ↦ Stiefel.toWithBeta hβ (γ t)) =
          Stiefel.betaGeodesic hβ B (Stiefel.transpose_toMatrix_mul_self U) hQb hQbU hA from
          funext fun t ↦ Stiefel.toWithBeta_ofWithMetric _]
      rw [TauCeti.Manifold.pathELength_eq_of_norm_curveVelocity_eq fun t _ ↦
        norm_curveVelocity_betaGeodesic hβ B (Stiefel.transpose_toMatrix_mul_self U)
          hQb hQbU hA t]
      simp
    have hlt_top := Stiefel.betaEDist_lt_top_of_card_gt hlt_N hβ
      (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ)
    rw [← ENNReal.ofReal_toReal hlt_top.ne, ← Stiefel.betaDist_def,
      ← Real.sqrt_sq (Stiefel.betaDist_nonneg hβ _ _), ← hsq, ← hlen]
    exact Stiefel.betaEDist_le_betaPathELength hβ hγ_smooth hγ0 hγ1

/-- **Lemma 6.1:** when $2p \le n$, appending $N$ zero rows preserves the $\beta$-geodesic
distance $d_\beta$ for every $\beta > 0$. -/
theorem lem_augmentedrows {n p : ℕ} (h2p : 2 * p ≤ n) {β : ℝ} (hβ : 0 < β) (N : ℕ)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    Stiefel.betaDist (Fin (n + N)) p β hβ (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ) =
      Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  rw [Stiefel.betaDist_def, Stiefel.betaDist_def, lem_augmentedrows_edist h2p hβ N U Ũ]

/-- **Consequence of Conjecture 6.2 (`Stiefel.RowAugmentationConjecture`):** for $\beta \in (0, 1]$
and $p \le n$ (with $p < n$ or $U, \tilde{U}$ in the same path component), row augmentation
preserves both `betaEDist` and `betaDist`. -/
theorem conj_rows_beta_consequence (hconj : Stiefel.RowAugmentationConjecture)
    {n p : ℕ} (hpn : p ≤ n) (N : ℕ) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hc : p < n ∨ Joined U Ũ) :
    Stiefel.betaEDist (Fin (n + N)) p β hβ (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ) =
        Stiefel.betaEDist (Fin n) p β hβ U Ũ ∧
      Stiefel.betaDist (Fin (n + N)) p β hβ (Stiefel.zeroPadRows N U) (Stiefel.zeroPadRows N Ũ) =
        Stiefel.betaDist (Fin n) p β hβ U Ũ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hUŨ : U = Ũ := Subtype.ext (funext finZeroElim); simp [hUŨ]
  · have hJ : Joined U Ũ := hc.elim
      (fun hlt ↦ let _ := Stiefel.pathConnectedSpace_stiefel_euclidean hlt
        PathConnectedSpace.joined U Ũ) id
    refine ⟨(hconj.betaEDist_zeroPadRows_eq_of_joined hp hpn N hβ hβ1 hJ).symm, ?_⟩
    rw [Stiefel.rowAugmentationConjecture_iff] at hconj
    exact (hconj n p N hp hpn β hβ hβ1 U Ũ hJ).symm

/-! ### 3. Matrix-equation existence (Lemma 6.3) -/

open scoped MatrixOrder in
/-- **Lemma 6.3:** when $3p \le n$ and $R = \frac{1}{2}(\tilde{U} - U)$, the system
$U^\top X + X^\top U = 0$, $\tilde{U}^\top X + X^\top \tilde{U} = 0$, $X^\top X = R^\top R$
admits a solution $X \in \mathbb{R}^{n \times p}$. -/
theorem lem_condforsyst {n p : ℕ} (h3p : 3 * p ≤ n)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    let R : Matrix (Fin n) (Fin p) ℝ := (1 / 2 : ℝ) • (Stiefel.toMatrix Ũ - Stiefel.toMatrix U)
    ∃ X : Matrix (Fin n) (Fin p) ℝ,
      (Stiefel.toMatrix U)ᵀ * X + Xᵀ * Stiefel.toMatrix U = 0 ∧
        (Stiefel.toMatrix Ũ)ᵀ * X + Xᵀ * Stiefel.toMatrix Ũ = 0 ∧
        Xᵀ * X = Rᵀ * R := by
  intro R
  obtain ⟨Û, hÛ, hÛU, hÛŨ⟩ := exists_orthonormal_cols_orth_two (by omega : p + p + p ≤ n)
    (Stiefel.toMatrix U) (Stiefel.toMatrix Ũ)
  have hUÛ : (Stiefel.toMatrix U)ᵀ * Û = 0 := by simpa using congrArg Matrix.transpose hÛU
  have hŨÛ : (Stiefel.toMatrix Ũ)ᵀ * Û = 0 := by simpa using congrArg Matrix.transpose hÛŨ
  let Y : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt (Rᵀ * R)
  have hpsd : (Rᵀ * R).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self R
  have hYt : Yᵀ = Y := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (Rᵀ * R))).isHermitian.eq
  have hYY : Yᵀ * Y = Rᵀ * R := by
    calc Yᵀ * Y = Y * Yᵀ := by rw [hYt]
      _ = Rᵀ * R := hpsd.sqrt_mul_transpose_sqrt
  refine ⟨Û * Y, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hUÛ, Matrix.zero_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      hÛU, Matrix.mul_zero, add_zero]
  · rw [← Matrix.mul_assoc, hŨÛ, Matrix.zero_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      hÛŨ, Matrix.mul_zero, add_zero]
  · rw [Matrix.transpose_mul, Matrix.mul_assoc Yᵀ Ûᵀ (Û * Y), ← Matrix.mul_assoc Ûᵀ Û Y, hÛ,
      Matrix.one_mul, hYY]

/-! ### 4. Linear and nonlinear upper bounds (Theorems 6.4 and 6.5) -/

private lemma thm_linearbound_edist_of_three_mul_le {n p : ℕ} (h3p : 3 * p ≤ n)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanEDist n p U Ũ ≤
      ENNReal.ofReal ((Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖) := by
  let UM := Stiefel.toMatrix U
  let ŨM := Stiefel.toMatrix Ũ
  let C : Matrix (Fin n) (Fin p) ℝ := (1 / 2 : ℝ) • (UM + ŨM)
  let R : Matrix (Fin n) (Fin p) ℝ := (1 / 2 : ℝ) • (UM - ŨM)
  obtain ⟨S, hUS, hŨS, hSS⟩ := lem_condforsyst h3p U Ũ
  have hSS' : Sᵀ * S = Rᵀ * R := by
    rw [show (1 / 2 : ℝ) • (Stiefel.toMatrix Ũ - Stiefel.toMatrix U) = -R by
      simp only [R, UM, ŨM, ← smul_neg, neg_sub], Matrix.transpose_neg, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg] at hSS
    exact hSS
  have hCS : Cᵀ * S + Sᵀ * C = 0 := by
    have h : Cᵀ * S + Sᵀ * C =
        (1 / 2 : ℝ) • ((UMᵀ * S + Sᵀ * UM) + (ŨMᵀ * S + Sᵀ * ŨM)) := by
      simp only [C, Matrix.transpose_smul, Matrix.transpose_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.add_mul, Matrix.mul_add]; ext i j; simp; ring
    rw [h, hUS, hŨS, add_zero, smul_zero]
  have hRS : Rᵀ * S + Sᵀ * R = 0 := by
    have h : Rᵀ * S + Sᵀ * R =
        (1 / 2 : ℝ) • ((UMᵀ * S + Sᵀ * UM) - (ŨMᵀ * S + Sᵀ * ŨM)) := by
      simp only [R, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub]; ext i j; simp; ring
    rw [h, hUS, hŨS, sub_zero, smul_zero]
  have hCR : Cᵀ * R + Rᵀ * C = 0 := by
    have h : Cᵀ * R + Rᵀ * C = (1 / 2 : ℝ) • (UMᵀ * UM - ŨMᵀ * ŨM) := by
      simp only [C, R, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub]; ext i j; simp; ring
    rw [h, Stiefel.transpose_toMatrix_mul_self U, Stiefel.transpose_toMatrix_mul_self Ũ,
      sub_self, smul_zero]
  have hCC_RR : Cᵀ * C + Rᵀ * R = 1 := by
    have h : Cᵀ * C + Rᵀ * R = (1 / 2 : ℝ) • (UMᵀ * UM + ŨMᵀ * ŨM) := by
      simp only [C, R, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub]; ext i j; simp; ring
    rw [h, Stiefel.transpose_toMatrix_mul_self U, Stiefel.transpose_toMatrix_mul_self Ũ]
    ext i j; simp [Matrix.one_apply]; split_ifs <;> ring
  let γM : ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun s ↦ C + Real.cos (s * Real.pi) • R + Real.sin (s * Real.pi) • S
  have hγM_orth : ∀ s, (γM s)ᵀ * γM s = 1 := fun s ↦ by
    set c := Real.cos (s * Real.pi); set d := Real.sin (s * Real.pi)
    have hexp : (C + c • R + d • S)ᵀ * (C + c • R + d • S) =
        Cᵀ * C + c • (Cᵀ * R + Rᵀ * C) + d • (Cᵀ * S + Sᵀ * C) +
          (c * d) • (Rᵀ * S + Sᵀ * R) + c ^ 2 • (Rᵀ * R) + d ^ 2 • (Sᵀ * S) := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul]; ext i j; simp; ring
    rw [show (γM s)ᵀ * γM s = (C + c • R + d • S)ᵀ * (C + c • R + d • S) from rfl, hexp,
      hCR, hCS, hRS, smul_zero, smul_zero, smul_zero, add_zero, add_zero, add_zero, hSS',
      add_assoc, ← add_smul, Real.cos_sq_add_sin_sq, one_smul, hCC_RR]
  let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p :=
    fun s ↦ Stiefel.ofMatrix (γM s) (hγM_orth s)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1
      γ (Icc 0 1) := by
    have hγM_diff : ContDiff ℝ 1 γM :=
      (contDiff_const.add ((Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).smul
        contDiff_const)).add ((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).smul
          contDiff_const)
    exact (Stiefel.codRestrict_stiefel_of_matrix hγM_diff.contMDiff hγM_orth).contMDiffOn
  have hγ0 : γ 0 = U := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix]; ext i j; simp [γM, C, R, UM, ŨM]; ring
  have hγ1 : γ 1 = Ũ := Stiefel.toMatrix_injective <| by
    rw [Stiefel.toMatrix_ofMatrix]; ext i j; simp [γM, C, R, UM, ŨM]; ring
  have hγ'_eq : ∀ s : ℝ, deriv (Stiefel.toMatrix ∘ γ) s =
      (-(Real.pi * Real.sin (s * Real.pi))) • R + (Real.pi * Real.cos (s * Real.pi)) • S := by
    intro s
    rw [show Stiefel.toMatrix ∘ γ = γM from funext fun r ↦ Stiefel.toMatrix_ofMatrix _ _]
    have hmul : HasDerivAt (fun r : ℝ ↦ r * Real.pi) Real.pi s := by
      simpa using (hasDerivAt_id s).mul_const Real.pi
    have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (r * Real.pi) • R)
        ((-(Real.pi * Real.sin (s * Real.pi))) • R) s :=
      (hmul.cos.congr_deriv (show -Real.sin (s * Real.pi) * Real.pi =
        -(Real.pi * Real.sin (s * Real.pi)) by ring)).smul_const R
    have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (r * Real.pi) • S)
        ((Real.pi * Real.cos (s * Real.pi)) • S) s :=
      (hmul.sin.congr_deriv (show Real.cos (s * Real.pi) * Real.pi =
        Real.pi * Real.cos (s * Real.pi) by ring)).smul_const S
    exact ((((hasDerivAt_const s C).add hcos).add hsin).congr_deriv
      (by simp only [zero_add])).deriv
  have hinner_RS : ⟪R, S⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hskew : (Rᵀ * S)ᵀ = -(Rᵀ * S) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]; exact eq_neg_of_add_eq_zero_right hRS
    have htr : (Rᵀ * S).trace = -(Rᵀ * S).trace := by
      conv_lhs => rw [← Matrix.trace_transpose, hskew, Matrix.trace_neg]
    linarith
  have hnorm_S : ‖S‖ ^ 2 = ‖R‖ ^ 2 := by
    rw [frob_norm_sq_eq_trace_aux, frob_norm_sq_eq_trace_aux, hSS']
  have hR_norm : ‖R‖ = (1 / 2 : ℝ) * ‖ŨM - UM‖ := by
    rw [show R = (1 / 2 : ℝ) • (UM - ŨM) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num), norm_sub_rev]
  have hspeed : ∀ s : ℝ, ‖deriv (Stiefel.toMatrix ∘ γ) s‖ = (Real.pi / 2) * ‖ŨM - UM‖ :=
    fun s ↦ by
      have horth : ⟪(-(Real.pi * Real.sin (s * Real.pi))) • R,
          (Real.pi * Real.cos (s * Real.pi)) • S⟫_ℝ = 0 := by
        rw [matrix_inner_smul_left, matrix_inner_smul_right, hinner_RS, mul_zero, mul_zero]
      have hR_t : ‖(-(Real.pi * Real.sin (s * Real.pi))) • R‖ ^ 2 =
          (-(Real.pi * Real.sin (s * Real.pi))) ^ 2 * ‖R‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hS_t : ‖(Real.pi * Real.cos (s * Real.pi)) • S‖ ^ 2 =
          (Real.pi * Real.cos (s * Real.pi)) ^ 2 * ‖R‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_S]
      have hsq : ‖deriv (Stiefel.toMatrix ∘ γ) s‖ ^ 2 = ((Real.pi / 2) * ‖ŨM - UM‖) ^ 2 := by
        rw [hγ'_eq s, norm_add_sq_real, horth, mul_zero, add_zero, hR_t, hS_t, hR_norm]
        linear_combination
          (Real.pi ^ 2 * ((1 / 2 : ℝ) * ‖ŨM - UM‖) ^ 2) * Real.cos_sq_add_sin_sq (s * Real.pi)
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hlen : Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 =
      ENNReal.ofReal ((Real.pi / 2) * ‖ŨM - UM‖) := by
    rw [Stiefel.betaPathELength_eq_ofReal_betaCurveLength zero_lt_one hγ_smooth,
      Stiefel.betaCurveLength_def]
    simp_rw [Stiefel.betaAmbientBilin_one, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
    congr 1
    exact (intervalIntegral.integral_congr fun t _ ↦ hspeed t).trans (by simp)
  rw [euclideanEDist_def, ← hlen]
  exact Stiefel.betaEDist_le_betaPathELength zero_lt_one hγ_smooth hγ0 hγ1

/-- **Theorem 6.4 (Extended distance):** for $2p \le n$ and all
$U, \tilde{U} \in \mathrm{St}(n, p)$,
$d_{\mathrm{E}}^{\mathrm{ext}}(U, \tilde{U}) \le \frac{\pi}{2} \|\tilde{U} - U\|_{\mathrm{F}}$. -/
theorem thm_linearbound_edist {n p : ℕ} (h2p : 2 * p ≤ n)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanEDist n p U Ũ ≤
      ENNReal.ofReal ((Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖) := by
  have h := thm_linearbound_edist_of_three_mul_le (by omega : 3 * p ≤ n + p)
    (Stiefel.zeroPadRows p U) (Stiefel.zeroPadRows p Ũ)
  rw [euclideanEDist_def, ← lem_augmentedrows_edist h2p zero_lt_one p U Ũ, ← euclideanEDist_def]
  have hnorm : ‖Stiefel.toMatrix (Stiefel.zeroPadRows p Ũ) -
      Stiefel.toMatrix (Stiefel.zeroPadRows p U)‖ = ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
    rw [Stiefel.toMatrix_zeroPadRows, Stiefel.toMatrix_zeroPadRows,
      ← Stiefel.zeroPadMatrixCLM_apply, ← Stiefel.zeroPadMatrixCLM_apply, ← map_sub,
      Stiefel.zeroPadMatrixCLM_apply, Stiefel.norm_zeroPadMatrix]
  rwa [hnorm] at h

/-- **Theorem 6.4:** for $2p \le n$ and all $U, \tilde{U} \in \mathrm{St}(n, p)$,
$d_{\mathrm{E}}(U, \tilde{U}) \le \frac{\pi}{2} \|\tilde{U} - U\|_{\mathrm{F}}$. -/
theorem thm_linearbound {n p : ℕ} (h2p : 2 * p ≤ n)
    (U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U Ũ ≤ (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ := by
  rw [euclideanDist_def, Stiefel.betaDist_def, ← euclideanEDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (thm_linearbound_edist h2p U Ũ)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Theorem 6.5:** for $2p \le n$ and $U, \tilde{U} \in \mathrm{St}(n, p)$ with
$\|\tilde{U} - U\|_{\mathrm{F}} \le 2$,
$d_{\mathrm{E}}(U, \tilde{U}) \le 2 \arcsin(\|\tilde{U} - U\|_{\mathrm{F}} / 2)$. -/
theorem thm_first_upper_bound {n p : ℕ} (h2p : 2 * p ≤ n)
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hle : ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤ 2) :
    euclideanDist n p U Ũ ≤ 2 * Real.arcsin (‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ / 2) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · have hUŨ : U = Ũ := Subtype.ext (funext finZeroElim); simp [euclideanDist_def, hUŨ]
  · have hpn : p < Fintype.card (Fin n) := by simp; omega
    have hpi : euclideanDist n p U Ũ ≤ Real.pi := by
      have := thm_linearbound h2p U Ũ
      nlinarith [Real.pi_pos]
    have hchord := Stiefel.two_mul_sin_betaDist_one_div_two_le_norm_sub_of_card_gt hpn
      (by simpa only [← euclideanDist_def] using hpi)
    rw [← euclideanDist_def] at hchord
    have harc := Real.arcsin_le_arcsin (by linarith :
      Real.sin (euclideanDist n p U Ũ / 2) ≤ ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ / 2)
    have hnonneg : 0 ≤ euclideanDist n p U Ũ / 2 := by
      rw [euclideanDist_def]; exact div_nonneg (Stiefel.betaDist_nonneg zero_lt_one U Ũ) zero_le_two
    rw [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)] at harc
    linarith

/-! ### 5. Spherical-cap exclusion lower bound (Lemma 6.7) and attainment (Theorem 6.8) -/

section OutsideBall

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma two_le_mul_of_stiefel_ne_and_ne_neg {n p : ℕ}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p} (hne : U ≠ Ũ) (hneg : Ũ ≠ negStiefel U) :
    2 ≤ n * p := by
  have hp_pos : 1 ≤ p := by
    by_contra hp0; have hpz : p = 0 := by omega
    subst hpz; exact hne (Subtype.ext (funext finZeroElim))
  have hpn : p ≤ n := by
    simpa using (Stiefel.exists_orthogonal_completion (Stiefel.transpose_toMatrix_mul_self U)).1
  rcases eq_or_lt_of_le hp_pos with rfl | hp2
  · by_contra hn2
    have hn1 : n = 1 := by omega
    subst hn1
    have hU0 : Stiefel.toMatrix U 0 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using
        congr_fun (congr_fun (Stiefel.transpose_toMatrix_mul_self U) 0) 0
    have hŨ0 : Stiefel.toMatrix Ũ 0 0 ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using
        congr_fun (congr_fun (Stiefel.transpose_toMatrix_mul_self Ũ) 0) 0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hŨ0.trans hU0.symm) with heq | heq_neg
    · exact hne (Stiefel.toMatrix_injective (by
        ext i j; fin_cases i; fin_cases j; exact heq.symm))
    · exact hneg (Stiefel.toMatrix_injective (by
        ext i j; fin_cases i; fin_cases j
        rw [toMatrix_negStiefel, Matrix.neg_apply]; exact heq_neg))
  · have hn2 : 2 ≤ n := by omega
    nlinarith

/-- **Lemma 6.7 (`ℝ≥0∞` path-length lower bound):** any $C^1$ curve on $[0, 1]$ from $U$ to
$\tilde{U} \neq -U$ remaining in $\{X \mid \langle X, C \rangle_{\mathrm{F}} \le
\langle U, C \rangle_{\mathrm{F}}\}$ has Euclidean length at least
$\frac{\pi}{2} \|\tilde{U} - U\|_{\mathrm{F}}$. -/
theorem lem_outsideball {n p : ℕ} {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hneg : Ũ ≠ negStiefel U) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ)
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪Stiefel.toMatrix (γ t), (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ ≤
        ⟪Stiefel.toMatrix U, (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ) :
    ENNReal.ofReal ((Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖) ≤
      Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 := by
  by_cases hUŨ : U = Ũ
  · simp [hUŨ]
  have h2np : 2 ≤ n * p := two_le_mul_of_stiefel_ne_and_ne_neg hUŨ hneg
  set m : ℕ := n * p - 1
  let e : Fin (n * p) ≃ Fin (m + 1) := finCongr (by omega : n * p = m + 1)
  let Φ : Matrix (Fin n) (Fin p) ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toFun := fun M ↦ WithLp.toLp 2 fun k ↦ (vecMat M).ofLp (e.symm k)
      map_add' := fun A B ↦ by ext k; simp [vecMat_add]
      map_smul' := fun c A ↦ by ext k; simp [vecMat_smul]
      norm_map' := fun M ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [PiLp.norm_sq_eq_of_L2, ← norm_vecMat M, PiLp.norm_sq_eq_of_L2]
        simp only [Real.norm_eq_abs, sq_abs]
        exact e.symm.sum_comp fun k ↦ ((vecMat M).ofLp k) ^ 2 }
  let C : Matrix (Fin n) (Fin p) ℝ :=
    (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)
  set r : ℝ := ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ / 2
  have hr_pos : 0 < r := half_pos <| norm_pos_iff.mpr <|
    sub_ne_zero.mpr fun heq ↦ hUŨ (Stiefel.toMatrix_injective heq.symm)
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let w : ℝ → E := fun t ↦ Φ (Stiefel.toMatrix (γ t) - C)
  have hw_ge : ∀ t ∈ Icc (0 : ℝ) 1, r ≤ ‖w t‖ := fun t ht ↦ by
    have hge_sq := (norm_sub_midpoint_ge_iff_inner_le
      (toMatrix_mem_bigSphere U) (toMatrix_mem_bigSphere Ũ)
      (toMatrix_mem_bigSphere (γ t))).mpr (hcap t ht)
    rw [show ‖w t‖ = ‖Stiefel.toMatrix (γ t) - C‖ from Φ.norm_map _]
    exact (sq_le_sq₀ hr_pos.le (norm_nonneg _)).mp hge_sq
  have hw_ne : ∀ t ∈ Icc (0 : ℝ) 1, w t ≠ 0 :=
    fun t ht ↦ norm_pos_iff.mp (hr_pos.trans_le (hw_ge t ht))
  have hw0_ne : w 0 ≠ 0 := hw_ne 0 (left_mem_Icc.mpr zero_le_one)
  let wOpen : ℝ → (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) :=
    fun t ↦ if h : t ∈ Icc (0 : ℝ) 1 then ⟨w t, hw_ne t h⟩ else ⟨w 0, hw0_ne⟩
  have hmat_smooth : ContDiffOn ℝ 1 (Stiefel.toMatrix ∘ γ) (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp
      ((Stiefel.contMDiff_toMatrix (ι := Fin n) (p := p) (r := 1)).comp_contMDiffOn hγ)
  have hw_smooth : ContDiffOn ℝ 1 w (Icc 0 1) :=
    Φ.toContinuousLinearMap.contDiff.comp_contDiffOn (hmat_smooth.sub contDiffOn_const)
  have hwOpen_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 wOpen (Icc 0 1) :=
    (TauCeti.ContMDiffOn.subtypeVal_comp_iff _ wOpen (Icc 0 1)).mp <|
      (contMDiffOn_iff_contDiffOn.mpr hw_smooth).congr fun t ht ↦ by
        dsimp only [wOpen, Function.comp_apply]; split_ifs; rfl
  let normProj : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens E) →
      Metric.sphere (0 : E) 1 := fun x ↦
    ⟨NormedSpace.normalize (x : E), mem_sphere_zero_iff_norm.2
      (NormedSpace.norm_normalize_eq_one_iff.2 x.2)⟩
  let u : ℝ → Metric.sphere (0 : E) 1 := normProj ∘ wOpen
  have hu_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) 1 u (Icc 0 1) :=
    (TauCeti.contMDiff_normalize_sphere (E := E) (n := m) (m := 1)).comp_contMDiffOn hwOpen_smooth
  have hu_coe : ∀ t ∈ Icc (0 : ℝ) 1, (u t : E) = ‖w t‖⁻¹ • w t := fun t ht ↦ by
    dsimp only [u, normProj, wOpen, Function.comp_apply]; split_ifs; rfl
  have hw1_neg : w 1 = -w 0 := by
    have hdiff_eq : Stiefel.toMatrix Ũ - C = -(Stiefel.toMatrix U - C) := by
      ext i j; simp [C]; ring
    dsimp only [w]; rw [h0, h1, hdiff_eq, map_neg]
  have hu_inner : ⟪(u 0 : E), (u 1 : E)⟫_ℝ = -1 := by
    rw [hu_coe 0 (left_mem_Icc.mpr zero_le_one), hu_coe 1 (right_mem_Icc.mpr zero_le_one),
      hw1_neg, norm_neg, smul_neg, inner_neg_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.mpr hw0_ne]
  have hpi_u : Real.pi ≤ ∫ t in (0 : ℝ)..1,
      ‖TauCeti.Manifold.curveVelocityWithin (𝓡 m) u (Icc 0 1) t‖ := by
    have hle_el : ENNReal.ofReal Real.pi ≤ Manifold.pathELength (𝓡 m) u 0 1 := by
      calc ENNReal.ofReal Real.pi
          = ENNReal.ofReal (Real.arccos ⟪(u 0 : E), (u 1 : E)⟫_ℝ) := by
              rw [hu_inner, Real.arccos_neg_one]
        _ ≤ Manifold.riemannianEDist (𝓡 m) (u 0) (u 1) :=
              TauCeti.Manifold.arccos_le_riemannianEDist_sphere (u 0) (u 1)
        _ ≤ Manifold.pathELength (𝓡 m) u 0 1 :=
              Manifold.riemannianEDist_le_pathELength hu_smooth rfl rfl zero_le_one
    rw [hu_smooth.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl] at hle_el
    exact (ENNReal.ofReal_le_ofReal_iff
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ norm_nonneg _)).mp hle_el
  have hw_deriv_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖derivWithin w (Icc 0 1) t‖ = ‖deriv (Stiefel.toMatrix ∘ γ) t‖ ∧
        r * ‖TauCeti.Manifold.curveVelocityWithin (𝓡 m) u (Icc 0 1) t‖ ≤
          ‖derivWithin w (Icc 0 1) t‖ := fun t ht ↦ by
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
    have hw_deriv : HasDerivAt w (Φ (deriv (Stiefel.toMatrix ∘ γ) t)) t :=
      Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((((hmat_smooth.contDiffWithinAt (Ioo_subset_Icc_self ht)).contDiffAt
          hnhds).differentiableAt one_ne_zero).hasDerivAt.sub_const C)
    have hdw : ‖derivWithin w (Icc 0 1) t‖ = ‖deriv (Stiefel.toMatrix ∘ γ) t‖ := by
      rw [derivWithin_of_mem_nhds hnhds, hw_deriv.deriv, Φ.norm_map]
    refine ⟨hdw, ?_⟩
    let ρ : ℝ → ℝ := fun s ↦ ‖w s‖
    let u' : E := mvfderiv (𝓡 m) ((↑) : Metric.sphere (0 : E) 1 → E) (u t)
      (TauCeti.Manifold.curveVelocity (𝓡 m) u t)
    have hu_coe_deriv : HasDerivAt (fun s ↦ (u s : E)) u' t :=
      TauCeti.Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (E := E) (n := m) (m := 1)).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity
          ((hu_smooth.contMDiffAt hnhds).mdifferentiableAt one_ne_zero))
    have hprod : HasDerivAt (fun s ↦ ρ s • (u s : E)) (ρ t • u' + deriv ρ t • (u t : E)) t :=
      (hw_deriv.differentiableAt.norm ℝ (hw_ne t (Ioo_subset_Icc_self ht))).hasDerivAt.smul
        hu_coe_deriv
    have hev_w : (fun s ↦ ρ s • (u s : E)) =ᶠ[𝓝 t] w := by
      filter_upwards [hnhds] with s hs
      simp only [ρ, hu_coe s hs, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hw_ne s hs)),
        one_smul]
    have hderiv_w := hw_deriv.unique (hprod.congr_of_eventuallyEq hev_w.symm)
    have hu_orth : ⟪u', (u t : E)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (u t) _
    have hnorm_sq : ‖deriv (Stiefel.toMatrix ∘ γ) t‖ ^ 2 =
        deriv ρ t ^ 2 + ρ t ^ 2 * ‖TauCeti.Manifold.curveVelocity (𝓡 m) u t‖ ^ 2 := by
      rw [← Φ.norm_map, hderiv_w, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, mem_sphere_zero_iff_norm.mp (u t).2,
        one_pow, mul_one, real_inner_smul_left, real_inner_smul_right, hu_orth, mul_zero, mul_zero,
        mul_zero, add_zero, TauCeti.norm_tangentSpace_sphere, add_comm]
    rw [TauCeti.Manifold.curveVelocityWithin_of_mem_nhds hnhds, hdw]
    have hsq_le : (r * ‖TauCeti.Manifold.curveVelocity (𝓡 m) u t‖) ^ 2 ≤
        ‖deriv (Stiefel.toMatrix ∘ γ) t‖ ^ 2 := by
      rw [hnorm_sq, mul_pow]
      nlinarith [sq_nonneg (deriv ρ t), sq_nonneg ‖TauCeti.Manifold.curveVelocity (𝓡 m) u t‖,
        pow_le_pow_left₀ hr_pos.le (hw_ge t (Ioo_subset_Icc_self ht)) 2]
    exact (sq_le_sq₀ (mul_nonneg hr_pos.le (norm_nonneg _)) (norm_nonneg _)).mp hsq_le
  have hint_u : IntervalIntegrable
      (fun t ↦ r * ‖TauCeti.Manifold.curveVelocityWithin (𝓡 m) u (Icc 0 1) t‖)
      MeasureTheory.volume 0 1 :=
    (continuousOn_const.mul (hu_smooth.continuousOn_norm_curveVelocityWithin
      (uniqueMDiffOn_iff_uniqueDiffOn.mpr (uniqueDiffOn_Icc zero_lt_one))))
        |>.intervalIntegrable_of_Icc zero_le_one
  have hint_γ : IntervalIntegrable
      (fun t ↦ ‖derivWithin w (Icc 0 1) t‖) MeasureTheory.volume 0 1 :=
    (hw_smooth.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      le_rfl).norm.intervalIntegrable_of_Icc zero_le_one
  have hfinal : (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
      ∫ t in (0 : ℝ)..1, ‖deriv (Stiefel.toMatrix ∘ γ) t‖ := by
    calc (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖
        = r * Real.pi := by dsimp only [r]; ring
      _ ≤ r * (∫ t in (0 : ℝ)..1,
            ‖TauCeti.Manifold.curveVelocityWithin (𝓡 m) u (Icc 0 1) t‖) :=
          mul_le_mul_of_nonneg_left hpi_u hr_pos.le
      _ ≤ ∫ t in (0 : ℝ)..1, ‖derivWithin w (Icc 0 1) t‖ := by
          rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact MeasureTheory.setIntegral_mono_on (hint_u.1.mono_set Ioo_subset_Ioc_self)
            (hint_γ.1.mono_set Ioo_subset_Ioc_self) measurableSet_Ioo
            fun t ht ↦ (hw_deriv_eq t ht).2
      _ = ∫ t in (0 : ℝ)..1, ‖deriv (Stiefel.toMatrix ∘ γ) t‖ := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
            MeasureTheory.integral_Ioc_eq_integral_Ioo]
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo
            fun t ht ↦ (hw_deriv_eq t ht).1
  rw [Stiefel.betaPathELength_eq_ofReal_betaCurveLength zero_lt_one hγ,
    Stiefel.betaCurveLength_def]
  simp_rw [Stiefel.betaAmbientBilin_one, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hfinal

/-- **Lemma 6.7 (`toReal` path-length lower bound):** real-valued path-length version of
`lem_outsideball`. -/
theorem lem_outsideball_toReal {n p : ℕ} {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hneg : Ũ ≠ negStiefel U) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ)
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪Stiefel.toMatrix (γ t), (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ ≤
        ⟪Stiefel.toMatrix U, (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ) :
    (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
      (Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1).toReal := by
  have hlt : Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 ≠ ⊤ := by
    rw [Stiefel.betaPathELength_eq_ofReal_betaCurveLength zero_lt_one hγ]
    exact ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono hlt (lem_outsideball hneg hγ h0 h1 hcap))

/-- **Lemma 6.7 (`betaCurveLength` lower bound):** ambient integral arc-length version of
`lem_outsideball`. -/
theorem lem_outsideball_betaCurveLength {n p : ℕ}
    {U Ũ : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hneg : Ũ ≠ negStiefel U) {γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) 1 γ (Icc 0 1))
    (h0 : γ 0 = U) (h1 : γ 1 = Ũ)
    (hcap : ∀ t ∈ Icc (0 : ℝ) 1,
      ⟪Stiefel.toMatrix (γ t), (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ ≤
        ⟪Stiefel.toMatrix U, (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix Ũ)⟫_ℝ) :
    (Real.pi / 2) * ‖Stiefel.toMatrix Ũ - Stiefel.toMatrix U‖ ≤
      Stiefel.betaCurveLength (Fin n) p 1 (Stiefel.toMatrix ∘ γ) := by
  rw [← Stiefel.toReal_betaPathELength_eq_betaCurveLength zero_lt_one hγ]
  exact lem_outsideball_toReal hneg hγ h0 h1 hcap

end OutsideBall

private lemma flipColsStiefel_ne_negStiefel {n p : ℕ} {S : Finset (Fin p)} (hS : S.card < p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    flipColsStiefel S U ≠ negStiefel U := by
  obtain ⟨j₀, hj₀S⟩ : ∃ j₀ : Fin p, j₀ ∉ S := by
    by_contra h; push Not at h
    have hle : (Finset.univ : Finset (Fin p)).card ≤ S.card := Finset.card_le_card fun j _ ↦ h j
    simp at hle; omega
  intro heq
  have hcol : ∀ i : Fin n, Stiefel.toMatrix U i j₀ = 0 := fun i ↦ by
    have hij := congr_fun (congr_fun (congrArg Stiefel.toMatrix heq) i) j₀
    rw [toMatrix_flipColsStiefel, toMatrix_negStiefel, flipColsSet_apply, Matrix.neg_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj₀S] at hij
    linarith
  have hdiag := congr_fun (congr_fun (Stiefel.transpose_toMatrix_mul_self U) j₀) j₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  simp_rw [Matrix.transpose_apply, hcol, zero_mul, Finset.sum_const_zero] at hdiag
  norm_num at hdiag

/-- **Theorem 6.8 (Proper-subset attainment):** for $2p \le n$, every subset
$S \subseteq \mathrm{Fin}\, p$ with $|S| < p$, and every $U \in \mathrm{St}(n, p)$, the
column-flipped pair $(U, h_S(U))$ attains the linear upper bound:
$d_{\mathrm{E}}(U, h_S(U)) = \frac{\pi}{2} \|h_S(U) - U\|_{\mathrm{F}} = \pi \sqrt{|S|}$. -/
theorem thm_reachlinearbound_subset_of_lt {n p : ℕ} (h2p : 2 * p ≤ n) {S : Finset (Fin p)}
    (hS : S.card < p) (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U (flipColsStiefel S U) =
        (Real.pi / 2) * ‖Stiefel.toMatrix (flipColsStiefel S U) - Stiefel.toMatrix U‖ ∧
      euclideanDist n p U (flipColsStiefel S U) = Real.pi * Real.sqrt (S.card : ℝ) := by
  have hpn : p < Fintype.card (Fin n) := by simp; omega
  have hneg : flipColsStiefel S U ≠ negStiefel U := flipColsStiefel_ne_negStiefel hS U
  have hle_ed : ENNReal.ofReal
      ((Real.pi / 2) * ‖Stiefel.toMatrix (flipColsStiefel S U) - Stiefel.toMatrix U‖) ≤
      euclideanEDist n p U (flipColsStiefel S U) := by
    rw [euclideanEDist_def, Stiefel.betaEDist_def]
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γW h0 h1 hγW ↦ ?_
    let γ : ℝ → TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p := fun t ↦ (γW t).ofWithMetric
    have hγ0 : γ 0 = U := by simpa [γ, Stiefel.ofWithBeta_def] using congrArg Stiefel.ofWithBeta h0
    have hγ1 : γ 1 = flipColsStiefel S U := by
      simpa [γ, Stiefel.ofWithBeta_def] using congrArg Stiefel.ofWithBeta h1
    have hcap : ∀ t ∈ Icc (0 : ℝ) 1,
        ⟪Stiefel.toMatrix (γ t),
          (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix (flipColsStiefel S U))⟫_ℝ ≤
        ⟪Stiefel.toMatrix U,
          (1 / 2 : ℝ) • (Stiefel.toMatrix U + Stiefel.toMatrix (flipColsStiefel S U))⟫_ℝ :=
      fun t _ ↦ by
        rw [toMatrix_flipColsStiefel]
        exact inner_midpoint_flipColsSet_le_self S
          (Stiefel.transpose_toMatrix_mul_self U) (Stiefel.transpose_toMatrix_mul_self (γ t))
    have hlen : Stiefel.betaPathELength (Fin n) p 1 zero_lt_one γ 0 1 =
        Manifold.pathELength (Stiefel.modelCorners (EuclideanSpace ℝ (Fin n)) p) γW 0 1 := by
      rw [Stiefel.betaPathELength_def]; simp only [γ, Stiefel.toWithBeta_ofWithMetric]
    rw [← hlen]
    exact lem_outsideball hneg (TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn hγW)
      hγ0 hγ1 hcap
  have hlt_top : euclideanEDist n p U (flipColsStiefel S U) ≠ ⊤ := by
    rw [euclideanEDist_def]; exact (Stiefel.betaEDist_lt_top_of_card_gt hpn zero_lt_one U _).ne
  have hge : (Real.pi / 2) * ‖Stiefel.toMatrix (flipColsStiefel S U) - Stiefel.toMatrix U‖ ≤
      euclideanDist n p U (flipColsStiefel S U) := by
    rw [euclideanDist_def, Stiefel.betaDist_def, ← euclideanEDist_def]
    exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le (ENNReal.toReal_mono hlt_top hle_ed)
  have heq : euclideanDist n p U (flipColsStiefel S U) =
      (Real.pi / 2) * ‖Stiefel.toMatrix (flipColsStiefel S U) - Stiefel.toMatrix U‖ :=
    le_antisymm (thm_linearbound h2p U _) hge
  refine ⟨heq, ?_⟩
  rw [heq, toMatrix_flipColsStiefel,
    norm_flipColsSet_sub_self S (Stiefel.transpose_toMatrix_mul_self U)]
  ring

/-- **Theorem 6.8 ($k < p$ case):** for $2p \le n$, $1 \le k < p$, and any
$U \in \mathrm{St}(n, p)$, the prefix flip $h_k(U)$ attains the linear upper bound
$d_{\mathrm{E}}(U, h_k(U)) = \frac{\pi}{2} \|h_k(U) - U\|_{\mathrm{F}} = \pi \sqrt{k}$, and
$\widehat{M}_{\mathrm{E}}(2\sqrt{k}) = M_{\mathrm{E}}(2\sqrt{k})$. -/
theorem thm_reachlinearbound_of_lt {n p k : ℕ} (h2p : 2 * p ≤ n) (hk1 : 1 ≤ k) (hkp : k < p)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    euclideanDist n p U (flipFirstColsStiefel k U) =
        (Real.pi / 2) * ‖Stiefel.toMatrix (flipFirstColsStiefel k U) - Stiefel.toMatrix U‖ ∧
      euclideanDist n p U (flipFirstColsStiefel k U) = Real.pi * Real.sqrt (k : ℝ) ∧
      MHatE (2 * Real.sqrt (k : ℝ)) = MBeta n p 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) := by
  let S : Finset (Fin p) := Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < k
  have hS_card : S.card = k := by
    have hbij : S = Finset.univ.map ⟨Fin.castLE hkp.le, Fin.castLE_injective hkp.le⟩ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hflip_eq : flipFirstColsStiefel k U = flipColsStiefel S U := Stiefel.toMatrix_injective <| by
    rw [toMatrix_flipFirstColsStiefel, toMatrix_flipColsStiefel, flipFirstCols_eq_flipColsSet]
  have hsub := thm_reachlinearbound_subset_of_lt h2p (hS_card ▸ hkp) U
  rw [← hflip_eq, hS_card] at hsub
  refine ⟨hsub.1, hsub.2, ?_⟩
  have hnorm : ‖Stiefel.toMatrix (flipFirstColsStiefel k U) - Stiefel.toMatrix U‖ =
      2 * Real.sqrt (k : ℝ) := by
    rw [toMatrix_flipFirstColsStiefel]
    exact norm_flipFirstCols_sub_self hkp.le (Stiefel.transpose_toMatrix_mul_self U)
  have hM_le : MBeta n p 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) ≤ Real.pi * Real.sqrt (k : ℝ) := by
    rw [MBeta_def]
    refine csSup_le ⟨euclideanDist n p U (flipFirstColsStiefel k U),
        ⟨U, flipFirstColsStiefel k U, hnorm, euclideanDist_def _ _ _ _⟩⟩ ?_
    rintro d ⟨U', Ũ', hδ', rfl⟩
    have hbd := thm_linearbound h2p U' Ũ'
    rw [euclideanDist_def] at hbd; rw [hδ'] at hbd; linarith
  have hM_eq : MBeta n p 1 zero_lt_one (2 * Real.sqrt (k : ℝ)) = Real.pi * Real.sqrt (k : ℝ) :=
    le_antisymm hM_le <| by
      rw [← hsub.2, euclideanDist_def]
      exact le_MBeta_of_dist_eq (by omega) zero_lt_one hnorm
  rw [hM_eq, MHatE_def]
  have hk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  split_ifs with hle2
  · have hsqrt1 : Real.sqrt (k : ℝ) = 1 := by linarith
    rw [hsqrt1, mul_one, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.arcsin_one]; ring
  · ring

/-- **Theorem 6.8 (Subset-flip family of size $2^p$):** for $2p \le n$ and any
$U \in \mathrm{St}(n, p)$, the family $\{h_S(U) \mid S \subseteq \mathrm{Fin}\, p\}$ has
cardinality $2^p$, and every proper subset $S$ ($|S| < p$) attains
$d_{\mathrm{E}}(U, h_S(U)) = \pi \sqrt{|S|}$. -/
theorem thm_reachlinearbound_card_image {n p : ℕ} (h2p : 2 * p ≤ n)
    (U : TauCeti.stiefel (EuclideanSpace ℝ (Fin n)) p) :
    (Finset.univ.image (fun S : Finset (Fin p) ↦ flipColsStiefel S U)).card = 2 ^ p ∧
      ∀ S : Finset (Fin p), S.card < p →
        euclideanDist n p U (flipColsStiefel S U) = Real.pi * Real.sqrt (S.card : ℝ) := by
  have hinj : Function.Injective (fun S : Finset (Fin p) ↦ flipColsStiefel S U) := fun S T hST ↦
    flipColsSet_injective (Stiefel.transpose_toMatrix_mul_self U)
      (by simpa [toMatrix_flipColsStiefel] using congrArg Stiefel.toMatrix hST)
  refine ⟨?_, fun S hS ↦ (thm_reachlinearbound_subset_of_lt h2p hS U).2⟩
  rw [Finset.card_image_of_injective _ hinj]; simp

end

end Papers.arxiv_2408_07072
