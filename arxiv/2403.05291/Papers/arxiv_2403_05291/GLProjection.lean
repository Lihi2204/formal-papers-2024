module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Polar Unitary Projection $GL_N(\mathbb{C}) \to U(N)$

Formalization of the polar / SVD unitary projection from Section III (`arXiv:2403.05291v3`,
"Model calculation"):
1. Positive-definite Hermitian factor $P_g = (g^\dagger g)^{1/2}$ (`polarPositivePart`) and polar
   unitary projection $U_g = g (g^\dagger g)^{-1/2} \in U(N)$ (`polarUnitaryProj`).
2. Singular value decomposition existence (`exists_svd_of_isUnit`), characterization
   $U \Sigma V^\dagger \mapsto U V^\dagger$ (`polarUnitaryProj_eq_mul_star_of_svd`), identity on
   $U(N)$ (`polarUnitaryProj_of_mem_unitaryGroup`), and invertible straight-line homotopy
   $s \mapsto U_g ((1 - s) I + s P_g)$ in $GL_N(\mathbb{C})$ (`polarHomotopy_isUnit`).
3. Non-diagonalizable exceptional-point witness `exists_nonDiagonalizable_isUnit_polarUnitaryProj`.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-- Positive-definite Hermitian factor $P_g = (g^\dagger g)^{1/2}$ in the polar decomposition
$g = U_g P_g$ of an invertible complex matrix $g \in GL_N(\mathbb{C})$ (Section III). -/
noncomputable def polarPositivePart {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ)
    (_hg : IsUnit g) : Matrix (Fin N) (Fin N) ℂ :=
  CFC.sqrt (gᴴ * g)

theorem polarPositivePart_def {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    polarPositivePart g hg = CFC.sqrt (gᴴ * g) := by rfl

/-- `polarPositivePart g hg` is positive semidefinite in the matrix Loewner order. -/
theorem polarPositivePart_nonneg {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    0 ≤ polarPositivePart g hg :=
  CFC.sqrt_nonneg (gᴴ * g)

/-- `polarPositivePart g hg` is Hermitian. -/
theorem polarPositivePart_isHermitian {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    (polarPositivePart g hg).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.1 (polarPositivePart_nonneg g hg)).isHermitian

/-- Squaring `polarPositivePart g hg` recovers $g^\dagger g$. -/
theorem polarPositivePart_mul_self {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    polarPositivePart g hg * polarPositivePart g hg = gᴴ * g :=
  CFC.sqrt_mul_sqrt_self (gᴴ * g) (Matrix.posSemidef_conjTranspose_mul_self g).nonneg

/-- `polarPositivePart g hg` is strictly positive definite when $g \in GL_N(\mathbb{C})$. -/
theorem polarPositivePart_posDef {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    (polarPositivePart g hg).PosDef := by
  have hpsd : (polarPositivePart g hg).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.1 (polarPositivePart_nonneg g hg)
  have hunit_hg : IsUnit (gᴴ * g) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact hg.star.mul hg
  have hunit_p : IsUnit (polarPositivePart g hg) := by
    have hmul : IsUnit (polarPositivePart g hg * polarPositivePart g hg) := by
      rwa [polarPositivePart_mul_self g hg]
    exact isUnit_of_mul_isUnit_left hmul
  rw [hpsd.isHermitian.posDef_iff_eigenvalues_pos]
  intro i
  have hnonneg : 0 ≤ hpsd.isHermitian.eigenvalues i := hpsd.eigenvalues_nonneg i
  have hne : hpsd.isHermitian.eigenvalues i ≠ 0 := by
    intro hzero
    have hdet : (polarPositivePart g hg).det = 0 := by
      rw [hpsd.isHermitian.det_eq_prod_eigenvalues]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hzero])
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit_p).ne_zero hdet
  exact lt_of_le_of_ne hnonneg hne.symm

/-- `polarPositivePart g hg` is invertible. -/
theorem isUnit_polarPositivePart {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    IsUnit (polarPositivePart g hg) :=
  (polarPositivePart_posDef g hg).isUnit

/-- The polar factor $g (g^\dagger g)^{-1/2}$ belongs to the unitary group $U(N)$
(Section III). -/
theorem polarUnitaryProj_mem_unitaryGroup {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    g * (polarPositivePart g hg)⁻¹ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  set P := polarPositivePart g hg
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_polarPositivePart g hg)
  have hP_star : star P = P := (polarPositivePart_isHermitian g hg).eq
  have hPinv_star : star P⁻¹ = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hP_star]
  have hPinv_mul : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hmul_Pinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  calc star (g * P⁻¹) * (g * P⁻¹)
      = star P⁻¹ * (star g * g) * P⁻¹ := by simp only [star_mul, Matrix.mul_assoc]
    _ = P⁻¹ * (P * P) * P⁻¹ := by
          rw [hPinv_star, Matrix.star_eq_conjTranspose, ← polarPositivePart_mul_self g hg]
    _ = (P⁻¹ * P) * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hPinv_mul, hmul_Pinv, Matrix.mul_one]

/-- Polar / SVD unitary projection $GL_N(\mathbb{C}) \to U(N)$ mapping
$g \mapsto g (g^\dagger g)^{-1/2}$ (Section III, $g = U \Sigma V^\dagger \mapsto U V^\dagger$). -/
noncomputable def polarUnitaryProj {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    Matrix.unitaryGroup (Fin N) ℂ :=
  ⟨g * (polarPositivePart g hg)⁻¹, polarUnitaryProj_mem_unitaryGroup g hg⟩

@[simp] theorem polarUnitaryProj_coe {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) = g * (polarPositivePart g hg)⁻¹ := by
  rfl

/-- **SVD Characterization of Unitary Projection**: if $g = U \Sigma V^\dagger$ with
$U, V \in U(N)$ and $\Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_N)$ ($\sigma_i > 0$), then
`polarUnitaryProj g hg` equals $U V^\dagger$, independent of the choice of SVD (Section III). -/
theorem polarUnitaryProj_eq_mul_star_of_svd {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ)
    (hg : IsUnit g) (U V : Matrix.unitaryGroup (Fin N) ℂ) (σ : Fin N → ℝ)
    (hσ : ∀ i : Fin N, 0 < σ i)
    (hsvd : g = (U : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * star (V : Matrix (Fin N) (Fin N) ℂ)) :
    (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) =
      (U : Matrix (Fin N) (Fin N) ℂ) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
  set MU : Matrix (Fin N) (Fin N) ℂ := (U : Matrix (Fin N) (Fin N) ℂ)
  set MV : Matrix (Fin N) (Fin N) ℂ := (V : Matrix (Fin N) (Fin N) ℂ)
  set D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (σ i : ℂ))
  set Dinv : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ ((σ i)⁻¹ : ℂ))
  set B : Matrix (Fin N) (Fin N) ℂ := MV * D * star MV
  set Binv : Matrix (Fin N) (Fin N) ℂ := MV * Dinv * star MV
  have hU_star : star MU * MU = 1 := Matrix.UnitaryGroup.star_mul_self U
  have hV_star : star MV * MV = 1 := Matrix.UnitaryGroup.star_mul_self V
  have hV_mul_star : MV * star MV = 1 := Matrix.mem_unitaryGroup_iff.mp V.2
  have hD_star : star D = D := by
    ext i j
    simp only [D, Matrix.star_apply, Matrix.diagonal_apply, eq_comm]
    split_ifs with h
    · subst h; simp
    · simp
  have hB_nonneg : 0 ≤ B := by
    have hD_psd : D.PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by exact_mod_cast (hσ i).le
    have hB_psd : B.PosSemidef := by
      simpa only [B, Matrix.star_eq_conjTranspose] using
        hD_psd.mul_mul_conjTranspose_same MV
    exact hB_psd.nonneg
  have hB_sq : B * B = gᴴ * g := by
    have h1 : B * B = MV * (D * D) * star MV := by
      calc (MV * D * star MV) * (MV * D * star MV)
          = MV * D * (star MV * MV) * D * star MV := by simp only [Matrix.mul_assoc]
        _ = MV * (D * D) * star MV := by rw [hV_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : gᴴ * g = MV * (D * D) * star MV := by
      rw [hsvd, ← Matrix.star_eq_conjTranspose]
      calc star (MU * D * star MV) * (MU * D * star MV)
          = MV * star D * (star MU * MU) * D * star MV := by
              simp only [star_mul, star_star, Matrix.mul_assoc]
        _ = MV * (D * D) * star MV := by
              rw [hU_star, hD_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    exact h1.trans h2.symm
  have hP_eq : polarPositivePart g hg = B := by
    rw [polarPositivePart_def]
    exact CFC.sqrt_unique hB_sq hB_nonneg
  have hD_inv : D * Dinv = 1 := by
    ext i j
    simp only [D, Dinv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ i).ne')]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [hij]
  have hB_inv : B⁻¹ = Binv := by
    apply Matrix.inv_eq_right_inv
    calc B * Binv
        = MV * D * (star MV * MV) * Dinv * star MV := by simp only [B, Binv, Matrix.mul_assoc]
      _ = MV * (D * Dinv) * star MV := by rw [hV_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD_inv, Matrix.mul_one, hV_mul_star]
  rw [polarUnitaryProj_coe, hP_eq, hB_inv, hsvd]
  calc (MU * D * star MV) * (MV * Dinv * star MV)
      = MU * D * (star MV * MV) * Dinv * star MV := by simp only [Matrix.mul_assoc]
    _ = MU * (D * Dinv) * star MV := by rw [hV_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = MU * star MV := by rw [hD_inv, Matrix.mul_one]

/-- The polar unitary projection fixes matrices already in $U(N)$. -/
theorem polarUnitaryProj_of_mem_unitaryGroup {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ)
    (hg : IsUnit g) (hgU : g ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) = g := by
  have hgg : gᴴ * g = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hgU
  have hP : polarPositivePart g hg = 1 := by
    rw [polarPositivePart_def, hgg, CFC.sqrt_one]
  rw [polarUnitaryProj_coe, hP, inv_one, Matrix.mul_one]

/-- Straight-line homotopy $s \mapsto U_g ((1 - s) I + s P_g)$ ($s \in [0, 1]$) in
$GL_N(\mathbb{C})$ from the unitary projection $U_g$ ($s = 0$) to $g$ ($s = 1$). -/
theorem polarHomotopy_isUnit {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit ((polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) *
      ((1 - (s : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) +
        (s : ℂ) • polarPositivePart g hg)) := by
  set P := polarPositivePart g hg
  have hP_pos : P.PosDef := polarPositivePart_posDef g hg
  have hM_herm : ((1 - (s : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • P).IsHermitian := by
    have h1 : ((1 - (s : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        star_sub, star_one, Complex.star_def, Complex.conj_ofReal]
    have h2 : ((s : ℂ) • P).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP_pos.isHermitian.eq,
        Complex.star_def, Complex.conj_ofReal]
    exact h1.add h2
  have hM_pos : ((1 - (s : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • P).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun x hx ↦ ?_⟩
    have hx1 : 0 < RCLike.re (star x ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)) :=
      Matrix.PosDef.one.re_dotProduct_pos hx
    have hx2 : 0 < RCLike.re (star x ⬝ᵥ (P *ᵥ x)) := hP_pos.re_dotProduct_pos hx
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hs0 : 0 ≤ s := hs.1
    have hdot : star x ⬝ᵥ
        (((1 - (s : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) + (s : ℂ) • P) *ᵥ x) =
        ((1 - s : ℝ) : ℂ) * (star x ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)) +
        (s : ℂ) * (star x ⬝ᵥ (P *ᵥ x)) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hdot, Complex.lt_def]
    refine ⟨?_, ?_⟩
    · simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      by_cases hs_zero : s = 0
      · subst hs_zero
        simpa using hx1
      · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
        have hterm1 : 0 ≤ (1 - s) * (star x ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℂ) *ᵥ x)).re :=
          mul_nonneg h1s hx1.le
        have hterm2 : 0 < s * (star x ⬝ᵥ (P *ᵥ x)).re := mul_pos hs_pos hx2
        linarith
    · have him1 : (star x ⬝ᵥ x).im = 0 := by
        have h := (Complex.lt_def.mp (Matrix.PosDef.one.dotProduct_mulVec_pos hx)).2.symm
        simpa only [Matrix.one_mulVec, Complex.zero_im] using h
      have him2 : (star x ⬝ᵥ (P *ᵥ x)).im = 0 :=
        (Complex.lt_def.mp (hP_pos.dotProduct_mulVec_pos hx)).2.symm
      simp [him1, him2]
  have hU_unit : IsUnit (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) :=
    ⟨⟨(polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ),
      star (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ),
      Matrix.mem_unitaryGroup_iff.mp (polarUnitaryProj g hg).2,
      Matrix.mem_unitaryGroup_iff'.mp (polarUnitaryProj g hg).2⟩, rfl⟩
  exact hU_unit.mul hM_pos.isUnit

/-- **Singular Value Decomposition of $GL_N(\mathbb{C})$**: every invertible matrix
$g \in GL_N(\mathbb{C})$ decomposes as $g = U \Sigma V^\dagger$ with $U, V \in U(N)$ and
$\Sigma = \mathrm{diag}(\sigma_1, \dots, \sigma_N)$ having strictly positive singular values
$\sigma_i > 0$, realized via the spectral decomposition of the positive-definite Hermitian factor
$P_g = V \Sigma V^\dagger$ and $U = U_g V$ (Section III). -/
theorem exists_svd_of_isUnit {N : ℕ} (g : Matrix (Fin N) (Fin N) ℂ) (hg : IsUnit g) :
    ∃ (U V : Matrix.unitaryGroup (Fin N) ℂ) (σ : Fin N → ℝ),
      (∀ i, 0 < σ i) ∧
      g = (U : Matrix (Fin N) (Fin N) ℂ) *
        Matrix.diagonal (fun i ↦ (σ i : ℂ)) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
  set P := polarPositivePart g hg
  have hP_pos : P.PosDef := polarPositivePart_posDef g hg
  have hP_herm : P.IsHermitian := hP_pos.isHermitian
  set V : Matrix.unitaryGroup (Fin N) ℂ := hP_herm.eigenvectorUnitary
  set σ : Fin N → ℝ := hP_herm.eigenvalues
  have hσ : ∀ i : Fin N, 0 < σ i := (hP_herm.posDef_iff_eigenvalues_pos).mp hP_pos
  have hP_eq : P = (V : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.diagonal (fun i ↦ (σ i : ℂ)) * star (V : Matrix (Fin N) (Fin N) ℂ) := by
    have hst := hP_herm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hst
    exact hst
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp (isUnit_polarPositivePart g hg)
  have hgP : g = (polarUnitaryProj g hg : Matrix (Fin N) (Fin N) ℂ) * P := by
    rw [polarUnitaryProj_coe, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP_det, Matrix.mul_one]
  refine ⟨polarUnitaryProj g hg * V, V, σ, hσ, ?_⟩
  conv_lhs => rw [hgP, hP_eq]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]

/-- Explicit non-diagonalizable invertible $2 \times 2$ Jordan block
$g = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in GL_2(\mathbb{C})$ (exceptional point),
showing that `IsUnit g` and `(polarUnitaryProj g hg : Matrix (Fin 2) (Fin 2) ℂ) ∈ U(2)` hold
even when $g$ is not diagonalizable (Section III, "Model calculation"). -/
theorem exists_nonDiagonalizable_isUnit_polarUnitaryProj :
    ∃ (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : IsUnit g),
      ¬ g.IsDiagonalizable ∧
      (polarUnitaryProj g hg : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  let g : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 1
  have hdet : g.det = 1 := by
    rw [Matrix.det_fin_two]
    simp [g]
  have hg : IsUnit g := (Matrix.isUnit_iff_isUnit_det g).mpr (by rw [hdet]; exact isUnit_one)
  have hsub : g - (1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g]
  have hnd : ¬ g.IsDiagonalizable := by
    intro hdiag
    have hnil : ¬ (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)).IsDiagonalizable :=
      Matrix.not_isDiagonalizable_single_zero_one.2.2
    rw [← hsub] at hnil
    exact hnil (hdiag.sub_smul_one 1)
  exact ⟨g, hg, hnd, (polarUnitaryProj g hg).2⟩

end Papers.arxiv_2403_05291
