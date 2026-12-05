module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Kazan, Mustafa Altın, "A Geometric
   Application of Soliton Surfaces associated with the Betchov-Da Rios Equation using an
   Extended Darboux Frame Field in $E^{4}$", arXiv:2406.05139 (v1),
   https://arxiv.org/abs/2406.05139. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.SurfaceFourSpace.QuadraticPair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_05139.Characterizations

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Curvature Ellipse and Wintgen Ideal Betchov–Da Rios Soliton Surfaces in $\mathbb{R}^4$

This module formalizes under standard Lean axioms the curvature ellipse, Mochida–Romero-Fuster
and Ruas point classifications, Wintgen's inequality, circle characterization of Wintgen equality,
and Wintgen ideal (superconformal) Betchov–Da Rios soliton surfaces in $\mathbb{R}^4$ equipped
with the extended Darboux frame field of the second kind (`ED²`-frame), corresponding to Sections
4 and 5 of Ahmet Kazan and Mustafa Altın, arXiv:2406.05139v1:
1. **Curvature ellipse and trigonometric parameterization**: `curvatureEllipse`, `ellipseVecB`,
   `ellipseVecC`, double-angle formula, normal coordinates, and `curvatureEllipse_eq_Icc`.
2. **Mochida–Romero-Fuster–Ruas invariants, `QuadraticPair` bridge, and point classification**:
   `ellipseSylvesterMatrix`, `ellipseDelta`, `ellipseMatrixA`, positively-oriented counterparts,
   `SurfaceFourSpace.QuadraticPair` bridges, rank equivalences, and full point classification.
3. **Wintgen inequality, circle characterization, and Wintgen ideal soliton surfaces**: exact
   defect identities, $K + |K_N| \le \|\vec{H}\|^2$, circle equivalence, and Wintgen ideal loci.

## Source correspondence & errata
* Section 4 (`arXiv:2406.05139v1`, lines 1305–1508): Eqs. `(4.1)`–`(4.4)` and Theorem 9. When
  $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 + a_{23}^2 = 0$ and $\kappa_g^2 = 0$, $a_{23} = 0$
  gives $\mathrm{rank}(A(p)) = 1$, so opposite signs of $a_{34}$ and $\kappa_n \tau_g^1$ yield
  `IsRealInflectionPoint` and `¬ IsNonDegenerateParabolicPoint`.
* Section 5 (`arXiv:2406.05139v1`, lines 1510–1556): Wintgen's inequality, Eq. `(5.1)`, and
  Theorem 10. $|K_N|$ yields both branches $a_{34} = \kappa_n^2 \tau_g^1 (\kappa_n \mp
  2 \kappa_g^2)$, specializing under $\tau_g^1 > 0$ and $K_N \ge 0$ to $\kappa_n - 2 \kappa_g^2$.
  See `README.md#formalization-notes`.
-/

public section
open Matrix WithLp
open scoped ContDiff Matrix Real RealInnerProductSpace Topology
noncomputable section
namespace Papers.arxiv_2406_05139
namespace BetchovDaRiosED2Surface

private lemma eq_zero_of_sq_eq_zero {x : ℝ} (h : x ^ 2 = 0) : x = 0 := sq_eq_zero_iff.mp h
private lemma exists_angle_mem_Icc_of_sq_add_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have h1mx : 1 - x ^ 2 = y ^ 2 := by linarith
  by_cases hy : 0 ≤ y
  · exact ⟨Real.arccos x, ⟨Real.arccos_nonneg x, (Real.arccos_le_pi x).trans
      (by linarith [Real.pi_pos])⟩, Real.cos_arccos hx1 hx2,
      by rw [Real.sin_arccos, h1mx, Real.sqrt_sq hy]⟩
  · push Not at hy
    refine ⟨2 * Real.pi - Real.arccos x, ⟨by linarith [Real.arccos_le_pi x, Real.pi_pos],
      by linarith [Real.arccos_nonneg x]⟩, by rw [Real.cos_two_pi_sub, Real.cos_arccos hx1 hx2],
      ?_⟩
    rw [show Real.sin (2 * Real.pi - Real.arccos x) = -Real.sin (Real.arccos x) by
      rw [Real.sin_sub, Real.sin_two_pi, Real.cos_two_pi]; ring,
      Real.sin_arccos, h1mx, Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]
private lemma det_sylvester4 (a b c l m n : ℝ) :
    Matrix.det (Matrix.of ![![a, 2 * b, c, 0], ![l, 2 * m, n, 0],
      ![0, a, 2 * b, c], ![0, l, 2 * m, n]]) =
      -((a * n - c * l) ^ 2 - 4 * (a * m - b * l) * (b * n - c * m)) := by
  rw [Matrix.det_succ_row_zero]; simp only [Fin.sum_univ_four, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.det_fin_three, Fin.succAbove]; norm_num; ring
private lemma rank_two_by_three_le_one_of_minors_zero {a b c l m n : ℝ}
    (h1 : a * m - b * l = 0) (h2 : a * n - c * l = 0) (h3 : b * n - c * m = 0) :
    Matrix.rank (Matrix.of ![![a, b, c], ![l, m, n]]) ≤ 1 := by
  by_cases ha : a ≠ 0
  · exact (show Matrix.of ![![a, b, c], ![l, m, n]] = Matrix.vecMulVec ![1, l / a] ![a, b, c] by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.vecMulVec_apply] <;>
        field_simp [ha] <;> linarith) ▸ Matrix.rank_vecMulVec_le _ _
  · push Not at ha; by_cases hb : b ≠ 0
    · exact (show Matrix.of ![![a, b, c], ![l, m, n]] = Matrix.vecMulVec ![1, m / b] ![a, b, c] by
        ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.vecMulVec_apply] <;>
          field_simp [hb] <;> linarith) ▸ Matrix.rank_vecMulVec_le _ _
    · push Not at hb; by_cases hc : c ≠ 0
      · exact (show Matrix.of ![![a, b, c], ![l, m, n]] =
          Matrix.vecMulVec ![1, n / c] ![a, b, c] by
            ext i j; fin_cases i <;> fin_cases j <;> dsimp [Matrix.vecMulVec_apply] <;>
              field_simp [hc] <;> linarith) ▸ Matrix.rank_vecMulVec_le _ _
      · push Not at hc
        exact (show Matrix.of ![![a, b, c], ![l, m, n]] = Matrix.vecMulVec ![0, 1] ![l, m, n] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, Matrix.vecMulVec_apply]) ▸
          Matrix.rank_vecMulVec_le _ _
private lemma rank_two_by_three_eq_two_of_minors_ne_zero {a b c l m n : ℝ}
    (h : a * m - b * l ≠ 0 ∨ a * n - c * l ≠ 0 ∨ b * n - c * m ≠ 0) :
    Matrix.rank (Matrix.of ![![a, b, c], ![l, m, n]]) = 2 := by
  set A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![a, b, c], ![l, m, n]]
  rw [← Matrix.rank_self_mul_transpose]
  have hdet_eq : (A * Aᵀ).det = (a * m - b * l) ^ 2 + (a * n - c * l) ^ 2 +
      (b * n - c * m) ^ 2 := by
    rw [Matrix.det_fin_two]; simp only [A, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]; dsimp; ring
  have hpos : 0 < (A * Aᵀ).det := by
    rw [hdet_eq]; rcases h with h1 | h2 | h3
    · linarith [sq_pos_of_ne_zero h1, sq_nonneg (a * n - c * l), sq_nonneg (b * n - c * m)]
    · linarith [sq_nonneg (a * m - b * l), sq_pos_of_ne_zero h2, sq_nonneg (b * n - c * m)]
    · linarith [sq_nonneg (a * m - b * l), sq_nonneg (a * n - c * l), sq_pos_of_ne_zero h3]
  simpa using Matrix.rank_of_det_ne_zero hpos.ne'
private lemma one_le_rank_two_by_three_of_entry {a b c l m n : ℝ} (hl : l ≠ 0) :
    1 ≤ Matrix.rank (Matrix.of ![![a, b, c], ![l, m, n]]) := by
  set A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![a, b, c], ![l, m, n]]
  have hB : (A.submatrix (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0)).rank = 1 :=
    (Matrix.rank_of_det_ne_zero (by simpa [A, Matrix.det_fin_one] using hl)).trans
      (Fintype.card_fin 1)
  exact hB ▸ Matrix.rank_submatrix_le A (fun _ ↦ 1) (fun _ ↦ 0)
private lemma inner_TD_frame (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S.domain) : ⟪S.T p, S.T p⟫ = 1 ∧ ⟪S.D p, S.D p⟫ = 1 ∧ ⟪S.D p, S.T p⟫ = 0 :=
  ⟨by rw [real_inner_self_eq_norm_sq, S.unit_T' hp, one_pow],
   by rw [real_inner_self_eq_norm_sq, S.unit_D' hp, one_pow],
   by rw [real_inner_comm]; exact S.orth_TD'⟩
private lemma inner_EN_frame (S : BetchovDaRiosED2Surface) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ S.domain) : ⟪S.E p, S.E p⟫ = 1 ∧ ⟪S.N p, S.N p⟫ = 1 ∧ ⟪S.N p, S.E p⟫ = 0 :=
  ⟨by rw [real_inner_self_eq_norm_sq, S.unit_E hp, one_pow],
   by rw [real_inner_self_eq_norm_sq, S.unit_N' hp, one_pow],
   by rw [real_inner_comm]; exact S.orth_EN hp⟩

/-! ### 1. Curvature Ellipse and Trigonometric Parameterization -/

section CurvatureEllipseParam
variable (S : BetchovDaRiosED2Surface)
section EllipseDefs
variable (p : EuclideanSpace ℝ (Fin 2))
/-- Curvature ellipse $E(p) = \{\mathrm{II}_p(v, v) : \|d\Omega_p(v)\| = 1\}$ at `p`. -/
def curvatureEllipse : Set (EuclideanSpace ℝ (Fin 4)) :=
  { w | ∃ v : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ S.Ω p v‖ = 1 ∧ TauCeti.secondFundamentalForm ℝ S.Ω p v v = w }
/-- First semi-axis generator $\vec{B}(p)$ of the curvature ellipse. -/
def ellipseVecB : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • (TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU tangentBasisU -
    TauCeti.secondFundamentalForm ℝ S.Ω p (S.tangentBasisD p) (S.tangentBasisD p))
/-- Second semi-axis generator $\vec{C}(p) = \mathrm{II}_p(X_1, X_2)$ of the curvature ellipse. -/
def ellipseVecC : EuclideanSpace ℝ (Fin 4) :=
  TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU (S.tangentBasisD p)
theorem curvatureEllipse_def : S.curvatureEllipse p = { w | ∃ v : EuclideanSpace ℝ (Fin 2),
    ‖fderiv ℝ S.Ω p v‖ = 1 ∧ TauCeti.secondFundamentalForm ℝ S.Ω p v v = w } := by rfl
@[simp, grind =] theorem mem_curvatureEllipse_iff (w : EuclideanSpace ℝ (Fin 4)) :
    w ∈ S.curvatureEllipse p ↔ ∃ v : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ S.Ω p v‖ = 1 ∧ TauCeti.secondFundamentalForm ℝ S.Ω p v v = w := Iff.rfl
theorem ellipseVecB_def : S.ellipseVecB p = (1 / 2 : ℝ) •
    (TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU tangentBasisU -
      TauCeti.secondFundamentalForm ℝ S.Ω p (S.tangentBasisD p) (S.tangentBasisD p)) := by rfl
theorem ellipseVecC_def : S.ellipseVecC p =
    TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU (S.tangentBasisD p) := by rfl
end EllipseDefs
variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Normal-frame expansion of `meanCurvatureVec` along `(E, N)` on `domain`. -/
theorem meanCurvatureVec_eq_E_N (hp : p ∈ S.domain) : S.meanCurvatureVec p =
    ((S.h11_1 p + S.h22_1 p) / 2) • S.E p + ((S.h11_2 p + S.h22_2 p) / 2) • S.N p := by
  rw [S.meanCurvatureVec_eq_trace hp, Matrix.trace_fin_two, Matrix.trace_fin_two,
    shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixN_zero_zero, shapeMatrixN_one_one,
    smul_add, smul_smul, smul_smul]; congr 1 <;> congr 1 <;> ring
/-- Normal-frame expansion of `ellipseVecB` along `(E, N)` on `domain`. -/
theorem ellipseVecB_eq_E_N (hp : p ∈ S.domain) : S.ellipseVecB p =
    ((S.h11_1 p - S.h22_1 p) / 2) • S.E p + ((S.h11_2 p - S.h22_2 p) / 2) • S.N p := by
  rw [ellipseVecB_def, S.secondFundamentalForm_tangentBasisU_self hp,
    S.secondFundamentalForm_tangentBasisD_self hp]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Normal-frame expansion of `ellipseVecC` along `(E, N)` on `domain`. -/
theorem ellipseVecC_eq_E_N (hp : p ∈ S.domain) :
    S.ellipseVecC p = S.h12_1 p • S.E p + S.h12_2 p • S.N p := by
  rw [ellipseVecC_def, S.secondFundamentalForm_tangentBasisU_tangentBasisD hp]
/-- Membership of `ellipseVecB` in the normal plane spanned by `(E, N)`. -/
theorem ellipseVecB_mem_span_E_N (hp : p ∈ S.domain) :
    S.ellipseVecB p ∈ Submodule.span ℝ {S.E p, S.N p} :=
  S.ellipseVecB_eq_E_N hp ▸ Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
/-- Membership of `ellipseVecC` in the normal plane spanned by `(E, N)`. -/
theorem ellipseVecC_mem_span_E_N (hp : p ∈ S.domain) :
    S.ellipseVecC p ∈ Submodule.span ℝ {S.E p, S.N p} :=
  S.ellipseVecC_eq_E_N hp ▸ Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
/-- Pushforward norm $\|d\Omega_p(\cos\theta\,X_1 + \sin\theta\,X_2)\| = 1$ on `domain`. -/
theorem norm_fderiv_omega_cos_add_sin (hp : p ∈ S.domain) (θ : ℝ) :
    ‖fderiv ℝ S.Ω p (Real.cos θ • tangentBasisU + Real.sin θ • S.tangentBasisD p)‖ = 1 := by
  obtain ⟨hTT, hDD, hDT⟩ := S.inner_TD_frame hp
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, map_add, map_smul, map_smul, S.fderiv_omega_tangentBasisU hp,
    S.fderiv_omega_tangentBasisD hp]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hTT, hDD, S.orth_TD', hDT]; linear_combination Real.cos_sq_add_sin_sq θ
/-- Double-angle formula $\mathrm{II}_p(X_\theta, X_\theta) = \vec{H} + \cos(2\theta)\vec{B} +
\sin(2\theta)\vec{C}$ on `domain`. -/
theorem secondFundamentalForm_cos_add_sin (hp : p ∈ S.domain) (θ : ℝ) :
    let X := Real.cos θ • tangentBasisU + Real.sin θ • S.tangentBasisD p
    TauCeti.secondFundamentalForm ℝ S.Ω p X X = S.meanCurvatureVec p +
      Real.cos (2 * θ) • S.ellipseVecB p + Real.sin (2 * θ) • S.ellipseVecC p := by
  dsimp only; set u11 := TauCeti.secondFundamentalForm ℝ S.Ω p tangentBasisU tangentBasisU
  set u22 := TauCeti.secondFundamentalForm ℝ S.Ω p (S.tangentBasisD p) (S.tangentBasisD p)
  simp only [map_add, map_smul, add_apply, smul_apply,
    S.secondFundamentalForm_symm hp (S.tangentBasisD p) tangentBasisU,
    S.meanCurvatureVec_eq_half_sum hp, ellipseVecB_def, ellipseVecC_def]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.cos_two_mul',
    Real.sin_two_mul]; linear_combination ((u11 i + u22 i) / 2) * Real.cos_sq_add_sin_sq θ
/-- Normal-frame coordinate expansion of $\mathrm{II}_p(X_\theta, X_\theta)$ along $(E, N)$. -/
theorem secondFundamentalForm_cos_add_sin_coords (hp : p ∈ S.domain) (θ : ℝ) :
    let X := Real.cos θ • tangentBasisU + Real.sin θ • S.tangentBasisD p
    TauCeti.secondFundamentalForm ℝ S.Ω p X X =
      ((S.h11_1 p + S.h22_1 p) / 2 + (S.h11_1 p - S.h22_1 p) / 2 * Real.cos (2 * θ) +
          S.h12_1 p * Real.sin (2 * θ)) • S.E p +
        ((S.h11_2 p + S.h22_2 p) / 2 + (S.h11_2 p - S.h22_2 p) / 2 * Real.cos (2 * θ) +
          S.h12_2 p * Real.sin (2 * θ)) • S.N p := by
  dsimp only; rw [S.secondFundamentalForm_cos_add_sin hp θ, S.meanCurvatureVec_eq_E_N hp,
    S.ellipseVecB_eq_E_N hp, S.ellipseVecC_eq_E_N hp]; ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Scalar normal coordinates of $\mathrm{II}_p(X_\theta, X_\theta)$ along $(E, N)$. -/
theorem inner_E_N_secondFundamentalForm_cos_add_sin (hp : p ∈ S.domain) (θ : ℝ) :
    let X := Real.cos θ • tangentBasisU + Real.sin θ • S.tangentBasisD p
    ⟪TauCeti.secondFundamentalForm ℝ S.Ω p X X, S.E p⟫ =
        (S.h11_1 p + S.h22_1 p) / 2 + (S.h11_1 p - S.h22_1 p) / 2 * Real.cos (2 * θ) +
          S.h12_1 p * Real.sin (2 * θ) ∧
      ⟪TauCeti.secondFundamentalForm ℝ S.Ω p X X, S.N p⟫ =
        (S.h11_2 p + S.h22_2 p) / 2 + (S.h11_2 p - S.h22_2 p) / 2 * Real.cos (2 * θ) +
          S.h12_2 p * Real.sin (2 * θ) := by
  dsimp only; obtain ⟨hEE, hNN, hNE⟩ := S.inner_EN_frame hp
  rw [S.secondFundamentalForm_cos_add_sin_coords hp θ]
  exact ⟨by simp only [inner_add_left, real_inner_smul_left, hEE, hNE, mul_one, mul_zero,
    add_zero], by simp only [inner_add_left, real_inner_smul_left, S.orth_EN hp, hNN, mul_zero,
      mul_one, zero_add]⟩
/-- Trigonometric parameterization of `curvatureEllipse` over $\theta \in [0, 2\pi]$. -/
theorem curvatureEllipse_eq_Icc (hp : p ∈ S.domain) : S.curvatureEllipse p =
    { S.meanCurvatureVec p + Real.cos (2 * θ) • S.ellipseVecB p +
        Real.sin (2 * θ) • S.ellipseVecC p | θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) } := by
  ext w; rw [mem_curvatureEllipse_iff]; constructor
  · rintro ⟨v, hnorm, rfl⟩; obtain ⟨hTT, hDD, hDT⟩ := S.inner_TD_frame hp
    set x := v 0; set y := v 1 * (S.kn p ^ 2 * S.tg1 p)
    have hv_eq : v = x • tangentBasisU + y • S.tangentBasisD p := by
      ext i; fin_cases i
      · simp [x, y]
      · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, tangentBasisU_one,
          S.tangentBasisD_one, mul_zero, zero_add, x, y]
        exact (mul_inv_cancel_right₀ (S.kn_sq_mul_tg1_ne_zero hp) (v 1)).symm
    have hxy : x ^ 2 + y ^ 2 = 1 := by
      have hsq : ‖fderiv ℝ S.Ω p v‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [← real_inner_self_eq_norm_sq, S.fderiv_omega_apply hp v] at hsq
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hTT, hDD, S.orth_TD', hDT] at hsq; linear_combination hsq
    obtain ⟨θ, hθ, hcos, hsin⟩ := exists_angle_mem_Icc_of_sq_add_sq hxy
    exact ⟨θ, hθ, by rw [hv_eq, ← hcos, ← hsin, S.secondFundamentalForm_cos_add_sin hp θ]⟩
  · rintro ⟨θ, _, rfl⟩
    exact ⟨Real.cos θ • tangentBasisU + Real.sin θ • S.tangentBasisD p,
      S.norm_fderiv_omega_cos_add_sin hp θ, S.secondFundamentalForm_cos_add_sin hp θ⟩
end CurvatureEllipseParam

/-! ### 2. Mochida–Romero-Fuster–Ruas Invariants, `QuadraticPair` Bridge, and Point Classification
-/

section InvariantsAndQuadraticPair
variable (S : BetchovDaRiosED2Surface)

section UnconditionalInvariants
variable (p : EuclideanSpace ℝ (Fin 2))
/-- Sylvester resultant $4 \times 4$ matrix of the second fundamental form. -/
def ellipseSylvesterMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![S.h11_1 p, 2 * S.h12_1 p, S.h22_1 p, 0],
    ![S.h11_2 p, 2 * S.h12_2 p, S.h22_2 p, 0],
    ![0, S.h11_1 p, 2 * S.h12_1 p, S.h22_1 p], ![0, S.h11_2 p, 2 * S.h12_2 p, S.h22_2 p]]
/-- Curvature-ellipse resultant determinant invariant $\Delta(p) = \tfrac{1}{4}\det M(p)$. -/
def ellipseDelta : ℝ := (1 / 4 : ℝ) * (S.ellipseSylvesterMatrix p).det
/-- Coefficient $2 \times 3$ matrix $A(p)$ of the second fundamental form. -/
def ellipseMatrixA : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![S.h11_1 p, S.h12_1 p, S.h22_1 p], ![S.h11_2 p, S.h12_2 p, S.h22_2 p]]
/-- Positively-oriented $4 \times 4$ Sylvester matrix formed from `(h11_k, h12Pos_k, h22_k)`. -/
def ellipseSylvesterMatrixPos : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![S.h11_1 p, 2 * S.h12Pos_1 p, S.h22_1 p, 0],
    ![S.h11_2 p, 2 * S.h12Pos_2 p, S.h22_2 p, 0],
    ![0, S.h11_1 p, 2 * S.h12Pos_1 p, S.h22_1 p], ![0, S.h11_2 p, 2 * S.h12Pos_2 p, S.h22_2 p]]
/-- Positively-oriented determinant invariant from `ellipseSylvesterMatrixPos`. -/
def ellipseDeltaPos : ℝ := (1 / 4 : ℝ) * (S.ellipseSylvesterMatrixPos p).det
/-- Positively-oriented $2 \times 3$ coefficient matrix formed from `(h11_k, h12Pos_k, h22_k)`. -/
def ellipseMatrixAPos : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![S.h11_1 p, S.h12Pos_1 p, S.h22_1 p], ![S.h11_2 p, S.h12Pos_2 p, S.h22_2 p]]
/-- Canonical `SurfaceFourSpace.QuadraticPair` associated with `(h11_k, h12_k, h22_k)` at `p`. -/
def quadraticPair : SurfaceFourSpace.QuadraticPair :=
  { a := S.h11_1 p, b := S.h12_1 p, c := S.h22_1 p
    l := S.h11_2 p, m := S.h12_2 p, n := S.h22_2 p }
/-- Positively-oriented `SurfaceFourSpace.QuadraticPair` from `(h11_k, h12Pos_k, h22_k)`. -/
def quadraticPairPos : SurfaceFourSpace.QuadraticPair :=
  { a := S.h11_1 p, b := S.h12Pos_1 p, c := S.h22_1 p
    l := S.h11_2 p, m := S.h12Pos_2 p, n := S.h22_2 p }
/-- Hyperbolic point predicate $\Delta(p) < 0$ (origin lies outside the curvature ellipse). -/
def IsHyperbolicPoint : Prop := S.ellipseDelta p < 0
/-- Elliptic point predicate $\Delta(p) > 0$ (origin lies inside the curvature ellipse). -/
def IsEllipticPoint : Prop := 0 < S.ellipseDelta p
/-- Parabolic point predicate $\Delta(p) = 0$ (origin lies on the curvature ellipse). -/
def IsParabolicPoint : Prop := S.ellipseDelta p = 0
/-- Imaginary-type inflection point predicate $\Delta(p) = 0 \land K(p) > 0$. -/
def IsImaginaryInflectionPoint : Prop := S.ellipseDelta p = 0 ∧ 0 < S.gaussianCurvature p
/-- Non-degenerate parabolic point predicate $\Delta(p) = 0 \land K(p) < 0 \land
\mathrm{rank}(A(p)) = 2$. -/
def IsNonDegenerateParabolicPoint : Prop :=
  S.ellipseDelta p = 0 ∧ S.gaussianCurvature p < 0 ∧ Matrix.rank (S.ellipseMatrixA p) = 2
/-- Real-type inflection point predicate $\Delta(p) = 0 \land K(p) < 0 \land
\mathrm{rank}(A(p)) = 1$. -/
def IsRealInflectionPoint : Prop :=
  S.ellipseDelta p = 0 ∧ S.gaussianCurvature p < 0 ∧ Matrix.rank (S.ellipseMatrixA p) = 1
/-- Flat-type inflection point predicate $\Delta(p) = 0 \land K(p) = 0$. -/
def IsFlatInflectionPoint : Prop := S.ellipseDelta p = 0 ∧ S.gaussianCurvature p = 0

theorem ellipseSylvesterMatrix_def : S.ellipseSylvesterMatrix p = Matrix.of
    ![![S.h11_1 p, 2 * S.h12_1 p, S.h22_1 p, 0], ![S.h11_2 p, 2 * S.h12_2 p, S.h22_2 p, 0],
      ![0, S.h11_1 p, 2 * S.h12_1 p, S.h22_1 p],
      ![0, S.h11_2 p, 2 * S.h12_2 p, S.h22_2 p]] := by rfl
theorem ellipseDelta_def :
    S.ellipseDelta p = (1 / 4 : ℝ) * (S.ellipseSylvesterMatrix p).det := by rfl
theorem ellipseMatrixA_def : S.ellipseMatrixA p =
    Matrix.of ![![S.h11_1 p, S.h12_1 p, S.h22_1 p], ![S.h11_2 p, S.h12_2 p, S.h22_2 p]] := by rfl
theorem ellipseSylvesterMatrixPos_def : S.ellipseSylvesterMatrixPos p = Matrix.of
    ![![S.h11_1 p, 2 * S.h12Pos_1 p, S.h22_1 p, 0], ![S.h11_2 p, 2 * S.h12Pos_2 p, S.h22_2 p, 0],
      ![0, S.h11_1 p, 2 * S.h12Pos_1 p, S.h22_1 p],
      ![0, S.h11_2 p, 2 * S.h12Pos_2 p, S.h22_2 p]] := by rfl
theorem ellipseDeltaPos_def :
    S.ellipseDeltaPos p = (1 / 4 : ℝ) * (S.ellipseSylvesterMatrixPos p).det := by rfl
theorem ellipseMatrixAPos_def : S.ellipseMatrixAPos p = Matrix.of
    ![![S.h11_1 p, S.h12Pos_1 p, S.h22_1 p], ![S.h11_2 p, S.h12Pos_2 p, S.h22_2 p]] := by rfl
theorem quadraticPair_def : S.quadraticPair p =
    { a := S.h11_1 p, b := S.h12_1 p, c := S.h22_1 p
      l := S.h11_2 p, m := S.h12_2 p, n := S.h22_2 p } := by rfl
theorem quadraticPairPos_def : S.quadraticPairPos p =
    { a := S.h11_1 p, b := S.h12Pos_1 p, c := S.h22_1 p
      l := S.h11_2 p, m := S.h12Pos_2 p, n := S.h22_2 p } := by rfl
@[simp, grind =] theorem quadraticPair_a : (S.quadraticPair p).a = S.h11_1 p := by rfl
@[simp, grind =] theorem quadraticPair_b : (S.quadraticPair p).b = S.h12_1 p := by rfl
@[simp, grind =] theorem quadraticPair_c : (S.quadraticPair p).c = S.h22_1 p := by rfl
@[simp, grind =] theorem quadraticPair_l : (S.quadraticPair p).l = S.h11_2 p := by rfl
@[simp, grind =] theorem quadraticPair_m : (S.quadraticPair p).m = S.h12_2 p := by rfl
@[simp, grind =] theorem quadraticPair_n : (S.quadraticPair p).n = S.h22_2 p := by rfl
@[simp, grind =] theorem quadraticPairPos_a : (S.quadraticPairPos p).a = S.h11_1 p := by rfl
@[simp, grind =] theorem quadraticPairPos_b : (S.quadraticPairPos p).b = S.h12Pos_1 p := by rfl
@[simp, grind =] theorem quadraticPairPos_c : (S.quadraticPairPos p).c = S.h22_1 p := by rfl
@[simp, grind =] theorem quadraticPairPos_l : (S.quadraticPairPos p).l = S.h11_2 p := by rfl
@[simp, grind =] theorem quadraticPairPos_m : (S.quadraticPairPos p).m = S.h12Pos_2 p := by rfl
@[simp, grind =] theorem quadraticPairPos_n : (S.quadraticPairPos p).n = S.h22_2 p := by rfl
@[simp, grind =] theorem isHyperbolicPoint_iff : S.IsHyperbolicPoint p ↔ S.ellipseDelta p < 0 :=
  Iff.rfl
@[simp, grind =] theorem isEllipticPoint_iff : S.IsEllipticPoint p ↔ 0 < S.ellipseDelta p :=
  Iff.rfl
@[simp, grind =] theorem isParabolicPoint_iff : S.IsParabolicPoint p ↔ S.ellipseDelta p = 0 :=
  Iff.rfl
@[simp, grind =] theorem isImaginaryInflectionPoint_iff :
    S.IsImaginaryInflectionPoint p ↔ S.ellipseDelta p = 0 ∧ 0 < S.gaussianCurvature p := Iff.rfl
@[simp, grind =] theorem isNonDegenerateParabolicPoint_iff : S.IsNonDegenerateParabolicPoint p ↔
    S.ellipseDelta p = 0 ∧ S.gaussianCurvature p < 0 ∧ Matrix.rank (S.ellipseMatrixA p) = 2 :=
  Iff.rfl
@[simp, grind =] theorem isRealInflectionPoint_iff : S.IsRealInflectionPoint p ↔
    S.ellipseDelta p = 0 ∧ S.gaussianCurvature p < 0 ∧ Matrix.rank (S.ellipseMatrixA p) = 1 :=
  Iff.rfl
@[simp, grind =] theorem isFlatInflectionPoint_iff :
    S.IsFlatInflectionPoint p ↔ S.ellipseDelta p = 0 ∧ S.gaussianCurvature p = 0 := Iff.rfl

/-- Identity $\Delta(p) = -\tfrac{1}{4}\mathrm{discriminant}(\mathrm{quadraticPair}(p))$. -/
theorem ellipseDelta_eq_neg_quarter_discriminant :
    S.ellipseDelta p = -(1 / 4 : ℝ) * (S.quadraticPair p).discriminant := by
  rw [ellipseDelta_def, ellipseSylvesterMatrix_def, det_sylvester4,
    SurfaceFourSpace.QuadraticPair.discriminant_def]
  simp only [quadraticPair_a, quadraticPair_b, quadraticPair_c, quadraticPair_l, quadraticPair_m,
    quadraticPair_n]; ring
/-- Identity $\Delta^+(p) = -\tfrac{1}{4}\mathrm{discriminant}(\mathrm{quadraticPairPos}(p))$. -/
theorem ellipseDeltaPos_eq_neg_quarter_discriminant :
    S.ellipseDeltaPos p = -(1 / 4 : ℝ) * (S.quadraticPairPos p).discriminant := by
  rw [ellipseDeltaPos_def, ellipseSylvesterMatrixPos_def, det_sylvester4,
    SurfaceFourSpace.QuadraticPair.discriminant_def]
  simp only [quadraticPairPos_a, quadraticPairPos_b, quadraticPairPos_c, quadraticPairPos_l,
    quadraticPairPos_m, quadraticPairPos_n]; ring
/-- Equivalence between `IsHyperbolicPoint` and `SurfaceFourSpace.QuadraticPair.IsHyperbolic`. -/
theorem isHyperbolicPoint_iff_quadraticPair :
    S.IsHyperbolicPoint p ↔ (S.quadraticPair p).IsHyperbolic := by
  rw [isHyperbolicPoint_iff, S.ellipseDelta_eq_neg_quarter_discriminant p,
    SurfaceFourSpace.QuadraticPair.isHyperbolic_iff]; constructor <;> intro h <;> linarith
/-- Equivalence between `IsEllipticPoint` and `SurfaceFourSpace.QuadraticPair.IsElliptic`. -/
theorem isEllipticPoint_iff_quadraticPair :
    S.IsEllipticPoint p ↔ (S.quadraticPair p).IsElliptic := by
  rw [isEllipticPoint_iff, S.ellipseDelta_eq_neg_quarter_discriminant p,
    SurfaceFourSpace.QuadraticPair.isElliptic_iff]; constructor <;> intro h <;> linarith
/-- Equivalence between `IsParabolicPoint` and vanishing `QuadraticPair.discriminant`. -/
theorem isParabolicPoint_iff_discriminant_eq_zero :
    S.IsParabolicPoint p ↔ (S.quadraticPair p).discriminant = 0 := by
  rw [isParabolicPoint_iff, S.ellipseDelta_eq_neg_quarter_discriminant p]
  constructor <;> intro h <;> linarith
/-- Equivalence between $\mathrm{rank}(A(p)) \le 1$ and `QuadraticPair.IsInflection`. -/
theorem rank_ellipseMatrixA_le_one_iff_isInflection :
    Matrix.rank (S.ellipseMatrixA p) ≤ 1 ↔ (S.quadraticPair p).IsInflection := by
  constructor
  · intro hle; by_cases hli : (S.quadraticPair p).IsLinearlyIndependent
    · rw [SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff] at hli
      have hr2 : Matrix.rank (S.ellipseMatrixA p) = 2 :=
        ellipseMatrixA_def S p ▸ rank_two_by_three_eq_two_of_minors_ne_zero hli
      omega
    · rw [SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff] at hli; push Not at hli
      exact (SurfaceFourSpace.QuadraticPair.isInflection_iff _).mpr hli
  · intro hinf; rw [SurfaceFourSpace.QuadraticPair.isInflection_iff] at hinf
    exact ellipseMatrixA_def S p ▸
      rank_two_by_three_le_one_of_minors_zero hinf.1 hinf.2.1 hinf.2.2
/-- Equivalence between $\mathrm{rank}(A(p)) = 2$ and `QuadraticPair.IsLinearlyIndependent`. -/
theorem rank_ellipseMatrixA_eq_two_iff_isLinearlyIndependent :
    Matrix.rank (S.ellipseMatrixA p) = 2 ↔ (S.quadraticPair p).IsLinearlyIndependent := by
  constructor
  · intro hr2; by_contra hdep
    have hle := (S.rank_ellipseMatrixA_le_one_iff_isInflection p).mpr hdep; omega
  · intro hli; rw [SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff] at hli
    exact ellipseMatrixA_def S p ▸ rank_two_by_three_eq_two_of_minors_ne_zero hli
end UnconditionalInvariants

variable {p : EuclideanSpace ℝ (Fin 2)}

/-- Non-vanishing of $h_{11}^2 = \kappa_n$ forces $1 \le \mathrm{rank}(A(p))$ on `domain`. -/
theorem one_le_rank_ellipseMatrixA (hp : p ∈ S.domain) :
    1 ≤ Matrix.rank (S.ellipseMatrixA p) :=
  ellipseMatrixA_def S p ▸
    one_le_rank_two_by_three_of_entry (by rw [S.h11_2_eq hp]; exact S.kn_ne_zero hp)
/-- Exact rank-1 characterization of `QuadraticPair.IsInflection` on `domain`. -/
theorem rank_ellipseMatrixA_eq_one_iff_isInflection (hp : p ∈ S.domain) :
    Matrix.rank (S.ellipseMatrixA p) = 1 ↔ (S.quadraticPair p).IsInflection := by
  rw [← S.rank_ellipseMatrixA_le_one_iff_isInflection p]
  have hlo := S.one_le_rank_ellipseMatrixA hp; omega
/-- Every `IsNonDegenerateParabolicPoint` satisfies `QuadraticPair.IsParabolic`. -/
theorem isParabolic_quadraticPair_of_isNonDegenerateParabolicPoint
    (h : S.IsNonDegenerateParabolicPoint p) : (S.quadraticPair p).IsParabolic := by
  rw [isNonDegenerateParabolicPoint_iff] at h
  exact (SurfaceFourSpace.QuadraticPair.isParabolic_iff _).mpr
    ⟨(S.isParabolicPoint_iff_discriminant_eq_zero p).mp h.1,
      (S.rank_ellipseMatrixA_eq_two_iff_isLinearlyIndependent p).mp h.2.2⟩
/-- Source-basis reflection relating `quadraticPairPos` to `quadraticPair` on `domain`. -/
theorem quadraticPairPos_eq_actSource (hp : p ∈ S.domain) : S.quadraticPairPos p =
    (S.quadraticPair p).actSource (Matrix.of ![![1, 0], ![0, S.tg1 p / |S.tg1 p|]]) := by
  have hsq : (S.tg1 p / |S.tg1 p|) ^ 2 = 1 := by
    rw [div_pow, sq_abs, div_self (pow_ne_zero 2 (S.tg1_ne_zero hp))]
  ext <;> first | (simp [hsq, S.h12Pos_2_eq hp, S.h12_2_eq hp]; done) |
    (simp only [quadraticPairPos_b, SurfaceFourSpace.QuadraticPair.actSource_b, quadraticPair_a,
      quadraticPair_b, quadraticPair_c, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, S.h12Pos_1_eq hp, S.h12_1_eq hp]; ring)
/-- Orientation invariance of `QuadraticPair.discriminant` between `(h12_k)` and `(h12Pos_k)`. -/
theorem discriminant_quadraticPairPos_eq (hp : p ∈ S.domain) :
    (S.quadraticPairPos p).discriminant = (S.quadraticPair p).discriminant := by
  have hdet4 : (Matrix.det (Matrix.of ![![(1 : ℝ), 0], ![0, S.tg1 p / |S.tg1 p|]])) ^ 4 = 1 := by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_zero, sub_zero, show (S.tg1 p / |S.tg1 p|) ^ 4 =
        ((S.tg1 p / |S.tg1 p|) ^ 2) ^ 2 by ring, div_pow, sq_abs,
      div_self (pow_ne_zero 2 (S.tg1_ne_zero hp)), one_pow]
  rw [S.quadraticPairPos_eq_actSource hp, SurfaceFourSpace.QuadraticPair.discriminant_actSource,
    hdet4, one_mul]
/-- Orientation invariance $\Delta^+(p) = \Delta(p)$ on `domain`. -/
theorem ellipseDeltaPos_eq_ellipseDelta (hp : p ∈ S.domain) :
    S.ellipseDeltaPos p = S.ellipseDelta p := by
  rw [S.ellipseDeltaPos_eq_neg_quarter_discriminant p,
    S.ellipseDelta_eq_neg_quarter_discriminant p, S.discriminant_quadraticPairPos_eq hp]
/-- Orientation invariance of `IsLinearlyIndependent` between `quadraticPairPos` and
`quadraticPair`. -/
theorem isLinearlyIndependent_quadraticPairPos_iff (hp : p ∈ S.domain) :
    (S.quadraticPairPos p).IsLinearlyIndependent ↔ (S.quadraticPair p).IsLinearlyIndependent := by
  rw [S.quadraticPairPos_eq_actSource hp]
  exact SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_actSource_iff (by
    rw [Matrix.det_fin_two]
    simp [div_ne_zero (S.tg1_ne_zero hp) (abs_ne_zero.mpr (S.tg1_ne_zero hp))])
/-- Orientation invariance $\mathrm{rank}(A^+(p)) = \mathrm{rank}(A(p))$ on `domain`. -/
theorem rank_ellipseMatrixAPos_eq (hp : p ∈ S.domain) :
    Matrix.rank (S.ellipseMatrixAPos p) = Matrix.rank (S.ellipseMatrixA p) := by
  have h1 : 1 ≤ Matrix.rank (S.ellipseMatrixAPos p) := ellipseMatrixAPos_def S p ▸
    one_le_rank_two_by_three_of_entry (by rw [S.h11_2_eq hp]; exact S.kn_ne_zero hp)
  have h2 := S.one_le_rank_ellipseMatrixA hp
  by_cases hli : (S.quadraticPair p).IsLinearlyIndependent
  · have hliP := (SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff _).mp
      ((S.isLinearlyIndependent_quadraticPairPos_iff hp).mpr hli)
    simp only [quadraticPairPos_a, quadraticPairPos_b, quadraticPairPos_c, quadraticPairPos_l,
      quadraticPairPos_m, quadraticPairPos_n] at hliP
    rw [ellipseMatrixAPos_def, rank_two_by_three_eq_two_of_minors_ne_zero hliP,
      (S.rank_ellipseMatrixA_eq_two_iff_isLinearlyIndependent p).mpr hli]
  · have hniP := mt (S.isLinearlyIndependent_quadraticPairPos_iff hp).mp hli
    rw [SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff] at hli hniP
    push Not at hli hniP
    simp only [quadraticPairPos_a, quadraticPairPos_b, quadraticPairPos_c, quadraticPairPos_l,
      quadraticPairPos_m, quadraticPairPos_n] at hniP
    have hleP : Matrix.rank (S.ellipseMatrixAPos p) ≤ 1 := ellipseMatrixAPos_def S p ▸
      rank_two_by_three_le_one_of_minors_zero hniP.1 hniP.2.1 hniP.2.2
    have hleA := (S.rank_ellipseMatrixA_le_one_iff_isInflection p).mpr
      ((SurfaceFourSpace.QuadraticPair.isInflection_iff _).mpr hli)
    omega

/-! ### 3. Explicit Formulas for $\Delta(p)$ and Complete Point Classification -/

/-- Compact $(a_{23}, a_{34})$ formula for $\Delta(p)$ on `domain`. -/
theorem ellipseDelta_eq_a23_a34 (hp : p ∈ S.domain) : S.ellipseDelta p =
    -(4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2) /
      (4 * (S.kn p * S.tg1 p) ^ 2) := by
  rw [S.ellipseDelta_eq_neg_quarter_discriminant p,
    SurfaceFourSpace.QuadraticPair.discriminant_def]
  simp only [quadraticPair_a, quadraticPair_b, quadraticPair_c, quadraticPair_l, quadraticPair_m,
    quadraticPair_n, S.h11_1_eq hp, S.h12_1_eq hp, S.h22_1_eq_a23 hp, S.h11_2_eq hp,
    S.h12_2_eq hp, S.h22_2_eq_a34 hp]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
/-- Relation $\Delta(p) = \tfrac{1}{4}\mathfrak{K}(p)$ with the Ganchev–Milousheva invariant. -/
theorem ellipseDelta_eq_quarter_ganchevK (hp : p ∈ S.domain) :
    S.ellipseDelta p = (1 / 4 : ℝ) * S.ganchevK p := by
  rw [S.ellipseDelta_eq_a23_a34 hp, S.ganchevK_eq_a23_a34 hp]; ring
/-- Curvature-jet formula for $\Delta(p)$ in terms of $(\kappa_n, \kappa_g^2, \tau_g^1)$ and
$u$-derivatives. -/
theorem ellipseDelta_eq_expanded (hp : p ∈ S.domain) : S.ellipseDelta p =
    1 / (4 * S.kn p ^ 7 * S.tg1 p ^ 4) *
      (-4 * S.kn p ^ 5 * S.tg1 p ^ 3 * S.kg2 p ^ 2 *
          ((S.kn p * S.tg1 p * S.kg2 p ^ 2 - 4 * partialU S.kn p * partialU S.tg1 p -
              S.kn p * partialUU S.tg1 p) * S.kn p -
            2 * (partialU S.kn p ^ 2 + S.kn p * partialUU S.kn p) * S.tg1 p) -
        S.kn p * (-3 * S.kn p ^ 3 * S.tg1 p * S.kg2 p * partialU S.kg2 p +
            S.kn p ^ 5 * partialU S.tg1 p + 2 * S.kn p ^ 4 * S.tg1 p * partialU S.kn p -
            2 * S.tg1 p * partialU S.kn p ^ 3 - (S.kn p * S.kg2 p) ^ 2 *
              (3 * S.kn p * partialU S.tg1 p + 5 * S.tg1 p * partialU S.kn p) +
            2 * S.kn p * partialU S.kn p *
              (partialU S.kn p * partialU S.tg1 p + 2 * S.tg1 p * partialUU S.kn p) +
            S.kn p ^ 3 * partialUUU S.tg1 p + S.kn p ^ 2 *
              (5 * partialU S.kn p * partialUU S.tg1 p + 6 * partialU S.tg1 p * partialUU S.kn p +
                2 * S.tg1 p * partialUUU S.kn p)) ^ 2) := by
  have ha23 : S.a23Num p = -S.a23 p * (S.tg1 p * S.kn p ^ 2) := by
    linarith [S.a23_mul_tg1_kn_sq hp]
  rw [← S.a34_mul_kn hp, ← S.a23Num_def p, ha23, S.ellipseDelta_eq_a23_a34 hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
/-- Characterization of `IsHyperbolicPoint` via $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 +
a_{23}^2 > 0$. -/
theorem curvatureEllipse_hyperbolic_iff (hp : p ∈ S.domain) :
    S.IsHyperbolicPoint p ↔ 0 < 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 := by
  have hden : 0 < 4 * (S.kn p * S.tg1 p) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp)))
  rw [isHyperbolicPoint_iff, S.ellipseDelta_eq_a23_a34 hp, div_lt_iff₀ hden, zero_mul]
  constructor <;> intro h <;> linarith
/-- Characterization of `IsEllipticPoint` via $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 +
a_{23}^2 < 0$. -/
theorem curvatureEllipse_elliptic_iff (hp : p ∈ S.domain) :
    S.IsEllipticPoint p ↔ 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 < 0 := by
  have hden : 0 < 4 * (S.kn p * S.tg1 p) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp)))
  rw [isEllipticPoint_iff, S.ellipseDelta_eq_a23_a34 hp, lt_div_iff₀ hden, zero_mul]
  constructor <;> intro h <;> linarith
/-- Characterization of `IsParabolicPoint` via $4 a_{34} \kappa_n \tau_g^1 (\kappa_g^2)^2 +
a_{23}^2 = 0$. -/
theorem isParabolicPoint_iff_a23_a34 (hp : p ∈ S.domain) :
    S.IsParabolicPoint p ↔ 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0 := by
  have hden : 4 * (S.kn p * S.tg1 p) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp)))
  rw [isParabolicPoint_iff, S.ellipseDelta_eq_a23_a34 hp, div_eq_zero_iff, or_iff_left hden,
    neg_eq_zero]
/-- On the parabolic locus with $\kappa_g^2(p) \ne 0$, $p$ is a non-degenerate parabolic point. -/
theorem curvatureEllipse_parabolic_kg2_ne_zero (hp : p ∈ S.domain)
    (hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0)
    (hkg : S.kg2 p ≠ 0) : S.IsNonDegenerateParabolicPoint p := by
  have hkn0 := S.kn_ne_zero hp; have htg0 := S.tg1_ne_zero hp
  rw [isNonDegenerateParabolicPoint_iff]
  refine ⟨(S.isParabolicPoint_iff_a23_a34 hp).mpr hpar, ?_, ?_⟩
  · have hK : S.gaussianCurvature p =
        -(4 * (S.kn p * S.tg1 p) ^ 2 * S.kg2 p ^ 4 + S.a23 p ^ 2) /
          (4 * (S.kn p * S.tg1 p * S.kg2 p) ^ 2) := by
      rw [S.gaussianCurvature_eq_a34 hp]; field_simp [hkn0, htg0, hkg]; linear_combination hpar
    have h1 : 0 < (S.kn p * S.tg1 p) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hkn0 htg0)
    have h2 : 0 < S.kg2 p ^ 4 :=
      (show S.kg2 p ^ 4 = (S.kg2 p ^ 2) ^ 2 by ring) ▸ sq_pos_of_pos (sq_pos_of_ne_zero hkg)
    rw [hK]; exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (S.a23 p)])
      (mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hkn0 htg0) hkg)))
  · rw [S.rank_ellipseMatrixA_eq_two_iff_isLinearlyIndependent p,
      SurfaceFourSpace.QuadraticPair.isLinearlyIndependent_iff]; refine Or.inl ?_
    simp only [quadraticPair_a, quadraticPair_m, quadraticPair_b, quadraticPair_l,
      S.h11_1_eq hp, S.h12_2_eq hp, S.h12_1_eq hp, S.h11_2_eq hp]
    rw [show 0 * 0 - -S.kg2 p * S.kn p = S.kg2 p * S.kn p by ring]; exact mul_ne_zero hkg hkn0

private lemma rank_and_K_of_parabolic_kg2_eq_zero (hp : p ∈ S.domain)
    (hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0)
    (hkg : S.kg2 p = 0) : Matrix.rank (S.ellipseMatrixA p) = 1 ∧
      S.gaussianCurvature p = (S.a34 p * (S.kn p * S.tg1 p)) / (S.kn p * S.tg1 p) ^ 2 := by
  have ha23 : S.a23 p = 0 := eq_zero_of_sq_eq_zero (by rw [hkg] at hpar; linarith)
  refine ⟨?_, by rw [S.gaussianCurvature_eq_a34 hp, hkg]
                 field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring⟩
  rw [S.rank_ellipseMatrixA_eq_one_iff_isInflection hp,
    SurfaceFourSpace.QuadraticPair.isInflection_iff]
  simp only [quadraticPair_a, quadraticPair_b, quadraticPair_c, quadraticPair_l, quadraticPair_m,
    quadraticPair_n, S.h11_1_eq hp, S.h12_1_eq hp, S.h22_1_eq_a23 hp, S.h12_2_eq hp, hkg, ha23]
  exact ⟨by ring, by ring, by ring⟩

/-- On the parabolic locus with $\kappa_g^2(p) = 0$ and $a_{34} \kappa_n \tau_g^1 > 0$, $p$ is an
imaginary inflection point. -/
theorem curvatureEllipse_parabolic_kg2_eq_zero_same_sign (hp : p ∈ S.domain)
    (hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0)
    (hkg : S.kg2 p = 0) (hsign : 0 < S.a34 p * (S.kn p * S.tg1 p)) :
    S.IsImaginaryInflectionPoint p :=
  ⟨(S.isParabolicPoint_iff_a23_a34 hp).mpr hpar,
    (S.rank_and_K_of_parabolic_kg2_eq_zero hp hpar hkg).2 ▸
      div_pos hsign (sq_pos_of_ne_zero (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp)))⟩
/-- On the parabolic locus with $\kappa_g^2(p) = 0$ and $a_{34} \kappa_n \tau_g^1 < 0$,
$\mathrm{rank}(A(p)) = 1$, so $p$ is a real inflection point and not non-degenerate parabolic. -/
theorem curvatureEllipse_parabolic_kg2_eq_zero_opposite_sign (hp : p ∈ S.domain)
    (hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0)
    (hkg : S.kg2 p = 0) (hsign : S.a34 p * (S.kn p * S.tg1 p) < 0) :
    S.IsRealInflectionPoint p ∧ ¬ S.IsNonDegenerateParabolicPoint p := by
  obtain ⟨hr1, hK⟩ := S.rank_and_K_of_parabolic_kg2_eq_zero hp hpar hkg
  refine ⟨⟨(S.isParabolicPoint_iff_a23_a34 hp).mpr hpar, hK ▸ div_neg_of_neg_of_pos hsign
    (sq_pos_of_ne_zero (mul_ne_zero (S.kn_ne_zero hp) (S.tg1_ne_zero hp))), hr1⟩, ?_⟩
  rw [isNonDegenerateParabolicPoint_iff, hr1]; rintro ⟨_, _, hbad⟩; omega
/-- On the parabolic locus with $\kappa_g^2(p) = 0$ and $a_{34}(p) = 0$, $p$ is a flat inflection
point. -/
theorem curvatureEllipse_parabolic_kg2_eq_zero_a34_eq_zero (hp : p ∈ S.domain)
    (hpar : 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2 = 0)
    (hkg : S.kg2 p = 0) (ha34 : S.a34 p = 0) : S.IsFlatInflectionPoint p :=
  ⟨(S.isParabolicPoint_iff_a23_a34 hp).mpr hpar,
    by rw [S.gaussianCurvature_eq_a34 hp, ha34, hkg]; ring⟩
/-- Combined curvature-ellipse point classification of `BetchovDaRiosED2Surface` on `domain`. -/
theorem curvatureEllipse_classification (hp : p ∈ S.domain) :
    let P := 4 * S.a34 p * S.kn p * S.tg1 p * S.kg2 p ^ 2 + S.a23 p ^ 2
    (0 < P → S.IsHyperbolicPoint p) ∧ (P < 0 → S.IsEllipticPoint p) ∧
      (P = 0 ∧ S.kg2 p ≠ 0 → S.IsNonDegenerateParabolicPoint p) ∧
      (P = 0 ∧ S.kg2 p = 0 ∧ 0 < S.a34 p * (S.kn p * S.tg1 p) → S.IsImaginaryInflectionPoint p) ∧
      (P = 0 ∧ S.kg2 p = 0 ∧ S.a34 p * (S.kn p * S.tg1 p) < 0 →
        S.IsRealInflectionPoint p ∧ ¬ S.IsNonDegenerateParabolicPoint p) ∧
      (P = 0 ∧ S.kg2 p = 0 ∧ S.a34 p = 0 → S.IsFlatInflectionPoint p) :=
  ⟨(S.curvatureEllipse_hyperbolic_iff hp).mpr, (S.curvatureEllipse_elliptic_iff hp).mpr,
    fun ⟨hp0, hkg⟩ ↦ S.curvatureEllipse_parabolic_kg2_ne_zero hp hp0 hkg,
    fun ⟨hp0, hkg, hs⟩ ↦ S.curvatureEllipse_parabolic_kg2_eq_zero_same_sign hp hp0 hkg hs,
    fun ⟨hp0, hkg, hs⟩ ↦ S.curvatureEllipse_parabolic_kg2_eq_zero_opposite_sign hp hp0 hkg hs,
    fun ⟨hp0, hkg, ha⟩ ↦ S.curvatureEllipse_parabolic_kg2_eq_zero_a34_eq_zero hp hp0 hkg ha⟩

end InvariantsAndQuadraticPair

/-! ### 4. Wintgen Inequality, Circle Characterization, and Wintgen Ideal Soliton Surfaces -/

section WintgenIdeal
variable (S : BetchovDaRiosED2Surface)
/-- Pointwise Wintgen ideal (superconformal) predicate $K(p) + |K_N(p)| = \|\vec{H}(p)\|^2$. -/
def IsWintgenIdealAt (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  S.gaussianCurvature p + |S.gaussianTorsion p| = ‖S.meanCurvatureVec p‖ ^ 2
/-- Global Wintgen ideal (superconformal) predicate on `domain`. -/
def IsWintgenIdeal : Prop := ∀ p ∈ S.domain, S.IsWintgenIdealAt p
@[simp, grind =] theorem isWintgenIdealAt_iff_eq (p : EuclideanSpace ℝ (Fin 2)) :
    S.IsWintgenIdealAt p ↔
      S.gaussianCurvature p + |S.gaussianTorsion p| = ‖S.meanCurvatureVec p‖ ^ 2 := Iff.rfl
@[simp, grind =] theorem isWintgenIdeal_iff_forall :
    S.IsWintgenIdeal ↔ ∀ p ∈ S.domain, S.IsWintgenIdealAt p := Iff.rfl
variable {p : EuclideanSpace ℝ (Fin 2)}
/-- Sum-of-squares Wintgen defect identity for the positive signed Gaussian-torsion branch. -/
theorem wintgen_defect_of_same_sign (hp : p ∈ S.domain) :
    ‖S.meanCurvatureVec p‖ ^ 2 - (S.gaussianCurvature p +
        (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)) =
      (S.a23 p ^ 2 + (S.a34 p + S.kn p ^ 2 * S.tg1 p * (2 * S.kg2 p - S.kn p)) ^ 2) /
        (4 * (S.kn p ^ 2 * S.tg1 p) ^ 2) := by
  rw [S.norm_meanCurvatureVec_sq_eq_a23_a34 hp, S.gaussianCurvature_eq_a34 hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
/-- Sum-of-squares Wintgen defect identity for the negative signed Gaussian-torsion branch. -/
theorem wintgen_defect_of_opposite_sign (hp : p ∈ S.domain) :
    ‖S.meanCurvatureVec p‖ ^ 2 - (S.gaussianCurvature p -
        (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)) =
      (S.a23 p ^ 2 + (S.a34 p - S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p)) ^ 2) /
        (4 * (S.kn p ^ 2 * S.tg1 p) ^ 2) := by
  rw [S.norm_meanCurvatureVec_sq_eq_a23_a34 hp, S.gaussianCurvature_eq_a34 hp]
  field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring

private lemma sq_add_sq_div_eq_zero {x y d : ℝ} (hd : d ≠ 0) (h : (x ^ 2 + y ^ 2) / d = 0) :
    x = 0 ∧ y = 0 := by
  have hz := (div_eq_zero_iff.mp h).resolve_right hd
  exact ⟨eq_zero_of_sq_eq_zero (by nlinarith [sq_nonneg x, sq_nonneg y]),
    eq_zero_of_sq_eq_zero (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
private lemma abs_gaussianTorsion_eq_abs_signed (hp : p ∈ S.domain) : |S.gaussianTorsion p| =
    |(S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)| := by
  rw [S.gaussianTorsion_eq_a34 hp, abs_div, abs_div, abs_mul, abs_mul, abs_abs,
    abs_of_nonneg (sq_nonneg (S.kn p))]
/-- Wintgen's inequality $K(p) + |K_N(p)| \le \|\vec{H}(p)\|^2$ on `domain`. -/
theorem wintgen_inequality (hp : p ∈ S.domain) :
    S.gaussianCurvature p + |S.gaussianTorsion p| ≤ ‖S.meanCurvatureVec p‖ ^ 2 := by
  rw [S.abs_gaussianTorsion_eq_abs_signed hp]
  set tSigned := (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)
  have hden := mul_pos (by norm_num : (0 : ℝ) < 4)
    (sq_pos_of_ne_zero (S.kn_sq_mul_tg1_ne_zero hp))
  rcases le_or_gt 0 tSigned with hT | hT
  · rw [abs_of_nonneg hT]; linarith [S.wintgen_defect_of_same_sign hp, div_nonneg (add_nonneg
      (sq_nonneg (S.a23 p)) (sq_nonneg (S.a34 p + S.kn p ^ 2 * S.tg1 p * (2 * S.kg2 p - S.kn p))))
      hden.le]
  · rw [abs_of_neg hT]; linarith [S.wintgen_defect_of_opposite_sign hp, div_nonneg (add_nonneg
      (sq_nonneg (S.a23 p)) (sq_nonneg (S.a34 p - S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p))))
      hden.le]
/-- Sharp pointwise characterization of Wintgen ideal points via $a_{23} = 0$ and the two branches
$a_{34} = \kappa_n^2 \tau_g^1 (\kappa_n \mp 2 \kappa_g^2)$. -/
theorem isWintgenIdealAt_iff (hp : p ∈ S.domain) : S.IsWintgenIdealAt p ↔ S.a23 p = 0 ∧
    (S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) ∨
     S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p)) := by
  have hden := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    (pow_ne_zero 2 (S.kn_sq_mul_tg1_ne_zero hp))
  rw [isWintgenIdealAt_iff_eq, S.abs_gaussianTorsion_eq_abs_signed hp]
  set tSigned := (S.kn p ^ 3 * S.tg1 p * S.kg2 p - S.a34 p * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)
  constructor
  · intro heq; rcases le_or_gt 0 tSigned with hT | hT
    · rw [abs_of_nonneg hT] at heq
      obtain ⟨ha23, hq⟩ := sq_add_sq_div_eq_zero hden
        (by linarith [S.wintgen_defect_of_same_sign hp])
      exact ⟨ha23, Or.inl (by linarith)⟩
    · rw [abs_of_neg hT] at heq
      obtain ⟨ha23, hq⟩ := sq_add_sq_div_eq_zero hden
        (by linarith [S.wintgen_defect_of_opposite_sign hp])
      exact ⟨ha23, Or.inr (by linarith)⟩
  · rintro ⟨ha23, ha34 | ha34⟩
    · have hTeq : tSigned = 2 * S.kg2 p ^ 2 := by
        simp only [tSigned, ha34]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
      have hd : ‖S.meanCurvatureVec p‖ ^ 2 - (S.gaussianCurvature p + tSigned) = 0 := by
        rw [S.wintgen_defect_of_same_sign hp, ha23, ha34]; ring
      rw [abs_of_nonneg (by rw [hTeq]; positivity)]; linarith
    · have hTeq : tSigned = -2 * S.kg2 p ^ 2 := by
        simp only [tSigned, ha34]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
      have hd : ‖S.meanCurvatureVec p‖ ^ 2 - (S.gaussianCurvature p - tSigned) = 0 := by
        rw [S.wintgen_defect_of_opposite_sign hp, ha23, ha34]; ring
      rw [abs_of_nonpos (by rw [hTeq]; nlinarith [sq_nonneg (S.kg2 p)])]; linarith
/-- Global characterization of Wintgen ideal Betchov–Da Rios soliton surfaces on `domain`. -/
theorem isWintgenIdeal_iff : S.IsWintgenIdeal ↔ ∀ p ∈ S.domain, S.a23 p = 0 ∧
    (S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) ∨
     S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p)) :=
  ⟨fun h p hp ↦ (S.isWintgenIdealAt_iff hp).mp (h p hp),
   fun h p hp ↦ (S.isWintgenIdealAt_iff hp).mpr (h p hp)⟩
/-- Positive-torsion pointwise Wintgen ideal characterization when $\tau_g^1(p) > 0$ and
$K_N(p) \ge 0$. -/
theorem isWintgenIdealAt_and_nonneg_gaussianTorsion_iff_of_tg1_pos (hp : p ∈ S.domain)
    (htg : 0 < S.tg1 p) : (S.IsWintgenIdealAt p ∧ 0 ≤ S.gaussianTorsion p) ↔
      S.a23 p = 0 ∧ S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) := by
  rw [S.isWintgenIdealAt_iff hp]; constructor
  · rintro ⟨⟨ha23, ha34 | ha34⟩, hKN⟩
    · exact ⟨ha23, ha34⟩
    · have hKN_eq : S.gaussianTorsion p = -2 * S.kg2 p ^ 2 := by
        rw [S.gaussianTorsion_eq_a34_of_tg1_pos hp htg, ha34]
        field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
      have hkg0 : S.kg2 p = 0 := eq_zero_of_sq_eq_zero (by nlinarith [sq_nonneg (S.kg2 p)])
      exact ⟨ha23, by rw [ha34, hkg0]; ring⟩
  · rintro ⟨ha23, ha34⟩; refine ⟨⟨ha23, Or.inl ha34⟩, ?_⟩
    rw [S.gaussianTorsion_eq_a34_of_tg1_pos hp htg, ha34,
      show (S.kn p ^ 3 * S.tg1 p * S.kg2 p -
          S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) * S.kg2 p) /
            (S.kn p ^ 2 * S.tg1 p) = 2 * S.kg2 p ^ 2 by
        field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring]; positivity
/-- Global positive-torsion Wintgen ideal characterization when $\tau_g^1 > 0$ and $K_N \ge 0$. -/
theorem isWintgenIdeal_and_nonneg_gaussianTorsion_iff_of_tg1_pos
    (htg : ∀ p ∈ S.domain, 0 < S.tg1 p) :
    (S.IsWintgenIdeal ∧ ∀ p ∈ S.domain, 0 ≤ S.gaussianTorsion p) ↔
      ∀ p ∈ S.domain, S.a23 p = 0 ∧ S.a34 p = S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p) :=
  ⟨fun ⟨hw, hnn⟩ p hp ↦ (S.isWintgenIdealAt_and_nonneg_gaussianTorsion_iff_of_tg1_pos hp
      (htg p hp)).mp ⟨hw p hp, hnn p hp⟩,
   fun h ↦ ⟨fun p hp ↦ ((S.isWintgenIdealAt_and_nonneg_gaussianTorsion_iff_of_tg1_pos hp
      (htg p hp)).mpr (h p hp)).1, fun p hp ↦
      ((S.isWintgenIdealAt_and_nonneg_gaussianTorsion_iff_of_tg1_pos hp
        (htg p hp)).mpr (h p hp)).2⟩⟩

/-! #### Circle Characterization of Wintgen Equality -/

private lemma norm_ellipseVecB_sq_and_C_sq (hp : p ∈ S.domain) :
    ‖S.ellipseVecB p‖ ^ 2 =
        ((S.h11_1 p - S.h22_1 p) / 2) ^ 2 + ((S.h11_2 p - S.h22_2 p) / 2) ^ 2 ∧
      ‖S.ellipseVecC p‖ ^ 2 = S.h12_1 p ^ 2 + S.h12_2 p ^ 2 ∧
      ⟪S.ellipseVecB p, S.ellipseVecC p⟫ = (S.h11_1 p - S.h22_1 p) / 2 * S.h12_1 p +
        (S.h11_2 p - S.h22_2 p) / 2 * S.h12_2 p := by
  obtain ⟨hEE, hNN, hNE⟩ := S.inner_EN_frame hp; refine ⟨?_, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, S.ellipseVecB_eq_E_N hp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hEE, hNN, S.orth_EN hp, hNE]; ring
  · rw [← real_inner_self_eq_norm_sq, S.ellipseVecC_eq_E_N hp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hEE, hNN, S.orth_EN hp, hNE]; ring
  · rw [S.ellipseVecB_eq_E_N hp, S.ellipseVecC_eq_E_N hp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hEE, hNN, S.orth_EN hp, hNE]; ring

/-- Identity $\|\vec{H}(p)\|^2 - K(p) = \|\vec{B}(p)\|^2 + \|\vec{C}(p)\|^2$ on `domain`. -/
theorem norm_meanCurvatureVec_sq_sub_gaussianCurvature_eq (hp : p ∈ S.domain) :
    ‖S.meanCurvatureVec p‖ ^ 2 - S.gaussianCurvature p =
      ‖S.ellipseVecB p‖ ^ 2 + ‖S.ellipseVecC p‖ ^ 2 := by
  obtain ⟨hEE, hNN, hNE⟩ := S.inner_EN_frame hp
  obtain ⟨hB, hC, _⟩ := S.norm_ellipseVecB_sq_and_C_sq hp
  have hH : ‖S.meanCurvatureVec p‖ ^ 2 =
      ((S.h11_1 p + S.h22_1 p) / 2) ^ 2 + ((S.h11_2 p + S.h22_2 p) / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, S.meanCurvatureVec_eq_E_N hp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hEE, hNN, S.orth_EN hp, hNE]; ring
  rw [hH, S.gaussianCurvature_eq_det_shapeMatrix hp, Matrix.det_fin_two, Matrix.det_fin_two,
    shapeMatrixE_zero_zero, shapeMatrixE_one_one, shapeMatrixE_zero_one, shapeMatrixE_one_zero,
    shapeMatrixN_zero_zero, shapeMatrixN_one_one, shapeMatrixN_zero_one, shapeMatrixN_one_zero,
    hB, hC]; ring
/-- Circle characterization of Wintgen equality: `IsWintgenIdealAt` holds iff `ellipseVecB` and
`ellipseVecC` are orthogonal and have equal norm. -/
theorem isWintgenIdealAt_iff_curvatureEllipse_circle (hp : p ∈ S.domain) :
    S.IsWintgenIdealAt p ↔ ‖S.ellipseVecB p‖ = ‖S.ellipseVecC p‖ ∧
      ⟪S.ellipseVecB p, S.ellipseVecC p⟫ = 0 := by
  obtain ⟨hB, hC, hBC⟩ := S.norm_ellipseVecB_sq_and_C_sq hp
  simp only [S.h11_1_eq hp, S.h12_1_eq hp, S.h22_1_eq_a23 hp, S.h11_2_eq hp, S.h12_2_eq hp,
    S.h22_2_eq_a34 hp] at hB hC hBC
  rw [S.isWintgenIdealAt_iff hp]; constructor
  · rintro ⟨ha23, ha34 | ha34⟩ <;>
    · have hBsq : ‖S.ellipseVecB p‖ ^ 2 = S.kg2 p ^ 2 := by
        rw [hB, ha23, ha34]; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring
      exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hBsq.trans (by rw [hC]; ring)),
        by rw [hBC, ha23]; ring⟩
  · rintro ⟨hnorm, horth⟩
    have hsq : ‖S.ellipseVecB p‖ ^ 2 = ‖S.ellipseVecC p‖ ^ 2 := by rw [hnorm]
    rw [hB, hC] at hsq
    have ha23 : S.a23 p = 0 := by
      by_cases hkg : S.kg2 p = 0
      · obtain ⟨h0, _⟩ := sq_add_sq_div_eq_zero one_ne_zero
          (show (((0 - -S.a23 p / (S.kn p ^ 2 * S.tg1 p)) / 2) ^ 2 +
            ((S.kn p - S.a34 p / (S.kn p ^ 2 * S.tg1 p)) / 2) ^ 2) / 1 = 0 by
            rw [hkg] at hsq; linarith)
        rw [neg_div, sub_neg_eq_add, zero_add] at h0
        exact (div_eq_zero_iff.mp (by linarith : S.a23 p / (S.kn p ^ 2 * S.tg1 p) = 0)
          ).resolve_right (S.kn_sq_mul_tg1_ne_zero hp)
      · rw [hBC] at horth; field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp] at horth
        exact (mul_eq_zero.mp
          (by linear_combination -horth : S.a23 p * S.kg2 p = 0)).resolve_right hkg
    refine ⟨ha23, ?_⟩; rw [ha23] at hsq
    have hprod : (S.a34 p - S.kn p ^ 2 * S.tg1 p * (S.kn p - 2 * S.kg2 p)) *
        (S.a34 p - S.kn p ^ 2 * S.tg1 p * (S.kn p + 2 * S.kg2 p)) = 0 := by
      have hclear : ((S.kn p * (S.kn p ^ 2 * S.tg1 p) - S.a34 p) /
          (2 * (S.kn p ^ 2 * S.tg1 p))) ^ 2 = S.kg2 p ^ 2 := by
        rw [← show (S.kn p - S.a34 p / (S.kn p ^ 2 * S.tg1 p)) / 2 =
            (S.kn p * (S.kn p ^ 2 * S.tg1 p) - S.a34 p) / (2 * (S.kn p ^ 2 * S.tg1 p)) by
          field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]]; norm_num at hsq; linarith
      rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero
        (S.kn_sq_mul_tg1_ne_zero hp)))] at hclear; linear_combination hclear
    exact (mul_eq_zero.mp hprod).imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
/-- At a Wintgen ideal point on `domain`, `curvatureEllipse` equals the circle in the normal plane
$\mathrm{span}\{E(p), N(p)\}$ centered at $\vec{H}(p)$ of radius $\|\vec{B}(p)\|$. -/
theorem curvatureEllipse_eq_normal_circle_of_isWintgenIdealAt (hp : p ∈ S.domain)
    (hw : S.IsWintgenIdealAt p) : S.curvatureEllipse p =
      { w | ∃ u ∈ Submodule.span ℝ {S.E p, S.N p},
          ‖u‖ = 1 ∧ S.meanCurvatureVec p + ‖S.ellipseVecB p‖ • u = w } := by
  obtain ⟨hBC_norm, hBC_orth⟩ := (S.isWintgenIdealAt_iff_curvatureEllipse_circle hp).mp hw
  obtain ⟨ha23, ha34_or⟩ := (S.isWintgenIdealAt_iff hp).mp hw
  have hC_eq : S.ellipseVecC p = (-S.kg2 p) • S.E p := by
    rw [S.ellipseVecC_eq_E_N hp, S.h12_1_eq hp, S.h12_2_eq hp, zero_smul, add_zero]
  have hB_sign : ∃ s : ℝ, s ^ 2 = 1 ∧ S.ellipseVecB p = (s * S.kg2 p) • S.N p := by
    rw [S.ellipseVecB_eq_E_N hp, S.h11_1_eq hp, S.h22_1_eq_a23 hp, S.h11_2_eq hp,
      S.h22_2_eq_a34 hp, ha23]
    rcases ha34_or with ha34 | ha34
    · exact ⟨1, one_pow 2, by rw [ha34, show (S.kn p - S.kn p ^ 2 * S.tg1 p *
        (S.kn p - 2 * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)) / 2 = 1 * S.kg2 p by
          field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring]; simp⟩
    · exact ⟨-1, by norm_num, by rw [ha34, show (S.kn p - S.kn p ^ 2 * S.tg1 p *
        (S.kn p + 2 * S.kg2 p) / (S.kn p ^ 2 * S.tg1 p)) / 2 = (-1) * S.kg2 p by
          field_simp [S.kn_ne_zero hp, S.tg1_ne_zero hp]; ring]; simp⟩
  obtain ⟨s, hs2, hB_eq⟩ := hB_sign; rw [S.curvatureEllipse_eq_Icc hp]; set r := ‖S.ellipseVecB p‖
  have hr_eq : r = |S.kg2 p| := by
    rw [show r = ‖S.ellipseVecC p‖ from hBC_norm, hC_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      S.unit_E hp, mul_one]
  ext z; constructor
  · rintro ⟨θ, _, rfl⟩; by_cases hr : r = 0
    · exact ⟨S.E p, Submodule.subset_span (Set.mem_insert _ _), S.unit_E hp,
        by simp [hr, norm_eq_zero.mp hr, norm_eq_zero.mp (hBC_norm.symm.trans hr)]⟩
    · set u := r⁻¹ • (Real.cos (2 * θ) • S.ellipseVecB p + Real.sin (2 * θ) • S.ellipseVecC p)
      have hu_span : u ∈ Submodule.span ℝ {S.E p, S.N p} := Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (S.ellipseVecB_mem_span_E_N hp))
          (Submodule.smul_mem _ _ (S.ellipseVecC_mem_span_E_N hp)))
      have hu_norm : ‖u‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        have hBB : ⟪S.ellipseVecB p, S.ellipseVecB p⟫ = r ^ 2 := real_inner_self_eq_norm_sq _
        have hCC : ⟪S.ellipseVecC p, S.ellipseVecC p⟫ = r ^ 2 := by
          rw [real_inner_self_eq_norm_sq, ← hBC_norm]
        have hCB : ⟪S.ellipseVecC p, S.ellipseVecB p⟫ = 0 := by rw [real_inner_comm, hBC_orth]
        rw [← real_inner_self_eq_norm_sq]
        simp only [u, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          hBB, hCC, hBC_orth, hCB, conj_trivial]
        field_simp [hr]; linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * θ)
      exact ⟨u, hu_span, hu_norm, by simp only [u, smul_smul, mul_inv_cancel₀ hr, one_smul,
        add_assoc]⟩
  · rintro ⟨u, hu_span, hu_norm, rfl⟩; by_cases hr : r = 0
    · exact ⟨0, ⟨le_rfl, by positivity⟩,
        by simp [hr, norm_eq_zero.mp hr, norm_eq_zero.mp (hBC_norm.symm.trans hr)]⟩
    · have hu_exp : u = ⟪u, S.E p⟫ • S.E p + ⟪u, S.N p⟫ • S.N p :=
        S.eq_inner_E_N_of_mem_orthogonal hp (by rwa [S.orthogonal_range_fderiv_omega hp])
      obtain ⟨hEE, hNN, hNE⟩ := S.inner_EN_frame hp; set α := ⟪u, S.E p⟫; set β := ⟪u, S.N p⟫
      have hαβ : α ^ 2 + β ^ 2 = 1 := by
        have h : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
        conv_lhs at h => rw [hu_exp]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          hEE, hNN, S.orth_EN hp, hNE] at h; linarith
      have hkg_sq : S.kg2 p ^ 2 = r ^ 2 := by rw [hr_eq, sq_abs]
      have hc_sq : (s * S.kg2 p / r * β) ^ 2 + (-S.kg2 p / r * α) ^ 2 = 1 := by
        field_simp [hr]; rw [hs2, hkg_sq]; linear_combination r ^ 2 * hαβ
      obtain ⟨φ, hφ, hcos, hsin⟩ := exists_angle_mem_Icc_of_sq_add_sq hc_sq
      refine ⟨φ / 2, ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩, ?_⟩
      rw [show 2 * (φ / 2) = φ by ring, hcos, hsin, hB_eq, hC_eq, hu_exp, smul_smul, smul_smul,
        smul_add, smul_smul, smul_smul, show s * S.kg2 p / r * β * (s * S.kg2 p) = r * β by
          field_simp [hr]; rw [hs2, hkg_sq]; ring,
        show -S.kg2 p / r * α * -S.kg2 p = r * α by field_simp [hr]; rw [hkg_sq]]; abel

end WintgenIdeal

end BetchovDaRiosED2Surface
end Papers.arxiv_2406_05139
end
