module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Cho, Katrin Leschke, Yuta Ogata,
   "Discrete constant mean curvature cylinders and isothermic tori", arXiv:2401.06570 (v1),
   https://arxiv.org/abs/2401.06570v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_06570.Basic
public import Papers.arxiv_2401_06570.ContinuumAndResonance
public import Papers.arxiv_2401_06570.DiscreteCircle
public import Papers.arxiv_2401_06570.IsothermicAndDarboux
public import Papers.arxiv_2401_06570.Monodromy
public import Papers.arxiv_2401_06570.PolarisedCurves
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Discrete Homogeneous Tori in `S³` and Explicit Torus Parametrisation Definitions

Formalization of the first half of Section 4.5 (, lines 1310–1435) of Joseph
Cho, Katrin Leschke, and Yuta Ogata, *Discrete constant mean curvature cylinders and isothermic
tori* (`arXiv:2401.06570v1`, `CLO_discTori.tex`): discrete
homogeneous tori in `S³`, cross-ratio and curvature-line polarisations, left-affine invariance of
resonance points, simultaneous resonance and double periodicity of Darboux transforms, and the
explicit closed-form torus functions `(a_{m,n}, b_{m,n})` with their initial conditions and
`\tilde{\gamma}^\pm`-expansions.

## Main declarations

- `homogeneousTorus`, `torusMuH`, `torusMuV`, `homogeneousTorus_mem_sphere`,
  `homogeneousTorus_periodic`, `homogeneousTorus_crossRatio`,
  `homogeneousTorus_isDiscreteIsothermic`, `homogeneousTorus_mCurvatureLine_arcLength`,
  `homogeneousTorus_nCurvatureLine_negArcLength`: discrete homogeneous tori
  `f_{m,n} = q e^{2\pi i n/N} + \mathbf{j} p e^{2\pi i m/M}` in `S³`, cross-ratios, and
  curvature-line polarisations.
- `isResonancePoint_affine_left`, `homogeneousTorus_mCurvatureLine_isResonancePoint_iff`,
  `homogeneousTorus_nCurvatureLine_isResonancePoint_iff`,
  `homogeneousTorus_darboux_doubly_periodic`, `homogeneousTorus_darboux_sphere`: left-affine
  invariance of resonance points, double periodicity of Darboux transforms of homogeneous tori,
  and `S³`-preservation.
- `torusTildeGammaPlus`, `torusTildeGammaMinus`, `torusGammaPlus`, `torusGammaMinus`,
  `torusSolA`, `torusSolB`, `torusAbInv`, `torusDarboux`, `torusGammaPlus_eq_circleSol`,
  `torusGammaMinus_eq_circleSol`, `torusSolA_zero_eq`, `torusSolB_zero_eq`,
  `torusSolA_eq_tildeGamma`, `torusSolB_eq_tildeGamma`: definitions, `n = 0` initial conditions,
  and `\tilde{\gamma}^\pm`-expansions for the closed-form discrete isothermic torus
  parametrisation.

## Source correspondence

- `CLO_discTori.tex` (`arXiv:2401.06570v1`, Section 4.5):
  - Lines 1311–1326: discrete homogeneous tori in `S³`, cross-ratio, curvature-line polarisations.
  - Lines 1327–1352: simultaneous resonance of
    `m`- and `n`-curvature lines and double periodicity of Darboux transforms.
  - Lines 1354–1435: definitions, initial conditions, and `\tilde{\gamma}^\pm`-expansions
    for explicit discrete isothermic tori.

## Formalization Notes

In `CLO_discTori.tex` (`arXiv:2401.06570v1`), Section 4.5 has
three typographical misprints corrected internally elsewhere in the section: line 1348 writes
`\rho_2 M` for `\rho_2 N`; lines 1368 and 1428 have a stray
subscript `\pi_1`; line 1396 writes `\sec{\tfrac{k_1\pi}{\rho_1 N}}` for
`\sec{\tfrac{k_1\pi}{\rho_1 M}}` (corrected on line 1423).
-/

public section

open Metric
open scoped Quaternion

namespace Papers.arxiv_2401_06570

/-! ### Private algebraic and trigonometric helpers -/

section PrivateHelpers

private lemma coeComplex_sub (z w : ℂ) : ((z - w : ℂ) : ℍ) = (z : ℍ) - (w : ℍ) := by ext <;> simp
private lemma coeComplex_eq_zero_iff {z : ℂ} : (z : ℍ) = 0 ↔ z = 0 :=
  ⟨fun h ↦ Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h),
    fun h ↦ by simp [h]⟩
private lemma mul_coe_real (q : ℍ) (x : ℝ) : q * (x : ℍ) = (x : ℍ) * q :=
  (Quaternion.coe_commutes x q).symm
private lemma mul_coe_real_mid (a b : ℍ) (x : ℝ) : a * ((x : ℍ) * b) = (x : ℍ) * (a * b) := by
  rw [← mul_assoc, mul_coe_real, mul_assoc]
private lemma normSq_add_quatJ_mul (z w : ℂ) :
    ((z : ℍ) + quatJ * (w : ℍ)).normSq = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  have hz : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hw : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((z : ℍ) + quatJ * (w : ℍ)).re = z.re := by simp
  have hi : ((z : ℍ) + quatJ * (w : ℍ)).imI = z.im := by simp
  have hj : ((z : ℍ) + quatJ * (w : ℍ)).imJ = w.re := by simp
  have hk : ((z : ℍ) + quatJ * (w : ℍ)).imK = -w.im := by simp
  rw [Quaternion.normSq_def', hre, hi, hj, hk]; nlinarith
private lemma pi_div_mem_Ioo {M : ℕ} (hM : 2 < M) :
    0 < Real.pi / M ∧ Real.pi / M < Real.pi / 2 :=
  ⟨div_pos Real.pi_pos (by exact_mod_cast (show 0 < M by omega)),
    div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast hM)⟩
private lemma sin_pi_div_pos {M : ℕ} (hM : 2 < M) : 0 < Real.sin (Real.pi / M) :=
  Real.sin_pos_of_pos_of_lt_pi (pi_div_mem_Ioo hM).1
    (by linarith [(pi_div_mem_Ioo hM).2, Real.pi_pos])
private lemma cos_pi_div_pos {M : ℕ} (hM : 2 < M) : 0 < Real.cos (Real.pi / M) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(pi_div_mem_Ioo hM).1, Real.pi_pos], (pi_div_mem_Ioo hM).2⟩
private lemma add_angle_eq {N ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) + k) * Real.pi / (ρ * N) = Real.pi / N + k * Real.pi / (ρ * N) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']
private lemma sub_angle_eq {N ρ : ℕ} (hρ : 0 < ρ) (k : ℤ) :
    ((ρ : ℝ) - k) * Real.pi / (ρ * N) = Real.pi / N - k * Real.pi / (ρ * N) := by
  have hρ' : (ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hρ.ne'; field_simp [hρ']
private lemma sin_sub_sin_cancel {N ρ₂ : ℕ} {k₂ : ℤ} (hN : 2 < N) (hρ₂ : 0 < ρ₂)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0) :
    ((1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹) *
      (Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) -
        Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))) = 1 := by
  rw [add_angle_eq hρ₂ k₂, sub_angle_eq hρ₂ k₂]
  set A := Real.pi / N; set B := (k₂ : ℝ) * Real.pi / (ρ₂ * N)
  rw [Real.sin_add, Real.sin_sub]
  have hcosN : Real.cos A ≠ 0 := (cos_pi_div_pos hN).ne'
  field_simp [hcosN, hsin2]; ring
private lemma mat_mul_of_2 {a b c d e f g h : ℍ} :
    Matrix.of ![![a, b], ![c, d]] * Matrix.of ![![e, f], ![g, h]] =
      Matrix.of ![![a * e + b * g, a * f + b * h], ![c * e + d * g, c * f + d * h]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mat_eq_of (A : Matrix (Fin 2) (Fin 2) ℍ) :
    A = Matrix.of ![![A 0 0, A 0 1], ![A 1 0, A 1 1]] := by
  refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> rfl


end PrivateHelpers

/-! ### 1. Discrete homogeneous tori in `S³` -/

section HomogeneousTori

/-- Discrete homogeneous torus `f_{m,n} = q e^{2\pi i n / N} + \mathbf{j} p e^{2\pi i m / M}` in
`\mathbb{H}` (line 1313 of `CLO_discTori.tex`), taking values in `S³` when `p^2 + q^2 = 1`. -/
noncomputable def homogeneousTorus (p q : ℝ) (M N : ℕ) (v : ℤ × ℤ) : ℍ :=
  (((q : ℂ) * circleExp N v.2 : ℂ) : ℍ) + quatJ * (((p : ℂ) * circleExp M v.1 : ℂ) : ℍ)
theorem homogeneousTorus_def (p q : ℝ) (M N : ℕ) (v : ℤ × ℤ) :
    homogeneousTorus p q M N v =
      (((q : ℂ) * circleExp N v.2 : ℂ) : ℍ) + quatJ * (((p : ℂ) * circleExp M v.1 : ℂ) : ℍ) := by
  rfl
@[simp] theorem homogeneousTorus_zero_zero (p q : ℝ) (M N : ℕ) :
    homogeneousTorus p q M N (0, 0) = (q : ℍ) + quatJ * (p : ℍ) := by
  simp [homogeneousTorus_def]
/-- Squared quaternionic norm `|f_{m,n}|^2 = p^2 + q^2` of a discrete homogeneous torus. -/
theorem homogeneousTorus_normSq (p q : ℝ) (M N : ℕ) (v : ℤ × ℤ) :
    (homogeneousTorus p q M N v).normSq = p ^ 2 + q ^ 2 := by
  rw [homogeneousTorus_def, normSq_add_quatJ_mul, norm_mul, norm_mul, norm_circleExp,
    norm_circleExp, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, add_comm]
/-- When `p^2 + q^2 = 1`, every vertex of `homogeneousTorus p q M N` lies in `S³`
(line 1315 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_mem_sphere {p q : ℝ} (hpq : p ^ 2 + q ^ 2 = 1) (M N : ℕ) (v : ℤ × ℤ) :
    homogeneousTorus p q M N v ∈ sphere (0 : ℍ) 1 :=
  normSq_eq_one_iff_mem_sphere.mp ((homogeneousTorus_normSq p q M N v).trans hpq)
/-- Horizontal `\rho_1 M`-periodicity of `homogeneousTorus`. -/
theorem homogeneousTorus_periodic_m (p q : ℝ) (M N ρ₁ : ℕ) (m n : ℤ) :
    homogeneousTorus p q M N (m + (ρ₁ * M : ℕ), n) = homogeneousTorus p q M N (m, n) := by
  simp only [homogeneousTorus_def, circleExp_periodic]
/-- Vertical `\rho_2 N`-periodicity of `homogeneousTorus`. -/
theorem homogeneousTorus_periodic_n (p q : ℝ) (M N ρ₂ : ℕ) (m n : ℤ) :
    homogeneousTorus p q M N (m, n + (ρ₂ * N : ℕ)) = homogeneousTorus p q M N (m, n) := by
  simp only [homogeneousTorus_def, circleExp_periodic]
/-- Fundamental `(M, N)`-double periodicity of `homogeneousTorus`. -/
theorem homogeneousTorus_periodic (p q : ℝ) (M N : ℕ) (m n : ℤ) :
    homogeneousTorus p q M N (m + M, n) = homogeneousTorus p q M N (m, n) ∧
      homogeneousTorus p q M N (m, n + N) = homogeneousTorus p q M N (m, n) :=
  ⟨by simpa using homogeneousTorus_periodic_m p q M N 1 m n,
   by simpa using homogeneousTorus_periodic_n p q M N 1 m n⟩

/-- Horizontal edge label `\mu_{ij} = (p^2 |1 - e^{2\pi i/M}|^2)^{-1}` of a discrete homogeneous
torus (line 1323 of `CLO_discTori.tex`). -/
noncomputable def torusMuH (p : ℝ) (M : ℕ) : ℤ → ℝ := circlePol (p ^ 2) M
theorem torusMuH_def (p : ℝ) (M : ℕ) : torusMuH p M = circlePol (p ^ 2) M := by rfl
@[simp] theorem torusMuH_apply (p : ℝ) (M : ℕ) (m : ℤ) :
    torusMuH p M m = circlePol (p ^ 2) M m := by rfl
theorem torusMuH_inv (p : ℝ) (M : ℕ) (m : ℤ) :
    (torusMuH p M m)⁻¹ = p ^ 2 * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 := circlePol_inv (p ^ 2) M m

/-- Vertical edge label `\mu_{i\ell} = (-q^2 |1 - e^{2\pi i/N}|^2)^{-1}` of a discrete homogeneous
torus (line 1323 of `CLO_discTori.tex`). -/
noncomputable def torusMuV (q : ℝ) (N : ℕ) : ℤ → ℝ := circlePol (-(q ^ 2)) N
theorem torusMuV_def (q : ℝ) (N : ℕ) : torusMuV q N = circlePol (-(q ^ 2)) N := by rfl
@[simp] theorem torusMuV_apply (q : ℝ) (N : ℕ) (n : ℤ) :
    torusMuV q N n = circlePol (-(q ^ 2)) N n := by rfl
theorem torusMuV_inv (q : ℝ) (N : ℕ) (n : ℤ) :
    (torusMuV q N n)⁻¹ = -(q ^ 2) * ‖(1 : ℂ) - circleExp N 1‖ ^ 2 := circlePol_inv (-(q ^ 2)) N n

/-- Horizontal edge difference of `homogeneousTorus`, independent of `n`. -/
theorem homogeneousTorus_horiz_sub (p q : ℝ) (M N : ℕ) (m n : ℤ) :
    homogeneousTorus p q M N (m, n) - homogeneousTorus p q M N (m + 1, n) =
      discreteCircle p M m - discreteCircle p M (m + 1) := by
  simp only [homogeneousTorus_def, discreteCircle_def]; abel

/-- Vertical edge difference of `homogeneousTorus`, independent of `m`. -/
theorem homogeneousTorus_vert_sub (p q : ℝ) (M N : ℕ) (m n : ℤ) :
    homogeneousTorus p q M N (m, n) - homogeneousTorus p q M N (m, n + 1) =
      (((q : ℂ) * circleExp N n * (1 - circleExp N 1) : ℂ) : ℍ) := by
  simp only [homogeneousTorus_def]
  rw [show (((q : ℂ) * circleExp N n : ℂ) : ℍ) + quatJ * (((p : ℂ) * circleExp M m : ℂ) : ℍ) -
      ((((q : ℂ) * circleExp N (n + 1) : ℂ) : ℍ) + quatJ * (((p : ℂ) * circleExp M m : ℂ) : ℍ)) =
      (((q : ℂ) * circleExp N n : ℂ) : ℍ) - (((q : ℂ) * circleExp N (n + 1) : ℂ) : ℍ) by abel,
    ← coeComplex_sub, circleExp_add]
  congr 1; ring

/-- Exact cross-ratio of every elementary quadrilateral of a discrete homogeneous torus
(line 1319 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_crossRatio {p q : ℝ} {M N : ℕ} (m n : ℤ) :
    quatCrossRatio (homogeneousTorus p q M N (m, n)) (homogeneousTorus p q M N (m + 1, n))
        (homogeneousTorus p q M N (m + 1, n + 1)) (homogeneousTorus p q M N (m, n + 1)) =
      ((-(p ^ 2 * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 /
          (q ^ 2 * ‖(1 : ℂ) - circleExp N 1‖ ^ 2)) : ℝ) : ℍ) := by
  set u : ℂ := (p : ℂ) * circleExp M m * (1 - circleExp M 1)
  set v : ℂ := (q : ℂ) * circleExp N n * (1 - circleExp N 1)
  have h1 : homogeneousTorus p q M N (m, n) - homogeneousTorus p q M N (m + 1, n) =
      quatJ * (u : ℍ) := by rw [homogeneousTorus_horiz_sub, discreteCircle_sub]
  have h2 : homogeneousTorus p q M N (m + 1, n) - homogeneousTorus p q M N (m + 1, n + 1) =
      (v : ℍ) := homogeneousTorus_vert_sub p q M N (m + 1) n
  have h3 : homogeneousTorus p q M N (m + 1, n + 1) - homogeneousTorus p q M N (m, n + 1) =
      -(quatJ * (u : ℍ)) := by rw [← neg_sub, homogeneousTorus_horiz_sub, discreteCircle_sub]
  have h4 : homogeneousTorus p q M N (m, n + 1) - homogeneousTorus p q M N (m, n) = -(v : ℍ) := by
    rw [← neg_sub, homogeneousTorus_vert_sub]
  have hv_norm : ‖v‖ ^ 2 = q ^ 2 * ‖(1 : ℂ) - circleExp N 1‖ ^ 2 := by
    simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleExp, mul_one, mul_pow,
      sq_abs]
  have hu_norm : ‖u‖ ^ 2 = p ^ 2 * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 := by
    simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_circleExp, mul_one, mul_pow,
      sq_abs]
  rw [quatCrossRatio_def, h1, h2, h3, h4, inv_neg, mul_neg, mul_neg, neg_mul, neg_neg,
    inv_coeComplex]
  calc
    quatJ * (u : ℍ) * ((v⁻¹ : ℂ) : ℍ) * (quatJ * (u : ℍ)) * ((v⁻¹ : ℂ) : ℍ)
      = quatJ * ((u * v⁻¹ : ℂ) : ℍ) * quatJ * ((u * v⁻¹ : ℂ) : ℍ) := by
          simp only [mul_assoc, ← Quaternion.coeComplex_mul]
    _ = (quatJ * quatJ) * ((star (u * v⁻¹) * (u * v⁻¹) : ℂ) : ℍ) := by
          rw [mul_assoc quatJ ((u * v⁻¹ : ℂ) : ℍ) quatJ, coeComplex_mul_quatJ, ← mul_assoc,
            mul_assoc (quatJ * quatJ), ← Quaternion.coeComplex_mul]
    _ = -((‖u * v⁻¹‖ ^ 2 : ℝ) : ℍ) := by
          rw [quatJ_sq, neg_one_mul, ← Quaternion.coeComplex_coe]
          congr 2; rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    _ = ((-(p ^ 2 * ‖(1 : ℂ) - circleExp M 1‖ ^ 2 /
          (q ^ 2 * ‖(1 : ℂ) - circleExp N 1‖ ^ 2)) : ℝ) : ℍ) := by
          rw [← Quaternion.coe_neg, norm_mul, norm_inv, mul_pow, inv_pow, ← div_eq_mul_inv,
            hu_norm, hv_norm]

/-- Every discrete homogeneous torus with `p ≠ 0`, `q ≠ 0`, `M > 2`, `N > 2` is discrete
isothermic with edge labels `(torusMuH p M, torusMuV q N)` (lines 1319–1325 of
`CLO_discTori.tex`). -/
theorem homogeneousTorus_isDiscreteIsothermic {p q : ℝ} {M N : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) :
    IsDiscreteIsothermic (homogeneousTorus p q M N) (torusMuH p M) (torusMuV q N) := by
  refine (isDiscreteIsothermic_iff _ _ _).2
    ⟨circlePol_ne_zero (pow_ne_zero 2 hp) hM,
     circlePol_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hq)) hN,
     fun m n heq ↦ ?_, fun m n heq ↦ ?_, fun m n ↦ ?_⟩
  · have h := homogeneousTorus_horiz_sub p q M N m n; rw [heq, sub_self] at h
    exact discreteCircle_step_ne hp hM m (sub_eq_zero.mp h.symm)
  · have h := homogeneousTorus_vert_sub p q M N m n; rw [heq, sub_self] at h
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hq) (circleExp_ne_zero N n))
      (one_sub_circleUnit_ne_zero hN) (coeComplex_eq_zero_iff.mp h.symm)
  · rw [homogeneousTorus_crossRatio m n]; congr 1
    rw [torusMuV_apply, torusMuH_apply, circlePol_def, circlePol_def, div_inv_eq_mul, neg_mul,
      inv_neg, neg_mul, div_eq_mul_inv, mul_comm]

/-- Every `m`-curvature line of `homogeneousTorus p q M N` is arc-length polarised with edge
polarisation `torusMuH p M` (line 1325 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_mCurvatureLine_arcLength (p q : ℝ) (M N : ℕ) (n₀ : ℤ) :
    IsArcLengthPolarised (mCurvatureLine (homogeneousTorus p q M N) n₀) (torusMuH p M) :=
  (isArcLengthPolarised_iff _ _).2 fun m ↦ by
    rw [mCurvatureLine_apply, mCurvatureLine_apply, homogeneousTorus_horiz_sub,
      discreteCircle_sub_normSq, torusMuH_inv]

/-- Every `n`-curvature line of `homogeneousTorus p q M N` is negative arc-length polarised with
edge polarisation `torusMuV q N` (line 1325 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_nCurvatureLine_negArcLength (p q : ℝ) (M N : ℕ) (m₀ n : ℤ) :
    (nCurvatureLine (homogeneousTorus p q M N) m₀ n -
        nCurvatureLine (homogeneousTorus p q M N) m₀ (n + 1)).normSq = -(torusMuV q N n)⁻¹ := by
  rw [nCurvatureLine_apply, nCurvatureLine_apply, homogeneousTorus_vert_sub,
    Quaternion.normSq_eq_norm_mul_self, norm_coeComplex, ← sq, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_circleExp, mul_one, mul_pow, sq_abs, torusMuV_inv,
    neg_mul, neg_neg]

end HomogeneousTori

/-! ### 2. Affine invariance of resonance points and double periodicity of Darboux transforms -/

section SimultaneousResonance

private noncomputable def affineMat (u c : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of ![![u, c], ![0, 1]]
private noncomputable def affineMatInv (u c : ℍ) : Matrix (Fin 2) (Fin 2) ℍ :=
  Matrix.of ![![u⁻¹, -(u⁻¹ * c)], ![0, 1]]
private lemma affineMat_mul_inv {u : ℍ} (hu : u ≠ 0) (c : ℍ) :
    affineMat u c * affineMatInv u c = 1 := by
  rw [affineMat, affineMatInv, mat_mul_of_2]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [hu, ← mul_assoc]
private lemma affineMatInv_mul {u : ℍ} (hu : u ≠ 0) (c : ℍ) :
    affineMatInv u c * affineMat u c = 1 := by
  rw [affineMat, affineMatInv, mat_mul_of_2]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [hu]
private lemma curveConnR_affine_left {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {u : ℍ} (hu : u ≠ 0)
    (c : ℍ) (m : ℤ) :
    curveConnR (fun k ↦ u * f k + c) μ ν m =
      affineMat u c * curveConnR f μ ν m * affineMatInv u c := by
  set U : Matrix (Fin 2) (Fin 2) ℍ := Matrix.of ![![u, 0], ![0, 1]]
  set Ui : Matrix (Fin 2) (Fin 2) ℍ := Matrix.of ![![u⁻¹, 0], ![0, 1]]
  have hD : curveConnD (fun k ↦ u * f k + c) μ ν m = U * curveConnD f μ ν m * Ui := by
    have hdiff : (u * f m + c) - (u * f (m + 1) + c) = u * (f m - f (m + 1)) := by
      rw [mul_sub]; abel
    rw [mat_eq_of (curveConnD (fun k ↦ u * f k + c) μ ν m), mat_eq_of (curveConnD f μ ν m),
      mat_mul_of_2, mat_mul_of_2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hu, hdiff, mul_inv_rev]
  have hG : ∀ x : ℍ, frameMat (u * x + c) = affineMat u c * frameMat x * Ui := fun x ↦ by
    rw [mat_eq_of (frameMat (u * x + c)), mat_eq_of (frameMat x), affineMat, mat_mul_of_2,
      mat_mul_of_2]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [hu]
  have hGi : ∀ x : ℍ, frameMatInv (u * x + c) = U * frameMatInv x * affineMatInv u c := fun x ↦ by
    rw [mat_eq_of (frameMatInv (u * x + c)), mat_eq_of (frameMatInv x), affineMatInv, mat_mul_of_2,
      mat_mul_of_2]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [hu, ← mul_assoc]
  have hUiU : Ui * U = 1 := by
    rw [mat_mul_of_2]; refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [hu]
  rw [curveConnR_def, curveConnR_def, hG, hD, hGi]
  calc
    affineMat u c * frameMat (f (m + 1)) * Ui * (U * curveConnD f μ ν m * Ui) *
        (U * frameMatInv (f m) * affineMatInv u c)
      = affineMat u c * frameMat (f (m + 1)) * ((Ui * U) * curveConnD f μ ν m * (Ui * U)) *
          frameMatInv (f m) * affineMatInv u c := by simp only [Matrix.mul_assoc]
    _ = affineMat u c * (frameMat (f (m + 1)) * curveConnD f μ ν m * frameMatInv (f m)) *
          affineMatInv u c := by
        rw [hUiU, Matrix.one_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
private lemma monodromyMat_affine_left {f : ℤ → ℍ} {μ : ℤ → ℝ} {ν : ℝ} {u : ℍ} (hu : u ≠ 0)
    (c : ℍ) (m₀ : ℤ) (K : ℕ) :
    monodromyMat (fun k ↦ u * f k + c) μ ν m₀ K =
      affineMat u c * monodromyMat f μ ν m₀ K * affineMatInv u c := by
  induction K with
  | zero => simp [affineMat_mul_inv hu c]
  | succ k ih =>
    rw [monodromyMat_succ, monodromyMat_succ, curveConnR_affine_left hu c, ih]
    calc
      affineMat u c * curveConnR f μ ν (m₀ + ↑k) * affineMatInv u c *
          (affineMat u c * monodromyMat f μ ν m₀ k * affineMatInv u c)
        = affineMat u c * (curveConnR f μ ν (m₀ + ↑k) *
            ((affineMatInv u c * affineMat u c) * monodromyMat f μ ν m₀ k)) *
            affineMatInv u c := by simp only [Matrix.mul_assoc]
      _ = affineMat u c * (curveConnR f μ ν (m₀ + ↑k) * monodromyMat f μ ν m₀ k) *
            affineMatInv u c := by rw [affineMatInv_mul hu c, Matrix.one_mul]
private lemma mulVec_right_mul (A : Matrix (Fin 2) (Fin 2) ℍ) (v : Fin 2 → ℍ) (h : ℍ) :
    Matrix.mulVec A (fun i ↦ v i * h) = fun i ↦ Matrix.mulVec A v i * h := by
  funext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_mul, mul_assoc]
private lemma mulVec_mul_eq (A B : Matrix (Fin 2) (Fin 2) ℍ) (v : Fin 2 → ℍ) :
    Matrix.mulVec (A * B) v = Matrix.mulVec A (Matrix.mulVec B v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul,
    mul_assoc]; abel

/-- Left quaternionic affine transformations `f ↦ u * f + c` (`u ≠ 0`) preserve resonance points
of discrete polarised curves for every period `K` and spectral parameter `ν`. -/
theorem isResonancePoint_affine_left {f : ℤ → ℍ} {μ : ℤ → ℝ} {K : ℕ} {ν : ℝ} {u : ℍ}
    (hu : u ≠ 0) (c : ℍ) :
    IsResonancePoint (fun m ↦ u * f m + c) μ K ν ↔ IsResonancePoint f μ K ν := by
  set A := affineMat u c; set Ai := affineMatInv u c
  have hAAi : A * Ai = 1 := affineMat_mul_inv hu c
  have hAiA : Ai * A = 1 := affineMatInv_mul hu c
  rw [isResonancePoint_iff, isResonancePoint_iff]
  constructor
  · intro hres w hw
    obtain ⟨h, hh, heig⟩ := hres (Matrix.mulVec A w) (mulVec_ne_zero_of_mul_eq_one hAiA w hw)
    refine ⟨h, hh, ?_⟩
    rw [monodromyMat_affine_left hu c] at heig
    have h1 := congrArg (Matrix.mulVec Ai) heig
    rw [mulVec_right_mul, ← mulVec_mul_eq, ← mulVec_mul_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hAiA, Matrix.one_mul, mulVec_mul_eq, mulVec_mul_eq, ← mulVec_mul_eq Ai A, hAiA,
      Matrix.one_mulVec] at h1
    simpa [← mulVec_mul_eq, hAiA] using h1
  · intro hres v hv
    obtain ⟨h, hh, heig⟩ := hres (Matrix.mulVec Ai v) (mulVec_ne_zero_of_mul_eq_one hAAi v hv)
    refine ⟨h, hh, ?_⟩
    rw [monodromyMat_affine_left hu c, mulVec_mul_eq, mulVec_mul_eq, heig, mulVec_right_mul,
      ← mulVec_mul_eq, hAAi, Matrix.one_mulVec]

/-- Resonance-point characterization for every `m`-curvature line of `homogeneousTorus p q M N`
(lines 1327–1332 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_mCurvatureLine_isResonancePoint_iff {p q : ℝ} {M N ρ₁ : ℕ} {ν : ℝ}
    (hp : p ≠ 0) (hM : 2 < M) (hρ₁ : 0 < ρ₁) (n₀ : ℤ) :
    IsResonancePoint (mCurvatureLine (homogeneousTorus p q M N) n₀) (torusMuH p M) (ρ₁ * M) ν ↔
      ∃ k₁ : ℤ, Real.sin (k₁ * Real.pi / (ρ₁ * M)) ≠ 0 ∧
        Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0 ∧ ν = nuRes (p ^ 2) M ρ₁ k₁ := by
  have heq : mCurvatureLine (homogeneousTorus p q M N) n₀ =
      fun m ↦ (1 : ℍ) * discreteCircle p M m + (((q : ℂ) * circleExp N n₀ : ℂ) : ℍ) :=
    funext fun m ↦ by rw [mCurvatureLine_apply, homogeneousTorus_def, discreteCircle_def, one_mul,
      add_comm]
  rw [heq, torusMuH_def, isResonancePoint_affine_left one_ne_zero]
  exact discreteCircle_isResonancePoint_iff hp (pow_ne_zero 2 hp) hM hρ₁

/-- Resonance-point characterization for every `n`-curvature line of `homogeneousTorus p q M N`
(lines 1333–1337 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_nCurvatureLine_isResonancePoint_iff {p q : ℝ} {M N ρ₂ : ℕ} {ν : ℝ}
    (hq : q ≠ 0) (hN : 2 < N) (hρ₂ : 0 < ρ₂) (m₀ : ℤ) :
    IsResonancePoint (nCurvatureLine (homogeneousTorus p q M N) m₀) (torusMuV q N) (ρ₂ * N) ν ↔
      ∃ k₂ : ℤ, Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0 ∧
        Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0 ∧ ν = nuRes (-(q ^ 2)) N ρ₂ k₂ := by
  have heq : nCurvatureLine (homogeneousTorus p q M N) m₀ =
      fun n ↦ (-quatJ) * discreteCircle q N n + discreteCircle p M m₀ :=
    funext fun n ↦ by rw [nCurvatureLine_apply, homogeneousTorus_def, discreteCircle_def,
      discreteCircle_def, ← mul_assoc, neg_mul, quatJ_sq, neg_neg, one_mul]
  rw [heq, torusMuV_def, isResonancePoint_affine_left (neg_ne_zero.mpr quatJ_ne_zero)]
  exact discreteCircle_isResonancePoint_iff hq (neg_ne_zero.mpr (pow_ne_zero 2 hq)) hN hρ₂

/-- The matched resonance spectral parameter `torusNu` avoids every horizontal edge label
`torusMuH p M m`. -/
theorem torusNu_ne_torusMuH {p : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hp : p ≠ 0) (hM : 2 < M) (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (m : ℤ) :
    torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ torusMuH p M m := by
  rw [← show nuRes (p ^ 2) M ρ₁ k₁ = torusNu M N ρ₁ ρ₂ k₁ k₂ by
      rw [hp2]; exact torusNu_eq_nuRes_m hν0 (hp2 ▸ pow_ne_zero 2 hp), torusMuH_apply]
  exact nuRes_ne_circlePol (pow_ne_zero 2 hp) hM hcos1 m

/-- The matched resonance spectral parameter `torusNu` avoids every vertical edge label
`torusMuV q N n`. -/
theorem torusNu_ne_torusMuV {q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hq : q ≠ 0) (hN : 2 < N) (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂) (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0) (n : ℤ) :
    torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ torusMuV q N n := by
  rw [← show nuRes (-(q ^ 2)) N ρ₂ k₂ = torusNu M N ρ₁ ρ₂ k₁ k₂ by
      rw [hq2]; exact torusNu_eq_neg_nuRes_n hν0 (hq2 ▸ pow_ne_zero 2 hq), torusMuV_apply]
  exact nuRes_ne_circlePol (neg_ne_zero.mpr (pow_ne_zero 2 hq)) hN hcos2 n

/-- Torus double-periodicity theorem (lines 1339–1351 of `CLO_discTori.tex`, ,
): when `p^2 = torusP2` and `q^2 = torusQ2` match the resonance conditions in
both directions with nonzero spectral parameter `\nu = torusNu`, every Darboux transform of
`homogeneousTorus p q M N` at spectral parameter `\nu` is doubly periodic with periods
`(\rho_1 M, \rho_2 N)`. -/
theorem homogeneousTorus_darboux_doubly_periodic {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    {fhat : ℤ × ℤ → ℍ} (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N)
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hsin1 : Real.sin (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0)
    (hd : IsDarbouxTransform (homogeneousTorus p q M N) fhat
      (torusMuH p M) (torusMuV q N) (torusNu M N ρ₁ ρ₂ k₁ k₂)) :
    (∀ m n, fhat (m + (ρ₁ * M : ℕ), n) = fhat (m, n)) ∧
      (∀ m n, fhat (m, n + (ρ₂ * N : ℕ)) = fhat (m, n)) :=
  monodromy_reduction_of_resonance_torus (homogeneousTorus_isDiscreteIsothermic hp hq hM hN)
    (homogeneousTorus_periodic_m p q M N ρ₁)
    (fun m ↦ by simp only [torusMuH_apply, circlePol_def])
    (homogeneousTorus_periodic_n p q M N ρ₂)
    (fun n ↦ by simp only [torusMuV_apply, circlePol_def])
    hd hν0 (torusNu_ne_torusMuH hp hM hcos1 hp2 hν0) (torusNu_ne_torusMuV hq hN hcos2 hq2 hν0)
    ((homogeneousTorus_mCurvatureLine_isResonancePoint_iff hp hM hρ₁ 0).2
      ⟨k₁, hsin1, hcos1, by rw [hp2]; exact (torusNu_eq_nuRes_m hν0 (hp2 ▸ pow_ne_zero 2 hp)).symm⟩)
    ((homogeneousTorus_nCurvatureLine_isResonancePoint_iff hq hN hρ₂ 0).2
      ⟨k₂, hsin2, hcos2,
        by rw [hq2]; exact (torusNu_eq_neg_nuRes_n hν0 (hq2 ▸ pow_ne_zero 2 hq)).symm⟩)

/-- Every Darboux transform (at nonzero spectral parameter) of `homogeneousTorus p q M N` is a
discrete isothermic surface in `ℍ` with factorising functions `(torusMuH p M, torusMuV q N)`
(line 1350 of `CLO_discTori.tex`). -/
theorem homogeneousTorus_darboux_isDiscreteIsothermic {p q : ℝ} {M N : ℕ} {ν : ℝ}
    {fhat : ℤ × ℤ → ℍ} (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N) (hν : ν ≠ 0)
    (hd : IsDarbouxTransform (homogeneousTorus p q M N) fhat (torusMuH p M) (torusMuV q N) ν) :
    IsDiscreteIsothermic fhat (torusMuH p M) (torusMuV q N) :=
  isDarbouxTransform_isDiscreteIsothermic (homogeneousTorus_isDiscreteIsothermic hp hq hM hN) hd hν

/-- `S³`-preservation for Darboux transforms of discrete homogeneous tori (line 1435 of
`CLO_discTori.tex`, ). -/
theorem homogeneousTorus_darboux_sphere {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    {fhat : ℤ × ℤ → ℍ} (hp : p ≠ 0) (hq : q ≠ 0) (hM : 2 < M) (hN : 2 < N)
    (hcos1 : Real.cos (k₁ * Real.pi / (ρ₁ * M)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hp2 : p ^ 2 = torusP2 M N ρ₁ ρ₂ k₁ k₂) (hq2 : q ^ 2 = torusQ2 M N ρ₁ ρ₂ k₁ k₂)
    (hν0 : torusNu M N ρ₁ ρ₂ k₁ k₂ ≠ 0)
    (hd : IsDarbouxTransform (homogeneousTorus p q M N) fhat
      (torusMuH p M) (torusMuV q N) (torusNu M N ρ₁ ρ₂ k₁ k₂))
    (h0 : ∃ v₀ : ℤ × ℤ, fhat v₀ ∈ sphere (0 : ℍ) 1) :
    ∀ v : ℤ × ℤ, fhat v ∈ sphere (0 : ℍ) 1 := by
  have hpq : p ^ 2 + q ^ 2 = 1 := by rw [hp2, hq2]; exact torusP2_add_torusQ2 hν0
  obtain ⟨⟨m₀, n₀⟩, hm₀⟩ := h0
  have hall := (isDarbouxTransform_sphere_iff
    (fun m n ↦ homogeneousTorus_mem_sphere hpq M N (m, n))
    (homogeneousTorus_isDiscreteIsothermic hp hq hM hN) hd hν0
    (torusNu_ne_torusMuH hp hM hcos1 hp2 hν0)
    (torusNu_ne_torusMuV hq hN hcos2 hq2 hν0)).2 ⟨m₀, n₀, hm₀⟩
  exact fun ⟨m, n⟩ ↦ hall m n

end SimultaneousResonance

/-! ### 3. Explicit closed-form parametrisation of discrete isothermic tori -/

section ExplicitTori

/-- Auxiliary periodic factor `\tilde{\gamma}^+_m` from line 1423 of `CLO_discTori.tex`. -/
noncomputable def torusTildeGammaPlus (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
      circleAlpha M ρ₁ k₁ cPlus cMinus m +
    ((q / p * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) *
        (Real.sin (Real.pi / M))⁻¹ * (Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ : ℝ) : ℍ) *
      circleBeta M ρ₁ k₁ cPlus cMinus m

/-- Auxiliary periodic factor `\tilde{\gamma}^-_m` from line 1423 of `CLO_discTori.tex`. -/
noncomputable def torusTildeGammaMinus (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
      circleAlpha M ρ₁ k₁ cPlus cMinus m +
    ((q / p * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) *
        (Real.sin (Real.pi / M))⁻¹ * (Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ : ℝ) : ℍ) *
      circleBeta M ρ₁ k₁ cPlus cMinus m

/-- Coefficient function `\gamma^+_m` along the `m`-curvature line (line 1398 of
`CLO_discTori.tex`). -/
noncomputable def torusGammaPlus (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
    (((Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
    torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m

/-- Coefficient function `\gamma^-_m` along the `m`-curvature line (line 1398 of
`CLO_discTori.tex`). -/
noncomputable def torusGammaMinus (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) : ℍ :=
  (((1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
    (((Complex.exp (-(Real.pi * Complex.I / M)) *
        ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ) *
    torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m

/-- Explicit closed-form Riccati solution `a_{m,n}` (, line 1376 of
`CLO_discTori.tex`). -/
noncomputable def torusSolA (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m n : ℤ) : ℍ :=
  (((Complex.exp (Real.pi * Complex.I / N) *
      ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) : ℍ) *
    (((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
        torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m +
      ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
        torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m)

/-- Explicit closed-form Riccati solution `b_{m,n}` (, lines 1377–1382 of
`CLO_discTori.tex`). -/
noncomputable def torusSolB (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m n : ℤ) : ℍ :=
  ((-(2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
    (((Complex.exp (-(Real.pi * Complex.I / N)) *
        ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) : ℍ) *
    (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
        ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
        torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m +
      ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
        ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
        torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m)

/-- Simplified quotient `a_{m,n} b_{m,n}^{-1}` (, lines 1414–1420 of
`CLO_discTori.tex`). -/
noncomputable def torusAbInv (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m n : ℤ) : ℍ :=
  ((-2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
    ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ) *
    ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ) *
    (((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
        torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
      ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
        torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) *
    (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
        ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
        torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
      ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
        ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
        torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m)⁻¹ *
    ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ) *
    ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ)

/-- Closed-form discrete isothermic torus `\hat{f}_{m,n} = f_{m,n} + a_{m,n} b_{m,n}^{-1}`
obtained as a Darboux transform of `homogeneousTorus p q M N` (line 1432 of
`CLO_discTori.tex`). -/
noncomputable def torusDarboux (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (v : ℤ × ℤ) : ℍ :=
  homogeneousTorus p q M N v + torusAbInv p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus v.1 v.2

theorem torusTildeGammaPlus_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          circleAlpha M ρ₁ k₁ cPlus cMinus m +
        ((q / p * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) *
            (Real.sin (Real.pi / M))⁻¹ * (Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ : ℝ) : ℍ) *
          circleBeta M ρ₁ k₁ cPlus cMinus m := by rfl
theorem torusTildeGammaMinus_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      ((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
          circleAlpha M ρ₁ k₁ cPlus cMinus m +
        ((q / p * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) *
            (Real.sin (Real.pi / M))⁻¹ * (Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ : ℝ) : ℍ) *
          circleBeta M ρ₁ k₁ cPlus cMinus m := by rfl
theorem torusGammaPlus_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
          (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / M)) *
            ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) :
          ℍ) *
        torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m := by rfl
theorem torusGammaMinus_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m : ℤ) :
    torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      (((1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
          (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / M)) *
            ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) :
          ℍ) *
        torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m := by rfl
theorem torusSolA_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m n : ℤ) :
    torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n =
      (((Complex.exp (Real.pi * Complex.I / N) *
          ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) : ℍ) *
        (((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m +
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) := by rfl
theorem torusSolB_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m n : ℤ) :
    torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n =
      ((-(2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / N)) *
            ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) :
          ℍ) *
        (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m +
          ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) := by rfl
theorem torusAbInv_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) (cPlus cMinus : ℍ) (m n : ℤ) :
    torusAbInv p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n =
      ((-2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
        ((Complex.exp (-(Real.pi * Complex.I * m / M)) : ℂ) : ℍ) *
        ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ) *
        (((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) *
        (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m)⁻¹ *
        ((Complex.exp (Real.pi * Complex.I * m / M) : ℂ) : ℍ) *
        ((Complex.exp (Real.pi * Complex.I * n / N) : ℂ) : ℍ) := by rfl
theorem torusDarboux_def (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (v : ℤ × ℤ) :
    torusDarboux p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus v =
      homogeneousTorus p q M N v + torusAbInv p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus v.1 v.2 := by rfl

private lemma torusGamma_coeff_identity (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ) :
    (2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))) *
        (2 * p * Real.sin (Real.pi / M) * Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ =
      q / p * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) *
        (Real.sin (Real.pi / M))⁻¹ * (Real.cos (k₁ * Real.pi / (ρ₁ * M)))⁻¹ := by
  simp only [mul_inv, div_eq_mul_inv]; ring

/-- Expression of `torusGammaPlus` directly in terms of `(circleSolA, circleSolB)`. -/
theorem torusGammaPlus_eq_circleSol (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
          (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            circleSolA M ρ₁ k₁ cPlus cMinus m +
          ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            circleSolB p M ρ₁ k₁ cPlus cMinus m) := by
  rw [torusGammaPlus_def, torusTildeGammaPlus_def, circleSolA_def, circleSolB_def, mul_assoc]
  congr 1
  set Qm : ℍ := (((Complex.exp (-(Real.pi * Complex.I / M)) *
    ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ)
  rw [mul_add, mul_coe_real_mid Qm, mul_coe_real_mid Qm,
    ← mul_assoc ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ),
    ← mul_assoc ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ),
    ← Quaternion.coe_mul, torusGamma_coeff_identity, mul_assoc _ Qm]

/-- Expression of `torusGammaMinus` directly in terms of `(circleSolA, circleSolB)`. -/
theorem torusGammaMinus_eq_circleSol (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m =
      (((1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
          (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            circleSolA M ρ₁ k₁ cPlus cMinus m +
          ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            circleSolB p M ρ₁ k₁ cPlus cMinus m) := by
  rw [torusGammaMinus_def, torusTildeGammaMinus_def, circleSolA_def, circleSolB_def, mul_assoc]
  congr 1
  set Qm : ℍ := (((Complex.exp (-(Real.pi * Complex.I / M)) *
    ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) : ℍ)
  rw [mul_add, mul_coe_real_mid Qm, mul_coe_real_mid Qm,
    ← mul_assoc ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ),
    ← mul_assoc ((2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℍ),
    ← Quaternion.coe_mul, torusGamma_coeff_identity, mul_assoc _ Qm]

/-- Initial condition at `n = 0` (, line 1361 of `CLO_discTori.tex`):
`torusSolA ... m 0 = circleSolA M ρ₁ k₁ cPlus cMinus m`. -/
theorem torusSolA_zero_eq {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hN : 2 < N) (hρ₂ : 0 < ρ₂) (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m 0 = circleSolA M ρ₁ k₁ cPlus cMinus m := by
  rw [torusSolA_def]
  simp only [zpow_zero, Int.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero,
    Quaternion.coeComplex_one, one_mul]
  rw [torusGammaPlus_eq_circleSol, torusGammaMinus_eq_circleSol]
  set c : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set sP : ℝ := Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N))
  set sM : ℝ := Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))
  set K : ℝ := 2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))
  set a0 := circleSolA M ρ₁ k₁ cPlus cMinus m; set b0 := circleSolB p M ρ₁ k₁ cPlus cMinus m
  have hneg : ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) = -(c : ℍ) := by
    rw [← Quaternion.coe_neg]; congr 1; simp only [c]; ring
  rw [hneg]
  calc
    -(c : ℍ) * ((sM : ℍ) * a0 + (K : ℍ) * b0) + (c : ℍ) * ((sP : ℍ) * a0 + (K : ℍ) * b0)
      = ((c * (sP - sM) : ℝ) : ℍ) * a0 := by
          simp only [Quaternion.coe_mul, Quaternion.coe_sub, neg_mul, mul_add, sub_mul, mul_sub,
            mul_assoc]; abel
    _ = a0 := by rw [sin_sub_sin_cancel hN hρ₂ hsin2, Quaternion.coe_one, one_mul]

/-- Initial condition at `n = 0` (, line 1362 of `CLO_discTori.tex`):
`torusSolB ... m 0 = circleSolB p M ρ₁ k₁ cPlus cMinus m`. -/
theorem torusSolB_zero_eq {p q : ℝ} {M N ρ₁ ρ₂ : ℕ} {k₁ k₂ : ℤ}
    (hq : q ≠ 0) (hN : 2 < N) (hρ₂ : 0 < ρ₂)
    (hsin2 : Real.sin (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (hcos2 : Real.cos (k₂ * Real.pi / (ρ₂ * N)) ≠ 0)
    (cPlus cMinus : ℍ) (m : ℤ) :
    torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m 0 = circleSolB p M ρ₁ k₁ cPlus cMinus m := by
  rw [torusSolB_def]
  simp only [zpow_zero, Int.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero,
    Quaternion.coeComplex_one, mul_one]
  rw [torusGammaPlus_eq_circleSol, torusGammaMinus_eq_circleSol]
  set c : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set sP : ℝ := Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N))
  set sM : ℝ := Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N))
  set K : ℝ := 2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))
  set a0 := circleSolA M ρ₁ k₁ cPlus cMinus m; set b0 := circleSolB p M ρ₁ k₁ cPlus cMinus m
  have hK : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hq)
    (sin_pi_div_pos hN).ne') hcos2
  have hneg : ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) = -(c : ℍ) := by
    rw [← Quaternion.coe_neg]; congr 1; simp only [c]; ring
  rw [hneg]
  have hmid : (sP : ℍ) * (-(c : ℍ) * ((sM : ℍ) * a0 + (K : ℍ) * b0)) +
      (sM : ℍ) * ((c : ℍ) * ((sP : ℍ) * a0 + (K : ℍ) * b0)) =
      ((-(c * (sP - sM) * K) : ℝ) : ℍ) * b0 := by
    have h1 : ∀ (x y z w : ℝ), (x : ℍ) * ((y : ℍ) * ((z : ℍ) * a0 + (w : ℍ) * b0)) =
        ((x * y * z : ℝ) : ℍ) * a0 + ((x * y * w : ℝ) : ℍ) * b0 := fun x y z w ↦ by
      simp only [Quaternion.coe_mul, mul_add, mul_assoc]
    have hnegc : -(c : ℍ) = ((-c : ℝ) : ℍ) := (Quaternion.coe_neg c).symm
    rw [hnegc, h1 sP (-c) sM K, h1 sM c sP K]
    have ha_sum : ((sP * -c * sM : ℝ) : ℍ) + ((sM * c * sP : ℝ) : ℍ) = 0 := by
      rw [← Quaternion.coe_add, show sP * -c * sM + sM * c * sP = 0 by ring, Quaternion.coe_zero]
    have hb_sum : ((sP * -c * K : ℝ) : ℍ) + ((sM * c * K : ℝ) : ℍ) =
        ((-(c * (sP - sM) * K) : ℝ) : ℍ) := by
      rw [← Quaternion.coe_add]; congr 1; ring
    calc
      (((sP * -c * sM : ℝ) : ℍ) * a0 + ((sP * -c * K : ℝ) : ℍ) * b0) +
          (((sM * c * sP : ℝ) : ℍ) * a0 + ((sM * c * K : ℝ) : ℍ) * b0)
        = (((sP * -c * sM : ℝ) : ℍ) + ((sM * c * sP : ℝ) : ℍ)) * a0 +
            (((sP * -c * K : ℝ) : ℍ) + ((sM * c * K : ℝ) : ℍ)) * b0 := by
              simp only [add_mul]; abel
      _ = ((-(c * (sP - sM) * K) : ℝ) : ℍ) * b0 := by rw [ha_sum, zero_mul, zero_add, hb_sum]
  rw [hmid, sin_sub_sin_cancel hN hρ₂ hsin2, one_mul, ← mul_assoc, ← Quaternion.coe_mul,
    neg_mul_neg, inv_mul_cancel₀ hK, Quaternion.coe_one, one_mul]

/-- Expanded `\tilde{\gamma}^\pm`-form of `torusSolA` (lines 1402–1406 of `CLO_discTori.tex`). -/
theorem torusSolA_eq_tildeGamma (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m n : ℤ) :
    torusSolA p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n =
      ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
          (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / M)) *
            ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) :
          ℍ) *
        (((Complex.exp (Real.pi * Complex.I / N) *
            ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) :
          ℍ) *
        (((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) := by
  rw [torusSolA_def, torusGammaPlus_def, torusGammaMinus_def]
  set c : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set q1 : ℂ := (Complex.exp (-(Real.pi * Complex.I / M)) *
    ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m
  set q2 : ℂ := (Complex.exp (Real.pi * Complex.I / N) *
    ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n
  have hneg : ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) = -(c : ℍ) := by
    rw [← Quaternion.coe_neg]; congr 1; simp only [c]; ring
  rw [hneg, mul_add, mul_sub]
  have h1 : ∀ (z : ℂ) (x : ℍ), (q2 : ℍ) * ((z : ℍ) * (-(c : ℍ) * (q1 : ℍ) * x)) =
      -(c : ℍ) * (q1 : ℍ) * (q2 : ℍ) * ((z : ℍ) * x) := fun z x ↦ by
    simp only [← mul_assoc, neg_mul, mul_neg, ← Quaternion.coeComplex_coe,
      ← Quaternion.coeComplex_mul]; congr 3; ring
  have h2 : ∀ (z : ℂ) (x : ℍ), (q2 : ℍ) * ((z : ℍ) * ((c : ℍ) * (q1 : ℍ) * x)) =
      -(-(c : ℍ) * (q1 : ℍ) * (q2 : ℍ) * ((z : ℍ) * x)) := fun z x ↦ by
    simp only [← mul_assoc, neg_mul, neg_neg, ← Quaternion.coeComplex_coe,
      ← Quaternion.coeComplex_mul]; congr 2; ring
  rw [h1, h2, ← sub_eq_add_neg]

/-- Expanded `\tilde{\gamma}^\pm`-form of `torusSolB` (lines 1407–1411 of `CLO_discTori.tex`). -/
theorem torusSolB_eq_tildeGamma (p q : ℝ) (M N ρ₁ ρ₂ : ℕ) (k₁ k₂ : ℤ)
    (cPlus cMinus : ℍ) (m n : ℤ) :
    torusSolB p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m n =
      (((q * Real.sin (2 * Real.pi / N) * Real.sin (2 * k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / M)) *
            ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m : ℂ) :
          ℍ) *
        (((Complex.exp (-(Real.pi * Complex.I / N)) *
            ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n : ℂ) :
          ℍ) *
        (((Real.sin (((ρ₂ : ℝ) + k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (k₂ * Real.pi * Complex.I * n / (ρ₂ * N)) : ℂ) : ℍ) *
            torusTildeGammaPlus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m -
          ((Real.sin (((ρ₂ : ℝ) - k₂) * Real.pi / (ρ₂ * N)) : ℝ) : ℍ) *
            ((Complex.exp (-(k₂ * Real.pi * Complex.I * n / (ρ₂ * N))) : ℂ) : ℍ) *
            torusTildeGammaMinus p q M N ρ₁ ρ₂ k₁ k₂ cPlus cMinus m) := by
  rw [torusSolB_def, torusGammaPlus_def, torusGammaMinus_def]
  set c : ℝ := (1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ * (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹
  set K : ℝ := 2 * q * Real.sin (Real.pi / N) * Real.cos (k₂ * Real.pi / (ρ₂ * N))
  set q1 : ℂ := (Complex.exp (-(Real.pi * Complex.I / M)) *
    ((Real.cos (Real.pi / M) / Real.cos (k₁ * Real.pi / (ρ₁ * M)) : ℝ) : ℂ)) ^ m
  set q2m : ℂ := (Complex.exp (-(Real.pi * Complex.I / N)) *
    ((Real.cos (Real.pi / N) / Real.cos (k₂ * Real.pi / (ρ₂ * N)) : ℝ) : ℂ)) ^ n
  have hneg : ((-(1 / 2 : ℝ) * (Real.cos (Real.pi / N))⁻¹ *
      (Real.sin (k₂ * Real.pi / (ρ₂ * N)))⁻¹ : ℝ) : ℍ) = -(c : ℍ) := by
    rw [← Quaternion.coe_neg]; congr 1; simp only [c]; ring
  have hpref : K⁻¹ * c =
      (q * Real.sin (2 * Real.pi / N) * Real.sin (2 * k₂ * Real.pi / (ρ₂ * N)))⁻¹ := by
    rw [show 2 * Real.pi / (N : ℝ) = 2 * (Real.pi / N) by ring,
      show 2 * (k₂ : ℝ) * Real.pi / ((ρ₂ : ℝ) * N) = 2 * (k₂ * Real.pi / (ρ₂ * N)) by ring,
      Real.sin_two_mul, Real.sin_two_mul]
    simp only [K, c, mul_inv]; ring
  rw [hneg, mul_add, mul_sub]
  have h1 : ∀ (s : ℝ) (z : ℂ) (x : ℍ),
      ((-(K⁻¹) : ℝ) : ℍ) * (q2m : ℍ) * ((s : ℍ) * (z : ℍ) * (-(c : ℍ) * (q1 : ℍ) * x)) =
        ((K⁻¹ * c : ℝ) : ℍ) * (q1 : ℍ) * (q2m : ℍ) * ((s : ℍ) * (z : ℍ) * x) := fun s z x ↦ by
    simp only [← mul_assoc, Quaternion.coe_neg, neg_mul, mul_neg, neg_neg,
      ← Quaternion.coeComplex_coe, ← Quaternion.coeComplex_mul, Complex.ofReal_mul]
    congr 2; ring
  have h2 : ∀ (s : ℝ) (z : ℂ) (x : ℍ),
      ((-(K⁻¹) : ℝ) : ℍ) * (q2m : ℍ) * ((s : ℍ) * (z : ℍ) * ((c : ℍ) * (q1 : ℍ) * x)) =
        -(((K⁻¹ * c : ℝ) : ℍ) * (q1 : ℍ) * (q2m : ℍ) * ((s : ℍ) * (z : ℍ) * x)) := fun s z x ↦ by
    simp only [← mul_assoc, Quaternion.coe_neg, neg_mul, ← Quaternion.coeComplex_coe,
      ← Quaternion.coeComplex_mul, Complex.ofReal_mul]
    congr 3; ring
  rw [h1, h2, hpref, ← sub_eq_add_neg]

end ExplicitTori

end Papers.arxiv_2401_06570
