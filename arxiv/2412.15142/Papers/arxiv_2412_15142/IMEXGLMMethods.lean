module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigal Gottlieb, Zachary J. Grant, "A review
   of high order strong stability preserving two-derivative explicit, implicit, and IMEX
   methods", arXiv:2412.15142 (arXiv:2412.15142v1), https://arxiv.org/abs/2412.15142. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2412_15142.IMEXDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Optimal IMEX Two-Derivative General Linear Methods (Section 5.2)

Formalization of all concrete second- and third-order optimal IMEX two-derivative general linear
methods from Section 5.2 of `arXiv:2412.15142v1` under standard
Lean axioms.

## Main declarations

1. `glm1s3s2p` (`r = (1 + √2) / 2`): 1-step 3-stage 2nd-order IMEX-GLM.
2. `glm2s3s2pPrinted` and `glm2s3s2pRepaired`: 2-step 3-stage 2nd-order IMEX-GLM, proving that
   the printed form fails the second-order conditions while the repaired form is valid,
   row-consistent, and second-order via minimal-polynomial reduction in `ℚ[t]/(t³ + 3t - 5)`.
3. `glmFamily k`: `(k ≥ 3)`-step 2-stage 2nd-order IMEX-GLM family (`r = (k - 2) / (k - 1)`).
4. `glm3s5s3p` (`r ≈ 1.0804`): 3-step 5-stage 3rd-order IMEX-GLM, valid, row-consistent within
   `10⁻¹⁴`, and third-order within `10⁻¹²`.

## Source correspondence

- `SSP_MDRKreview.tex` (`arXiv:2412.15142v1`, Section 5.2):
  - `glm1s3s2p`, `glm2s3s2pPrinted` / `glm2s3s2pRepaired` (`\eqref{GLM2s2k2p}`),
    `glmFamily` (`\eqref{GLM2sKk2p}`), and `glm3s5s3p`.

## Formalization Notes

- In `\eqref{GLM2s2k2p}`, $u^n$ and $u^{n-1}$ are swapped between stages 1 and 3, and
  $\dot{F}_{\mathrm{im}}(y^{(i)})$ is printed for $\dot{F}_{\mathrm{im}}(y^{(3)})$.
- The 3rd-order method (`glm3s5s3p`) is referred to in the prose as "two-step" while having
  $k = 3$ prior-step columns in $R$ and $\Gamma$, and its matrix display (`SSP_MDRKreview.tex`,
  line 1463) omits the fifth trailing $0$ entry on row 5 of strictly lower-triangular $P$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2412_15142

section IMEXGLMExamples

private lemma foldr_max_abs_ge_mem {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) :
    |x| ≤ xs.foldr (fun y acc ↦ max |y| acc) 0 := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact (ih hx').trans (le_max_right _ _)

private lemma foldr_max_abs_lt_of_forall {xs : List ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x ∈ xs, |x| < ε) :
    xs.foldr (fun y acc ↦ max |y| acc) 0 < ε := by
  induction xs with
  | nil => exact hε
  | cons a xs ih =>
    simp only [List.foldr_cons]
    exact max_lt (h a List.mem_cons_self) (ih fun y hy ↦ h y (List.mem_cons_of_mem a hy))

/-! #### 1-Step 3-Stage 2nd-Order GLM -/

/-- One-step 3-stage 2nd-order IMEX-GLM with `r = (1 + √2) / 2`. -/
noncomputable def glm1s3s2p : IMEXGLMMethod 1 3 where
  r := (1 + Real.sqrt 2) / 2
  R := !![1; 0; 0]
  P := !![0, 0, 0; 0, 0, 0; (6 - Real.sqrt 2) / 8, 0, 0]
  W := !![0, 0, 0; 1, 0, 0; 0, (2 + Real.sqrt 2) / 8, 0]
  PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  d := ![1 / (2 + Real.sqrt 2), 0, 1 / Real.sqrt 2]
  ddot := ![-1 / (2 + Real.sqrt 2), 0, 0]
  Gamma := ![0]
  Q := ![0, 0, 1 - Real.sqrt 2 / 4]
  V := ![0, 0, (2 + Real.sqrt 2) / (4 * (1 + Real.sqrt 2))]

private lemma sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  · have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma glm1s3s2p_V2_eq :
    (2 + Real.sqrt 2) / (4 * (1 + Real.sqrt 2)) = Real.sqrt 2 / 4 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (1 + Real.sqrt 2) ≠ 0 := by linarith [sqrt_two_bounds.1]
  field_simp; nlinarith

/-- `glm1s3s2p` satisfies all IMEX-GLM sign conditions (`isValidCoeffs`). -/
theorem glm1s3s2p_isValidCoeffs : glm1s3s2p.isValidCoeffs := by
  obtain ⟨hs_gt, hs_lt⟩ := sqrt_two_bounds
  rw [IMEXGLMMethod.isValidCoeffs_iff]
  refine ⟨by dsimp [glm1s3s2p]; linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l; fin_cases i <;> fin_cases l <;> norm_num [glm1s3s2p]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [glm1s3s2p]; linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp [glm1s3s2p]; linarith
  · intro i; fin_cases i
    · change 0 ≤ 1 / (2 + Real.sqrt 2); positivity
    · exact le_rfl
    · simp [glm1s3s2p]
  · intro i; fin_cases i
    · change -1 / (2 + Real.sqrt 2) ≤ 0
      rw [neg_div, neg_nonpos]
      exact div_nonneg zero_le_one (by linarith)
    · exact le_rfl
    · exact le_rfl
  · intro l; fin_cases l; norm_num [glm1s3s2p]
  · intro j; fin_cases j <;> simp [glm1s3s2p]; linarith
  · intro j; fin_cases j
    · exact le_rfl
    · exact le_rfl
    · change 0 ≤ (2 + Real.sqrt 2) / (4 * (1 + Real.sqrt 2))
      exact div_nonneg (by linarith) (by linarith)

/-- `glm1s3s2p` satisfies preconsistency row-sum conditions (`hasConsistentRows`). -/
theorem glm1s3s2p_hasConsistentRows : glm1s3s2p.hasConsistentRows := by
  rw [IMEXGLMMethod.hasConsistentRows_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simp [glm1s3s2p, Fin.sum_univ_three]
    · simp [glm1s3s2p, Fin.sum_univ_three]
    · simp [glm1s3s2p, Fin.sum_univ_three]; ring
  · simp only [glm1s3s2p, Fin.sum_univ_one, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, zero_add, add_zero]
    rw [glm1s3s2p_V2_eq]; ring

/-- `glm1s3s2p` satisfies all coupled second-order IMEX-GLM conditions (`IsOrderTwo`). -/
theorem glm1s3s2p_isOrderTwo : glm1s3s2p.IsOrderTwo := by
  let s2 : ℝ := Real.sqrt 2
  have hs2 : s2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt : 1 < s2 := sqrt_two_bounds.1
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 0; 1, (2 + s2) / 8, 1]
  have hK : (1 - glm1s3s2p.P - glm1s3s2p.W)⁻¹ = K := by
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, s2, glm1s3s2p, Matrix.mul_apply, Fin.sum_univ_three]
    ring
  have hr_inv : 1 / glm1s3s2p.r = 2 * (s2 - 1) := by
    change 1 / ((1 + s2) / 2) = 2 * (s2 - 1)
    field_simp [show 1 + s2 ≠ 0 by linarith]
    nlinarith
  have hd_eq : glm1s3s2p.d = ![1 - s2 / 2, 0, s2 / 2] := by
    ext i; fin_cases i
    · change 1 / (2 + s2) = 1 - s2 / 2
      field_simp [show 2 + s2 ≠ 0 by linarith]; nlinarith
    · rfl
    · change 1 / s2 = s2 / 2
      field_simp [show s2 ≠ 0 by linarith]; nlinarith
  have hddot_eq : glm1s3s2p.ddot = ![-1 + s2 / 2, 0, 0] := by
    ext i; fin_cases i
    · change -1 / (2 + s2) = -1 + s2 / 2
      field_simp [show 2 + s2 ≠ 0 by linarith]; nlinarith
    · rfl
    · rfl
  have hV_eq : glm1s3s2p.V = ![0, 0, s2 / 4] := by
    ext i; fin_cases i
    · rfl
    · rfl
    · exact glm1s3s2p_V2_eq
  have hQV : glm1s3s2p.Q + glm1s3s2p.V = ![0, 0, 1] := by
    rw [hV_eq]
    ext i; fin_cases i <;> simp [glm1s3s2p, s2]
  have hTmat : glm1s3s2p.Tmat = !![1; 1; 1] := by
    rw [IMEXGLMMethod.Tmat_def, hK]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp [K, glm1s3s2p, Matrix.mul_apply, Fin.sum_univ_three]
  have hAhat : glm1s3s2p.Ahat = !![0, 0, 0; 2 * (s2 - 1), 0, 0; s2 / 4, s2 / 4, 0] := by
    rw [IMEXGLMMethod.Ahat_def, hK, hr_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, s2, glm1s3s2p] <;> nlinarith
  have hA : glm1s3s2p.A = !![1 - s2 / 2, 0, 0; 1 - s2 / 2, 0, 0; 1 - s2 / 2, 0, s2 / 2] := by
    rw [IMEXGLMMethod.A_def, hK, hd_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply, Matrix.diagonal_apply]
  have htheta : glm1s3s2p.theta = ![1] := by
    rw [IMEXGLMMethod.theta_def, ← IMEXGLMMethod.Tmat_def, hQV, hTmat]
    ext l; fin_cases l; simp [glm1s3s2p]
  have hbhat : glm1s3s2p.bhat = ![s2 / 4, s2 / 4, 1 - s2 / 2] := by
    have hbhat_eq : glm1s3s2p.bhat = (glm1s3s2p.Q + glm1s3s2p.V) ᵥ* glm1s3s2p.Ahat +
        (1 / glm1s3s2p.r) • glm1s3s2p.V := by
      rw [IMEXGLMMethod.bhat_def, IMEXGLMMethod.Ahat_def, smul_add, Matrix.vecMul_smul]
    rw [hbhat_eq, hQV, hAhat, hr_inv, hV_eq]
    ext j; fin_cases j
    · simp
    · simp
    · simp; nlinarith
  have hb_vec : glm1s3s2p.b = ![1 - s2 / 2, 0, s2 / 2] := by
    rw [IMEXGLMMethod.b_def, ← IMEXGLMMethod.A_def, hQV, hA]
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hbdot : glm1s3s2p.bdot = ![-1 + s2 / 2, 0, 0] := by
    rw [IMEXGLMMethod.bdot_def, hK, hQV, hddot_eq]
    ext j; fin_cases j <;>
      simp [K, Matrix.vecMul, dotProduct, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_three]
  rw [IMEXGLMMethod.isOrderTwo_iff, IMEXGLMMethod.isOrderOne_iff]
  dsimp only
  rw [htheta, hbhat, hb_vec, hbdot, hTmat, hAhat, hA]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.sum_univ_three,
    IMEXGLMMethod.ellVec_apply, Fin.isValue, Fin.val_zero, Nat.cast_zero, Nat.cast_one,
    Pi.add_apply, Pi.pow_apply, Pi.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.of_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! #### 2-Step 3-Stage 2nd-Order GLM -/

/-- Real cube root `x ^ (1 / 3 : ℝ)` (used for positive radicands in `glm2s3s2pRepaired`). -/
noncomputable def cbrt (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

private lemma cbrt_cube {x : ℝ} (hx : 0 ≤ x) : (cbrt x) ^ 3 = x := by
  dsimp [cbrt]
  rw [← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
  norm_num

private lemma cbrt_eq_of_cube_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ^ 3 = x) :
    cbrt x = y := by
  have h1 : (cbrt x) ^ 3 = y ^ 3 := by rw [cbrt_cube hx, h]
  exact (pow_left_inj₀ (Real.rpow_nonneg hx _) hy (by norm_num : (3 : ℕ) ≠ 0)).mp h1

private noncomputable def glm2_u : ℝ := cbrt ((Real.sqrt 29 + 5) / 2)
private noncomputable def glm2_v : ℝ := cbrt ((Real.sqrt 29 - 5) / 2)
private noncomputable def glm2_t : ℝ := glm2_u - glm2_v

private lemma sqrt_29_bounds : (5 : ℝ) < Real.sqrt 29 ∧ Real.sqrt 29 < 6 := by
  refine ⟨?_, ?_⟩
  · have h5 : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h5]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · have h6 : (6 : ℝ) = Real.sqrt 36 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma glm2_uv_pos : 0 < glm2_u ∧ 0 < glm2_v := by
  have h5 := sqrt_29_bounds.1
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_pos_of_pos (by linarith) _⟩

private lemma glm2_u_cube : glm2_u ^ 3 = (Real.sqrt 29 + 5) / 2 :=
  cbrt_cube (by linarith [sqrt_29_bounds.1])

private lemma glm2_v_cube : glm2_v ^ 3 = (Real.sqrt 29 - 5) / 2 :=
  cbrt_cube (by linarith [sqrt_29_bounds.1])

private lemma glm2_uv_eq_one : glm2_u * glm2_v = 1 := by
  have hs : Real.sqrt 29 ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have h5 := sqrt_29_bounds.1
  dsimp [glm2_u, glm2_v, cbrt]
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  have hprod : ((Real.sqrt 29 + 5) / 2) * ((Real.sqrt 29 - 5) / 2) = 1 := by nlinarith
  rw [hprod]
  exact cbrt_eq_of_cube_eq zero_le_one zero_le_one (by norm_num)

private lemma glm2_t_poly : glm2_t ^ 3 + 3 * glm2_t - 5 = 0 := by
  have hu := glm2_u_cube
  have hv := glm2_v_cube
  have huv := glm2_uv_eq_one
  dsimp [glm2_t]
  nlinarith [sq (glm2_u - glm2_v), mul_assoc glm2_u glm2_v (glm2_u - glm2_v)]

private lemma glm2_t_bounds : (1.15 : ℝ) < glm2_t ∧ glm2_t < 1.16 := by
  have hpoly := glm2_t_poly
  have hf : ∀ a b : ℝ, a < b → a ^ 3 + 3 * a - 5 < b ^ 3 + 3 * b - 5 := fun a b hab ↦ by
    have hdiff : (b ^ 3 + 3 * b - 5) - (a ^ 3 + 3 * a - 5) =
        (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2 + 3) := by ring
    have hpos : 0 < (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2 + 3) := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
    · have : (1.15 : ℝ) ^ 3 + 3 * 1.15 - 5 = 0 := by rw [← h]; exact hpoly
      norm_num at this
    · linarith [hf glm2_t 1.15 h, show (1.15 : ℝ) ^ 3 + 3 * 1.15 - 5 < 0 by norm_num]
  · by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with h | h
    · have : (1.16 : ℝ) ^ 3 + 3 * 1.16 - 5 = 0 := by rw [h]; exact hpoly
      norm_num at this
    · linarith [hf 1.16 glm2_t h, show (0 : ℝ) < (1.16 : ℝ) ^ 3 + 3 * 1.16 - 5 by norm_num]

private lemma cbrt_four_eq : cbrt 4 = cbrt 2 ^ 2 :=
  cbrt_eq_of_cube_eq (by norm_num) (by positivity)
    (by
      rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by ring, pow_mul, cbrt_cube (by norm_num)]
      norm_num)

private lemma cbrt_two_mul_u {r : ℝ} (hr : 0 ≤ r) (h : 2 * glm2_u ^ 3 = r) :
    cbrt r = cbrt 2 * glm2_u :=
  cbrt_eq_of_cube_eq hr (mul_nonneg (Real.rpow_nonneg (by norm_num) _) glm2_uv_pos.1.le)
    (by rw [mul_pow, cbrt_cube (by norm_num), h])

private lemma cbrt_two_mul_v {r : ℝ} (hr : 0 ≤ r) (h : 2 * glm2_v ^ 3 = r) :
    cbrt r = cbrt 2 * glm2_v :=
  cbrt_eq_of_cube_eq hr (mul_nonneg (Real.rpow_nonneg (by norm_num) _) glm2_uv_pos.2.le)
    (by rw [mul_pow, cbrt_cube (by norm_num), h])

private lemma cbrt_scaled_u {a r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : 2 * a ^ 3 * glm2_u ^ 3 = r) :
    cbrt r = cbrt 2 * a * glm2_u :=
  cbrt_eq_of_cube_eq hr
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ha) glm2_uv_pos.1.le)
    (by rw [mul_pow, mul_pow, cbrt_cube (by norm_num), h])

private lemma cbrt_scaled_v {a r : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (h : 2 * a ^ 3 * glm2_v ^ 3 = r) :
    cbrt r = cbrt 2 * a * glm2_v :=
  cbrt_eq_of_cube_eq hr
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ha) glm2_uv_pos.2.le)
    (by rw [mul_pow, mul_pow, cbrt_cube (by norm_num), h])

private lemma glm2_t_pow4_id :
    glm2_u ^ 4 + glm2_v ^ 4 = glm2_t * (5 - 3 * glm2_t) + 4 * glm2_t ^ 2 + 2 := by
  have huv := glm2_uv_eq_one
  have hp := glm2_t_poly
  have h1 : glm2_u ^ 4 + glm2_v ^ 4 = (glm2_u - glm2_v) ^ 4 + 4 * (glm2_u - glm2_v) ^ 2 + 2 := by
    nlinarith [sq (glm2_u ^ 2 + glm2_v ^ 2), sq (glm2_u - glm2_v),
      mul_assoc glm2_u glm2_v (glm2_u ^ 2 + glm2_v ^ 2)]
  have h2 : glm2_t ^ 4 = glm2_t * (5 - 3 * glm2_t) := by
    have ht3 : glm2_t ^ 3 = 5 - 3 * glm2_t := by linarith
    calc glm2_t ^ 4 = glm2_t * glm2_t ^ 3 := by ring
      _ = glm2_t * (5 - 3 * glm2_t) := by rw [ht3]
  change glm2_u ^ 4 + glm2_v ^ 4 = glm2_t ^ 4 + 4 * glm2_t ^ 2 + 2 at h1
  linarith

private lemma glm2_sqrt29_ctx :
    Real.sqrt 29 ^ 2 = 29 ∧ 5 < Real.sqrt 29 ∧ Real.sqrt 29 < 6 ∧
      glm2_u ^ 3 = (Real.sqrt 29 + 5) / 2 ∧ glm2_v ^ 3 = (Real.sqrt 29 - 5) / 2 ∧
      glm2_u * glm2_v = 1 :=
  ⟨Real.sq_sqrt (by norm_num), sqrt_29_bounds.1, sqrt_29_bounds.2,
    glm2_u_cube, glm2_v_cube, glm2_uv_eq_one⟩

private lemma glm2_u3v_add_v3u :
    glm2_u ^ 3 * glm2_v + glm2_v ^ 3 * glm2_u = glm2_t ^ 2 + 2 := by
  have huv := glm2_uv_eq_one
  have hsq : glm2_u ^ 2 + glm2_v ^ 2 = glm2_t ^ 2 + 2 := by
    dsimp [glm2_t]; nlinarith
  calc glm2_u ^ 3 * glm2_v + glm2_v ^ 3 * glm2_u
      = (glm2_u * glm2_v) * (glm2_u ^ 2 + glm2_v ^ 2) := by ring
    _ = 1 * (glm2_t ^ 2 + 2) := by rw [huv, hsq]
    _ = glm2_t ^ 2 + 2 := one_mul _

private lemma glm2_w32_eq :
    (cbrt (27 + 5 * Real.sqrt 29) - cbrt 2) / (2 * cbrt (5 + Real.sqrt 29)) = glm2_t / 2 := by
  obtain ⟨hs, h5, _, hu, _, huv⟩ := glm2_sqrt29_ctx
  have hc2 : cbrt 2 ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hu_ne : glm2_u ≠ 0 := glm2_uv_pos.1.ne'
  have h1 : cbrt (27 + 5 * Real.sqrt 29) = cbrt 2 * glm2_u ^ 2 := by
    refine cbrt_eq_of_cube_eq (by linarith)
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (sq_nonneg _)) ?_
    rw [mul_pow, cbrt_cube (by norm_num), ← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by ring, pow_mul, hu]
    nlinarith
  have h2 : cbrt (5 + Real.sqrt 29) = cbrt 2 * glm2_u :=
    cbrt_two_mul_u (by linarith) (by linarith)
  rw [h1, h2]
  have hv_eq : glm2_v = 1 / glm2_u := by field_simp; linarith
  dsimp [glm2_t]; rw [hv_eq]; field_simp

private lemma glm2_r31_eq :
    1 + (1 / 2 : ℝ) * cbrt ((1 / 2 : ℝ) * (-5 + Real.sqrt 29)) -
      1 / (cbrt 4 * cbrt (-5 + Real.sqrt 29)) = 1 - glm2_t / 2 := by
  obtain ⟨_, h5, _, _, hv, huv⟩ := glm2_sqrt29_ctx
  have hv_pos : 0 < glm2_v := glm2_uv_pos.2
  have h1 : cbrt ((1 / 2 : ℝ) * (-5 + Real.sqrt 29)) = glm2_v := by
    dsimp [glm2_v]; congr 1; ring
  have h2 : cbrt (-5 + Real.sqrt 29) = cbrt 2 * glm2_v :=
    cbrt_two_mul_v (by linarith) (by linarith)
  rw [h1, h2, cbrt_four_eq]
  have hden : cbrt 2 ^ 2 * (cbrt 2 * glm2_v) = 2 * glm2_v := by
    calc cbrt 2 ^ 2 * (cbrt 2 * glm2_v) = cbrt 2 ^ 3 * glm2_v := by ring
      _ = 2 * glm2_v := by rw [cbrt_cube (by norm_num)]
  rw [hden]
  have hu_eq : glm2_u = 1 / glm2_v := by field_simp [hv_pos.ne']; linarith
  dsimp [glm2_t]; rw [hu_eq]; field_simp [hv_pos.ne']; ring

private lemma glm2_d33_eq :
    10 / 6 + (cbrt 4 / 6) * (cbrt (9 * Real.sqrt 29 + 43) - cbrt (9 * Real.sqrt 29 - 43)) =
      (7 - glm2_t + glm2_t ^ 2) / 3 := by
  obtain ⟨hs, h5, h6, hu, hv, _⟩ := glm2_sqrt29_ctx
  have h1 := cbrt_scaled_v (by linarith) (by linarith) (a := (7 + Real.sqrt 29) / 2)
    (r := 9 * Real.sqrt 29 + 43) (by rw [hv]; nlinarith [sq (Real.sqrt 29)])
  have h2 := cbrt_scaled_u (by nlinarith) (by linarith) (a := (7 - Real.sqrt 29) / 2)
    (r := 9 * Real.sqrt 29 - 43) (by rw [hu]; nlinarith [sq (Real.sqrt 29)])
  rw [h1, h2, cbrt_four_eq]
  rw [show 10 / 6 + (cbrt 2 ^ 2 / 6) * (cbrt 2 * ((7 + Real.sqrt 29) / 2) * glm2_v -
      cbrt 2 * ((7 - Real.sqrt 29) / 2) * glm2_u) =
      10 / 6 + (cbrt 2 ^ 3 / 6) * (((7 + Real.sqrt 29) / 2) * glm2_v -
        ((7 - Real.sqrt 29) / 2) * glm2_u) by ring,
    cbrt_cube (by norm_num), show Real.sqrt 29 = glm2_u ^ 3 + glm2_v ^ 3 by linarith]
  have hlin : ((7 + (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_v -
      ((7 - (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_u =
      (glm2_u ^ 4 + glm2_v ^ 4 +
        (glm2_u ^ 3 * glm2_v + glm2_v ^ 3 * glm2_u) - 7 * glm2_t) / 2 := by
    dsimp [glm2_t]; ring
  rw [hlin, glm2_t_pow4_id, glm2_u3v_add_v3u]
  ring

private lemma glm2_q3_eq :
    20 / 9 - (cbrt 4 / 9) * (cbrt (727 - 135 * Real.sqrt 29) + cbrt (727 + 135 * Real.sqrt 29)) =
      (16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 := by
  obtain ⟨hs, h5, h6, hu, hv, _⟩ := glm2_sqrt29_ctx
  have h1 := cbrt_scaled_v (by nlinarith) (by linarith) (a := (Real.sqrt 29 - 5) / 2)
    (r := 727 - 135 * Real.sqrt 29) (by rw [hv]; nlinarith [sq (Real.sqrt 29)])
  have h2 := cbrt_scaled_u (by linarith) (by linarith) (a := (5 + Real.sqrt 29) / 2)
    (r := 727 + 135 * Real.sqrt 29) (by rw [hu]; nlinarith [sq (Real.sqrt 29)])
  rw [h1, h2, cbrt_four_eq]
  rw [show 20 / 9 - (cbrt 2 ^ 2 / 9) * (cbrt 2 * ((Real.sqrt 29 - 5) / 2) * glm2_v +
      cbrt 2 * ((5 + Real.sqrt 29) / 2) * glm2_u) =
      20 / 9 - (cbrt 2 ^ 3 / 9) * (((Real.sqrt 29 - 5) / 2) * glm2_v +
        ((5 + Real.sqrt 29) / 2) * glm2_u) by ring,
    cbrt_cube (by norm_num)]
  have hpows : ((Real.sqrt 29 - 5) / 2) * glm2_v + ((5 + Real.sqrt 29) / 2) * glm2_u =
      glm2_u ^ 4 + glm2_v ^ 4 := by
    rw [show (Real.sqrt 29 - 5) / 2 = glm2_v ^ 3 from hv.symm,
      show (5 + Real.sqrt 29) / 2 = glm2_u ^ 3 by linarith]
    ring
  rw [hpows, glm2_t_pow4_id]
  ring

private lemma glm2_v2_eq :
    (1 / 9 : ℝ) * (7 - cbrt 4 * cbrt (81 * Real.sqrt 29 + 137) +
      cbrt 4 * cbrt (81 * Real.sqrt 29 - 137)) =
      (11 - 8 * glm2_t + 2 * glm2_t ^ 2) / 9 := by
  obtain ⟨hs, h5, h6, hu, hv, _⟩ := glm2_sqrt29_ctx
  have h1 := cbrt_scaled_u (by linarith) (by linarith) (a := (13 - Real.sqrt 29) / 2)
    (r := 81 * Real.sqrt 29 + 137) (by rw [hu]; nlinarith [sq (Real.sqrt 29)])
  have h2 := cbrt_scaled_v (by nlinarith) (by linarith) (a := (13 + Real.sqrt 29) / 2)
    (r := 81 * Real.sqrt 29 - 137) (by rw [hv]; nlinarith [sq (Real.sqrt 29)])
  rw [h1, h2, cbrt_four_eq]
  rw [show (1 / 9 : ℝ) * (7 - cbrt 2 ^ 2 * (cbrt 2 * ((13 - Real.sqrt 29) / 2) * glm2_u) +
      cbrt 2 ^ 2 * (cbrt 2 * ((13 + Real.sqrt 29) / 2) * glm2_v)) =
      (1 / 9 : ℝ) * (7 - cbrt 2 ^ 3 * (((13 - Real.sqrt 29) / 2) * glm2_u) +
        cbrt 2 ^ 3 * (((13 + Real.sqrt 29) / 2) * glm2_v)) by ring,
    cbrt_cube (by norm_num), show Real.sqrt 29 = glm2_u ^ 3 + glm2_v ^ 3 by linarith]
  have hlin : -(((13 - (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_u) +
      ((13 + (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_v =
      (glm2_u ^ 4 + glm2_v ^ 4 +
        (glm2_u ^ 3 * glm2_v + glm2_v ^ 3 * glm2_u) - 13 * glm2_t) / 2 := by
    dsimp [glm2_t]; ring
  rw [show 7 - 2 * (((13 - (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_u) +
      2 * (((13 + (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_v) =
      7 + 2 * (-(((13 - (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_u) +
        ((13 + (glm2_u ^ 3 + glm2_v ^ 3)) / 2) * glm2_v) by ring,
    hlin, glm2_t_pow4_id, glm2_u3v_add_v3u]
  ring

private lemma glm2_v3_eq :
    cbrt 4 * (cbrt (5 + Real.sqrt 29) - cbrt (Real.sqrt 29 - 5)) - 2 = 2 * glm2_t - 2 := by
  obtain ⟨_, h5, _, hu, hv, _⟩ := glm2_sqrt29_ctx
  have h1 : cbrt (5 + Real.sqrt 29) = cbrt 2 * glm2_u :=
    cbrt_two_mul_u (by linarith) (by linarith)
  have h2 : cbrt (Real.sqrt 29 - 5) = cbrt 2 * glm2_v :=
    cbrt_two_mul_v (by linarith) (by linarith)
  rw [h1, h2, cbrt_four_eq]
  calc cbrt 2 ^ 2 * (cbrt 2 * glm2_u - cbrt 2 * glm2_v) - 2
      = cbrt 2 ^ 3 * (glm2_u - glm2_v) - 2 := by ring
    _ = 2 * glm2_t - 2 := by rw [cbrt_cube (by norm_num)]; rfl

private lemma glm2_r_eq :
    (1 / 3 : ℝ) * (cbrt ((1 / 2 : ℝ) * (61 + 9 * Real.sqrt 29)) +
      cbrt ((1 / 2 : ℝ) * (61 - 9 * Real.sqrt 29)) - 1) =
      (1 + 2 * glm2_t + glm2_t ^ 2) / 3 := by
  obtain ⟨hs, h5, h6, hu, hv, huv⟩ := glm2_sqrt29_ctx
  have h1 : cbrt ((1 / 2 : ℝ) * (61 + 9 * Real.sqrt 29)) = ((Real.sqrt 29 - 1) / 2) * glm2_u :=
    cbrt_eq_of_cube_eq (by linarith) (mul_nonneg (by linarith) glm2_uv_pos.1.le)
      (by rw [mul_pow, hu]; nlinarith [sq (Real.sqrt 29)])
  have h2 : cbrt ((1 / 2 : ℝ) * (61 - 9 * Real.sqrt 29)) = ((Real.sqrt 29 + 1) / 2) * glm2_v :=
    cbrt_eq_of_cube_eq (by nlinarith) (mul_nonneg (by linarith) glm2_uv_pos.2.le)
      (by rw [mul_pow, hv]; nlinarith [sq (Real.sqrt 29)])
  rw [h1, h2, show Real.sqrt 29 = glm2_u ^ 3 + glm2_v ^ 3 by linarith]
  have hid : ((glm2_u ^ 3 + glm2_v ^ 3 - 1) / 2) * glm2_u +
      ((glm2_u ^ 3 + glm2_v ^ 3 + 1) / 2) * glm2_v =
      (glm2_u ^ 4 + glm2_v ^ 4 + (glm2_u ^ 3 * glm2_v + glm2_v ^ 3 * glm2_u) - glm2_t) / 2 := by
    dsimp [glm2_t]; ring
  rw [hid, glm2_t_pow4_id, glm2_u3v_add_v3u]
  ring

private lemma glm2_ddot33_eq :
    -2 / ((cbrt 4 * (cbrt (5 + Real.sqrt 29) - cbrt (Real.sqrt 29 - 5)) - 2) +
      (20 / 9 - (cbrt 4 / 9) * (cbrt (727 - 135 * Real.sqrt 29) +
        cbrt (727 + 135 * Real.sqrt 29)))) = (-8 - glm2_t - 2 * glm2_t ^ 2) / 3 := by
  have hb := glm2_t_bounds
  have hp := glm2_t_poly
  have hden_pos : 0 < 2 * glm2_t - 2 + (16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 := by nlinarith
  rw [glm2_v3_eq, glm2_q3_eq, div_eq_div_iff hden_pos.ne' (by norm_num)]
  nlinarith [sq glm2_t, sq (glm2_t ^ 2)]

/-- Printed 2-step 3-stage 2nd-order IMEX-GLM keeping the printed stage-1 / stage-3
prior-step indices (`y^{(1)} = u^{n-1}`, `y^{(3)} = r₃₁ u^n + ...`). -/
noncomputable def glm2s3s2pPrinted : IMEXGLMMethod 2 3 :=
  let w32 := (cbrt (27 + 5 * Real.sqrt 29) - cbrt 2) / (2 * cbrt (5 + Real.sqrt 29))
  let r31 := 1 + (1 / 2 : ℝ) * cbrt ((1 / 2 : ℝ) * (-5 + Real.sqrt 29)) -
    1 / (cbrt 4 * cbrt (-5 + Real.sqrt 29))
  let d33 := 10 / 6 + (cbrt 4 / 6) * (cbrt (9 * Real.sqrt 29 + 43) - cbrt (9 * Real.sqrt 29 - 43))
  let q3 :=
    20 / 9 - (cbrt 4 / 9) * (cbrt (727 - 135 * Real.sqrt 29) + cbrt (727 + 135 * Real.sqrt 29))
  let v2 := (1 / 9 : ℝ) * (7 - cbrt 4 * cbrt (81 * Real.sqrt 29 + 137) +
    cbrt 4 * cbrt (81 * Real.sqrt 29 - 137))
  let v3 := cbrt 4 * (cbrt (5 + Real.sqrt 29) - cbrt (Real.sqrt 29 - 5)) - 2
  { r := (1 / 3 : ℝ) * (cbrt ((1 / 2 : ℝ) * (61 + 9 * Real.sqrt 29)) +
      cbrt ((1 / 2 : ℝ) * (61 - 9 * Real.sqrt 29)) - 1)
    R := !![1, 0; 0, 0; 0, r31]
    P := 0
    W := !![0, 0, 0; 1, 0, 0; 0, w32, 0]
    PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    d := ![0, 0, d33]
    ddot := ![0, 0, -2 / (v3 + q3)]
    Gamma := 0
    Q := ![0, 0, q3]
    V := ![0, v2, v3] }

/-- Repaired 2-step 3-stage 2nd-order IMEX-GLM restoring `y^{(1)} = u^n`
(`R 0 = [0, 1]`) and `y^{(3)} = r₃₁ u^{n-1} + ...` (`R 2 = [r₃₁, 0]`). -/
noncomputable def glm2s3s2pRepaired : IMEXGLMMethod 2 3 where
  r := glm2s3s2pPrinted.r
  R := !![0, 1; 0, 0;
    1 + (1 / 2 : ℝ) * cbrt ((1 / 2 : ℝ) * (-5 + Real.sqrt 29)) -
      1 / (cbrt 4 * cbrt (-5 + Real.sqrt 29)), 0]
  P := 0
  W := glm2s3s2pPrinted.W
  PW_strictLower := glm2s3s2pPrinted.PW_strictLower
  d := glm2s3s2pPrinted.d
  ddot := glm2s3s2pPrinted.ddot
  Gamma := 0
  Q := glm2s3s2pPrinted.Q
  V := glm2s3s2pPrinted.V

private lemma glm2_R20_eq : glm2s3s2pRepaired.R 2 0 = 1 - glm2_t / 2 :=
  glm2_r31_eq

private lemma glm2_W_eq : glm2s3s2pRepaired.W = !![0, 0, 0; 1, 0, 0; 0, glm2_t / 2, 0] := by
  have hw := glm2_w32_eq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [glm2s3s2pRepaired, glm2s3s2pPrinted, Matrix.of_apply, Matrix.cons_val', hw]

private lemma glm2_R_eq : glm2s3s2pRepaired.R = !![0, 1; 0, 0; 1 - glm2_t / 2, 0] := by
  have hr := glm2_r31_eq
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp only [glm2s3s2pRepaired, Matrix.of_apply, Matrix.cons_val', hr]

private lemma glm2_d_eq : glm2s3s2pRepaired.d = ![0, 0, (7 - glm2_t + glm2_t ^ 2) / 3] := by
  have hd := glm2_d33_eq
  ext i; fin_cases i <;> simp only [glm2s3s2pRepaired, glm2s3s2pPrinted, hd]

private lemma glm2_ddot_eq :
    glm2s3s2pRepaired.ddot = ![0, 0, (-8 - glm2_t - 2 * glm2_t ^ 2) / 3] := by
  have hdd := glm2_ddot33_eq
  ext i; fin_cases i <;> simp only [glm2s3s2pRepaired, glm2s3s2pPrinted, hdd]

private lemma glm2_Q_eq :
    glm2s3s2pRepaired.Q = ![0, 0, (16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9] := by
  have hq := glm2_q3_eq
  ext i; fin_cases i <;> simp only [glm2s3s2pRepaired, glm2s3s2pPrinted, hq]

private lemma glm2_V_eq :
    glm2s3s2pRepaired.V = ![0, (11 - 8 * glm2_t + 2 * glm2_t ^ 2) / 9, 2 * glm2_t - 2] := by
  have hv2 := glm2_v2_eq
  have hv3 := glm2_v3_eq
  ext i; fin_cases i <;> simp only [glm2s3s2pRepaired, glm2s3s2pPrinted, hv2, hv3]

private lemma glm2_inv_eq :
    (1 - glm2s3s2pRepaired.P - glm2s3s2pRepaired.W)⁻¹ =
      !![1, 0, 0; 1, 1, 0; glm2_t / 2, glm2_t / 2, 1] := by
  refine Matrix.inv_eq_left_inv ?_
  have hP : glm2s3s2pRepaired.P = 0 := rfl
  rw [hP, glm2_W_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma glm2_printed_inv_eq :
    (1 - glm2s3s2pPrinted.P - glm2s3s2pPrinted.W)⁻¹ =
      !![1, 0, 0; 1, 1, 0; glm2_t / 2, glm2_t / 2, 1] := by
  change (1 - glm2s3s2pRepaired.P - glm2s3s2pRepaired.W)⁻¹ = _
  exact glm2_inv_eq

/-- Erratum witness: `glm2s3s2pPrinted` fails the coupled order-2 GLM conditions by `> 1/2`. -/
theorem glm2s3s2pPrinted_orderTwoMaxResidual_gt :
    (1 / 2 : ℝ) < glm2s3s2pPrinted.glmOrderTwoMaxResidual := by
  rw [IMEXGLMMethod.glmOrderTwoMaxResidual_def]
  have hmem : glm2s3s2pPrinted.theta ⬝ᵥ IMEXGLMMethod.ellVec 2 + glm2s3s2pPrinted.b ⬝ᵥ 1 - 1 ∈
      glm2s3s2pPrinted.glmOrderTwoResiduals := by
    rw [IMEXGLMMethod.glmOrderTwoResiduals_def]; simp
  refine lt_of_lt_of_le ?_ (foldr_max_abs_ge_mem hmem)
  have hQ : glm2s3s2pPrinted.Q = ![0, 0, (16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9] := glm2_Q_eq
  have hV : glm2s3s2pPrinted.V =
      ![0, (11 - 8 * glm2_t + 2 * glm2_t ^ 2) / 9, 2 * glm2_t - 2] := glm2_V_eq
  have hd : glm2s3s2pPrinted.d = ![0, 0, (7 - glm2_t + glm2_t ^ 2) / 3] := glm2_d_eq
  have hR : glm2s3s2pPrinted.R = !![1, 0; 0, 0; 0, 1 - glm2_t / 2] := by
    have hr := glm2_r31_eq
    ext i l; fin_cases i <;> fin_cases l <;>
      simp only [glm2s3s2pPrinted, Matrix.of_apply, Matrix.cons_val', hr]
  have hGamma : glm2s3s2pPrinted.Gamma = 0 := rfl
  have htheta0 : glm2s3s2pPrinted.theta 0 =
      ((16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 + (2 * glm2_t - 2)) * (glm2_t / 2) +
        (11 - 8 * glm2_t + 2 * glm2_t ^ 2) / 9 := by
    rw [IMEXGLMMethod.theta_def, hGamma, hQ, hV, glm2_printed_inv_eq, hR]
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Matrix.vecMul, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_three]
    simp; ring
  have hb_sum : glm2s3s2pPrinted.b ⬝ᵥ 1 =
      ((16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 + (2 * glm2_t - 2)) *
        ((7 - glm2_t + glm2_t ^ 2) / 3) := by
    rw [IMEXGLMMethod.b_def, hQ, hV, glm2_printed_inv_eq, hd]
    simp only [dotProduct, Matrix.vecMul, Fin.sum_univ_three, Pi.add_apply, Pi.one_apply, mul_one,
      Matrix.mul_apply, Matrix.diagonal_apply]
    simp
  have h_ell_sum : glm2s3s2pPrinted.theta ⬝ᵥ IMEXGLMMethod.ellVec 2 =
      -(glm2s3s2pPrinted.theta 0) := by
    simp only [dotProduct, Fin.sum_univ_two, IMEXGLMMethod.ellVec_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [h_ell_sum, htheta0, hb_sum]
  have hb := glm2_t_bounds
  have hp := glm2_t_poly
  have heq : -(((16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 + (2 * glm2_t - 2)) * (glm2_t / 2) +
      (11 - 8 * glm2_t + 2 * glm2_t ^ 2) / 9) +
      ((16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9 + (2 * glm2_t - 2)) *
        ((7 - glm2_t + glm2_t ^ 2) / 3) - 1 = (-1 + 4 * glm2_t - 4 * glm2_t ^ 2) / 3 := by
    nlinarith [sq glm2_t]
  rw [heq, abs_of_neg (by nlinarith)]
  nlinarith

/-- `glm2s3s2pRepaired` satisfies all IMEX-GLM sign conditions (`isValidCoeffs`). -/
theorem glm2s3s2pRepaired_isValidCoeffs : glm2s3s2pRepaired.isValidCoeffs := by
  have hb := glm2_t_bounds
  have hr : glm2s3s2pRepaired.r = (1 + 2 * glm2_t + glm2_t ^ 2) / 3 := glm2_r_eq
  have hP : glm2s3s2pRepaired.P = 0 := rfl
  have hGamma : glm2s3s2pRepaired.Gamma = 0 := rfl
  rw [IMEXGLMMethod.isValidCoeffs_iff, hr, glm2_R_eq, hP, glm2_W_eq, glm2_d_eq, glm2_ddot_eq,
    hGamma, glm2_Q_eq, glm2_V_eq]
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l; fin_cases i <;> fin_cases l <;> simp; linarith
  · intro i j; simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp; linarith
  · intro i; fin_cases i <;> simp
    nlinarith [sq (glm2_t - 1 / 2)]
  · intro i; fin_cases i <;> simp
    nlinarith
  · intro l; simp
  · intro j; fin_cases j <;> simp
    nlinarith
  · intro j; fin_cases j <;> simp
    · nlinarith [sq (glm2_t - 2)]
    · linarith

/-- `glm2s3s2pRepaired` satisfies preconsistency row-sum conditions (`hasConsistentRows`). -/
theorem glm2s3s2pRepaired_hasConsistentRows : glm2s3s2pRepaired.hasConsistentRows := by
  have hP : glm2s3s2pRepaired.P = 0 := rfl
  have hGamma : glm2s3s2pRepaired.Gamma = 0 := rfl
  rw [IMEXGLMMethod.hasConsistentRows_iff, glm2_R_eq, hP, glm2_W_eq, hGamma, glm2_Q_eq, glm2_V_eq]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_two, Fin.sum_univ_three]
  · simp [Fin.sum_univ_three]; ring

/-- `glm2s3s2pRepaired` satisfies all coupled second-order IMEX-GLM conditions (`IsOrderTwo`). -/
theorem glm2s3s2pRepaired_isOrderTwo : glm2s3s2pRepaired.IsOrderTwo := by
  have hp := glm2_t_poly
  have hb := glm2_t_bounds
  have hr_eq : glm2s3s2pRepaired.r = (1 + 2 * glm2_t + glm2_t ^ 2) / 3 := glm2_r_eq
  have hr_inv : 1 / glm2s3s2pRepaired.r = 3 * ((glm2_t ^ 2 - glm2_t + 4) / 9) ^ 2 := by
    rw [hr_eq]
    field_simp [show (1 + 2 * glm2_t + glm2_t ^ 2) ≠ 0 by nlinarith]
    nlinarith [sq glm2_t, sq (glm2_t ^ 2)]
  have hGamma : glm2s3s2pRepaired.Gamma = 0 := rfl
  have hTmat : glm2s3s2pRepaired.Tmat = !![0, 1; 0, 1; 1 - glm2_t / 2, glm2_t / 2] := by
    rw [IMEXGLMMethod.Tmat_def, glm2_inv_eq, glm2_R_eq]
    ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hAhat : glm2s3s2pRepaired.Ahat =
      !![0, 0, 0;
         (2 + glm2_t + 2 * glm2_t ^ 2) / 9, 0, 0;
         (10 - 4 * glm2_t + glm2_t ^ 2) / 18, (10 - 4 * glm2_t + glm2_t ^ 2) / 18, 0] := by
    rw [IMEXGLMMethod.Ahat_def, glm2_inv_eq, glm2_W_eq, hr_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> nlinarith [sq glm2_t, sq (glm2_t ^ 2)]
  have hA : glm2s3s2pRepaired.A =
      !![0, 0, 0; 0, 0, 0; 0, 0, (7 - glm2_t + glm2_t ^ 2) / 3] := by
    rw [IMEXGLMMethod.A_def, glm2_inv_eq, glm2_d_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hAdot : glm2s3s2pRepaired.Adot =
      !![0, 0, 0; 0, 0, 0; 0, 0, (-8 - glm2_t - 2 * glm2_t ^ 2) / 3] := by
    rw [IMEXGLMMethod.Adot_def, glm2_inv_eq, glm2_ddot_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have htheta : glm2s3s2pRepaired.theta =
      ![(1 + 2 * glm2_t - 2 * glm2_t ^ 2) / 3, (2 - 2 * glm2_t + 2 * glm2_t ^ 2) / 3] := by
    rw [IMEXGLMMethod.theta_def, ← IMEXGLMMethod.Tmat_def, hGamma, glm2_Q_eq, glm2_V_eq, hTmat]
    ext l; fin_cases l <;> simp <;> nlinarith [sq glm2_t]
  have hbhat : glm2s3s2pRepaired.bhat =
      ![(-2 + 8 * glm2_t - 2 * glm2_t ^ 2) / 9,
        (-2 + 8 * glm2_t - 2 * glm2_t ^ 2) / 9,
        (16 - 10 * glm2_t - 2 * glm2_t ^ 2) / 9] := by
    have hbhat_eq : glm2s3s2pRepaired.bhat =
        (glm2s3s2pRepaired.Q + glm2s3s2pRepaired.V) ᵥ* glm2s3s2pRepaired.Ahat +
        (1 / glm2s3s2pRepaired.r) • glm2s3s2pRepaired.V := by
      rw [IMEXGLMMethod.bhat_def, IMEXGLMMethod.Ahat_def, smul_add, Matrix.vecMul_smul]
    rw [hbhat_eq, glm2_Q_eq, glm2_V_eq, hAhat, hr_inv]
    ext j; fin_cases j <;> simp <;> nlinarith [sq glm2_t, sq (glm2_t ^ 2)]
  have hb_vec : glm2s3s2pRepaired.b = ![0, 0, (4 + 2 * glm2_t - 2 * glm2_t ^ 2) / 3] := by
    rw [IMEXGLMMethod.b_def, ← IMEXGLMMethod.A_def, glm2_Q_eq, glm2_V_eq, hA]
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    nlinarith [sq glm2_t]
  have hbdot : glm2s3s2pRepaired.bdot = ![0, 0, -2] := by
    rw [IMEXGLMMethod.bdot_def, ← IMEXGLMMethod.Adot_def, glm2_Q_eq, glm2_V_eq, hAdot]
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    nlinarith [sq glm2_t]
  have hchat : glm2s3s2pRepaired.Tmat *ᵥ IMEXGLMMethod.ellVec 2 +
      glm2s3s2pRepaired.Ahat *ᵥ 1 =
      ![0, (2 + glm2_t + 2 * glm2_t ^ 2) / 9, (2 + glm2_t + 2 * glm2_t ^ 2) / 18] := by
    rw [hTmat, hAhat]
    ext j; fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, IMEXGLMMethod.ellVec_apply] <;> ring
  have hc : glm2s3s2pRepaired.Tmat *ᵥ IMEXGLMMethod.ellVec 2 +
      glm2s3s2pRepaired.A *ᵥ 1 = ![0, 0, 4 / 3 + glm2_t / 6 + glm2_t ^ 2 / 3] := by
    rw [hTmat, hA]
    ext j; fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, IMEXGLMMethod.ellVec_apply] <;> ring
  rw [IMEXGLMMethod.isOrderTwo_iff, IMEXGLMMethod.isOrderOne_iff]
  dsimp only
  rw [hchat, hc, htheta, hbhat, hb_vec, hbdot]
  simp only [dotProduct, Fin.sum_univ_two, Fin.sum_univ_three,
    IMEXGLMMethod.ellVec_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, Pi.pow_apply, Pi.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  clear hr_eq hr_inv hGamma hTmat hAhat hA hAdot htheta hbhat hb_vec hbdot hchat hc hb
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · nlinarith [sq glm2_t]
  · nlinarith [sq glm2_t]
  · nlinarith [sq glm2_t]
  · nlinarith [sq glm2_t]

/-! #### `(k ≥ 3)`-Step 2-Stage 2nd-Order GLM Family (`\eqref{GLM2sKk2p}`, lines 1431–1442) -/

/-- Family of `k`-step 2-stage 2nd-order IMEX-GLMs for `k ≥ 3` (`\eqref{GLM2sKk2p}`, lines
1431–1442) with `r = (k - 2) / (k - 1)`. -/
noncomputable def glmFamily (k : ℕ) (_hk : 3 ≤ k) : IMEXGLMMethod k 2 where
  r := ((k : ℝ) - 2) / ((k : ℝ) - 1)
  R := Matrix.of fun i l ↦
    if i = 0 then (if l.1 = k - 1 then 1 else 0)
    else (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0)
  P := 0
  W := !![0, 0; ((k : ℝ) - 2) / ((k : ℝ) - 1), 0]
  PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  d := ![0, (k : ℝ)]
  ddot := ![-((k : ℝ) - 1), -(k : ℝ)]
  Gamma := 0
  Q := ![0, 1 / ((k : ℝ) - 1)]
  V := ![((k : ℝ) - 2) / ((k : ℝ) - 1), 0]

theorem glmFamily_isValidCoeffs {k : ℕ} (hk : 3 ≤ k) : (glmFamily k hk).isValidCoeffs := by
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  rw [IMEXGLMMethod.isValidCoeffs_iff]
  refine ⟨div_pos (by linarith) (by linarith), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l; fin_cases i
    · change 0 ≤ (glmFamily k hk).R 0 l
      change 0 ≤ if l.1 = k - 1 then (1 : ℝ) else 0
      split_ifs <;> norm_num
    · change 0 ≤ (glmFamily k hk).R 1 l
      change 0 ≤ if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0
      split_ifs
      · exact div_nonneg zero_le_one (by linarith)
      · exact le_rfl
  · intro i j; simp [glmFamily]
  · intro i j; fin_cases i
    · fin_cases j <;> exact le_rfl
    · fin_cases j
      · change 0 ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1)
        exact div_nonneg (by linarith) (by linarith)
      · exact le_rfl
  · intro i; fin_cases i <;> simp [glmFamily]
  · intro i; fin_cases i
    · simp [glmFamily]; linarith
    · simp [glmFamily]
  · intro l; simp [glmFamily]
  · intro j; fin_cases j
    · exact le_rfl
    · change 0 ≤ 1 / ((k : ℝ) - 1)
      exact div_nonneg zero_le_one (by linarith)
  · intro j; fin_cases j
    · change 0 ≤ ((k : ℝ) - 2) / ((k : ℝ) - 1)
      exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl

theorem glmFamily_hasConsistentRows {k : ℕ} (hk : 3 ≤ k) :
    (glmFamily k hk).hasConsistentRows := by
  have hk_pos : 0 < k := by omega
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [IMEXGLMMethod.hasConsistentRows_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · change (∑ l : Fin k, (glmFamily k hk).R 0 l) + (∑ j : Fin 2, (glmFamily k hk).P 0 j) +
        (∑ j : Fin 2, (glmFamily k hk).W 0 j) = 1
      have hR0 : ∀ l : Fin k, (glmFamily k hk).R 0 l = if l.1 = k - 1 then 1 else 0 :=
        fun _ ↦ rfl
      have hP0 : (∑ j : Fin 2, (glmFamily k hk).P 0 j) = 0 := by simp [glmFamily]
      have hW0 : (∑ j : Fin 2, (glmFamily k hk).W 0 j) = 0 := by simp [glmFamily]
      simp_rw [hR0, hP0, hW0, add_zero]
      rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩]
      · simp
      · intro l _ hl; exact ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext heq) hl)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · change (∑ l : Fin k, (glmFamily k hk).R 1 l) + (∑ j : Fin 2, (glmFamily k hk).P 1 j) +
        (∑ j : Fin 2, (glmFamily k hk).W 1 j) = 1
      have hR1 : ∀ l : Fin k, (glmFamily k hk).R 1 l =
          if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0 := fun _ ↦ rfl
      have hP1 : (∑ j : Fin 2, (glmFamily k hk).P 1 j) = 0 := by simp [glmFamily]
      have hW1 : (∑ j : Fin 2, (glmFamily k hk).W 1 j) = ((k : ℝ) - 2) / ((k : ℝ) - 1) := by
        simp [glmFamily, Fin.sum_univ_two]
      simp_rw [hR1, hP1, hW1, add_zero]
      have hsum : (∑ l : Fin k, (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0)) =
          1 / ((k : ℝ) - 1) := by
        rw [Finset.sum_eq_single ⟨0, hk_pos⟩]
        · simp
        · intro l _ hl; exact ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext heq) hl)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]; field_simp; ring
  · simp [glmFamily, Fin.sum_univ_two]; field_simp; ring

private lemma glmFamily_inv_eq {k : ℕ} (hk : 3 ≤ k) :
    (1 - (glmFamily k hk).P - (glmFamily k hk).W)⁻¹ =
      !![1, 0; ((k : ℝ) - 2) / ((k : ℝ) - 1), 1] := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [glmFamily, Matrix.mul_apply, Fin.sum_univ_two]

theorem glmFamily_isOrderTwo {k : ℕ} (hk : 3 ≤ k) : (glmFamily k hk).IsOrderTwo := by
  have hk_pos : 0 < k := by omega
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hk2 : (k : ℝ) - 2 ≠ 0 := by linarith
  let i0 : Fin k := ⟨0, hk_pos⟩
  let ilast : Fin k := ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩
  have hTmat : (glmFamily k hk).Tmat = Matrix.of fun i l ↦
      if i = 0 then (if l.1 = k - 1 then 1 else 0)
      else (((k : ℝ) - 2) / ((k : ℝ) - 1)) * (if l.1 = k - 1 then 1 else 0) +
        (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0) := by
    rw [IMEXGLMMethod.Tmat_def, glmFamily_inv_eq hk]
    ext i l; fin_cases i <;> simp [glmFamily, Matrix.mul_apply, Fin.sum_univ_two]
  have htheta : ∀ l : Fin k, (glmFamily k hk).theta l =
      (((k : ℝ) - 2) / ((k : ℝ) - 1)) * (if l.1 = k - 1 then 1 else 0) +
      (1 / ((k : ℝ) - 1)) *
        ((((k : ℝ) - 2) / ((k : ℝ) - 1)) * (if l.1 = k - 1 then 1 else 0) +
          (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0)) := fun l ↦ by
    rw [IMEXGLMMethod.theta_def, ← IMEXGLMMethod.Tmat_def, hTmat]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      glmFamily, Pi.zero_apply, zero_add]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Fin.reduceEq,
      zero_add, add_zero]
  have hsum_R0 : ∀ g : Fin k → ℝ,
      (∑ l : Fin k, (if l.1 = k - 1 then (1 : ℝ) else 0) * g l) = g ilast := fun g ↦ by
    rw [Finset.sum_eq_single ilast]
    · simp [ilast]
    · intro l _ hl; exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hl) _
    · intro hmem; exact absurd (Finset.mem_univ ilast) hmem
  have hsum_R1 : ∀ g : Fin k → ℝ,
      (∑ l : Fin k, (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0) * g l) =
        (1 / ((k : ℝ) - 1)) * g i0 := fun g ↦ by
    rw [Finset.sum_eq_single i0]
    · simp [i0]
    · intro l _ hl; exact mul_eq_zero_of_left (ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hl) _
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  have h_ell_last : IMEXGLMMethod.ellVec k ilast = 0 := by
    simp only [IMEXGLMMethod.ellVec_apply, ilast, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have h_ell_0 : IMEXGLMMethod.ellVec k i0 = 1 - (k : ℝ) := by
    simp [IMEXGLMMethod.ellVec_apply, i0]
  have hsum_theta_ell : ∀ (p : ℕ) (hp : 1 ≤ p),
      (∑ l : Fin k, (glmFamily k hk).theta l * (IMEXGLMMethod.ellVec k l) ^ p) =
        (1 / ((k : ℝ) - 1)) ^ 2 * (1 - (k : ℝ)) ^ p := fun p hp ↦ by
    have hcongr : (∑ l : Fin k, (glmFamily k hk).theta l * (IMEXGLMMethod.ellVec k l) ^ p) =
        ((((k : ℝ) - 2) / ((k : ℝ) - 1)) +
          (1 / ((k : ℝ) - 1)) * (((k : ℝ) - 2) / ((k : ℝ) - 1))) *
            (∑ l : Fin k, (if l.1 = k - 1 then 1 else 0) * (IMEXGLMMethod.ellVec k l) ^ p) +
        (1 / ((k : ℝ) - 1)) *
          (∑ l : Fin k, (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0) *
            (IMEXGLMMethod.ellVec k l) ^ p) := by
      simp_rw [htheta]
      have hterm : ∀ l : Fin k,
          ((((k : ℝ) - 2) / ((k : ℝ) - 1)) * (if l.1 = k - 1 then 1 else 0) +
            (1 / ((k : ℝ) - 1)) *
              ((((k : ℝ) - 2) / ((k : ℝ) - 1)) * (if l.1 = k - 1 then 1 else 0) +
                (if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0))) *
              (IMEXGLMMethod.ellVec k l) ^ p =
          ((((k : ℝ) - 2) / ((k : ℝ) - 1)) +
            (1 / ((k : ℝ) - 1)) * (((k : ℝ) - 2) / ((k : ℝ) - 1))) *
              ((if l.1 = k - 1 then 1 else 0) * (IMEXGLMMethod.ellVec k l) ^ p) +
          (1 / ((k : ℝ) - 1)) *
            ((if l.1 = 0 then 1 / ((k : ℝ) - 1) else 0) * (IMEXGLMMethod.ellVec k l) ^ p) := by
        intro l; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hcongr, hsum_R0, hsum_R1, h_ell_last, h_ell_0, zero_pow (by omega), mul_zero, zero_add]
    ring
  have hT_ell : (glmFamily k hk).Tmat *ᵥ IMEXGLMMethod.ellVec k = ![0, -1] := by
    rw [hTmat]
    ext j; fin_cases j
    · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.zero_eta, ↓reduceIte,
        Matrix.cons_val_zero]
      exact (hsum_R0 _).trans h_ell_last
    · change (∑ x : Fin k,
          (((k : ℝ) - 2) / ((k : ℝ) - 1) * (if x.1 = k - 1 then 1 else 0) +
            (if x.1 = 0 then 1 / ((k : ℝ) - 1) else 0)) * IMEXGLMMethod.ellVec k x) = -1
      have hre : (∑ x : Fin k,
          (((k : ℝ) - 2) / ((k : ℝ) - 1) * (if x.1 = k - 1 then 1 else 0) +
            (if x.1 = 0 then 1 / ((k : ℝ) - 1) else 0)) * IMEXGLMMethod.ellVec k x) =
          (((k : ℝ) - 2) / ((k : ℝ) - 1)) *
            (∑ x : Fin k, (if x.1 = k - 1 then 1 else 0) * IMEXGLMMethod.ellVec k x) +
          (∑ x : Fin k, (if x.1 = 0 then 1 / ((k : ℝ) - 1) else 0) * IMEXGLMMethod.ellVec k x) := by
        simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      rw [hre, hsum_R0, hsum_R1, h_ell_last, h_ell_0]
      field_simp; ring
  have hAhat : (glmFamily k hk).Ahat = !![0, 0; 1, 0] := by
    rw [IMEXGLMMethod.Ahat_def, glmFamily_inv_eq hk]
    ext i j; fin_cases i <;> fin_cases j <;> simp [glmFamily]
    field_simp
  have hA : (glmFamily k hk).A = !![0, 0; 0, (k : ℝ)] := by
    rw [IMEXGLMMethod.A_def, glmFamily_inv_eq hk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [glmFamily, Matrix.mul_apply, Matrix.diagonal_apply]
  have hAdot : (glmFamily k hk).Adot = !![-((k : ℝ) - 1), 0; -((k : ℝ) - 2), -(k : ℝ)] := by
    rw [IMEXGLMMethod.Adot_def, glmFamily_inv_eq hk]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [glmFamily, Matrix.mul_apply, Matrix.diagonal_apply]
    field_simp; ring
  have hchat0 : ((glmFamily k hk).Tmat *ᵥ IMEXGLMMethod.ellVec k +
      (glmFamily k hk).Ahat *ᵥ 1) = 0 := by
    rw [hT_ell, hAhat]
    ext j; fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
  have hc : (glmFamily k hk).Tmat *ᵥ IMEXGLMMethod.ellVec k + (glmFamily k hk).A *ᵥ 1 =
      ![0, (k : ℝ) - 1] := by
    rw [hT_ell, hA]
    ext j; fin_cases j <;> simp [dotProduct, Fin.sum_univ_two]
    ring
  have hbhat : (glmFamily k hk).bhat = ![(k : ℝ) / ((k : ℝ) - 1), 0] := by
    have hbhat_eq : (glmFamily k hk).bhat =
        ((glmFamily k hk).Q + (glmFamily k hk).V) ᵥ* (glmFamily k hk).Ahat +
        (1 / (glmFamily k hk).r) • (glmFamily k hk).V := by
      rw [IMEXGLMMethod.bhat_def, IMEXGLMMethod.Ahat_def, smul_add, Matrix.vecMul_smul]
    rw [hbhat_eq, hAhat]
    ext j; fin_cases j
    · simp [glmFamily]; field_simp; ring
    · simp [glmFamily]
  have hb_vec : (glmFamily k hk).b = ![0, (k : ℝ) / ((k : ℝ) - 1)] := by
    rw [IMEXGLMMethod.b_def, ← IMEXGLMMethod.A_def, hA]
    ext j; fin_cases j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, glmFamily]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, glmFamily]; field_simp
  have hbdot : (glmFamily k hk).bdot =
      ![-((k : ℝ) - 2) * (k : ℝ) / ((k : ℝ) - 1), -(k : ℝ) / ((k : ℝ) - 1)] := by
    rw [IMEXGLMMethod.bdot_def, ← IMEXGLMMethod.Adot_def, hAdot]
    ext j; fin_cases j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, glmFamily]; field_simp; ring
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, glmFamily]; field_simp
  rw [IMEXGLMMethod.isOrderTwo_iff, IMEXGLMMethod.isOrderOne_iff]
  dsimp only
  rw [hchat0, hc, hbhat, hb_vec, hbdot]
  simp only [dotProduct, Pi.one_apply, Pi.pow_apply, Pi.zero_apply, mul_one, mul_zero,
    Finset.sum_const_zero, add_zero]
  have h1 := hsum_theta_ell 1 (by norm_num)
  have h2 := hsum_theta_ell 2 (by norm_num)
  simp only [pow_one] at h1 h2
  rw [h1, h2]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! #### 3-Step 5-Stage 3rd-Order GLM (lines 1445–1486) -/

/-- Three-step 5-stage 3rd-order IMEX-GLM (`r = 1.080445742835932`, lines 1447–1486). -/
noncomputable def glm3s5s3p : IMEXGLMMethod 3 5 where
  r := 1.080445742835932
  R := !![
    0, 0, 1;
    0.000000000013270, 0.403826433558741, 0.037615230472512;
    0, 0.221598110956903, 0;
    0, 0.059380532720245, 0;
    0, 0, 0]
  P := !![
    0, 0, 0, 0, 0;
    0.452661697511965, 0, 0, 0, 0;
    0, 0.032510664101898, 0, 0, 0;
    0.235231740166619, 0.000000000563127, 0, 0, 0;
    0.536915718824635, 0.013138165959401, 0, 0, 0]
  W := !![
    0, 0, 0, 0, 0;
    0.105896638443513, 0, 0, 0, 0;
    0.745891224941199, 0, 0, 0, 0;
    0, 0, 0.705387726550010, 0, 0;
    0.409669470298833, 0, 0.000000000119198, 0.040276644797934, 0]
  PW_strictLower := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  d := ![0, 21.332739593864588, 0, 0.652867317315466, 14.945015954497144]
  ddot := ![-6.7737812489230, -72.4600167654208, 0, 0, -161.5846694139845]
  Gamma := 0
  Q := ![0.289233938741249, 0, 0, 0, 0.041812814961867]
  V := ![0.274172259985154, 0, 0, 0.394780986311730, 0]

theorem glm3s5s3p_isValidCoeffs : glm3s5s3p.isValidCoeffs := by
  rw [IMEXGLMMethod.isValidCoeffs_iff]
  refine ⟨by norm_num [glm3s5s3p], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i l; fin_cases i <;> fin_cases l <;> norm_num [glm3s5s3p]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [glm3s5s3p]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [glm3s5s3p]
  · intro i; fin_cases i <;> norm_num [glm3s5s3p]
  · intro i; fin_cases i <;> norm_num [glm3s5s3p]
  · intro l; fin_cases l <;> norm_num [glm3s5s3p]
  · intro j; fin_cases j <;> norm_num [glm3s5s3p]
  · intro j; fin_cases j <;> norm_num [glm3s5s3p]

theorem glm3s5s3p_rowSums_near_one :
    (∀ i : Fin 5,
      |(∑ l : Fin 3, glm3s5s3p.R i l) + (∑ j : Fin 5, glm3s5s3p.P i j) +
        (∑ j : Fin 5, glm3s5s3p.W i j) - 1| < 1e-14) ∧
    |(∑ l : Fin 3, glm3s5s3p.Gamma l) + (∑ j : Fin 5, glm3s5s3p.Q j) +
      (∑ j : Fin 5, glm3s5s3p.V j) - 1| < 1e-14 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp [glm3s5s3p, Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num
  · simp [glm3s5s3p, Fin.sum_univ_five]; norm_num

private noncomputable def glm3K : Matrix (Fin 5) (Fin 5) ℝ :=
  !![
    (1 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (279279167977739 / 500000000000000 : ℝ),
    (1 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (191012581845690660383645824311 / 250000000000000000000000000000 : ℝ),
    (16255332050949 / 500000000000000 : ℝ),
    (1 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (19354586597086901798130665064424084661529311 /
      25000000000000000000000000000000000000000000 : ℝ),
    (1146631200129792643331645949 / 50000000000000000000000000000 : ℝ),
    (70538772655001 / 100000000000000 : ℝ),
    (1 : ℝ),
    (0 : ℝ);
    (12313814171420001636463880406131810758538350962512506621737 /
      12500000000000000000000000000000000000000000000000000000000 : ℝ),
    (351545377862833369557277765543054367334683 /
      25000000000000000000000000000000000000000000 : ℝ),
    (1420532551313747558169783967 / 50000000000000000000000000000 : ℝ),
    (20138322398967 / 500000000000000 : ℝ),
    (1 : ℝ)]

private noncomputable def glm3T : Matrix (Fin 5) (Fin 3) ℝ :=
  !![
    (0 : ℝ),
    (0 : ℝ),
    (1 : ℝ);
    (1327 / 100000000000000 : ℝ),
    (403826433558741 / 1000000000000000 : ℝ),
    (59617356642799 / 100000000000000 : ℝ);
    (21570825631609323 / 50000000000000000000000000000 : ℝ),
    (117363388246899329420396295209 / 500000000000000000000000000000 : ℝ),
    (38263661175288497857861966251 / 50000000000000000000000000000 : ℝ);
    (1521579602572234837701094174323 / 5000000000000000000000000000000000000000000 : ℝ),
    (11247696008951176572577191242431337106190209 /
      50000000000000000000000000000000000000000000 : ℝ),
    (3875230399103365877802828653898429528371251 /
      5000000000000000000000000000000000000000000 : ℝ);
    (466500716423979881402507594875633145453124341 /
      2500000000000000000000000000000000000000000000000000000000 : ℝ),
    (359148196745501283137202077664686467770228993334687114103 /
      25000000000000000000000000000000000000000000000000000000000 : ℝ),
    (2464085180324986006816005593470465801355878021826514897717 /
      2500000000000000000000000000000000000000000000000000000000 : ℝ)]

private noncomputable def glm3Ahat : Matrix (Fin 5) (Fin 5) ℝ :=
  !![
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (105896638443513 / 1080445742835932 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (374666997491578094893374543837 / 540222871417966000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (26428550160371919995698262249127367751778837 /
      54022287141796600000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (352693863275005 / 540222871417966 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (10808745613630982519639515705517142689359473122115461261379 /
      27011143570898300000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (1420532551313747558169783967 / 54022287141796600000000000000 : ℝ),
    (20138322398967 / 540222871417966 : ℝ),
    (0 : ℝ)]

private noncomputable def glm3A : Matrix (Fin 5) (Fin 5) ℝ :=
  !![
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (0 : ℝ),
    (5333184898466147 / 250000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (0 : ℝ),
    (86692691413673947637755723503 / 125000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (0 : ℝ),
    (6115196200642324459334737032000794966188503 /
      12500000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (326433658657733 / 500000000000000 : ℝ),
    (0 : ℝ);
    (0 : ℝ),
    (1874856500343638265267952911904418679236874051387294476401 /
      6250000000000000000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (6573826259923772437725761811 / 250000000000000000000000000000 : ℝ),
    (1868126994312143 / 125000000000000 : ℝ)]

private noncomputable def glm3Adot : Matrix (Fin 5) (Fin 5) ℝ :=
  !![
    (-6773781248923 / 1000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (-1891775991262425191681725097 / 500000000000000000000000000 : ℝ),
    (-11321877619597 / 156250000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (-1293877445214709237959049050125459415967053 /
      250000000000000000000000000000000000000000 : ℝ),
    (-184040880146757284044847553 / 78125000000000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (-131103735772003670255706190826839180454295103996751682053 /
      25000000000000000000000000000000000000000000000000000000 : ℝ),
    (-12982018122681148050124898072484108062553 / 7812500000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (0 : ℝ);
    (-83411083537087115097429007634826445547331398968840866258196963399639251 /
      12500000000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (-3980153745897983769301010593893931448455955597458582751 /
      3906250000000000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (-323169338827969 / 2000000000000 : ℝ)]

private noncomputable def glm3Theta : Fin 3 → ℝ :=
  ![
    (319851056263052768005924714470433929323161455506665924504647 /
      2500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (2235205259168535144073819446044686303523931622669831288967041006222910301 /
      25000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (2276479474082827754334377916852106317890948244842422370021674350760357639 /
      2500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)]

private noncomputable def glm3Bhat : Fin 5 → ℝ :=
  ![
    (1138454102681074743266467077744638063634224395727890075527370717054984963 /
      2455558506445300000000000000000000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (13983079585695482671191938644966448732986389 /
      54022287141796600000000000000000000000000000 : ℝ),
    (198232533103975428714065191389 / 540222871417966000000000000000 : ℝ),
    (0 : ℝ)]

private noncomputable def glm3B : Fin 5 → ℝ :=
  ![
    (0 : ℝ),
    (1285474621718582477792123979190910389788495403900567739185725178546400667 /
      6250000000000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (64709771046120872233327607129969611489861137 /
      250000000000000000000000000000000000000000000 : ℝ),
    (78111648338442400838440050981 / 125000000000000000000000000000 : ℝ)]

private noncomputable def glm3Bdot : Fin 5 → ℝ :=
  ![
    (-77071162566065753746062070859225834271453868087632736971889546163357907263483121441617 /
      12500000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (-2728948391491422751538297503135876711500360630919602580931865928956117 /
      3906250000000000000000000000000000000000000000000000000000000000000000 : ℝ),
    (0 : ℝ),
    (0 : ℝ),
    (-13512619765762768225208058123 / 2000000000000000000000000000 : ℝ)]

private noncomputable def glm3Chat : Fin 5 → ℝ :=
  ![
    (0 : ℝ),
    (-82603978142080272150828279223 / 270111435708983000000000000000 : ℝ),
    (61965556073737233929995604635928882965867373 /
      135055717854491500000000000000000000000000000 : ℝ),
    (12386352804563884669433200965273007696181540627812051182373 /
      13505571785449150000000000000000000000000000000000000000000 : ℝ),
    (3034471967251311783759904223916649147730295071729694918190098822183808691 /
      6752785892724575000000000000000000000000000000000000000000000000000000000 : ℝ)]

private noncomputable def glm3C : Fin 5 → ℝ :=
  ![
    (0 : ℝ),
    (20928913160279307 / 1000000000000000 : ℝ),
    (229407377407365044617994412343 / 500000000000000000000000000000 : ℝ),
    (45856454659360989672710312188817820875077343 /
      50000000000000000000000000000000000000000000 : ℝ),
    (381423059293040699007378706153424938097279754549305428304681 /
      25000000000000000000000000000000000000000000000000000000000 : ℝ)]

private noncomputable def glm3T2 : Fin 5 → ℝ :=
  ![
    (0 : ℝ),
    (403826433611821 / 2000000000000000 : ℝ),
    (117363388247762162445660668129 / 1000000000000000000000000000000 : ℝ),
    (11247696009012039756680080635939380873163129 /
      100000000000000000000000000000000000000000000 : ℝ),
    (359148196764161311794161272920786771565254319152812087743 /
      50000000000000000000000000000000000000000000000000000000000 : ℝ)]

private noncomputable def glm3Cdot : Fin 5 → ℝ :=
  ![
    (-6773781248923 / 1000000000000 : ℝ),
    (-38121784373972825191681725097 / 500000000000000000000000000 : ℝ),
    (-1882808261684332546902561219725459415967053 /
      250000000000000000000000000000000000000000 : ℝ),
    (-172646193764583344016105864658788326254464703996751682053 /
      25000000000000000000000000000000000000000000000000000000 : ℝ),
    (-2115955943198766913159192241535287026182390456880708331061396963399639251 /
      12500000000000000000000000000000000000000000000000000000000000000000000 : ℝ)]

private lemma glm3_inv_eq_K : (1 - glm3s5s3p.P - glm3s5s3p.W)⁻¹ = glm3K := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [glm3K, glm3s5s3p, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

private lemma glm3_Tmat_eq : glm3s5s3p.Tmat = glm3T := by
  rw [IMEXGLMMethod.Tmat_def, glm3_inv_eq_K]
  ext i l; fin_cases i <;> fin_cases l <;>
    simp [glm3T, glm3K, glm3s5s3p, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

private lemma glm3_Ahat_eq : glm3s5s3p.Ahat = glm3Ahat := by
  rw [IMEXGLMMethod.Ahat_def, glm3_inv_eq_K]
  ext i j; fin_cases i <;> fin_cases j <;> simp [glm3Ahat, glm3K, glm3s5s3p] <;> norm_num

private lemma glm3_A_eq : glm3s5s3p.A = glm3A := by
  rw [IMEXGLMMethod.A_def, glm3_inv_eq_K]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [glm3A, glm3K, glm3s5s3p, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num

private lemma glm3_Adot_eq : glm3s5s3p.Adot = glm3Adot := by
  rw [IMEXGLMMethod.Adot_def, glm3_inv_eq_K]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [glm3Adot, glm3K, glm3s5s3p, Matrix.mul_apply, Matrix.diagonal_apply] <;> norm_num

private lemma glm3_theta_eq : glm3s5s3p.theta = glm3Theta := by
  rw [IMEXGLMMethod.theta_def, ← IMEXGLMMethod.Tmat_def, glm3_Tmat_eq]
  ext l; fin_cases l <;> simp [glm3Theta, glm3T, glm3s5s3p] <;> norm_num

private lemma glm3_bhat_eq : glm3s5s3p.bhat = glm3Bhat := by
  have heq : glm3s5s3p.bhat = (glm3s5s3p.Q + glm3s5s3p.V) ᵥ* glm3s5s3p.Ahat +
      (1 / glm3s5s3p.r) • glm3s5s3p.V := by
    rw [IMEXGLMMethod.bhat_def, IMEXGLMMethod.Ahat_def, smul_add, Matrix.vecMul_smul]
  rw [heq, glm3_Ahat_eq]
  ext j; fin_cases j <;> simp [glm3Bhat, glm3Ahat, glm3s5s3p] <;> norm_num

private lemma glm3_b_eq : glm3s5s3p.b = glm3B := by
  rw [IMEXGLMMethod.b_def, ← IMEXGLMMethod.A_def, glm3_A_eq]
  ext j; fin_cases j <;>
    simp [glm3B, glm3A, glm3s5s3p, Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num

private lemma glm3_bdot_eq : glm3s5s3p.bdot = glm3Bdot := by
  rw [IMEXGLMMethod.bdot_def, ← IMEXGLMMethod.Adot_def, glm3_Adot_eq]
  ext j; fin_cases j <;>
    simp [glm3Bdot, glm3Adot, glm3s5s3p, Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num

private lemma glm3_chat_eq :
    glm3s5s3p.Tmat *ᵥ IMEXGLMMethod.ellVec 3 + glm3s5s3p.Ahat *ᵥ 1 = glm3Chat := by
  rw [glm3_Tmat_eq, glm3_Ahat_eq]
  ext i; fin_cases i <;>
    simp [glm3Chat, glm3T, glm3Ahat, dotProduct, IMEXGLMMethod.ellVec_apply,
      Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num

private lemma glm3_c_eq :
    glm3s5s3p.Tmat *ᵥ IMEXGLMMethod.ellVec 3 + glm3s5s3p.A *ᵥ 1 = glm3C := by
  rw [glm3_Tmat_eq, glm3_A_eq]
  ext i; fin_cases i <;>
    simp [glm3C, glm3T, glm3A, dotProduct, IMEXGLMMethod.ellVec_apply,
      Fin.sum_univ_three, Fin.sum_univ_five] <;> norm_num

private lemma glm3_t2_eq :
    (1 / 2 : ℝ) • (glm3s5s3p.Tmat *ᵥ (IMEXGLMMethod.ellVec 3 ^ 2)) = glm3T2 := by
  rw [glm3_Tmat_eq]
  ext i; fin_cases i <;>
    simp [glm3T2, glm3T, dotProduct, IMEXGLMMethod.ellVec_apply, Fin.sum_univ_three] <;> norm_num

private lemma glm3_cdot_eq : glm3s5s3p.Adot *ᵥ 1 = glm3Cdot := by
  rw [glm3_Adot_eq]
  ext i; fin_cases i <;> simp [glm3Cdot, glm3Adot, dotProduct, Fin.sum_univ_five] <;> norm_num

/-- `glm3s5s3p` satisfies all 20 coupled order-3 GLM conditions within `10⁻¹²`. -/
theorem glm3s5s3p_orderThreeMaxResidual_lt : glm3s5s3p.glmOrderThreeMaxResidual < 1e-12 := by
  rw [IMEXGLMMethod.glmOrderThreeMaxResidual_def]
  refine foldr_max_abs_lt_of_forall (by norm_num) fun x hx ↦ ?_
  rw [List.mem_append, IMEXGLMMethod.glmOrderTwoResiduals_def,
    IMEXGLMMethod.glmOrderThreeCubicResiduals_def] at hx
  dsimp only at hx
  rw [glm3_chat_eq, glm3_c_eq, glm3_t2_eq, glm3_cdot_eq, glm3_theta_eq, glm3_bhat_eq,
    glm3_b_eq, glm3_bdot_eq, glm3_Ahat_eq, glm3_A_eq] at hx
  rcases hx with hx2 | hx3
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases hx2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_five, Pi.pow_apply, Pi.one_apply,
        IMEXGLMMethod.ellVec_apply, glm3Theta, glm3Bhat, glm3B, glm3Bdot, glm3Chat, glm3C]
      simp; norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx3
    rcases hx3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_five, Pi.add_apply,
        Pi.pow_apply, Pi.mul_apply, IMEXGLMMethod.ellVec_apply, glm3Theta, glm3Bhat, glm3B,
        glm3Bdot, glm3Chat, glm3C, glm3T2, glm3Cdot, glm3Ahat, glm3A]
      simp; norm_num

end IMEXGLMExamples

end Papers.arxiv_2412_15142
