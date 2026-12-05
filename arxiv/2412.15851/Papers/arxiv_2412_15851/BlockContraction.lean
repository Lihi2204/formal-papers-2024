module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On the behavior of
   binary block-counting functions under addition", arXiv:2412.15851 (v1),
   https://arxiv.org/abs/2412.15851. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_15851.MatrixRecurrence

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Matrices, Lemma 8.1, and Section 8 Norm Contraction

Block-matrix algebra and Section 8 norm contraction estimates for Bartosz Sobolewski, *On the
behavior of binary block-counting functions under addition* (`arXiv:2412.15851v1`), under standard
Lean axioms: Lemma 8.1 (`norm_one_add_expI_pair_le`) and its shifted exponential-pair corollary;
block transition matrices `charBlockD`/`realBlockD` and the row-dichotomy theorem
`realBlockProd_row_dichotomy`; digit-window matrix products `charLambdaProd`; subproduct
contraction for `|w| = 2` and `3 ≤ |w|`; and the global Section 8 product bound
`exists_charLambdaProd_norm_le`.

## Main declarations

- `Papers.«arxiv-2412.15851».norm_one_add_expI_pair_le`,
  `Papers.«arxiv-2412.15851».norm_expI_pair_le`
- `Papers.«arxiv-2412.15851».PairIdx`, `Papers.«arxiv-2412.15851».charBlockD`,
  `Papers.«arxiv-2412.15851».realBlockD`, `Papers.«arxiv-2412.15851».realBlockProd`,
  `Papers.«arxiv-2412.15851».matInfNorm_charBlockD`,
  `Papers.«arxiv-2412.15851».matInfNorm_realBlockD`,
  `Papers.«arxiv-2412.15851».realBlockProd_row_dichotomy`,
  `Papers.«arxiv-2412.15851».realBlockProd_row_uniform`
- `Papers.«arxiv-2412.15851».charLambdaProd`,
  `Papers.«arxiv-2412.15851».vec_eq_charLambdaProd_mulVec`,
  `Papers.«arxiv-2412.15851».matInfNorm_subproduct_length_two`,
  `Papers.«arxiv-2412.15851».matInfNorm_subproduct_ge_three`,
  `Papers.«arxiv-2412.15851».exists_charLambdaProd_norm_le`

## Source correspondence

`Block_counting.tex` (`arXiv:2412.15851v1`):
- Section 6 (`\label{prop:v_close}`, lines 1861–1904): `realBlockD`, `realBlockProd`,
  `realBlockProd_row_dichotomy`, `realBlockProd_row_uniform`.
- Section 8 (`\label{lem:norm_bound}`, Lemma 8.1, lines 2385–2405): `norm_one_add_expI_pair_le`,
  `norm_expI_pair_le`.
- Section 8 (`\eqref{eq:matrix_prod}`, `\eqref{eq:norm_ineq2}`, `\eqref{eq:subproduct}`,
  `\eqref{eq:efgh_l}`, `\eqref{eq:efgh_h}`, `\eqref{eq:matrix_prod_bound}`, lines 2415–2625):
  `charBlockD`, `charLambdaProd`, `matInfNorm_subproduct_length_two`,
  `matInfNorm_subproduct_ge_three`, `exists_charLambdaProd_norm_le`.
-/

@[expose] public section

namespace Papers.arxiv_2412_15851

open scoped Matrix

/-! ### 1. Lemma 8.1: Pairwise unit-circle norm contraction -/

private lemma norm_one_add_expI (φ : ℝ) : ‖(1 : ℂ) + expI φ‖ = 2 * |Real.cos (φ / 2)| := by
  have hsum : expI (φ / 2) + expI (-(φ / 2)) = ((2 * Real.cos (φ / 2) : ℝ) : ℂ) := by
    simp only [expI_def, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [show Complex.I * ((φ / 2 : ℝ) : ℂ) = ((φ / 2 : ℝ) : ℂ) * Complex.I by ring,
      show Complex.I * -((φ / 2 : ℝ) : ℂ) = ((-(φ / 2) : ℝ) : ℂ) * Complex.I by
        simp only [Complex.ofReal_neg]; ring,
      Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.ofReal_neg]; ring
  have h1 : (1 : ℂ) + expI φ = expI (φ / 2) * ((2 * Real.cos (φ / 2) : ℝ) : ℂ) := by
    rw [← hsum, mul_add, ← expI_add, ← expI_add, add_halves, add_neg_cancel, expI_zero, add_comm]
  rw [h1, norm_mul, norm_expI, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma abs_cos_pi_mul_le (y : ℝ) : |Real.cos (Real.pi * y)| ≤ 1 - 4 * |y - round y| ^ 2 := by
  set d := |y - round y|
  have hd_half : d ≤ 1 / 2 := abs_sub_round y
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcos_eq : |Real.cos (Real.pi * y)| = Real.cos (Real.pi * d) := by
    rw [show Real.pi * y = Real.pi * (y - round y) + (round y : ℝ) * Real.pi by ring,
      Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 (y - round y) with h | h
    · have hd : d = y - round y := abs_of_nonneg h
      rw [← hd, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩)]
    · have hd : d = -(y - round y) := abs_of_neg h
      rw [show Real.pi * (y - round y) = -(Real.pi * d) by rw [hd]; ring, Real.cos_neg,
        abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩)]
  have hsin_lb : Real.sqrt 2 * d ≤ Real.sin (Real.pi * d / 2) := by
    have hd0 : 0 ≤ d := abs_nonneg _
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2
      (Set.left_mem_Icc.mpr hpi.le)
      (show Real.pi / 4 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
      (sub_nonneg.mpr (by linarith : 2 * d ≤ 1)) (by linarith : 0 ≤ 2 * d)
      (sub_add_cancel 1 (2 * d))
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hconc
    rw [show 2 * d * (Real.pi / 4) = Real.pi * d / 2 by ring] at hconc; linarith
  have hsq : 2 * d ^ 2 ≤ Real.sin (Real.pi * d / 2) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt 2 * d := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have h1 : (Real.sqrt 2 * d) ^ 2 ≤ Real.sin (Real.pi * d / 2) ^ 2 := by nlinarith
    rwa [mul_pow, Real.sq_sqrt (by norm_num)] at h1
  have hcos2 : Real.cos (Real.pi * d) = 1 - 2 * Real.sin (Real.pi * d / 2) ^ 2 := by
    have h := Real.cos_two_mul' (Real.pi * d / 2)
    rw [show 2 * (Real.pi * d / 2) = Real.pi * d by ring] at h
    linarith [Real.sin_sq_add_cos_sq (Real.pi * d / 2)]
  rw [hcos_eq, hcos2]; linarith

private lemma abs_sub_round_le_abs_sub_int (y : ℝ) (n : ℤ) : |y - round y| ≤ |y - n| := by
  rcases le_or_gt (|y - n|) (1 / 2) with h | h
  · by_cases hlt : |y - n| < 1 / 2
    · rw [show round y = n by
        rw [round_eq, Int.floor_eq_iff]
        exact ⟨by linarith [(abs_lt.mp hlt).1], by linarith [(abs_lt.mp hlt).2]⟩]
    · rw [le_antisymm h (le_of_not_gt hlt)]; exact abs_sub_round y
  · exact (abs_sub_round y).trans h.le

/-- **Lemma 8.1** (`\label{lem:norm_bound}`): for every `θ ∈ [-π, π]` and `k ∈ ℤ`,
`|1 + e(kθ)| + |1 + e((k + 1)θ)| ≤ 4 - θ^2 / π^2`. -/
theorem norm_one_add_expI_pair_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (k : ℤ) :
    ‖(1 : ℂ) + expI ((k : ℝ) * θ)‖ + ‖(1 : ℂ) + expI (((k + 1 : ℤ) : ℝ) * θ)‖ ≤
      4 - θ ^ 2 / Real.pi ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [norm_one_add_expI, norm_one_add_expI]
  set x : ℝ := (k : ℝ) * θ / (2 * Real.pi); set y : ℝ := θ / (2 * Real.pi)
  have h1 := abs_cos_pi_mul_le x; have h2 := abs_cos_pi_mul_le (x + y)
  have htri : |y - round y| ≤ |x - round x| + |(x + y) - round (x + y)| := by
    calc |y - round y| ≤ |y - (round (x + y) - round x : ℤ)| := abs_sub_round_le_abs_sub_int y _
      _ = |((x + y) - round (x + y)) - (x - round x)| := by push_cast; ring_nf
      _ ≤ |(x + y) - round (x + y)| + |x - round x| := abs_sub _ _
      _ = |x - round x| + |(x + y) - round (x + y)| := add_comm _ _
  have hy_abs : |y - round y| = |y| := by
    have hy_le : |y| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_iff₀ (by positivity)]
      linarith [abs_le.mpr hθ]
    refine le_antisymm (by simpa using abs_sub_round_le_abs_sub_int y 0) ?_
    by_cases hr : round y = 0
    · simp [hr]
    · have hr1 : (1 : ℝ) ≤ |(round y : ℝ)| := by exact_mod_cast Int.one_le_abs hr
      have hsub := abs_sub_abs_le_abs_sub (round y : ℝ) y; rw [abs_sub_comm] at hsub; linarith
  have hsq_tri : |y| ^ 2 ≤ 2 * (|x - round x| ^ 2 + |(x + y) - round (x + y)| ^ 2) := by
    have hnn : 0 ≤ |y - round y| := abs_nonneg _
    nlinarith [sq_nonneg (|x - round x| - |(x + y) - round (x + y)|)]
  have hy_sq : 4 * |y| ^ 2 = θ ^ 2 / Real.pi ^ 2 := by rw [sq_abs]; dsimp [y]; field_simp; ring
  rw [show (k : ℝ) * θ / 2 = Real.pi * x by dsimp [x]; field_simp,
    show ((k + 1 : ℤ) : ℝ) * θ / 2 = Real.pi * (x + y) by dsimp [x, y]; push_cast; field_simp]
  linarith

/-- Shifted unit-circle pair corollary of Lemma 8.1:
`|e((x - 1)θ) + e(yθ)| + |e(xθ) + e(yθ)| ≤ 4 - θ^2 / π^2` for all `x, y ∈ ℤ` and `θ ∈ [-π, π]`. -/
theorem norm_expI_pair_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (x y : ℤ) :
    ‖expI (((x - 1 : ℤ) : ℝ) * θ) + expI ((y : ℝ) * θ)‖ +
      ‖expI ((x : ℝ) * θ) + expI ((y : ℝ) * θ)‖ ≤ 4 - θ ^ 2 / Real.pi ^ 2 := by
  have hfac : ∀ a : ℤ, ‖expI ((a : ℝ) * θ) + expI ((y : ℝ) * θ)‖ =
      ‖(1 : ℂ) + expI (((a - y : ℤ) : ℝ) * θ)‖ := fun a ↦ by
    rw [show expI ((a : ℝ) * θ) + expI ((y : ℝ) * θ) =
        expI ((y : ℝ) * θ) * ((1 : ℂ) + expI (((a - y : ℤ) : ℝ) * θ)) by
        rw [mul_add, mul_one, ← expI_add, add_comm]; congr 2; push_cast; ring,
      norm_mul, norm_expI, one_mul]
  rw [hfac (x - 1), hfac x, show x - y = (x - 1 - y) + 1 by ring]
  exact norm_one_add_expI_pair_le hθ (x - 1 - y)

/-! ### 2. Block matrices `D_r(θ)`, constant matrices `\hat{D}_ε`, and row dichotomy -/

/-- Doubled index type `StateIdx w ⊕ StateIdx w` for `2 × 2` block matrices `D_r(θ)`. -/
abbrev PairIdx (w : List Bool) : Type := StateIdx w ⊕ StateIdx w

/-- Block transition matrix `D_r(θ)` (`\eqref{eq:matrix_prod}`):
`[[A_r, 0], [B_{r+1}, C_{r+1}]]` for even `r`, and `[[B_r, C_r], [0, A_{r+1}]]` for odd `r`. -/
noncomputable def charBlockD (w : List Bool) (r : ℕ) (θ : ℝ) :
    Matrix (PairIdx w) (PairIdx w) ℂ :=
  if r % 2 = 0 then
    Matrix.fromBlocks (charMatA w r θ) 0 (charMatB w (r + 1) θ) (charMatC w (r + 1) θ)
  else
    Matrix.fromBlocks (charMatB w r θ) (charMatC w r θ) 0 (charMatA w (r + 1) θ)

/-- Constant real block matrix `\hat{D}_b = D_b(0)`:
`\hat{D}_0 = [[A, 0], [B, C]]` (`b = false`) and `\hat{D}_1 = [[B, C], [0, A]]` (`b = true`). -/
noncomputable def realBlockD (w : List Bool) (b : Bool) : Matrix (PairIdx w) (PairIdx w) ℝ :=
  if b then Matrix.fromBlocks (realMatB w) (realMatC w) 0 (realMatA w)
  else Matrix.fromBlocks (realMatA w) 0 (realMatB w) (realMatC w)

/-- Product `\hat{D}_{ε_0} ⋯ \hat{D}_{ε_{h-1}}` of constant real block matrices along `ε`. -/
noncomputable def realBlockProd (w : List Bool) (ε : List Bool) :
    Matrix (PairIdx w) (PairIdx w) ℝ :=
  (ε.map (realBlockD w)).prod

theorem charBlockD_def (w : List Bool) (r : ℕ) (θ : ℝ) :
    charBlockD w r θ =
      if r % 2 = 0 then
        Matrix.fromBlocks (charMatA w r θ) 0 (charMatB w (r + 1) θ) (charMatC w (r + 1) θ)
      else
        Matrix.fromBlocks (charMatB w r θ) (charMatC w r θ) 0 (charMatA w (r + 1) θ) := rfl
theorem realBlockD_def (w : List Bool) (b : Bool) :
    realBlockD w b =
      if b then Matrix.fromBlocks (realMatB w) (realMatC w) 0 (realMatA w)
      else Matrix.fromBlocks (realMatA w) 0 (realMatB w) (realMatC w) := rfl
@[simp, grind =] theorem realBlockD_false (w : List Bool) :
    realBlockD w false = Matrix.fromBlocks (realMatA w) 0 (realMatB w) (realMatC w) := rfl
@[simp, grind =] theorem realBlockD_true (w : List Bool) :
    realBlockD w true = Matrix.fromBlocks (realMatB w) (realMatC w) 0 (realMatA w) := rfl
@[simp, grind =] theorem realBlockProd_nil (w : List Bool) : realBlockProd w [] = 1 := rfl
@[grind =] theorem realBlockProd_singleton (w : List Bool) (b : Bool) :
    realBlockProd w [b] = realBlockD w b := by simp [realBlockProd]
@[simp, grind =] theorem realBlockProd_cons (w : List Bool) (b : Bool) (ε : List Bool) :
    realBlockProd w (b :: ε) = realBlockD w b * realBlockProd w ε := by simp [realBlockProd]
@[simp, grind =] theorem realBlockProd_append (w : List Bool) (ε₁ ε₂ : List Bool) :
    realBlockProd w (ε₁ ++ ε₂) = realBlockProd w ε₁ * realBlockProd w ε₂ := by simp [realBlockProd]
theorem charBlockD_two_mul (w : List Bool) (t : ℕ) (θ : ℝ) :
    charBlockD w (2 * t) θ =
      Matrix.fromBlocks (charMatA w (2 * t) θ) 0
        (charMatB w (2 * t + 1) θ) (charMatC w (2 * t + 1) θ) := by simp [charBlockD_def]
theorem charBlockD_two_mul_add_one (w : List Bool) (t : ℕ) (θ : ℝ) :
    charBlockD w (2 * t + 1) θ =
      Matrix.fromBlocks (charMatB w (2 * t + 1) θ) (charMatC w (2 * t + 1) θ)
        0 (charMatA w (2 * t + 2) θ) := by
  rw [charBlockD_def, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- At `θ = 0`, `D_r(0)` equals the real constant block matrix `\hat{D}_{r mod 2}`. -/
@[simp, grind =]
theorem charBlockD_zero (w : List Bool) (r : ℕ) :
    charBlockD w r 0 = (realBlockD w (r % 2 == 1)).map Complex.ofReal := by
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr <;>
    (ext i j; cases i <;> cases j <;> simp [charBlockD_def, realBlockD_def, hr])

/-- Periodicity `D_{r + 2^|w|}(θ) = D_r(θ)` when `1 ≤ |w|`. -/
theorem charBlockD_periodic {w : List Bool} (hw : 1 ≤ w.length) (r : ℕ) (θ : ℝ) :
    charBlockD w (r + 2 ^ w.length) θ = charBlockD w r θ := by
  obtain ⟨m, hm⟩ : 2 ∣ 2 ^ w.length := dvd_pow_self 2 (by omega)
  have hmod : (r + 2 ^ w.length) % 2 = r % 2 := by rw [hm, Nat.add_mul_mod_self_left]
  rw [charBlockD_def, charBlockD_def, hmod]
  split_ifs
  · rw [charMatA_periodic, show r + 2 ^ w.length + 1 = (r + 1) + 2 ^ w.length by omega,
      charMatB_periodic, charMatC_periodic]
  · rw [charMatB_periodic, charMatC_periodic,
      show r + 2 ^ w.length + 1 = (r + 1) + 2 ^ w.length by omega, charMatA_periodic]

theorem charBlockD_mod {w : List Bool} (hw : 1 ≤ w.length) (r : ℕ) (θ : ℝ) :
    charBlockD w (r % 2 ^ w.length) θ = charBlockD w r θ := by
  have hmul : ∀ q a : ℕ, charBlockD w (a + q * 2 ^ w.length) θ = charBlockD w a θ := fun q ↦ by
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      rw [show a + (q + 1) * 2 ^ w.length = (a + q * 2 ^ w.length) + 2 ^ w.length by ring,
        charBlockD_periodic hw, ih]
  conv_rhs => rw [← Nat.mod_add_div r (2 ^ w.length), mul_comm]
  exact (hmul (r / 2 ^ w.length) (r % 2 ^ w.length)).symm

private lemma rowSum_norm_charMatA_eq_one {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ)
    (j : StateIdx w) : (∑ k : StateIdx w, ‖charMatA w t θ j k‖) = 1 := by
  have h1 := rowSum_le_matInfNorm (charMatA w t θ) j; rw [matInfNorm_charMatA hw] at h1
  set k₁ : StateIdx w := ⟨j.1 / 2, div_two_lt_two_pow_pred j⟩
  set k₂ : StateIdx w := ⟨j.1 / 2 + 2 ^ (w.length - 2), div_two_add_two_pow_sub_two_lt hw j⟩
  have hne : k₁ ≠ k₂ := fun h ↦ by
    have hval := congrArg Fin.val h; have := Nat.one_le_two_pow (n := w.length - 2)
    dsimp [k₁, k₂] at hval; omega
  have hpair : (∑ k ∈ ({k₁, k₂} : Finset (StateIdx w)), ‖charMatA w t θ j k‖) = 1 := by
    rw [Finset.sum_pair hne, charMatA_apply_div_two w t θ j k₁ rfl,
      charMatA_apply_div_two_add w t θ j k₂ rfl]
    simp only [norm_mul, norm_div, norm_one, Complex.norm_ofNat, norm_expI, mul_one]; norm_num
  have hle : 1 ≤ ∑ k : StateIdx w, ‖charMatA w t θ j k‖ := hpair ▸
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ norm_nonneg _
  exact le_antisymm h1 hle

private lemma rowSum_norm_charMatB_add_C {w : List Bool} (hw : 2 ≤ w.length) (t : ℕ) (θ : ℝ)
    (j : StateIdx w) :
    (∑ k : StateIdx w, ‖charMatB w t θ j k‖) + (∑ k : StateIdx w, ‖charMatC w t θ j k‖) = 1 := by
  rcases Nat.mod_two_eq_zero_or_one j.1 with hj | hj <;>
    simp [charMatB_def, charMatC_def, hj, rowSum_norm_charMatA_eq_one hw]

/-- Every row of `D_r(θ)` has absolute row sum `1`, hence `‖D_r(θ)‖_∞ = 1`. -/
@[simp, grind =]
theorem matInfNorm_charBlockD {w : List Bool} (hw : 2 ≤ w.length) (r : ℕ) (θ : ℝ) :
    matInfNorm (charBlockD w r θ) = 1 := by
  rw [matInfNorm_eq_sup'_rowSum]
  have hrow : ∀ i : PairIdx w, (∑ k : PairIdx w, ‖charBlockD w r θ i k‖) = 1 := fun i ↦ by
    rw [Fintype.sum_sum_type, charBlockD_def]
    split_ifs <;> cases i <;> simp [rowSum_norm_charMatA_eq_one hw, rowSum_norm_charMatB_add_C hw]
  simp only [hrow, Finset.sup'_const]

/-- For `2 ≤ |w|`, `‖\hat{D}_b‖_∞ = 1`. -/
@[simp, grind =]
theorem matInfNorm_realBlockD {w : List Bool} (hw : 2 ≤ w.length) (b : Bool) :
    matInfNorm (realBlockD w b) = 1 := by
  have hmap : matInfNorm ((realBlockD w b).map Complex.ofReal) = matInfNorm (realBlockD w b) := by
    simp [matInfNorm_def]
  rw [← hmap]; cases b
  · simpa using matInfNorm_charBlockD hw 0 0
  · simpa using matInfNorm_charBlockD hw 1 0

private lemma realBlockProd_rowSum {w : List Bool} (hw : 2 ≤ w.length) (ε : List Bool)
    (i : PairIdx w) : (∑ k : PairIdx w, realBlockProd w ε i k) = 1 := by
  have hA : ∀ j : StateIdx w, (∑ k : StateIdx w, realMatA w j k) = 1 := fun j ↦ by
    have hnn : ∀ k, realMatA w j k = ‖charMatA w 0 0 j k‖ := fun k ↦ by
      rw [charMatA_zero, Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      rw [realMatA_def]; positivity
    simp_rw [hnn]; exact rowSum_norm_charMatA_eq_one hw 0 0 j
  have hBC : ∀ q : StateIdx w,
      (∑ k : StateIdx w, realMatB w q k) + (∑ k : StateIdx w, realMatC w q k) = 1 := fun q ↦ by
    rw [← Finset.sum_add_distrib]; simp_rw [← Matrix.add_apply, ← realMatA_eq_add]; exact hA q
  induction ε generalizing i with
  | nil => simp [Matrix.one_apply]
  | cons b ε ih =>
    rw [realBlockProd_cons]; simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, Fintype.sum_sum_type]
    cases b <;> cases i <;> simp [hA, hBC]

private lemma colSum_realMatB_C {w : List Bool} (hw : 2 ≤ w.length) (k : StateIdx w) :
    (∑ j : StateIdx w, realMatB w j k) = 1 / 2 ∧
      (∑ j : StateIdx w, realMatC w j k) = 1 / 2 := by
  have hsum : ∀ b : Bool, (∑ j : StateIdx w, snakeFactor w b j k) = 1 / 2 := fun b ↦ by
    let j₀ : StateIdx w :=
      ⟨(2 * k.1 + b.toNat) % 2 ^ (w.length - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    rw [Finset.sum_eq_single j₀]
    · simpa [j₀, snakeProd_singleton] using snakeProd_apply hw (ε := [b]) (by simp) j₀ k
    · intro j _ hj
      have h := snakeProd_apply hw (ε := [b]) (by simp) j k
      simp only [snakeProd_singleton, List.length_singleton, pow_one, List.reverse_singleton,
        binWordVal_singleton] at h
      rw [h, ite_eq_right_iff.mpr (fun heq ↦ absurd (Fin.ext heq) hj)]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  exact ⟨by simpa [snakeFactor_false] using hsum false,
    by simpa [snakeFactor_true] using hsum true⟩

private lemma snakeProd_mul_snakeFactor_row_eq_zero {w : List Bool} (hw : 2 ≤ w.length)
    {δ : List Bool} (hδ : δ.length < w.length - 1) (j : StateIdx w) (b : Bool)
    (hb : b ≠ j.1.testBit δ.length) (k : StateIdx w) :
    snakeProd w (δ ++ [b]) j k = 0 := by
  rw [snakeProd_apply hw (by simp), ite_eq_right_iff]
  intro heq; exfalso; apply hb
  have hbit := congrArg (fun n ↦ n.testBit δ.length) heq
  rw [Nat.testBit_mod_two_pow, decide_eq_true hδ, Bool.true_and] at hbit
  have hrev : binWordVal (δ ++ [b]).reverse = 2 ^ δ.length * b.toNat + binWordVal δ.reverse := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, binWordVal_cons,
      List.length_reverse]
  have hval_lt : binWordVal δ.reverse < 2 ^ δ.length := by
    simpa using binWordVal_lt_two_pow δ.reverse
  have hdiv : (2 ^ (δ.length + 1) * k.1 + (2 ^ δ.length * b.toNat + binWordVal δ.reverse)) /
      2 ^ δ.length = 2 * k.1 + b.toNat := by
    rw [show 2 ^ (δ.length + 1) * k.1 + (2 ^ δ.length * b.toNat + binWordVal δ.reverse) =
      2 ^ δ.length * (2 * k.1 + b.toNat) + binWordVal δ.reverse by rw [pow_succ]; ring,
      Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hval_lt, add_zero]
  rw [show (δ ++ [b]).length = δ.length + 1 by simp, hrev,
    Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hbit
  have hrhs : (1 &&& (2 * k.1 + b.toNat) != 0) = b := by
    cases b <;> simp
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hbit, hrhs]

/-- **Block-product row dichotomy** (Proposition 6.5 and Section 8 initial block structure):
for any bit-word `ε` of length `h ≤ |w| - 1` (`2 ≤ |w|`) and any row `i : PairIdx w`, the `i`-th
row of `realBlockProd w ε` lies wholly in one half (`s : Bool`) and coincides in that half with
the `i`-th state row of a single length-`h` snake product `snakeProd w δ`. -/
theorem realBlockProd_row_dichotomy {w : List Bool} (hw : 2 ≤ w.length) {ε : List Bool}
    (hε : ε.length ≤ w.length - 1) (i : PairIdx w) :
    ∃ (s : Bool) (δ : List Bool), δ.length = ε.length ∧
      let j : StateIdx w := i.elim id id
      (∀ k : StateIdx w,
        realBlockProd w ε i (Sum.inl k) = if !s then snakeProd w δ j k else 0) ∧
      (∀ k : StateIdx w,
        realBlockProd w ε i (Sum.inr k) = if s then snakeProd w δ j k else 0) := by
  induction ε using List.reverseRecOn with
  | nil =>
    cases i with
    | inl j => refine ⟨false, [], rfl, ?_, ?_⟩ <;> intro k <;> simp [Matrix.one_apply]
    | inr j => refine ⟨true, [], rfl, ?_, ?_⟩ <;> intro k <;> simp [Matrix.one_apply]
  | append_singleton ε' b ih =>
    have hε'_lt : ε'.length < w.length - 1 := by simp at hε; omega
    obtain ⟨s, δ, hδlen, hL, hR⟩ := ih hε'_lt.le
    set j : StateIdx w := i.elim id id
    have hδ_lt : δ.length < w.length - 1 := hδlen ▸ hε'_lt
    have hstep_BC : ∀ k : StateIdx w,
        (∑ r : StateIdx w, snakeProd w δ j r * realMatB w r k) =
          (if !(j.1.testBit δ.length) then snakeProd w (δ ++ [j.1.testBit δ.length]) j k else 0) ∧
        (∑ r : StateIdx w, snakeProd w δ j r * realMatC w r k) =
          (if j.1.testBit δ.length then snakeProd w (δ ++ [j.1.testBit δ.length]) j k else 0) := by
      intro k
      have hB : (∑ r : StateIdx w, snakeProd w δ j r * realMatB w r k) =
          snakeProd w (δ ++ [false]) j k := by
        rw [snakeProd_append, snakeProd_singleton, snakeFactor_false, Matrix.mul_apply]
      have hC : (∑ r : StateIdx w, snakeProd w δ j r * realMatC w r k) =
          snakeProd w (δ ++ [true]) j k := by
        rw [snakeProd_append, snakeProd_singleton, snakeFactor_true, Matrix.mul_apply]
      rw [hB, hC]
      cases hbit : j.1.testBit δ.length
      · exact ⟨by simp, by
          simpa only [Bool.false_eq_true, ↓reduceIte] using
            snakeProd_mul_snakeFactor_row_eq_zero hw hδ_lt j true (by simp [hbit]) k⟩
      · exact ⟨by
          simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] using
            snakeProd_mul_snakeFactor_row_eq_zero hw hδ_lt j false (by simp [hbit]) k, by simp⟩
    have hstep_A : ∀ k : StateIdx w,
        (∑ r : StateIdx w, snakeProd w δ j r * realMatA w r k) =
          snakeProd w (δ ++ [j.1.testBit δ.length]) j k := fun k ↦ by
      simp_rw [realMatA_eq_add, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
        (hstep_BC k).1, (hstep_BC k).2]
      cases j.1.testBit δ.length <;> simp
    have hmul : ∀ c : PairIdx w, realBlockProd w (ε' ++ [b]) i c =
        (∑ r : StateIdx w, realBlockProd w ε' i (Sum.inl r) * realBlockD w b (Sum.inl r) c) +
        (∑ r : StateIdx w, realBlockProd w ε' i (Sum.inr r) * realBlockD w b (Sum.inr r) c) :=
      fun c ↦ by rw [realBlockProd_append, realBlockProd_singleton, Matrix.mul_apply,
        Fintype.sum_sum_type]
    cases b <;> cases s
    · refine ⟨false, δ ++ [j.1.testBit δ.length], by simp [hδlen], ?_, ?_⟩ <;>
        intro k <;> rw [hmul] <;> simp [hL, hR, hstep_A]
    · refine ⟨j.1.testBit δ.length, δ ++ [j.1.testBit δ.length], by simp [hδlen], ?_, ?_⟩ <;>
        intro k <;> rw [hmul] <;> simp [hL, hR, (hstep_BC k).1, (hstep_BC k).2]
    · refine ⟨j.1.testBit δ.length, δ ++ [j.1.testBit δ.length], by simp [hδlen], ?_, ?_⟩ <;>
        intro k <;> rw [hmul] <;> simp [hL, hR, (hstep_BC k).1, (hstep_BC k).2]
    · refine ⟨true, δ ++ [j.1.testBit δ.length], by simp [hδlen], ?_, ?_⟩ <;>
        intro k <;> rw [hmul] <;> simp [hL, hR, hstep_A]

/-- At exact length `|ε| = |w| - 1`, every row of `realBlockProd w ε` is constant `1 / 2^(|w|-1)`
on one half and `0` on the other half. -/
theorem realBlockProd_row_uniform {w : List Bool} (hw : 2 ≤ w.length) {ε : List Bool}
    (hε : ε.length = w.length - 1) (i : PairIdx w) :
    ∃ s : Bool,
      (∀ k : StateIdx w,
        realBlockProd w ε i (Sum.inl k) = if !s then (1 : ℝ) / 2 ^ (w.length - 1) else 0) ∧
      (∀ k : StateIdx w,
        realBlockProd w ε i (Sum.inr k) = if s then (1 : ℝ) / 2 ^ (w.length - 1) else 0) := by
  obtain ⟨s, δ, hδlen, hL, hR⟩ := realBlockProd_row_dichotomy hw hε.le i
  have hδ : w.length - 1 ≤ δ.length := by omega
  set j : StateIdx w := i.elim id id
  have hrowsum := realBlockProd_rowSum hw ε i
  have hpos : j.1 = binWordVal (δ.take (w.length - 1)).reverse := by
    by_contra hne
    have h0 : ∀ k : StateIdx w, snakeProd w δ j k = 0 := fun k ↦ by
      rw [snakeProd_apply_of_le hw hδ j k, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    rw [Fintype.sum_sum_type] at hrowsum; simp [hL, hR, h0] at hrowsum
  refine ⟨s, ?_, ?_⟩ <;> intro k <;>
    simp [hL k, hR k, snakeProd_apply_of_le hw hδ j k, hpos, hδlen, hε]

/-! ### 3. Digit-window products `charLambdaProd` and vector recurrence -/

/-- `m`-step digit-window matrix product `D_t(θ) D_{⌊t/2⌋}(θ) ⋯ D_{⌊t/2^(m-1)⌋}(θ)`. -/
noncomputable def charLambdaProd (w : List Bool) (t m : ℕ) (θ : ℝ) :
    Matrix (PairIdx w) (PairIdx w) ℂ :=
  ((List.range m).map (fun r ↦ charBlockD w (t / 2 ^ r) θ)).prod

theorem charLambdaProd_def (w : List Bool) (t m : ℕ) (θ : ℝ) :
    charLambdaProd w t m θ =
      ((List.range m).map (fun r ↦ charBlockD w (t / 2 ^ r) θ)).prod := rfl
@[simp, grind =] theorem charLambdaProd_zero_steps (w : List Bool) (t : ℕ) (θ : ℝ) :
    charLambdaProd w t 0 θ = 1 := rfl
theorem charLambdaProd_succ (w : List Bool) (t m : ℕ) (θ : ℝ) :
    charLambdaProd w t (m + 1) θ = charBlockD w t θ * charLambdaProd w (t / 2) m θ := by
  rw [charLambdaProd_def, charLambdaProd_def, List.range_succ_eq_map, List.map_cons,
    List.prod_cons, List.map_map]
  simp only [pow_zero, Nat.div_one]
  congr 2; refine List.map_congr_left fun r _ ↦ ?_
  simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]

/-- Unrolling any paired recurrence `v s = D_s(θ) v (⌊s/2⌋)` for `m` steps gives
`v t = charLambdaProd w t m θ *ᵥ v (t / 2 ^ m)`. -/
theorem vec_eq_charLambdaProd_mulVec {w : List Bool} {θ : ℝ} {v : ℕ → PairIdx w → ℂ}
    (hv : ∀ s, v s = charBlockD w s θ *ᵥ v (s / 2)) (t m : ℕ) :
    v t = charLambdaProd w t m θ *ᵥ v (t / 2 ^ m) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [charLambdaProd_succ, ← Matrix.mulVec_mulVec,
      show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ'], ← Nat.div_div_eq_div_mul,
      ← ih (t / 2), ← hv t]

/-- When `t < 2 ^ m`, unrolling the paired recurrence terminates at `v 0`. -/
theorem vec_eq_charLambdaProd_mulVec_zero {w : List Bool} {θ : ℝ} {v : ℕ → PairIdx w → ℂ}
    (hv : ∀ s, v s = charBlockD w s θ *ᵥ v (s / 2)) {t m : ℕ} (htm : t < 2 ^ m) :
    v t = charLambdaProd w t m θ *ᵥ v 0 := by
  rw [vec_eq_charLambdaProd_mulVec hv t m, Nat.div_eq_of_lt htm]

/-! ### 4. Computable integer-exponential lists for block matrix products -/

private def stepPhiFast (w : List Bool) (t n : ℕ) : ℤ :=
  (if (n + t) % 2 ^ w.length = binWordVal w then 1 else 0) -
    (if n % 2 ^ w.length = binWordVal w then 1 else 0)

private def allPairIdx (w : List Bool) : List (PairIdx w) :=
  (List.finRange (2 ^ (w.length - 1))).map Sum.inl ++
    (List.finRange (2 ^ (w.length - 1))).map Sum.inr

private lemma sum_map_allPairIdx {α : Type*} [AddCommMonoid α] (w : List Bool) (f : PairIdx w → α) :
    ((allPairIdx w).map f).sum = ∑ q : PairIdx w, f q := by
  rw [allPairIdx, List.map_append, List.sum_append, List.map_map, List.map_map,
    Fintype.sum_sum_type, Fin.sum_univ_def, Fin.sum_univ_def]
  rfl

private noncomputable def evalExpList (θ : ℝ) (L : List ℤ) : ℂ :=
  (L.map fun a : ℤ ↦ expI ((a : ℝ) * θ)).sum

private lemma evalExpList_append (θ : ℝ) (L₁ L₂ : List ℤ) :
    evalExpList θ (L₁ ++ L₂) = evalExpList θ L₁ + evalExpList θ L₂ := by simp [evalExpList]

private lemma evalExpList_zero (L : List ℤ) : evalExpList 0 L = (L.length : ℂ) := by
  induction L with
  | nil => simp [evalExpList]
  | cons a L ih =>
    simp only [evalExpList, List.map_cons, List.sum_cons, mul_zero, expI_zero, List.length_cons,
      Nat.cast_add, Nat.cast_one] at ih ⊢
    rw [ih]; ring

private lemma norm_evalExpList_le (θ : ℝ) (L : List ℤ) : ‖evalExpList θ L‖ ≤ L.length := by
  induction L with
  | nil => simp [evalExpList]
  | cons a L ih =>
    simp only [evalExpList, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at ih ⊢
    exact (norm_add_le _ _).trans (by rw [norm_expI]; linarith)

private lemma norm_expI_mul_evalExpList_add_le {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    {L₁ L₂ : List ℤ} (hlen : L₁.length = L₂.length) :
    ‖expI (-θ) * evalExpList θ L₁ + evalExpList θ L₂‖ +
      ‖evalExpList θ L₁ + evalExpList θ L₂‖ ≤ (L₁.length : ℝ) * (4 - θ ^ 2 / Real.pi ^ 2) := by
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all [evalExpList]
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b L₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h1 : expI (-θ) * evalExpList θ (a :: L₁) + evalExpList θ (b :: L₂) =
          (expI (((a - 1 : ℤ) : ℝ) * θ) + expI ((b : ℝ) * θ)) +
            (expI (-θ) * evalExpList θ L₁ + evalExpList θ L₂) := by
        simp only [evalExpList, List.map_cons, List.sum_cons, mul_add]
        rw [← expI_add, show -θ + (a : ℝ) * θ = ((a - 1 : ℤ) : ℝ) * θ by push_cast; ring]; ring
      have h2 : evalExpList θ (a :: L₁) + evalExpList θ (b :: L₂) =
          (expI ((a : ℝ) * θ) + expI ((b : ℝ) * θ)) + (evalExpList θ L₁ + evalExpList θ L₂) := by
        simp only [evalExpList, List.map_cons, List.sum_cons]; ring
      have ht1 := norm_add_le (expI (((a - 1 : ℤ) : ℝ) * θ) + expI ((b : ℝ) * θ))
        (expI (-θ) * evalExpList θ L₁ + evalExpList θ L₂)
      have ht2 := norm_add_le (expI ((a : ℝ) * θ) + expI ((b : ℝ) * θ))
        (evalExpList θ L₁ + evalExpList θ L₂)
      rw [h1, h2, List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [norm_expI_pair_le hθ a b, ih hlen]

private def expListD (w : List Bool) (r : ℕ) (i q : PairIdx w) : List ℤ :=
  let rowA (t : ℕ) (j k : StateIdx w) : List ℤ :=
    (if k.1 = j.1 / 2 then [stepPhiFast w t j.1] else []) ++
    (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then [stepPhiFast w t (j.1 + 2 ^ (w.length - 1))]
      else [])
  let rowB (t : ℕ) (j k : StateIdx w) : List ℤ := if j.1 % 2 = 0 then rowA t j k else []
  let rowC (t : ℕ) (j k : StateIdx w) : List ℤ := if j.1 % 2 = 1 then rowA t j k else []
  if r % 2 = 0 then
    match i, q with
    | Sum.inl j, Sum.inl k => rowA r j k | Sum.inl _, Sum.inr _ => []
    | Sum.inr j, Sum.inl k => rowB (r + 1) j k | Sum.inr j, Sum.inr k => rowC (r + 1) j k
  else
    match i, q with
    | Sum.inl j, Sum.inl k => rowB r j k | Sum.inl j, Sum.inr k => rowC r j k
    | Sum.inr _, Sum.inl _ => [] | Sum.inr j, Sum.inr k => rowA (r + 1) j k

private def expListProd (w : List Bool) : List ℕ → PairIdx w → PairIdx w → List ℤ
  | [], i, k => if i = k then [0] else []
  | r :: rs, i, k =>
    (allPairIdx w).flatMap fun q ↦
      (expListD w r i q).flatMap fun a ↦ (expListProd w rs q k).map (a + ·)

private lemma charBlockD_apply_eq_evalExpList (w : List Bool) (r : ℕ) (θ : ℝ) (i q : PairIdx w) :
    charBlockD w r θ i q = (1 / 2 : ℂ) * evalExpList θ (expListD w r i q) := by
  have hA : ∀ t j k, charMatA w t θ j k = (1 / 2 : ℂ) *
      evalExpList θ ((if k.1 = j.1 / 2 then [stepPhiFast w t j.1] else []) ++
        (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then
          [stepPhiFast w t (j.1 + 2 ^ (w.length - 1))] else [])) := fun t j k ↦ by
    rw [charMatA_def, evalExpList_append]
    split_ifs <;> simp [evalExpList, stepPhiFast, ← stepPhi_eq_indicator_sub, mul_add]
  have hB : ∀ t j k, charMatB w t θ j k = (1 / 2 : ℂ) *
      evalExpList θ (if j.1 % 2 = 0 then
        (if k.1 = j.1 / 2 then [stepPhiFast w t j.1] else []) ++
        (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then
          [stepPhiFast w t (j.1 + 2 ^ (w.length - 1))] else []) else []) := fun t j k ↦ by
    rw [charMatB_def]
    by_cases hj : j.1 % 2 = 0
    · simp only [hj, ↓reduceIte]; exact hA t j k
    · simp only [hj, ↓reduceIte]; simp [evalExpList]
  have hC : ∀ t j k, charMatC w t θ j k = (1 / 2 : ℂ) *
      evalExpList θ (if j.1 % 2 = 1 then
        (if k.1 = j.1 / 2 then [stepPhiFast w t j.1] else []) ++
        (if k.1 = j.1 / 2 + 2 ^ (w.length - 2) then
          [stepPhiFast w t (j.1 + 2 ^ (w.length - 1))] else []) else []) := fun t j k ↦ by
    rw [charMatC_def]
    by_cases hj : j.1 % 2 = 1
    · simp only [hj, ↓reduceIte]; exact hA t j k
    · simp only [hj, ↓reduceIte]; simp [evalExpList]
  rw [charBlockD_def]; unfold expListD
  split_ifs with hr <;> cases i <;> cases q
  all_goals dsimp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
  all_goals first | exact hA _ _ _ | exact hB _ _ _ | exact hC _ _ _ | simp [evalExpList]

private lemma charBlockProd_apply_eq_evalExpList (w : List Bool) (rs : List ℕ) (θ : ℝ)
    (i k : PairIdx w) :
    ((rs.map (fun r ↦ charBlockD w r θ)).prod) i k =
      ((1 : ℂ) / 2 ^ rs.length) * evalExpList θ (expListProd w rs i k) := by
  have heval_mul : ∀ (A B : List ℤ),
      evalExpList θ (A.flatMap fun a ↦ B.map (a + ·)) = evalExpList θ A * evalExpList θ B := by
    intro A B
    have hB : ∀ a : ℤ, evalExpList θ (B.map (a + ·)) = expI ((a : ℝ) * θ) * evalExpList θ B := by
      intro a; induction B with
      | nil => simp [evalExpList]
      | cons b B ihB =>
        simp only [List.map_cons, evalExpList, List.sum_cons, mul_add] at ihB ⊢
        rw [ihB, ← expI_add]; congr 2; push_cast; ring
    induction A with
    | nil => simp [evalExpList]
    | cons a A ihA =>
      rw [List.flatMap_cons, evalExpList_append, ihA, hB a]; simp [evalExpList, add_mul]
  induction rs generalizing i with
  | nil =>
    dsimp only [expListProd]; split_ifs with h
    · subst h; simp [evalExpList]
    · simp [Matrix.one_apply_ne h, evalExpList]
  | cons r rs ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.length_cons, expListProd]
    have hflat : ∀ (qs : List (PairIdx w)),
        evalExpList θ (qs.flatMap fun q ↦
          (expListD w r i q).flatMap fun a ↦ (expListProd w rs q k).map (a + ·)) =
          (qs.map fun q ↦ evalExpList θ (expListD w r i q) *
            evalExpList θ (expListProd w rs q k)).sum := fun qs ↦ by
      induction qs with
      | nil => simp [evalExpList]
      | cons q qs ihq =>
        rw [List.flatMap_cons, evalExpList_append, heval_mul, ihq, List.map_cons, List.sum_cons]
    rw [hflat, sum_map_allPairIdx, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [charBlockD_apply_eq_evalExpList w r θ i q, ih q, pow_succ]; ring

private lemma length_expListProd (w : List Bool) (rs : List ℕ) (i k : PairIdx w) :
    ((expListProd w rs i k).length : ℝ) =
      2 ^ rs.length * realBlockProd w (rs.map (fun r ↦ r % 2 == 1)) i k := by
  have hprod0 : ∀ ls : List ℕ, (ls.map (fun r ↦ charBlockD w r 0)).prod =
      (realBlockProd w (ls.map (fun r ↦ r % 2 == 1))).map Complex.ofReal := fun ls ↦ by
    induction ls with
    | nil => ext a b; simp [Matrix.one_apply, apply_ite Complex.ofReal]
    | cons r ls ihr =>
      rw [List.map_cons, List.prod_cons, List.map_cons, realBlockProd_cons, ihr, charBlockD_zero]
      ext a b; simp [Matrix.mul_apply]
  have h0 := charBlockProd_apply_eq_evalExpList w rs 0 i k
  rw [evalExpList_zero, hprod0 rs, Matrix.map_apply] at h0
  have hre := congrArg Complex.re h0
  have hpow_eq : ((1 : ℂ) / 2 ^ rs.length) = (((1 : ℝ) / 2 ^ rs.length : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hpow_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.ofReal_re] at hre
  have hne : (2 : ℝ) ^ rs.length ≠ 0 := by positivity
  field_simp [hne] at hre ⊢; linarith

/-! ### 5. Contraction for `|w| = 2` (`\eqref{eq:subproduct}`) -/

private def hasAdjPair (L : List ℤ) : Bool := L.any fun a ↦ L.contains (a + 1)

private lemma exists_perm_adj_of_hasAdjPair {L : List ℤ} (h : hasAdjPair L = true) :
    ∃ (a : ℤ) (Lrem : List ℤ), L.Perm (a :: (a + 1) :: Lrem) := by
  rw [hasAdjPair, List.any_eq_true] at h
  obtain ⟨a, ha_mem, ha1_mem⟩ := h; rw [List.contains_iff_mem] at ha1_mem
  have hp1 : L.Perm (a :: L.erase a) := List.perm_cons_erase ha_mem
  have ha1_er : a + 1 ∈ L.erase a := (List.mem_erase_of_ne (by omega)).mpr ha1_mem
  have hp2 : (L.erase a).Perm ((a + 1) :: (L.erase a).erase (a + 1)) :=
    List.perm_cons_erase ha1_er
  exact ⟨a, (L.erase a).erase (a + 1), hp1.trans (hp2.cons a)⟩

private lemma length_two_hasAdjPair :
    ∀ (w₀ w₁ τ₂ τ₃ τ₄ : Bool) (i : PairIdx [w₀, w₁]),
      (allPairIdx [w₀, w₁]).any (fun k ↦
        hasAdjPair (expListProd [w₀, w₁]
          [binWordVal [false, true], binWordVal [τ₂, false],
            binWordVal [τ₃, τ₂], binWordVal [τ₄, τ₃]] i k)) = true := by decide

/-- For `|w| = 2`, every 4-factor subproduct `D_{[01]_2} D_{[τ₂0]_2} D_{[τ₃τ₂]_2} D_{[τ₄τ₃]_2}`
satisfies `\eqref{eq:subproduct}`: its row-sum norm is at most `1 - θ^2 / (16 π^2)`. -/
theorem matInfNorm_subproduct_length_two {w : List Bool} (hw : w.length = 2)
    (τ₂ τ₃ τ₄ : Bool) {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    matInfNorm
      (charBlockD w (binWordVal [false, true]) θ * charBlockD w (binWordVal [τ₂, false]) θ *
        charBlockD w (binWordVal [τ₃, τ₂]) θ * charBlockD w (binWordVal [τ₄, τ₃]) θ) ≤
      1 - θ ^ 2 / (16 * Real.pi ^ 2) := by
  match w, hw with
  | [w₀, w₁], _ =>
    have hpi : 0 < Real.pi := Real.pi_pos
    have hB0 : 0 ≤ 1 - θ ^ 2 / (16 * Real.pi ^ 2) := by
      have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ, abs_le.mpr hθ]
      have hdiv : θ ^ 2 / (16 * Real.pi ^ 2) ≤ 1 / 16 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    set rs : List ℕ :=
      [binWordVal [false, true], binWordVal [τ₂, false], binWordVal [τ₃, τ₂], binWordVal [τ₄, τ₃]]
    set M := (rs.map (fun r ↦ charBlockD [w₀, w₁] r θ)).prod
    have hprod_eq : charBlockD [w₀, w₁] (binWordVal [false, true]) θ *
        charBlockD [w₀, w₁] (binWordVal [τ₂, false]) θ *
        charBlockD [w₀, w₁] (binWordVal [τ₃, τ₂]) θ *
        charBlockD [w₀, w₁] (binWordVal [τ₄, τ₃]) θ = M := by simp [M, rs, mul_assoc]
    rw [hprod_eq, matInfNorm_le_iff hB0]
    intro i
    obtain ⟨k₀, _, hk₀_adj⟩ := List.any_eq_true.mp (length_two_hasAdjPair w₀ w₁ τ₂ τ₃ τ₄ i)
    obtain ⟨a, Lrem, hperm⟩ := exists_perm_adj_of_hasAdjPair hk₀_adj
    have hpair_le : ‖expI ((a : ℝ) * θ) + expI (((a + 1 : ℤ) : ℝ) * θ)‖ ≤
        2 - θ ^ 2 / Real.pi ^ 2 := by
      have h0 := norm_one_add_expI_pair_le hθ 0
      simp only [Int.cast_zero, zero_mul, expI_zero, zero_add, Int.cast_one, one_mul] at h0
      rw [show ‖(1 : ℂ) + 1‖ = 2 by norm_num] at h0
      have hfac : expI ((a : ℝ) * θ) + expI (((a + 1 : ℤ) : ℝ) * θ) =
          expI ((a : ℝ) * θ) * ((1 : ℂ) + expI θ) := by
        rw [mul_add, mul_one, ← expI_add]; congr 2; push_cast; ring
      rw [hfac, norm_mul, norm_expI, one_mul]; linarith
    have heval_perm : evalExpList θ (expListProd [w₀, w₁] rs i k₀) =
        (expI ((a : ℝ) * θ) + expI (((a + 1 : ℤ) : ℝ) * θ)) + evalExpList θ Lrem := by
      rw [evalExpList, (hperm.map _).sum_eq]; simp [evalExpList, add_assoc]
    have hlen_perm : ((expListProd [w₀, w₁] rs i k₀).length : ℝ) = (Lrem.length : ℝ) + 2 := by
      have := hperm.length_eq; simp only [List.length_cons] at this; exact_mod_cast this
    have hk₀_le : ‖M i k₀‖ ≤
        ((expListProd [w₀, w₁] rs i k₀).length - θ ^ 2 / Real.pi ^ 2) / 16 := by
      dsimp [M]; rw [charBlockProd_apply_eq_evalExpList, norm_mul, norm_div, norm_one, norm_pow,
        Complex.norm_ofNat, heval_perm]
      have htri := (norm_add_le _ _).trans (add_le_add hpair_le (norm_evalExpList_le θ Lrem))
      have h16 : (1 : ℝ) / (2 : ℝ) ^ rs.length = 1 / 16 := by norm_num [rs]
      rw [h16]; linarith
    have hother : ∀ k : PairIdx [w₀, w₁],
        ‖M i k‖ ≤ ((expListProd [w₀, w₁] rs i k).length : ℝ) / 16 := fun k ↦ by
      dsimp [M]; rw [charBlockProd_apply_eq_evalExpList, norm_mul, norm_div, norm_one, norm_pow,
        Complex.norm_ofNat]
      have h16 : (1 : ℝ) / (2 : ℝ) ^ rs.length = 1 / 16 := by norm_num [rs]
      rw [h16]; linarith [norm_evalExpList_le θ (expListProd [w₀, w₁] rs i k)]
    have hsum16 : (∑ k : PairIdx [w₀, w₁], ((expListProd [w₀, w₁] rs i k).length : ℝ)) = 16 := by
      simp_rw [length_expListProd]; rw [← Finset.mul_sum, realBlockProd_rowSum (by simp)]
      norm_num [rs]
    have hsplit_len :=
      Finset.add_sum_erase Finset.univ (fun k ↦ ((expListProd [w₀, w₁] rs i k).length : ℝ))
        (Finset.mem_univ k₀)
    have hsplit_norm :=
      Finset.add_sum_erase Finset.univ (fun k ↦ ‖M i k‖) (Finset.mem_univ k₀)
    have hsum_er : (∑ k ∈ Finset.univ.erase k₀, ((expListProd [w₀, w₁] rs i k).length : ℝ) / 16) =
        (∑ k ∈ Finset.univ.erase k₀, ((expListProd [w₀, w₁] rs i k).length : ℝ)) / 16 := by
      simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul]
    have hle_er := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase k₀) ↦ hother k
    have hdiv16 : θ ^ 2 / Real.pi ^ 2 / 16 = θ ^ 2 / (16 * Real.pi ^ 2) := by ring
    linarith

/-! ### 6. Contraction for `3 ≤ |w|` (`\eqref{eq:efgh_l}`, `\eqref{eq:matrix_prod_bound}`) -/

private lemma realBlockProd_const_row_step {w : List Bool} (hw : 2 ≤ w.length)
    (ε : List Bool) (i : PairIdx w) (cL cR : ℝ)
    (hL : ∀ k : StateIdx w, realBlockProd w ε i (Sum.inl k) = cL)
    (hR : ∀ k : StateIdx w, realBlockProd w ε i (Sum.inr k) = cR) (b : Bool) :
    (∀ k : StateIdx w, realBlockProd w (ε ++ [b]) i (Sum.inl k) =
      if b then cL / 2 else cL + cR / 2) ∧
    (∀ k : StateIdx w, realBlockProd w (ε ++ [b]) i (Sum.inr k) =
      if b then cL / 2 + cR else cR / 2) := by
  have hcolA : ∀ k : StateIdx w, (∑ j : StateIdx w, realMatA w j k) = 1 := fun k ↦ by
    simp_rw [realMatA_eq_add, Matrix.add_apply, Finset.sum_add_distrib,
      (colSum_realMatB_C hw k).1, (colSum_realMatB_C hw k).2]; norm_num
  constructor <;> intro k <;>
    (rw [realBlockProd_append, realBlockProd_singleton, Matrix.mul_apply, Fintype.sum_sum_type];
     cases b <;> simp [hL, hR, ← Finset.mul_sum, hcolA, (colSum_realMatB_C hw k).1,
       (colSum_realMatB_C hw k).2] <;> ring)

private lemma realBlockProd_run_const_row {w : List Bool} (hw : 2 ≤ w.length)
    {u : List Bool} (hu : u.length = w.length - 1) (bRun : Bool) (mid : ℕ) (i : PairIdx w) :
    ∃ cL cR : ℝ,
      0 ≤ cL ∧ 0 ≤ cR ∧ (if bRun then cR else cL) ≥ (1 : ℝ) / 2 ^ (w.length + 1) ∧
      (∀ k : StateIdx w,
        realBlockProd w (u ++ [true, false] ++ List.replicate mid bRun) i (Sum.inl k) = cL) ∧
      (∀ k : StateIdx w,
        realBlockProd w (u ++ [true, false] ++ List.replicate mid bRun) i (Sum.inr k) = cR) := by
  obtain ⟨s, hL0, hR0⟩ := realBlockProd_row_uniform hw hu i
  have h1 := realBlockProd_const_row_step hw u i
    (if !s then (1 : ℝ) / 2 ^ (w.length - 1) else 0)
    (if s then (1 : ℝ) / 2 ^ (w.length - 1) else 0) hL0 hR0 true
  have h2 := realBlockProd_const_row_step hw (u ++ [true]) i _ _ h1.1 h1.2 false
  simp only [↓reduceIte, Bool.false_eq_true, List.append_assoc, List.singleton_append] at h2
  have hpow : (2 : ℝ) ^ (w.length + 1) = 4 * 2 ^ (w.length - 1) := by
    rw [show w.length + 1 = (w.length - 1) + 2 by omega, pow_add]; ring
  have hbase : ∃ cL cR : ℝ,
      (1 : ℝ) / 2 ^ (w.length + 1) ≤ cL ∧ (1 : ℝ) / 2 ^ (w.length + 1) ≤ cR ∧
      (∀ k : StateIdx w, realBlockProd w (u ++ [true, false]) i (Sum.inl k) = cL) ∧
      (∀ k : StateIdx w, realBlockProd w (u ++ [true, false]) i (Sum.inr k) = cR) := by
    cases s <;> (refine ⟨_, _, ?_, ?_, h2.1, h2.2⟩ <;> (simp [hpow]; field_simp; norm_num))
  obtain ⟨cL₀, cR₀, hcL₀, hcR₀, hL_init, hR_init⟩ := hbase
  have hpos : (0 : ℝ) ≤ (1 : ℝ) / 2 ^ (w.length + 1) := by positivity
  induction mid with
  | zero =>
    refine ⟨cL₀, cR₀, hpos.trans hcL₀, hpos.trans hcR₀, ?_, by simpa using hL_init,
      by simpa using hR_init⟩
    cases bRun
    · exact hcL₀
    · exact hcR₀
  | succ mid ih =>
    obtain ⟨cL, cR, hcL0, hcR0, hlb, hL, hR⟩ := ih
    rw [List.replicate_succ', ← List.append_assoc]
    have hst := realBlockProd_const_row_step hw _ i cL cR hL hR bRun
    cases bRun
    · simp only [Bool.false_eq_true, ↓reduceIte] at hst hlb ⊢
      exact ⟨cL + cR / 2, cR / 2, by linarith, by linarith, by linarith, hst.1, hst.2⟩
    · simp only [↓reduceIte] at hst hlb ⊢
      exact ⟨cL / 2, cL / 2 + cR, by linarith, by linarith, by linarith, hst.1, hst.2⟩

private lemma pair_expList_four_case {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi)
    {M : ℕ} {L₀ L₁ : List ℤ} (h0 : L₀.length = M) (h1 : L₁.length = M)
    {a b c d : ℤ} (hcases :
      (a = -1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 0 ∧ d = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = -1 ∧ d = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = -1)) :
    ‖expI ((a : ℝ) * θ) * evalExpList θ L₀ + expI ((b : ℝ) * θ) * evalExpList θ L₁‖ +
      ‖expI ((c : ℝ) * θ) * evalExpList θ L₀ + expI ((d : ℝ) * θ) * evalExpList θ L₁‖ ≤
      (M : ℝ) * (4 - θ ^ 2 / Real.pi ^ 2) := by
  have hb01 := norm_expI_mul_evalExpList_add_le hθ (h0.trans h1.symm)
  have hb10 := norm_expI_mul_evalExpList_add_le hθ (h1.trans h0.symm)
  rw [h0] at hb01; rw [h1] at hb10
  rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simpa using hb01
  · simpa [add_comm] using hb10
  · rw [add_comm]; simpa using hb01
  · rw [add_comm]; simpa [add_comm] using hb10

private lemma rowSum_mul_charMatA_le {w : List Bool} (hw : 3 ≤ w.length) {r : ℕ}
    (hr_even : r % 2 = 0) (hr_mod : r % 2 ^ (w.length - 1) ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) (N M : ℕ) (L : StateIdx w → List ℤ)
    (hL : ∀ q : StateIdx w, (L q).length = M) :
    (∑ k : StateIdx w,
      ‖∑ q : StateIdx w, (((1 : ℂ) / 2 ^ N) * evalExpList θ (L q)) * charMatA w r θ q k‖) ≤
      ((2 ^ (w.length - 1) * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ N := by
  set W := binWordVal w; have hW_lt : W < 2 ^ w.length := binWordVal_lt_two_pow w
  have hpow1 : 2 ^ (w.length - 1) = 2 * 2 ^ (w.length - 2) := by
    rw [mul_comm, ← pow_succ, show w.length - 2 + 1 = w.length - 1 by omega]
  have hpow0 : 2 ^ w.length = 2 * 2 ^ (w.length - 1) := by
    rw [mul_comm, ← pow_succ, show w.length - 1 + 1 = w.length by omega]
  have hH_pos : 1 ≤ 2 ^ (w.length - 2) := Nat.one_le_two_pow
  set k0v := (W % 2 ^ (w.length - 1)) / 2
  have hk0_lt : k0v < 2 ^ (w.length - 2) := by
    have := Nat.mod_lt W (Nat.two_pow_pos (w.length - 1)); omega
  let k₀ : StateIdx w := ⟨k0v, by omega⟩
  let k₁ : StateIdx w := ⟨k0v + 2 ^ (w.length - 2), by omega⟩
  let q₀ : StateIdx w := ⟨2 * k0v, by omega⟩; let q₁ : StateIdx w := ⟨2 * k0v + 1, by omega⟩
  have hk_ne : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [q₀, q₁] at this; omega
  have hphi : ∀ x : ℕ, x < 2 ^ w.length → (x % 2 ^ (w.length - 1)) / 2 = k0v →
      stepPhi w r x = if x = W then -1 else 0 := fun x hx_lt hx_half ↦ by
    rw [stepPhi_eq_indicator_sub, Nat.mod_eq_of_lt hx_lt]
    have hne : (x + r) % 2 ^ w.length ≠ W := fun heq ↦ by
      have h2 : 2 ∣ 2 ^ w.length := dvd_pow_self 2 (by omega)
      have h2p : 2 ∣ 2 ^ (w.length - 1) := dvd_pow_self 2 (by omega)
      have hdp : 2 ^ (w.length - 1) ∣ 2 ^ w.length := Nat.pow_dvd_pow 2 (by omega)
      have hmod2 : (x + r) % 2 = W % 2 := by
        have := congrArg (· % 2) heq; rwa [Nat.mod_mod_of_dvd _ h2] at this
      have hx_par : x % 2 = W % 2 := by rw [Nat.add_mod, hr_even] at hmod2; omega
      have hmp : (x + r) % 2 ^ (w.length - 1) = W % 2 ^ (w.length - 1) := by
        have := congrArg (· % 2 ^ (w.length - 1)) heq; rwa [Nat.mod_mod_of_dvd _ hdp] at this
      have hxm : x % 2 ^ (w.length - 1) = W % 2 ^ (w.length - 1) := by
        have hxp : (x % 2 ^ (w.length - 1)) % 2 = (W % 2 ^ (w.length - 1)) % 2 := by
          rw [Nat.mod_mod_of_dvd _ h2p, Nat.mod_mod_of_dvd _ h2p, hx_par]
        omega
      apply hr_mod; rw [Nat.add_mod, hxm] at hmp
      have h1 := Nat.mod_lt W (Nat.two_pow_pos (w.length - 1))
      have h2' := Nat.mod_lt r (Nat.two_pow_pos (w.length - 1))
      by_cases hlt : W % 2 ^ (w.length - 1) + r % 2 ^ (w.length - 1) < 2 ^ (w.length - 1)
      · rw [Nat.mod_eq_of_lt hlt] at hmp; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmp; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]; split_ifs <;> norm_num
  let u : StateIdx w → ℂ := fun q ↦ ((1 : ℂ) / 2 ^ N) * evalExpList θ (L q)
  have hsum_k0 : (∑ q : StateIdx w, u q * charMatA w r θ q k₀) = ((1 : ℂ) / 2 ^ (N + 1)) *
      (expI ((stepPhi w r q₀.1 : ℝ) * θ) * evalExpList θ (L q₀) +
       expI ((stepPhi w r q₁.1 : ℝ) * θ) * evalExpList θ (L q₁)) := by
    rw [← Finset.sum_subset (Finset.subset_univ {q₀, q₁}), Finset.sum_pair hq_ne,
      charMatA_apply_div_two w r θ q₀ k₀ (by dsimp [k₀, q₀]; omega),
      charMatA_apply_div_two w r θ q₁ k₀ (by dsimp [k₀, q₁]; omega)]
    · dsimp [u]; rw [pow_succ]; ring
    · intro q _ hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have h0 : charMatA w r θ q k₀ = 0 := charMatA_apply_of_ne w r θ q k₀
        (fun h ↦ hq.1 (Fin.ext (by
          have h1 : q.1 ≠ 2 * k0v + 1 := fun h' ↦ hq.2 (Fin.ext h')
          dsimp [k₀, q₀] at h ⊢; omega))) (by dsimp [k₀]; omega)
      rw [h0, mul_zero]
  have hsum_k1 : (∑ q : StateIdx w, u q * charMatA w r θ q k₁) = ((1 : ℂ) / 2 ^ (N + 1)) *
      (expI ((stepPhi w r (q₀.1 + 2 ^ (w.length - 1)) : ℝ) * θ) * evalExpList θ (L q₀) +
       expI ((stepPhi w r (q₁.1 + 2 ^ (w.length - 1)) : ℝ) * θ) * evalExpList θ (L q₁)) := by
    rw [← Finset.sum_subset (Finset.subset_univ {q₀, q₁}), Finset.sum_pair hq_ne,
      charMatA_apply_div_two_add w r θ q₀ k₁ (by dsimp [k₁, q₀]; omega),
      charMatA_apply_div_two_add w r θ q₁ k₁ (by dsimp [k₁, q₁]; omega)]
    · dsimp [u]; rw [pow_succ]; ring
    · intro q _ hq; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      have h0 : charMatA w r θ q k₁ = 0 := charMatA_apply_of_ne w r θ q k₁
        (by dsimp [k₁]; have := q.2; omega)
        (fun h ↦ hq.1 (Fin.ext (by
          have h1 : q.1 ≠ 2 * k0v + 1 := fun h' ↦ hq.2 (Fin.ext h')
          dsimp [k₁, q₀] at h ⊢; omega)))
      rw [h0, mul_zero]
  have hcases : (stepPhi w r q₀.1 = -1 ∧ stepPhi w r q₁.1 = 0 ∧
      stepPhi w r (q₀.1 + 2 ^ (w.length - 1)) = 0 ∧ stepPhi w r (q₁.1 + 2 ^ (w.length - 1)) = 0) ∨
      (stepPhi w r q₀.1 = 0 ∧ stepPhi w r q₁.1 = -1 ∧
      stepPhi w r (q₀.1 + 2 ^ (w.length - 1)) = 0 ∧ stepPhi w r (q₁.1 + 2 ^ (w.length - 1)) = 0) ∨
      (stepPhi w r q₀.1 = 0 ∧ stepPhi w r q₁.1 = 0 ∧
      stepPhi w r (q₀.1 + 2 ^ (w.length - 1)) = -1 ∧ stepPhi w r (q₁.1 + 2 ^ (w.length - 1)) = 0) ∨
      (stepPhi w r q₀.1 = 0 ∧ stepPhi w r q₁.1 = 0 ∧
      stepPhi w r (q₀.1 + 2 ^ (w.length - 1)) = 0 ∧
      stepPhi w r (q₁.1 + 2 ^ (w.length - 1)) = -1) := by
    have hp00 := hphi q₀.1 (by dsimp [q₀]; omega) (by rw [Nat.mod_eq_of_lt q₀.2]; dsimp [q₀]; omega)
    have hp10 := hphi q₁.1 (by dsimp [q₁]; omega) (by rw [Nat.mod_eq_of_lt q₁.2]; dsimp [q₁]; omega)
    have hp01 := hphi (q₀.1 + 2 ^ (w.length - 1)) (by dsimp [q₀]; omega)
      (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt q₀.2]; dsimp [q₀]; omega)
    have hp11 := hphi (q₁.1 + 2 ^ (w.length - 1)) (by dsimp [q₁]; omega)
      (by rw [Nat.add_mod_right, Nat.mod_eq_of_lt q₁.2]; dsimp [q₁]; omega)
    have h2p : 2 ∣ 2 ^ (w.length - 1) := dvd_pow_self 2 (by omega)
    rw [hp00, hp10, hp01, hp11]
    by_cases hhi : W < 2 ^ (w.length - 1)
    · have hWm : W % 2 ^ (w.length - 1) = W := Nat.mod_eq_of_lt hhi
      by_cases hp : W % 2 = 0
      · left; refine ⟨by simp [show q₀.1 = W by dsimp [q₀, k0v]; omega],
          by simp [show q₁.1 ≠ W by dsimp [q₁]; omega],
          by simp [show q₀.1 + 2 ^ (w.length - 1) ≠ W by omega],
          by simp [show q₁.1 + 2 ^ (w.length - 1) ≠ W by omega]⟩
      · right; left; refine ⟨by simp [show q₀.1 ≠ W by dsimp [q₀]; omega],
          by simp [show q₁.1 = W by dsimp [q₁, k0v]; omega],
          by simp [show q₀.1 + 2 ^ (w.length - 1) ≠ W by omega],
          by simp [show q₁.1 + 2 ^ (w.length - 1) ≠ W by omega]⟩
    · have hWm : W % 2 ^ (w.length - 1) = W - 2 ^ (w.length - 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases hp : W % 2 = 0
      · right; right; left; refine ⟨by simp [show q₀.1 ≠ W by have := q₀.2; omega],
          by simp [show q₁.1 ≠ W by have := q₁.2; omega],
          by simp [show q₀.1 + 2 ^ (w.length - 1) = W by dsimp [q₀, k0v]; omega],
          by simp [show q₁.1 + 2 ^ (w.length - 1) ≠ W by dsimp [q₀, q₁, k0v]; omega]⟩
      · right; right; right; refine ⟨by simp [show q₀.1 ≠ W by have := q₀.2; omega],
          by simp [show q₁.1 ≠ W by have := q₁.2; omega],
          by simp [show q₀.1 + 2 ^ (w.length - 1) ≠ W by dsimp [q₀, k0v]; omega],
          by simp [show q₁.1 + 2 ^ (w.length - 1) = W by dsimp [q₁, k0v]; omega]⟩
  have hpair_k : ‖∑ q : StateIdx w, u q * charMatA w r θ q k₀‖ +
      ‖∑ q : StateIdx w, u q * charMatA w r θ q k₁‖ ≤
      ((2 * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ N := by
    have hcore := pair_expList_four_case hθ (hL q₀) (hL q₁) hcases
    rw [hsum_k0, hsum_k1, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat,
      ← mul_add, pow_succ]
    calc (1 : ℝ) / (2 ^ N * 2) * _
        ≤ (1 : ℝ) / (2 ^ N * 2) * ((M : ℝ) * (4 - θ ^ 2 / Real.pi ^ 2)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = ((2 * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ N := by ring
  have hcol_norm : ∀ k : StateIdx w, (∑ q : StateIdx w, ‖charMatA w r θ q k‖) = 1 := fun k ↦ by
    have heq : ∀ q, ‖charMatA w r θ q k‖ = realMatA w q k := fun q ↦ by
      rw [charMatA_def, realMatA_def]
      by_cases h1 : k.1 = q.1 / 2
      · simp [h1, norm_expI]
      · by_cases h2 : k.1 = q.1 / 2 + 2 ^ (w.length - 2) <;> simp [h1, h2, norm_expI]
    simp_rw [heq, realMatA_eq_add, Matrix.add_apply, Finset.sum_add_distrib,
      (colSum_realMatB_C (by omega) k).1, (colSum_realMatB_C (by omega) k).2]; norm_num
  have hother : ∀ k : StateIdx w, ‖∑ q : StateIdx w, u q * charMatA w r θ q k‖ ≤ (M : ℝ) / 2 ^ N :=
    fun k ↦ by
      calc ‖∑ q : StateIdx w, u q * charMatA w r θ q k‖
          ≤ ∑ q : StateIdx w, ‖u q‖ * ‖charMatA w r θ q k‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ norm_mul_le _ _)
        _ ≤ ∑ q : StateIdx w, ((M : ℝ) / 2 ^ N) * ‖charMatA w r θ q k‖ :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_right (by
              dsimp [u]; rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_ofNat, one_div,
                inv_mul_eq_div]
              exact div_le_div_of_nonneg_right (hL q ▸ norm_evalExpList_le θ (L q)) (by positivity))
              (norm_nonneg _)
        _ = (M : ℝ) / 2 ^ N := by rw [← Finset.mul_sum, hcol_norm k, mul_one]
  set S : Finset (StateIdx w) := {k₀, k₁}
  have hcard : (Finset.univ \ S).card = 2 ^ (w.length - 1) - 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hk_ne]
  have hge2 : 2 ≤ 2 ^ (w.length - 1) := by omega
  calc ∑ k : StateIdx w, ‖∑ q : StateIdx w, u q * charMatA w r θ q k‖
      = (∑ k ∈ S, ‖∑ q : StateIdx w, u q * charMatA w r θ q k‖) +
          ∑ k ∈ Finset.univ \ S, ‖∑ q : StateIdx w, u q * charMatA w r θ q k‖ := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    _ ≤ ((2 * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ N +
          ((2 ^ (w.length - 1) - 2 : ℕ) : ℝ) * ((M : ℝ) / 2 ^ N) :=
        add_le_add (by rwa [Finset.sum_pair hk_ne])
          ((Finset.sum_le_sum fun k _ ↦ hother k).trans_eq (by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]))
    _ = ((2 ^ (w.length - 1) * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ N := by
        rw [Nat.cast_sub hge2, Nat.cast_pow, Nat.cast_ofNat]; ring

/-- **Section 8 window contraction (`3 ≤ |w|`, `\eqref{eq:matrix_prod_bound}`)**:
for any block-matrix product corresponding to `0^k 0 1 u` (`bRun = false`) or `1^k 0 1 u`
(`bRun = true`) followed by the terminating step `s` (`s % 4 = 2` for `bRun = false`,
`s % 4 = 1` for `bRun = true`), the row-sum infinity norm is at most
`1 - θ^2 / (2^(|w| + 2) π^2)`. -/
theorem matInfNorm_subproduct_ge_three {w : List Bool} (hw : 3 ≤ w.length)
    {rs : List ℕ} {r1 r0 : ℕ} {mid : List ℕ} {s : ℕ} {bRun : Bool}
    (hrs : rs.length = w.length - 1) (hr1 : r1 % 2 = 1) (hr0 : r0 % 2 = 0)
    (hmid : ∀ r ∈ mid, (r % 2 == 1) = bRun)
    (hs : if bRun then s % 4 = 1 else s % 4 = 2)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    matInfNorm (((rs ++ [r1, r0] ++ mid ++ [s]).map (fun r ↦ charBlockD w r θ)).prod) ≤
      1 - θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos; have hw2 : 2 ≤ w.length := by omega
  have hB0 : 0 ≤ 1 - θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) := by
    have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ, abs_le.mpr hθ]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
      have : 2 ^ 4 ≤ 2 ^ (w.length + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hdiv : θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  set pre : List ℕ := rs ++ [r1, r0] ++ mid
  set P := (pre.map (fun r ↦ charBlockD w r θ)).prod
  rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
    matInfNorm_le_iff hB0]
  have hpre_bits : pre.map (fun r ↦ r % 2 == 1) =
      rs.map (fun r ↦ r % 2 == 1) ++ [true, false] ++ List.replicate mid.length bRun := by
    simp only [pre, List.map_append, List.map_cons, List.map_nil, hr1, hr0]
    congr 1; exact List.eq_replicate_iff.mpr ⟨by simp, fun b hb ↦ by
      rcases List.mem_map.mp hb with ⟨r, hr, rfl⟩; exact hmid r hr⟩
  have h4div : 4 ∣ 2 ^ (w.length - 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show 2 ≤ w.length - 1 by omega)
    rw [hd, pow_add]; exact dvd_mul_right 4 _
  have hBC_bound : ∀ (t : ℕ) (f : StateIdx w → ℂ) (c : ℝ), (∀ q, ‖f q‖ ≤ c) →
      (∑ k : StateIdx w, ‖∑ q : StateIdx w, f q * charMatB w t θ q k‖) +
      (∑ k : StateIdx w, ‖∑ q : StateIdx w, f q * charMatC w t θ q k‖) ≤
      (2 : ℝ) ^ (w.length - 1) * c := fun t f c hf ↦ by
    have hstepB : (∑ k : StateIdx w, ‖∑ q : StateIdx w, f q * charMatB w t θ q k‖) ≤
        ∑ k : StateIdx w, ∑ q : StateIdx w, c * ‖charMatB w t θ q k‖ :=
      Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hf q) (norm_nonneg _)))
    have hstepC : (∑ k : StateIdx w, ‖∑ q : StateIdx w, f q * charMatC w t θ q k‖) ≤
        ∑ k : StateIdx w, ∑ q : StateIdx w, c * ‖charMatC w t θ q k‖ :=
      Finset.sum_le_sum fun k _ ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hf q) (norm_nonneg _)))
    calc _ ≤ (∑ k : StateIdx w, ∑ q : StateIdx w, c * ‖charMatB w t θ q k‖) +
            (∑ k : StateIdx w, ∑ q : StateIdx w, c * ‖charMatC w t θ q k‖) :=
          add_le_add hstepB hstepC
      _ = ∑ q : StateIdx w, c * ((∑ k : StateIdx w, ‖charMatB w t θ q k‖) +
            (∑ k : StateIdx w, ‖charMatC w t θ q k‖)) := by
          rw [Finset.sum_comm, Finset.sum_comm (f := fun k q ↦ c * ‖charMatC w t θ q k‖),
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
      _ = (2 : ℝ) ^ (w.length - 1) * c := by
          simp_rw [rowSum_norm_charMatB_add_C hw2, mul_one, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  intro i
  obtain ⟨cL, cR, hcL0, hcR0, hlb, hL_real, hR_real⟩ :=
    realBlockProd_run_const_row hw2 (u := rs.map (fun r ↦ r % 2 == 1)) (by simp [hrs])
      bRun mid.length i
  rw [← hpre_bits] at hL_real hR_real
  have hsum_c : (2 : ℝ) ^ (w.length - 1) * cL + (2 : ℝ) ^ (w.length - 1) * cR = 1 := by
    have h1 := realBlockProd_rowSum hw2 (pre.map (fun r ↦ r % 2 == 1)) i
    rw [Fintype.sum_sum_type] at h1
    simpa [hL_real, hR_real, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul] using h1
  have hlen_L : ∀ q : StateIdx w, ((expListProd w pre i (Sum.inl q)).length : ℝ) =
      2 ^ pre.length * cL := fun q ↦ by rw [length_expListProd, hL_real q]
  have hlen_R : ∀ q : StateIdx w, ((expListProd w pre i (Sum.inr q)).length : ℝ) =
      2 ^ pre.length * cR := fun q ↦ by rw [length_expListProd, hR_real q]
  have hnorm_P : ∀ (q : StateIdx w) (c : ℝ) (f : StateIdx w → PairIdx w),
      ((expListProd w pre i (f q)).length : ℝ) = 2 ^ pre.length * c → ‖P i (f q)‖ ≤ c := by
    intro q c f hlen; dsimp [P]
    rw [charBlockProd_apply_eq_evalExpList, norm_mul, norm_div, norm_one, norm_pow,
      Complex.norm_ofNat, one_div, inv_mul_eq_div]
    calc ‖evalExpList θ (expListProd w pre i (f q))‖ / (2 : ℝ) ^ pre.length
        ≤ ((expListProd w pre i (f q)).length : ℝ) / 2 ^ pre.length :=
          div_le_div_of_nonneg_right (norm_evalExpList_le θ _) (by positivity)
      _ = c := by rw [hlen]; field_simp
  have htail_aux : ∀ c : ℝ, (1 : ℝ) / 2 ^ (w.length + 1) ≤ c →
      θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) ≤ c * θ ^ 2 / (2 * Real.pi ^ 2) := by
    intro c hc
    rw [show (2 : ℝ) ^ (w.length + 2) = 2 ^ (w.length + 1) * 2 by rw [pow_succ],
      show θ ^ 2 / (2 ^ (w.length + 1) * 2 * Real.pi ^ 2) =
        (1 / 2 ^ (w.length + 1)) * θ ^ 2 / (2 * Real.pi ^ 2) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg θ)) (by positivity)
  have hcombine : ∀ (c1 c2 : ℝ) (M : ℕ),
      (2 : ℝ) ^ (w.length - 1) * c1 + (2 : ℝ) ^ (w.length - 1) * c2 = 1 →
      (M : ℝ) = 2 ^ pre.length * c1 →
      ((2 ^ (w.length - 1) * M : ℝ) - (M : ℝ) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ pre.length +
        (2 : ℝ) ^ (w.length - 1) * c2 = 1 - c1 * θ ^ 2 / (2 * Real.pi ^ 2) := by
    intro c1 c2 M hsc hM; rw [hM]
    have h1 : (2 ^ (w.length - 1) * (2 ^ pre.length * c1) -
        (2 ^ pre.length * c1) * θ ^ 2 / (2 * Real.pi ^ 2)) / 2 ^ pre.length =
        2 ^ (w.length - 1) * c1 - c1 * θ ^ 2 / (2 * Real.pi ^ 2) := by field_simp
    rw [h1]; linarith
  change (∑ k : PairIdx w, ‖(P * charBlockD w s θ) i k‖) ≤ _
  rw [Fintype.sum_sum_type]
  let q0 : StateIdx w := ⟨0, Nat.two_pow_pos _⟩
  cases bRun
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs hlb
    have hs_even : s % 2 = 0 := by omega
    have hs_mod : s % 2 ^ (w.length - 1) ≠ 0 := fun h0 ↦ by
      have : 4 ∣ s := h4div.trans (Nat.dvd_of_mod_eq_zero h0); omega
    set M := (expListProd w pre i (Sum.inl q0)).length
    have hA_le := rowSum_mul_charMatA_le hw hs_even hs_mod hθ pre.length M
      (fun q ↦ expListProd w pre i (Sum.inl q)) (fun q ↦ by
        exact_mod_cast (hlen_L q).trans (hlen_L q0).symm)
    have hBC_le := hBC_bound (s + 1) (fun q ↦ P i (Sum.inr q)) cR
      (fun q ↦ hnorm_P q cR Sum.inr (hlen_R q))
    have hspL : ∀ k : StateIdx w, ‖(P * charBlockD w s θ) i (Sum.inl k)‖ ≤
        ‖∑ q : StateIdx w, (((1 : ℂ) / 2 ^ pre.length) *
          evalExpList θ (expListProd w pre i (Sum.inl q))) * charMatA w s θ q k‖ +
        ‖∑ q : StateIdx w, P i (Sum.inr q) * charMatB w (s + 1) θ q k‖ := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, charBlockD_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hs_even h)]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁]
      simp_rw [show ∀ q, P i (Sum.inl q) = ((1 : ℂ) / 2 ^ pre.length) *
        evalExpList θ (expListProd w pre i (Sum.inl q)) from
        fun q ↦ charBlockProd_apply_eq_evalExpList w pre θ i (Sum.inl q)]
      exact norm_add_le _ _
    have hspR : ∀ k : StateIdx w, ‖(P * charBlockD w s θ) i (Sum.inr k)‖ =
        ‖∑ q : StateIdx w, P i (Sum.inr q) * charMatC w (s + 1) θ q k‖ := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, charBlockD_def,
        ite_eq_left_iff.mpr (fun h ↦ absurd hs_even h)]; simp
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hspL k
    rw [Finset.sum_add_distrib] at h1; simp_rw [hspR]
    linarith [hcombine cL cR M hsum_c (hlen_L q0), htail_aux cL hlb]
  · simp only [↓reduceIte] at hs hlb
    have hs_odd : s % 2 ≠ 0 := by omega
    have hs1_even : (s + 1) % 2 = 0 := by omega
    have hs1_mod : (s + 1) % 2 ^ (w.length - 1) ≠ 0 := fun h0 ↦ by
      have : 4 ∣ (s + 1) := h4div.trans (Nat.dvd_of_mod_eq_zero h0); omega
    set M := (expListProd w pre i (Sum.inr q0)).length
    have hA_le := rowSum_mul_charMatA_le hw hs1_even hs1_mod hθ pre.length M
      (fun q ↦ expListProd w pre i (Sum.inr q)) (fun q ↦ by
        exact_mod_cast (hlen_R q).trans (hlen_R q0).symm)
    have hBC_le := hBC_bound s (fun q ↦ P i (Sum.inl q)) cL
      (fun q ↦ hnorm_P q cL Sum.inl (hlen_L q))
    have hspL : ∀ k : StateIdx w, ‖(P * charBlockD w s θ) i (Sum.inl k)‖ =
        ‖∑ q : StateIdx w, P i (Sum.inl q) * charMatB w s θ q k‖ := fun k ↦ by
      rw [Matrix.mul_apply, Fintype.sum_sum_type, charBlockD_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hs_odd)]; simp
    have hspR : ∀ k : StateIdx w, ‖(P * charBlockD w s θ) i (Sum.inr k)‖ ≤
        ‖∑ q : StateIdx w, P i (Sum.inl q) * charMatC w s θ q k‖ +
        ‖∑ q : StateIdx w, (((1 : ℂ) / 2 ^ pre.length) *
          evalExpList θ (expListProd w pre i (Sum.inr q))) * charMatA w (s + 1) θ q k‖ :=
      fun k ↦ by
        rw [Matrix.mul_apply, Fintype.sum_sum_type, charBlockD_def,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hs_odd)]
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂]
        simp_rw [show ∀ q, P i (Sum.inr q) = ((1 : ℂ) / 2 ^ pre.length) *
          evalExpList θ (expListProd w pre i (Sum.inr q)) from
          fun q ↦ charBlockProd_apply_eq_evalExpList w pre θ i (Sum.inr q)]
        exact norm_add_le _ _
    have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hspR k
    rw [Finset.sum_add_distrib] at h1; simp_rw [hspL]
    linarith [hcombine cR cL M (by linarith) (hlen_R q0), htail_aux cR hlb]

/-! ### 7. Non-overlapping `01`-windows and global Section 8 bound (`\eqref{eq:norm_ineq2}`) -/

private def DisjointWindows (lo hi : ℕ) : List (ℕ × ℕ) → Prop
  | [] => lo ≤ hi
  | (a, b) :: rest => lo ≤ a ∧ a ≤ b ∧ DisjointWindows b hi rest

private lemma disjointWindows_le {lo hi : ℕ} {I : List (ℕ × ℕ)} (h : DisjointWindows lo hi I) :
    lo ≤ hi := by
  induction I generalizing lo with
  | nil => exact h
  | cons p rest ih => exact h.1.trans (h.2.1.trans (ih h.2.2))

private lemma matInfNorm_range_prod_le_of_disjointWindows {w : List Bool}
    (f : ℕ → Matrix (PairIdx w) (PairIdx w) ℂ) (hf1 : ∀ r, matInfNorm (f r) ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) {lo hi : ℕ} {I : List (ℕ × ℕ)} (hdisj : DisjointWindows lo hi I)
    (hwin : ∀ p ∈ I, matInfNorm (((List.range (p.2 - p.1)).map (fun j ↦ f (p.1 + j))).prod) ≤ C) :
    matInfNorm (((List.range (hi - lo)).map (fun j ↦ f (lo + j))).prod) ≤ C ^ I.length := by
  have h1 : ∀ a b : ℕ, matInfNorm (((List.range (b - a)).map (fun j ↦ f (a + j))).prod) ≤ 1 := by
    intro a b; refine (matInfNorm_listProd_le _).trans ?_; rw [List.map_map]
    have hprod_le : ∀ L : List ℝ, (∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) → L.prod ≤ 1 := fun L ↦ by
      induction L with
      | nil => intro _; simp
      | cons x L ihL =>
        intro hL; rw [List.prod_cons]
        have hx := hL x List.mem_cons_self
        have htl := ihL fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
        have hnn : 0 ≤ L.prod := List.prod_nonneg fun y hy ↦ (hL y (List.mem_cons_of_mem x hy)).1
        nlinarith
    exact hprod_le _ fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact ⟨matInfNorm_nonneg _, hf1 _⟩
  induction I generalizing lo with
  | nil => simpa using h1 lo hi
  | cons p rest ih =>
    rcases p with ⟨a, b⟩; rcases hdisj with ⟨hla, hab, hrest⟩
    have hbh : b ≤ hi := disjointWindows_le hrest
    have hcat : ∀ x y z : ℕ, x ≤ y → y ≤ z →
        ((List.range (z - x)).map (fun j ↦ f (x + j))) =
          ((List.range (y - x)).map (fun j ↦ f (x + j))) ++
          ((List.range (z - y)).map (fun j ↦ f (y + j))) := fun x y z hxy hyz ↦ by
      rw [show z - x = (y - x) + (z - y) by omega, List.range_add, List.map_append, List.map_map]
      congr 1; refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_apply]; congr 1; omega
    have hsplit : ((List.range (hi - lo)).map (fun j ↦ f (lo + j))).prod =
        ((List.range (a - lo)).map (fun j ↦ f (lo + j))).prod *
        ((List.range (b - a)).map (fun j ↦ f (a + j))).prod *
        ((List.range (hi - b)).map (fun j ↦ f (b + j))).prod := by
      rw [hcat lo b hi (hla.trans hab) hbh, hcat lo a b hla hab, List.prod_append, List.prod_append]
    rw [hsplit, List.length_cons, pow_succ']
    have hleft := h1 lo a; have hmid := hwin (a, b) List.mem_cons_self
    have hright := ih hrest fun q hq ↦ hwin q (List.mem_cons_of_mem _ hq)
    have h12 : matInfNorm (((List.range (a - lo)).map (fun j ↦ f (lo + j))).prod) *
        matInfNorm (((List.range (b - a)).map (fun j ↦ f (a + j))).prod) ≤ 1 * C :=
      mul_le_mul hleft hmid (matInfNorm_nonneg _) zero_le_one
    calc matInfNorm (_ * _ * _)
        ≤ matInfNorm _ * matInfNorm _ * matInfNorm _ :=
          (matInfNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (matInfNorm_mul_le _ _)
            (matInfNorm_nonneg _))
      _ ≤ 1 * C * C ^ rest.length := mul_le_mul h12 hright (matInfNorm_nonneg _) (by linarith)
      _ = C * C ^ rest.length := by ring

private def occ01List (t : ℕ) : List ℕ :=
  (List.range (binLen t)).filter (fun r ↦ t.testBit r && !t.testBit (r + 1))

private lemma length_occ01List (t : ℕ) : (occ01List t).length = blockCount [false, true] t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht
    · simp [occ01List]
    · have hrec := blockCount_recurrence (w := [false, true]) (n := t) (by decide)
        (fun h ↦ by nomatch h.1)
      have hlen : binLen t = binLen (t / 2) + 1 := by
        have hpos : 0 < binLen t := binLen_pos_iff.mpr (Nat.pos_of_ne_zero ht)
        have := binLen_div_two t; omega
      have hbit0 : (t.testBit 0 && !t.testBit 1) = decide (t % 4 = 1) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, pow_zero, pow_one, Nat.div_one]
        have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
        rcases this with h | h | h | h <;>
          simp [show t % 2 = (t % 4) % 2 by omega, show (t / 2) % 2 = (t % 4) / 2 by omega, h]
      rw [occ01List, hlen, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      have hcomp : ((fun r ↦ t.testBit r && !t.testBit (r + 1)) ∘ Nat.succ) =
          fun r ↦ (t / 2).testBit r && !(t / 2).testBit (r + 1) := by
        funext r; simp [Function.comp_apply, Nat.testBit_succ]
      rw [hcomp, hrec, ← ih (t / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ht) (by omega)),
        occ01List, hbit0]
      change _ = _ + if t % 4 = 1 then 1 else 0
      by_cases hm : t % 4 = 1 <;> simp [hm, Nat.add_comm]

private lemma occ01List_mem_spec {t r : ℕ} (hr : r ∈ occ01List t) :
    r < binLen t ∧ t.testBit r = true ∧ t.testBit (r + 1) = false := by
  rw [occ01List, List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hr
  exact ⟨hr.1, hr.2.1, hr.2.2⟩

private lemma occ01List_sorted_gap (t : ℕ) :
    ∀ (i j : ℕ) (hi : i < (occ01List t).length) (hj : j < (occ01List t).length),
      i ≤ j → (occ01List t)[i] + 2 * (j - i) ≤ (occ01List t)[j] := by
  have hpair : (occ01List t).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hstep : ∀ k (hk : k + 1 < (occ01List t).length),
      (occ01List t)[k] + 2 ≤ (occ01List t)[k + 1] := fun k hk ↦ by
    have hlt : (occ01List t)[k] < (occ01List t)[k + 1] :=
      List.pairwise_iff_getElem.mp hpair k (k + 1) (by omega) hk (by omega)
    have hm1 := occ01List_mem_spec (List.getElem_mem (by omega : k < (occ01List t).length))
    have hm2 := occ01List_mem_spec (List.getElem_mem hk)
    by_contra hne
    have heq : (occ01List t)[k + 1] = (occ01List t)[k] + 1 := by omega
    rw [heq, hm1.2.2] at hm2; exact Bool.false_ne_true hm2.2.1
  intro i j hi hj hij; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 : (occ01List t)[i + d]'(by omega) + 2 ≤ (occ01List t)[i + (d + 1)]'hj := by
      simpa [Nat.add_assoc] using hstep (i + d) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    rw [show i + (d + 1) - i = d + 1 by omega]
    omega

private lemma disjointWindows_of_fin {q hi : ℕ} (win : Fin q → ℕ × ℕ)
    (hord : ∀ s : Fin q, (win s).1 ≤ (win s).2)
    (hstep : ∀ (k : ℕ) (h1 : k + 1 < q), (win ⟨k, by omega⟩).2 ≤ (win ⟨k + 1, h1⟩).1)
    (hlast : ∀ s : Fin q, (win s).2 ≤ hi) :
    DisjointWindows 0 hi ((List.finRange q).map win) := by
  suffices haux : ∀ k (hk : k ≤ q) (lo : ℕ),
      (∀ hklt : k < q, lo ≤ (win ⟨k, hklt⟩).1) → lo ≤ hi →
      DisjointWindows lo hi (((List.finRange q).drop k).map win) by
    exact haux 0 (Nat.zero_le q) 0 (fun _ ↦ Nat.zero_le _) (Nat.zero_le _)
  intro k hk; induction hrem : q - k generalizing k with
  | zero =>
    intro lo _ hlo; rw [show k = q by omega, List.drop_of_length_le (by simp)]; exact hlo
  | succ d ih =>
    intro lo hlo_win hlo_hi; have hklt : k < q := by omega
    have hdrop : (List.finRange q).drop k = ⟨k, hklt⟩ :: (List.finRange q).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hklt])]; congr 1; ext; simp
    rw [hdrop, List.map_cons]
    exact ⟨hlo_win hklt, hord ⟨k, hklt⟩, ih (k + 1) (by omega) (by omega) (win ⟨k, hklt⟩).2
      (fun hk1 ↦ hstep k hk1) (hlast ⟨k, hklt⟩)⟩

private lemma div_two_pow_mod_two (t idx : ℕ) : (t / 2 ^ idx) % 2 = (t.testBit idx).toNat := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ idx) with h | h <;> simp [h]

private lemma div_two_pow_mod_four (t idx : ℕ) :
    (t / 2 ^ idx) % 4 = 2 * (t.testBit (idx + 1)).toNat + (t.testBit idx).toNat := by
  have h0 := div_two_pow_mod_two t idx
  have h1 : ((t / 2 ^ idx) / 2) % 2 = (t.testBit (idx + 1)).toNat := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ]; exact div_two_pow_mod_two t (idx + 1)
  omega

/-- **Section 8 global matrix-product bound** (`\eqref{eq:norm_ineq2}`, lines 2434–2625):
for any pattern `w` with `2 ≤ |w|`, any `t` with `|w| + 3 ≤ N^{01}(t)`, and any `θ ∈ [-π, π]`,
there exists `m` with `t < 2 ^ m` such that
`‖charLambdaProd w t m θ‖_∞ ≤ (1 - θ^2 / (2^(|w|+2) π^2))^(N^{01}(t) / (|w| + 3))`. -/
theorem exists_charLambdaProd_norm_le {w : List Bool} (hw : 2 ≤ w.length) {t : ℕ}
    (ht : w.length + 3 ≤ blockCount [false, true] t) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi) Real.pi) :
    ∃ m : ℕ, t < 2 ^ m ∧
      matInfNorm (charLambdaProd w t m θ) ≤
        (1 - θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2)) ^
          ((blockCount [false, true] t : ℝ) / (w.length + 3 : ℝ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set K := blockCount [false, true] t
  set C : ℝ := 1 - θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2)
  have hC_pos : 0 < C := by
    have hθ2 : θ ^ 2 ≤ Real.pi ^ 2 := by nlinarith [sq_abs θ, abs_nonneg θ, abs_le.mpr hθ]
    have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (w.length + 2) := by
      have : 2 ^ 4 ≤ 2 ^ (w.length + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    have hdiv : θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) ≤ 1 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    dsimp [C]; linarith
  have hC_le1 : C ≤ 1 := by
    have hnn : 0 ≤ θ ^ 2 / ((2 : ℝ) ^ (w.length + 2) * Real.pi ^ 2) := by positivity
    dsimp [C]; linarith
  have hf1 : ∀ r, matInfNorm (charBlockD w (t / 2 ^ r) θ) ≤ 1 := fun r ↦
    (matInfNorm_charBlockD hw _ θ).le
  have hocc_len : (occ01List t).length = K := length_occ01List t
  have hlt_pow : t < 2 ^ binLen t := lt_two_pow_length_canonicalBin t
  have hfinish : ∀ (m q : ℕ), t < 2 ^ m → matInfNorm (charLambdaProd w t m θ) ≤ C ^ q →
      K ≤ q * (w.length + 3) → ∃ m', t < 2 ^ m' ∧
        matInfNorm (charLambdaProd w t m' θ) ≤ C ^ ((K : ℝ) / (w.length + 3 : ℝ)) := by
    intro m q hm hnorm hq
    refine ⟨m, hm, hnorm.trans ?_⟩
    rw [← Real.rpow_natCast]
    have hexp : (K : ℝ) / (w.length + 3 : ℝ) ≤ (q : ℝ) := by
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hq
    exact Real.rpow_le_rpow_of_exponent_ge hC_pos hC_le1 hexp
  by_cases hw2 : w.length = 2
  · set q := K / 2
    let win : Fin q → ℕ × ℕ := fun s ↦
      ((occ01List t)[2 * s.1]'(by omega), (occ01List t)[2 * s.1]'(by omega) + 4)
    have hdisj : DisjointWindows 0 (binLen t + 4) ((List.finRange q).map win) :=
      disjointWindows_of_fin win (fun _ ↦ by dsimp [win]; omega) (fun k hk1 ↦ by
        have hgap := occ01List_sorted_gap t (2 * k) (2 * (k + 1)) (by omega) (by omega) (by omega)
        dsimp [win]; omega) (fun s ↦ by
        have hm := occ01List_mem_spec (List.getElem_mem (by omega : 2 * s.1 < (occ01List t).length))
        dsimp [win]; omega)
    have hwin : ∀ p ∈ (List.finRange q).map win,
        matInfNorm (((List.range (p.2 - p.1)).map
          (fun j ↦ charBlockD w (t / 2 ^ (p.1 + j)) θ)).prod) ≤ C := by
      intro p hp; rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
      set r := (occ01List t)[2 * s.1]'(by omega)
      have hspec := occ01List_mem_spec
        (List.getElem_mem (by omega : 2 * s.1 < (occ01List t).length))
      have hD_mod : ∀ d : ℕ, charBlockD w (t / 2 ^ d) θ =
          charBlockD w (binWordVal [t.testBit (d + 1), t.testBit d]) θ := fun d ↦ by
        rw [← charBlockD_mod (by omega : 1 ≤ w.length), hw2, show (2 : ℕ) ^ 2 = 4 by decide,
          div_two_pow_mod_four, binWordVal_cons, binWordVal_singleton,
          List.length_singleton, pow_one]
      dsimp [win]
      rw [show r + 4 - r = 4 by omega, show List.range 4 = [0, 1, 2, 3] by decide]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, add_zero,
        hD_mod, hspec.2.1, hspec.2.2, ← mul_assoc]
      rw [show C = 1 - θ ^ 2 / (16 * Real.pi ^ 2) by dsimp [C]; rw [hw2]; norm_num]
      exact matInfNorm_subproduct_length_two hw2 (t.testBit (r + 2)) (t.testBit (r + 3))
        (t.testBit (r + 4)) hθ
    have hmain := matInfNorm_range_prod_le_of_disjointWindows (fun r ↦ charBlockD w (t / 2 ^ r) θ)
      hf1 hC_pos.le hdisj hwin
    simp only [Nat.sub_zero, zero_add, List.length_map, List.length_finRange] at hmain
    exact hfinish (binLen t + 4) q
      (hlt_pow.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      (by rwa [charLambdaProd_def]) (by rw [hw2]; dsimp [q]; omega)
  · have hw3 : 3 ≤ w.length := by omega
    set step := (w.length + 3) / 2; set q := (K - 1) / step
    have hstep_ge : 3 ≤ step := by omega
    have h2step_ge : w.length + 2 ≤ 2 * step := by omega
    have h2step_le : 2 * step ≤ w.length + 3 := by omega
    have hidx_lt : ∀ s : Fin q, (s.1 + 1) * step - 1 + 1 < (occ01List t).length := fun s ↦ by
      have h1 : (s.1 + 1) * step ≤ q * step := Nat.mul_le_mul_right step s.2
      have h2 : q * step ≤ K - 1 := Nat.div_mul_le_self (K - 1) step; omega
    have hex_stop : ∀ s : Fin q,
        let r := (occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega)
        ∃ p : ℕ, r + 3 ≤ p ∧ p ≤ (occ01List t)[(s.1 + 1) * step - 1 + 1]'(hidx_lt s) + 1 ∧
          t.testBit p = !t.testBit (r + 2) := fun s ↦ by
      have hj1 : (s.1 + 1) * step - 1 + 1 < (occ01List t).length := hidx_lt s
      have hj0 : (s.1 + 1) * step - 1 < (occ01List t).length := by omega
      have hgap := occ01List_sorted_gap t ((s.1 + 1) * step - 1) ((s.1 + 1) * step - 1 + 1)
        hj0 hj1 (by omega)
      have hspec' := occ01List_mem_spec (List.getElem_mem hj1)
      dsimp only
      cases hb : t.testBit ((occ01List t)[(s.1 + 1) * step - 1]'hj0 + 2)
      · have hne : (occ01List t)[(s.1 + 1) * step - 1 + 1]'hj1 ≠
            (occ01List t)[(s.1 + 1) * step - 1]'hj0 + 2 := fun h ↦ by
          have := hspec'.2.1; rw [h, hb] at this; exact Bool.false_ne_true this
        exact ⟨(occ01List t)[(s.1 + 1) * step - 1 + 1]'hj1, by omega, by omega,
          by rw [hspec'.2.1]; rfl⟩
      · exact ⟨(occ01List t)[(s.1 + 1) * step - 1 + 1]'hj1 + 1, by omega, le_rfl,
          by rw [hspec'.2.2]; rfl⟩
    let stopOf : Fin q → ℕ := fun s ↦
      Nat.find (p := fun p ↦ (occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega) + 3 ≤
        p ∧ t.testBit p = !t.testBit
          ((occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega) + 2))
        (by obtain ⟨p, hp1, _, hp3⟩ := hex_stop s; exact ⟨p, hp1, hp3⟩)
    have hstop_spec : ∀ s : Fin q,
        let r := (occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega)
        r + 3 ≤ stopOf s ∧ stopOf s ≤ (occ01List t)[(s.1 + 1) * step - 1 + 1]'(hidx_lt s) + 1 ∧
        t.testBit (stopOf s) = !t.testBit (r + 2) ∧
        ∀ x, r + 2 ≤ x → x < stopOf s → t.testBit x = t.testBit (r + 2) := fun s ↦ by
      set r := (occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega)
      have hf := Nat.find_spec (p := fun p ↦ r + 3 ≤ p ∧ t.testBit p = !t.testBit (r + 2))
        (by obtain ⟨p, hp1, _, hp3⟩ := hex_stop s; exact ⟨p, hp1, hp3⟩)
      obtain ⟨p, hp1, hp2, hp3⟩ := hex_stop s
      refine ⟨hf.1, (Nat.find_min' _ ⟨hp1, hp3⟩).trans hp2, hf.2, fun x hx1 hx2 ↦ ?_⟩
      by_cases hx : x = r + 2
      · rw [hx]
      · have hmin := Nat.find_min (p := fun p ↦ r + 3 ≤ p ∧ t.testBit p = !t.testBit (r + 2))
          ⟨p, hp1, hp3⟩ hx2
        cases htx : t.testBit x <;> cases htr : t.testBit (r + 2) <;>
          first | rfl | exact absurd ⟨by omega, by simp [htx, htr]⟩ hmin
    have hr_ge : ∀ s : Fin q, w.length - 1 ≤
        (occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega) := fun s ↦ by
      have hgap := occ01List_sorted_gap t 0 ((s.1 + 1) * step - 1)
        (by have := hidx_lt s; omega) (by have := hidx_lt s; omega) (Nat.zero_le _)
      have : step ≤ (s.1 + 1) * step := Nat.le_mul_of_pos_left step (Nat.succ_pos _)
      omega
    let win : Fin q → ℕ × ℕ := fun s ↦
      ((occ01List t)[(s.1 + 1) * step - 1]'(by have := hidx_lt s; omega) - (w.length - 1), stopOf s)
    have hdisj : DisjointWindows 0 (binLen t) ((List.finRange q).map win) :=
      disjointWindows_of_fin win (fun s ↦ by have := hstop_spec s; dsimp [win]; omega)
        (fun k hk1 ↦ by
          have hs := hstop_spec ⟨k, by omega⟩
          have h1 : step ≤ (k + 1) * step := Nat.le_mul_of_pos_left step (Nat.succ_pos _)
          have h2 : (k + 1 + 1) * step = (k + 1) * step + step := by ring
          have hidx1 : (k + 1) * step - 1 + 1 < (occ01List t).length := hidx_lt ⟨k, by omega⟩
          have hidx2 : (k + 1 + 1) * step - 1 < (occ01List t).length := by
            have := hidx_lt ⟨k + 1, hk1⟩; dsimp only at this; omega
          have hgap := occ01List_sorted_gap t ((k + 1) * step - 1 + 1) ((k + 1 + 1) * step - 1)
            hidx1 hidx2 (by omega)
          dsimp [win] at hs ⊢; omega)
        (fun s ↦ by
          have hs := hstop_spec s; have hm := occ01List_mem_spec (List.getElem_mem (hidx_lt s))
          dsimp [win]; omega)
    have hwin : ∀ p ∈ (List.finRange q).map win,
        matInfNorm (((List.range (p.2 - p.1)).map
          (fun j ↦ charBlockD w (t / 2 ^ (p.1 + j)) θ)).prod) ≤ C := by
      intro p hp; rcases List.mem_map.mp hp with ⟨s, _, rfl⟩
      have hr_lt : (s.1 + 1) * step - 1 < (occ01List t).length := by have := hidx_lt s; omega
      set r := (occ01List t)[(s.1 + 1) * step - 1]'hr_lt
      set pStop := stopOf s; set a := r - (w.length - 1)
      have hspec := occ01List_mem_spec (List.getElem_mem hr_lt)
      have hs := hstop_spec s; have hrge := hr_ge s
      let rsPre : List ℕ := (List.range (w.length - 1)).map (fun j ↦ t / 2 ^ (a + j))
      let midL : List ℕ := (List.range (pStop - r - 3)).map (fun j ↦ t / 2 ^ (r + 2 + j))
      have hlist_eq : (List.range (pStop - a)).map (fun j ↦ t / 2 ^ (a + j)) =
          rsPre ++ [t / 2 ^ r, t / 2 ^ (r + 1)] ++ midL ++ [t / 2 ^ (pStop - 1)] := by
        rw [show pStop - a = (w.length - 1) + 2 + (pStop - r - 3) + 1 by omega,
          List.range_add, List.map_append, List.range_add, List.map_append,
          List.range_add, List.map_append]
        simp only [List.range_one, List.map_map, Function.comp_def,
          show List.range 2 = [0, 1] by decide, List.map_cons, List.map_nil]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_) ?_
        · simp [show a + (w.length - 1) = r by omega, show a + (w.length - 1 + 1) = r + 1 by omega]
        · exact List.map_congr_left fun j _ ↦ by congr 2; omega
        · congr 1; congr 2; omega
      dsimp [win]
      rw [show (List.range (pStop - a)).map (fun j ↦ charBlockD w (t / 2 ^ (a + j)) θ) =
        (rsPre ++ [t / 2 ^ r, t / 2 ^ (r + 1)] ++ midL ++ [t / 2 ^ (pStop - 1)]).map
          (fun x ↦ charBlockD w x θ) by rw [← hlist_eq, List.map_map]; rfl]
      refine matInfNorm_subproduct_ge_three hw3 (bRun := t.testBit (r + 2)) (by simp [rsPre])
        (by rw [div_two_pow_mod_two, hspec.2.1]; rfl)
        (by rw [div_two_pow_mod_two, hspec.2.2]; rfl) ?_ ?_ hθ
      · intro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩; rw [List.mem_range] at hj
        rw [div_two_pow_mod_two, hs.2.2.2 (r + 2 + j) (by omega) (by omega)]
        cases t.testBit (r + 2) <;> decide
      · rw [div_two_pow_mod_four (t := t) (pStop - 1), show pStop - 1 + 1 = pStop by omega,
          hs.2.2.2 (pStop - 1) (by omega) (by omega), hs.2.2.1]
        cases t.testBit (r + 2) <;> decide
    have hmain := matInfNorm_range_prod_le_of_disjointWindows (fun r ↦ charBlockD w (t / 2 ^ r) θ)
      hf1 hC_pos.le hdisj hwin
    simp only [Nat.sub_zero, zero_add, List.length_map, List.length_finRange] at hmain
    have hq_nat : K ≤ q * (w.length + 3) := by
      have h1 := Nat.div_add_mod (K - 1) step; have h2 := Nat.mod_lt (K - 1) (by omega : 0 < step)
      have hq_ub : K ≤ (q + 1) * step := by
        have hstep_q : step * q + (K - 1) % step = K - 1 := h1
        have hmul_eq : (q + 1) * step = step * q + step := by ring
        omega
      have hq1 : 1 ≤ q := by
        have : step ≤ K - 1 := by omega
        exact Nat.div_pos this (by omega)
      have hstep_le : step ≤ q * step := Nat.le_mul_of_pos_left step (by omega)
      have hmul : 2 * (q * step) ≤ q * (w.length + 3) := by
        rw [← mul_assoc, mul_comm 2 q, mul_assoc]; exact Nat.mul_le_mul_left q h2step_le
      have hq1_eq : (q + 1) * step = q * step + step := by ring
      omega
    exact hfinish (binLen t) q hlt_pow (by rwa [charLambdaProd_def]) hq_nat

end Papers.arxiv_2412_15851
