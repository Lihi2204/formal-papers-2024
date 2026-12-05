module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dr Chandra Sekhar Sanaboina, Tejaswini
   Yadla, "An Effective Approach to Scramble Multiple Diagnostic Imageries Using Chaos-Based
   Cryptography", arXiv:2406.07560, https://arxiv.org/abs/2406.07560, DOI:
   https://doi.org/10.47164/ijngc.v13i4.867. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Chaotic Maps of `arXiv:2406.07560` (Section 3.1, Eqs. (1)–(2))

This module formalizes the two 2D discrete-time dynamical systems introduced in Section 3.1
(`paper.md`, lines 74–82) and simulated in Section 4 (`paper.md`, lines 184–199) of
Dr Chandra Sekhar Sanaboina and Tejaswini Yadla, *"An Effective Approach to Scramble Multiple
Diagnostic Imageries Using Chaos-Based Cryptography"* (`arXiv:2406.07560`), together with
rigorous dynamical-systems properties proved under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2406_07560.map1`: first 2D map (Eq. (1)):
  `(x, y) ↦ (sin x + cos y, y - r * tanh x)`
- `Papers.arxiv_2406_07560.map1Jacobian`: exact `2 × 2` Jacobian matrix of `map1 r`
- `Papers.arxiv_2406_07560.map2`: second 2D map (Eq. (2), simultaneous update):
  `(x, y) ↦ (x + y ^ 2 - a * r, b * x ^ 2)`
- `Papers.arxiv_2406_07560.map2Jacobian`: exact `2 × 2` Jacobian matrix of `map2 a b r`
- `Papers.arxiv_2406_07560.map2Seq`: sequential (Gauss–Seidel) variant of Eq. (2),
  `(x, y) ↦ (x + (b * x ^ 2) ^ 2 - a * r, b * x ^ 2)`

## Main results

- `hasFDerivAt_map1`, `map1Jacobian_det`, `map1Jacobian_trace`: exact Fréchet derivative,
  Jacobian determinant, and trace of Eq. (1)
- `abs_fst_iterate_map1_le_two`, `abs_snd_map1_sub_lt`: global `x`-boundedness `|xₙ| ≤ 2`
  for `n ≥ 1` and strict `y`-increment bound `|y_{n+1} - y_n| < |r|` for `r ≠ 0`
- `map1_fixedPoint_iff`, `map1_fixedPoint_unstable`: complete classification of all fixed points
  of Eq. (1) for `r ≠ 0` and proof that every fixed point is linearly unstable for every `r > 0`
- `hasFDerivAt_map2`, `map2Jacobian_det`, `map2Jacobian_trace`: exact Fréchet derivative,
  Jacobian determinant, and trace of Eq. (2)
- `map2_no_fixedPoint_of_mul_neg`, `map2_fixedPoint_unique_of_mul_zero`,
  `map2_fixedPoint_iff_of_pos`, `map2_pos_fixedPoint_unstable`: complete fixed-point
  classification and saddle instability for Eq. (2)
- `map2_escape_tendsto_atTop`, `map2_paper_params_diverges`: general invariant escape-cone
  divergence theorem for Eq. (2) and proof that at the manuscript's published simulation
  parameters (`a = 0.5, b = 0.3, r = 2.35, x₀ = y₀ = 0.1`), literal simultaneous iteration
  enters the escape trap at step `5` and diverges to `+∞` in both coordinates
- `map2Seq_fst_iterate`: exact 1D quartic reduction of the sequential update of Eq. (2)
-/

public section

namespace Papers.arxiv_2406_07560

open Filter

/-! ### Equation (1): First Proposed Chaotic Map -/

/-- First proposed 2D chaotic map (Section 3.1, Eq. (1), `paper.md` lines 77–78):
`x_{n+1} = sin x_n + cos y_n`, `y_{n+1} = y_n - r * tanh x_n`. -/
noncomputable def map1 (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin p.1 + Real.cos p.2, p.2 - r * Real.tanh p.1)

@[simp]
theorem map1_fst (r : ℝ) (p : ℝ × ℝ) :
    (map1 r p).1 = Real.sin p.1 + Real.cos p.2 := by
  rfl

@[simp]
theorem map1_snd (r : ℝ) (p : ℝ × ℝ) :
    (map1 r p).2 = p.2 - r * Real.tanh p.1 := by
  rfl

/-- Exact `2 × 2` Jacobian matrix of `map1 r` at `(x, y)`:
`[[cos x, -sin y], [-r / cosh x ^ 2, 1]]`. -/
noncomputable def map1Jacobian (r : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos p.1
    | 0, 1 => -Real.sin p.2
    | 1, 0 => -(r / Real.cosh p.1 ^ 2)
    | 1, 1 => 1

/-- Linearization of `map1 r` at `p` as a continuous linear map on `ℝ × ℝ`. -/
noncomputable def map1DerivCLM (r : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) +
      ((-Real.sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ -
      ((r / Real.cosh p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ))

/-- The action of `map1DerivCLM r p` agrees entrywise with `map1Jacobian r p`. -/
theorem map1DerivCLM_apply (r : ℝ) (p v : ℝ × ℝ) :
    map1DerivCLM r p v =
      (map1Jacobian r p 0 0 * v.1 + map1Jacobian r p 0 1 * v.2,
        map1Jacobian r p 1 0 * v.1 + map1Jacobian r p 1 1 * v.2) := by
  simp only [map1DerivCLM, map1Jacobian, Matrix.of_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, sub_apply,
    smul_apply, smul_eq_mul]
  ext <;> ring

/-- Exact Fréchet derivative of `map1 r` at every `p : ℝ × ℝ`. -/
theorem hasFDerivAt_map1 (r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (map1 r) (map1DerivCLM r p) p := by
  have h1 := (Real.hasDerivAt_sin p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 := (Real.hasDerivAt_cos p.2).comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have ht : HasDerivAt (fun x : ℝ ↦ r * Real.tanh x) (r / Real.cosh p.1 ^ 2) p.1 := by
    convert (Real.hasDerivAt_tanh p.1).const_mul r using 1
    ring
  have h3 := ht.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  exact (h1.add h2).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub h3)

/-- Determinant of the Jacobian of `map1 r` at `p`. -/
theorem map1Jacobian_det (r : ℝ) (p : ℝ × ℝ) :
    (map1Jacobian r p).det =
      Real.cos p.1 - r * Real.sin p.2 / Real.cosh p.1 ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [map1Jacobian, Matrix.of_apply]
  ring

/-- Trace of the Jacobian of `map1 r` at `p`. -/
theorem map1Jacobian_trace (r : ℝ) (p : ℝ × ℝ) :
    (map1Jacobian r p).trace = Real.cos p.1 + 1 := by
  rw [Matrix.trace_fin_two]
  simp only [map1Jacobian, Matrix.of_apply]

/-- Every single step of `map1 r` lands in the strip `|x| ≤ 2`. -/
theorem abs_fst_map1_le_two (r : ℝ) (p : ℝ × ℝ) : |(map1 r p).1| ≤ 2 := by
  rw [map1_fst]
  calc
    |Real.sin p.1 + Real.cos p.2| ≤ |Real.sin p.1| + |Real.cos p.2| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one p.1) (Real.abs_cos_le_one p.2)
    _ = 2 := by norm_num

/-- Every iterate `n ≥ 1` of `map1 r` has `x`-coordinate bounded in `[-2, 2]`. -/
theorem abs_fst_iterate_map1_le_two (r : ℝ) (p : ℝ × ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |((map1 r)^[n] p).1| ≤ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply']
  exact abs_fst_map1_le_two r _

/-- For `r ≠ 0`, each step of `map1 r` shifts `y` by strictly less than `|r|`. -/
theorem abs_snd_map1_sub_lt {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    |(map1 r p).2 - p.2| < |r| := by
  rw [map1_snd]
  have hsub : p.2 - r * Real.tanh p.1 - p.2 = -(r * Real.tanh p.1) := by ring
  rw [hsub, abs_neg, abs_mul]
  have hrpos : 0 < |r| := abs_pos.mpr hr
  calc
    |r| * |Real.tanh p.1| < |r| * 1 := mul_lt_mul_of_pos_left (Real.abs_tanh_lt_one p.1) hrpos
    _ = |r| := mul_one _

private theorem tanh_eq_zero_iff (x : ℝ) : Real.tanh x = 0 ↔ x = 0 := by
  conv_lhs => rw [← Real.tanh_zero]
  exact Real.tanh_strictMono.injective.eq_iff

/-- Exact classification of all fixed points of `map1 r` for `r ≠ 0`:
`p` is fixed iff `p.1 = 0` and `p.2 = (2k + 1)π / 2` for some `k : ℤ`. -/
theorem map1_fixedPoint_iff {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ) :
    map1 r p = p ↔ p.1 = 0 ∧ ∃ k : ℤ, p.2 = (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  constructor
  · intro hp
    have h2 : p.2 - r * Real.tanh p.1 = p.2 := congrArg Prod.snd hp
    have hrt : r * Real.tanh p.1 = 0 := by linarith
    have ht : Real.tanh p.1 = 0 := (mul_eq_zero.mp hrt).resolve_left hr
    have hx : p.1 = 0 := (tanh_eq_zero_iff p.1).mp ht
    have h1 : Real.sin p.1 + Real.cos p.2 = p.1 := congrArg Prod.fst hp
    rw [hx, Real.sin_zero, zero_add] at h1
    exact ⟨hx, Real.cos_eq_zero_iff.mp h1⟩
  · rintro ⟨hx, hk⟩
    have hcos : Real.cos p.2 = 0 := Real.cos_eq_zero_iff.mpr hk
    ext
    · simp only [map1_fst, hx, Real.sin_zero, zero_add, hcos]
    · simp only [map1_snd, hx, Real.tanh_zero, mul_zero, sub_zero]

/-- **Universal linear instability of fixed points of Eq. (1) for `r > 0`**:
At every fixed point `p` of `map1 r` (`r > 0`), either
- `map1Jacobian r p` has a real eigenvalue `λ = 1 + √r > 1` with an explicit nonzero eigenvector
  (`sin p.2 = 1`), or
- `map1Jacobian r p` has trace `2`, determinant `1 + r > 1`, and negative characteristic
  discriminant `trace^2 - 4 * det = -4 * r < 0` (`sin p.2 = -1`, complex conjugate eigenvalues
  `1 ± i √r` of squared modulus `1 + r > 1`). -/
theorem map1_fixedPoint_unstable {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} (hp : map1 r p = p) :
    (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        (map1Jacobian r p).mulVec v = (1 + Real.sqrt r) • v ∧ 1 < 1 + Real.sqrt r) ∨
      ((map1Jacobian r p).trace = 2 ∧
        (map1Jacobian r p).det = 1 + r ∧
        1 < (map1Jacobian r p).det ∧
        (map1Jacobian r p).trace ^ 2 - 4 * (map1Jacobian r p).det < 0) := by
  obtain ⟨hx, hk⟩ := (map1_fixedPoint_iff hr.ne' p).mp hp
  have hcos : Real.cos p.2 = 0 := Real.cos_eq_zero_iff.mpr hk
  rcases Real.cos_eq_zero_iff_sin_eq.mp hcos with hsin | hsin
  · left
    refine ⟨![-1, Real.sqrt r], ?_, ?_, ?_⟩
    · intro hv
      have h0 : (-1 : ℝ) = 0 := by simpa using congrFun hv 0
      norm_num at h0
    · ext i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map1Jacobian,
          Matrix.of_apply, hx, Real.cos_zero, hsin, Pi.smul_apply, smul_eq_mul, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map1Jacobian,
          Matrix.of_apply, hx, Real.cosh_zero, one_pow, div_one, Pi.smul_apply, smul_eq_mul,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
        nlinarith
    · linarith [Real.sqrt_pos.mpr hr]
  · right
    have htr : (map1Jacobian r p).trace = 2 := by
      rw [map1Jacobian_trace, hx, Real.cos_zero]
      norm_num
    have hdet : (map1Jacobian r p).det = 1 + r := by
      rw [map1Jacobian_det, hx, Real.cos_zero, Real.cosh_zero, hsin]
      ring
    refine ⟨htr, hdet, by linarith, ?_⟩
    rw [htr, hdet]
    linarith

/-! ### Equation (2): Second Proposed Chaotic Map -/

/-- Second proposed 2D chaotic map (Section 3.1, Eq. (2), `paper.md` lines 79–80, simultaneous
update): `x_{n+1} = x_n + y_n ^ 2 - a * r`, `y_{n+1} = b * x_n ^ 2`. -/
def map2 (a b r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + p.2 ^ 2 - a * r, b * p.1 ^ 2)

@[simp]
theorem map2_fst (a b r : ℝ) (p : ℝ × ℝ) :
    (map2 a b r p).1 = p.1 + p.2 ^ 2 - a * r := by
  rfl

@[simp]
theorem map2_snd (a b r : ℝ) (p : ℝ × ℝ) :
    (map2 a b r p).2 = b * p.1 ^ 2 := by
  rfl

/-- Exact `2 × 2` Jacobian matrix of `map2 a b r` at `(x, y)`:
`[[1, 2 * y], [2 * b * x, 0]]`. -/
def map2Jacobian (b : ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 2 * p.2
    | 1, 0 => 2 * b * p.1
    | 1, 1 => 0

/-- Linearization of `map2 a b r` at `p` as a continuous linear map on `ℝ × ℝ`. -/
noncomputable def map2DerivCLM (b : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
    ((2 * b * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The action of `map2DerivCLM b p` agrees entrywise with `map2Jacobian b p`. -/
theorem map2DerivCLM_apply (b : ℝ) (p v : ℝ × ℝ) :
    map2DerivCLM b p v =
      (map2Jacobian b p 0 0 * v.1 + map2Jacobian b p 0 1 * v.2,
        map2Jacobian b p 1 0 * v.1 + map2Jacobian b p 1 1 * v.2) := by
  simp only [map2DerivCLM, map2Jacobian, Matrix.of_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, smul_apply,
    smul_eq_mul]
  ext <;> ring

/-- Exact Fréchet derivative of `map2 a b r` at every `p : ℝ × ℝ`. -/
theorem hasFDerivAt_map2 (a b r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (map2 a b r) (map2DerivCLM b p) p := by
  have hd2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * p.2) p.2 := by
    simpa [pow_one] using hasDerivAt_pow 2 p.2
  have hsq2 := hd2.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hfst := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add hsq2).sub (hasFDerivAt_const (a * r) p)
  have hd1 : HasDerivAt (fun x : ℝ ↦ b * x ^ 2) (2 * b * p.1) p.1 := by
    convert (hasDerivAt_pow 2 p.1).const_mul b using 1
    ring
  have hsnd := hd1.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hprod := hfst.prodMk hsnd
  convert hprod using 1
  · ext q <;> rfl
  · simp only [map2DerivCLM, sub_zero]

/-- Determinant of the Jacobian of `map2 a b r` at `p`. -/
theorem map2Jacobian_det (b : ℝ) (p : ℝ × ℝ) :
    (map2Jacobian b p).det = -4 * b * p.1 * p.2 := by
  rw [Matrix.det_fin_two]
  simp only [map2Jacobian, Matrix.of_apply]
  ring

/-- Trace of the Jacobian of `map2 a b r` at `p`. -/
theorem map2Jacobian_trace (b : ℝ) (p : ℝ × ℝ) :
    (map2Jacobian b p).trace = 1 := by
  rw [Matrix.trace_fin_two]
  simp only [map2Jacobian, Matrix.of_apply, add_zero]

/-- When `a * r < 0`, `map2 a b r` has no real fixed points. -/
theorem map2_no_fixedPoint_of_mul_neg {a b r : ℝ} (h : a * r < 0) (p : ℝ × ℝ) :
    map2 a b r p ≠ p := by
  intro hp
  have h1 : p.1 + p.2 ^ 2 - a * r = p.1 := congrArg Prod.fst hp
  have hsq : p.2 ^ 2 = a * r := by linarith
  nlinarith [sq_nonneg p.2]

/-- When `a * r = 0` and `b ≠ 0`, `(0, 0)` is the unique fixed point of `map2 a b r`. -/
theorem map2_fixedPoint_unique_of_mul_zero {a b r : ℝ} (har : a * r = 0) (hb : b ≠ 0)
    (p : ℝ × ℝ) : map2 a b r p = p ↔ p = (0, 0) := by
  constructor
  · intro hp
    have h1 : p.1 + p.2 ^ 2 - a * r = p.1 := congrArg Prod.fst hp
    have hy : p.2 = 0 := by nlinarith
    have h2 : b * p.1 ^ 2 = p.2 := congrArg Prod.snd hp
    rw [hy] at h2
    have hx : p.1 = 0 := by
      rcases mul_eq_zero.mp h2 with hbz | hxz
      · exact absurd hbz hb
      · exact sq_eq_zero_iff.mp hxz
    exact Prod.ext hx hy
  · rintro rfl
    ext <;> simp [map2, har]

/-- When `a * r > 0` and `b > 0`, `map2 a b r` has exactly two real fixed points:
`(± √(√(a * r) / b), √(a * r))`. -/
theorem map2_fixedPoint_iff_of_pos {a b r : ℝ} (har : 0 < a * r) (hb : 0 < b) (p : ℝ × ℝ) :
    map2 a b r p = p ↔
      (p.1 = Real.sqrt (Real.sqrt (a * r) / b) ∨
        p.1 = -Real.sqrt (Real.sqrt (a * r) / b)) ∧
        p.2 = Real.sqrt (a * r) := by
  have hspos : 0 < Real.sqrt (a * r) := Real.sqrt_pos.mpr har
  have hdiv : 0 ≤ Real.sqrt (a * r) / b := div_nonneg hspos.le hb.le
  constructor
  · intro hp
    have h1 : p.1 + p.2 ^ 2 - a * r = p.1 := congrArg Prod.fst hp
    have h2 : b * p.1 ^ 2 = p.2 := congrArg Prod.snd hp
    have hy_nonneg : 0 ≤ p.2 := by rw [← h2]; positivity
    have hy_sq : p.2 ^ 2 = a * r := by linarith
    have hy : p.2 = Real.sqrt (a * r) := by
      rw [← hy_sq, Real.sqrt_sq hy_nonneg]
    have hx_sq : p.1 ^ 2 = Real.sqrt (a * r) / b := by
      rw [eq_div_iff hb.ne', mul_comm, h2, hy]
    have hx_abs : |p.1| = Real.sqrt (Real.sqrt (a * r) / b) := by
      rw [← Real.sqrt_sq_eq_abs, hx_sq]
    exact ⟨eq_or_eq_neg_of_abs_eq hx_abs, hy⟩
  · rintro ⟨hx | hx, hy⟩
    · ext
      · simp only [map2_fst, hy, Real.sq_sqrt har.le]
        ring
      · simp only [map2_snd, hx, Real.sq_sqrt hdiv, hy]
        field_simp [hb.ne']
    · ext
      · simp only [map2_fst, hy, Real.sq_sqrt har.le]
        ring
      · simp only [map2_snd, hx, neg_sq, Real.sq_sqrt hdiv, hy]
        field_simp [hb.ne']

/-- At the positive fixed point of `map2 a b r` (`a * r > 0`, `b > 0`), the Jacobian has a real
eigenvalue strictly larger than `1` (saddle instability). -/
theorem map2_pos_fixedPoint_unstable {a b r : ℝ} (har : 0 < a * r) (hb : 0 < b) :
    let xStar := Real.sqrt (Real.sqrt (a * r) / b)
    let yStar := Real.sqrt (a * r)
    let lam := (1 + Real.sqrt (1 + 16 * b * xStar * yStar)) / 2
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      (map2Jacobian b (xStar, yStar)).mulVec v = lam • v ∧ 1 < lam := by
  intro xStar yStar lam
  have hypos : 0 < yStar := Real.sqrt_pos.mpr har
  have hxpos : 0 < xStar := Real.sqrt_pos.mpr (div_pos hypos hb)
  have hprod : 0 < 16 * b * xStar * yStar := by positivity
  have hdisc : 1 < Real.sqrt (1 + 16 * b * xStar * yStar) :=
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 + 16 * b * xStar * yStar) :=
        Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hlam_gt : 1 < lam := by dsimp only [lam]; linarith
  have hlam_sq : lam ^ 2 - lam = 4 * b * xStar * yStar := by
    dsimp only [lam]
    have hsq : Real.sqrt (1 + 16 * b * xStar * yStar) ^ 2 = 1 + 16 * b * xStar * yStar :=
      Real.sq_sqrt (by linarith)
    nlinarith
  refine ⟨![lam, 2 * b * xStar], ?_, ?_, hlam_gt⟩
  · intro hv
    have h0 : lam = 0 := by simpa using congrFun hv 0
    linarith
  · ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map2Jacobian,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map2Jacobian,
        Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

/-! ### Invariant Escape Trap & Divergence of Eq. (2) at Published Parameters -/

/-- **Invariant escape cone for `map2 a b r`**:
If `b > 0`, `0 ≤ M`, `0 ≤ Y`, `Y ≤ b * M ^ 2`, and `a * r < Y ^ 2`, then any point in the
cone `[M, ∞) × [Y, ∞)` stays in the cone forever with strictly growing first coordinate
`x_k ≥ x_0 + k * (Y ^ 2 - a * r)`. -/
theorem map2_escape_trap_iterate {a b r M Y : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hstep : Y ≤ b * M ^ 2) (hdrift : a * r < Y ^ 2) {p : ℝ × ℝ}
    (hp1 : M ≤ p.1) (hp2 : Y ≤ p.2) (k : ℕ) :
    M ≤ ((map2 a b r)^[k] p).1 ∧
      Y ≤ ((map2 a b r)^[k] p).2 ∧
      p.1 + (k : ℝ) * (Y ^ 2 - a * r) ≤ ((map2 a b r)^[k] p).1 := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
    exact ⟨hp1, hp2, le_rfl⟩
  | succ k ih =>
    rcases ih with ⟨hxM, hyY, hlin⟩
    rw [Function.iterate_succ_apply']
    have hysq : Y ^ 2 ≤ ((map2 a b r)^[k] p).2 ^ 2 := by nlinarith
    have hxsq : M ^ 2 ≤ ((map2 a b r)^[k] p).1 ^ 2 := by nlinarith
    have hxnext : ((map2 a b r)^[k] p).1 + (Y ^ 2 - a * r) ≤
        (map2 a b r ((map2 a b r)^[k] p)).1 := by
      simp only [map2_fst]
      linarith
    have hynext : Y ≤ (map2 a b r ((map2 a b r)^[k] p)).2 := by
      simp only [map2_snd]
      nlinarith
    refine ⟨by linarith, hynext, ?_⟩
    push_cast
    linarith

/-- Inside the escape cone of `map2 a b r`, both coordinates diverge to `+∞`. -/
theorem map2_escape_tendsto_atTop {a b r M Y : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hY : 0 ≤ Y)
    (hstep : Y ≤ b * M ^ 2) (hdrift : a * r < Y ^ 2) {p : ℝ × ℝ}
    (hp1 : M ≤ p.1) (hp2 : Y ≤ p.2) :
    Tendsto (fun n ↦ ((map2 a b r)^[n] p).1) atTop atTop ∧
      Tendsto (fun n ↦ ((map2 a b r)^[n] p).2) atTop atTop := by
  have hdpos : 0 < Y ^ 2 - a * r := sub_pos.mpr hdrift
  have h1 : Tendsto (fun n ↦ ((map2 a b r)^[n] p).1) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ p.1 + (n : ℝ) * (Y ^ 2 - a * r)) atTop atTop :=
      tendsto_atTop_add_const_left atTop p.1
        (Tendsto.atTop_mul_const hdpos tendsto_natCast_atTop_atTop)
    refine tendsto_atTop_mono (fun n ↦ ?_) hlin
    exact (map2_escape_trap_iterate hb hM hY hstep hdrift hp1 hp2 n).2.2
  have h2 : Tendsto (fun n ↦ ((map2 a b r)^[n] p).2) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h1 (max 1 (B / b))
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hm : N ≤ m := by omega
    have hxm : max 1 (B / b) ≤ ((map2 a b r)^[m] p).1 := hN m hm
    have hx1 : 1 ≤ ((map2 a b r)^[m] p).1 := le_trans (le_max_left _ _) hxm
    have hxB : B / b ≤ ((map2 a b r)^[m] p).1 := le_trans (le_max_right _ _) hxm
    rw [Function.iterate_succ_apply', map2_snd]
    have hsq : ((map2 a b r)^[m] p).1 ≤ ((map2 a b r)^[m] p).1 ^ 2 := by nlinarith
    have hmul : b * (B / b) ≤ b * ((map2 a b r)^[m] p).1 ^ 2 :=
      mul_le_mul_of_nonneg_left (le_trans hxB hsq) hb.le
    rwa [mul_div_cancel₀ B hb.ne'] at hmul
  exact ⟨h1, h2⟩

/-- **Formalization Note 1 (Divergence of literal Eq. (2) at published Section 4 parameters)**:
At the exact parameters reported in Section 4 (`paper.md`, lines 184–185 and Fig. 5 caption,
line 198) — `a = 0.5`, `b = 0.3`, `r = 2.35`, `x₀ = 0.1`, `y₀ = 0.1` — the 5th iterate of
the literal simultaneous map `map2` enters the invariant escape cone `[7, ∞) × [7/5, ∞)`,
so both coordinates diverge strictly to `+∞`. -/
theorem map2_paper_params_diverges :
    let a : ℝ := 1 / 2
    let b : ℝ := 3 / 10
    let r : ℝ := 47 / 20
    let p₀ : ℝ × ℝ := (1 / 10, 1 / 10)
    (7 ≤ ((map2 a b r)^[5] p₀).1 ∧ 7 / 5 ≤ ((map2 a b r)^[5] p₀).2) ∧
      Tendsto (fun n ↦ ((map2 a b r)^[n] p₀).1) atTop atTop ∧
      Tendsto (fun n ↦ ((map2 a b r)^[n] p₀).2) atTop atTop := by
  intro a b r p₀
  have h5 : 7 ≤ ((map2 a b r)^[5] p₀).1 ∧ 7 / 5 ≤ ((map2 a b r)^[5] p₀).2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq, map2, a, b, r, p₀]
    constructor <;> norm_num
  have hshift := map2_escape_tendsto_atTop
    (a := a) (b := b) (r := r) (M := 7) (Y := 7 / 5)
    (by norm_num [b]) (by norm_num) (by norm_num) (by norm_num [b])
    (by norm_num [a, r]) h5.1 h5.2
  have h1 : Tendsto (fun n ↦ ((map2 a b r)^[n] p₀).1) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 5]
    simpa [Function.iterate_add_apply] using hshift.1
  have h2 : Tendsto (fun n ↦ ((map2 a b r)^[n] p₀).2) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 5]
    simpa [Function.iterate_add_apply] using hshift.2
  exact ⟨h5, h1, h2⟩

/-! ### Sequential (Gauss–Seidel) Variant of Eq. (2) -/

/-- Sequential (Gauss–Seidel) update of Eq. (2), where `y_{n+1} = b * x_n ^ 2` is substituted
into `x_{n+1} = x_n + y_{n+1} ^ 2 - a * r`. -/
def map2Seq (a b r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (b * p.1 ^ 2) ^ 2 - a * r, b * p.1 ^ 2)

/-- The first coordinate of `map2Seq a b r` decouples into the 1D quartic polynomial map
`x ↦ x + b ^ 2 * x ^ 4 - a * r`. -/
theorem map2Seq_fst_iterate (a b r : ℝ) (p : ℝ × ℝ) (n : ℕ) :
    ((map2Seq a b r)^[n] p).1 = (fun x : ℝ ↦ x + b ^ 2 * x ^ 4 - a * r)^[n] p.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map2Seq, ih]
    ring

/-- The sequential variant `map2Seq a b r` has the exact same fixed points as `map2 a b r`. -/
theorem map2Seq_fixedPoint_iff (a b r : ℝ) (p : ℝ × ℝ) :
    map2Seq a b r p = p ↔ map2 a b r p = p := by
  constructor
  · intro hp
    have h2 : b * p.1 ^ 2 = p.2 := congrArg Prod.snd hp
    have h1 : p.1 + (b * p.1 ^ 2) ^ 2 - a * r = p.1 := congrArg Prod.fst hp
    rw [h2] at h1
    exact Prod.ext h1 h2
  · intro hp
    have h2 : b * p.1 ^ 2 = p.2 := congrArg Prod.snd hp
    have h1 : p.1 + p.2 ^ 2 - a * r = p.1 := congrArg Prod.fst hp
    rw [← h2] at h1
    exact Prod.ext h1 h2

/-! ### Non-Degenerate Joint-Hypothesis Witness -/

/-- Unconditional non-degenerate witness inhabiting the fixed-point instability theorem for
Eq. (1) at the paper's published parameter `r = 17` and the positive fixed-point instability
theorem for Eq. (2) at `(a, b, r) = (1/2, 3/10, 47/20)`. -/
theorem chaoticMaps_nonvacuity_witness :
    map1 17 (0, Real.pi / 2) = (0, Real.pi / 2) ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧
        (map1Jacobian 17 (0, Real.pi / 2)).mulVec v = (1 + Real.sqrt 17) • v ∧
        1 < 1 + Real.sqrt 17) ∧
      (0 < ((1 : ℝ) / 2) * (47 / 20) ∧ (0 : ℝ) < 3 / 10) := by
  have hfp : map1 17 (0, Real.pi / 2) = (0, Real.pi / 2) := by
    rw [map1_fixedPoint_iff (by norm_num)]
    exact ⟨rfl, ⟨0, by ring⟩⟩
  have hunst := map1_fixedPoint_unstable (r := 17) (by norm_num) hfp
  rcases hunst with hreal | ⟨_, hdet, _, _⟩
  · exact ⟨hfp, hreal, by norm_num, by norm_num⟩
  · exfalso
    rw [map1Jacobian_det, Real.cos_zero, Real.cosh_zero, Real.sin_pi_div_two] at hdet
    norm_num at hdet

end Papers.arxiv_2406_07560
