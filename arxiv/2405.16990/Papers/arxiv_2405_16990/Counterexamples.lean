module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Firouzi Parizi, A. Alijani, M. A.
   Dehghan, "Biframes and some of their properties", arXiv:2405.16990,
   https://arxiv.org/abs/2405.16990, DOI: https://doi.org/10.1186/s13660-022-02844-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16990.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Counterexamples

Compiling formal counterexamples on genuine Hilbert space carriers (`HilbertBasis ℕ 𝕜 H`,
`EuclideanSpace ℝ (Fin 2)`, and `EuclideanSpace ℂ (Fin 2)`) for the five mathematical and
computational discrepancies identified in `main.tex`
(`arXiv:2405.16990v1`), together with verified repairs.

## Main declarations

- Discrepancy 1 (`main.tex:272-285` Theorem 4.2(i) & `main.tex:418-431` Example 4.7(i)):
  `erratum1_f`, `erratum1_g`, `erratum1_x`,
  `erratum1_not_summable_at_harmonic`, `erratum1_not_isBiframe`,
  `erratum1_grouped_block_sum`, `erratum1_ordered_partial_sums_step`.
- Discrepancy 2 (`main.tex:230-249` Example 3.4): `erratum2_vec`,
  `erratum2_printed_g1_mismatch`, `erratum2_corrected_g1_formula`,
  `erratum2_printed_root_nonzero`.
- Discrepancy 3 (`main.tex:661-679` Example 6.6(i) & `main.tex:942-945` Corrigendum
  Item 1): `erratum3_F`, `erratum3_rotONB`, `erratum3_corrigendum_a_fails`,
  `erratum3_reflONB`, `erratum3_reflection_onb_witness`.
- Discrepancy 4 (`main.tex:955-957` Corrigendum Item 3): `erratum4_vec`, `erratum4_e`,
  `erratum4_delta`, `erratum4_f`, `erratum4_complex_pairframe_not_partition`.
- Discrepancy 5 (`main.tex:804-806` Example 6.13):
  `erratum5_printed_point_nonzero`.

See `README.md#formalization-notes` for full narrative discussion and source line references.
-/

public section

open Filter Set Topology InnerProductSpace
open scoped InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2405_16990

/-! ### Discrepancy 1: Unconditional summability failure in Example 4.7(i) -/

section Discrepancy1

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Repeated-basis sequence `{e₀, e₀, e₀, e₁, e₁, e₁, ...}` from Example 4.7(i). -/
noncomputable def erratum1_f (e : HilbertBasis ℕ 𝕜 H) : ℕ → H := fun k ↦ e (k / 3)

/-- Definitional equation for `erratum1_f`. -/
theorem erratum1_f_def (e : HilbertBasis ℕ 𝕜 H) :
    erratum1_f e = fun k ↦ e (k / 3) := by
  unfold erratum1_f
  rfl

/-- Pointwise evaluation of `erratum1_f`. -/
@[simp]
theorem erratum1_f_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    erratum1_f e k = e (k / 3) := by
  unfold erratum1_f
  rfl

/-- Compensating non-frame sequence `{2e₀, e₀, -e₀, (3/2)e₁, e₀, -e₀, ...}` from Example
4.7(i). -/
noncomputable def erratum1_g (e : HilbertBasis ℕ 𝕜 H) : ℕ → H := fun k ↦
  if k % 3 = 0 then
    RCLike.ofReal (K := 𝕜) (((k / 3 + 2 : ℕ) : ℝ) / ((k / 3 + 1 : ℕ) : ℝ)) • e (k / 3)
  else if k % 3 = 1 then
    e 0
  else
    -e 0

/-- Definitional equation for `erratum1_g`. -/
theorem erratum1_g_def (e : HilbertBasis ℕ 𝕜 H) :
    erratum1_g e = fun k ↦
      if k % 3 = 0 then
        RCLike.ofReal (K := 𝕜) (((k / 3 + 2 : ℕ) : ℝ) / ((k / 3 + 1 : ℕ) : ℝ)) • e (k / 3)
      else if k % 3 = 1 then
        e 0
      else
        -e 0 := by
  unfold erratum1_g
  rfl

/-- Pointwise evaluation of `erratum1_g`. -/
@[simp]
theorem erratum1_g_apply (e : HilbertBasis ℕ 𝕜 H) (k : ℕ) :
    erratum1_g e k =
      if k % 3 = 0 then
        RCLike.ofReal (K := 𝕜) (((k / 3 + 2 : ℕ) : ℝ) / ((k / 3 + 1 : ℕ) : ℝ)) • e (k / 3)
      else if k % 3 = 1 then
        e 0
      else
        -e 0 := by
  unfold erratum1_g
  rfl

private lemma erratum1_g_three_mul (e : HilbertBasis ℕ 𝕜 H) (m : ℕ) :
    erratum1_g e (3 * m) =
      RCLike.ofReal (K := 𝕜) (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) • e m := by
  have hm0 : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp [hm0, hdiv]

private lemma erratum1_g_three_mul_add_one (e : HilbertBasis ℕ 𝕜 H) (m : ℕ) :
    erratum1_g e (3 * m + 1) = e 0 := by
  have hm1 : (3 * m + 1) % 3 = 1 := by omega
  simp [erratum1_g, hm1]

private lemma erratum1_g_three_mul_add_two (e : HilbertBasis ℕ 𝕜 H) (m : ℕ) :
    erratum1_g e (3 * m + 2) = -e 0 := by
  have hm2 : (3 * m + 2) % 3 = 2 := by omega
  simp [erratum1_g, hm2]

private lemma summable_inv_nat_add_one_sq :
    Summable (fun m : ℕ ↦ ‖RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ)⁻¹)‖ ^ 2) := by
  have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  have hshift : Summable (fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
  refine hshift.congr fun m ↦ ?_
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  rw [RCLike.norm_ofReal, abs_of_pos hpos, one_div, inv_pow]

private lemma memℓp_inv_nat_add_one :
    Memℓp (fun m : ℕ ↦ RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ)⁻¹)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using (summable_inv_nat_add_one_sq (𝕜 := 𝕜))

/-- Harmonic test vector `x = ∑' m, (m + 1)⁻¹ • e m ∈ H`. -/
noncomputable def erratum1_x (e : HilbertBasis ℕ 𝕜 H) : H :=
  e.repr.symm ⟨fun m ↦ RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ)⁻¹), memℓp_inv_nat_add_one⟩

/-- Inner product of `e m` with `erratum1_x e`. -/
@[simp]
theorem erratum1_inner_x (e : HilbertBasis ℕ 𝕜 H) (m : ℕ) :
    ⟪e m, erratum1_x e⟫_𝕜 = RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ)⁻¹) := by
  rw [← e.repr_apply_apply]
  simp [erratum1_x]

/-- Along `x = erratum1_x e`, the scalar biframe series fails to be unconditionally summable
because its `k = 3 * m + 1` subsequence is `((m + 1 : ℕ) : ℝ)⁻¹`. -/
theorem erratum1_not_summable_at_harmonic (e : HilbertBasis ℕ 𝕜 H) :
    ¬ Summable (fun k ↦ ⟪erratum1_f e k, erratum1_x e⟫_𝕜 * ⟪erratum1_x e, erratum1_g e k⟫_𝕜) := by
  intro hsum
  have hinj : Function.Injective (fun m : ℕ ↦ 3 * m + 1) := by
    intro a b h; dsimp at h; omega
  have hsub := hsum.comp_injective hinj
  have hterm : (fun m : ℕ ↦
      ⟪erratum1_f e (3 * m + 1), erratum1_x e⟫_𝕜 *
        ⟪erratum1_x e, erratum1_g e (3 * m + 1)⟫_𝕜) =
      fun m : ℕ ↦ RCLike.ofReal (K := 𝕜) (((m + 1 : ℕ) : ℝ)⁻¹) := by
    funext m
    have hdiv : (3 * m + 1) / 3 = m := by omega
    rw [erratum1_f_apply, hdiv, erratum1_g_three_mul_add_one, erratum1_inner_x,
      ← inner_conj_symm (erratum1_x e) (e 0), erratum1_inner_x]
    simp
  change Summable (fun m : ℕ ↦
    ⟪erratum1_f e (3 * m + 1), erratum1_x e⟫_𝕜 *
      ⟪erratum1_x e, erratum1_g e (3 * m + 1)⟫_𝕜) at hsub
  rw [hterm] at hsub
  have hre : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) :=
    ((RCLike.reCLM (K := 𝕜)).summable hsub).congr fun m ↦ RCLike.ofReal_re _
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hre)

/-- Consequently, `(erratum1_f e, erratum1_g e)` is not an unconditionally summable biframe. -/
theorem erratum1_not_isBiframe (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsBiframe 𝕜 (erratum1_f e) (erratum1_g e) := by
  rw [isBiframe_iff]
  intro ⟨A, B, hAB⟩
  exact erratum1_not_summable_at_harmonic e (hAB.summable (erratum1_x e))

/-- Each 3-term block `{3m, 3m + 1, 3m + 2}` telescopes to `((m + 2) / (m + 1)) * ‖⟪e m, x⟫‖²`,
explaining why grouped block summation converges unconditionally while ungrouped summation
diverges. -/
theorem erratum1_grouped_block_sum (e : HilbertBasis ℕ 𝕜 H) (x : H) (m : ℕ) :
    (∑ r ∈ Finset.range 3,
      ⟪erratum1_f e (3 * m + r), x⟫_𝕜 * ⟪x, erratum1_g e (3 * m + r)⟫_𝕜) =
      RCLike.ofReal (K := 𝕜) (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) * ‖⟪e m, x⟫_𝕜‖ ^ 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, add_zero]
  have hd0 : (3 * m) / 3 = m := by omega
  have hd1 : (3 * m + 1) / 3 = m := by omega
  have hd2 : (3 * m + 2) / 3 = m := by omega
  rw [erratum1_f_apply, erratum1_f_apply, erratum1_f_apply, hd0, hd1, hd2,
    erratum1_g_three_mul, erratum1_g_three_mul_add_one, erratum1_g_three_mul_add_two,
    inner_smul_right, inner_neg_right]
  have hmul : ⟪e m, x⟫_𝕜 * ⟪x, e m⟫_𝕜 = RCLike.ofReal (K := 𝕜) (‖⟪e m, x⟫_𝕜‖ ^ 2) := by
    rw [← inner_conj_symm x (e m), mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]
  set c : ℝ := ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
  calc ⟪e m, x⟫_𝕜 * (RCLike.ofReal (K := 𝕜) c * ⟪x, e m⟫_𝕜) +
        ⟪e m, x⟫_𝕜 * ⟪x, e 0⟫_𝕜 + ⟪e m, x⟫_𝕜 * -⟪x, e 0⟫_𝕜
      = RCLike.ofReal (K := 𝕜) c * (⟪e m, x⟫_𝕜 * ⟪x, e m⟫_𝕜) := by ring
    _ = RCLike.ofReal (K := 𝕜) (c * ‖⟪e m, x⟫_𝕜‖ ^ 2) := by
        rw [hmul, ← RCLike.ofReal_mul]

/-- The partial vector sum increases by `⟪x, e (m + 1)⟫ • erratum1_g e (3 * (m + 1)) +
⟪x, e (m + 1)⟫ • e 0` between index `3 * (m + 1)` and `3 * (m + 1) + 2` before the `-e 0`
term at `3 * (m + 1) + 2` cancels the `e 0` drift. -/
theorem erratum1_ordered_partial_sums_step (e : HilbertBasis ℕ 𝕜 H) (x : H) (m : ℕ) :
    (∑ k ∈ Finset.range (3 * (m + 1) + 2), ⟪x, erratum1_f e k⟫_𝕜 • erratum1_g e k) -
      (∑ k ∈ Finset.range (3 * (m + 1)), ⟪x, erratum1_f e k⟫_𝕜 • erratum1_g e k) =
      ⟪x, e (m + 1)⟫_𝕜 • erratum1_g e (3 * (m + 1)) + ⟪x, e (m + 1)⟫_𝕜 • e 0 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_sub_cancel_left]
  have hd0 : (3 * (m + 1)) / 3 = m + 1 := by omega
  have hd1 : (3 * (m + 1) + 1) / 3 = m + 1 := by omega
  rw [erratum1_f_apply, erratum1_f_apply, hd0, hd1, erratum1_g_three_mul_add_one]

end Discrepancy1

/-! ### Discrepancy 2: Coefficient and root typos in Example 3.4 -/

section Discrepancy2

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from two real coordinates. -/
noncomputable def erratum2_vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- First coordinate of `erratum2_vec`. -/
@[simp]
theorem erratum2_vec_zero (a b : ℝ) : (erratum2_vec a b) 0 = a := by simp [erratum2_vec]

/-- Second coordinate of `erratum2_vec`. -/
@[simp]
theorem erratum2_vec_one (a b : ℝ) : (erratum2_vec a b) 1 = b := by simp [erratum2_vec]

private lemma euclidean2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- With the printed `g₁ = (-1, 175 / 2)` in Example 3.4, evaluating the pair-frame sum at
`x = (1, 0)` yields second coordinate `493 / 6 ≠ 3`. -/
theorem erratum2_printed_g1_mismatch :
    let f₁ := erratum2_vec 1 2
    let f₂ := erratum2_vec (8 / 7) 4
    let g₁ := erratum2_vec (-1) (175 / 2)
    let g₂ := erratum2_vec (7 / 4) (-14 / 3)
    let x := erratum2_vec 1 0
    (⟪x, f₁⟫_ℝ • g₁ + ⟪x, f₂⟫_ℝ • g₂) 1 = 493 / 6 ∧
      (⟪x, f₁⟫_ℝ • g₁ + ⟪x, f₂⟫_ℝ • g₂) 1 ≠ 3 := by
  dsimp only
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidean2_inner,
    erratum2_vec_zero, erratum2_vec_one]
  norm_num

/-- Replacing `175 / 2` by `175 / 21` yields the printed operator formula `(x + 5y, 3x - 2y)`. -/
theorem erratum2_corrected_g1_formula (x : EuclideanSpace ℝ (Fin 2)) :
    let f₁ := erratum2_vec 1 2
    let f₂ := erratum2_vec (8 / 7) 4
    let g₁' := erratum2_vec (-1) (175 / 21)
    let g₂ := erratum2_vec (7 / 4) (-14 / 3)
    ⟪x, f₁⟫_ℝ • g₁' + ⟪x, f₂⟫_ℝ • g₂ =
      erratum2_vec (x 0 + 5 * x 1) (3 * x 0 - 2 * x 1) := by
  dsimp only
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      euclidean2_inner, erratum2_vec_zero, erratum2_vec_one] <;>
    ring

private lemma sqrt_two_bounds : (141 / 100 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt_three_bounds : (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt_six_bounds : (244 / 100 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- At `x₀ = (-1 + √6 / 2, 1 / √2)`, neither `x² - y² + 8xy` nor `x² - 2y² + 8xy` vanishes,
whereas `x₁ = (-4 + 3√2, 1)` is a nonzero root of `x² - 2y² + 8xy = 0`. -/
theorem erratum2_printed_root_nonzero :
    let x₀ := erratum2_vec (-1 + Real.sqrt 6 / 2) (1 / Real.sqrt 2)
    let x₁ := erratum2_vec (-4 + 3 * Real.sqrt 2) 1
    x₀ 0 ^ 2 - x₀ 1 ^ 2 + 8 * x₀ 0 * x₀ 1 ≠ 0 ∧
      x₀ 0 ^ 2 - 2 * x₀ 1 ^ 2 + 8 * x₀ 0 * x₀ 1 ≠ 0 ∧
      x₁ ≠ 0 ∧
      x₁ 0 ^ 2 - 2 * x₁ 1 ^ 2 + 8 * x₁ 0 * x₁ 1 = 0 := by
  dsimp only
  simp only [erratum2_vec_zero, erratum2_vec_one]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
  have hs2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hs2]
  have h2 : (-1 + Real.sqrt 6 / 2) * (1 / Real.sqrt 2) =
      -(1 / 2) * Real.sqrt 2 + (1 / 2) * Real.sqrt 3 := by
    have hmul : Real.sqrt 6 * Real.sqrt 2 = 2 * Real.sqrt 3 := by
      calc Real.sqrt 6 * Real.sqrt 2 = (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 2 := by rw [hs6_eq]
        _ = (Real.sqrt 2 ^ 2) * Real.sqrt 3 := by ring
        _ = 2 * Real.sqrt 3 := by rw [hs2]
    field_simp [hs2_ne]
    nlinarith [hs2, hmul]
  obtain ⟨h2lo, h2hi⟩ := sqrt_two_bounds
  obtain ⟨h3lo, h3hi⟩ := sqrt_three_bounds
  obtain ⟨h6lo, h6hi⟩ := sqrt_six_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hexp : (-1 + Real.sqrt 6 / 2) ^ 2 - (1 / Real.sqrt 2) ^ 2 +
        8 * (-1 + Real.sqrt 6 / 2) * (1 / Real.sqrt 2) =
        2 - Real.sqrt 6 - 4 * Real.sqrt 2 + 4 * Real.sqrt 3 := by
      rw [h1, mul_assoc 8, h2]; linarith [hs6]
    linarith
  · intro heq
    have hexp : (-1 + Real.sqrt 6 / 2) ^ 2 - 2 * (1 / Real.sqrt 2) ^ 2 +
        8 * (-1 + Real.sqrt 6 / 2) * (1 / Real.sqrt 2) =
        3 / 2 - Real.sqrt 6 - 4 * Real.sqrt 2 + 4 * Real.sqrt 3 := by
      rw [h1, mul_assoc 8, h2]; linarith [hs6]
    linarith
  · intro hzero
    have hcoord : (erratum2_vec (-4 + 3 * Real.sqrt 2) 1) 1 =
        (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hzero
    simp at hcoord
  · linear_combination 9 * hs2

end Discrepancy2

/-! ### Discrepancy 3: Orientation restriction and Corrigendum Item 1 in Example 6.6(i) -/

section Discrepancy3

/-- The Riesz basis `F = {(-1, 2), (1, 0)}` of `ℝ²` from Example 6.6(i). -/
noncomputable def erratum3_F : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![erratum2_vec (-1) 2, erratum2_vec 1 0]

/-- Proper-rotation orthonormal basis `e_a = {(a, √(1 - a²)), (-√(1 - a²), a)}` of `ℝ²`. -/
noncomputable def erratum3_rotONB (a : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![erratum2_vec a (Real.sqrt (1 - a ^ 2)), erratum2_vec (-Real.sqrt (1 - a ^ 2)) a]

/-- Reflection orthonormal basis `δ = {(√(2/5), √(3/5)), (√(3/5), -√(2/5))}` of `ℝ²`. -/
noncomputable def erratum3_reflONB : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![erratum2_vec (Real.sqrt (2 / 5)) (Real.sqrt (3 / 5)),
    erratum2_vec (Real.sqrt (3 / 5)) (-Real.sqrt (2 / 5))]

private lemma orthonormal_fin2_iff (u : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    Orthonormal ℝ u ↔ ‖u 0‖ = 1 ∧ ‖u 1‖ = 1 ∧ ⟪u 0, u 1⟫_ℝ = 0 := by
  refine ⟨fun h ↦ ⟨h.1 0, h.1 1, h.2 (by decide)⟩, fun ⟨h0, h1, h01⟩ ↦ ⟨?_, ?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · rw [real_inner_comm]; exact h01
    · exact (hij rfl).elim

private lemma norm_eq_one_of_inner_self_eq_one (v : EuclideanSpace ℝ (Fin 2))
    (hv : ⟪v, v⟫_ℝ = 1) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hv]
  nlinarith [norm_nonneg v]

/-- For `a = -√(2/5)` (Corrigendum Item 1), `erratum3_rotONB a` is an orthonormal basis of `ℝ²`,
yet `(erratum3_rotONB a, erratum3_F)` is NOT a biframe because the quadratic form is negative at
`v = (1, 0)`. -/
theorem erratum3_corrigendum_a_fails :
    let a := -Real.sqrt (2 / 5)
    Orthonormal ℝ (erratum3_rotONB a) ∧ ¬ IsBiframe ℝ (erratum3_rotONB a) erratum3_F := by
  dsimp only
  have ha_sq : (-Real.sqrt (2 / 5)) ^ 2 = 2 / 5 := by rw [neg_sq, Real.sq_sqrt (by norm_num)]
  have h1a : 1 - (-Real.sqrt (2 / 5)) ^ 2 = 3 / 5 := by linarith
  have hs35 : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hs25 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [orthonormal_fin2_iff]
    refine ⟨norm_eq_one_of_inner_self_eq_one _ ?_, norm_eq_one_of_inner_self_eq_one _ ?_, ?_⟩
    · simp only [erratum3_rotONB, Matrix.cons_val_zero, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one, h1a]; linarith [hs25, hs35]
    · simp only [erratum3_rotONB, Matrix.cons_val_one, Matrix.cons_val_zero, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one, h1a]; linarith [hs25, hs35]
    · simp only [erratum3_rotONB, Matrix.cons_val_zero, Matrix.cons_val_one, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one, h1a]; ring
  · rw [isBiframe_iff]
    intro ⟨A, B, hAB⟩
    rw [isBiframeWithBounds_iff] at hAB
    obtain ⟨hA, hB, hquad⟩ := hAB
    obtain ⟨S, hsum, hlo, _⟩ := hquad (erratum2_vec 1 0)
    have hfin := hasSum_fintype (fun i : Fin 2 ↦
      ⟪erratum3_rotONB (-Real.sqrt (2 / 5)) i, erratum2_vec 1 0⟫_ℝ *
        ⟪erratum2_vec 1 0, erratum3_F i⟫_ℝ)
    have hSeq : S = Real.sqrt (2 / 5) - Real.sqrt (3 / 5) := by
      have hu := hsum.unique hfin
      simp only [Fin.sum_univ_two, erratum3_rotONB, erratum3_F, Matrix.cons_val_zero,
        Matrix.cons_val_one, euclidean2_inner, erratum2_vec_zero, erratum2_vec_one, h1a,
        RCLike.ofReal_real_eq_id, id_eq] at hu
      linarith
    have hlt : Real.sqrt (2 / 5) < Real.sqrt (3 / 5) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hnorm : ‖erratum2_vec 1 0‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, euclidean2_inner]; simp
    rw [hnorm, mul_one] at hlo
    linarith

/-- The reflection orthonormal basis `erratum3_reflONB` forms a biframe with `erratum3_F` on
`ℝ²` (with bounds `1 / 10` and `5`). -/
theorem erratum3_reflection_onb_witness :
    Orthonormal ℝ erratum3_reflONB ∧ IsBiframe ℝ erratum3_reflONB erratum3_F := by
  have hs35 : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hs25 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
  rw [isBiframe_iff]
  refine ⟨?_, ⟨1 / 10, 5, ?_⟩⟩
  · rw [orthonormal_fin2_iff]
    refine ⟨norm_eq_one_of_inner_self_eq_one _ ?_, norm_eq_one_of_inner_self_eq_one _ ?_, ?_⟩
    · simp only [erratum3_reflONB, Matrix.cons_val_zero, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one]; linarith [hs25, hs35]
    · simp only [erratum3_reflONB, Matrix.cons_val_one, Matrix.cons_val_zero, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one]; linarith [hs25, hs35]
    · simp only [erratum3_reflONB, Matrix.cons_val_zero, Matrix.cons_val_one, euclidean2_inner,
        erratum2_vec_zero, erratum2_vec_one]; ring
  · rw [isBiframeWithBounds_iff]
    refine ⟨by norm_num, by norm_num, fun v ↦ ?_⟩
    let d : ℝ := Real.sqrt (3 / 5)
    let c : ℝ := d - Real.sqrt (2 / 5)
    let Q : ℝ := ∑ i : Fin 2, ⟪erratum3_reflONB i, v⟫_ℝ * ⟪v, erratum3_F i⟫_ℝ
    have hd_lo : (77 / 100 : ℝ) < d := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hd_hi : d < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs25_hi : Real.sqrt (2 / 5) < 64 / 100 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs25_nonneg : 0 ≤ Real.sqrt (2 / 5) := Real.sqrt_nonneg _
    have hc_lo : (13 / 100 : ℝ) < c := by dsimp [c]; linarith
    have hc_nonneg : 0 ≤ c := by dsimp [c]; linarith
    have hc_lt1 : c < 1 := by dsimp [c]; linarith
    have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, euclidean2_inner]; ring
    refine ⟨Q, hasSum_fintype _, ?_, ?_⟩
    · have hQ : Q = c * (v 0 - v 1 / 2) ^ 2 + (2 * d - c / 4) * v 1 ^ 2 := by
        dsimp only [Q, c, d]
        simp only [Fin.sum_univ_two, erratum3_reflONB, erratum3_F, Matrix.cons_val_zero,
          Matrix.cons_val_one, euclidean2_inner, erratum2_vec_zero, erratum2_vec_one]
        ring
      have h1 : (13 / 100 : ℝ) * (v 0 - v 1 / 2) ^ 2 ≤ c * (v 0 - v 1 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hc_lo.le (sq_nonneg _)
      have h2 : (12 / 10 : ℝ) * v 1 ^ 2 ≤ (2 * d - c / 4) * v 1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (sq_nonneg _)
      have h3 : (1 / 10 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) ≤
          (13 / 100 : ℝ) * (v 0 - v 1 / 2) ^ 2 + (12 / 10 : ℝ) * v 1 ^ 2 := by
        nlinarith [sq_nonneg (v 0 - (13 / 6 : ℝ) * v 1), sq_nonneg (v 1)]
      rw [hQ, hnorm]; linarith
    · have hQ : Q = c * v 0 ^ 2 - c * v 0 * v 1 + 2 * d * v 1 ^ 2 := by
        dsimp only [Q, c, d]
        simp only [Fin.sum_univ_two, erratum3_reflONB, erratum3_F, Matrix.cons_val_zero,
          Matrix.cons_val_one, euclidean2_inner, erratum2_vec_zero, erratum2_vec_one]
        ring
      have h1 : c * v 0 ^ 2 ≤ 1 * v 0 ^ 2 :=
        mul_le_mul_of_nonneg_right hc_lt1.le (sq_nonneg _)
      have h2 : 2 * d * v 1 ^ 2 ≤ 2 * v 1 ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have h3 : -c * v 0 * v 1 ≤ (1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) := by
        nlinarith [sq_nonneg (c * v 0 + v 1), sq_nonneg (v 0), sq_nonneg (v 1)]
      rw [hQ, hnorm]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

end Discrepancy3

/-! ### Discrepancy 4: Non-disjointness of pair-frame equivalence classes over `ℂ` -/

section Discrepancy4

/-- Construct a vector in `EuclideanSpace ℂ (Fin 2)` from two complex coordinates. -/
noncomputable def erratum4_vec (a b : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

/-- First coordinate of `erratum4_vec`. -/
@[simp]
theorem erratum4_vec_zero (a b : ℂ) : (erratum4_vec a b) 0 = a := by simp [erratum4_vec]

/-- Second coordinate of `erratum4_vec`. -/
@[simp]
theorem erratum4_vec_one (a b : ℂ) : (erratum4_vec a b) 1 = b := by simp [erratum4_vec]

private lemma euclidean2_complex_inner (u v : EuclideanSpace ℂ (Fin 2)) :
    ⟪u, v⟫_ℂ = star (u 0) * v 0 + star (u 1) * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Standard orthonormal basis `e = {(1, 0), (0, 1)}` of `ℂ²`. -/
noncomputable def erratum4_e : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![erratum4_vec 1 0, erratum4_vec 0 1]

/-- Swapped orthonormal basis `δ = {(0, 1), (1, 0)}` of `ℂ²`. -/
noncomputable def erratum4_delta : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![erratum4_vec 0 1, erratum4_vec 1 0]

/-- Shared Riesz basis `f = {(0, 1), (1, 1)}` of `ℂ²`. -/
noncomputable def erratum4_f : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![erratum4_vec 0 1, erratum4_vec 1 1]

private lemma orthonormal_complex_fin2_iff (u : Fin 2 → EuclideanSpace ℂ (Fin 2)) :
    Orthonormal ℂ u ↔ ‖u 0‖ = 1 ∧ ‖u 1‖ = 1 ∧ ⟪u 0, u 1⟫_ℂ = 0 := by
  refine ⟨fun h ↦ ⟨h.1 0, h.1 1, h.2 (by decide)⟩, fun ⟨h0, h1, h01⟩ ↦ ⟨?_, ?_⟩⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact h01
    · dsimp only; rw [Fin.mk_one, Fin.zero_eta, ← inner_conj_symm (u 1) (u 0), h01, map_zero]
    · exact (hij rfl).elim

private lemma norm_complex_eq_one_of_inner_self_eq_one (v : EuclideanSpace ℂ (Fin 2))
    (hv : ⟪v, v⟫_ℂ = 1) : ‖v‖ = 1 := by
  have hsq : ‖v‖ ^ 2 = 1 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hv, RCLike.one_re]
  nlinarith [norm_nonneg v]

private noncomputable def erratum4_shearEquiv (swap : Bool) :
    EuclideanSpace ℂ (Fin 2) ≃L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ erratum4_vec (if swap then x 1 else x 0) (x 0 + x 1)
      map_add' := fun x y ↦ by cases swap <;> ext i <;> fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by cases swap <;> ext i <;> fin_cases i <;> simp <;> ring
      invFun := fun y ↦
        if swap then erratum4_vec (y 1 - y 0) (y 0) else erratum4_vec (y 0) (y 1 - y 0)
      left_inv := fun x ↦ by cases swap <;> ext i <;> fin_cases i <;> simp
      right_inv := fun y ↦ by cases swap <;> ext i <;> fin_cases i <;> simp }

/-- Over `ℂ²`, the distinct orthonormal bases `erratum4_e` and `erratum4_delta` both form pair
frames with `erratum4_f`, refuting Corrigendum Item 3's claim that `{[e_k]'}` partitions the
Riesz bases of a complex Hilbert space. -/
theorem erratum4_complex_pairframe_not_partition :
    Orthonormal ℂ erratum4_e ∧
      Orthonormal ℂ erratum4_delta ∧
      erratum4_e ≠ erratum4_delta ∧
      IsPairFrame ℂ erratum4_e erratum4_f ∧
      IsPairFrame ℂ erratum4_delta erratum4_f := by
  rw [isPairFrame_iff, isPairFrame_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [orthonormal_complex_fin2_iff]
    refine ⟨norm_complex_eq_one_of_inner_self_eq_one _ ?_,
      norm_complex_eq_one_of_inner_self_eq_one _ ?_, ?_⟩ <;>
      (simp only [erratum4_e, Matrix.cons_val_zero, Matrix.cons_val_one,
        euclidean2_complex_inner, erratum4_vec_zero, erratum4_vec_one]; norm_num)
  · rw [orthonormal_complex_fin2_iff]
    refine ⟨norm_complex_eq_one_of_inner_self_eq_one _ ?_,
      norm_complex_eq_one_of_inner_self_eq_one _ ?_, ?_⟩ <;>
      (simp only [erratum4_delta, Matrix.cons_val_zero, Matrix.cons_val_one,
        euclidean2_complex_inner, erratum4_vec_zero, erratum4_vec_one]; norm_num)
  · intro heq
    have h0 : (erratum4_e 0) 0 = (erratum4_delta 0) 0 :=
      congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (congr_fun heq 0)
    simp [erratum4_e, erratum4_delta] at h0
  · refine ⟨(erratum4_shearEquiv true : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ContinuousLinearMap.isUnit_iff_bijective.mpr (erratum4_shearEquiv true).bijective,
      fun x ↦ ?_⟩
    have heq : (∑ i : Fin 2, ⟪erratum4_e i, x⟫_ℂ • erratum4_f i) =
        erratum4_shearEquiv true x := by
      ext i
      fin_cases i <;>
        simp [erratum4_shearEquiv, Fin.sum_univ_two, erratum4_e, erratum4_f,
          euclidean2_complex_inner]
    simpa [heq] using hasSum_fintype (fun i : Fin 2 ↦ ⟪erratum4_e i, x⟫_ℂ • erratum4_f i)
  · refine ⟨(erratum4_shearEquiv false : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      ContinuousLinearMap.isUnit_iff_bijective.mpr (erratum4_shearEquiv false).bijective,
      fun x ↦ ?_⟩
    have heq : (∑ i : Fin 2, ⟪erratum4_delta i, x⟫_ℂ • erratum4_f i) =
        erratum4_shearEquiv false x := by
      ext i
      fin_cases i <;>
        simp [erratum4_shearEquiv, Fin.sum_univ_two, erratum4_delta, erratum4_f,
          euclidean2_complex_inner, add_comm]
    simpa [heq] using hasSum_fintype (fun i : Fin 2 ↦ ⟪erratum4_delta i, x⟫_ℂ • erratum4_f i)

end Discrepancy4

/-! ### Discrepancy 5: Coordinate-order typo in Example 6.13 -/

section Discrepancy5

/-- In Example 6.13, evaluating `-(4/5)xy + (13/5)y²` at the printed point `(1, 13/4)`
gives `1989 / 80 ≠ 0`, whereas `(13/4, 1)` is a nonzero root. -/
theorem erratum5_printed_point_nonzero :
    let x₁ := erratum2_vec 1 (13 / 4)
    let x₂ := erratum2_vec (13 / 4) 1
    (-(4 / 5) * x₁ 0 * x₁ 1 + (13 / 5) * x₁ 1 ^ 2 = 1989 / 80) ∧
      (-(4 / 5) * x₁ 0 * x₁ 1 + (13 / 5) * x₁ 1 ^ 2 ≠ 0) ∧
      (-(4 / 5) * x₂ 0 * x₂ 1 + (13 / 5) * x₂ 1 ^ 2 = 0) := by
  dsimp only
  simp only [erratum2_vec_zero, erratum2_vec_one]
  norm_num

end Discrepancy5

end Papers.arxiv_2405_16990
