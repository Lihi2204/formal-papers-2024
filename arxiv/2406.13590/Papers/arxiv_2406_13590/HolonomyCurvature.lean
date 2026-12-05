module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander R. Klotz, Caleb J. Anderson,
   Michael S. Dimitriyev, "Chirality Effects in Molecular Chainmail", arXiv:2406.13590 (v1),
   https://arxiv.org/abs/2406.13590, DOI: https://doi.org/10.1039/D4SM00729H. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2406_13590.DiscreteConnection

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Small-Angle Holonomy, Discrete Curvature, and Gauss Map Non-Closure

Formalizes small-angle linearization of `connectionR1` and `connectionR2`, the cubic holonomy
commutator expansion, the sign-convention repair for `eq:circuit_commutator_result`,
discrete curvatures, and Gauss map non-closure (`main.tex`,
`arXiv:2406.13590v1`).

## Main declarations

- `connectionR1_sub_linear_le`, `connectionR2_sub_linear_le`, `connectionR1_sub_linear_isBigO`,
  `connectionR2_sub_linear_isBigO`: quadratic and `O(t²)` linearization bounds (Eq. (19)).
- `displayedEq9Matrix`, `commutatorHolonomyApprox`: `1 + [A₁, A₂]` and `1 + [A₂, A₁]`.
- `circuitHolonomy_sub_commutatorHolonomyApprox_le`, `frameStep4_sub_commutatorHolonomyApprox_le`,
  `circuitHolonomy_sub_commutatorHolonomyApprox_isBigO`, `circuitHolonomy_transpose_approx_eq9`,
  `circuitHolonomy_transpose_sub_displayedEq9Matrix_isBigO`: `O(r³)` / `O(t³)` bounds.
- `eq_circuit_commutator_literal_ne`, `circuitHolonomy_ne_displayedEq9Matrix_witness`,
  `circuitHolonomy_sub_displayedEq9Matrix_not_isLittleO`: sign-convention disproofs (Eq. (9)
  `displayedEq9Matrix` approximates `(circuitHolonomy)ᵀ`, not `circuitHolonomy`, and is not
  even an `o(t²)` approximation when `θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0`).
- `discreteGaussCurvature`, `commutatorHolonomyApprox_zero_one_div_sq`, `nonAltGaussCurvature`,
  `altOptimalBend`, `altGaussCurvature`, `altMeanCurvature`, `frameNormal_step0`,
  `frameNormal_step4_nonAlt_ne`, `frameNormal_step4_nonAlt_pi_div_ten_ne`,
  `frameNormal_step4_diag_ne`, `frameNormal_step4_alt_ne`,
  `frameNormal_step4_half_pi_div_ten_ne`: curvatures and Gauss map normal non-closure.
- `gaussMapProjectedDoubleArea`, `gaussMapProjectedDoubleArea_nonAlt`,
  `gaussMapProjectedDoubleArea_nonAlt_neg`, `gaussMapProjectedDoubleArea_alt_eq`,
  `gaussMapProjectedDoubleArea_alt_pos`, `gaussMapProjectedDoubleArea_sub_le`,
  `gaussMapProjectedDoubleArea_sub_isBigO`: Gauss map loop orientation (`Fig. 9(g)–(h)`).
-/

public section

namespace Papers.arxiv_2406_13590

open Matrix Asymptotics
open scoped Topology

noncomputable section

/-! ### Elementary Trigonometric and Matrix Entry Helpers -/

private lemma abs_add3_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le (a + b) c).trans (add_le_add (abs_add_le a b) le_rfl)

private lemma abs_add5_le (a b c d e : ℝ) :
    |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
  (abs_add3_le (a + b + c) d e).trans (add_le_add (add_le_add (abs_add3_le a b c) le_rfl) le_rfl)

private lemma abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma abs_neg_mul_sub_neg {a b c : ℝ} : |-a * b - -c| = |a * b - c| := by
  rw [show -a * b - -c = -(a * b - c) by ring, abs_neg]

private lemma sq_le_sq_of_abs_le {x r : ℝ} (hx : |x| ≤ r) : x ^ 2 ≤ r ^ 2 := by
  rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2

private lemma pow4_le_pow3 {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) : r ^ 4 ≤ r ^ 3 :=
  (show r ^ 4 = r ^ 3 * r by ring).trans_le
    ((mul_le_mul_of_nonneg_left hr (pow_nonneg hr0 3)).trans_eq (mul_one _))

private lemma matrix_of_abs_le {r00 r01 r02 r10 r11 r12 r20 r21 r22 B : ℝ}
    (h00 : |r00| ≤ B) (h01 : |r01| ≤ B) (h02 : |r02| ≤ B) (h10 : |r10| ≤ B)
    (h11 : |r11| ≤ B) (h12 : |r12| ≤ B) (h20 : |r20| ≤ B) (h21 : |r21| ≤ B)
    (h22 : |r22| ≤ B) (i j : Fin 3) :
    |(![![r00, r01, r02], ![r10, r11, r12], ![r20, r21, r22]] : Fin 3 → Fin 3 → ℝ) i j| ≤ B := by
  fin_cases i <;> fin_cases j <;> first
    | simpa using h00 | simpa using h01 | simpa using h02 | simpa using h10 | simpa using h11
    | simpa using h12 | simpa using h20 | simpa using h21 | simpa using h22

private lemma matrix_of_sub_abs_le
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 b00 b01 b02 b10 b11 b12 b20 b21 b22 B : ℝ}
    (h00 : |a00 - b00| ≤ B) (h01 : |a01 - b01| ≤ B) (h02 : |a02 - b02| ≤ B)
    (h10 : |a10 - b10| ≤ B) (h11 : |a11 - b11| ≤ B) (h12 : |a12 - b12| ≤ B)
    (h20 : |a20 - b20| ≤ B) (h21 : |a21 - b21| ≤ B) (h22 : |a22 - b22| ≤ B) (i j : Fin 3) :
    |(![![a00, a01, a02], ![a10, a11, a12], ![a20, a21, a22]] : Fin 3 → Fin 3 → ℝ) i j -
      (![![b00, b01, b02], ![b10, b11, b12], ![b20, b21, b22]] : Fin 3 → Fin 3 → ℝ) i j| ≤ B := by
  fin_cases i <;> fin_cases j <;> first
    | simpa using h00 | simpa using h01 | simpa using h02 | simpa using h10 | simpa using h11
    | simpa using h12 | simpa using h20 | simpa using h21 | simpa using h22

private lemma abs_cos_sub_one_le (x : ℝ) : |Real.cos x - 1| ≤ x ^ 2 / 2 :=
  abs_sub_le_iff.mpr ⟨by linarith [Real.cos_le_one x, sq_nonneg x],
    by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]⟩

private lemma abs_sin_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) : |Real.sin x - x| ≤ x ^ 2 := by
  have h1 := abs_sin_sub_linear_le x
  have h3 : |x| ^ 3 ≤ x ^ 2 := (show |x| ^ 3 = |x| ^ 2 * |x| by ring).trans_le
    ((mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans_eq (by rw [mul_one, sq_abs]))
  linarith [sq_nonneg x]

private lemma abs_sin_sub_le_cube {x r : ℝ} (hx : |x| ≤ r) : |Real.sin x - x| ≤ r ^ 3 / 6 :=
  (abs_sin_sub_linear_le x).trans (by linarith [pow_le_pow_left₀ (abs_nonneg _) hx 3])

private lemma abs_sin_mul_sin_le_sq (x y : ℝ) : |Real.sin x * Real.sin y| ≤ x ^ 2 + y ^ 2 := by
  rw [abs_mul]
  have hss : |Real.sin x| * |Real.sin y| ≤ |x| * |y| :=
    mul_le_mul Real.abs_sin_le_abs Real.abs_sin_le_abs (abs_nonneg _) (abs_nonneg _)
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, sq_nonneg x, sq_nonneg y]

private lemma abs_sin_mul_cos_sub_le_sq {x : ℝ} (y : ℝ) (hx : |x| ≤ 1) :
    |Real.sin x * Real.cos y - x| ≤ x ^ 2 + y ^ 2 := by
  have ht1 : |(Real.sin x - x) * Real.cos y| ≤ x ^ 2 := by
    rw [abs_mul]; exact (mul_le_mul (abs_sin_sub_le_sq hx) (Real.abs_cos_le_one y)
      (abs_nonneg _) (sq_nonneg x)).trans_eq (mul_one _)
  have ht2 : |x * (Real.cos y - 1)| ≤ y ^ 2 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hx (abs_cos_sub_one_le y)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [show Real.sin x * Real.cos y - x = (Real.sin x - x) * Real.cos y + x * (Real.cos y - 1)
    by ring]
  exact (abs_add_le _ _).trans (by linarith [sq_nonneg y])

private lemma abs_cos_mul_cos_sub_one_le_sq (x y : ℝ) :
    |Real.cos x * Real.cos y - 1| ≤ x ^ 2 + y ^ 2 := by
  have ht1 : |(Real.cos x - 1) * Real.cos y| ≤ x ^ 2 / 2 := by
    rw [abs_mul]; exact (mul_le_mul (abs_cos_sub_one_le x) (Real.abs_cos_le_one y)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [show Real.cos x * Real.cos y - 1 = (Real.cos x - 1) * Real.cos y + (Real.cos y - 1) by ring]
  exact (abs_add_le _ _).trans (by linarith [abs_cos_sub_one_le y, sq_nonneg x, sq_nonneg y])

private def swap01 : Fin 3 → Fin 3 | 0 => 1 | 1 => 0 | 2 => 2

private lemma connectionR2_entry (θ ψ : ℝ) (i j : Fin 3) :
    connectionR2 θ ψ i j = connectionR1 θ (-ψ) (swap01 i) (swap01 j) := by
  fin_cases i <;> fin_cases j <;> simp [swap01, Real.sin_neg, Real.cos_neg]

private lemma one_add_genA1_apply (θ₁ ψ₁ : ℝ) (i j : Fin 3) : (1 + genA1 θ₁ ψ₁) i j =
    (![![1, 0, -θ₁], ![0, 1, -ψ₁], ![θ₁, ψ₁, 1]] : Fin 3 → Fin 3 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;> simp [genA1_apply]

private lemma one_add_genA2_entry (θ ψ : ℝ) (i j : Fin 3) :
    (1 + genA2 θ ψ) i j = (1 + genA1 θ (-ψ)) (swap01 i) (swap01 j) := by
  fin_cases i <;> fin_cases j <;> simp [swap01, genA1_apply, genA2_apply]

private lemma eventually_abs_mul_le (M : ℝ) (hM : 0 < M) : ∀ᶠ t : ℝ in 𝓝 0, |t| * M ≤ 1 := by
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ M⁻¹ := Metric.eventually_nhds_iff.mpr
    ⟨M⁻¹, by positivity, fun {y} hy ↦ by rw [Real.dist_eq, sub_zero] at hy; exact hy.le⟩
  filter_upwards [hmem] with t ht
  exact (mul_le_mul_of_nonneg_right ht hM.le).trans_eq (inv_mul_cancel₀ hM.ne')

private lemma ray_isBigO_sq {f : ℝ → ℝ → ℝ} (θ ψ : ℝ)
    (hf : ∀ a b, |a| ≤ 1 → |b| ≤ 1 → |f a b| ≤ a ^ 2 + b ^ 2) :
    (fun t : ℝ ↦ f (t * θ) (t * ψ)) =O[𝓝 0] fun t ↦ t ^ 2 := by
  refine IsBigO.of_bound (θ ^ 2 + ψ ^ 2) ?_
  filter_upwards [eventually_abs_mul_le (|θ| + 1) (by positivity),
    eventually_abs_mul_le (|ψ| + 1) (by positivity)] with t ht1 ht2
  have h1 : |t * θ| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg t]
  have h2 : |t * ψ| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg t]
  have hrhs : (t * θ) ^ 2 + (t * ψ) ^ 2 = (θ ^ 2 + ψ ^ 2) * |t ^ 2| := by
    rw [abs_of_nonneg (sq_nonneg t)]; ring
  simpa [Real.norm_eq_abs, hrhs] using hf _ _ h1 h2

/-! ### Small-Angle Linearization of `connectionR1` and `connectionR2` -/

/-- Quadratic entrywise error bound for `connectionR1 θ₁ ψ₁ ≈ 1 + genA1 θ₁ ψ₁`. -/
theorem connectionR1_sub_linear_le {θ₁ ψ₁ : ℝ} (hθ : |θ₁| ≤ 1) (hψ : |ψ₁| ≤ 1) (i j : Fin 3) :
    |connectionR1 θ₁ ψ₁ i j - (1 + genA1 θ₁ ψ₁) i j| ≤ θ₁ ^ 2 + ψ₁ ^ 2 := by
  rw [connectionR1_apply, one_add_genA1_apply]
  refine matrix_of_sub_abs_le
    (by linarith [abs_cos_sub_one_le θ₁, sq_nonneg θ₁, sq_nonneg ψ₁])
    (by rw [sub_zero, neg_mul, abs_neg]; exact abs_sin_mul_sin_le_sq θ₁ ψ₁)
    (by rw [abs_neg_mul_sub_neg]; exact abs_sin_mul_cos_sub_le_sq ψ₁ hθ)
    (by rw [sub_self, abs_zero]; positivity)
    (by linarith [abs_cos_sub_one_le ψ₁, sq_nonneg θ₁, sq_nonneg ψ₁])
    (by rw [show -Real.sin ψ₁ - -ψ₁ = -(Real.sin ψ₁ - ψ₁) by ring, abs_neg]
        linarith [abs_sin_sub_le_sq hψ, sq_nonneg θ₁])
    (by linarith [abs_sin_sub_le_sq hθ, sq_nonneg ψ₁])
    (by rw [mul_comm]; linarith [abs_sin_mul_cos_sub_le_sq θ₁ hψ])
    (abs_cos_mul_cos_sub_one_le_sq θ₁ ψ₁) i j

/-- Quadratic entrywise error bound for `connectionR2 θ₂ ψ₂ ≈ 1 + genA2 θ₂ ψ₂`. -/
theorem connectionR2_sub_linear_le {θ₂ ψ₂ : ℝ} (hθ : |θ₂| ≤ 1) (hψ : |ψ₂| ≤ 1) (i j : Fin 3) :
    |connectionR2 θ₂ ψ₂ i j - (1 + genA2 θ₂ ψ₂) i j| ≤ θ₂ ^ 2 + ψ₂ ^ 2 := by
  rw [connectionR2_entry, one_add_genA2_entry]
  exact (connectionR1_sub_linear_le hθ (by rwa [abs_neg] : |-ψ₂| ≤ 1)
    (swap01 i) (swap01 j)).trans_eq (by ring)

/-- Entrywise `O(t²)` asymptotic linearization bound for `connectionR1` along `t ↦ (tθ₁, tψ₁)`. -/
theorem connectionR1_sub_linear_isBigO (θ₁ ψ₁ : ℝ) (i j : Fin 3) :
    (fun t : ℝ ↦ connectionR1 (t * θ₁) (t * ψ₁) i j - (1 + genA1 (t * θ₁) (t * ψ₁)) i j)
      =O[𝓝 0] fun t ↦ t ^ 2 :=
  ray_isBigO_sq θ₁ ψ₁ fun _ _ ha hb ↦ connectionR1_sub_linear_le ha hb i j

/-- Entrywise `O(t²)` asymptotic linearization bound for `connectionR2` along `t ↦ (tθ₂, tψ₂)`. -/
theorem connectionR2_sub_linear_isBigO (θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    (fun t : ℝ ↦ connectionR2 (t * θ₂) (t * ψ₂) i j - (1 + genA2 (t * θ₂) (t * ψ₂)) i j)
      =O[𝓝 0] fun t ↦ t ^ 2 :=
  ray_isBigO_sq θ₂ ψ₂ fun _ _ ha hb ↦ connectionR2_sub_linear_le ha hb i j

/-! ### Holonomy Commutator Matrices and Small-Angle Approximation -/

/-- Displayed small-angle holonomy matrix `1 + [A₁, A₂]` approximating `(circuitHolonomy)ᵀ`. -/
def displayedEq9Matrix (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, -(θ₁ * θ₂ + ψ₁ * ψ₂), 0], ![θ₁ * θ₂ + ψ₁ * ψ₂, 1, 0], ![0, 0, 1]]

/-- Small-angle holonomy commutator matrix `1 + [A₂, A₁]` approximating `circuitHolonomy`. -/
def commutatorHolonomyApprox (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + (genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁ - genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂)

theorem displayedEq9Matrix_def (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ =
    Matrix.of ![![1, -(θ₁ * θ₂ + ψ₁ * ψ₂), 0], ![θ₁ * θ₂ + ψ₁ * ψ₂, 1, 0], ![0, 0, 1]] := by rfl

@[simp]
theorem displayedEq9Matrix_apply (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ i j = (![![1, -(θ₁ * θ₂ + ψ₁ * ψ₂), 0],
      ![θ₁ * θ₂ + ψ₁ * ψ₂, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) i j := by rfl

theorem commutatorHolonomyApprox_def (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ =
    1 + (genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁ - genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂) := by rfl

@[simp]
theorem commutatorHolonomyApprox_apply (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ i j = (![![1, θ₁ * θ₂ + ψ₁ * ψ₂, 0],
      ![-(θ₁ * θ₂ + ψ₁ * ψ₂), 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℝ) i j := by
  rw [commutatorHolonomyApprox_def, genA2_lie_genA1]; fin_cases i <;> fin_cases j <;> simp

/-- `displayedEq9Matrix` equals `1 + (A₁ A₂ - A₂ A₁)`. -/
theorem displayedEq9Matrix_eq_one_add_lie (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ =
    1 + (genA1 θ₁ ψ₁ * genA2 θ₂ ψ₂ - genA2 θ₂ ψ₂ * genA1 θ₁ ψ₁) := by
  rw [genA1_lie_genA2]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `commutatorHolonomyApprox` is the matrix transpose of `displayedEq9Matrix`. -/
theorem commutatorHolonomyApprox_eq_transpose_displayedEq9 (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ = (displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂)ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `displayedEq9Matrix` is the matrix transpose of `commutatorHolonomyApprox`. -/
theorem displayedEq9Matrix_eq_transpose_commutatorHolonomyApprox (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ = (commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂)ᵀ := by
  rw [commutatorHolonomyApprox_eq_transpose_displayedEq9, Matrix.transpose_transpose]

/-! ### Second-Order Expansion Helpers for the `O(r³)` Holonomy Estimate -/

private def quadB1 (θ₁ ψ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![-(θ₁ ^ 2 / 2), -(θ₁ * ψ₁), 0], ![0, -(ψ₁ ^ 2 / 2), 0], ![0, 0, -(θ₁ ^ 2 + ψ₁ ^ 2) / 2]]

private def quadB2 (θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ quadB1 θ₂ (-ψ₂) (swap01 i) (swap01 j)

private def approxR1 (θ₁ ψ₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of
  ![![1 - θ₁ ^ 2 / 2, -(θ₁ * ψ₁), -θ₁], ![0, 1 - ψ₁ ^ 2 / 2, -ψ₁],
    ![θ₁, ψ₁, 1 - (θ₁ ^ 2 + ψ₁ ^ 2) / 2]]

private def approxR2 (θ₂ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ approxR1 θ₂ (-ψ₂) (swap01 i) (swap01 j)

private lemma approxR1_eq (θ₁ ψ₁ : ℝ) : approxR1 θ₁ ψ₁ = 1 + genA1 θ₁ ψ₁ + quadB1 θ₁ ψ₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [approxR1, quadB1, genA1_apply, sub_eq_add_neg]; ring

private lemma approxR2_eq (θ₂ ψ₂ : ℝ) : approxR2 θ₂ ψ₂ = 1 + genA2 θ₂ ψ₂ + quadB2 θ₂ ψ₂ := by
  ext i j; have h := congrFun (congrFun (approxR1_eq θ₂ (-ψ₂)) (swap01 i)) (swap01 j)
  change _ = (1 + genA2 θ₂ ψ₂) i j + quadB2 θ₂ ψ₂ i j; rw [one_add_genA2_entry]; exact h

private lemma quadB1_transpose_add (θ₁ ψ₁ : ℝ) :
    (quadB1 θ₁ ψ₁)ᵀ + quadB1 θ₁ ψ₁ = genA1 θ₁ ψ₁ * genA1 θ₁ ψ₁ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quadB1, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma quadB2_transpose_add (θ₂ ψ₂ : ℝ) :
    (quadB2 θ₂ ψ₂)ᵀ + quadB2 θ₂ ψ₂ = genA2 θ₂ ψ₂ * genA2 θ₂ ψ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [quadB2, quadB1, swap01, Matrix.mul_apply, Fin.sum_univ_three, Function.swap] <;> ring

private lemma matrix_mul_entry_abs_le {A B : Matrix (Fin 3) (Fin 3) ℝ} {a b : ℝ}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b)
    (ha0 : 0 ≤ a) (i j : Fin 3) : |(A * B) i j| ≤ 3 * a * b := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hk : ∀ k : Fin 3, |A i k * B k j| ≤ a * b := fun k ↦ by
    rw [abs_mul]; exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ha0
  linarith [abs_add3_le (A i 0 * B 0 j) (A i 1 * B 1 j) (A i 2 * B 2 j), hk 0, hk 1, hk 2]

private lemma matrix_mul_sub_mul_le {A₁ A₂ B₁ B₂ : Matrix (Fin 3) (Fin 3) ℝ}
    {a₁ b₂ e₁ e₂ : ℝ} (ha₁ : ∀ i j, |A₁ i j| ≤ a₁) (hb₂ : ∀ i j, |B₂ i j| ≤ b₂)
    (he₁ : ∀ i j, |(A₁ - B₁) i j| ≤ e₁) (he₂ : ∀ i j, |(A₂ - B₂) i j| ≤ e₂)
    (ha₁0 : 0 ≤ a₁) (he₁0 : 0 ≤ e₁) (i j : Fin 3) :
    |(A₁ * A₂ - B₁ * B₂) i j| ≤ 3 * (a₁ * e₂ + e₁ * b₂) := by
  rw [show A₁ * A₂ - B₁ * B₂ = A₁ * (A₂ - B₂) + (A₁ - B₁) * B₂ by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
  have h1 := matrix_mul_entry_abs_le ha₁ he₂ ha₁0 i j
  have h2 := matrix_mul_entry_abs_le he₁ hb₂ he₁0 i j
  rw [Matrix.add_apply]; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_sin_mul_sin_sub_prod_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1) :
    |Real.sin x * Real.sin y - x * y| ≤ r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  have ht1 : |(Real.sin x - x) * Real.sin y| ≤ r ^ 3 / 6 := by
    rw [abs_mul]; exact (mul_le_mul (abs_sin_sub_le_cube hx) (Real.abs_sin_le_one y)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have ht2 : |x * (Real.sin y - y)| ≤ r ^ 3 / 6 := by
    rw [abs_mul]; exact (mul_le_mul (hx.trans hr) (abs_sin_sub_le_cube hy)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [show Real.sin x * Real.sin y - x * y = (Real.sin x - x) * Real.sin y + x * (Real.sin y - y)
    by ring]
  exact (abs_add_le _ _).trans (by linarith [pow_nonneg hr0 3])

private lemma abs_sin_mul_cos_sub_le_cube {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |Real.sin x * Real.cos y - x| ≤ r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx; have hy2 := sq_le_sq_of_abs_le hy
  have ht1 : |(Real.sin x - x) * Real.cos y| ≤ r ^ 3 / 6 := by
    rw [abs_mul]; exact (mul_le_mul (abs_sin_sub_le_cube hx) (Real.abs_cos_le_one y)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have ht2 : |x * (Real.cos y - 1)| ≤ r ^ 3 / 2 := by
    rw [abs_mul]; exact (mul_le_mul hx (show |Real.cos y - 1| ≤ r ^ 2 / 2 by
      linarith [abs_cos_sub_one_le y]) (abs_nonneg _) hr0).trans_eq (by ring)
  rw [show Real.sin x * Real.cos y - x = (Real.sin x - x) * Real.cos y + x * (Real.cos y - 1)
    by ring]
  exact (abs_add_le _ _).trans (by linarith [pow_nonneg hr0 3])

private lemma abs_cos_sub_quad_le_quart {x r : ℝ} (hx : |x| ≤ r) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ r ^ 4 / 24 :=
  (abs_cos_sub_quad_le x).trans (by linarith [pow_le_pow_left₀ (abs_nonneg _) hx 4])

private lemma abs_cos_mul_cos_sub_quad_le_cube {x y r : ℝ}
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hr : r ≤ 1) :
    |Real.cos x * Real.cos y - (1 - (x ^ 2 + y ^ 2) / 2)| ≤ r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx; have hr43 := pow4_le_pow3 hr0 hr
  have hx2 := sq_le_sq_of_abs_le hx; have hy2 := sq_le_sq_of_abs_le hy
  have ht1 : |(Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y| ≤ r ^ 4 / 24 := by
    rw [abs_mul]; exact (mul_le_mul (abs_cos_sub_quad_le_quart hx) (Real.abs_cos_le_one y)
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  have ht3 : |-(x ^ 2 / 2 * (Real.cos y - 1))| ≤ r ^ 4 / 4 := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)]
    exact (mul_le_mul (show x ^ 2 / 2 ≤ r ^ 2 / 2 by linarith)
      (show |Real.cos y - 1| ≤ r ^ 2 / 2 by linarith [abs_cos_sub_one_le y])
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show Real.cos x * Real.cos y - (1 - (x ^ 2 + y ^ 2) / 2) =
    (Real.cos x - (1 - x ^ 2 / 2)) * Real.cos y + (Real.cos y - (1 - y ^ 2 / 2)) +
      (-(x ^ 2 / 2 * (Real.cos y - 1))) by ring]
  exact (abs_add3_le _ _ _).trans (by linarith [abs_cos_sub_quad_le_quart hy, pow_nonneg hr0 3])

private lemma abs_cos_sub_quad_le_cube {x r : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg x).trans hx
  linarith [abs_cos_sub_quad_le_quart hx, pow4_le_pow3 hr0 hr, pow_nonneg hr0 3]

private lemma connectionR1_sub_approxR1_le {θ₁ ψ₁ r : ℝ}
    (hθ : |θ₁| ≤ r) (hψ : |ψ₁| ≤ r) (hr : r ≤ 1) (i j : Fin 3) :
    |connectionR1 θ₁ ψ₁ i j - approxR1 θ₁ ψ₁ i j| ≤ r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ
  rw [connectionR1_apply]; dsimp only [approxR1, Matrix.of_apply]
  refine matrix_of_sub_abs_le (abs_cos_sub_quad_le_cube hθ hr)
    (by rw [abs_neg_mul_sub_neg]; exact abs_sin_mul_sin_sub_prod_le hθ hψ hr)
    (by rw [abs_neg_mul_sub_neg]; exact abs_sin_mul_cos_sub_le_cube hθ hψ)
    (by rw [sub_self, abs_zero]; positivity) (abs_cos_sub_quad_le_cube hψ hr)
    (by rw [show -Real.sin ψ₁ - -ψ₁ = -(Real.sin ψ₁ - ψ₁) by ring, abs_neg]
        linarith [abs_sin_sub_le_cube hψ, pow_nonneg hr0 3])
    (by linarith [abs_sin_sub_le_cube hθ, pow_nonneg hr0 3])
    (by rw [mul_comm]; exact abs_sin_mul_cos_sub_le_cube hψ hθ)
    (abs_cos_mul_cos_sub_quad_le_cube hθ hψ hr) i j

private lemma connectionR2_sub_approxR2_le {θ₂ ψ₂ r : ℝ}
    (hθ : |θ₂| ≤ r) (hψ : |ψ₂| ≤ r) (hr : r ≤ 1) (i j : Fin 3) :
    |connectionR2 θ₂ ψ₂ i j - approxR2 θ₂ ψ₂ i j| ≤ r ^ 3 := by
  rw [connectionR2_entry]; dsimp only [approxR2, Matrix.of_apply]
  exact connectionR1_sub_approxR1_le hθ (by rwa [abs_neg] : |-ψ₂| ≤ r) hr (swap01 i) (swap01 j)

private lemma so3_entry_abs_le_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3) : |M i j| ≤ 1 := by
  have hcol := (Matrix.mem_specialOrthogonalGroup_iff.mp hM).1
  rw [Matrix.mem_orthogonalGroup_iff'] at hcol
  have hjj : (Mᵀ * M) j j = 1 := by rw [hcol, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hjj; simp only [Matrix.transpose_apply] at hjj
  have h0 : |M 0 j| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (M 1 j), sq_nonneg (M 2 j)],
    by nlinarith [sq_nonneg (M 1 j), sq_nonneg (M 2 j)]⟩
  have h1 : |M 1 j| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 2 j)],
    by nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 2 j)]⟩
  have h2 : |M 2 j| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 1 j)],
    by nlinarith [sq_nonneg (M 0 j), sq_nonneg (M 1 j)]⟩
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

private lemma approxR1_entry_abs_le_one {θ₁ ψ₁ : ℝ} (hθ : |θ₁| ≤ 1) (hψ : |ψ₁| ≤ 1)
    (i j : Fin 3) : |approxR1 θ₁ ψ₁ i j| ≤ 1 := by
  have hθ2 : θ₁ ^ 2 ≤ 1 := (sq_le_sq_of_abs_le hθ).trans_eq (one_pow 2)
  have hψ2 : ψ₁ ^ 2 ≤ 1 := (sq_le_sq_of_abs_le hψ).trans_eq (one_pow 2)
  dsimp only [approxR1, Matrix.of_apply]
  refine matrix_of_abs_le (by rw [abs_le]; constructor <;> linarith [sq_nonneg θ₁])
    (by rw [abs_neg]; exact abs_mul_le_one hθ hψ) (by rwa [abs_neg])
    (by rw [abs_zero]; exact zero_le_one) (by rw [abs_le]; constructor <;> linarith [sq_nonneg ψ₁])
    (by rwa [abs_neg]) hθ hψ (by rw [abs_le]; constructor <;> linarith [sq_nonneg θ₁, sq_nonneg ψ₁])
    i j

private lemma approxR2_entry_abs_le_one {θ₂ ψ₂ : ℝ} (hθ : |θ₂| ≤ 1) (hψ : |ψ₂| ≤ 1)
    (i j : Fin 3) : |approxR2 θ₂ ψ₂ i j| ≤ 1 :=
  approxR1_entry_abs_le_one hθ (by rwa [abs_neg] : |-ψ₂| ≤ 1) (swap01 i) (swap01 j)

private lemma circuitHolonomy_sub_approx_le {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1)
    (i j : Fin 3) :
    |circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ i j -
      ((approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ * approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁) i j| ≤
        108 * r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ₁
  let M1 := connectionR1 θ₁ ψ₁; let M2 := connectionR2 θ₂ ψ₂
  let N1 := approxR1 θ₁ ψ₁; let N2 := approxR2 θ₂ ψ₂
  have hM1 := so3_entry_abs_le_one (connectionR1_mem_SO3 θ₁ ψ₁)
  have hM2 := so3_entry_abs_le_one (connectionR2_mem_SO3 θ₂ ψ₂)
  have hN1 := approxR1_entry_abs_le_one (hθ₁.trans hr) (hψ₁.trans hr)
  have hN2 := approxR2_entry_abs_le_one (hθ₂.trans hr) (hψ₂.trans hr)
  have hE1 := connectionR1_sub_approxR1_le hθ₁ hψ₁ hr
  have hE2 := connectionR2_sub_approxR2_le hθ₂ hψ₂ hr
  have hM21T : ∀ a b, |(M2ᵀ * M1ᵀ) a b| ≤ 3 := fun a b ↦ (matrix_mul_entry_abs_le
    (fun x y ↦ hM2 y x) (fun x y ↦ hM1 y x) zero_le_one a b).trans_eq (by ring)
  have hN21 : ∀ a b, |(N2 * N1) a b| ≤ 3 := fun a b ↦
    (matrix_mul_entry_abs_le hN2 hN1 zero_le_one a b).trans_eq (by ring)
  have hD12 : ∀ a b, |(M2 * M1 - N2 * N1) a b| ≤ 6 * r ^ 3 := fun a b ↦
    (matrix_mul_sub_mul_le hM2 hN1 hE2 hE1 zero_le_one (pow_nonneg hr0 3) a b).trans_eq (by ring)
  have hDT : ∀ a b, |(M2ᵀ * M1ᵀ - N2ᵀ * N1ᵀ) a b| ≤ 6 * r ^ 3 := fun a b ↦
    (matrix_mul_sub_mul_le (fun x y ↦ hM2 y x) (fun x y ↦ hN1 y x) (fun x y ↦ hE2 y x)
      (fun x y ↦ hE1 y x) zero_le_one (pow_nonneg hr0 3) a b).trans_eq (by ring)
  have htot := matrix_mul_sub_mul_le hM21T hN21 hDT hD12 (by norm_num) (by positivity) i j
  rw [circuitHolonomy_eq]; change |(M2ᵀ * M1ᵀ * M2 * M1 - N2ᵀ * N1ᵀ * N2 * N1) i j| ≤ 108 * r ^ 3
  simpa only [Matrix.mul_assoc] using htot.trans_eq (by ring)

private lemma genA1_entry_abs_le {θ₁ ψ₁ r : ℝ} (hθ : |θ₁| ≤ r) (hψ : |ψ₁| ≤ r) (i j : Fin 3) :
    |genA1 θ₁ ψ₁ i j| ≤ r := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ
  fin_cases i <;> fin_cases j <;> simp [genA1_apply, hr0, hθ, hψ]

private lemma genA2_entry_abs_le {θ₂ ψ₂ r : ℝ} (hθ : |θ₂| ≤ r) (hψ : |ψ₂| ≤ r) (i j : Fin 3) :
    |genA2 θ₂ ψ₂ i j| ≤ r := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₂).trans hθ
  fin_cases i <;> fin_cases j <;> simp [genA2_apply, hr0, hθ, hψ]

private lemma quadB1_entry_abs_le {θ₁ ψ₁ r : ℝ} (hθ : |θ₁| ≤ r) (hψ : |ψ₁| ≤ r) (i j : Fin 3) :
    |quadB1 θ₁ ψ₁ i j| ≤ r ^ 2 := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ
  have hθ2 := sq_le_sq_of_abs_le hθ; have hψ2 := sq_le_sq_of_abs_le hψ
  have hz : |(0 : ℝ)| ≤ r ^ 2 := by rw [abs_zero]; exact sq_nonneg r
  dsimp only [quadB1, Matrix.of_apply]
  refine matrix_of_abs_le (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [sq_nonneg θ₁])
    (by rw [abs_neg, abs_mul]; exact (mul_le_mul hθ hψ (abs_nonneg _) hr0).trans_eq (sq r).symm)
    hz hz (by rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [sq_nonneg ψ₁]) hz hz hz
    (by rw [show -(θ₁ ^ 2 + ψ₁ ^ 2) / 2 = -((θ₁ ^ 2 + ψ₁ ^ 2) / 2) by ring, abs_neg,
          abs_of_nonneg (by positivity)]; linarith [sq_nonneg θ₁, sq_nonneg ψ₁]) i j

private lemma quadB2_entry_abs_le {θ₂ ψ₂ r : ℝ} (hθ : |θ₂| ≤ r) (hψ : |ψ₂| ≤ r) (i j : Fin 3) :
    |quadB2 θ₂ ψ₂ i j| ≤ r ^ 2 :=
  quadB1_entry_abs_le hθ (by rwa [abs_neg] : |-ψ₂| ≤ r) (swap01 i) (swap01 j)

private lemma cubic_rem_abs_le {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Matrix (Fin 3) (Fin 3) ℝ} {r : ℝ}
    (hX₁ : ∀ a b, |X₁ a b| ≤ r) (hY₁ : ∀ a b, |Y₁ a b| ≤ r ^ 2) (hX₂ : ∀ a b, |X₂ a b| ≤ r ^ 2)
    (hY₂ : ∀ a b, |Y₂ a b| ≤ r) (hX₃ : ∀ a b, |X₃ a b| ≤ r ^ 2) (hY₃ : ∀ a b, |Y₃ a b| ≤ r ^ 2)
    (hr0 : 0 ≤ r) (hr43 : r ^ 4 ≤ r ^ 3) (a b : Fin 3) :
    |(X₁ * Y₁) a b| + |(X₂ * Y₂) a b| + |(X₃ * Y₃) a b| ≤ 9 * r ^ 3 := by
  have h1 := (matrix_mul_entry_abs_le hX₁ hY₁ hr0 a b).trans_eq
    (by ring : 3 * r * r ^ 2 = 3 * r ^ 3)
  have h2 := (matrix_mul_entry_abs_le hX₂ hY₂ (sq_nonneg r) a b).trans_eq
    (by ring : 3 * r ^ 2 * r = 3 * r ^ 3)
  have h3 : |(X₃ * Y₃) a b| ≤ 3 * r ^ 3 :=
    (matrix_mul_entry_abs_le hX₃ hY₃ (sq_nonneg r) a b).trans (by linarith)
  linarith

private lemma approxHolonomy_sub_commutator_le {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1)
    (i j : Fin 3) :
    |((approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ * approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁) i j -
      commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ i j| ≤ 432 * r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ₁; have hr43 := pow4_le_pow3 hr0 hr
  let A1 := genA1 θ₁ ψ₁; let A2 := genA2 θ₂ ψ₂; let B1 := quadB1 θ₁ ψ₁; let B2 := quadB2 θ₂ ψ₂
  let V1 := A1 + A2; let U1 := -V1; let U2 := B1ᵀ + B2ᵀ + A2 * A1; let V2 := B1 + B2 + A2 * A1
  let R' := -(A2 * B1ᵀ) - B2ᵀ * A1 + B2ᵀ * B1ᵀ; let R := A2 * B1 + B2 * A1 + B2 * B1
  have hA1 := genA1_entry_abs_le hθ₁ hψ₁; have hA2 := genA2_entry_abs_le hθ₂ hψ₂
  have hB1 := quadB1_entry_abs_le hθ₁ hψ₁; have hB2 := quadB2_entry_abs_le hθ₂ hψ₂
  have hB1T : ∀ a b, |B1ᵀ a b| ≤ r ^ 2 := fun a b ↦ hB1 b a
  have hB2T : ∀ a b, |B2ᵀ a b| ≤ r ^ 2 := fun a b ↦ hB2 b a
  have hV1 : ∀ a b, |V1 a b| ≤ 2 * r := fun a b ↦ by
    simp only [V1, Matrix.add_apply]; exact (abs_add_le _ _).trans (by linarith [hA1 a b, hA2 a b])
  have hU1 : ∀ a b, |U1 a b| ≤ 2 * r := fun a b ↦ by simpa [U1] using hV1 a b
  have hA21 : ∀ a b, |(A2 * A1) a b| ≤ 3 * r ^ 2 := fun a b ↦
    (matrix_mul_entry_abs_le hA2 hA1 hr0 a b).trans_eq (by ring)
  have hU2 : ∀ a b, |U2 a b| ≤ 5 * r ^ 2 := fun a b ↦ by
    simp only [U2, Matrix.add_apply]
    exact (abs_add3_le _ _ _).trans (by linarith [hB1T a b, hB2T a b, hA21 a b])
  have hV2 : ∀ a b, |V2 a b| ≤ 5 * r ^ 2 := fun a b ↦ by
    simp only [V2, Matrix.add_apply]
    exact (abs_add3_le _ _ _).trans (by linarith [hB1 a b, hB2 a b, hA21 a b])
  have hR' : ∀ a b, |R' a b| ≤ 9 * r ^ 3 := fun a b ↦ by
    simp only [R', sub_eq_add_neg, Matrix.add_apply, Matrix.neg_apply]
    exact (abs_add3_le _ _ _).trans (by
      simp only [abs_neg]; exact cubic_rem_abs_le hA2 hB1T hB2T hA1 hB2T hB1T hr0 hr43 a b)
  have hR : ∀ a b, |R a b| ≤ 9 * r ^ 3 := fun a b ↦ by
    simp only [R, Matrix.add_apply]
    exact (abs_add3_le _ _ _).trans (cubic_rem_abs_le hA2 hB1 hB2 hA1 hB2 hB1 hr0 hr43 a b)
  have hL12 : ∀ a b, |(approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁) a b| ≤ 3 := fun a b ↦
    (matrix_mul_entry_abs_le (approxR2_entry_abs_le_one (hθ₂.trans hr) (hψ₂.trans hr))
      (approxR1_entry_abs_le_one (hθ₁.trans hr) (hψ₁.trans hr)) zero_le_one a b).trans_eq (by ring)
  have hP1 : ∀ a b, |(1 + U1 + U2) a b| ≤ 8 := fun a b ↦ by
    have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ 1 := by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr
    simp only [Matrix.add_apply]; exact (abs_add3_le _ _ _).trans (by linarith [hU1 a b, hU2 a b])
  have hprodT : (approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ = 1 + U1 + U2 + R' := by
    have hA1T : A1ᵀ = -A1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [A1]
    have hA2T : A2ᵀ = -A2 := by ext a b; fin_cases a <;> fin_cases b <;> simp [A2]
    have h2T : (approxR2 θ₂ ψ₂)ᵀ = 1 + (-A2) + B2ᵀ := by
      rw [approxR2_eq]; change (1 + A2 + B2)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, hA2T]
    have h1T : (approxR1 θ₁ ψ₁)ᵀ = 1 + (-A1) + B1ᵀ := by
      rw [approxR1_eq]; change (1 + A1 + B1)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one, hA1T]
    rw [h2T, h1T]; simp only [U1, V1, U2, R', Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, sub_eq_add_neg]; abel
  have hprod : approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁ = 1 + V1 + V2 + R := by
    rw [approxR2_eq, approxR1_eq]; change (1 + A2 + B2) * (1 + A1 + B1) = 1 + V1 + V2 + R
    simp only [V1, V2, R, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
  have hmid : (1 + U1 + U2) * (1 + V1 + V2) =
      commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ + (U1 * V2 + U2 * V1 + U2 * V2) := by
    have h12 : (1 + U1 + U2) * (1 + V1 + V2) =
        1 + (U2 + V2 - V1 * V1) + (U1 * V2 + U2 * V1 + U2 * V2) := by
      simp only [U1, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.neg_mul, sub_eq_add_neg]; abel
    have hq : U2 + V2 - V1 * V1 = A2 * A1 - A1 * A2 := by
      have h1 : U2 + V2 = (B1ᵀ + B1) + (B2ᵀ + B2) + (A2 * A1 + A2 * A1) := by
        simp only [U2, V2]; abel
      have h2 : V1 * V1 = A1 * A1 + A1 * A2 + A2 * A1 + A2 * A2 := by
        simp only [V1, Matrix.add_mul, Matrix.mul_add]; abel
      rw [h1, h2, quadB1_transpose_add θ₁ ψ₁, quadB2_transpose_add θ₂ ψ₂]; abel
    rw [h12, hq, commutatorHolonomyApprox_def]
  have hfull : (approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ * approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁ -
      commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ = (U1 * V2 + U2 * V1 + U2 * V2) +
        (1 + U1 + U2) * R + R' * (approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁) := by
    rw [Matrix.mul_assoc ((approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ), hprodT,
      Matrix.add_mul (1 + U1 + U2) R' _, hprod, Matrix.mul_add (1 + U1 + U2) _ R, hmid]; abel
  have hUV1 : |(U1 * V2) i j| ≤ 30 * r ^ 3 :=
    (matrix_mul_entry_abs_le hU1 hV2 (by positivity) i j).trans_eq (by ring)
  have hUV2 : |(U2 * V1) i j| ≤ 30 * r ^ 3 :=
    (matrix_mul_entry_abs_le hU2 hV1 (by positivity) i j).trans_eq (by ring)
  have hUV3 : |(U2 * V2) i j| ≤ 75 * r ^ 3 := (matrix_mul_entry_abs_le hU2 hV2 (by positivity)
    i j).trans (by linarith [show 3 * (5 * r ^ 2) * (5 * r ^ 2) = 75 * r ^ 4 by ring])
  have hPR : |((1 + U1 + U2) * R) i j| ≤ 216 * r ^ 3 :=
    (matrix_mul_entry_abs_le hP1 hR (by norm_num) i j).trans_eq (by ring)
  have hRL : |(R' * (approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁)) i j| ≤ 81 * r ^ 3 :=
    (matrix_mul_entry_abs_le hR' hL12 (by positivity) i j).trans_eq (by ring)
  change |((approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ * approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁ -
    commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂) i j| ≤ 432 * r ^ 3
  rw [hfull]; simp only [Matrix.add_apply]; exact (abs_add5_le _ _ _ _ _).trans (by linarith)

/-! ### Cubic Holonomy Commutator Theorems and Active Frame Rotation -/

/-- Entrywise `O(r³)` holonomy commutator bound against `commutatorHolonomyApprox`. -/
theorem circuitHolonomy_sub_commutatorHolonomyApprox_le {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1)
    (i j : Fin 3) :
    |circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ i j - commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ i j| ≤ 540 * r ^ 3 := by
  have h1 := circuitHolonomy_sub_approx_le hθ₁ hψ₁ hθ₂ hψ₂ hr i j
  have h2 := approxHolonomy_sub_commutator_le hθ₁ hψ₁ hθ₂ hψ₂ hr i j
  linarith [abs_sub_le (circuitHolonomy θ₁ ψ₁ θ₂ ψ₂ i j)
    (((approxR2 θ₂ ψ₂)ᵀ * (approxR1 θ₁ ψ₁)ᵀ * approxR2 θ₂ ψ₂ * approxR1 θ₁ ψ₁) i j)
    (commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ i j)]

/-- Same `O(r³)` entrywise holonomy commutator bound stated for `frameStep4`. -/
theorem frameStep4_sub_commutatorHolonomyApprox_le {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1)
    (i j : Fin 3) :
    |frameStep4 θ₁ ψ₁ θ₂ ψ₂ i j - commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ i j| ≤ 540 * r ^ 3 := by
  rw [frameStep4_eq_circuitHolonomy]
  exact circuitHolonomy_sub_commutatorHolonomyApprox_le hθ₁ hψ₁ hθ₂ hψ₂ hr i j

/-- Active frame rotation approximation: `(circuitHolonomy)ᵀ` is approximated entrywise to
`O(r³)` by `displayedEq9Matrix = 1 + [A₁, A₂]`. -/
theorem circuitHolonomy_transpose_approx_eq9 {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1)
    (i j : Fin 3) :
    |(circuitHolonomy θ₁ ψ₁ θ₂ ψ₂)ᵀ i j - displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ i j| ≤ 540 * r ^ 3 := by
  rw [displayedEq9Matrix_eq_transpose_commutatorHolonomyApprox]
  simpa [Matrix.transpose_apply] using
    circuitHolonomy_sub_commutatorHolonomyApprox_le hθ₁ hψ₁ hθ₂ hψ₂ hr j i

/-- Entrywise `O(t³)` asymptotic approximation for `circuitHolonomy` against
`commutatorHolonomyApprox` along `t ↦ (tθ₁, tψ₁, tθ₂, tψ₂)`. -/
theorem circuitHolonomy_sub_commutatorHolonomyApprox_isBigO (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    (fun t : ℝ ↦ circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) i j -
        commutatorHolonomyApprox (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) i j)
      =O[𝓝 0] fun t ↦ t ^ 3 := by
  let M : ℝ := max (max |θ₁| |ψ₁|) (max |θ₂| |ψ₂|) + 1
  refine IsBigO.of_bound (540 * M ^ 3) ?_
  filter_upwards [eventually_abs_mul_le M (by positivity)] with t hr
  have hrhs : 540 * (|t| * M) ^ 3 = 540 * M ^ 3 * |t ^ 3| := by rw [abs_pow]; ring
  simpa [Real.norm_eq_abs, hrhs] using circuitHolonomy_sub_commutatorHolonomyApprox_le
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind)
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind) hr i j

/-- Entrywise `O(t³)` asymptotic approximation for `(circuitHolonomy)ᵀ` against
`displayedEq9Matrix` along `t ↦ (tθ₁, tψ₁, tθ₂, tψ₂)`. -/
theorem circuitHolonomy_transpose_sub_displayedEq9Matrix_isBigO (θ₁ ψ₁ θ₂ ψ₂ : ℝ) (i j : Fin 3) :
    (fun t : ℝ ↦ (circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂))ᵀ i j -
        displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) i j) =O[𝓝 0] fun t ↦ t ^ 3 := by
  have heq : (fun t : ℝ ↦ (circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂))ᵀ i j -
      displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) i j) =
      (fun t : ℝ ↦ circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) j i -
        commutatorHolonomyApprox (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) j i) := by
    funext t; rw [Matrix.transpose_apply, displayedEq9Matrix_eq_transpose_commutatorHolonomyApprox,
      Matrix.transpose_apply]
  rw [heq]; exact circuitHolonomy_sub_commutatorHolonomyApprox_isBigO θ₁ ψ₁ θ₂ ψ₂ j i

/-! ### Sign-Convention Disproofs for Eq. (9) -/

/-- Disproof of literal equality `commutatorHolonomyApprox = displayedEq9Matrix`. -/
theorem eq_circuit_commutator_literal_ne {θ₁ ψ₁ θ₂ ψ₂ : ℝ} (h : θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0) :
    commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ ≠ displayedEq9Matrix θ₁ ψ₁ θ₂ ψ₂ := by
  intro heq; have h01 := congrFun (congrFun heq 0) 1
  simp only [commutatorHolonomyApprox_apply, displayedEq9Matrix_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact h (by linarith)

/-- `circuitHolonomy` itself differs from `displayedEq9Matrix` at `(1 / 1000, 0, 1 / 1000, 0)`. -/
theorem circuitHolonomy_ne_displayedEq9Matrix_witness :
    circuitHolonomy (1 / 1000) 0 (1 / 1000) 0 ≠ displayedEq9Matrix (1 / 1000) 0 (1 / 1000) 0 := by
  intro heq; have h01 := congrFun (congrFun heq 0) 1
  have hbd := circuitHolonomy_sub_commutatorHolonomyApprox_le
    (θ₁ := 1 / 1000) (ψ₁ := 0) (θ₂ := 1 / 1000) (ψ₂ := 0) (r := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 1
  simp only [commutatorHolonomyApprox_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hbd
  simp only [displayedEq9Matrix_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h01
  rw [h01, abs_le] at hbd; norm_num at hbd

/-- Disproof of the `o(t²)` small-angle asymptotic approximation of `circuitHolonomy` by
`displayedEq9Matrix` (`Eq. (9)`, `main.tex:348–354`) whenever `θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0`. -/
theorem circuitHolonomy_sub_displayedEq9Matrix_not_isLittleO
    {θ₁ ψ₁ θ₂ ψ₂ : ℝ} (h : θ₁ * θ₂ + ψ₁ * ψ₂ ≠ 0) :
    ¬ ((fun t : ℝ ↦ circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1 -
        displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1)
      =o[𝓝 0] fun t ↦ t ^ 2) := by
  intro ho
  set s := θ₁ * θ₂ + ψ₁ * ψ₂
  set c : ℝ := |s|
  have hc : 0 < c := abs_pos.mpr h
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff.mp (ho.bound hc)
  let M : ℝ := max (max |θ₁| |ψ₁|) (max |θ₂| |ψ₂|) + 1
  have hM : 0 < M := by positivity
  let t : ℝ := min (δ / 2) (min (1 / M) (c / (2 * (540 * M ^ 3 + 1))))
  have ht_pos : 0 < t := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have htd : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have ht_le_M : t ≤ 1 / M := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_c : t ≤ c / (2 * (540 * M ^ 3 + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have htM1 : |t| * M ≤ 1 := by
    rw [abs_of_pos ht_pos]
    exact (mul_le_mul_of_nonneg_right ht_le_M hM.le).trans_eq (one_div_mul_cancel hM.ne')
  have hbd := circuitHolonomy_sub_commutatorHolonomyApprox_le
    (θ₁ := t * θ₁) (ψ₁ := t * ψ₁) (θ₂ := t * θ₂) (ψ₂ := t * ψ₂) (r := |t| * M)
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind)
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind) htM1 0 1
  have hbd_eq : 540 * (|t| * M) ^ 3 = 540 * M ^ 3 * t ^ 3 := by
    rw [abs_of_pos ht_pos]; ring
  rw [hbd_eq] at hbd
  have h_o := hbound htd
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at h_o
  have hdiff_eq : commutatorHolonomyApprox (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1 -
      displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1 = 2 * s * t ^ 2 := by
    simp only [commutatorHolonomyApprox_apply, displayedEq9Matrix_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, s]
    ring
  have htri : |2 * s * t ^ 2| ≤
      |circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1 -
        displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1| +
      |circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1 -
        commutatorHolonomyApprox (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1| := by
    rw [← hdiff_eq, abs_sub_comm (commutatorHolonomyApprox _ _ _ _ 0 1),
      abs_sub_comm (circuitHolonomy _ _ _ _ 0 1) (displayedEq9Matrix _ _ _ _ 0 1)]
    exact abs_sub_le
      (displayedEq9Matrix (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1)
      (circuitHolonomy (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1)
      (commutatorHolonomyApprox (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) 0 1)
  have h2c : |2 * s * t ^ 2| = 2 * c * t ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg t)]
  have hct : (540 * M ^ 3 + 1) * t ≤ c / 2 := by
    have hden : (0 : ℝ) < 2 * (540 * M ^ 3 + 1) := by positivity
    calc (540 * M ^ 3 + 1) * t
        ≤ (540 * M ^ 3 + 1) * (c / (2 * (540 * M ^ 3 + 1))) := by gcongr
      _ = c / 2 := by field_simp
  have h540 : 540 * M ^ 3 * t ^ 3 < c * t ^ 2 := by
    have hpos_t2 : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hlt : 540 * M ^ 3 * t < c := by linarith
    nlinarith
  linarith

/-! ### Discrete Gaussian and Mean Curvature -/

/-- Discrete Gaussian curvature `(θ₁ * θ₂ + ψ₁ * ψ₂) / R²` per plaquette area `R²`. -/
def discreteGaussCurvature (R θ₁ ψ₁ θ₂ ψ₂ : ℝ) : ℝ := (θ₁ * θ₂ + ψ₁ * ψ₂) / R ^ 2

theorem discreteGaussCurvature_def (R θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    discreteGaussCurvature R θ₁ ψ₁ θ₂ ψ₂ = (θ₁ * θ₂ + ψ₁ * ψ₂) / R ^ 2 := by rfl

/-- The `(0, 1)` entry of `commutatorHolonomyApprox` divided by `R ^ 2` equals
`discreteGaussCurvature R θ₁ ψ₁ θ₂ ψ₂`. -/
theorem commutatorHolonomyApprox_zero_one_div_sq (R θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    commutatorHolonomyApprox θ₁ ψ₁ θ₂ ψ₂ 0 1 / R ^ 2 =
      discreteGaussCurvature R θ₁ ψ₁ θ₂ ψ₂ := by
  simp [discreteGaussCurvature_def]

/-- Discrete Gaussian curvature of a non-alternating lattice (`θ = 0`, `ψ₂ = -ψ`). -/
def nonAltGaussCurvature (R ψ : ℝ) : ℝ := discreteGaussCurvature R 0 ψ 0 (-ψ)

theorem nonAltGaussCurvature_def (R ψ : ℝ) :
    nonAltGaussCurvature R ψ = discreteGaussCurvature R 0 ψ 0 (-ψ) := by rfl

theorem nonAltGaussCurvature_eq (R ψ : ℝ) : nonAltGaussCurvature R ψ = -(ψ ^ 2 / R ^ 2) := by
  rw [nonAltGaussCurvature_def, discreteGaussCurvature_def]; ring

theorem nonAltGaussCurvature_neg {R ψ : ℝ} (hR : R ≠ 0) (hψ : ψ ≠ 0) :
    nonAltGaussCurvature R ψ < 0 := by
  rw [nonAltGaussCurvature_eq]; linarith [div_pos (sq_pos_of_ne_zero hψ) (sq_pos_of_ne_zero hR)]

/-- Small-angle optimal alternating bend angle `θ*(ψ) = √(5/2) * ψ`. -/
def altOptimalBend (ψ : ℝ) : ℝ := Real.sqrt (5 / 2) * ψ

theorem altOptimalBend_def (ψ : ℝ) : altOptimalBend ψ = Real.sqrt (5 / 2) * ψ := by rfl

/-- Discrete Gaussian curvature of an alternating lattice (`θ₁ = θ₂ = θ`, `ψ₁ = ψ₂ = ψ`). -/
def altGaussCurvature (R θ ψ : ℝ) : ℝ := discreteGaussCurvature R θ ψ θ ψ

theorem altGaussCurvature_def (R θ ψ : ℝ) :
    altGaussCurvature R θ ψ = discreteGaussCurvature R θ ψ θ ψ := by rfl

theorem altGaussCurvature_at_pos_opt (R ψ : ℝ) :
    altGaussCurvature R (altOptimalBend ψ) ψ = 7 * ψ ^ 2 / (2 * R ^ 2) := by
  rw [altGaussCurvature_def, discreteGaussCurvature_def, altOptimalBend_def]
  linear_combination (ψ ^ 2 / R ^ 2) * (Real.sq_sqrt (by norm_num) : Real.sqrt (5 / 2) ^ 2 = 5 / 2)

theorem altGaussCurvature_at_neg_opt (R ψ : ℝ) :
    altGaussCurvature R (-altOptimalBend ψ) ψ = 7 * ψ ^ 2 / (2 * R ^ 2) := by
  rw [altGaussCurvature_def, discreteGaussCurvature_def,
    show (-altOptimalBend ψ) * (-altOptimalBend ψ) + ψ * ψ =
      altOptimalBend ψ * altOptimalBend ψ + ψ * ψ by ring]
  simpa [altGaussCurvature_def, discreteGaussCurvature_def] using altGaussCurvature_at_pos_opt R ψ

theorem altGaussCurvature_pos_at_opt {R θ ψ : ℝ} (hR : R ≠ 0) (hψ : ψ ≠ 0)
    (hθ : θ = altOptimalBend ψ ∨ θ = -altOptimalBend ψ) : 0 < altGaussCurvature R θ ψ := by
  rcases hθ with rfl | rfl <;>
    [rw [altGaussCurvature_at_pos_opt]; rw [altGaussCurvature_at_neg_opt]] <;>
    exact div_pos (by positivity [sq_pos_of_ne_zero hψ]) (by positivity [sq_pos_of_ne_zero hR])

/-- Discrete mean curvature `H = θ / R` for an alternating lattice with bend angle `θ`. -/
def altMeanCurvature (R θ : ℝ) : ℝ := θ / R

theorem altMeanCurvature_def (R θ : ℝ) : altMeanCurvature R θ = θ / R := by rfl

theorem altMeanCurvature_at_pos_opt (R ψ : ℝ) :
    altMeanCurvature R (altOptimalBend ψ) = Real.sqrt (5 / 2) * ψ / R := by
  rw [altMeanCurvature_def, altOptimalBend_def]

theorem altMeanCurvature_at_neg_opt (R ψ : ℝ) :
    altMeanCurvature R (-altOptimalBend ψ) = -(Real.sqrt (5 / 2) * ψ) / R := by
  rw [altMeanCurvature_def, altOptimalBend_def]

/-! ### Gauss Map Normal Non-Closure -/

private lemma sin_cos_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hxπ : x < Real.pi / 2) :
    0 < Real.sin x ∧ 0 < Real.cos x ∧ 0 < 1 - Real.cos x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx0 (hxπ.trans (half_lt_self Real.pi_pos))
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, hxπ⟩
  exact ⟨hs, hc, sub_pos.mpr (by nlinarith only [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hs, hc])⟩

/-- The initial normal vector at the start of the plaquette circuit is `e₃`. -/
theorem frameNormal_step0 : frameNormal frameStep0 = EuclideanSpace.single 2 (1 : ℝ) := by
  ext k; fin_cases k <;> simp [frameStep0_eq]

/-- Exact first coordinate of `frameNormal (frameStep4 0 ψ 0 (-ψ))`. -/
theorem frameNormal_step4_nonAlt_fst (ψ : ℝ) :
    frameNormal (frameStep4 0 ψ 0 (-ψ)) 0 = -Real.sin ψ * Real.cos ψ * (1 - Real.cos ψ) := by
  simp only [frameNormal_apply, frameStep4_eq_circuitHolonomy, circuitHolonomy_eq,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, connectionR1_apply,
    connectionR2_apply, Matrix.cons_val, Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg]
  ring

/-- Non-alternating Gauss map normal fails to close for every twist angle `0 < ψ < π / 2`. -/
theorem frameNormal_step4_nonAlt_ne {ψ : ℝ} (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi / 2) :
    frameNormal (frameStep4 0 ψ 0 (-ψ)) ≠ EuclideanSpace.single 2 1 := by
  intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  rw [frameNormal_step4_nonAlt_fst] at h0
  simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
  obtain ⟨hs, hc, h1c⟩ := sin_cos_pos_of_mem_Ioo hψ0 hψπ
  linarith [show 0 < Real.sin ψ * Real.cos ψ * (1 - Real.cos ψ) by positivity]

/-- Non-alternating Gauss map non-closure witness at `ψ = π / 10`. -/
theorem frameNormal_step4_nonAlt_pi_div_ten_ne :
    frameNormal (frameStep4 0 (Real.pi / 10) 0 (-(Real.pi / 10))) ≠ EuclideanSpace.single 2 1 :=
  frameNormal_step4_nonAlt_ne (div_pos Real.pi_pos (by norm_num))
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))

/-- Exact positive-sum formula for the first coordinate of `frameNormal (frameStep4 θ ψ θ ψ)`. -/
theorem frameNormal_step4_alt_fst (θ ψ : ℝ) :
    frameNormal (frameStep4 θ ψ θ ψ) 0 =
      Real.sin θ * Real.cos ψ * (1 - Real.cos θ) * (1 + Real.cos θ * (1 - Real.cos θ)) +
      Real.cos θ ^ 2 * Real.sin ψ * Real.cos ψ * (1 - Real.cos ψ) +
      Real.cos θ * Real.sin θ * Real.sin ψ ^ 2 * (1 - Real.cos θ) +
      Real.sin θ ^ 2 * Real.cos θ * Real.sin ψ * Real.cos ψ := by
  have hsin_sq : ∀ x : ℝ, Real.sin x ^ 2 = 1 - Real.cos x ^ 2 :=
    fun x ↦ by linarith [Real.sin_sq_add_cos_sq x]
  have hsin_cube : ∀ x : ℝ, Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) :=
    fun x ↦ by rw [pow_succ, hsin_sq]; ring
  simp only [frameNormal_apply, frameStep4_eq_circuitHolonomy, circuitHolonomy_eq,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, connectionR1_apply,
    connectionR2_apply, Matrix.cons_val]
  ring_nf; simp only [hsin_sq, hsin_cube]; ring

/-- Exact first coordinate of `frameNormal (frameStep4 θ θ θ θ)`: `2 * sin θ ^ 3 * cos θ`. -/
theorem frameNormal_step4_diag_fst (θ : ℝ) :
    frameNormal (frameStep4 θ θ θ θ) 0 = 2 * Real.sin θ ^ 3 * Real.cos θ := by
  rw [frameNormal_step4_alt_fst]
  linear_combination -(Real.sin θ * Real.cos θ) * Real.cos_sq_add_sin_sq θ

/-- Alternating diagonal (`θ = ψ`) Gauss map normal fails to close for `0 < θ < π / 2`. -/
theorem frameNormal_step4_diag_ne {θ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2) :
    frameNormal (frameStep4 θ θ θ θ) ≠ EuclideanSpace.single 2 1 := by
  intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  rw [frameNormal_step4_diag_fst] at h0
  simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
  obtain ⟨hs, hc, _⟩ := sin_cos_pos_of_mem_Ioo hθ0 hθπ
  linarith [show 0 < 2 * Real.sin θ ^ 3 * Real.cos θ by positivity]

/-- First coordinate of `frameNormal (frameStep4 θ ψ θ ψ)` is positive for `0 < θ, ψ < π / 2`. -/
theorem frameNormal_step4_alt_fst_pos {θ ψ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi / 2) : 0 < frameNormal (frameStep4 θ ψ θ ψ) 0 := by
  rw [frameNormal_step4_alt_fst]
  obtain ⟨hs1, hc1, h1c1⟩ := sin_cos_pos_of_mem_Ioo hθ0 hθπ
  obtain ⟨hs2, hc2, h1c2⟩ := sin_cos_pos_of_mem_Ioo hψ0 hψπ
  positivity

/-- Alternating Gauss map normal fails to close for all `0 < θ, ψ < π / 2`. -/
theorem frameNormal_step4_alt_ne {θ ψ : ℝ} (hθ0 : 0 < θ) (hθπ : θ < Real.pi / 2)
    (hψ0 : 0 < ψ) (hψπ : ψ < Real.pi / 2) :
    frameNormal (frameStep4 θ ψ θ ψ) ≠ EuclideanSpace.single 2 1 := by
  intro heq; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  simp only [PiLp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0
  linarith [frameNormal_step4_alt_fst_pos hθ0 hθπ hψ0 hψπ]

/-- First coordinate of `frameNormal (frameStep4 (1 / 2) (Real.pi / 10) (1 / 2) (Real.pi / 10))`
is strictly positive. -/
theorem frameNormal_step4_half_pi_div_ten_fst_pos :
    0 < frameNormal (frameStep4 (1 / 2) (Real.pi / 10) (1 / 2) (Real.pi / 10)) 0 :=
  frameNormal_step4_alt_fst_pos (by norm_num) (by linarith [Real.pi_gt_three])
    (div_pos Real.pi_pos (by norm_num))
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))

/-- Gauss map normal non-closure witness at `(θ, ψ) = (1 / 2, π / 10)`. -/
theorem frameNormal_step4_half_pi_div_ten_ne :
    frameNormal (frameStep4 (1 / 2) (Real.pi / 10) (1 / 2) (Real.pi / 10)) ≠
      EuclideanSpace.single 2 1 :=
  frameNormal_step4_alt_ne (by norm_num) (by linarith [Real.pi_gt_three])
    (div_pos Real.pi_pos (by norm_num))
    (div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by norm_num))

/-! ### Gauss Map Projected Orientation (`Fig. 9(g)-(h)`) -/

/-- Twice the signed planar area (projected onto the initial `(d₁⁰, d₂⁰)` tangent plane viewed along
`+N⁰`) of the Gauss-map normal polygon `(n₀, n₁, n₂, n₃)` transported around the plaquette circuit.
Negative values correspond to clockwise loops (`K < 0`, Fig. 9(g)) and positive values to
counterclockwise loops (`K > 0`, Fig. 9(h)). -/
def gaussMapProjectedDoubleArea (θ₁ ψ₁ θ₂ ψ₂ : ℝ) : ℝ :=
  let n₁ := frameNormal (frameStep1 θ₁ ψ₁)
  let n₂ := frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂)
  let n₃ := frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂)
  (n₁ 0 * n₂ 1 - n₁ 1 * n₂ 0) + (n₂ 0 * n₃ 1 - n₂ 1 * n₃ 0)

@[simp]
theorem gaussMapProjectedDoubleArea_def (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    gaussMapProjectedDoubleArea θ₁ ψ₁ θ₂ ψ₂ =
      (frameNormal (frameStep1 θ₁ ψ₁) 0 * frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 1 -
        frameNormal (frameStep1 θ₁ ψ₁) 1 * frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 0) +
      (frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 0 * frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 1 -
        frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 1 * frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 0) := by rfl

/-- Exact signed double area for the non-alternating Gauss map circuit:
`-(sin ψ)^2 * (1 + cos ψ)`. -/
theorem gaussMapProjectedDoubleArea_nonAlt (ψ : ℝ) :
    gaussMapProjectedDoubleArea 0 ψ 0 (-ψ) = -(Real.sin ψ) ^ 2 * (1 + Real.cos ψ) := by
  simp only [gaussMapProjectedDoubleArea_def, frameNormal_apply, frameStep1_eq, frameStep2_eq,
    frameStep3_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    connectionR1_apply, connectionR2_apply, Matrix.cons_val, Real.cos_zero, Real.sin_zero,
    Real.cos_neg, Real.sin_neg]
  ring

private lemma sin_sq_pos_of_abs_lt_pi {x : ℝ} (hx0 : x ≠ 0) (hxπ : |x| < Real.pi) :
    0 < Real.sin x ^ 2 := by
  have habs_pos : 0 < |x| := abs_pos.mpr hx0
  have hsin_abs : 0 < Real.sin |x| := Real.sin_pos_of_pos_of_lt_pi habs_pos hxπ
  have hs : Real.sin x ^ 2 = Real.sin |x| ^ 2 := by
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, Real.sin_neg, neg_sq]
  rw [hs]
  exact sq_pos_of_pos hsin_abs

/-- Non-alternating Gauss map polygon is strictly negatively oriented (clockwise, Fig. 9(g)) for
every `0 < |ψ| < π`. -/
theorem gaussMapProjectedDoubleArea_nonAlt_neg {ψ : ℝ} (hψ0 : ψ ≠ 0) (hψπ : |ψ| < Real.pi) :
    gaussMapProjectedDoubleArea 0 ψ 0 (-ψ) < 0 := by
  rw [gaussMapProjectedDoubleArea_nonAlt]
  have hsin2 := sin_sq_pos_of_abs_lt_pi hψ0 hψπ
  have hhalf : |ψ / 2| < Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hcos_pos : 0 < Real.cos (ψ / 2) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hhalf)
  have h1c : 1 + Real.cos ψ = 2 * Real.cos (ψ / 2) ^ 2 := by
    have hc := Real.cos_two_mul (ψ / 2)
    rw [show 2 * (ψ / 2) = ψ by ring] at hc
    linarith
  rw [h1c]
  nlinarith [sq_pos_of_pos hcos_pos]

/-- Non-alternating Gauss map clockwise orientation witness at `ψ = π / 10` (Fig. 9(g)). -/
theorem gaussMapProjectedDoubleArea_nonAlt_pi_div_ten_neg :
    gaussMapProjectedDoubleArea 0 (Real.pi / 10) 0 (-(Real.pi / 10)) < 0 := by
  refine gaussMapProjectedDoubleArea_nonAlt_neg (div_ne_zero Real.pi_ne_zero (by norm_num)) ?_
  rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]
  linarith [Real.pi_pos]

/-- Exact trigonometric formula for the alternating Gauss map signed double area. -/
theorem gaussMapProjectedDoubleArea_alt_eq (θ ψ : ℝ) :
    gaussMapProjectedDoubleArea θ ψ θ ψ =
      Real.sin θ ^ 2 * Real.cos ψ * (1 + Real.cos θ * Real.cos ψ ^ 2) +
        Real.cos θ * Real.sin ψ ^ 2 * (1 + Real.cos ψ) +
        Real.sin θ * Real.cos θ * Real.sin ψ * Real.cos ψ * (1 - Real.cos θ * Real.cos ψ) := by
  have hsin_sq : ∀ x : ℝ, Real.sin x ^ 2 = 1 - Real.cos x ^ 2 :=
    fun x ↦ by linarith [Real.sin_sq_add_cos_sq x]
  have hsin_cube : ∀ x : ℝ, Real.sin x ^ 3 = Real.sin x * (1 - Real.cos x ^ 2) :=
    fun x ↦ by rw [pow_succ, hsin_sq]; ring
  have hsin_four : ∀ x : ℝ, Real.sin x ^ 4 = (1 - Real.cos x ^ 2) ^ 2 :=
    fun x ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsin_sq]
  simp only [gaussMapProjectedDoubleArea_def, frameNormal_apply, frameStep1_eq, frameStep2_eq,
    frameStep3_eq, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    connectionR1_apply, connectionR2_apply, Matrix.cons_val]
  ring_nf
  simp only [hsin_sq, hsin_cube]
  ring

/-- Alternating Gauss map polygon is strictly positively oriented (counterclockwise, Fig. 9(h)) for
every nonzero `(θ, ψ)` with `|θ| < π / 2` and `|ψ| < π / 2`. -/
theorem gaussMapProjectedDoubleArea_alt_pos {θ ψ : ℝ}
    (hθ : |θ| < Real.pi / 2) (hψ : |ψ| < Real.pi / 2) (hne : θ ≠ 0 ∨ ψ ≠ 0) :
    0 < gaussMapProjectedDoubleArea θ ψ θ ψ := by
  rw [gaussMapProjectedDoubleArea_alt_eq]
  set s₁ := Real.sin θ
  set c₁ := Real.cos θ
  set s₂ := Real.sin ψ
  set c₂ := Real.cos ψ
  have hc₁ : 0 < c₁ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hθ)
  have hc₂ : 0 < c₂ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hψ)
  have hc₁_le : c₁ ≤ 1 := Real.cos_le_one θ
  have hc₂_le : c₂ ≤ 1 := Real.cos_le_one ψ
  let A : ℝ := c₂ * (1 + c₁ * c₂ ^ 2)
  let B : ℝ := c₁ * (1 + c₂)
  let C : ℝ := c₁ * c₂ * (1 - c₁ * c₂)
  have hA : 0 < A := by positivity
  have hc12_le : c₁ * c₂ ≤ 1 := (mul_le_of_le_one_left hc₂.le hc₁_le).trans hc₂_le
  have h1m : 0 ≤ 1 - c₁ * c₂ := sub_nonneg.mpr hc12_le
  have hrem_le : c₁ * c₂ * (1 - c₁ * c₂) ^ 2 ≤ 1 := by
    have hsq1 : (1 - c₁ * c₂) ^ 2 ≤ 1 := by nlinarith [mul_nonneg hc₁.le hc₂.le]
    nlinarith [mul_nonneg hc₁.le hc₂.le]
  have h4prod : 4 < 4 * (1 + c₁ * c₂ ^ 2) * (1 + c₂) := by
    have h_a : 1 < 1 + c₁ * c₂ ^ 2 := by nlinarith [sq_pos_of_pos hc₂]
    have h_b : 1 < 1 + c₂ := by linarith
    nlinarith
  have hdisc : 0 < 4 * A * B - C ^ 2 := by
    have heq : 4 * A * B - C ^ 2 =
        c₁ * c₂ * (4 * (1 + c₁ * c₂ ^ 2) * (1 + c₂) - c₁ * c₂ * (1 - c₁ * c₂) ^ 2) := by
      simp only [A, B, C]; ring
    rw [heq]
    exact mul_pos (mul_pos hc₁ hc₂) (by linarith)
  have hident : 4 * A * (s₁ ^ 2 * c₂ * (1 + c₁ * c₂ ^ 2) + c₁ * s₂ ^ 2 * (1 + c₂) +
      s₁ * c₁ * s₂ * c₂ * (1 - c₁ * c₂)) =
      (2 * A * s₁ + C * s₂) ^ 2 + (4 * A * B - C ^ 2) * s₂ ^ 2 := by
    simp only [A, B, C]; ring
  have hpi_half : Real.pi / 2 < Real.pi := half_lt_self Real.pi_pos
  have hrhs_pos : 0 < (2 * A * s₁ + C * s₂) ^ 2 + (4 * A * B - C ^ 2) * s₂ ^ 2 := by
    by_cases hs₂ : s₂ = 0
    · have hψ0 : ψ = 0 := by
        by_contra hneψ
        have := sin_sq_pos_of_abs_lt_pi hneψ (hψ.trans hpi_half)
        rw [show Real.sin ψ = s₂ by rfl, hs₂] at this
        linarith
      have hθ0 : θ ≠ 0 := hne.resolve_right (not_not.mpr hψ0)
      have hs₁2 := sin_sq_pos_of_abs_lt_pi hθ0 (hθ.trans hpi_half)
      have hsq : 0 < (2 * A * s₁ + C * s₂) ^ 2 := by
        rw [hs₂, mul_zero, add_zero, mul_pow]
        exact mul_pos (by positivity) hs₁2
      linarith [show 0 ≤ (4 * A * B - C ^ 2) * s₂ ^ 2 by positivity]
    · have hs₂2 : 0 < s₂ ^ 2 := sq_pos_of_ne_zero hs₂
      have h2 : 0 < (4 * A * B - C ^ 2) * s₂ ^ 2 := mul_pos hdisc hs₂2
      linarith [sq_nonneg (2 * A * s₁ + C * s₂)]
  nlinarith

/-- Alternating Gauss map counterclockwise orientation witness at `(θ, ψ) = (1 / 2, π / 10)`
(Fig. 9(h)). -/
theorem gaussMapProjectedDoubleArea_alt_half_pi_div_ten_pos :
    0 < gaussMapProjectedDoubleArea (1 / 2) (Real.pi / 10) (1 / 2) (Real.pi / 10) := by
  refine gaussMapProjectedDoubleArea_alt_pos ?_ ?_ (Or.inl (by norm_num))
  · rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three]
  · rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]; linarith [Real.pi_pos]

/-- Alternating Gauss map counterclockwise orientation witness at the optimal bend
`(θ*(π/10), π/10)` (Fig. 9(h)). -/
theorem gaussMapProjectedDoubleArea_alt_opt_pi_div_ten_pos :
    0 < gaussMapProjectedDoubleArea
      (altOptimalBend (Real.pi / 10)) (Real.pi / 10)
      (altOptimalBend (Real.pi / 10)) (Real.pi / 10) := by
  refine gaussMapProjectedDoubleArea_alt_pos ?_ ?_
    (Or.inr (div_ne_zero Real.pi_ne_zero (by norm_num)))
  · rw [altOptimalBend_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    have hsqrt : Real.sqrt (5 / 2) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hmul : Real.sqrt (5 / 2) * (Real.pi / 10) ≤ 2 * (Real.pi / 10) :=
      mul_le_mul_of_nonneg_right hsqrt (div_pos Real.pi_pos (by norm_num)).le
    linarith [Real.pi_pos]
  · rw [abs_of_pos (div_pos Real.pi_pos (by norm_num))]; linarith [Real.pi_pos]

private lemma cross2_sub_le {x₀ x₁ y₀ y₁ lx₀ lx₁ ly₀ ly₁ ex ey rx ly : ℝ}
    (hx₀ : |x₀ - lx₀| ≤ ex) (hx₁ : |x₁ - lx₁| ≤ ex)
    (hy₀ : |y₀ - ly₀| ≤ ey) (hy₁ : |y₁ - ly₁| ≤ ey)
    (hlx₀ : |lx₀| ≤ rx) (hlx₁ : |lx₁| ≤ rx)
    (hly₀ : |ly₀| ≤ ly) (hly₁ : |ly₁| ≤ ly)
    (hex : 0 ≤ ex) (hrx : 0 ≤ rx) :
    |(x₀ * y₁ - x₁ * y₀) - (lx₀ * ly₁ - lx₁ * ly₀)| ≤ 2 * (ex * (ly + ey) + rx * ey) := by
  have hy₀_abs : |y₀| ≤ ly + ey := by
    calc |y₀| = |(y₀ - ly₀) + ly₀| := by ring_nf
      _ ≤ |y₀ - ly₀| + |ly₀| := abs_add_le _ _
      _ ≤ ey + ly := add_le_add hy₀ hly₀
      _ = ly + ey := add_comm _ _
  have hy₁_abs : |y₁| ≤ ly + ey := by
    calc |y₁| = |(y₁ - ly₁) + ly₁| := by ring_nf
      _ ≤ |y₁ - ly₁| + |ly₁| := abs_add_le _ _
      _ ≤ ey + ly := add_le_add hy₁ hly₁
      _ = ly + ey := add_comm _ _
  have t1 : |x₀ * y₁ - lx₀ * ly₁| ≤ ex * (ly + ey) + rx * ey := by
    rw [show x₀ * y₁ - lx₀ * ly₁ = (x₀ - lx₀) * y₁ + lx₀ * (y₁ - ly₁) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hx₀ hy₁_abs (abs_nonneg _) hex)
      (mul_le_mul hlx₀ hy₁ (abs_nonneg _) hrx)
  have t2 : |x₁ * y₀ - lx₁ * ly₀| ≤ ex * (ly + ey) + rx * ey := by
    rw [show x₁ * y₀ - lx₁ * ly₀ = (x₁ - lx₁) * y₀ + lx₁ * (y₀ - ly₀) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul hx₁ hy₀_abs (abs_nonneg _) hex)
      (mul_le_mul hlx₁ hy₀ (abs_nonneg _) hrx)
  rw [show (x₀ * y₁ - x₁ * y₀) - (lx₀ * ly₁ - lx₁ * ly₀) =
    (x₀ * y₁ - lx₀ * ly₁) - (x₁ * y₀ - lx₁ * ly₀) by ring]
  exact (abs_sub _ _).trans (by linarith)

/-- Small-angle `O(r³)` commutator estimate for the Gauss map projected signed double area:
`gaussMapProjectedDoubleArea θ₁ ψ₁ θ₂ ψ₂ = 2(θ₁θ₂ + ψ₁ψ₂) + O(r³)`. -/
theorem gaussMapProjectedDoubleArea_sub_le {θ₁ ψ₁ θ₂ ψ₂ r : ℝ}
    (hθ₁ : |θ₁| ≤ r) (hψ₁ : |ψ₁| ≤ r) (hθ₂ : |θ₂| ≤ r) (hψ₂ : |ψ₂| ≤ r) (hr : r ≤ 1) :
    |gaussMapProjectedDoubleArea θ₁ ψ₁ θ₂ ψ₂ - 2 * (θ₁ * θ₂ + ψ₁ * ψ₂)| ≤ 2270 * r ^ 3 := by
  have hr0 : 0 ≤ r := (abs_nonneg θ₁).trans hθ₁
  have hr4_le : r ^ 4 ≤ r ^ 3 := pow4_le_pow3 hr0 hr
  let A1 := genA1 θ₁ ψ₁
  let A2 := genA2 θ₂ ψ₂
  have hA1 := genA1_entry_abs_le hθ₁ hψ₁
  have hA2 := genA2_entry_abs_le hθ₂ hψ₂
  have hR1 := so3_entry_abs_le_one (connectionR1_mem_SO3 θ₁ ψ₁)
  have hR2 := so3_entry_abs_le_one (connectionR2_mem_SO3 θ₂ ψ₂)
  have h1 : ∀ i j, |frameStep1 θ₁ ψ₁ i j - (1 + A1) i j| ≤ 2 * r ^ 2 := fun i j ↦ by
    rw [frameStep1_eq]
    have hs := connectionR1_sub_linear_le (hθ₁.trans hr) (hψ₁.trans hr) i j
    have hsq : θ₁ ^ 2 + ψ₁ ^ 2 ≤ 2 * r ^ 2 := by
      linarith [sq_le_sq_of_abs_le hθ₁, sq_le_sq_of_abs_le hψ₁]
    exact hs.trans hsq
  have h1A1 : ∀ i j, |(1 + A1) i j| ≤ 1 := fun i j ↦ by
    rw [one_add_genA1_apply]
    refine matrix_of_abs_le (by norm_num) (by norm_num)
      (by rw [abs_neg]; exact hθ₁.trans hr)
      (by norm_num) (by norm_num) (by rw [abs_neg]; exact hψ₁.trans hr)
      (hθ₁.trans hr) (hψ₁.trans hr) (by norm_num) i j
  have hE2 : ∀ i j, |connectionR2 θ₂ ψ₂ i j - (1 + A2) i j| ≤ 2 * r ^ 2 := fun i j ↦ by
    have hs := connectionR2_sub_linear_le (hθ₂.trans hr) (hψ₂.trans hr) i j
    have hsq : θ₂ ^ 2 + ψ₂ ^ 2 ≤ 2 * r ^ 2 := by
      linarith [sq_le_sq_of_abs_le hθ₂, sq_le_sq_of_abs_le hψ₂]
    exact hs.trans hsq
  have h2 : ∀ i j, |frameStep2 θ₁ ψ₁ θ₂ ψ₂ i j - (1 + A1 + A2) i j| ≤ 15 * r ^ 2 := fun i j ↦ by
    have hm := matrix_mul_sub_mul_le hR2 h1A1 hE2 h1 zero_le_one (by positivity) i j
    simp only [Matrix.sub_apply] at hm
    have hA21 : |(A2 * A1) i j| ≤ 3 * r ^ 2 :=
      (matrix_mul_entry_abs_le hA2 hA1 hr0 i j).trans_eq (by ring)
    have hid : frameStep2 θ₁ ψ₁ θ₂ ψ₂ i j - (1 + A1 + A2) i j =
        ((connectionR2 θ₂ ψ₂ * frameStep1 θ₁ ψ₁) i j - ((1 + A2) * (1 + A1)) i j) +
          (A2 * A1) i j := by
      have hmat : (1 + A2) * (1 + A1) - (1 + A1 + A2) = A2 * A1 := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
      have := congrFun (congrFun hmat i) j
      simp only [Matrix.sub_apply] at this ⊢
      rw [frameStep2_eq, ← frameStep1_eq]
      linarith
    rw [hid]
    exact (abs_add_le _ _).trans (by linarith)
  have h1A12 : ∀ i j, |(1 + A1 + A2) i j| ≤ 2 := fun i j ↦ by
    have h_a12 : |((1 + A1) + A2) i j| ≤ |(1 + A1) i j| + |A2 i j| := abs_add_le _ _
    linarith [h1A1 i j, hA2 i j]
  have hE1T : ∀ i j, |(connectionR1 θ₁ ψ₁)ᵀ i j - (1 - A1) i j| ≤ 2 * r ^ 2 := fun i j ↦ by
    have hsub : (connectionR1 θ₁ ψ₁)ᵀ i j - (1 - A1) i j =
        connectionR1 θ₁ ψ₁ j i - (1 + A1) j i := by
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        Matrix.one_apply, A1, genA1_apply]
      fin_cases i <;> fin_cases j <;> simp
    rw [hsub]
    simpa [frameStep1_eq] using h1 j i
  have h3 : ∀ i j, |frameStep3 θ₁ ψ₁ θ₂ ψ₂ i j - (1 + A2) i j| ≤ 63 * r ^ 2 := fun i j ↦ by
    have hR1T : ∀ a b, |(connectionR1 θ₁ ψ₁)ᵀ a b| ≤ 1 := fun a b ↦ hR1 b a
    have hm := matrix_mul_sub_mul_le hR1T h1A12 hE1T h2 zero_le_one (by positivity) i j
    have hA11 : |(A1 * A1) i j| ≤ 3 * r ^ 2 :=
      (matrix_mul_entry_abs_le hA1 hA1 hr0 i j).trans_eq (by ring)
    have hA12 : |(A1 * A2) i j| ≤ 3 * r ^ 2 :=
      (matrix_mul_entry_abs_le hA1 hA2 hr0 i j).trans_eq (by ring)
    have hmat : (1 - A1) * (1 + A1 + A2) - (1 + A2) = -(A1 * A1) - A1 * A2 := by
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]; abel
    have hid : frameStep3 θ₁ ψ₁ θ₂ ψ₂ i j - (1 + A2) i j =
        ((connectionR1 θ₁ ψ₁)ᵀ * frameStep2 θ₁ ψ₁ θ₂ ψ₂ - (1 - A1) * (1 + A1 + A2)) i j -
          (A1 * A1) i j - (A1 * A2) i j := by
      have := congrFun (congrFun hmat i) j
      simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
      rw [frameStep3_eq, frameStep2_eq, Matrix.mul_assoc]
      linarith
    rw [hid]
    have htri := abs_add3_le
      (((connectionR1 θ₁ ψ₁)ᵀ * frameStep2 θ₁ ψ₁ θ₂ ψ₂ - (1 - A1) * (1 + A1 + A2)) i j)
      (-(A1 * A1) i j) (-(A1 * A2) i j)
    simp only [abs_neg] at htri
    rw [show ((connectionR1 θ₁ ψ₁)ᵀ * frameStep2 θ₁ ψ₁ θ₂ ψ₂ -
          (1 - A1) * (1 + A1 + A2)) i j - (A1 * A1) i j - (A1 * A2) i j =
        ((connectionR1 θ₁ ψ₁)ᵀ * frameStep2 θ₁ ψ₁ θ₂ ψ₂ -
          (1 - A1) * (1 + A1 + A2)) i j + -(A1 * A1) i j + -(A1 * A2) i j by ring]
    linarith [htri, hm, hA11, hA12]
  have h_l10 : (1 + A1) 2 0 = θ₁ := by simp [A1, genA1_apply]
  have h_l11 : (1 + A1) 2 1 = ψ₁ := by simp [A1, genA1_apply]
  have h_l20 : (1 + A1 + A2) 2 0 = θ₁ - ψ₂ := by simp [A1, A2, genA1_apply, genA2_apply]; ring
  have h_l21 : (1 + A1 + A2) 2 1 = ψ₁ + θ₂ := by simp [A1, A2, genA1_apply, genA2_apply]
  have h_l30 : (1 + A2) 2 0 = -ψ₂ := by simp [A2, genA2_apply]
  have h_l31 : (1 + A2) 2 1 = θ₂ := by simp [A2, genA2_apply]
  have hl20 : |θ₁ - ψ₂| ≤ 2 * r := (abs_sub _ _).trans (by linarith)
  have hl21 : |ψ₁ + θ₂| ≤ 2 * r := (abs_add_le _ _).trans (by linarith)
  have hn10 : |frameNormal (frameStep1 θ₁ ψ₁) 0 - θ₁| ≤ 2 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h1 2 0; rw [h_l10] at h; exact h
  have hn11 : |frameNormal (frameStep1 θ₁ ψ₁) 1 - ψ₁| ≤ 2 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h1 2 1; rw [h_l11] at h; exact h
  have hn20 : |frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 0 - (θ₁ - ψ₂)| ≤ 15 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h2 2 0; rw [h_l20] at h; exact h
  have hn21 : |frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 1 - (ψ₁ + θ₂)| ≤ 15 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h2 2 1; rw [h_l21] at h; exact h
  have hn30 : |frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 0 - -ψ₂| ≤ 63 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h3 2 0; rw [h_l30] at h; exact h
  have hn31 : |frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 1 - θ₂| ≤ 63 * r ^ 2 := by
    rw [frameNormal_apply]; have h := h3 2 1; rw [h_l31] at h; exact h
  have hc1 := cross2_sub_le hn10 hn11 hn20 hn21 hθ₁ hψ₁ hl20 hl21 (by positivity) hr0
  have hc2 := cross2_sub_le hn20 hn21 hn30 hn31 hl20 hl21
    (by rwa [abs_neg]) hθ₂ (by positivity) (by positivity)
  have hc1' : |(frameNormal (frameStep1 θ₁ ψ₁) 0 * frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 1 -
        frameNormal (frameStep1 θ₁ ψ₁) 1 * frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 0) -
      (θ₁ * (ψ₁ + θ₂) - ψ₁ * (θ₁ - ψ₂))| ≤ 98 * r ^ 3 := by
    refine hc1.trans ?_
    have hp : 2 * (2 * r ^ 2 * (2 * r + 15 * r ^ 2) + r * (15 * r ^ 2)) =
        38 * r ^ 3 + 60 * r ^ 4 := by ring
    linarith [hp, hr4_le]
  have hc2' : |(frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 0 * frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 1 -
        frameNormal (frameStep2 θ₁ ψ₁ θ₂ ψ₂) 1 * frameNormal (frameStep3 θ₁ ψ₁ θ₂ ψ₂) 0) -
      ((θ₁ - ψ₂) * θ₂ - (ψ₁ + θ₂) * -ψ₂)| ≤ 2172 * r ^ 3 := by
    refine hc2.trans ?_
    have hp : 2 * (15 * r ^ 2 * (r + 63 * r ^ 2) + 2 * r * (63 * r ^ 2)) =
        282 * r ^ 3 + 1890 * r ^ 4 := by ring
    linarith [hp, hr4_le]
  have halg : (θ₁ * (ψ₁ + θ₂) - ψ₁ * (θ₁ - ψ₂)) + ((θ₁ - ψ₂) * θ₂ - (ψ₁ + θ₂) * -ψ₂) =
      2 * (θ₁ * θ₂ + ψ₁ * ψ₂) := by ring
  rw [gaussMapProjectedDoubleArea_def, ← halg]
  have hsub : ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d ↦ by ring
  rw [hsub]
  exact (abs_add_le _ _).trans (by linarith)

/-- Asymptotic `O(t³)` expansion of `gaussMapProjectedDoubleArea` along `t ↦ (tθ₁, tψ₁, tθ₂, tψ₂)`
against `2 t² (θ₁θ₂ + ψ₁ψ₂)`. -/
theorem gaussMapProjectedDoubleArea_sub_isBigO (θ₁ ψ₁ θ₂ ψ₂ : ℝ) :
    (fun t : ℝ ↦ gaussMapProjectedDoubleArea (t * θ₁) (t * ψ₁) (t * θ₂) (t * ψ₂) -
        2 * ((t * θ₁) * (t * θ₂) + (t * ψ₁) * (t * ψ₂))) =O[𝓝 0] fun t ↦ t ^ 3 := by
  let M : ℝ := max (max |θ₁| |ψ₁|) (max |θ₂| |ψ₂|) + 1
  refine IsBigO.of_bound (2270 * M ^ 3) ?_
  filter_upwards [eventually_abs_mul_le M (by positivity)] with t hr
  have hrhs : 2270 * (|t| * M) ^ 3 = 2270 * M ^ 3 * |t ^ 3| := by rw [abs_pow]; ring
  simpa [Real.norm_eq_abs, hrhs] using gaussMapProjectedDoubleArea_sub_le
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind)
    (by rw [abs_mul]; gcongr; grind) (by rw [abs_mul]; gcongr; grind) hr

end

end Papers.arxiv_2406_13590
