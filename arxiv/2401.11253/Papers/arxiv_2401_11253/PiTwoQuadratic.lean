module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Navara, Jan Ševic,
   "Maximum Likelihood Estimators of Quantum Probabilities", arXiv:2401.11253 (v1),
   https://arxiv.org/abs/2401.11253. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2401_11253.NonConstructible
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Quadratic Elimination and Closed-Form MLE for Three-Block `Π` Diagrams

Formalizes the closed-form quadratic elimination and two-step MLE characterization for
`piTwoHypergraph` (Section 10, lines 715–822)
of Mirko Navara and Jan Ševic, *"Maximum Likelihood Estimators of Quantum Probabilities"*
(`arXiv:2401.11253v1`).
-/

public section

namespace Papers.arxiv_2401_11253

open scoped Finset Hypergraph

section QuadraticEliminationAndPiTwoMLE

/-- Quadratic leading coefficient $A = b_2 (a_2 + a_3 + b_1)$ for $c_2$ (lines 815–821). -/
noncomputable def piTwoQuadA (_a₁ a₂ a₃ b₁ b₂ : ℝ) : ℝ := b₂ * (a₂ + a₃ + b₁)
lemma piTwoQuadA_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoQuadA a₁ a₂ a₃ b₁ b₂ = b₂ * (a₂ + a₃ + b₁) := by rfl

/-- Quadratic linear coefficient $B = (a_2 + a_3)(a_1 + a_2) + b_1 a_2 - b_2(a_2 + b_1)$. -/
noncomputable def piTwoQuadB (a₁ a₂ a₃ b₁ b₂ : ℝ) : ℝ :=
  (a₂ + a₃) * (a₁ + a₂) + b₁ * a₂ - b₂ * (a₂ + b₁)
lemma piTwoQuadB_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoQuadB a₁ a₂ a₃ b₁ b₂ = (a₂ + a₃) * (a₁ + a₂) + b₁ * a₂ - b₂ * (a₂ + b₁) := by rfl

/-- Quadratic constant coefficient $C = -a_2 (a_1 + a_2 + b_1)$. -/
noncomputable def piTwoQuadC (a₁ a₂ _a₃ b₁ _b₂ : ℝ) : ℝ := -(a₂ * (a₁ + a₂ + b₁))
lemma piTwoQuadC_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoQuadC a₁ a₂ a₃ b₁ b₂ = -(a₂ * (a₁ + a₂ + b₁)) := by rfl

/-- Closed-form unique root $c_2 = (-B + \sqrt{B^2 - 4AC}) / (2A) \in (0, 1)$ (lines 815–821). -/
noncomputable def piTwoSplitC2 (a₁ a₂ a₃ b₁ b₂ : ℝ) : ℝ :=
  let A := piTwoQuadA a₁ a₂ a₃ b₁ b₂; let B := piTwoQuadB a₁ a₂ a₃ b₁ b₂
  let C := piTwoQuadC a₁ a₂ a₃ b₁ b₂
  (-B + √(B ^ 2 - 4 * A * C)) / (2 * A)
lemma piTwoSplitC2_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ = (-piTwoQuadB a₁ a₂ a₃ b₁ b₂ + √(piTwoQuadB a₁ a₂ a₃ b₁ b₂ ^ 2 -
      4 * piTwoQuadA a₁ a₂ a₃ b₁ b₂ * piTwoQuadC a₁ a₂ a₃ b₁ b₂)) /
      (2 * piTwoQuadA a₁ a₂ a₃ b₁ b₂) := by rfl

/-- Closed-form splitting parameter $c_1 = (a_2 + c_2 b_2) / (a_1 + a_2 + c_2 b_2)$ (line 817). -/
noncomputable def piTwoSplitC1 (a₁ a₂ a₃ b₁ b₂ : ℝ) : ℝ :=
  let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; (a₂ + c₂ * b₂) / (a₁ + a₂ + c₂ * b₂)
lemma piTwoSplitC1_def (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoSplitC1 a₁ a₂ a₃ b₁ b₂ = (a₂ + piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ * b₂) /
      (a₁ + a₂ + piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ * b₂) := by rfl

section QuadraticProperties

variable {a₁ a₂ a₃ b₁ b₂ : ℝ}

/-- Leading quadratic coefficient `piTwoQuadA` is strictly positive. -/
theorem piTwoQuadA_pos (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    0 < piTwoQuadA a₁ a₂ a₃ b₁ b₂ := by rw [piTwoQuadA_def]; exact mul_pos hb₂ (by linarith)

/-- Constant quadratic term `piTwoQuadC` is strictly negative. -/
theorem piTwoQuadC_neg (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) :
    piTwoQuadC a₁ a₂ a₃ b₁ b₂ < 0 := by rw [piTwoQuadC_def]; nlinarith

/-- Evaluation of the elimination quadratic at `1`: `A + B + C = a₃ * (a₁ + a₂ + b₂)`. -/
theorem piTwoQuad_eval_one_eq (a₁ a₂ a₃ b₁ b₂ : ℝ) :
    piTwoQuadA a₁ a₂ a₃ b₁ b₂ + piTwoQuadB a₁ a₂ a₃ b₁ b₂ + piTwoQuadC a₁ a₂ a₃ b₁ b₂ =
      a₃ * (a₁ + a₂ + b₂) := by rw [piTwoQuadA_def, piTwoQuadB_def, piTwoQuadC_def]; ring

/-- Discriminant `B ^ 2 - 4 * A * C` of the elimination quadratic is strictly positive. -/
theorem piTwoQuad_disc_pos (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) : 0 < piTwoQuadB a₁ a₂ a₃ b₁ b₂ ^ 2 -
      4 * piTwoQuadA a₁ a₂ a₃ b₁ b₂ * piTwoQuadC a₁ a₂ a₃ b₁ b₂ :=
  have := piTwoQuadA_pos (a₁ := a₁) ha₂ ha₃ hb₁ hb₂
  have := piTwoQuadC_neg (a₃ := a₃) (b₂ := b₂) ha₁ ha₂ hb₁
  by nlinarith [sq_nonneg (piTwoQuadB a₁ a₂ a₃ b₁ b₂)]

private lemma piTwoQuad_absB_lt_sqrt_disc (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    |piTwoQuadB a₁ a₂ a₃ b₁ b₂| <
      √(piTwoQuadB a₁ a₂ a₃ b₁ b₂ ^ 2 -
        4 * piTwoQuadA a₁ a₂ a₃ b₁ b₂ * piTwoQuadC a₁ a₂ a₃ b₁ b₂) :=
  have := piTwoQuadA_pos (a₁ := a₁) ha₂ ha₃ hb₁ hb₂
  have := piTwoQuadC_neg (a₃ := a₃) (b₂ := b₂) ha₁ ha₂ hb₁
  Real.sqrt_sq (abs_nonneg _) ▸ Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [sq_abs]; nlinarith)

/-- `piTwoSplitC2` satisfies `A * c₂² + B * c₂ + C = 0`. -/
theorem piTwoSplitC2_isRoot (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    let A := piTwoQuadA a₁ a₂ a₃ b₁ b₂; let B := piTwoQuadB a₁ a₂ a₃ b₁ b₂
    let C := piTwoQuadC a₁ a₂ a₃ b₁ b₂; let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂
    A * c₂ ^ 2 + B * c₂ + C = 0 := by
  dsimp only
  set A := piTwoQuadA a₁ a₂ a₃ b₁ b₂; set B := piTwoQuadB a₁ a₂ a₃ b₁ b₂
  set C := piTwoQuadC a₁ a₂ a₃ b₁ b₂
  have hA : 0 < A := piTwoQuadA_pos ha₂ ha₃ hb₁ hb₂
  have hD : 0 < B ^ 2 - 4 * A * C := piTwoQuad_disc_pos ha₁ ha₂ ha₃ hb₁ hb₂
  have hsq : √(B ^ 2 - 4 * A * C) ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hD.le
  rw [piTwoSplitC2_def]
  have hmul : 2 * A * ((-B + √(B ^ 2 - 4 * A * C)) / (2 * A)) = -B + √(B ^ 2 - 4 * A * C) :=
    mul_div_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ (show (4 * A) ≠ 0 by positivity)
  have hsq2 : (-B + √(B ^ 2 - 4 * A * C)) ^ 2 + 2 * B * (-B + √(B ^ 2 - 4 * A * C)) +
      4 * A * C = 0 := by linear_combination hsq
  linear_combination (2 * A * ((-B + √(B ^ 2 - 4 * A * C)) / (2 * A)) +
    (-B + √(B ^ 2 - 4 * A * C)) + 2 * B) * hmul + hsq2

/-- `c₂ = piTwoSplitC2 a₁ a₂ a₃ b₁ b₂` lies in `(0, 1)`. -/
theorem piTwoSplitC2_mem_Ioo (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) : piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  set A := piTwoQuadA a₁ a₂ a₃ b₁ b₂; set B := piTwoQuadB a₁ a₂ a₃ b₁ b₂
  set C := piTwoQuadC a₁ a₂ a₃ b₁ b₂; set D := B ^ 2 - 4 * A * C
  have hA : 0 < A := piTwoQuadA_pos ha₂ ha₃ hb₁ hb₂
  have hC : C < 0 := piTwoQuadC_neg ha₁ ha₂ hb₁
  have h1 : 0 < A + B + C := by rw [piTwoQuad_eval_one_eq]; exact mul_pos ha₃ (by linarith)
  have hD : 0 < D := piTwoQuad_disc_pos ha₁ ha₂ ha₃ hb₁ hb₂
  have h_absB_lt : |B| < √D := piTwoQuad_absB_lt_sqrt_disc ha₁ ha₂ ha₃ hb₁ hb₂
  have hpos : 0 < -B + √D := by have := le_abs_self B; linarith
  have h2AB_pos : 0 < 2 * A + B := by linarith
  have h_sqrt_lt : √D < 2 * A + B := by
    rw [← Real.sqrt_sq h2AB_pos.le]; exact Real.sqrt_lt_sqrt hD.le (by dsimp [D]; nlinarith)
  rw [Set.mem_Ioo, piTwoSplitC2_def]
  exact ⟨div_pos hpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Any root `x ≥ 0` of `A * x² + B * x + C = 0` equals `piTwoSplitC2`. -/
theorem eq_piTwoSplitC2_of_isRoot (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) {x : ℝ} (hx : 0 ≤ x)
    (hroot : piTwoQuadA a₁ a₂ a₃ b₁ b₂ * x ^ 2 + piTwoQuadB a₁ a₂ a₃ b₁ b₂ * x +
      piTwoQuadC a₁ a₂ a₃ b₁ b₂ = 0) : x = piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ := by
  set A := piTwoQuadA a₁ a₂ a₃ b₁ b₂; set B := piTwoQuadB a₁ a₂ a₃ b₁ b₂
  set C := piTwoQuadC a₁ a₂ a₃ b₁ b₂; set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂
  have hc₂_root : A * c₂ ^ 2 + B * c₂ + C = 0 := piTwoSplitC2_isRoot ha₁ ha₂ ha₃ hb₁ hb₂
  have hA := piTwoQuadA_pos (a₁ := a₁) ha₂ ha₃ hb₁ hb₂
  have h_absB_lt := piTwoQuad_absB_lt_sqrt_disc (a₁ := a₁) (a₃ := a₃) (b₂ := b₂) ha₁ ha₂ ha₃ hb₁ hb₂
  have hAc₂B_pos : 0 < A * c₂ + B := by
    have hmul : 2 * A * c₂ = -B + √(B ^ 2 - 4 * A * C) := by
      dsimp [c₂]; rw [piTwoSplitC2_def]; exact mul_div_cancel₀ _ (by positivity)
    have := neg_le_abs B; linarith
  have hfac : (x - c₂) * (A * x + (A * c₂ + B)) = 0 := by linear_combination hroot - hc₂_root
  rcases mul_eq_zero.mp hfac with h0 | hpos
  · exact sub_eq_zero.mp h0
  · exfalso; have := mul_nonneg hA.le hx; linarith

/-- Unique root of the elimination quadratic in `(0, 1)`. -/
theorem existsUnique_root_piTwoQuad_Ioo (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) : ∃! x ∈ Set.Ioo (0 : ℝ) 1,
      piTwoQuadA a₁ a₂ a₃ b₁ b₂ * x ^ 2 + piTwoQuadB a₁ a₂ a₃ b₁ b₂ * x +
        piTwoQuadC a₁ a₂ a₃ b₁ b₂ = 0 :=
  ⟨piTwoSplitC2 a₁ a₂ a₃ b₁ b₂,
    ⟨piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂, piTwoSplitC2_isRoot ha₁ ha₂ ha₃ hb₁ hb₂⟩,
    fun _ ⟨hx, hroot⟩ ↦ eq_piTwoSplitC2_of_isRoot ha₁ ha₂ ha₃ hb₁ hb₂ hx.1.le hroot⟩

/-- Unique root of the elimination quadratic in `[0, 1]`. -/
theorem existsUnique_root_piTwoQuad_Icc (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) : ∃! x ∈ Set.Icc (0 : ℝ) 1,
      piTwoQuadA a₁ a₂ a₃ b₁ b₂ * x ^ 2 + piTwoQuadB a₁ a₂ a₃ b₁ b₂ * x +
        piTwoQuadC a₁ a₂ a₃ b₁ b₂ = 0 :=
  ⟨piTwoSplitC2 a₁ a₂ a₃ b₁ b₂,
    ⟨Set.Ioo_subset_Icc_self (piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂),
      piTwoSplitC2_isRoot ha₁ ha₂ ha₃ hb₁ hb₂⟩,
    fun _ ⟨hx, hroot⟩ ↦ eq_piTwoSplitC2_of_isRoot ha₁ ha₂ ha₃ hb₁ hb₂ hx.1 hroot⟩

private lemma piTwoSplitC1_mul_eq (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    piTwoSplitC1 a₁ a₂ a₃ b₁ b₂ * (a₁ + a₂ + piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ * b₂) =
      a₂ + piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ * b₂ := by
  have hc₂ := (piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂).1
  rw [piTwoSplitC1_def]; exact div_mul_cancel₀ _ (by positivity)

/-- `c₁ = piTwoSplitC1 a₁ a₂ a₃ b₁ b₂` lies in `(0, 1)`. -/
theorem piTwoSplitC1_mem_Ioo (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) : piTwoSplitC1 a₁ a₂ a₃ b₁ b₂ ∈ Set.Ioo (0 : ℝ) 1 := by
  have hc₂ := (piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂).1
  have hden : 0 < a₁ + a₂ + piTwoSplitC2 a₁ a₂ a₃ b₁ b₂ * b₂ := by positivity
  rw [Set.mem_Ioo, piTwoSplitC1_def]
  exact ⟨div_pos (by positivity) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Dual elimination identity `c₂ = (a₂ + c₁ * b₁) / (a₂ + a₃ + c₁ * b₁)`. -/
theorem piTwoSplitC2_eq_dual (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂; let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂
    c₂ = (a₂ + c₁ * b₁) / (a₂ + a₃ + c₁ * b₁) := by
  dsimp only; set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hc₁_pos := (piTwoSplitC1_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂).1
  have hc₂_pos := (piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂).1
  have hroot := piTwoSplitC2_isRoot ha₁ ha₂ ha₃ hb₁ hb₂
  dsimp only at hroot; rw [piTwoQuadA_def, piTwoQuadB_def, piTwoQuadC_def] at hroot
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ (show a₁ + a₂ + c₂ * b₂ ≠ 0 by positivity)
  linear_combination b₁ * (c₂ - 1) * piTwoSplitC1_mul_eq ha₁ ha₂ ha₃ hb₁ hb₂ + hroot

/-- Shared ratio identity at `y₁`:
`(1 - c₁) / (a₁ + (1 - c₁) * b₁) = c₁ / (a₂ + c₁ * b₁ + c₂ * b₂)`. -/
theorem piTwoSplitC1_ratio_eq (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂; let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂
    (1 - c₁) / (a₁ + (1 - c₁) * b₁) = c₁ / (a₂ + c₁ * b₁ + c₂ * b₂) := by
  dsimp only; set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hc₁ := piTwoSplitC1_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  have hc₂ := piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  rw [div_eq_div_iff (by nlinarith [hc₁.2]) (by nlinarith [hc₁.1, hc₂.1])]
  linear_combination -piTwoSplitC1_mul_eq ha₁ ha₂ ha₃ hb₁ hb₂

/-- Shared ratio identity at `y₂`:
`(1 - c₂) / (a₃ + (1 - c₂) * b₂) = c₂ / (a₂ + c₁ * b₁ + c₂ * b₂)`. -/
theorem piTwoSplitC2_ratio_eq (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂; let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂
    (1 - c₂) / (a₃ + (1 - c₂) * b₂) = c₂ / (a₂ + c₁ * b₁ + c₂ * b₂) := by
  dsimp only; set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hc₁ := piTwoSplitC1_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  have hc₂ := piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  have hdual := piTwoSplitC2_eq_dual ha₁ ha₂ ha₃ hb₁ hb₂; dsimp only at hdual
  have hc₂_mul : c₂ * (a₂ + a₃ + c₁ * b₁) = a₂ + c₁ * b₁ :=
    (eq_div_iff (by nlinarith [hc₁.1])).mp hdual
  rw [div_eq_div_iff (by nlinarith [hc₂.2]) (by nlinarith [hc₁.1, hc₂.1])]
  linear_combination -hc₂_mul

end QuadraticProperties

/-- Closed-form MLE probability assignment on `piTwoHypergraph A₁ A₂ A₃` (lines 809–814). -/
noncomputable def piTwoMLEProb {α : Type*} (A₁ A₂ A₃ : Set α) (y₁ y₂ : α) (n : α → ℕ)
    (x : α) : ℝ :=
  have := Classical.propDecidable
  let B₁ := A₁ \ {y₁}; let B₂ := A₂ \ {y₁, y₂}; let B₃ := A₃ \ {y₂}
  let a₁ := (subsetCount B₁ n : ℝ); let a₂ := (subsetCount B₂ n : ℝ)
  let a₃ := (subsetCount B₃ n : ℝ); let b₁ := (n y₁ : ℝ); let b₂ := (n y₂ : ℝ)
  let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  if x = y₁ then (c₁ * b₁) / (a₂ + c₁ * b₁ + c₂ * b₂)
  else if x = y₂ then (c₂ * b₂) / (a₂ + c₁ * b₁ + c₂ * b₂)
  else if x ∈ B₁ then (n x : ℝ) / (a₁ + (1 - c₁) * b₁)
  else if x ∈ B₂ then (n x : ℝ) / (a₂ + c₁ * b₁ + c₂ * b₂)
  else if x ∈ B₃ then (n x : ℝ) / (a₃ + (1 - c₂) * b₂) else 0

lemma piTwoMLEProb_def {α : Type*} (A₁ A₂ A₃ : Set α) (y₁ y₂ : α) (n : α → ℕ) (x : α) :
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x =
      (have := Classical.propDecidable
       let B₁ := A₁ \ {y₁}; let B₂ := A₂ \ {y₁, y₂}; let B₃ := A₃ \ {y₂}
       let a₁ := (subsetCount B₁ n : ℝ); let a₂ := (subsetCount B₂ n : ℝ)
       let a₃ := (subsetCount B₃ n : ℝ); let b₁ := (n y₁ : ℝ); let b₂ := (n y₂ : ℝ)
       let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
       if x = y₁ then (c₁ * b₁) / (a₂ + c₁ * b₁ + c₂ * b₂)
       else if x = y₂ then (c₂ * b₂) / (a₂ + c₁ * b₁ + c₂ * b₂)
       else if x ∈ B₁ then (n x : ℝ) / (a₁ + (1 - c₁) * b₁)
       else if x ∈ B₂ then (n x : ℝ) / (a₂ + c₁ * b₁ + c₂ * b₂)
       else if x ∈ B₃ then (n x : ℝ) / (a₃ + (1 - c₂) * b₂) else 0) := by rfl

section PiTwoMLEProofs

variable {α : Type*} {A₁ A₂ A₃ : Set α} {y₁ y₂ : α} {n : α → ℕ}

private lemma piTwo_params_spec (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂})
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ); let b₁ := (n y₁ : ℝ); let b₂ := (n y₂ : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
    (0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < b₁ ∧ 0 < b₂) ∧
      (c₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ c₂ ∈ Set.Ioo (0 : ℝ) 1) ∧
      ((1 - c₁) / (a₁ + (1 - c₁) * b₁) = c₁ / (a₂ + c₁ * b₁ + c₂ * b₂) ∧
       (1 - c₂) / (a₃ + (1 - c₂) * b₂) = c₂ / (a₂ + c₁ * b₁ + c₂ * b₂)) ∧
      (a₁ + (1 - c₁) * b₁ ≠ 0 ∧ a₂ + c₁ * b₁ + c₂ * b₂ ≠ 0 ∧ a₃ + (1 - c₂) * b₂ ≠ 0) := by
  dsimp only
  have hsc : ∀ (S : Set α) (hS : S.Finite), S.Nonempty → S ⊆ V(piTwoHypergraph A₁ A₂ A₃) →
      (0 : ℝ) < subsetCount S n := fun _ hS ⟨x, hx⟩ hSV ↦ by
    exact_mod_cast (subsetCount_pos_iff hS).mpr ⟨x, hx, hn x (hSV hx)⟩
  have ha₁ := hsc _ (hfin.1.subset Set.sdiff_subset) hB.1 fun _ hx ↦ mem_piTwo_V_of_mem_A₁ hx.1
  have ha₂ := hsc _ (hfin.2.1.subset Set.sdiff_subset) hB.2.1 fun _ hx ↦ mem_piTwo_V_of_mem_A₂ hx.1
  have ha₃ := hsc _ (hfin.2.2.subset Set.sdiff_subset) hB.2.2 fun _ hx ↦ mem_piTwo_V_of_mem_A₃ hx.1
  have hb₁ : (0 : ℝ) < n y₁ := by exact_mod_cast hn y₁ (mem_piTwo_V_of_mem_A₁ (piTwo_y₁_mem h12).1)
  have hb₂ : (0 : ℝ) < n y₂ := by exact_mod_cast hn y₂ (mem_piTwo_V_of_mem_A₃ (piTwo_y₂_mem h23).2)
  have hc₂ := piTwoSplitC2_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  have hc₁ := piTwoSplitC1_mem_Ioo ha₁ ha₂ ha₃ hb₁ hb₂
  have hr1 := piTwoSplitC1_ratio_eq ha₁ ha₂ ha₃ hb₁ hb₂
  have hr2 := piTwoSplitC2_ratio_eq ha₁ ha₂ ha₃ hb₁ hb₂
  dsimp only at hr1 hr2
  exact ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, ⟨hc₁, hc₂⟩, ⟨hr1, hr2⟩,
    ⟨by nlinarith [hc₁.2], by nlinarith [hc₁.1, hc₂.1], by nlinarith [hc₂.2]⟩⟩

/-- Value of `piTwoMLEProb` at shared vertex `y₁`. -/
theorem piTwoMLEProb_apply_y₁ (A₁ A₂ A₃ : Set α) (y₁ y₂ : α) (n : α → ℕ) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n y₁ =
      (c₁ * (n y₁ : ℝ)) / (a₂ + c₁ * (n y₁ : ℝ) + c₂ * (n y₂ : ℝ)) := by
  simp [piTwoMLEProb_def]

/-- Value of `piTwoMLEProb` at shared vertex `y₂`. -/
theorem piTwoMLEProb_apply_y₂ (hne : y₁ ≠ y₂) (A₁ A₂ A₃ : Set α) (n : α → ℕ) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n y₂ =
      (c₂ * (n y₂ : ℝ)) / (a₂ + c₁ * (n y₁ : ℝ) + c₂ * (n y₂ : ℝ)) := by
  simp [piTwoMLEProb_def, hne.symm]

/-- Value of `piTwoMLEProb` on interior outcomes `x ∈ A₁ \ {y₁}`. -/
theorem piTwoMLEProb_apply_B₁ (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    {x : α} (hx : x ∈ A₁ \ {y₁}) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x = (n x : ℝ) / (a₁ + (1 - c₁) * (n y₁ : ℝ)) := by
  have hx1 : x ≠ y₁ := Set.mem_singleton_iff.not.mp hx.2
  have hx2 : x ≠ y₂ := fun h ↦ Set.disjoint_right.mp h13 (piTwo_y₂_mem h23).2 (h ▸ hx.1)
  simp [piTwoMLEProb_def, hx1, hx2, hx]

/-- Value of `piTwoMLEProb` on interior outcomes `x ∈ A₂ \ {y₁, y₂}`. -/
theorem piTwoMLEProb_apply_B₂ (h12 : A₁ ∩ A₂ = {y₁}) {x : α} (hx : x ∈ A₂ \ {y₁, y₂}) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x = (n x : ℝ) / (a₂ + c₁ * (n y₁ : ℝ) + c₂ * (n y₂ : ℝ)) := by
  have hx1 : x ≠ y₁ := fun h ↦ hx.2 (Or.inl h)
  have hx2 : x ≠ y₂ := fun h ↦ hx.2 (Or.inr h)
  have hxnB₁ : x ∉ A₁ \ {y₁} := fun ⟨hx1, hxy⟩ ↦
    hxy (Set.mem_singleton_iff.mp (h12 ▸ ⟨hx1, hx.1⟩))
  simp [piTwoMLEProb_def, hx1, hx2, hxnB₁, hx]

/-- Value of `piTwoMLEProb` on interior outcomes `x ∈ A₃ \ {y₂}`. -/
theorem piTwoMLEProb_apply_B₃ (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂})
    (h13 : Disjoint A₁ A₃) {x : α} (hx : x ∈ A₃ \ {y₂}) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂)
    piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x = (n x : ℝ) / (a₃ + (1 - c₂) * (n y₂ : ℝ)) := by
  have hx1 : x ≠ y₁ := fun h ↦ Set.disjoint_left.mp h13 (piTwo_y₁_mem h12).1 (h ▸ hx.1)
  have hx2 : x ≠ y₂ := Set.mem_singleton_iff.not.mp hx.2
  have hxnB₁ : x ∉ A₁ \ {y₁} := fun h ↦
    Set.disjoint_left.mp (h13.mono Set.sdiff_subset Set.sdiff_subset) h hx
  have hxnB₂ : x ∉ A₂ \ {y₁, y₂} := fun ⟨hx2', hxy⟩ ↦
    hxy (Or.inr (Set.mem_singleton_iff.mp (h23 ▸ ⟨hx2', hx.1⟩)))
  simp [piTwoMLEProb_def, hx1, hx2, hxnB₁, hxnB₂, hx]

/-- Strict positivity of `piTwoMLEProb` on all outcomes in `V(piTwoHypergraph A₁ A₂ A₃)`. -/
theorem piTwoMLEProb_pos (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x := by
  obtain ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, ⟨hc₁, hc₂⟩, -, -⟩ := piTwo_params_spec hfin h12 h23 hB hn
  have hne := piTwo_y₁_ne_y₂ h12 h23 h13
  intro x hx
  have hnx : 0 < (n x : ℝ) := by exact_mod_cast hn x hx
  by_cases h1 : x = y₁
  · rw [h1, piTwoMLEProb_apply_y₁]; exact div_pos (mul_pos hc₁.1 hb₁) (by nlinarith [hc₁.1, hc₂.1])
  · by_cases h2 : x = y₂
    · rw [h2, piTwoMLEProb_apply_y₂ hne]
      exact div_pos (mul_pos hc₂.1 hb₂) (by nlinarith [hc₁.1, hc₂.1])
    · rw [piTwoHypergraph_vertexSet] at hx
      rcases hx with (hx1 | hx2) | hx3
      · rw [piTwoMLEProb_apply_B₁ h23 h13 ⟨hx1, h1⟩]; exact div_pos hnx (by nlinarith [hc₁.2])
      · rw [piTwoMLEProb_apply_B₂ h12 ⟨hx2, fun h ↦ h.elim h1 h2⟩]
        exact div_pos hnx (by nlinarith [hc₁.1, hc₂.1])
      · rw [piTwoMLEProb_apply_B₃ h12 h23 h13 ⟨hx3, h2⟩]; exact div_pos hnx (by nlinarith [hc₂.2])

private lemma piTwoMLEProb_subsetProb_and_sums (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    let p := piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n
    subsetProb (A₁ \ {y₁}) p = a₁ / (a₁ + (1 - c₁) * (n y₁ : ℝ)) ∧
      subsetProb (A₂ \ {y₁, y₂}) p = a₂ / (a₂ + c₁ * (n y₁ : ℝ) + c₂ * (n y₂ : ℝ)) ∧
      subsetProb (A₃ \ {y₂}) p = a₃ / (a₃ + (1 - c₂) * (n y₂ : ℝ)) ∧
      (∑ x ∈ hfin.1.toFinset, p x = 1) ∧ (∑ x ∈ hfin.2.1.toFinset, p x = 1) ∧
      (∑ x ∈ hfin.2.2.toFinset, p x = 1) := by
  classical
  dsimp only
  obtain ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, -, ⟨hr1, hr2⟩, ⟨hd1, hd2, hd3⟩⟩ :=
    piTwo_params_spec hfin h12 h23 hB hn
  set a₁ : ℝ := (subsetCount (A₁ \ {y₁}) n : ℝ); set a₂ : ℝ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
  set a₃ : ℝ := (subsetCount (A₃ \ {y₂}) n : ℝ); set b₁ : ℝ := (n y₁ : ℝ); set b₂ : ℝ := (n y₂ : ℝ)
  set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hne := piTwo_y₁_ne_y₂ h12 h23 h13
  have hB₁f := hfin.1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)
  have hB₂f := hfin.2.1.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)
  have hB₃f := hfin.2.2.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)
  have hsum_blk : ∀ (S : Set α) (hS : S.Finite) {d : ℝ},
      (∀ x ∈ S, piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x = (n x : ℝ) / d) →
      subsetProb S (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n) = (subsetCount S n : ℝ) / d :=
    fun S hS {_} hval ↦ by
      rw [subsetProb_eq_sum_toFinset hS,
        Finset.sum_congr rfl fun x hx ↦ hval x (hS.mem_toFinset.mp hx),
        ← Finset.sum_div, ← subsetCount_cast_eq_sum_toFinset hS]
  have hsB₁ := hsum_blk _ hB₁f fun _ hx ↦ piTwoMLEProb_apply_B₁ h23 h13 hx
  have hsB₂ := hsum_blk _ hB₂f fun _ hx ↦ piTwoMLEProb_apply_B₂ h12 hx
  have hsB₃ := hsum_blk _ hB₃f fun _ hx ↦ piTwoMLEProb_apply_B₃ h12 h23 h13 hx
  refine ⟨hsB₁, hsB₂, hsB₃, ?_, ?_, ?_⟩
  · rw [piTwo_sum_A₁ hfin.1 h12, ← subsetProb_eq_sum_toFinset hB₁f, hsB₁, piTwoMLEProb_apply_y₁,
      show c₁ * b₁ / (a₂ + c₁ * b₁ + c₂ * b₂) = (1 - c₁) * b₁ / (a₁ + (1 - c₁) * b₁) by
        linear_combination -b₁ * hr1, ← add_div, div_self hd1]
  · rw [piTwo_sum_A₂ hfin.2.1 h12 h23 h13, ← subsetProb_eq_sum_toFinset hB₂f, hsB₂,
      piTwoMLEProb_apply_y₁, piTwoMLEProb_apply_y₂ hne, ← add_div, ← add_div, div_self hd2]
  · rw [piTwo_sum_A₃ hfin.2.2 h23, ← subsetProb_eq_sum_toFinset hB₃f, hsB₃,
      piTwoMLEProb_apply_y₂ hne,
      show c₂ * b₂ / (a₂ + c₁ * b₁ + c₂ * b₂) = (1 - c₂) * b₂ / (a₃ + (1 - c₂) * b₂) by
        linear_combination -b₂ * hr2, ← add_div, div_self hd3]

/-- The closed-form distribution `piTwoMLEProb` satisfies `IsProb (piTwoHypergraph A₁ A₂ A₃)`. -/
theorem isProb_piTwoMLEProb (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    IsProb (piTwoHypergraph A₁ A₂ A₃) (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n) :=
  have hs := piTwoMLEProb_subsetProb_and_sums hfin h12 h23 h13 hB hn
  isProb_piTwoHypergraph_of_sums hfin
    (fun x hx ↦ (piTwoMLEProb_pos hfin h12 h23 h13 hB hn x hx).le) hs.2.2.2.1 hs.2.2.2.2.1
    hs.2.2.2.2.2

private lemma piTwo_block_kl_bound {S : Set α} (hS : S.Finite) (hSne : S.Nonempty)
    (hSV : S ⊆ V(piTwoHypergraph A₁ A₂ A₃)) (w q p : α → ℝ)
    (hw_pos : ∀ x ∈ hS.toFinset, 0 < w x)
    (hq_pos : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x → 0 < q x)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x)
    (hq_sum : ∑ x ∈ hS.toFinset, q x = 1)
    (hemp : ∀ x ∈ hS.toFinset, w x / ∑ j ∈ hS.toFinset, w j = p x) :
    ∑ i ∈ hS.toFinset, w i * Real.log (q i) ≤ ∑ i ∈ hS.toFinset, w i * Real.log (p i) := by
  have hle := sum_mul_log_le_empirical (hS.toFinset_nonempty.mpr hSne) hw_pos
    (fun x hx ↦ hq_pos x (hSV (hS.mem_toFinset.mp hx)) (hn x (hSV (hS.mem_toFinset.mp hx))))
    hq_sum
  exact hle.trans_eq (Finset.sum_congr rfl fun x hx ↦ by rw [hemp x hx])

/-- **Closed-form MLE optimality on `piTwoHypergraph`** (Section 10, lines 809–828). -/
theorem isMLE_piTwoMLEProb (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite) (h12 : A₁ ∩ A₂ = {y₁})
    (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) :
    IsMLE (piTwoHypergraph A₁ A₂ A₃) n (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n) := by
  classical
  have hVfin := (isOutcomeHypergraph_piTwoHypergraph hfin h12 h23).vertexSet_finite
  have hp_prob := isProb_piTwoMLEProb hfin h12 h23 h13 hB hn
  have hp_pos := piTwoMLEProb_pos hfin h12 h23 h13 hB hn
  rw [isMLE_iff_isMaxOn_logLikelihood hVfin
    ⟨piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n, hp_prob, fun x hx _ ↦ hp_pos x hx⟩ hp_prob]
  refine ⟨fun x hx _ ↦ hp_pos x hx, fun q hq hq_pos ↦ ?_⟩
  obtain ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, ⟨hc₁, hc₂⟩, ⟨hr1, hr2⟩, -⟩ :=
    piTwo_params_spec hfin h12 h23 hB hn
  set a₁ : ℝ := (subsetCount (A₁ \ {y₁}) n : ℝ); set a₂ : ℝ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
  set a₃ : ℝ := (subsetCount (A₃ \ {y₂}) n : ℝ); set b₁ : ℝ := (n y₁ : ℝ); set b₂ : ℝ := (n y₂ : ℝ)
  set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hne := piTwo_y₁_ne_y₂ h12 h23 h13
  have hB₁f := hfin.1.subset (Set.sdiff_subset : A₁ \ {y₁} ⊆ A₁)
  have hB₂f := hfin.2.1.subset (Set.sdiff_subset : A₂ \ {y₁, y₂} ⊆ A₂)
  have hB₃f := hfin.2.2.subset (Set.sdiff_subset : A₃ \ {y₂} ⊆ A₃)
  set w₁ : α → ℝ := fun x ↦ if x = y₁ then (1 - c₁) * b₁ else (n x : ℝ) with hw₁_def
  set w₂ : α → ℝ := fun x ↦ if x = y₁ then c₁ * b₁ else if x = y₂ then c₂ * b₂ else (n x : ℝ)
    with hw₂_def
  set w₃ : α → ℝ := fun x ↦ if x = y₂ then (1 - c₂) * b₂ else (n x : ℝ) with hw₃_def
  have hw₁_eq : ∀ x ∈ A₁ \ {y₁}, w₁ x = (n x : ℝ) :=
    fun _ hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx.2 h).elim
  have hw₂_eq : ∀ x ∈ A₂ \ {y₁, y₂}, w₂ x = (n x : ℝ) := fun x hx ↦ by
    have h1 : x ≠ y₁ := fun e ↦ hx.2 (Or.inl e); have h2 : x ≠ y₂ := fun e ↦ hx.2 (Or.inr e)
    simp only [hw₂_def, h1, h2, ↓reduceIte]
  have hw₃_eq : ∀ x ∈ A₃ \ {y₂}, w₃ x = (n x : ℝ) :=
    fun _ hx ↦ ite_eq_right_iff.mpr fun h ↦ (hx.2 h).elim
  have hsum_w : ∀ (S : Set α) (hS : S.Finite) (w : α → ℝ),
      (∀ x ∈ S, w x = (n x : ℝ)) → ∑ x ∈ hS.toFinset, w x = (subsetCount S n : ℝ) :=
    fun _ hS _ hw ↦ (Finset.sum_congr rfl fun x hx ↦ hw x (hS.mem_toFinset.mp hx)).trans
      (subsetCount_cast_eq_sum_toFinset hS n).symm
  have hW₁ : ∑ x ∈ hfin.1.toFinset, w₁ x = a₁ + (1 - c₁) * b₁ := by
    rw [piTwo_sum_A₁ hfin.1 h12, hsum_w _ hB₁f w₁ hw₁_eq]; simp [hw₁_def, a₁]
  have hW₂ : ∑ x ∈ hfin.2.1.toFinset, w₂ x = a₂ + c₁ * b₁ + c₂ * b₂ := by
    rw [piTwo_sum_A₂ hfin.2.1 h12 h23 h13, hsum_w _ hB₂f w₂ hw₂_eq]; simp [hw₂_def, a₂, hne.symm]
  have hW₃ : ∑ x ∈ hfin.2.2.toFinset, w₃ x = a₃ + (1 - c₂) * b₂ := by
    rw [piTwo_sum_A₃ hfin.2.2 h23, hsum_w _ hB₃f w₃ hw₃_eq]; simp [hw₃_def, a₃]
  have hle1 := piTwo_block_kl_bound hfin.1 ⟨y₁, (piTwo_y₁_mem h12).1⟩
    (fun _ hx ↦ mem_piTwo_V_of_mem_A₁ hx) w₁ q (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n)
    (fun x hx ↦ by
      by_cases h : x = y₁
      · simp only [hw₁_def, h, ↓reduceIte]; exact mul_pos (by linarith [hc₁.2]) hb₁
      · simp only [hw₁_def, h, ↓reduceIte]
        exact_mod_cast hn x (mem_piTwo_V_of_mem_A₁ (hfin.1.mem_toFinset.mp hx)))
    hq_pos hn (hq.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inl rfl) hfin.1)
    (fun x hx ↦ by
      rw [hW₁]; by_cases h : x = y₁
      · simp only [hw₁_def, h, ↓reduceIte, piTwoMLEProb_apply_y₁]; linear_combination b₁ * hr1
      · simp only [hw₁_def, h, ↓reduceIte]
        exact (piTwoMLEProb_apply_B₁ h23 h13 ⟨hfin.1.mem_toFinset.mp hx, h⟩).symm)
  have hle2 := piTwo_block_kl_bound hfin.2.1 ⟨y₁, (piTwo_y₁_mem h12).2⟩
    (fun _ hx ↦ mem_piTwo_V_of_mem_A₂ hx) w₂ q (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n)
    (fun x hx ↦ by
      by_cases h1 : x = y₁
      · simp only [hw₂_def, h1, ↓reduceIte]; exact mul_pos hc₁.1 hb₁
      · by_cases h2 : x = y₂
        · simp only [hw₂_def, h2, hne.symm, ↓reduceIte]; exact mul_pos hc₂.1 hb₂
        · simp only [hw₂_def, h1, h2, ↓reduceIte]
          exact_mod_cast hn x (mem_piTwo_V_of_mem_A₂ (hfin.2.1.mem_toFinset.mp hx)))
    hq_pos hn
    (hq.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inr (Or.inl rfl)) hfin.2.1)
    (fun x hx ↦ by
      rw [hW₂]; by_cases h1 : x = y₁
      · simp only [hw₂_def, h1, ↓reduceIte, piTwoMLEProb_apply_y₁]; dsimp only
      · by_cases h2 : x = y₂
        · simp only [hw₂_def, h2, hne.symm, ↓reduceIte, piTwoMLEProb_apply_y₂ hne]; dsimp only
        · simp only [hw₂_def, h1, h2, ↓reduceIte]
          exact (piTwoMLEProb_apply_B₂ h12
            ⟨hfin.2.1.mem_toFinset.mp hx, fun h ↦ h.elim h1 h2⟩).symm)
  have hle3 := piTwo_block_kl_bound hfin.2.2 ⟨y₂, (piTwo_y₂_mem h23).2⟩
    (fun _ hx ↦ mem_piTwo_V_of_mem_A₃ hx) w₃ q (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n)
    (fun x hx ↦ by
      by_cases h : x = y₂
      · simp only [hw₃_def, h, ↓reduceIte]; exact mul_pos (by linarith [hc₂.2]) hb₂
      · simp only [hw₃_def, h, ↓reduceIte]
        exact_mod_cast hn x (mem_piTwo_V_of_mem_A₃ (hfin.2.2.mem_toFinset.mp hx)))
    hq_pos hn
    (hq.sum_toFinset_eq_one (by rw [piTwoHypergraph_edgeSet]; exact Or.inr (Or.inr rfl)) hfin.2.2)
    (fun x hx ↦ by
      rw [hW₃]; by_cases h : x = y₂
      · simp only [hw₃_def, h, ↓reduceIte, piTwoMLEProb_apply_y₂ hne]; linear_combination b₂ * hr2
      · simp only [hw₃_def, h, ↓reduceIte]
        exact (piTwoMLEProb_apply_B₃ h12 h23 h13 ⟨hfin.2.2.mem_toFinset.mp hx, h⟩).symm)
  have hsplit_sum : ∀ f : α → ℝ,
      (∑ x ∈ hfin.1.toFinset, w₁ x * f x) + (∑ x ∈ hfin.2.1.toFinset, w₂ x * f x) +
        (∑ x ∈ hfin.2.2.toFinset, w₃ x * f x) =
      ∑ x ∈ hVfin.toFinset, (n x : ℝ) * f x := fun f ↦ by
    have hVeq : hVfin.toFinset = ((hfin.1.union hfin.2.1).union hfin.2.2).toFinset := by
      ext x; simp [piTwoHypergraph_vertexSet]
    rw [hVeq, piTwo_sum_V hfin h12 h23 h13, piTwo_sum_A₁ hfin.1 h12,
      piTwo_sum_A₂ hfin.2.1 h12 h23 h13, piTwo_sum_A₃ hfin.2.2 h23,
      Finset.sum_congr rfl fun x hx ↦ congrArg (· * f x) (hw₁_eq x (hB₁f.mem_toFinset.mp hx)),
      Finset.sum_congr rfl fun x hx ↦ congrArg (· * f x) (hw₂_eq x (hB₂f.mem_toFinset.mp hx)),
      Finset.sum_congr rfl fun x hx ↦ congrArg (· * f x) (hw₃_eq x (hB₃f.mem_toFinset.mp hx))]
    simp [hw₁_def, hw₂_def, hw₃_def, hne.symm]; ring
  rw [logLikelihood_eq_sum_toFinset hVfin, logLikelihood_eq_sum_toFinset hVfin,
    ← hsplit_sum (fun x ↦ Real.log (q x)),
    ← hsplit_sum (fun x ↦ Real.log (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x))]
  linarith

/-- Any MLE `p` for positive frequencies on `piTwoHypergraph` agrees with `piTwoMLEProb`. -/
theorem eqOn_piTwoMLEProb_of_isMLE (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) {p : α → ℝ}
    (hmle : IsMLE (piTwoHypergraph A₁ A₂ A₃) n p) :
    Set.EqOn p (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n) V(piTwoHypergraph A₁ A₂ A₃) := fun _ hx ↦
  eqOn_of_isMLE (isOutcomeHypergraph_piTwoHypergraph hfin h12 h23).vertexSet_finite
    ⟨piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n, isProb_piTwoMLEProb hfin h12 h23 h13 hB hn,
      fun y hy _ ↦ piTwoMLEProb_pos hfin h12 h23 h13 hB hn y hy⟩
    hmle (isMLE_piTwoMLEProb hfin h12 h23 h13 hB hn) ⟨hx, hn _ hx⟩

private lemma piTwo_subsetProb_eq_of_isMLE (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) {p : α → ℝ}
    (hmle : IsMLE (piTwoHypergraph A₁ A₂ A₃) n p) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    subsetProb (A₁ \ {y₁}) p = a₁ / (a₁ + (1 - c₁) * (n y₁ : ℝ)) ∧
      subsetProb (A₂ \ {y₁, y₂}) p = a₂ / (a₂ + c₁ * (n y₁ : ℝ) + c₂ * (n y₂ : ℝ)) ∧
      subsetProb (A₃ \ {y₂}) p = a₃ / (a₃ + (1 - c₂) * (n y₂ : ℝ)) := by
  have hEq := eqOn_piTwoMLEProb_of_isMLE hfin h12 h23 h13 hB hn hmle
  have hs := piTwoMLEProb_subsetProb_and_sums hfin h12 h23 h13 hB hn
  have hsp : ∀ (S : Set α), S ⊆ V(piTwoHypergraph A₁ A₂ A₃) →
      subsetProb S p = subsetProb S (piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n) := fun _ hSV ↦ by
    rw [subsetProb_def, subsetProb_def]; exact finsum_mem_congr rfl fun _ hx ↦ hEq (hSV hx)
  dsimp only at hs ⊢
  exact ⟨(hsp (A₁ \ {y₁}) fun _ hx ↦ mem_piTwo_V_of_mem_A₁ hx.1).trans hs.1,
    (hsp (A₂ \ {y₁, y₂}) fun _ hx ↦ mem_piTwo_V_of_mem_A₂ hx.1).trans hs.2.1,
    (hsp (A₃ \ {y₂}) fun _ hx ↦ mem_piTwo_V_of_mem_A₃ hx.1).trans hs.2.2.1⟩

/-- **Block-ratio and conditional empirical identities** (Section 10, lines 727–743). -/
theorem piTwo_isMLE_block_ratios (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) {p : α → ℝ}
    (hmle : IsMLE (piTwoHypergraph A₁ A₂ A₃) n p) :
    (∀ x ∈ A₁ \ {y₁},
      (n x : ℝ) / p x = (subsetCount (A₁ \ {y₁}) n : ℝ) / subsetProb (A₁ \ {y₁}) p ∧
      p x / subsetProb (A₁ \ {y₁}) p = (n x : ℝ) / (subsetCount (A₁ \ {y₁}) n : ℝ)) ∧
    (∀ x ∈ A₂ \ {y₁, y₂},
      (n x : ℝ) / p x = (subsetCount (A₂ \ {y₁, y₂}) n : ℝ) / subsetProb (A₂ \ {y₁, y₂}) p ∧
      p x / subsetProb (A₂ \ {y₁, y₂}) p = (n x : ℝ) / (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)) ∧
    (∀ x ∈ A₃ \ {y₂},
      (n x : ℝ) / p x = (subsetCount (A₃ \ {y₂}) n : ℝ) / subsetProb (A₃ \ {y₂}) p ∧
      p x / subsetProb (A₃ \ {y₂}) p = (n x : ℝ) / (subsetCount (A₃ \ {y₂}) n : ℝ)) := by
  have hEq := eqOn_piTwoMLEProb_of_isMLE hfin h12 h23 h13 hB hn hmle
  obtain ⟨hpB₁, hpB₂, hpB₃⟩ := piTwo_subsetProb_eq_of_isMLE hfin h12 h23 h13 hB hn hmle
  obtain ⟨⟨ha₁, ha₂, ha₃, -, -⟩, -, -, ⟨hd1, hd2, hd3⟩⟩ := piTwo_params_spec hfin h12 h23 hB hn
  have hblk : ∀ {S : Set α} {d : ℝ}, S ⊆ V(piTwoHypergraph A₁ A₂ A₃) →
      (0 : ℝ) < subsetCount S n → d ≠ 0 → subsetProb S p = (subsetCount S n : ℝ) / d →
      (∀ x ∈ S, piTwoMLEProb A₁ A₂ A₃ y₁ y₂ n x = (n x : ℝ) / d) → ∀ x ∈ S,
      (n x : ℝ) / p x = (subsetCount S n : ℝ) / subsetProb S p ∧
      p x / subsetProb S p = (n x : ℝ) / (subsetCount S n : ℝ) :=
    fun hSV ha hd hpS hpx x hx ↦ by
      have hnx : (n x : ℝ) ≠ 0 := by exact_mod_cast (hn x (hSV hx)).ne'
      rw [(hEq (hSV hx)).trans (hpx x hx), hpS]; constructor <;> field_simp [ha.ne', hd, hnx]
  exact ⟨hblk (fun _ hx ↦ mem_piTwo_V_of_mem_A₁ hx.1) ha₁ hd1 hpB₁
      (fun _ hx ↦ piTwoMLEProb_apply_B₁ h23 h13 hx),
    hblk (fun _ hx ↦ mem_piTwo_V_of_mem_A₂ hx.1) ha₂ hd2 hpB₂
      (fun _ hx ↦ piTwoMLEProb_apply_B₂ h12 hx),
    hblk (fun _ hx ↦ mem_piTwo_V_of_mem_A₃ hx.1) ha₃ hd3 hpB₃
      (fun _ hx ↦ piTwoMLEProb_apply_B₃ h12 h23 h13 hx)⟩

/-- **Closed-form MLE identities for `piTwoHypergraph`** (Section 10, lines 803–814). -/
theorem piTwo_isMLE_closed_form (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) {p : α → ℝ}
    (hmle : IsMLE (piTwoHypergraph A₁ A₂ A₃) n p) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ); let b₁ := (n y₁ : ℝ); let b₂ := (n y₂ : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; let c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
    (a₁ / subsetProb (A₁ \ {y₁}) p = a₁ + (1 - c₁) * b₁ ∧
      a₂ / subsetProb (A₂ \ {y₁, y₂}) p = a₂ + c₁ * b₁ + c₂ * b₂ ∧
      a₃ / subsetProb (A₃ \ {y₂}) p = a₃ + (1 - c₂) * b₂ ∧
      b₁ / p y₁ = (a₂ + c₁ * b₁ + c₂ * b₂) / c₁ ∧
      b₂ / p y₂ = (a₂ + c₁ * b₁ + c₂ * b₂) / c₂) ∧
    ((∀ x ∈ A₁ \ {y₁}, p x = (n x : ℝ) / (a₁ + (1 - c₁) * b₁)) ∧
      (∀ x ∈ A₂ \ {y₁, y₂}, p x = (n x : ℝ) / (a₂ + c₁ * b₁ + c₂ * b₂)) ∧
      (∀ x ∈ A₃ \ {y₂}, p x = (n x : ℝ) / (a₃ + (1 - c₂) * b₂)) ∧
      p y₁ = (c₁ * b₁) / (a₂ + c₁ * b₁ + c₂ * b₂) ∧
      p y₂ = (c₂ * b₂) / (a₂ + c₁ * b₁ + c₂ * b₂)) := by
  dsimp only
  have hEq := eqOn_piTwoMLEProb_of_isMLE hfin h12 h23 h13 hB hn hmle
  obtain ⟨hpB₁, hpB₂, hpB₃⟩ := piTwo_subsetProb_eq_of_isMLE hfin h12 h23 h13 hB hn hmle
  obtain ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, ⟨hc₁, hc₂⟩, -, ⟨hd1, hd2, hd3⟩⟩ :=
    piTwo_params_spec hfin h12 h23 hB hn
  set a₁ : ℝ := (subsetCount (A₁ \ {y₁}) n : ℝ); set a₂ : ℝ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
  set a₃ : ℝ := (subsetCount (A₃ \ {y₂}) n : ℝ); set b₁ : ℝ := (n y₁ : ℝ); set b₂ : ℝ := (n y₂ : ℝ)
  set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hpy₁ : p y₁ = c₁ * b₁ / (a₂ + c₁ * b₁ + c₂ * b₂) :=
    (hEq (mem_piTwo_V_of_mem_A₁ (piTwo_y₁_mem h12).1)).trans (piTwoMLEProb_apply_y₁ _ _ _ _ _ _)
  have hpy₂ : p y₂ = c₂ * b₂ / (a₂ + c₁ * b₁ + c₂ * b₂) :=
    (hEq (mem_piTwo_V_of_mem_A₃ (piTwo_y₂_mem h23).2)).trans
      (piTwoMLEProb_apply_y₂ (piTwo_y₁_ne_y₂ h12 h23 h13) _ _ _ _)
  have hdiv : ∀ {x y d : ℝ}, x ≠ 0 → d ≠ 0 → y = x / d → x / y = d := fun hx hd hy ↦ by
    rw [hy]; field_simp [hx, hd]
  refine ⟨⟨hdiv ha₁.ne' hd1 hpB₁, hdiv ha₂.ne' hd2 hpB₂, hdiv ha₃.ne' hd3 hpB₃,
      by rw [hpy₁]; field_simp [hb₁.ne', hc₁.1.ne', hd2],
      by rw [hpy₂]; field_simp [hb₂.ne', hc₂.1.ne', hd2]⟩,
    fun x hx ↦ (hEq (mem_piTwo_V_of_mem_A₁ hx.1)).trans (piTwoMLEProb_apply_B₁ h23 h13 hx),
    fun x hx ↦ (hEq (mem_piTwo_V_of_mem_A₂ hx.1)).trans (piTwoMLEProb_apply_B₂ h12 hx),
    fun x hx ↦ (hEq (mem_piTwo_V_of_mem_A₃ hx.1)).trans (piTwoMLEProb_apply_B₃ h12 h23 h13 hx),
    hpy₁, hpy₂⟩

/-- **Splitting-parameter ratio identities** (Section 10, lines 791–794). -/
theorem piTwo_isMLE_splitting_ratios (hfin : A₁.Finite ∧ A₂.Finite ∧ A₃.Finite)
    (h12 : A₁ ∩ A₂ = {y₁}) (h23 : A₂ ∩ A₃ = {y₂}) (h13 : Disjoint A₁ A₃)
    (hB : (A₁ \ {y₁}).Nonempty ∧ (A₂ \ {y₁, y₂}).Nonempty ∧ (A₃ \ {y₂}).Nonempty)
    (hn : ∀ x ∈ V(piTwoHypergraph A₁ A₂ A₃), 0 < n x) {p : α → ℝ}
    (hmle : IsMLE (piTwoHypergraph A₁ A₂ A₃) n p)
    {x₁ x₂ x₃ : α} (hx₁ : x₁ ∈ A₁ \ {y₁}) (hx₂ : x₂ ∈ A₂ \ {y₁, y₂}) (hx₃ : x₃ ∈ A₃ \ {y₂}) :
    let a₁ := (subsetCount (A₁ \ {y₁}) n : ℝ); let a₂ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
    let a₃ := (subsetCount (A₃ \ {y₂}) n : ℝ)
    let c₂ := piTwoSplitC2 a₁ a₂ a₃ (n y₁) (n y₂); let c₁ := piTwoSplitC1 a₁ a₂ a₃ (n y₁) (n y₂)
    let K₁ := a₁ / subsetProb (A₁ \ {y₁}) p; let K₂ := a₂ / subsetProb (A₂ \ {y₁, y₂}) p
    let K₃ := a₃ / subsetProb (A₃ \ {y₂}) p
    c₁ = K₂ / (K₁ + K₂) ∧ c₁ = ((n x₂ : ℝ) * p x₁) / ((n x₁ : ℝ) * p x₂ + (n x₂ : ℝ) * p x₁) ∧
      c₂ = K₂ / (K₃ + K₂) ∧ c₂ = ((n x₂ : ℝ) * p x₃) / ((n x₃ : ℝ) * p x₂ + (n x₂ : ℝ) * p x₃) := by
  dsimp only
  have hEq := eqOn_piTwoMLEProb_of_isMLE hfin h12 h23 h13 hB hn hmle
  have hrat := piTwo_isMLE_block_ratios hfin h12 h23 h13 hB hn hmle
  obtain ⟨⟨hK₁, hK₂, hK₃, -, -⟩, -⟩ := piTwo_isMLE_closed_form hfin h12 h23 h13 hB hn hmle
  obtain ⟨⟨ha₁, ha₂, ha₃, hb₁, hb₂⟩, ⟨hc₁, hc₂⟩, -, -⟩ := piTwo_params_spec hfin h12 h23 hB hn
  set a₁ : ℝ := (subsetCount (A₁ \ {y₁}) n : ℝ); set a₂ : ℝ := (subsetCount (A₂ \ {y₁, y₂}) n : ℝ)
  set a₃ : ℝ := (subsetCount (A₃ \ {y₂}) n : ℝ); set b₁ : ℝ := (n y₁ : ℝ); set b₂ : ℝ := (n y₂ : ℝ)
  set c₂ := piTwoSplitC2 a₁ a₂ a₃ b₁ b₂; set c₁ := piTwoSplitC1 a₁ a₂ a₃ b₁ b₂
  have hc₁_K : c₁ = (a₂ / subsetProb (A₂ \ {y₁, y₂}) p) /
      (a₁ / subsetProb (A₁ \ {y₁}) p + a₂ / subsetProb (A₂ \ {y₁, y₂}) p) := by
    rw [hK₁, hK₂, eq_div_iff (by nlinarith [hc₁.1, hc₁.2, hc₂.1])]
    linear_combination piTwoSplitC1_mul_eq ha₁ ha₂ ha₃ hb₁ hb₂
  have hc₂_K : c₂ = (a₂ / subsetProb (A₂ \ {y₁, y₂}) p) /
      (a₃ / subsetProb (A₃ \ {y₂}) p + a₂ / subsetProb (A₂ \ {y₁, y₂}) p) := by
    rw [hK₃, hK₂, eq_div_iff (by nlinarith [hc₁.1, hc₂.1, hc₂.2])]
    have hdual := piTwoSplitC2_eq_dual ha₁ ha₂ ha₃ hb₁ hb₂; dsimp only at hdual
    linear_combination (eq_div_iff (by nlinarith [hc₁.1])).mp hdual
  have hpos : ∀ {x}, x ∈ V(piTwoHypergraph A₁ A₂ A₃) → 0 < p x ∧ (0 : ℝ) < n x := fun hx ↦
    ⟨hEq hx ▸ piTwoMLEProb_pos hfin h12 h23 h13 hB hn _ hx, by exact_mod_cast hn _ hx⟩
  have hrat_eq : ∀ {x y : α}, x ∈ V(piTwoHypergraph A₁ A₂ A₃) → y ∈ V(piTwoHypergraph A₁ A₂ A₃) →
      ∀ {K₁ K₂ : ℝ}, K₁ = (n x : ℝ) / p x → K₂ = (n y : ℝ) / p y →
      K₂ / (K₁ + K₂) = ((n y : ℝ) * p x) / ((n x : ℝ) * p y + (n y : ℝ) * p x) := by
    intro x y hx hy K₁ K₂ h1 h2; obtain ⟨hpx, hnx⟩ := hpos hx; obtain ⟨hpy, hny⟩ := hpos hy
    rw [h1, h2]; have hden : (n x : ℝ) * p y + (n y : ℝ) * p x ≠ 0 := by positivity
    field_simp [hpx.ne', hpy.ne', hden]
  exact ⟨hc₁_K, hc₁_K.trans (hrat_eq (mem_piTwo_V_of_mem_A₁ hx₁.1) (mem_piTwo_V_of_mem_A₂ hx₂.1)
      (hrat.1 x₁ hx₁).1.symm (hrat.2.1 x₂ hx₂).1.symm),
    hc₂_K, hc₂_K.trans (hrat_eq (mem_piTwo_V_of_mem_A₃ hx₃.1) (mem_piTwo_V_of_mem_A₂ hx₂.1)
      (hrat.2.2 x₃ hx₃).1.symm (hrat.2.1 x₂ hx₂).1.symm)⟩

end PiTwoMLEProofs

end QuadraticEliminationAndPiTwoMLE

end Papers.arxiv_2401_11253
