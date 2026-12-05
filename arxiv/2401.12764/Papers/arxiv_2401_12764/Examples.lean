module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh T. Doan, "Fast Nonlinear
   Two-Time-Scale Stochastic Approximation: Achieving $O(1/k)$ Finite-Sample Complexity",
   arXiv:2401.12764, https://arxiv.org/abs/2401.12764. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12764.ConvergenceRates
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.ConditionalExpectation

/-!
# Linear Schur-Complement Remark and Nonlinear 2D Stochastic Instantiation

This module formalizes the mathematical claims of Remark 2 (`remark:assumption`,
`AccTSA.tex:60-112`) and provides a genuine non-degenerate two-dimensional nonlinear stochastic
instantiation verifying joint intended-domain satisfiability of all hypotheses of Theorem 1
(`thm:rate`) and Lemma 6 (`lem:rate:Ineq`) for Thinh T. Doan's `arXiv:2401.12764` (2024).

All results are proved under standard Lean axioms.

## Main declarations

- `norm_H_le_linear_growth`, `norm_H_le_L_one_add`: linear growth consequence of global
  Lipschitz continuity.
- `linear_coupled_root_schur`: unique root and zero-section `H` via the Schur complement
  `Δ = A₂₂ - A₂₁ ∘ A₁₁⁻¹ ∘ A₁₂` for linear coupled operators.
- `exists_coupled_stronglyMonotone_not_jointly_monotone`: explicit proof that coupled strong
  monotonicity (`IsCoupledStronglyMonotone`) does not imply monotonicity (nor strong
  monotonicity) of the stacked operator `W(x, y) = (F(x, y), G(x, y))`.
- `nonlinearH`, `nonlinearF`, `nonlinearG`: genuine nonlinear coupled operators on
  `EuclideanSpace ℝ (Fin 2)` with `L = 1`, `μF = 1`, `μG = 1/2`.
- `nonlinear_iid_stochastic_instantiation`: joint satisfiability and concrete instantiation of
  Theorem 1, Lemma 6, and `tendsto_expected_mse_zero` on `EuclideanSpace ℝ (Fin 2)` with
  infinite-horizon i.i.d. nonzero Rademacher noise (`Γ₁₁ = Γ₂₂ = 1`) and nonzero initialization.

## Source correspondence

- `remark:assumption` (`AccTSA.tex:60-112`): `norm_H_le_linear_growth`,
  `linear_coupled_root_schur`, `exists_coupled_stronglyMonotone_not_jointly_monotone`.
- Joint intended-domain non-vacuity for `assump:smooth`, `assump:sm`, `assump:noise`, `thm:rate`,
  `lem:rate:Ineq`: `nonlinear_iid_stochastic_instantiation`.

## Formalization Notes

See `Papers/arxiv_2401_12764/Errata.lean` and `README.md#formalization-notes` for a note on
the specific `2 × 2` matrix `A₁₁` in Remark 2 (`AccTSA.tex:87-90`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace MeasureTheory

namespace Papers.arxiv_2401_12764

section RemarkLinearGrowth

variable {E : Type*} [NormedAddCommGroup E]

/-- Global `L`-Lipschitz continuity of `H` implies linear growth
`‖H y‖ ≤ max ‖H 0‖ L * (1 + ‖y‖)`. -/
theorem norm_H_le_linear_growth {F G : E → E → E} {H : E → E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (y : E) :
    ‖H y‖ ≤ max ‖H 0‖ L * (1 + ‖y‖) := by
  have h1 : ‖H y - H 0‖ ≤ L * ‖y‖ := by simpa only [sub_zero] using hlip.H_lip y 0
  have h2 : ‖H y‖ ≤ ‖H y - H 0‖ + ‖H 0‖ := by
    simpa only [sub_add_cancel] using norm_add_le (H y - H 0) (H 0)
  have hm1 : ‖H 0‖ ≤ max ‖H 0‖ L := le_max_left _ _
  have hm2 : L ≤ max ‖H 0‖ L := le_max_right _ _
  nlinarith [norm_nonneg y]

/-- When additionally `‖H 0‖ ≤ L`, global `L`-Lipschitz continuity gives `‖H y‖ ≤ L * (1 + ‖y‖)`.
-/
theorem norm_H_le_L_one_add {F G : E → E → E} {H : E → E} {L : ℝ}
    (hlip : IsCoupledLipschitz F G H L) (hH0 : ‖H 0‖ ≤ L) (y : E) :
    ‖H y‖ ≤ L * (1 + ‖y‖) := by
  have h := norm_H_le_linear_growth hlip y
  rwa [max_eq_right hH0] at h

end RemarkLinearGrowth

section RemarkSchur

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Linear coupled operator Schur-complement characterization: for linear operators
`F(x, y) = A₁₁ x + A₁₂ y - b₁` and `G(x, y) = A₂₁ x + A₂₂ y - b₂`, if `A₁₁` is invertible with
inverse `A₁₁Inv` and the Schur complement `Δ = A₂₂ - A₂₁ ∘ A₁₁Inv ∘ A₁₂` is invertible with
inverse `ΔInv`, then `H(y) = A₁₁Inv (b₁ - A₁₂ y)` satisfies `F(H(y), y) = 0`, and
`(xStar, yStar) = (H yStar, ΔInv (b₂ - A₂₁ (A₁₁Inv b₁)))` is the unique coupled root. -/
theorem linear_coupled_root_schur
    (A₁₁ A₁₂ A₂₁ A₂₂ A₁₁Inv ΔInv : E →ₗ[ℝ] E) (b₁ b₂ : E)
    (hA₁₁_left : ∀ x, A₁₁Inv (A₁₁ x) = x) (hA₁₁_right : ∀ x, A₁₁ (A₁₁Inv x) = x)
    (hΔ_left : ∀ y, ΔInv (A₂₂ y - A₂₁ (A₁₁Inv (A₁₂ y))) = y)
    (hΔ_right : ∀ y, A₂₂ (ΔInv y) - A₂₁ (A₁₁Inv (A₁₂ (ΔInv y))) = y) :
    let F : E → E → E := fun x y ↦ A₁₁ x + A₁₂ y - b₁
    let G : E → E → E := fun x y ↦ A₂₁ x + A₂₂ y - b₂
    let H : E → E := fun y ↦ A₁₁Inv (b₁ - A₁₂ y)
    let yStar : E := ΔInv (b₂ - A₂₁ (A₁₁Inv b₁))
    let xStar : E := H yStar
    (∀ y, F (H y) y = 0) ∧
    IsCoupledRoot F G xStar yStar ∧
    ∀ x y, IsCoupledRoot F G x y → x = xStar ∧ y = yStar := by
  intro F G H yStar xStar
  have hFH : ∀ y, F (H y) y = 0 := fun y ↦ by
    change A₁₁ (A₁₁Inv (b₁ - A₁₂ y)) + A₁₂ y - b₁ = 0
    rw [hA₁₁_right]
    abel
  have hGH : ∀ y, G (H y) y = (A₂₂ y - A₂₁ (A₁₁Inv (A₁₂ y))) - (b₂ - A₂₁ (A₁₁Inv b₁)) := fun y ↦ by
    change A₂₁ (A₁₁Inv (b₁ - A₁₂ y)) + A₂₂ y - b₂ = _
    rw [map_sub, map_sub]
    abel
  have hroot : IsCoupledRoot F G xStar yStar := by
    rw [isCoupledRoot_iff]
    refine ⟨hFH yStar, ?_⟩
    rw [hGH yStar, show A₂₂ yStar - A₂₁ (A₁₁Inv (A₁₂ yStar)) = b₂ - A₂₁ (A₁₁Inv b₁) from
      hΔ_right (b₂ - A₂₁ (A₁₁Inv b₁)), sub_self]
  refine ⟨hFH, hroot, fun x y hxy ↦ ?_⟩
  rw [isCoupledRoot_iff] at hxy
  have hxH : x = H y := by
    have h1 : A₁₁ x = b₁ - A₁₂ y := by
      have hF0 : A₁₁ x + A₁₂ y - b₁ = 0 := hxy.1
      rw [sub_eq_zero] at hF0
      exact eq_sub_of_add_eq hF0
    calc
      x = A₁₁Inv (A₁₁ x) := (hA₁₁_left x).symm
      _ = A₁₁Inv (b₁ - A₁₂ y) := by rw [h1]
  have hy_eq : y = yStar := by
    have hG0 : G (H y) y = 0 := by rw [← hxH]; exact hxy.2
    rw [hGH y, sub_eq_zero] at hG0
    calc
      y = ΔInv (A₂₂ y - A₂₁ (A₁₁Inv (A₁₂ y))) := (hΔ_left y).symm
      _ = ΔInv (b₂ - A₂₁ (A₁₁Inv b₁)) := by rw [hG0]
  exact ⟨by rw [hxH, hy_eq], hy_eq⟩

end RemarkSchur

section RemarkNotJointlyMonotone

/-- Coupled Lipschitz continuity and strong monotonicity (`IsCoupledLipschitz` and
`IsCoupledStronglyMonotone`) do not imply monotonicity (and hence do not imply strong monotonicity
for any `μ > 0`) of the stacked operator `W(x, y) = (F(x, y), G(x, y))` on `WithLp 2 (E × E)`.
Witnessed on `EuclideanSpace ℝ (Fin 1)` by `F(x, y) = x + 4 • y`, `G(x, y) = y`,
`H(y) = -4 • y`. -/
theorem exists_coupled_stronglyMonotone_not_jointly_monotone :
    ∃ (F G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (H : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      IsCoupledRoot F G 0 0 ∧
      IsCoupledLipschitz F G H 4 ∧
      IsCoupledStronglyMonotone F G H 0 1 1 ∧
      let W : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
          WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
        fun z ↦ WithLp.toLp 2 (F (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          G (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      ∃ z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        ⟪z - 0, W z - W 0⟫_ℝ < 0 := by
  let E := EuclideanSpace ℝ (Fin 1)
  let F : E → E → E := fun x y ↦ x + (4 : ℝ) • y
  let G : E → E → E := fun _ y ↦ y
  let H : E → E := fun y ↦ -(4 : ℝ) • y
  refine ⟨F, G, H, ?_, ?_, ?_, ?_⟩
  · rw [isCoupledRoot_iff]
    exact ⟨by simp [F], by simp [G]⟩
  · rw [isCoupledLipschitz_iff]
    refine ⟨by norm_num, fun y ↦ ?_, fun y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_,
      fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · simp only [F, H, neg_smul, neg_add_cancel]
    · have hsub : H y₁ - H y₂ = -((4 : ℝ) • (y₁ - y₂)) := by
        simp only [H, neg_smul, smul_sub]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    · have hsub : F x₁ y₁ - F x₂ y₂ = (x₁ - x₂) + (4 : ℝ) • (y₁ - y₂) := by
        simp only [F, smul_sub]; abel
      rw [hsub]
      have htri := norm_add_le (x₁ - x₂) ((4 : ℝ) • (y₁ - y₂))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at htri
      nlinarith [norm_nonneg (x₁ - x₂)]
    · simp only [G]
      nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  · rw [isCoupledStronglyMonotone_iff]
    refine ⟨by norm_num, le_refl _, fun x z y ↦ ?_, fun y ↦ ?_⟩
    · have hsub : F x y - F z y = x - z := by simp only [F]; abel
      rw [hsub, real_inner_self_eq_norm_sq, one_mul]
    · simp only [G, sub_zero, real_inner_self_eq_norm_sq, one_mul, le_refl]
  · let e₀ : E := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let z : WithLp 2 (E × E) := WithLp.toLp 2 (e₀, -e₀)
    refine ⟨z, ?_⟩
    have he0_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, EuclideanSpace.single]
    have hinner : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, he0_sq]
    have hW0 : (WithLp.toLp 2 (F (WithLp.ofLp (0 : WithLp 2 (E × E))).1
        (WithLp.ofLp (0 : WithLp 2 (E × E))).2,
        G (WithLp.ofLp (0 : WithLp 2 (E × E))).1
        (WithLp.ofLp (0 : WithLp 2 (E × E))).2)) = (0 : WithLp 2 (E × E)) := by
      apply WithLp.ofLp_injective 2
      ext i <;> simp [F, G]
    dsimp only
    rw [sub_zero, hW0, sub_zero, WithLp.prod_inner_apply]
    simp only [z, F, G, smul_neg, inner_add_right,
      inner_neg_left, inner_neg_right, inner_smul_right, hinner]
    norm_num

end RemarkNotJointlyMonotone

section NonlinearStochasticInstantiation

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev ΩSeq := ℕ → Bool × Bool

/-- Genuine nonlinear zero-section operator `H(y) = (½ sin y₀, ½ sin y₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonlinearH (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦ (1 / 2 : ℝ) * Real.sin (y.ofLp i)

theorem nonlinearH_def :
    nonlinearH = fun y : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 fun i : Fin 2 ↦ (1 / 2 : ℝ) * Real.sin (y.ofLp i) := by rfl

@[simp, grind =] theorem nonlinearH_apply (y : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (nonlinearH y).ofLp i = (1 / 2 : ℝ) * Real.sin (y.ofLp i) := by rfl

/-- Genuine nonlinear fast operator `F(x, y) = x - H(y)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonlinearF (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  x - nonlinearH y

theorem nonlinearF_def :
    nonlinearF = fun x y : EuclideanSpace ℝ (Fin 2) ↦ x - nonlinearH y := by rfl

@[simp, grind =] theorem nonlinearF_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    nonlinearF x y = x - nonlinearH y := by rfl

/-- Genuine nonlinear coupled slow operator `G(x, y) = ½ y + ½ (x - H(y))` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def nonlinearG (x y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x - nonlinearH y)

theorem nonlinearG_def :
    nonlinearG = fun x y : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x - nonlinearH y) := by rfl

@[simp, grind =] theorem nonlinearG_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    nonlinearG x y = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (x - nonlinearH y) := by rfl

/-- `nonlinearH` is genuinely nonlinear: `H(2 • ((π / 2) • e₀)) ≠ 2 • H((π / 2) • e₀)`. -/
theorem nonlinearH_not_linear :
    let v : EuclideanSpace ℝ (Fin 2) := (Real.pi / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    nonlinearH ((2 : ℝ) • v) ≠ (2 : ℝ) • nonlinearH v := by
  intro v heq
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp 0) heq
  have hv0 : v.ofLp 0 = Real.pi / 2 := by
    simp [v, EuclideanSpace.single]
  have h2v0 : ((2 : ℝ) • v).ofLp 0 = Real.pi := by
    change 2 * v.ofLp 0 = Real.pi
    rw [hv0]; ring
  have hrhs : ((2 : ℝ) • nonlinearH v).ofLp 0 = 2 * (nonlinearH v).ofLp 0 := rfl
  rw [nonlinearH_apply, h2v0, hrhs, nonlinearH_apply, hv0, Real.sin_pi, Real.sin_pi_div_two] at h0
  norm_num at h0

private lemma nonlinearH_lip_half (y₁ y₂ : E2) :
    ‖nonlinearH y₁ - nonlinearH y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
  have hsq : ‖nonlinearH y₁ - nonlinearH y₂‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y₁ - y₂‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, nonlinearH_apply, Real.norm_eq_abs, sq_abs]
    have hsin : |Real.sin (y₁.ofLp i) - Real.sin (y₂.ofLp i)| ≤ |y₁.ofLp i - y₂.ofLp i| := by
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
        Real.lipschitzWith_sin.dist_le_mul (y₁.ofLp i) (y₂.ofLp i)
    have hsqi : (Real.sin (y₁.ofLp i) - Real.sin (y₂.ofLp i)) ^ 2 ≤
        (y₁.ofLp i - y₂.ofLp i) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith
  nlinarith [norm_nonneg (nonlinearH y₁ - nonlinearH y₂), norm_nonneg (y₁ - y₂)]

/-- The 2D nonlinear coupled operators `(nonlinearF, nonlinearG, nonlinearH)` satisfy
`IsCoupledRoot`, `IsCoupledLipschitz` (`L = 1`), and `IsCoupledStronglyMonotone`
(`μF = 1`, `μG = 1/2`) at `(0, 0)`. -/
theorem nonlinear_coupled_assumptions :
    IsCoupledRoot nonlinearF nonlinearG 0 0 ∧
    IsCoupledLipschitz nonlinearF nonlinearG nonlinearH 1 ∧
    IsCoupledStronglyMonotone nonlinearF nonlinearG nonlinearH 0 1 (1 / 2) := by
  have hH0 : nonlinearH 0 = 0 := by
    ext i; simp [nonlinearH_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [isCoupledRoot_iff]
    simp [nonlinearF_apply, nonlinearG_apply, hH0]
  · rw [isCoupledLipschitz_iff]
    refine ⟨zero_lt_one, fun y ↦ by simp [nonlinearF_apply], fun y₁ y₂ ↦ ?_,
      fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    · linarith [nonlinearH_lip_half y₁ y₂, norm_nonneg (y₁ - y₂)]
    · have hsub : nonlinearF x₁ y₁ - nonlinearF x₂ y₂ =
          (x₁ - x₂) - (nonlinearH y₁ - nonlinearH y₂) := by
        simp only [nonlinearF_apply]; abel
      rw [hsub]
      have h1 := norm_sub_le (x₁ - x₂) (nonlinearH y₁ - nonlinearH y₂)
      linarith [nonlinearH_lip_half y₁ y₂, norm_nonneg (y₁ - y₂)]
    · have hsub : nonlinearG x₁ y₁ - nonlinearG x₂ y₂ =
          (1 / 2 : ℝ) • (y₁ - y₂) + (1 / 2 : ℝ) • (x₁ - x₂) -
            (1 / 2 : ℝ) • (nonlinearH y₁ - nonlinearH y₂) := by
        simp only [nonlinearG_apply, smul_sub]; abel
      rw [hsub]
      have h1 := norm_sub_le ((1 / 2 : ℝ) • (y₁ - y₂) + (1 / 2 : ℝ) • (x₁ - x₂))
        ((1 / 2 : ℝ) • (nonlinearH y₁ - nonlinearH y₂))
      have h2 := norm_add_le ((1 / 2 : ℝ) • (y₁ - y₂)) ((1 / 2 : ℝ) • (x₁ - x₂))
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      simp only [norm_smul, Real.norm_eq_abs, hhalf] at h1 h2
      linarith [nonlinearH_lip_half y₁ y₂, norm_nonneg (x₁ - x₂), norm_nonneg (y₁ - y₂)]
  · rw [isCoupledStronglyMonotone_iff]
    refine ⟨by norm_num, by norm_num, fun x z y ↦ ?_, fun y ↦ ?_⟩
    · have hsub : nonlinearF x y - nonlinearF z y = x - z := by
        simp only [nonlinearF_apply]; abel
      rw [hsub, real_inner_self_eq_norm_sq, one_mul]
    · simp only [nonlinearG_apply, sub_self, smul_zero, add_zero, sub_zero, inner_smul_right,
        real_inner_self_eq_norm_sq, le_refl]

private noncomputable def coinPair : Measure (Bool × Bool) :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac (true, true) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (true, false) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (false, true) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (false, false)

private lemma coinPair_isProbabilityMeasure : IsProbabilityMeasure coinPair := by
  constructor
  simp only [coinPair, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [show (1 / 4 : ℝ≥0∞) + 1 / 4 + 1 / 4 + 1 / 4 = (1 / 4 : ℝ≥0∞) * 4 by ring,
    ENNReal.div_mul_cancel (by norm_num) (by simp)]

private lemma integral_coinPair {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : Bool × Bool → F) :
    ∫ p, g p ∂coinPair =
      (1 / 4 : ℝ) • g (true, true) + (1 / 4 : ℝ) • g (true, false) +
      (1 / 4 : ℝ) • g (false, true) + (1 / 4 : ℝ) • g (false, false) := by
  have hint (a : Bool × Bool) : Integrable g ((1 / 4 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (eNorm_lt_top)).smul_measure (by simp)
  have hterm (a : Bool × Bool) :
      ∫ p, g p ∂((1 / 4 : ℝ≥0∞) • Measure.dirac a) = (1 / 4 : ℝ) • g a := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat]
  simp only [coinPair]
  rw [integral_add_measure (((hint _).add_measure (hint _)).add_measure (hint _)) (hint _),
    integral_add_measure ((hint _).add_measure (hint _)) (hint _),
    integral_add_measure (hint _) (hint _), hterm, hterm, hterm, hterm]

private noncomputable def iidMeasure : Measure ΩSeq :=
  have : IsProbabilityMeasure coinPair := coinPair_isProbabilityMeasure
  Measure.infinitePi (fun _ : ℕ ↦ coinPair)

private lemma iidMeasure_isProbabilityMeasure : IsProbabilityMeasure iidMeasure := by
  have : IsProbabilityMeasure coinPair := coinPair_isProbabilityMeasure
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ coinPair))
  infer_instance

private def naturalFiltration : Filtration ℕ (inferInstance : MeasurableSpace ΩSeq) where
  seq n := ⨆ i ∈ Set.Iio n, MeasurableSpace.comap (fun ω : ΩSeq ↦ ω i) inferInstance
  mono' _ _ hmn := biSup_mono fun _ hi ↦ lt_of_lt_of_le hi hmn
  le' _ := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le

private noncomputable def rademacherXi (k : ℕ) (ω : ΩSeq) : E2 :=
  (if (ω k).1 then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

private noncomputable def rademacherPsi (k : ℕ) (ω : ΩSeq) : E2 :=
  (if (ω k).2 then (1 : ℝ) else -1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma rademacherXi_norm_sq (k : ℕ) (ω : ΩSeq) : ‖rademacherXi k ω‖ ^ 2 = 1 := by
  have he : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
  rw [rademacherXi, norm_smul, mul_pow, he, mul_one, Real.norm_eq_abs, sq_abs]
  cases (ω k).1 <;> norm_num

private lemma rademacherPsi_norm_sq (k : ℕ) (ω : ΩSeq) : ‖rademacherPsi k ω‖ ^ 2 = 1 := by
  have he : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
  rw [rademacherPsi, norm_smul, mul_pow, he, mul_one, Real.norm_eq_abs, sq_abs]
  cases (ω k).2 <;> norm_num

private lemma indep_coord_naturalFiltration (k : ℕ) :
    Indep (MeasurableSpace.comap (fun ω : ΩSeq ↦ ω k) inferInstance)
      (naturalFiltration k) iidMeasure := by
  have : IsProbabilityMeasure coinPair := coinPair_isProbabilityMeasure
  have hi : iIndepFun (fun (i : ℕ) (ω : ΩSeq) ↦ ω i) iidMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ coinPair)
      (X := fun _ (x : Bool × Bool) ↦ x) (fun _ ↦ measurable_id)
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (m := fun i : ℕ ↦ MeasurableSpace.comap (fun ω : ΩSeq ↦ ω i) inferInstance)
    (fun i ↦ (measurable_pi_apply i).comap_le) hi
    (S := {k}) (T := Set.Iio k) (by simp)
  change Indep _ (⨆ i ∈ Set.Iio k, MeasurableSpace.comap (fun ω : ΩSeq ↦ ω i) inferInstance) _
  simpa only [iSup_singleton] using hind

private lemma stronglyMeasurable_boolProd (g : Bool × Bool → E2) : StronglyMeasurable g := by
  have heq : g = fun p ↦ if p.1 then (if p.2 then g (true, true) else g (true, false))
      else (if p.2 then g (false, true) else g (false, false)) := by
    funext ⟨a, b⟩; cases a <;> cases b <;> rfl
  rw [heq]
  exact StronglyMeasurable.ite (MeasurableSet.of_discrete)
    (StronglyMeasurable.ite (MeasurableSet.of_discrete)
      stronglyMeasurable_const stronglyMeasurable_const)
    (StronglyMeasurable.ite (MeasurableSet.of_discrete)
      stronglyMeasurable_const stronglyMeasurable_const)

private lemma stronglyMeasurable_rademacherXi_comap (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ΩSeq ↦ ω k) inferInstance]
      (rademacherXi k) :=
  (stronglyMeasurable_boolProd fun p : Bool × Bool ↦
    (if p.1 then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).comp_measurable
    (Measurable.of_comap_le le_rfl)

private lemma stronglyMeasurable_rademacherPsi_comap (k : ℕ) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω : ΩSeq ↦ ω k) inferInstance]
      (rademacherPsi k) :=
  (stronglyMeasurable_boolProd fun p : Bool × Bool ↦
    (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).comp_measurable
    (Measurable.of_comap_le le_rfl)

private lemma rademacherXi_properties :
    IsMartingaleDifference rademacherXi naturalFiltration iidMeasure ∧
    (∀ k, MemLp (rademacherXi k) 2 iidMeasure) ∧
    (∀ k, iidMeasure[fun ω ↦ ‖rademacherXi k ω‖ ^ 2 | naturalFiltration k] =ᵐ[iidMeasure]
      fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure coinPair := coinPair_isProbabilityMeasure
  have : IsProbabilityMeasure iidMeasure := iidMeasure_isProbabilityMeasure
  have hmeas_succ : ∀ k, StronglyMeasurable[naturalFiltration (k + 1)] (rademacherXi k) := by
    intro k
    refine (stronglyMeasurable_rademacherXi_comap k).mono ?_
    exact le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl
  have hL2 : ∀ k, MemLp (rademacherXi k) 2 iidMeasure := by
    intro k
    refine MemLp.of_bound ((hmeas_succ k).mono (naturalFiltration.le (k + 1))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsq := rademacherXi_norm_sq k ω
    nlinarith [norm_nonneg (rademacherXi k ω)]
  have hint_zero : ∀ k, ∫ ω, rademacherXi k ω ∂iidMeasure = 0 := by
    intro k
    let g : Bool × Bool → E2 := fun p ↦
      (if p.1 then (1 : ℝ) else -1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hmap : iidMeasure.map (fun ω : ΩSeq ↦ ω k) = coinPair :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ coinPair) k
    have hchg : ∫ ω, g (ω k) ∂iidMeasure = ∫ p, g p ∂(iidMeasure.map (fun ω : ΩSeq ↦ ω k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (stronglyMeasurable_boolProd g).aestronglyMeasurable).symm
    change ∫ ω, g (ω k) ∂iidMeasure = 0
    rw [hchg, hmap, integral_coinPair]
    simp only [g, ite_true, Bool.false_eq_true, ite_false]
    module
  have hcond : ∀ k, iidMeasure[rademacherXi k | naturalFiltration k] =ᵐ[iidMeasure] 0 := by
    intro k
    have h := condExp_indep_eq ((measurable_pi_apply k).comap_le) (naturalFiltration.le k)
      (stronglyMeasurable_rademacherXi_comap k) (indep_coord_naturalFiltration k)
    filter_upwards [h] with ω hω
    rw [hω, hint_zero k]; rfl
  have hcvar : ∀ k, iidMeasure[fun ω ↦ ‖rademacherXi k ω‖ ^ 2 | naturalFiltration k] =ᵐ[iidMeasure]
      fun _ ↦ (1 : ℝ) := by
    intro k
    have heq : (fun ω ↦ ‖rademacherXi k ω‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext (rademacherXi_norm_sq k)
    rw [heq, condExp_const (naturalFiltration.le k)]
  exact ⟨isMartingaleDifference_iff.mpr ⟨hmeas_succ, fun k ↦ (hL2 k).integrable one_le_two, hcond⟩,
    hL2, hcvar⟩

private lemma rademacherPsi_properties :
    IsMartingaleDifference rademacherPsi naturalFiltration iidMeasure ∧
    (∀ k, MemLp (rademacherPsi k) 2 iidMeasure) ∧
    (∀ k, iidMeasure[fun ω ↦ ‖rademacherPsi k ω‖ ^ 2 | naturalFiltration k] =ᵐ[iidMeasure]
      fun _ ↦ (1 : ℝ)) := by
  have : IsProbabilityMeasure coinPair := coinPair_isProbabilityMeasure
  have : IsProbabilityMeasure iidMeasure := iidMeasure_isProbabilityMeasure
  have hmeas_succ : ∀ k, StronglyMeasurable[naturalFiltration (k + 1)] (rademacherPsi k) := by
    intro k
    refine (stronglyMeasurable_rademacherPsi_comap k).mono ?_
    exact le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl
  have hL2 : ∀ k, MemLp (rademacherPsi k) 2 iidMeasure := by
    intro k
    refine MemLp.of_bound ((hmeas_succ k).mono (naturalFiltration.le (k + 1))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hsq := rademacherPsi_norm_sq k ω
    nlinarith [norm_nonneg (rademacherPsi k ω)]
  have hint_zero : ∀ k, ∫ ω, rademacherPsi k ω ∂iidMeasure = 0 := by
    intro k
    let g : Bool × Bool → E2 := fun p ↦
      (if p.2 then (1 : ℝ) else -1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hmap : iidMeasure.map (fun ω : ΩSeq ↦ ω k) = coinPair :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ coinPair) k
    have hchg : ∫ ω, g (ω k) ∂iidMeasure = ∫ p, g p ∂(iidMeasure.map (fun ω : ΩSeq ↦ ω k)) :=
      (integral_map (measurable_pi_apply k).aemeasurable
        (stronglyMeasurable_boolProd g).aestronglyMeasurable).symm
    change ∫ ω, g (ω k) ∂iidMeasure = 0
    rw [hchg, hmap, integral_coinPair]
    simp only [g, ite_true, Bool.false_eq_true, ite_false]
    module
  have hcond : ∀ k, iidMeasure[rademacherPsi k | naturalFiltration k] =ᵐ[iidMeasure] 0 := by
    intro k
    have h := condExp_indep_eq ((measurable_pi_apply k).comap_le) (naturalFiltration.le k)
      (stronglyMeasurable_rademacherPsi_comap k) (indep_coord_naturalFiltration k)
    filter_upwards [h] with ω hω
    rw [hω, hint_zero k]; rfl
  have hcvar : ∀ k, iidMeasure[fun ω ↦ ‖rademacherPsi k ω‖ ^ 2 | naturalFiltration k] =ᵐ[iidMeasure]
      fun _ ↦ (1 : ℝ) := by
    intro k
    have heq : (fun ω ↦ ‖rademacherPsi k ω‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext (rademacherPsi_norm_sq k)
    rw [heq, condExp_const (naturalFiltration.le k)]
  exact ⟨isMartingaleDifference_iff.mpr ⟨hmeas_succ, fun k ↦ (hL2 k).integrable one_le_two, hcond⟩,
    hL2, hcvar⟩

/-- **Joint intended-domain non-vacuity witness**: on the genuine 2D nonlinear coupled system
`(nonlinearF, nonlinearG, nonlinearH)` on `EuclideanSpace ℝ (Fin 2)` with infinite-horizon i.i.d.
nonzero Rademacher noise (`Γ₁₁ = Γ₂₂ = 1`) and nonzero initialization `s₀`, all hypotheses of
`IsCoupledRoot`, `IsCoupledLipschitz`, `IsCoupledStronglyMonotone`, `expected_lyapunov_succ_le`,
`expected_lyapunov_harmonic_rate`, and `tendsto_expected_mse_zero` hold simultaneously and yield
explicit finite-time `O(1/k)` convergence bounds to `(0, 0)`. -/
theorem nonlinear_iid_stochastic_instantiation :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ ‹MeasurableSpace Ω›) (ξ ψ : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (s₀ : Ω → Iterate (EuclideanSpace ℝ (Fin 2))) (Cβ Cα Clam h : ℝ),
      IsCoupledRoot nonlinearF nonlinearG 0 0 ∧
      IsCoupledLipschitz nonlinearF nonlinearG nonlinearH 1 ∧
      IsCoupledStronglyMonotone nonlinearF nonlinearG nonlinearH 0 1 (1 / 2) ∧
      IsMartingaleDifference ξ ℱ μ ∧
      IsMartingaleDifference ψ ℱ μ ∧
      (∀ k, μ[fun ω ↦ ‖ξ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ)) ∧
      (∀ k, μ[fun ω ↦ ‖ψ k ω‖ ^ 2 | ℱ k] =ᵐ[μ] fun _ ↦ (1 : ℝ)) ∧
      (0 < ∫ ω, lyapunov nonlinearF nonlinearG nonlinearH 0 (s₀ ω) ∂μ) ∧
      let S := fun n ω ↦
        fastTSAIter nonlinearF nonlinearG (harmonicStep Clam h) (harmonicStep Clam h)
          (harmonicStep Cα h) (harmonicStep Cβ h) (fun j ↦ ξ j ω) (fun j ↦ ψ j ω) (s₀ ω) n
      (∀ k, ∫ ω, lyapunov nonlinearF nonlinearG nonlinearH 0 (S (k + 1) ω) ∂μ ≤
        h ^ 2 * (∫ ω, lyapunov nonlinearF nonlinearG nonlinearH 0 (S 0 ω) ∂μ) /
          ((k : ℝ) + h + 1) ^ 2 + Clam ^ 2 * (1 + 1) / ((k : ℝ) + h + 1)) ∧
      Tendsto (fun k ↦ ∫ ω, ‖(S k ω).x - 0‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, ‖(S k ω).y - 0‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  have : IsProbabilityMeasure iidMeasure := iidMeasure_isProbabilityMeasure
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let s₀val : Iterate E2 := ⟨e₀, e₁, e₀, e₁⟩
  let s₀ : ΩSeq → Iterate E2 := fun _ ↦ s₀val
  let Cβ : ℝ := 4
  let Cα : ℝ := 4096
  let Clam : ℝ := 6291456
  let h : ℝ := 25165824
  rcases nonlinear_coupled_assumptions with ⟨hroot, hlip, hsm⟩
  rcases rademacherXi_properties with ⟨hξ_md, hξ_L2, hξ_cvar⟩
  rcases rademacherPsi_properties with ⟨hψ_md, hψ_L2, hψ_cvar⟩
  have hCβ : Cβ = 2 / (1 / 2 : ℝ) := by norm_num [Cβ]
  have hCα : Cα = 64 * (1 : ℝ) ^ 2 * (1 + 1) ^ 4 / (1 * (1 / 2) ^ 2) := by norm_num [Cα]
  have hClam : Cα / min (1 / (24 * (1 : ℝ)))
      (min ((1 / 2 : ℝ) / (144 * (1 + 1 / 2)))
        ((1 / 2 : ℝ) / (192 * 1 ^ 4 * (1 + 1) ^ 2))) ≤ Clam := by
    norm_num [Cα, Clam]
  have hh : 4 * Clam ≤ h := by norm_num [Clam, h]
  have hV0_pos : 0 < ∫ ω, lyapunov nonlinearF nonlinearG nonlinearH 0 (s₀ ω) ∂iidMeasure := by
    have hval : 1 ≤ lyapunov nonlinearF nonlinearG nonlinearH 0 s₀val := by
      have hy : ‖s₀val.y - 0‖ ^ 2 = 1 := by
        rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [s₀val, e₁, EuclideanSpace.single]
      linarith [norm_y_sub_star_sq_le_lyapunov nonlinearF nonlinearG nonlinearH 0 s₀val]
    have hint : ∫ _ : ΩSeq, lyapunov nonlinearF nonlinearG nonlinearH 0 s₀val ∂iidMeasure =
        lyapunov nonlinearF nonlinearG nonlinearH 0 s₀val := by
      rw [integral_const, probReal_univ, one_smul]
    change 0 < ∫ _ : ΩSeq, lyapunov nonlinearF nonlinearG nonlinearH 0 s₀val ∂iidMeasure
    linarith
  have hrate := expected_lyapunov_harmonic_rate (μ := iidMeasure) (ℱ := naturalFiltration)
    (s₀ := s₀) hroot hlip hsm
    stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const stronglyMeasurable_const
    (memLp_const _) (memLp_const _) (memLp_const _) (memLp_const _)
    hξ_md hψ_md hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh
  have htend := tendsto_expected_mse_zero (μ := iidMeasure) (ℱ := naturalFiltration)
    (s₀ := s₀) hroot hlip hsm
    stronglyMeasurable_const stronglyMeasurable_const
    stronglyMeasurable_const stronglyMeasurable_const
    (memLp_const _) (memLp_const _) (memLp_const _) (memLp_const _)
    hξ_md hψ_md hξ_L2 hψ_L2 hξ_cvar hψ_cvar hCβ hCα hClam hh
  exact ⟨ΩSeq, inferInstance, iidMeasure, iidMeasure_isProbabilityMeasure, naturalFiltration,
    rademacherXi, rademacherPsi, s₀, Cβ, Cα, Clam, h,
    hroot, hlip, hsm, hξ_md, hψ_md, hξ_cvar, hψ_cvar, hV0_pos,
    hrate, htend.2.1, htend.2.2⟩

end NonlinearStochasticInstantiation

end Papers.arxiv_2401_12764
