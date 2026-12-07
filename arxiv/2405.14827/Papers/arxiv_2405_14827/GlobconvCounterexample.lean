module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14827.HyperreducedTrustRegion

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Algorithm 3 Counterexample Construction for Pointwise `(AR)` (`thm:globconv`)

Constructs the explicit 2D rotating-basis `ParametricHDM` model `ce5P`, Gram–Schmidt reduced
basis sequence `ce5Phi`, EQP tolerances `ce5Deltas` (with constant `δdv = δlq = δrs = 1`),
admissible weight set `ce5Rcal ⊇ ⋃ k, C_{Φ_k, Ξ_k, δ_k}`, LP-optimal EQP weights `ce5Rho`, and
accepted-step generalized Cauchy Algorithm 3 trajectory `(ce5Mu, ce5CheckMu, ce5Delta, ce5RhoRatio)`
used by `Papers.arxiv_2405_14827.counterexample_thm_globconv_pointwise_AR` in
`ErrataCounterexamples.lean`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Filter Finset Set
open ContinuousLinearMap (fst snd)
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### Private Euclidean and calculus helpers -/

private lemma ce5_fin1_ext {x y : E(1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

private lemma ce5_inner_fin1 (x y : E(1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [mul_comm]

private lemma ce5_norm_fin1 (x : E(1)) : ‖x‖ = |x 0| := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one,
    Real.sqrt_sq_eq_abs]

private lemma ce5_inner_fin2 (x y : E(2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma ce5_norm_fin2 (x : E(2)) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma ce5_matToCLM_one (d : ℕ) :
    matToCLM (1 : Matrix (Fin d) (Fin d) ℝ) = ContinuousLinearMap.id ℝ E(d) := by
  ext x i; simp [matToCLM_apply, Matrix.one_apply]

private lemma ce5_isInvertible_smul_id (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (g := c⁻¹ • ContinuousLinearMap.id ℝ E(d)) (by ext x i; simp [hc]) (by ext x i; simp [hc])

private lemma ce5_inverse_smul_id (d : ℕ) {c : ℝ} (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).inverse = c⁻¹ • ContinuousLinearMap.id ℝ E(d) :=
  ContinuousLinearMap.inverse_eq (by ext x i; simp [hc]) (by ext x i; simp [hc])

private lemma ce5_norm_smul_id_le (d : ℕ) (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ E(d)‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le

private lemma ce5_D_inv_smul_id (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (c • ContinuousLinearMap.id ℝ E(d)).IsInvertible ∧
      ‖(c • ContinuousLinearMap.id ℝ E(d)).inverse‖ ≤ |c⁻¹| :=
  ⟨ce5_isInvertible_smul_id d hc,
    by rw [ce5_inverse_smul_id d hc]; exact ce5_norm_smul_id_le d c⁻¹⟩

private def ce5CoordCLM {d : ℕ} (i : Fin d) : E(d) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin d) ℝ).toLinearMap.toContinuousLinearMap

private lemma ce5_coordCLM_apply {d : ℕ} (i : Fin d) (x : E(d)) : ce5CoordCLM i x = x i := rfl

private lemma ce5_norm_coordCLM_le {d : ℕ} (i : Fin d) : ‖ce5CoordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [ce5_coordCLM_apply, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le x i

private lemma ce5_hasDerivAt_const_mul_fn {f : ℝ → ℝ} {d x : ℝ} (c : ℝ)
    (hf : HasDerivAt f d x) : HasDerivAt (fun t ↦ c * f t) (c * d) x := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf ⊢
  refine (hf.const_mul c).congr_fderiv ?_; ext; simp [mul_comm]

private lemma ce5_gradient_fin1_of_hasDerivAt {f : E(1) → ℝ} {g : ℝ → ℝ} {x : E(1)} {d : ℝ}
    (hfg : ∀ ν, f ν = g (ν 0)) (hd : HasDerivAt g d (x 0)) :
    gradient f x = WithLp.toLp 2 (fun _ ↦ d) := by
  have hg : HasGradientAt f (WithLp.toLp 2 (fun _ ↦ d)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, show f = g ∘ ce5CoordCLM 0 from funext hfg]
    refine (hd.hasFDerivAt.comp x (ce5CoordCLM 0).hasFDerivAt).congr_fderiv ?_
    ext v; simp [ce5_coordCLM_apply, ce5_inner_fin1, mul_comm]
  exact hg.gradient

private lemma ce5_fderiv_clm_add_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (b : F) (x : E) :
    fderiv ℝ (fun v ↦ A v + b) x = A := (A.hasFDerivAt.add_const b).fderiv

private lemma ce5_fderiv_const_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : E) :
    fderiv ℝ (fun _ : E ↦ c) x = 0 := (hasFDerivAt_const c x).fderiv

private lemma ce5_lipschitzOnWith_const_zero {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] (c : F) (S : Set E) : LipschitzOnWith 0 (fun _ : E ↦ c) S :=
  fun _ _ _ _ ↦ by simp

private lemma ce5_lin_coreProps {d : ℕ} {S : Set E(d)} {D : Set E(1)}
    (R : E(d) → E(1) → E(d)) (C : E(d) → E(1) → E(1))
    (A : E(d) →L[ℝ] E(d)) (b : E(d))
    (hr : ∀ x μ, R x μ = A x + b) (hc : ∀ x μ, C x μ = (0 : E(d) →L[ℝ] E(1)) x) :
    ContDiffOn ℝ 1 (fun p : E(d) × E(1) ↦ R p.1 p.2) (S ×ˢ D) ∧
    ContDiffOn ℝ 1 (fun p : E(d) × E(1) ↦ C p.1 p.2) (S ×ˢ D) ∧
    (∃ ζ₁ ζ₂ ζ₃ : ℝ, 0 ≤ ζ₁ ∧ 0 ≤ ζ₂ ∧ 0 ≤ ζ₃ ∧ ∀ x ∈ S, ∀ μ ∈ D,
      ‖C x μ‖ ≤ ζ₁ ∧ ‖fderiv ℝ (fun v ↦ C v μ) x‖ ≤ ζ₂ ∧
        ‖fderiv ℝ (fun ν ↦ C x ν) μ‖ ≤ ζ₃) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun v ↦ R v μ) x) S) ∧
    (∃ K : NNReal, ∀ μ ∈ D, LipschitzOnWith K (fun x ↦ fderiv ℝ (fun ν ↦ R x ν) μ) S) := by
  refine ⟨?_, ?_, ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun x _ μ _ ↦ ?_⟩, ?_, ?_⟩
  · rw [show (fun p : E(d) × E(1) ↦ R p.1 p.2) = fun p ↦ A (fst ℝ E(d) E(1) p) + b from
      funext fun p ↦ hr p.1 p.2]
    exact (A.comp (fst ℝ E(d) E(1))).contDiff.contDiffOn.add contDiffOn_const
  · rw [show (fun p : E(d) × E(1) ↦ C p.1 p.2) = fun _ ↦ 0 from funext fun p ↦ by simp [hc]]
    exact contDiffOn_const
  · simp_rw [hc, zero_apply, norm_zero, ce5_fderiv_const_zero, norm_zero]
    exact ⟨le_rfl, le_rfl, le_rfl⟩
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp_rw [show ∀ x, fderiv ℝ (fun v ↦ R v μ) x = A from fun x ↦ by
      rw [show (fun v ↦ R v μ) = fun v ↦ A v + b from funext fun v ↦ hr v μ,
        ce5_fderiv_clm_add_const]]
    exact ce5_lipschitzOnWith_const_zero A _
  · refine ⟨0, fun μ _ ↦ ?_⟩
    simp_rw [show ∀ x, fderiv ℝ (fun ν ↦ R x ν) μ = 0 from fun x ↦ by
      rw [show (fun ν ↦ R x ν) = fun _ ↦ A x + b from funext fun ν ↦ hr x ν,
        ce5_fderiv_const_zero]]
    exact ce5_lipschitzOnWith_const_zero 0 _

private lemma ce5_bilin_props {d : ℕ} (S : Set E(d)) (w₁ w₂ : E(d)) (γ : ℝ) :
    ContDiffOn ℝ 1 (fun p : E(d) × E(1) ↦ ⟪w₁, p.1⟫_ℝ * p.2 0 + ⟪w₂, p.1⟫_ℝ + γ * p.2 0)
      (S ×ˢ Metric.ball 0 2) ∧
    (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
      LipschitzOnWith K (fun x ↦ ⟪w₁, x⟫_ℝ * μ 0 + ⟪w₂, x⟫_ℝ + γ * μ 0) S) ∧
    (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
      LipschitzOnWith K (fun x ↦ fderiv ℝ (fun v ↦ ⟪w₁, v⟫_ℝ * μ 0 + ⟪w₂, v⟫_ℝ + γ * μ 0) x)
        S) ∧
    (∃ K : NNReal, ∀ μ ∈ Metric.ball (0 : E(1)) 2,
      LipschitzOnWith K (fun x ↦ fderiv ℝ (fun ν ↦ ⟪w₁, x⟫_ℝ * ν 0 + ⟪w₂, x⟫_ℝ + γ * ν 0) μ)
        S) := by
  have h1 : ContDiffOn ℝ 1
      (fun p : E(d) × E(1) ↦ ⟪w₁, p.1⟫_ℝ * p.2 0 + ⟪w₂, p.1⟫_ℝ + γ * p.2 0)
      (S ×ˢ Metric.ball 0 2) :=
    (((contDiffOn_const (c := w₁)).inner ℝ (fst ℝ E(d) E(1)).contDiff.contDiffOn).mul
      ((ce5CoordCLM 0).comp (snd ℝ E(d) E(1))).contDiff.contDiffOn).add
      ((contDiffOn_const (c := w₂)).inner ℝ (fst ℝ E(d) E(1)).contDiff.contDiffOn) |>.add
      ((contDiffOn_const (c := γ)).mul
        ((ce5CoordCLM 0).comp (snd ℝ E(d) E(1))).contDiff.contDiffOn)
  refine ⟨h1, ⟨2 * ‖w₁‖₊ + ‖w₂‖₊, fun μ hμ ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun x _ y _ ↦ ?_⟩,
      ⟨0, fun μ _ ↦ ?_⟩, ⟨‖w₁‖₊, fun μ _ ↦ lipschitzOnWith_iff_norm_sub_le.mpr fun x _ y _ ↦ ?_⟩⟩
  · rw [Metric.mem_ball, dist_zero_right, ce5_norm_fin1] at hμ
    rw [Real.norm_eq_abs, show (⟪w₁, x⟫_ℝ * μ 0 + ⟪w₂, x⟫_ℝ + γ * μ 0) -
        (⟪w₁, y⟫_ℝ * μ 0 + ⟪w₂, y⟫_ℝ + γ * μ 0) = ⟪w₁, x - y⟫_ℝ * μ 0 + ⟪w₂, x - y⟫_ℝ by
        rw [inner_sub_right, inner_sub_right]; ring]
    have h_tri : |⟪w₁, x - y⟫_ℝ * μ 0 + ⟪w₂, x - y⟫_ℝ| ≤
        |⟪w₁, x - y⟫_ℝ| * |μ 0| + |⟪w₂, x - y⟫_ℝ| := by
      simpa [abs_mul] using abs_add_le (⟪w₁, x - y⟫_ℝ * μ 0) ⟪w₂, x - y⟫_ℝ
    have hw1 : |⟪w₁, x - y⟫_ℝ| * |μ 0| ≤ 2 * ‖w₁‖ * ‖x - y‖ := by
      calc |⟪w₁, x - y⟫_ℝ| * |μ 0|
          ≤ (‖w₁‖ * ‖x - y‖) * 2 :=
            mul_le_mul (abs_real_inner_le_norm w₁ (x - y)) hμ.le (abs_nonneg _) (by positivity)
        _ = 2 * ‖w₁‖ * ‖x - y‖ := by ring
    have hw2 : |⟪w₂, x - y⟫_ℝ| ≤ ‖w₂‖ * ‖x - y‖ := abs_real_inner_le_norm w₂ (x - y)
    have hsum : |⟪w₁, x - y⟫_ℝ| * |μ 0| + |⟪w₂, x - y⟫_ℝ| ≤ (2 * ‖w₁‖ + ‖w₂‖) * ‖x - y‖ := by
      linarith
    simpa [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm] using h_tri.trans hsum
  · simp_rw [show ∀ x, fderiv ℝ (fun v ↦ ⟪w₁, v⟫_ℝ * μ 0 + ⟪w₂, v⟫_ℝ + γ * μ 0) x =
        (μ 0) • innerSL ℝ w₁ + innerSL ℝ w₂ from fun x ↦ by
      have hf : HasFDerivAt (fun v ↦ ⟪w₁, v⟫_ℝ * μ 0 + ⟪w₂, v⟫_ℝ + γ * μ 0)
          ((μ 0) • innerSL ℝ w₁ + innerSL ℝ w₂) x := by
        refine ((((innerSL ℝ w₁).hasFDerivAt.mul_const (μ 0)).add
          (innerSL ℝ w₂).hasFDerivAt).add_const (γ * μ 0)).congr_fderiv ?_
        ext v; simp
      exact hf.fderiv]
    exact ce5_lipschitzOnWith_const_zero _ _
  · simp_rw [show ∀ x, fderiv ℝ (fun ν ↦ ⟪w₁, x⟫_ℝ * ν 0 + ⟪w₂, x⟫_ℝ + γ * ν 0) μ =
        (⟪w₁, x⟫_ℝ + γ) • ce5CoordCLM 0 from fun x ↦ by
      have heq : (fun ν : E(1) ↦ ⟪w₁, x⟫_ℝ * ν 0 + ⟪w₂, x⟫_ℝ + γ * ν 0) =
          fun ν ↦ ((⟪w₁, x⟫_ℝ + γ) • ce5CoordCLM 0) ν + ⟪w₂, x⟫_ℝ :=
        funext fun ν ↦ by simp [ce5_coordCLM_apply]; ring
      rw [heq, ce5_fderiv_clm_add_const]]
    rw [← sub_smul, norm_smul, Real.norm_eq_abs,
      show (⟪w₁, x⟫_ℝ + γ) - (⟪w₁, y⟫_ℝ + γ) = ⟪w₁, x - y⟫_ℝ by rw [inner_sub_right]; ring]
    have hmul : |⟪w₁, x - y⟫_ℝ| * ‖ce5CoordCLM (0 : Fin 1)‖ ≤ (‖w₁‖ * ‖x - y‖) * 1 :=
      mul_le_mul (abs_real_inner_le_norm w₁ (x - y)) (ce5_norm_coordCLM_le 0)
        (norm_nonneg _) (by positivity)
    simpa [coe_nnNorm, mul_one] using hmul

/-! ### Concrete 2D rotating-basis Algorithm 3 counterexample components -/

/-- Unit vector `(1) ∈ ℝ¹` for Counterexample 5. -/
abbrev ce5OneVec : E(1) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Concrete 2-element `ParametricHDM` (`Nu = 2`, `Ne = 2`) witnessing failure of `thm:globconv`
under pointwise `(AR)` even when `Rcal ⊇ ⋃ k, C_{Φ_k, Ξ_k, δ_k}` and `(δdv, δlq, δrs)` are
constant across iterations. -/
abbrev ce5P : ParametricHDM where
  Nu := 2
  Nμ := 1
  Nc := 1
  Ne := 2
  Nue := fun _ ↦ 2
  Nue' := fun _ ↦ 2
  Dcal := Metric.ball (0 : E(1)) 2
  μl := fun _ ↦ -1 / 2
  μu := fun _ ↦ 1 / 2
  Pe := fun _ ↦ 1
  Pe' := fun _ ↦ 1
  re := fun e u _ _ ↦
    if e = 0 then WithLp.toLp 2 ![0, u 1 + 1 / 24]
    else WithLp.toLp 2 ![u 0, -(1 / 24)]
  je := fun e u μ ↦ if e = 0 then (1 - 48 * u 1) * μ 0 else u 0
  ce := fun _ _ _ ↦ 0

/-- Exact HDM primal solution map `u*(μ) = (0, 0)` for Counterexample 5. -/
def ce5UStar : E(1) → E(2) := fun _ ↦ 0

/-- Convergent iterate sequence `μ_k = 2^{-(k+1)}` for Counterexample 5. -/
def ce5Mu (k : ℕ) : E(1) := WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)]

/-- Shrinking trust-region radius sequence `Δ_k = 2^{-(k+2)}` for Counterexample 5. -/
def ce5Delta (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

/-- Slope parameter `s_k = -48 * μ_{k,0} = -48 * 2^{-(k+1)}` of the adjoint snapshot `λ*(μ_k)`. -/
def ce5S (k : ℕ) : ℝ := -48 * ce5Mu k 0

/-- Adjoint snapshot vector `v_k = (1, s_k) = λ*(μ_k) ∈ ℝ²`. -/
def ce5V (k : ℕ) : E(2) := WithLp.toLp 2 ![1, ce5S k]

/-- Euclidean norm `N_k = ‖v_k‖ = √(1 + s_k^2)` of `v_k`. -/
def ce5N (k : ℕ) : ℝ := ‖ce5V k‖

/-- Iteration-dependent EQP tolerances `δ_k` with constant `δdv = δlq = δrs = 1`. -/
def ce5Deltas (k : ℕ) : EqpTolerances where
  δdv := 1
  δrp := 2 * ce5Mu k 0 / ce5N k
  δlra := 0
  δlga := (1 / 12 : ℝ) * ce5Delta k
  δc := 0
  δdcμ := 0
  δdcy := 0
  δrs := 1
  δlq := 1

/-- Optimal EQP weight vector `ρ_k = (1 - δ_{lga, k}, 0)` at iteration `k`. -/
def ce5Rho (k : ℕ) : E(2) := WithLp.toLp 2 ![1 - (ce5Deltas k).δlga, 0]

/-- Reduced basis dimension at iteration `k` (with `p_k = q_k = 0`). -/
abbrev ce5Dim (k : ℕ) : ℕ :=
  reducedBasisDim ce5P ce5UStar ce5Mu 0 1 k (Nat.zero_le k) (Nat.zero_le k)

/-- Reduced orthonormal basis matrix `Φ_k` at iteration `k` (with `p_k = q_k = 0`). -/
abbrev ce5Phi (k : ℕ) : Matrix (Fin 2) (Fin (ce5Dim k)) ℝ :=
  reducedBasis ce5P ce5UStar ce5Mu 0 1 k (Nat.zero_le k) (Nat.zero_le k)

/-- Reduced unit basis vector `Φ_k^T (N_k⁻¹ v_k)` in `E(ce5Dim k)`. -/
def ce5Y1 (k : ℕ) : E(ce5Dim k) := matToCLM (ce5Phi k)ᵀ ((ce5N k)⁻¹ • ce5V k)

/-- ROM primal solution map `ŷ_k*(μ) = 0` at iteration `k`. -/
def ce5YHatStar (k : ℕ) : E(1) → E(ce5Dim k) := fun _ ↦ 0

/-- ROM adjoint solution map `λ̂_k*(μ)` at iteration `k`. -/
def ce5LamHatStar (k : ℕ) : E(1) → E(ce5Dim k) :=
  fun ν ↦ (1 / ce5N k - 48 * (ce5S k / ce5N k) * ν 0) • ce5Y1 k

/-- ROM primal sensitivity map `Dŷ_k*(μ) = 0` at iteration `k`. -/
def ce5DyHatStar (k : ℕ) : E(1) → (E(1) →L[ℝ] E(ce5Dim k)) := fun _ ↦ 0

/-- EQP primal solution map `ỹ_k*(μ, ρ)` at iteration `k`. -/
def ce5YTildeStar (k : ℕ) (ρ : E(2)) : E(1) → E(ce5Dim k) :=
  fun _ ↦ (-((ρ 0 - ρ 1) * ce5S k * ce5N k / (24 * (ρ 0 * ce5S k ^ 2 + ρ 1)))) • ce5Y1 k

/-- Full admissible weight set `R = {1} ∪ ⋃ k, C_{Φ_k, Ξ_k, δ_k}` (without `C^{nn}`). -/
def ce5Rcal : Set E(2) :=
  {allOnesWeights 2} ∪
    ⋃ k : ℕ, eqpConstraintIntersection ce5P (ce5Phi k) {ce5Mu k}
      (ce5YHatStar k) (ce5LamHatStar k) (ce5DyHatStar k) 0 1 1
      (fun e ↦ if e = 0 then 0 else 1) (ce5Deltas k)

/-- Hyperreduced trust-region quadratic model `m_k` at iteration `k`. -/
def ce5M (k : ℕ) : E(1) → ℝ :=
  hyperreducedQuadModel ce5P (ce5Phi k) (ce5YTildeStar k (ce5Rho k)) (ce5Mu k) (ce5Rho k) 0 1

/-- Accepted trust-region candidate step `μ̌_k = μ_{k+1} = μ_k - Δ_k` (equals the generalized
Cauchy point of `m_k`). -/
def ce5CheckMu (k : ℕ) : E(1) := ce5Mu (k + 1)

/-- Trust-region actual-to-predicted reduction ratio `ϱ_k` at iteration `k`. -/
def ce5RhoRatio (k : ℕ) : ℝ :=
  let F := fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1
  if 0 < ce5M k (ce5Mu k) - ce5M k (ce5CheckMu k) then
    (F (ce5Mu k) - F (ce5CheckMu k)) / (ce5M k (ce5Mu k) - ce5M k (ce5CheckMu k))
  else 0

lemma ce5_step_bounds (k : ℕ) :
    ce5Mu k 0 = 2 * ce5Delta k ∧ 0 < ce5Delta k ∧ ce5Delta k ≤ 1 / 4 ∧
      0 < ce5Mu k 0 ∧ ce5Mu k 0 ≤ 1 / 2 ∧
      ce5S k < 0 ∧ 1 ≤ ce5N k ∧
      0 < (ce5Deltas k).δrp ∧ (ce5Deltas k).δrp ≤ 4 * ce5Delta k ∧
      0 < (ce5Deltas k).δlga ∧ (ce5Deltas k).δlga ≤ 1 / 48 := by
  have hmu_eq : ce5Mu k 0 = 2 * ce5Delta k := by
    simp only [ce5Mu, ce5Delta, Matrix.cons_val_fin_one]
    rw [pow_succ']
    ring
  have hd_pos : 0 < ce5Delta k := by unfold ce5Delta; positivity
  have hd_le : ce5Delta k ≤ 1 / 4 := by
    unfold ce5Delta
    rw [show k + 2 = k + 2 from rfl, pow_add]
    calc (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2
        ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
      _ = 1 / 4 := by norm_num
  have hmu_pos : 0 < ce5Mu k 0 := by linarith
  have hmu_le : ce5Mu k 0 ≤ 1 / 2 := by linarith
  have hS_neg : ce5S k < 0 := by dsimp [ce5S]; linarith
  have hN_ge : 1 ≤ ce5N k := by
    have hsq : 1 ≤ ce5N k ^ 2 := by
      dsimp [ce5N]; rw [ce5_norm_fin2, Real.sq_sqrt (by positivity)]
      simp only [ce5V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_pow]
      linarith [sq_nonneg (ce5S k)]
    have hN_nn : 0 ≤ ce5N k := norm_nonneg (ce5V k)
    nlinarith
  have hrp_pos : 0 < (ce5Deltas k).δrp := by
    dsimp [ce5Deltas]; exact div_pos (by linarith) (by linarith)
  have hrp_le : (ce5Deltas k).δrp ≤ 4 * ce5Delta k := by
    dsimp [ce5Deltas]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hmu_eq, hd_pos]
  have hlga_pos : 0 < (ce5Deltas k).δlga := by dsimp [ce5Deltas]; positivity
  have hlga_le : (ce5Deltas k).δlga ≤ 1 / 48 := by dsimp [ce5Deltas]; linarith
  exact ⟨hmu_eq, hd_pos, hd_le, hmu_pos, hmu_le, hS_neg, hN_ge, hrp_pos, hrp_le,
    hlga_pos, hlga_le⟩

lemma ce5P_hdm_formulas :
    (∀ u μ, residual ce5P u μ = ContinuousLinearMap.id ℝ E(2) u + 0) ∧
    (∀ u μ, sideConstraint ce5P u μ = (0 : E(2) →L[ℝ] E(1)) u) ∧
    (∀ u μ, augLag ce5P u μ 0 1 = u 0 + (1 - 48 * u 1) * μ 0) ∧
    (∀ k, adjointSolOfInvertible ce5P (ce5UStar (ce5Mu k)) (ce5Mu k) 0 1 = ce5V k) := by
  have hres : ∀ u μ, residual ce5P u μ = ContinuousLinearMap.id ℝ E(2) u + 0 := fun u μ ↦ by
    rw [residual_def, Fin.sum_univ_two]
    ext i; fin_cases i <;> simp [ce5P, elemState_def, ce5_matToCLM_one]
  have hside : ∀ u μ, sideConstraint ce5P u μ = (0 : E(2) →L[ℝ] E(1)) u := fun u μ ↦ by
    rw [sideConstraint_def, Fin.sum_univ_two]; simp [ce5P]
  have hal : ∀ u μ, augLag ce5P u μ 0 1 = u 0 + (1 - 48 * u 1) * μ 0 := fun u μ ↦ by
    rw [augLag_def, augLagLagrangian_def, qoi_def, hside, Fin.sum_univ_two]
    simp [ce5P, elemState_def, ce5_matToCLM_one]
    ring
  have hadj : ∀ k, adjointSolOfInvertible ce5P (ce5UStar (ce5Mu k)) (ce5Mu k) 0 1 = ce5V k :=
    fun k ↦ by
      rw [adjointSolOfInvertible_def,
        show (fun v ↦ residual ce5P v (ce5Mu k)) = fun v ↦ ContinuousLinearMap.id ℝ E(2) v + 0 from
          funext fun v ↦ hres v (ce5Mu k),
        ce5_fderiv_clm_add_const, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.inverse_id,
        ContinuousLinearMap.id_apply]
      have hg :
          HasGradientAt (fun v ↦ augLag ce5P v (ce5Mu k) 0 1) (ce5V k) (ce5UStar (ce5Mu k)) := by
        rw [hasGradientAt_iff_hasFDerivAt,
          show (fun v ↦ augLag ce5P v (ce5Mu k) 0 1) = fun v ↦
            ((ce5CoordCLM (0 : Fin 2) + (-48 * ce5Mu k 0) • ce5CoordCLM (1 : Fin 2)) v +
              ce5Mu k 0) from funext fun v ↦ by rw [hal]; simp [ce5_coordCLM_apply]; ring]
        refine ((ce5CoordCLM (0 : Fin 2) +
          (-48 * ce5Mu k 0) • ce5CoordCLM (1 : Fin 2)).hasFDerivAt.add_const
          (ce5Mu k 0)).congr_fderiv ?_
        ext w; simp [ce5_inner_fin2, ce5V, ce5S, ce5_coordCLM_apply]
      exact hg.gradient
  exact ⟨hres, hside, hal, hadj⟩

lemma ce5Phi_orth (k : ℕ) :
    (matToCLM (ce5Phi k)ᵀ).comp (matToCLM (ce5Phi k)) = ContinuousLinearMap.id ℝ E(ce5Dim k) ∧
      ce5Dim k = 1 ∧
      matToCLM (ce5Phi k) (ce5Y1 k) = (ce5N k)⁻¹ • ce5V k := by
  have hv_mem : ce5V k ∈ romBasisRange (ce5Phi k) := by
    rw [← ce5P_hdm_formulas.2.2.2 k]
    exact adjointSol_mem_romBasisRange_reducedBasis ce5P ce5UStar ce5Mu 0 1 k
      (Nat.zero_le k) (Nat.zero_le k)
  have hrange_le : romBasisRange (ce5Phi k) ≤ Submodule.span ℝ ({ce5V k} : Set E(2)) := by
    rw [romBasisRange_reducedBasis_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [reducedBasisRawVecs_apply]
    split_ifs with h0 h1 hμ
    · exact Submodule.zero_mem _
    · rw [ce5P_hdm_formulas.2.2.2 k]; exact Submodule.subset_span (Set.mem_singleton _)
    · rw [show ce5UStar = fun _ ↦ (0 : E(2)) from rfl, ce5_fderiv_const_zero]
      simp
    · omega
    · omega
  have horth := orthonormal_reducedBasisCols ce5P ce5UStar ce5Mu 0 1 k
    (Nat.zero_le k) (Nat.zero_le k)
  have hle : ce5Dim k ≤ 1 := by
    let f : Fin (ce5Dim k) → Submodule.span ℝ ({ce5V k} : Set E(2)) := fun j ↦
      ⟨reducedBasisCols ce5P ce5UStar ce5Mu 0 1 k (Nat.zero_le k) (Nat.zero_le k) j,
        hrange_le ((mem_romBasisRange_iff (ce5Phi k) _).mpr
          ⟨EuclideanSpace.single j 1, by
            dsimp only [ce5Phi]
            rw [reducedBasis_def, matToCLM_vecsToMatrix_single]⟩)⟩
    have hli : LinearIndependent ℝ f := by
      refine LinearIndependent.of_comp (Submodule.span ℝ ({ce5V k} : Set E(2))).subtype ?_
      exact horth.linearIndependent
    have hv0 : ce5V k ≠ 0 := fun h ↦ by
      have := congrArg (fun x : E(2) ↦ x 0) h
      simp [ce5V] at this
    have hfr : Module.finrank ℝ (Submodule.span ℝ ({ce5V k} : Set E(2))) ≤ 1 :=
      (finrank_span_singleton hv0).le
    simpa using hli.fintype_card_le_finrank.trans hfr
  have hne : ce5Dim k ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := (mem_romBasisRange_iff (ce5Phi k) (ce5V k)).mp hv_mem
    have hy0 : y = 0 := by ext i; exact (Fin.cast h0 i).elim0
    rw [hy0, map_zero] at hy
    have h1 := congrArg (fun v : E(2) ↦ v 0) hy
    simp [ce5V] at h1
  have hdim : ce5Dim k = 1 := by omega
  have hleft : (matToCLM (ce5Phi k)ᵀ).comp (matToCLM (ce5Phi k)) =
      ContinuousLinearMap.id ℝ E(ce5Dim k) := by
    refine ContinuousLinearMap.ext fun y ↦ ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ← inner_matToCLM_right, ContinuousLinearMap.id_apply]
    dsimp only [ce5Phi]
    rw [reducedBasis_def, matToCLM_vecsToMatrix_apply, matToCLM_vecsToMatrix_apply,
      horth.inner_sum (fun j ↦ y j) (fun j ↦ z j) Finset.univ,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hy1_mem : (ce5N k)⁻¹ • ce5V k ∈ romBasisRange (ce5Phi k) :=
    Submodule.smul_mem _ _ hv_mem
  have hm_y1 : matToCLM (ce5Phi k) (ce5Y1 k) = (ce5N k)⁻¹ • ce5V k := by
    obtain ⟨y, hy⟩ := (mem_romBasisRange_iff (ce5Phi k) _).mp hy1_mem
    have hy_eq : y = ce5Y1 k := by
      have hl := congrArg (fun f ↦ f y) hleft
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hy, ce5Y1]
        using hl.symm
    rw [← hy_eq, hy]
  exact ⟨hleft, hdim, hm_y1⟩

lemma ce5Y1_props (k : ℕ) :
    ‖ce5Y1 k‖ = 1 ∧ (∀ v : E(ce5Dim k), v = ⟪ce5Y1 k, v⟫_ℝ • ce5Y1 k) ∧
      (∀ v : E(ce5Dim k), linfVecNorm v = ‖v‖) ∧
      (∀ v : E(ce5Dim k), matToCLM (ce5Phi k) v = (⟪ce5Y1 k, v⟫_ℝ / ce5N k) • ce5V k) := by
  obtain ⟨_, hdim, hm⟩ := ce5Phi_orth k
  have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
  have hn : ‖ce5Y1 k‖ = 1 := by
    have hsq : ‖ce5Y1 k‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rw 2 [ce5Y1]
      rw [inner_matToCLM_right, Matrix.transpose_transpose, hm, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, show ‖ce5V k‖ = ce5N k from rfl]
      field_simp [hN_pos.ne']
    nlinarith [norm_nonneg (ce5Y1 k)]
  have hspan : ∀ v : E(ce5Dim k), v = ⟪ce5Y1 k, v⟫_ℝ • ce5Y1 k := fun v ↦ by
    let i₀ : Fin (ce5Dim k) := ⟨0, by omega⟩
    have huniq : ∀ i : Fin (ce5Dim k), i = i₀ := fun i ↦ Fin.ext (by omega)
    have hinner : ∀ a b : E(ce5Dim k), ⟪a, b⟫_ℝ = a i₀ * b i₀ := fun a b ↦ by
      rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun i _ hi ↦ (hi (huniq i)).elim) (by simp),
        RCLike.inner_apply, show (starRingEnd ℝ) (a i₀) = a i₀ from by simp, mul_comm]
    have hsq1 : ce5Y1 k i₀ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hn
      rw [one_pow, ← real_inner_self_eq_norm_sq, hinner, ← sq] at this
      exact this
    ext i; rw [huniq i, PiLp.smul_apply, smul_eq_mul, hinner, mul_right_comm, ← sq, hsq1, one_mul]
  have hlinf : ∀ v : E(ce5Dim k), linfVecNorm v = ‖v‖ := fun v ↦ by
    let i₀ : Fin (ce5Dim k) := ⟨0, by omega⟩
    have huniq : ∀ i : Fin (ce5Dim k), i = i₀ := fun i ↦ Fin.ext (by omega)
    have hns : ‖v‖ = |v i₀| := by
      rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.real_norm_sq_eq,
        Finset.sum_eq_single i₀ (fun i _ hi ↦ (hi (huniq i)).elim) (by simp),
        Real.sqrt_sq_eq_abs]
    refine le_antisymm (linfVecNorm_le_norm v) ?_
    rw [hns]
    simpa [Real.norm_eq_abs] using (linfVecNorm_le_iff (linfVecNorm_nonneg v)).mp le_rfl i₀
  have hphi : ∀ v : E(ce5Dim k), matToCLM (ce5Phi k) v = (⟪ce5Y1 k, v⟫_ℝ / ce5N k) • ce5V k :=
    fun v ↦ by
      nth_rw 1 [hspan v]
      rw [map_smul, hm, smul_smul]
      congr 1
  exact ⟨hn, hspan, hlinf, hphi⟩

lemma ce5P_eqp_formulas (k : ℕ) :
    (∀ ρ y μ, eqpResidual ce5P (ce5Phi k) y μ ρ =
      (((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k)) y +
        (((ρ 0 - ρ 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k)) ∧
    (∀ ρ y μ, eqpSideConstraint ce5P (ce5Phi k) y μ ρ = (0 : E(ce5Dim k) →L[ℝ] E(1)) y) ∧
    (∀ ρ y μ, eqpAugLag ce5P (ce5Phi k) y μ ρ 0 1 =
      ⟪(-(48 * ρ 0 * ce5S k / ce5N k)) • ce5Y1 k, y⟫_ℝ * μ 0 +
        ⟪(ρ 1 / ce5N k) • ce5Y1 k, y⟫_ℝ + ρ 0 * μ 0) ∧
    (∀ y μ, romResidual ce5P (ce5Phi k) y μ = y) := by
  have hphi_elem : ∀ e : Fin 2, romElemBasis ce5P (ce5Phi k) e = ce5Phi k :=
    fun e ↦ by rw [romElemBasis_def]; simp [ce5P]
  have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
  have hN_sq : ce5N k ^ 2 = 1 + ce5S k ^ 2 := by
    dsimp [ce5N]; rw [ce5_norm_fin2, Real.sq_sqrt (by positivity)]; simp [ce5V]
  obtain ⟨_, hspan, _, hphi⟩ := ce5Y1_props k
  obtain ⟨hleft, _, hm_y1⟩ := ce5Phi_orth k
  have h_proj : ∀ (a b : ℝ), matToCLM (ce5Phi k)ᵀ (WithLp.toLp 2 ![a, b]) =
      ((a + ce5S k * b) / ce5N k) • ce5Y1 k := fun a b ↦ by
    nth_rw 1 [hspan (matToCLM (ce5Phi k)ᵀ (WithLp.toLp 2 ![a, b]))]
    rw [inner_matToCLM_right, Matrix.transpose_transpose, hm_y1, real_inner_smul_left,
      ce5_inner_fin2]
    simp only [ce5V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul]
    congr 1; ring
  have heqp_res : ∀ ρ y μ, eqpResidual ce5P (ce5Phi k) y μ ρ =
      (((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k)) y +
        (((ρ 0 - ρ 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k) := fun ρ y μ ↦ by
    rw [eqpResidual_def, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, hphi_elem, one_ne_zero]
    rw [hphi y]
    simp only [PiLp.smul_apply, smul_eq_mul, ce5V, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    rw [h_proj, h_proj]
    rw [smul_apply, ContinuousLinearMap.id_apply]
    conv_rhs => lhs; rw [hspan y]
    rw [smul_smul, smul_smul, smul_smul, ← add_smul, ← add_smul]
    congr 1; field_simp [hN_pos.ne']; ring
  have heqp_side : ∀ ρ y μ, eqpSideConstraint ce5P (ce5Phi k) y μ ρ =
      (0 : E(ce5Dim k) →L[ℝ] E(1)) y := fun ρ y μ ↦ by
    rw [eqpSideConstraint_def, Fin.sum_univ_two]; simp [ce5P]
  have heqp_al : ∀ ρ y μ, eqpAugLag ce5P (ce5Phi k) y μ ρ 0 1 =
      ⟪(-(48 * ρ 0 * ce5S k / ce5N k)) • ce5Y1 k, y⟫_ℝ * μ 0 +
        ⟪(ρ 1 / ce5N k) • ce5Y1 k, y⟫_ℝ + ρ 0 * μ 0 := fun ρ y μ ↦ by
    rw [eqpAugLag_def, eqpAugLagLagrangian_def, eqpQoi_def, heqp_side, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, hphi_elem, one_ne_zero, zero_apply, norm_zero,
      inner_zero_left, sub_zero]
    rw [hphi y]
    simp only [PiLp.smul_apply, smul_eq_mul, ce5V, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, real_inner_smul_left]
    ring
  have hrom_res : ∀ y μ, romResidual ce5P (ce5Phi k) y μ = y := fun y μ ↦ by
    rw [romResidual_def, ce5P_hdm_formulas.1, add_zero, ContinuousLinearMap.id_apply]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun f ↦ f y) hleft
  exact ⟨heqp_res, heqp_side, heqp_al, hrom_res⟩

lemma ce5_elem_bounds_of_mem_Rcal {ρ : E(2)} (hρ : ρ ∈ ce5Rcal) :
    47 / 48 ≤ ρ 0 ∧ ρ 0 ≤ 49 / 48 ∧ 0 ≤ ρ 1 ∧ ρ 1 ≤ 2 := by
  rcases hρ with rfl | hmem
  · simp only [allOnesWeights_apply]; norm_num
  · rw [Set.mem_iUnion] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [eqpConstraintIntersection_def] at hj
    rcases hj with ⟨⟨⟨⟨⟨⟨⟨⟨h_dv, _⟩, _⟩, h_lga⟩, _⟩, _⟩, _⟩, _⟩, _⟩
    rw [mem_eqpDomainVolSet_iff, Fin.sum_univ_two] at h_dv
    simp only [ce5Deltas, ↓reduceIte, one_ne_zero, mul_zero, mul_one, zero_add] at h_dv
    have h1_abs := abs_le.mp h_dv
    have hlga_le := (ce5_step_bounds j).2.2.2.2.2.2.2.2.2.2
    have h_lga0 := (mem_eqpLagGradSet_iff ce5P (ce5Phi j) {ce5Mu j} (ce5YHatStar j)).mp
      h_lga (ce5Mu j) (mem_singleton _)
    have hrom_q : (fun ν ↦ romQoi ce5P (ce5Phi j) (ce5YHatStar j (ce5Mu j)) ν) =
        ⇑(ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
      rw [romQoi_def, qoi_def, Fin.sum_univ_two]
      simp [ce5P, ce5YHatStar, elemState_def, ce5_matToCLM_one, ce5_coordCLM_apply]
    have heqp_q : (fun ν ↦ eqpQoi ce5P (ce5Phi j) (ce5YHatStar j (ce5Mu j)) ν ρ) =
        ⇑(ρ 0 • ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
      rw [eqpQoi_def, Fin.sum_univ_two]
      simp [ce5P, ce5YHatStar, ce5_coordCLM_apply]
    have hrom_side : (fun ν ↦ romSideConstraint ce5P (ce5Phi j) (ce5YHatStar j (ce5Mu j)) ν) =
        fun _ ↦ 0 :=
      funext fun ν ↦ by rw [romSideConstraint_def, ce5P_hdm_formulas.2.1]; rfl
    have heqp_side := ce5P_eqp_formulas j |>.2.1
    have hrom_res_c : (fun ν ↦ romResidual ce5P (ce5Phi j) (ce5YHatStar j (ce5Mu j)) ν) =
        fun _ ↦ 0 :=
      funext fun ν ↦ by rw [ce5P_eqp_formulas j |>.2.2.2]; rfl
    have heqp_res_c : (fun ν ↦ eqpResidual ce5P (ce5Phi j) (ce5YHatStar j (ce5Mu j)) ν ρ) =
        fun _ ↦ ((ρ 0 - ρ 1) * ce5S j / (24 * ce5N j)) • ce5Y1 j := funext fun ν ↦ by
      rw [ce5P_eqp_formulas j |>.1]; simp [ce5YHatStar]
    rw [romGradReconstructLagrangian_def, eqpGradReconstructLagrangian_def, hrom_q, heqp_q,
      hrom_side, funext (heqp_side ρ _), hrom_res_c, heqp_res_c] at h_lga0
    simp only [ContinuousLinearMap.fderiv, map_zero, ContinuousLinearMap.comp_zero,
      ce5_fderiv_const_zero, sub_zero] at h_lga0
    have hdual : (InnerProductSpace.toDual ℝ E(1)).symm
        (ce5CoordCLM (0 : Fin 1) - ρ 0 • ce5CoordCLM (0 : Fin 1)) = (1 - ρ 0) • ce5OneVec := by
      apply ce5_fin1_ext
      have h0 : ((InnerProductSpace.toDual ℝ E(1)).symm
          (ce5CoordCLM (0 : Fin 1) - ρ 0 • ce5CoordCLM (0 : Fin 1))) 0 =
          ⟪(InnerProductSpace.toDual ℝ E(1)).symm
            (ce5CoordCLM (0 : Fin 1) - ρ 0 • ce5CoordCLM (0 : Fin 1)), ce5OneVec⟫_ℝ := by
        rw [ce5_inner_fin1]; simp
      rw [h0, InnerProductSpace.toDual_symm_apply]
      simp [ce5_coordCLM_apply]
    rw [hdual, linfVecNorm_le_iff (ce5_step_bounds j).2.2.2.2.2.2.2.2.2.1.le] at h_lga0
    have h0_abs := abs_le.mp (by
      simpa [ce5OneVec, Real.norm_eq_abs] using h_lga0 0)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma ce5M_formula (k : ℕ) :
    (∀ ν, ce5M k ν = 3 * (1 - (ce5Deltas k).δlga) * ν 0) ∧
      gradient (ce5M k) (ce5Mu k) = (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec ∧
      (∀ x, Optimization.gradHessian (ce5M k) x = 0) ∧
      ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ = 1 / 2 + ce5Mu k 0 := by
  have heqp_al := (ce5P_eqp_formulas k).2.2.1
  have hS_ne : ce5S k ≠ 0 := (ce5_step_bounds k).2.2.2.2.2.1.ne
  have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
  have hn_y1 := (ce5Y1_props k).1
  have hρ0_pos : 0 < ce5Rho k 0 := by
    have hle := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
    change 0 < 1 - (ce5Deltas k).δlga; linarith
  have hy_val : ce5YTildeStar k (ce5Rho k) = fun _ ↦ (-(ce5N k / (24 * ce5S k))) • ce5Y1 k := by
    funext ν; dsimp only [ce5YTildeStar]; congr 1
    have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
    have h1 : ce5Rho k 1 = 0 := rfl
    rw [h0, h1, sub_zero, add_zero]
    have h0_ne : 1 - (ce5Deltas k).δlga ≠ 0 := h0 ▸ hρ0_pos.ne'
    field_simp [hS_ne, h0_ne]
  have hfT : ∀ ν, eqpReducedAugLag ce5P (ce5Phi k) (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1 =
      3 * (1 - (ce5Deltas k).δlga) * ν 0 := fun ν ↦ by
    rw [eqpReducedAugLag_def, heqp_al, hy_val]
    dsimp only
    have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
    have h1 : ce5Rho k 1 = 0 := rfl
    rw [h0, h1, zero_div, zero_smul, inner_zero_left, add_zero, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn_y1]
    field_simp [hN_pos.ne', hS_ne]; ring
  have hgrad0 : gradient (fun ν ↦ eqpReducedAugLag ce5P (ce5Phi k)
      (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1) (ce5Mu k) =
      (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec := by
    rw [ce5_gradient_fin1_of_hasDerivAt hfT
      (by simpa using ce5_hasDerivAt_const_mul_fn (3 * (1 - (ce5Deltas k).δlga)) (hasDerivAt_id _))]
    ext i; fin_cases i; simp [ce5OneVec]
  have hhess0 : Optimization.gradHessian (fun ν ↦ eqpReducedAugLag ce5P (ce5Phi k)
      (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1) (ce5Mu k) = 0 := by
    have hg : gradient (fun ν ↦ eqpReducedAugLag ce5P (ce5Phi k)
        (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1) =
        fun _ ↦ (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec := funext fun ν ↦ by
      rw [ce5_gradient_fin1_of_hasDerivAt hfT
        (by
          simpa using ce5_hasDerivAt_const_mul_fn (3 * (1 - (ce5Deltas k).δlga)) (hasDerivAt_id _))]
      ext i; fin_cases i; simp [ce5OneVec]
    rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
      (by rw [hg]; exact hasFDerivAt_const _ _)]
  have hM : ∀ ν, ce5M k ν = 3 * (1 - (ce5Deltas k).δlga) * ν 0 := fun ν ↦ by
    rw [ce5M, hyperreducedQuadModel_def, hfT, hgrad0, hhess0,
      Optimization.quadraticModel_zero_operator]
    simp [ce5_inner_fin1, ce5OneVec]; ring
  have hgm : gradient (ce5M k) (ce5Mu k) = (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec := by
    rw [ce5M, gradient_hyperreducedQuadModel_center, hgrad0]
  have hhm : ∀ x, Optimization.gradHessian (ce5M k) x = 0 := fun x ↦ by
    rw [ce5M, hyperreducedQuadModel_def, Optimization.gradHessian_quadraticModel _ _
      (by rw [hhess0]; exact fun _ _ ↦ by simp), hhess0]
  have hcrit : ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ = 1 / 2 + ce5Mu k 0 := by
    have hlu : ∀ i : Fin 1, ce5P.μl i ≤ ce5P.μu i := fun _ ↦ by norm_num [ce5P]
    have hle := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
    have hmu_le := (ce5_step_bounds k).2.2.2.2.1
    have hmu_pos := (ce5_step_bounds k).2.2.2.1
    rw [critMeasure_def, ce5_norm_fin1, PiLp.sub_apply, (boxProj_apply_eq_cases hlu _ 0).1]
    · dsimp [ce5P]; rw [abs_of_neg (by linarith)]; ring
    · rw [hgm]; simp [ce5OneVec]; linarith
  exact ⟨hM, hgm, hhm, hcrit⟩

lemma ce5_hdmRegularity :
    HdmRegularity ce5P (Metric.ball 0 2) 0 1 ce5UStar := by
  obtain ⟨hres, hside, hal, _⟩ := ce5P_hdm_formulas
  have hu_sol : IsUniquePrimalSol ce5P ce5UStar := by
    rw [isUniquePrimalSol_iff]; refine fun μ _ ↦ ⟨?_, fun u hu ↦ ?_⟩
    · rw [hres]; simp [ce5UStar]
    · rw [hres] at hu; simpa [ce5UStar] using hu
  obtain ⟨h1, h4, h5, h6, h8⟩ := ce5_lin_coreProps (S := Metric.ball (0 : E(2)) 2) (D := ce5P.Dcal)
    (residual ce5P) (sideConstraint ce5P) (ContinuousLinearMap.id ℝ E(2)) 0 hres hside
  obtain ⟨hl1, hl2, hl3, hl4⟩ := ce5_bilin_props (Metric.ball (0 : E(2)) 2)
    (WithLp.toLp 2 ![0, -48]) (WithLp.toLp 2 ![1, 0]) 1
  have hl_eq : ∀ u μ, augLag ce5P u μ 0 1 =
      ⟪WithLp.toLp 2 ![0, -48], u⟫_ℝ * μ 0 + ⟪WithLp.toLp 2 ![1, 0], u⟫_ℝ + 1 * μ 0 :=
    fun u μ ↦ by rw [hal, ce5_inner_fin2, ce5_inner_fin2]; simp; ring
  simp_rw [← hl_eq] at hl1 hl2 hl3 hl4
  exact ⟨⟨h1, hl1, hl2, h4, h5, h6, hl3, h8, hl4⟩,
    ⟨1, zero_le_one, fun u₁ _ u₂ _ μ _ ↦ by
      rw [hdmJacobianAvg_of_linear ce5P (ContinuousLinearMap.id ℝ E(2)) 0 hres]
      simpa only [one_smul, inv_one, abs_one] using ce5_D_inv_smul_id 2 1 one_ne_zero⟩,
    ⟨hu_sol, (Bornology.isBounded_singleton (x := (0 : E(2)))).subset fun x ⟨μ, _, hμ⟩ ↦ by
      simp [← hμ, ce5UStar]⟩⟩
  where
    hdmJacobianAvg_of_linear (P : ParametricHDM) (A : E(P.Nu) →L[ℝ] E(P.Nu)) (b : E(P.Nu))
        (hr : ∀ u μ, residual P u μ = A u + b) (u₁ u₂ : E(P.Nu)) (μ : E(P.Nμ)) :
        hdmJacobianAvg P u₁ u₂ μ = A := by
      rw [hdmJacobianAvg_def]
      simp_rw [show ∀ v, fderiv ℝ (fun w ↦ residual P w μ) v = A from fun v ↦ by
        rw [show (fun w ↦ residual P w μ) = fun w ↦ A w + b from funext fun w ↦ hr w μ,
          ce5_fderiv_clm_add_const]]
      simp

lemma ce5_eqpRegularity (k : ℕ) :
    let R_k : ℝ := |ce5S k|⁻¹ * ce5N k + 1
    EqpRegularity ce5P (ce5Phi k) ce5Rcal (Metric.ball 0 R_k) 0 1 (ce5YTildeStar k) := by
  intro R_k
  have hρ_prop : ∀ ρ ∈ ce5Rcal, (ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2 ≠ 0 := by
    intro ρ hρ
    obtain ⟨h0_ge, _, h1_ge, _⟩ := ce5_elem_bounds_of_mem_Rcal hρ
    have hS_sq : 0 < ce5S k ^ 2 := sq_pos_of_ne_zero (ce5_step_bounds k).2.2.2.2.2.1.ne
    have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
    exact (div_pos (by nlinarith) (sq_pos_of_pos hN_pos)).ne'
  rw [eqpRegularity_iff]
  intro ρ hρ
  obtain ⟨heqp_res, heqp_side, heqp_al, _⟩ := ce5P_eqp_formulas k
  obtain ⟨g1, g4, g5, g6, g8⟩ := ce5_lin_coreProps (S := Metric.ball (0 : E(ce5Dim k)) R_k)
    (D := ce5P.Dcal) (fun y μ ↦ eqpResidual ce5P (ce5Phi k) y μ ρ)
    (fun y μ ↦ eqpSideConstraint ce5P (ce5Phi k) y μ ρ)
    (((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k))
    (((ρ 0 - ρ 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k) (heqp_res ρ) (heqp_side ρ)
  obtain ⟨gl1, gl2, gl3, gl4⟩ := ce5_bilin_props (Metric.ball (0 : E(ce5Dim k)) R_k)
    ((-(48 * ρ 0 * ce5S k / ce5N k)) • ce5Y1 k) ((ρ 1 / ce5N k) • ce5Y1 k) (ρ 0)
  simp_rw [← heqp_al ρ] at gl1 gl2 gl3 gl4
  have hρ_ne := hρ_prop ρ hρ
  refine ⟨⟨g1, gl1, gl2, g4, g5, g6, gl3, g8, gl4⟩,
    ⟨|((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2)⁻¹|, by positivity, fun y₁ _ y₂ _ μ _ ↦ by
      rw [eqpJacobianAvg_def]
      simp_rw [show ∀ w, fderiv ℝ (fun v ↦ eqpResidual ce5P (ce5Phi k) v μ ρ) w =
          ((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k) from
          fun w ↦ by
        rw [show (fun v ↦ eqpResidual ce5P (ce5Phi k) v μ ρ) = fun v ↦
            (((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k)) v +
              (((ρ 0 - ρ 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k) from funext fun v ↦ heqp_res ρ v μ,
          ce5_fderiv_clm_add_const]]
      simpa using ce5_D_inv_smul_id (ce5Dim k) ((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2) hρ_ne⟩,
    ⟨by rw [isUniqueEqpPrimalSol_iff]; intro μ _
        have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
        have hden_ne : ρ 0 * ce5S k ^ 2 + ρ 1 ≠ 0 := by
          intro h; apply hρ_ne; rw [h, zero_div]
        have heq : ∀ y : E(ce5Dim k), eqpResidual ce5P (ce5Phi k) y μ ρ = 0 ↔
            y = ce5YTildeStar k ρ μ := fun y ↦ by
          rw [heqp_res]
          simp only [smul_apply, ContinuousLinearMap.id_apply]
          have hadd : ∀ a b : ℝ, a • y + b • ce5Y1 k = 0 ↔
              a • y = (-b) • ce5Y1 k := fun a b ↦ by
            rw [add_eq_zero_iff_eq_neg, neg_smul]
          rw [hadd]
          constructor
          · intro hy
            have hy2 := congrArg (fun v ↦ (((ρ 0 * ce5S k ^ 2 + ρ 1) / ce5N k ^ 2)⁻¹) • v) hy
            simp only [smul_smul, inv_mul_cancel₀ hρ_ne, one_smul] at hy2
            rw [hy2]; dsimp [ce5YTildeStar]; congr 1
            field_simp [hN_pos.ne']
          · intro hy
            rw [hy, ce5YTildeStar, smul_smul]; congr 1
            field_simp [hN_pos.ne', hden_ne]
        exact ⟨(heq _).mpr rfl, fun y hy ↦ (heq y).mp hy⟩,
      (Bornology.isBounded_singleton (x := ce5YTildeStar k ρ 0)).subset fun x ⟨μ, _, hμ⟩ ↦ by
        simp [← hμ, ce5YTildeStar]⟩⟩

lemma ce5_isHyperreducedTRSeq :
    let elemVol : Fin 2 → ℝ := fun e ↦ if e = 0 then 0 else 1
    let Xi : ℕ → Set E(1) := fun k ↦ {ce5Mu k}
    let hp : ∀ k, 0 ≤ k := fun _ ↦ Nat.zero_le _
    let hq : ∀ k, 0 ≤ k := fun _ ↦ Nat.zero_le _
    IsHyperreducedTRSeq ce5P ce5UStar 0 1 (1 / 4) (1 / 2) 1 (1 / 4) (3 / 4)
      (24 : ℝ) 1 1 1 1 1 1 1 elemVol ce5Rcal Xi ce5Mu ce5CheckMu ce5Delta ce5RhoRatio
      (fun _ ↦ 0) (fun _ ↦ 0) hp hq ce5YHatStar ce5LamHatStar ce5DyHatStar ce5YTildeStar
      ce5Deltas ce5Rho := by
  intro elemVol Xi hp hq
  obtain ⟨hres, hside, hal, _⟩ := ce5P_hdm_formulas
  have hF_eq : ∀ ν, reducedAugLag ce5P ce5UStar ν 0 1 = ν 0 := fun ν ↦ by
    rw [reducedAugLag_def, hal]; simp [ce5UStar]
  have hlu : ∀ i : Fin 1, ce5P.μl i ≤ ce5P.μu i := fun _ ↦ by norm_num [ce5P]
  have hbox : Optimization.euclideanBox ce5P.μl ce5P.μu ⊆ ce5P.Dcal := fun μ hμ ↦ by
    rw [Optimization.mem_euclideanBox_iff] at hμ
    rw [Metric.mem_ball, dist_zero_right, ce5_norm_fin1]
    have h0 := hμ 0; dsimp [ce5P] at h0; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have heqp_tol : ∀ k, EqpTolCond 24 1 1 1 1 1 1 1
      ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ (ce5Delta k) (ce5Deltas k) := by
    intro k
    obtain ⟨_, hd_pos, hd_le, hmu_pos, _, _, _, hrp_pos, hrp_le, hlga_pos, hlga_le⟩ :=
      ce5_step_bounds k
    have hcrit := (ce5M_formula k).2.2.2
    have hmin : min ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ (ce5Delta k) = ce5Delta k := by
      rw [hcrit]; exact min_eq_right (by linarith)
    rw [eqpTolCond_iff, hmin]
    refine ⟨(EqpTolerances.nonneg_iff _).mpr
        ⟨by norm_num [ce5Deltas], hrp_pos.le, le_rfl, hlga_pos.le, le_rfl, le_rfl, le_rfl,
          by norm_num [ce5Deltas], by norm_num [ce5Deltas]⟩,
      by norm_num [ce5Deltas], by norm_num [ce5Deltas], by norm_num [ce5Deltas],
      hrp_le.trans (by linarith), by dsimp [ce5Deltas]; linarith,
      by dsimp [ce5Deltas]; linarith, by dsimp [ce5Deltas]; linarith,
      by dsimp [ce5Deltas]; linarith, by dsimp [ce5Deltas]; linarith⟩
  have hfeas_all : ∀ k, ce5Rho k ∈ eqpConstraintIntersection ce5P (ce5Phi k) (Xi k)
      (ce5YHatStar k) (ce5LamHatStar k) (ce5DyHatStar k) 0 1 1 elemVol (ce5Deltas k) := by
    intro k
    obtain ⟨_, hd_pos, _, hmu_pos, hmu_le, hS_neg, hN_ge, hrp_pos, _, hlga_pos, hlga_le⟩ :=
      ce5_step_bounds k
    obtain ⟨hn_y1, _, hlinf_dim, hphi⟩ := ce5Y1_props k
    obtain ⟨heqp_res, heqp_side, _, hrom_res⟩ := ce5P_eqp_formulas k
    have hN_pos : 0 < ce5N k := by linarith
    have hrom_res0 : romResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) (ce5Mu k) = 0 := by
      rw [hrom_res, ce5YHatStar]
    have hlam_eq : ce5LamHatStar k (ce5Mu k) = ce5N k • ce5Y1 k := by
      dsimp [ce5LamHatStar]
      have hsq : ce5N k ^ 2 = 1 + ce5S k ^ 2 := by
        dsimp [ce5N]; rw [ce5_norm_fin2, Real.sq_sqrt (by positivity)]; simp [ce5V]
      congr 1; rw [show ce5S k = -48 * ce5Mu k 0 from rfl] at hsq ⊢
      field_simp [hN_pos.ne']
      rw [hsq]; ring
    have hgrad_diff : ∀ ρ : E(2),
        ((InnerProductSpace.toDual ℝ E(1)).symm
          (romGradReconstructLagrangian ce5P (ce5Phi k) (ce5LamHatStar k (ce5Mu k))
              (ce5YHatStar k (ce5Mu k)) (ce5Mu k) 0 -
            eqpGradReconstructLagrangian ce5P (ce5Phi k) (ce5LamHatStar k (ce5Mu k))
              (ce5YHatStar k (ce5Mu k)) (ce5Mu k) ρ 0)) = (1 - ρ 0) • ce5OneVec := fun ρ ↦ by
      have hrom_q : (fun ν ↦ romQoi ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν) =
          ⇑(ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
        rw [romQoi_def, qoi_def, Fin.sum_univ_two]
        simp [ce5P, ce5YHatStar, elemState_def, ce5_matToCLM_one, ce5_coordCLM_apply]
      have heqp_q : (fun ν ↦ eqpQoi ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν ρ) =
          ⇑(ρ 0 • ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
        rw [eqpQoi_def, Fin.sum_univ_two]
        simp [ce5P, ce5YHatStar, ce5_coordCLM_apply]
      have hrom_side : (fun ν ↦ romSideConstraint ce5P (ce5Phi k)
          (ce5YHatStar k (ce5Mu k)) ν) = fun _ ↦ 0 :=
        funext fun ν ↦ by rw [romSideConstraint_def, hside]; rfl
      have hrom_rc : (fun ν ↦ romResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν) =
          fun _ ↦ 0 :=
        funext fun ν ↦ by rw [hrom_res]; rfl
      have heqp_rc : (fun ν ↦ eqpResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν ρ) =
          fun _ ↦ ((ρ 0 - ρ 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k := funext fun ν ↦ by
        rw [heqp_res]; simp [ce5YHatStar]
      rw [romGradReconstructLagrangian_def, eqpGradReconstructLagrangian_def, hrom_q, heqp_q,
        hrom_side, funext (heqp_side ρ _), hrom_rc, heqp_rc]
      simp only [ContinuousLinearMap.fderiv, map_zero, ContinuousLinearMap.comp_zero,
        ce5_fderiv_const_zero, sub_zero]
      apply ce5_fin1_ext
      have h0 : ((InnerProductSpace.toDual ℝ E(1)).symm
          (ce5CoordCLM (0 : Fin 1) - ρ 0 • ce5CoordCLM (0 : Fin 1))) 0 =
          ⟪(InnerProductSpace.toDual ℝ E(1)).symm
            (ce5CoordCLM (0 : Fin 1) - ρ 0 • ce5CoordCLM (0 : Fin 1)), ce5OneVec⟫_ℝ := by
        rw [ce5_inner_fin1]; simp
      rw [h0, InnerProductSpace.toDual_symm_apply]
      simp [ce5_coordCLM_apply]
    rw [eqpConstraintIntersection_def]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_eqpDomainVolSet_iff, Fin.sum_univ_two]
      have h1 : ce5Rho k 1 = 0 := rfl
      simp [elemVol, h1, ce5Deltas]
    · rw [mem_eqpPrimalResSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      rw [hrom_res0, heqp_res (ce5Rho k) (ce5YHatStar k (ce5Mu k)) (ce5Mu k)]
      have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
      have h1 : ce5Rho k 1 = 0 := rfl
      simp only [ce5YHatStar, map_zero, zero_add, zero_sub, ← neg_smul,
        hlinf_dim, norm_smul, Real.norm_eq_abs, hn_y1, mul_one, abs_neg, h0, h1, sub_zero]
      have hnum : |((1 - (ce5Deltas k).δlga) * ce5S k / (24 * ce5N k))| ≤
          2 * ce5Mu k 0 / ce5N k := by
        rw [show ce5S k = -48 * ce5Mu k 0 from rfl, abs_div, abs_mul, abs_mul, abs_neg, abs_mul,
          abs_of_pos (by linarith), abs_of_pos (by norm_num : (0 : ℝ) < 48), abs_of_pos hmu_pos,
          abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_pos hN_pos]
        rw [div_le_div_iff₀ (by positivity) hN_pos]
        linarith [mul_pos (mul_pos hlga_pos hmu_pos) hN_pos]
      exact hnum
    · rw [mem_eqpLagAdjResSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      rw [romAdjointLagrangian_def, eqpAdjointLagrangian_def]
      have hphi_elem : ∀ e : Fin 2, romElemBasis ce5P (ce5Phi k) e = ce5Phi k :=
        fun e ↦ by rw [romElemBasis_def]; simp [ce5P]
      have hrom_adj : (fderiv ℝ (fun w ↦ romResidual ce5P (ce5Phi k) w (ce5Mu k)) 0).adjoint
          (ce5LamHatStar k (ce5Mu k)) -
          gradient (fun w ↦ romQoi ce5P (ce5Phi k) w (ce5Mu k)) 0 = 0 := by
        have hq : (fun w ↦ romQoi ce5P (ce5Phi k) w (ce5Mu k)) =
            fun w ↦ ⟪ce5N k • ce5Y1 k, w⟫_ℝ + ce5Mu k 0 := funext fun w ↦ by
          rw [romQoi_def, qoi_def, Fin.sum_univ_two, hphi w]
          simp only [ce5P, elemState_def, Matrix.transpose_one, ce5_matToCLM_one,
            ContinuousLinearMap.id_apply, Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.smul_apply,
            smul_eq_mul, ce5V, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            mul_one, real_inner_smul_left]
          have hsq : ce5N k ^ 2 = 1 + ce5S k ^ 2 := by
            dsimp [ce5N]; rw [ce5_norm_fin2, Real.sq_sqrt (by positivity)]; simp [ce5V]
          rw [show ce5S k = -48 * ce5Mu k 0 from rfl] at hsq ⊢
          field_simp [hN_pos.ne']
          rw [show ce5N k * (⟪ce5Y1 k, w⟫_ℝ * ce5N k + ce5Mu k 0) =
              ⟪ce5Y1 k, w⟫_ℝ * ce5N k ^ 2 + ce5N k * ce5Mu k 0 by ring, hsq]
          ring
        have hg_eq : gradient (fun w ↦ romQoi ce5P (ce5Phi k) w (ce5Mu k)) 0 =
            ce5N k • ce5Y1 k := by
          rw [hq]
          exact (hasGradientAt_iff_hasFDerivAt.mpr
            ((innerSL ℝ (ce5N k • ce5Y1 k)).hasFDerivAt.add_const (ce5Mu k 0))).gradient
        rw [show (fun w ↦ romResidual ce5P (ce5Phi k) w (ce5Mu k)) =
            ContinuousLinearMap.id ℝ E(ce5Dim k) from funext fun w ↦ hrom_res w (ce5Mu k),
          ContinuousLinearMap.fderiv, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
          hg_eq, hlam_eq, sub_self]
      have heqp_adj :
          (fderiv ℝ (fun w ↦ eqpResidual ce5P (ce5Phi k) w (ce5Mu k) (ce5Rho k)) 0).adjoint
            (ce5LamHatStar k (ce5Mu k)) -
            gradient (fun w ↦ eqpQoi ce5P (ce5Phi k) w (ce5Mu k) (ce5Rho k)) 0 = 0 := by
        have hr_d : (fun w ↦ eqpResidual ce5P (ce5Phi k) w (ce5Mu k) (ce5Rho k)) =
            fun w ↦ ((ce5Rho k 0 * ce5S k ^ 2 / ce5N k ^ 2) •
              ContinuousLinearMap.id ℝ E(ce5Dim k)) w +
              ((ce5Rho k 0 * ce5S k / (24 * ce5N k)) • ce5Y1 k) := funext fun w ↦ by
          rw [heqp_res]; have h1 : ce5Rho k 1 = 0 := rfl; simp [h1]
        have hq : (fun w ↦ eqpQoi ce5P (ce5Phi k) w (ce5Mu k) (ce5Rho k)) =
            fun w ↦ ⟪(ce5Rho k 0 * ce5S k ^ 2 / ce5N k) • ce5Y1 k, w⟫_ℝ +
              ce5Rho k 0 * ce5Mu k 0 := funext fun w ↦ by
          rw [eqpQoi_def, Fin.sum_univ_two, hphi_elem, hphi_elem, hphi w]
          have h1 : ce5Rho k 1 = 0 := rfl
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero, h1, zero_mul, add_zero, ce5P,
            PiLp.smul_apply, smul_eq_mul, ce5V, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            real_inner_smul_left]
          rw [show ce5S k = -48 * ce5Mu k 0 from rfl]; ring
        have hg_eq : gradient (fun w ↦ eqpQoi ce5P (ce5Phi k) w (ce5Mu k) (ce5Rho k)) 0 =
            (ce5Rho k 0 * ce5S k ^ 2 / ce5N k) • ce5Y1 k := by
          rw [hq]
          exact (hasGradientAt_iff_hasFDerivAt.mpr
            (((innerSL ℝ ((ce5Rho k 0 * ce5S k ^ 2 / ce5N k) • ce5Y1 k)).hasFDerivAt).add_const
              (ce5Rho k 0 * ce5Mu k 0))).gradient
        rw [hr_d, ce5_fderiv_clm_add_const, hg_eq, hlam_eq,
          ContinuousLinearMap.adjoint.map_smulₛₗ,
          show (starRingEnd ℝ) (ce5Rho k 0 * ce5S k ^ 2 / ce5N k ^ 2) =
            ce5Rho k 0 * ce5S k ^ 2 / ce5N k ^ 2 from by simp,
          ContinuousLinearMap.adjoint_id, smul_apply,
          ContinuousLinearMap.id_apply, smul_smul,
          show (ce5Rho k 0 * ce5S k ^ 2 / ce5N k ^ 2) * ce5N k =
            ce5Rho k 0 * ce5S k ^ 2 / ce5N k by field_simp [hN_pos.ne'], sub_self]
      have hrc0 : (fun w ↦ romSideConstraint ce5P (ce5Phi k) w (ce5Mu k)) = 0 := funext fun w ↦ by
        rw [romSideConstraint_def, hside]; rfl
      rw [ce5YHatStar, hrom_adj, hrc0, funext fun w ↦ heqp_side (ce5Rho k) w (ce5Mu k)]
      simp only [ContinuousLinearMap.fderiv, map_zero, add_zero]
      rw [heqp_adj]
      simp [ce5Deltas]
    · rw [mem_eqpLagGradSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      rw [hgrad_diff, show 1 - ce5Rho k 0 = (ce5Deltas k).δlga by simp [ce5Rho],
        linfVecNorm_le_iff hlga_pos.le]
      intro i
      have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
      obtain rfl : i = 0 := Fin.ext hi
      simp [ce5OneVec, abs_of_pos hlga_pos]
    · rw [mem_eqpConstraintSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      rw [romSideConstraint_def, hside, heqp_side]; simp [ce5Deltas]
    · rw [mem_eqpDcdmuSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      simp_rw [romSideConstraint_def, hside, heqp_side]; simp [ce5Deltas]
    · rw [mem_eqpDcdySet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      simp_rw [romSideConstraint_def, hside, heqp_side]; simp [ce5Deltas]
    · rw [mem_eqpSensResSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      have hr0 : (fun ν ↦ romResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν) = fun _ ↦ 0 :=
        funext fun ν ↦ by rw [hrom_res]; simp [ce5YHatStar]
      have he0 : (fun ν ↦ eqpResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν (ce5Rho k)) =
          fun _ ↦ eqpResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) (ce5Mu k) (ce5Rho k) :=
        funext fun ν ↦ by simp_rw [heqp_res]
      rw [romSensResidual_def, eqpSensResidual_def, ce5DyHatStar, hr0, he0,
        ce5_fderiv_const_zero, ce5_fderiv_const_zero]
      simp [ce5Deltas]
    · rw [mem_eqpLagQoiSet_iff]; intro ν hν; rw [mem_singleton_iff.mp hν]
      rw [romAugLagLagrangian_def, eqpAugLagLagrangian_def, augLagLagrangian_def, qoi_def,
        eqpQoi_def, hside, heqp_side, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
      have h1 : ce5Rho k 1 = 0 := rfl
      simp only [ce5YHatStar, elemState_def, map_zero, PiLp.zero_apply, mul_zero, sub_zero,
        inner_zero_right, ce5P, Fin.isValue, ↓reduceIte, one_ne_zero, one_mul, add_zero, h0, h1]
      have hval : |(ce5Mu k 0 - (1 - (ce5Deltas k).δlga) * ce5Mu k 0)| =
          (ce5Deltas k).δlga * ce5Mu k 0 := by
        rw [show ce5Mu k 0 - (1 - (ce5Deltas k).δlga) * ce5Mu k 0 = (ce5Deltas k).δlga * ce5Mu k 0
          by ring, abs_of_pos (mul_pos hlga_pos hmu_pos)]
      rw [hval]; change (ce5Deltas k).δlga * ce5Mu k 0 ≤ 1; nlinarith
  have hopt : ∀ k, IsEqpOptimalWeights ce5P (ce5Phi k) (Xi k) (ce5YHatStar k)
      (ce5LamHatStar k) (ce5DyHatStar k) 0 1 1 elemVol (ce5Deltas k) (ce5Rho k) := by
    intro k
    have hfeas : ce5Rho k ∈ eqpFeasibleWeights ce5P (ce5Phi k) (Xi k) (ce5YHatStar k)
        (ce5LamHatStar k) (ce5DyHatStar k) 0 1 1 elemVol (ce5Deltas k) := by
      rw [eqpFeasibleWeights_def, Set.mem_inter_iff, mem_eqpNonnegSet_iff]
      refine ⟨fun e ↦ ?_, hfeas_all k⟩
      fin_cases e
      · change 0 ≤ 1 - (ce5Deltas k).δlga; linarith [(ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2]
      · exact le_rfl
    rw [isEqpOptimalWeights_iff]
    refine ⟨hfeas, fun ρ' hρ' ↦ ?_⟩
    rw [eqpFeasibleWeights_def, Set.mem_inter_iff, mem_eqpNonnegSet_iff] at hρ'
    have h0_ge : 1 - (ce5Deltas k).δlga ≤ ρ' 0 := by
      have hρ'_int := hρ'.2
      rw [eqpConstraintIntersection_def] at hρ'_int
      rcases hρ'_int with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, h_lga⟩, _⟩, _⟩, _⟩, _⟩, _⟩
      have h_lga0 := (mem_eqpLagGradSet_iff ce5P (ce5Phi k) {ce5Mu k} (ce5YHatStar k)).mp
        h_lga (ce5Mu k) (mem_singleton _)
      have hrom_q : (fun ν ↦ romQoi ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν) =
          ⇑(ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
        rw [romQoi_def, qoi_def, Fin.sum_univ_two]
        simp [ce5P, ce5YHatStar, elemState_def, ce5_matToCLM_one, ce5_coordCLM_apply]
      have heqp_q : (fun ν ↦ eqpQoi ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν ρ') =
          ⇑(ρ' 0 • ce5CoordCLM (0 : Fin 1)) := funext fun ν ↦ by
        rw [eqpQoi_def, Fin.sum_univ_two]
        simp [ce5P, ce5YHatStar, ce5_coordCLM_apply]
      have hrom_side : (fun ν ↦ romSideConstraint ce5P (ce5Phi k)
          (ce5YHatStar k (ce5Mu k)) ν) = fun _ ↦ 0 :=
        funext fun ν ↦ by rw [romSideConstraint_def, hside]; rfl
      have heqp_side := ce5P_eqp_formulas k |>.2.1
      have hrom_rc : (fun ν ↦ romResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν) =
          fun _ ↦ 0 :=
        funext fun ν ↦ by rw [ce5P_eqp_formulas k |>.2.2.2]; rfl
      have heqp_rc : (fun ν ↦ eqpResidual ce5P (ce5Phi k) (ce5YHatStar k (ce5Mu k)) ν ρ') =
          fun _ ↦ ((ρ' 0 - ρ' 1) * ce5S k / (24 * ce5N k)) • ce5Y1 k := funext fun ν ↦ by
        rw [ce5P_eqp_formulas k |>.1]; simp [ce5YHatStar]
      rw [romGradReconstructLagrangian_def, eqpGradReconstructLagrangian_def, hrom_q, heqp_q,
        hrom_side, funext (heqp_side ρ' _), hrom_rc, heqp_rc] at h_lga0
      simp only [ContinuousLinearMap.fderiv, map_zero, ContinuousLinearMap.comp_zero,
        ce5_fderiv_const_zero, sub_zero] at h_lga0
      have hdual : (InnerProductSpace.toDual ℝ E(1)).symm
          (ce5CoordCLM (0 : Fin 1) - ρ' 0 • ce5CoordCLM (0 : Fin 1)) = (1 - ρ' 0) • ce5OneVec := by
        apply ce5_fin1_ext
        have h0 : ((InnerProductSpace.toDual ℝ E(1)).symm
            (ce5CoordCLM (0 : Fin 1) - ρ' 0 • ce5CoordCLM (0 : Fin 1))) 0 =
            ⟪(InnerProductSpace.toDual ℝ E(1)).symm
              (ce5CoordCLM (0 : Fin 1) - ρ' 0 • ce5CoordCLM (0 : Fin 1)), ce5OneVec⟫_ℝ := by
          rw [ce5_inner_fin1]; simp
        rw [h0, InnerProductSpace.toDual_symm_apply]
        simp [ce5_coordCLM_apply]
      rw [hdual, linfVecNorm_le_iff (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.1.le] at h_lga0
      have h0_abs := abs_le.mp (by simpa [ce5OneVec, Real.norm_eq_abs] using h_lga0 0)
      linarith
    have h1_ge : 0 ≤ ρ' 1 := hρ'.1 1
    change ∑ e : Fin 2, ce5Rho k e ≤ ∑ e : Fin 2, ρ' e
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ce5Rho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hstep_cauchy : ∀ k, ce5M k (ce5CheckMu k) ≤
      ce5M k (generalizedCauchyPoint ce5P.μl ce5P.μu (ce5Mu k) (ce5Delta k)
        (gradient (ce5M k) (ce5Mu k)) (Optimization.gradHessian (ce5M k) (ce5Mu k))) := by
    intro k
    have hmem_tr := generalizedCauchyPoint_mem_trustRegionSet
      (μl := ce5P.μl) (μu := ce5P.μu) (μk := ce5Mu k)
      (by rw [Optimization.mem_euclideanBox_iff]; intro i
          have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
          obtain rfl : i = 0 := Fin.ext hi; dsimp [ce5P]
          exact ⟨by linarith [(ce5_step_bounds k).2.2.2.1], (ce5_step_bounds k).2.2.2.2.1⟩)
      (ce5_step_bounds k).2.1.le (gradient (ce5M k) (ce5Mu k))
      (Optimization.gradHessian (ce5M k) (ce5Mu k))
    have hdist : ‖generalizedCauchyPoint ce5P.μl ce5P.μu (ce5Mu k) (ce5Delta k)
        (gradient (ce5M k) (ce5Mu k)) (Optimization.gradHessian (ce5M k) (ce5Mu k)) -
        ce5Mu k‖ ≤ ce5Delta k := by
      simpa [dist_eq_norm] using (mem_trustRegionSet_iff.mp hmem_tr).2
    have hcoord_le : ce5CheckMu k 0 ≤
        (generalizedCauchyPoint ce5P.μl ce5P.μu (ce5Mu k) (ce5Delta k)
          (gradient (ce5M k) (ce5Mu k)) (Optimization.gradHessian (ce5M k) (ce5Mu k))) 0 := by
      have h0 := (PiLp.norm_apply_le _ 0).trans hdist
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h0
      have hsub := (abs_le.mp h0).1
      have hcheck : ce5CheckMu k 0 = ce5Mu k 0 - ce5Delta k := by
        dsimp [ce5CheckMu, ce5Mu, ce5Delta]; rw [pow_succ']; ring
      linarith
    have hM := (ce5M_formula k).1
    have hcoeff : 0 < 3 * (1 - (ce5Deltas k).δlga) := by
      linarith [(ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2]
    rw [hM, hM]
    exact mul_le_mul_of_nonneg_left hcoord_le hcoeff.le
  have hratio_bounds : ∀ k, 1 / 4 ≤ ce5RhoRatio k ∧ ce5RhoRatio k < 3 / 4 := by
    intro k
    have hM := (ce5M_formula k).1
    have hcheck : ce5CheckMu k 0 = ce5Mu k 0 - ce5Delta k := by
      dsimp [ce5CheckMu, ce5Mu, ce5Delta]; rw [pow_succ']; ring
    have hd_pos := (ce5_step_bounds k).2.1
    have hlga_pos := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.1
    have hlga_le := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
    have hcoeff_pos : 0 < 3 * (1 - (ce5Deltas k).δlga) := by linarith
    have hdiff_M : ce5M k (ce5Mu k) - ce5M k (ce5CheckMu k) =
        3 * (1 - (ce5Deltas k).δlga) * ce5Delta k := by
      rw [hM, hM, hcheck]; ring
    have hpred_pos : 0 < ce5M k (ce5Mu k) - ce5M k (ce5CheckMu k) := by
      rw [hdiff_M]; exact mul_pos hcoeff_pos hd_pos
    have hdiff_F : reducedAugLag ce5P ce5UStar (ce5Mu k) 0 1 -
        reducedAugLag ce5P ce5UStar (ce5CheckMu k) 0 1 = ce5Delta k := by
      rw [hF_eq, hF_eq, hcheck]; ring
    have hratio : ce5RhoRatio k = (3 * (1 - (ce5Deltas k).δlga))⁻¹ := by
      rw [ce5RhoRatio]
      split_ifs
      rw [hdiff_F, hdiff_M]; field_simp [hd_pos.ne', hcoeff_pos.ne']
    rw [hratio]
    constructor
    · rw [le_inv_comm₀ (by norm_num) hcoeff_pos]; linarith
    · rw [inv_lt_comm₀ hcoeff_pos (by norm_num)]; linarith
  exact {
    τ_pos := one_pos
    κhat_pos := by norm_num
    κ₁_pos := one_pos, κ₂_pos := one_pos, κ₃_pos := one_pos
    κ₄_pos := one_pos, κ₅_pos := one_pos, κ₆_pos := one_pos
    Xi_sub := fun k _ hν ↦ hbox (by
      rw [mem_singleton_iff.mp hν, Optimization.mem_euclideanBox_iff]
      intro i
      have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
      obtain rfl : i = 0 := Fin.ext hi; dsimp [ce5P]
      exact ⟨by linarith [(ce5_step_bounds k).2.2.2.1], (ce5_step_bounds k).2.2.2.2.1⟩)
    μ_mem_Xi := fun _ ↦ mem_singleton _
    allOnes_mem_Rcal := Or.inl rfl
    ρ_mem_Rcal := fun k ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hfeas_all k⟩)
    eqp_tol_cond := heqp_tol
    eqp_weights_opt := hopt
    step_cauchy := hstep_cauchy
    tr_seq := {
      γ₁_pos := by norm_num, γ₁_le_γ₂ := by norm_num, γ₂_lt_one := by norm_num
      Δmax_pos := one_pos
      η₁_pos := by norm_num, η₁_lt_η₂ := by norm_num, η₂_lt_one := by norm_num
      bounds_le := hlu
      box_subset_Dcal := hbox
      isOpen_Dcal := Metric.isOpen_ball
      μ_mem := fun k ↦ by
        rw [Optimization.mem_euclideanBox_iff]
        intro i
        have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
        obtain rfl : i = 0 := Fin.ext hi; dsimp [ce5P]
        exact ⟨by linarith [(ce5_step_bounds k).2.2.2.1], (ce5_step_bounds k).2.2.2.2.1⟩
      checkμ_mem := fun k ↦ by
        rw [mem_trustRegionSet_iff, Optimization.mem_euclideanBox_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · have hi : (i : ℕ) = 0 := by have h := i.isLt; change (i : ℕ) < 1 at h; omega
          obtain rfl : i = 0 := Fin.ext hi; dsimp [ce5P, ce5CheckMu]
          exact ⟨by linarith [(ce5_step_bounds (k + 1)).2.2.2.1],
            (ce5_step_bounds (k + 1)).2.2.2.2.1⟩
        · rw [dist_eq_norm, ce5_norm_fin1]
          have hcheck : ce5CheckMu k 0 - ce5Mu k 0 = -ce5Delta k := by
            dsimp [ce5CheckMu, ce5Mu, ce5Delta]; rw [pow_succ']; ring
          rw [PiLp.sub_apply, hcheck, abs_neg, abs_of_pos (ce5_step_bounds k).2.1]
      Δ_zero_pos := by unfold ce5Delta; positivity
      Δ_zero_le := by unfold ce5Delta; norm_num
      reduRatio_eq := fun _ ↦ rfl
      step_accept := fun _ _ ↦ rfl
      step_reject := fun k hk ↦ absurd (hratio_bounds k).1 (not_le.mpr hk)
      radius_shrink := fun k hk ↦ absurd (hratio_bounds k).1 (not_le.mpr hk)
      radius_keep := fun k _ ↦ by
        have heq : ce5Delta (k + 1) = (1 / 2 : ℝ) * ce5Delta k := by
          unfold ce5Delta; rw [pow_succ']
        rw [heq]; exact ⟨le_rfl, by linarith [(ce5_step_bounds k).2.1]⟩
      radius_expand := fun k hk ↦ absurd hk (not_le.mpr (hratio_bounds k).2) } }

private lemma ce5_paramDeriv_const_zero {d Nμ : ℕ} (D : Set E(Nμ)) (S : Set E(d))
    (R : E(d) → E(Nμ) → E(d)) (hR : ∀ x, ∃ c, ∀ ν, R x ν = c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ S, ∀ μ ∈ D, ‖fderiv ℝ (fun ν ↦ R x ν) μ‖ ≤ M :=
  ⟨0, le_rfl, fun x _ μ _ ↦ by
    obtain ⟨c, hc⟩ := hR x
    rw [show (fun ν ↦ R x ν) = fun _ ↦ c from funext hc, ce5_fderiv_const_zero, norm_zero]⟩

private lemma ce5_eqpJacobianAvg_of_linear {P : ParametricHDM} {n : ℕ}
    (Phi : Matrix (Fin P.Nu) (Fin n) ℝ) (ρ : E(P.Ne))
    (A : E(n) →L[ℝ] E(n)) (b : E(P.Nμ) → E(n))
    (hr : ∀ y μ, eqpResidual P Phi y μ ρ = A y + b μ) (y₁ y₂ : E(n)) (μ : E(P.Nμ)) :
    eqpJacobianAvg P Phi y₁ y₂ μ ρ = A := by
  rw [eqpJacobianAvg_def]
  simp_rw [show ∀ w, fderiv ℝ (fun v ↦ eqpResidual P Phi v μ ρ) w = A from fun w ↦ by
    rw [show (fun v ↦ eqpResidual P Phi v μ ρ) = fun v ↦ A v + b μ from funext fun v ↦ hr v μ,
      ce5_fderiv_clm_add_const]]
  simp

theorem ce5_pointwise_AR_counterexample :
    ∃ (P : ParametricHDM) (uStar : E(P.Nμ) → E(P.Nu)) (θ : E(P.Nc)) (τ : ℝ)
      (γ₁ γ₂ Δmax η₁ η₂ κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆ domainVol : ℝ)
      (elemVol : Fin P.Ne → ℝ) (Rcal : Set E(P.Ne)) (Xi : ℕ → Set E(P.Nμ))
      (μSeq checkμSeq : ℕ → E(P.Nμ)) (ΔSeq ϱSeq : ℕ → ℝ) (p q : ℕ → ℕ)
      (hp : ∀ k, p k ≤ k) (hq : ∀ k, q k ≤ k)
      (yHatStar lamHatStar : ∀ k, E(P.Nμ) →
        E(reducedBasisDim P uStar μSeq θ τ k (hp k) (hq k)))
      (dyHatStar : ∀ k, E(P.Nμ) →
        (E(P.Nμ) →L[ℝ] E(reducedBasisDim P uStar μSeq θ τ k (hp k) (hq k))))
      (yTildeStar : ∀ k, E(P.Ne) → E(P.Nμ) →
        E(reducedBasisDim P uStar μSeq θ τ k (hp k) (hq k)))
      (δSeq : ℕ → EqpTolerances) (ρSeq : ℕ → E(P.Ne))
      (Ucal : Set E(P.Nu))
      (Ycal : ∀ k, Set E(reducedBasisDim P uStar μSeq θ τ k (hp k) (hq k))),
      0 < P.Nu ∧ 0 < P.Nμ ∧ 0 < P.Nc ∧ 0 < P.Ne ∧
      IsOpen Ucal ∧ Convex ℝ Ucal ∧ Bornology.IsBounded Ucal ∧
      (∀ k, IsOpen (Ycal k) ∧ Convex ℝ (Ycal k) ∧ Bornology.IsBounded (Ycal k)) ∧
      IsHyperreducedTRSeq P uStar θ τ γ₁ γ₂ Δmax η₁ η₂ κhat κ₁ κ₂ κ₃ κ₄ κ₅ κ₆
        domainVol elemVol Rcal Xi μSeq checkμSeq ΔSeq ϱSeq p q hp hq yHatStar lamHatStar
        dyHatStar yTildeStar δSeq ρSeq ∧
      (∀ k, (δSeq k).δdv = (δSeq 0).δdv ∧ (δSeq k).δlq = (δSeq 0).δlq ∧
        (δSeq k).δrs = (δSeq 0).δrs) ∧
      (∀ k, eqpConstraintIntersection P
        (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))
        (Xi k) (yHatStar k) (lamHatStar k) (dyHatStar k) θ τ domainVol elemVol (δSeq k) ⊆ Rcal) ∧
      ContDiffOn ℝ 2 (fun ν ↦ reducedAugLag P uStar ν θ τ) P.Dcal ∧
      BddBelow ((fun ν ↦ reducedAugLag P uStar ν θ τ) ''
        Optimization.euclideanBox P.μl P.μu) ∧
      (∃ ζ₁ > 0, ∃ ζ₂ > 1,
        (∀ x ∈ P.Dcal, ‖Optimization.gradHessian (fun ν ↦ reducedAugLag P uStar ν θ τ) x‖ ≤ ζ₁) ∧
        (∀ k, ‖Optimization.gradHessian (fun ν ↦ eqpReducedAugLag P
          (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))
          (yTildeStar k (ρSeq k)) ν (ρSeq k) θ τ) (μSeq k)‖ ≤ ζ₂ - 1)) ∧
      HdmRegularity P Ucal θ τ uStar ∧ HdmParamDerivBounded P Ucal ∧
      DifferentiableOn ℝ uStar P.Dcal ∧ (∀ ν ∈ P.Dcal, uStar ν ∈ Ucal) ∧
      (∀ k, EqpRegularity P (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))
        Rcal (Ycal k) θ τ (yTildeStar k)) ∧
      (∀ k, ∀ ρ ∈ Rcal, EqpParamDerivBounded P
        (reducedBasis P uStar μSeq θ τ k (hp k) (hq k)) (Ycal k) ρ) ∧
      (∀ k, ∀ ρ ∈ Rcal, DifferentiableOn ℝ (yTildeStar k ρ) P.Dcal) ∧
      (∀ k, IsUniqueRomPrimalSol P
        (reducedBasis P uStar μSeq θ τ k (hp k) (hq k)) (yHatStar k)) ∧
      (∀ k, ∀ ν ∈ Xi k, romAdjointResidual P
        (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))
        (lamHatStar k ν) (yHatStar k ν) ν θ τ = 0) ∧
      (∀ k, ∀ ν ∈ Xi k, yHatStar k ν ∈ Ycal k) ∧
      (∀ k, ∀ ρ ∈ Rcal, ∀ ν ∈ P.Dcal, yTildeStar k ρ ν ∈ Ycal k) ∧
      (∀ k, uStar (μSeq k) ∈
        romBasisRange (reducedBasis P uStar μSeq θ τ k (hp k) (hq k)) ∧
        adjointSolOfInvertible P (uStar (μSeq k)) (μSeq k) θ τ ∈
          romBasisRange (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))) ∧
      ¬ UniformEqpBounds P θ τ
        (fun k ↦ reducedBasis P uStar μSeq θ τ k (hp k) (hq k)) Ycal ρSeq ∧
      (let F := fun ν ↦ reducedAugLag P uStar ν θ τ
       let m := fun k ↦ hyperreducedQuadModel P
         (reducedBasis P uStar μSeq θ τ k (hp k) (hq k))
         (yTildeStar k (ρSeq k)) (μSeq k) (ρSeq k) θ τ
       (¬ ∃ ξ > 0, ∀ k, ‖gradient (m k) (μSeq k) - gradient F (μSeq k)‖ ≤
         ξ * min ‖critMeasure (m k) P.μl P.μu (μSeq k)‖ (ΔSeq k)) ∧
       Filter.liminf (fun k ↦ ‖critMeasure F P.μl P.μu (μSeq k)‖) Filter.atTop ≠ 0) := by
  let Ucal : Set E(2) := Metric.ball 0 2
  let R_k : ℕ → ℝ := fun k ↦ |ce5S k|⁻¹ * ce5N k + 1
  let Ycal : ∀ k, Set E(ce5Dim k) := fun k ↦ Metric.ball 0 (R_k k)
  let elemVol : Fin 2 → ℝ := fun e ↦ if e = 0 then 0 else 1
  let Xi : ℕ → Set E(1) := fun k ↦ {ce5Mu k}
  let hp : ∀ k, 0 ≤ k := fun _ ↦ Nat.zero_le _
  let hq : ∀ k, 0 ≤ k := fun _ ↦ Nat.zero_le _
  obtain ⟨hres, hside, hal, _⟩ := ce5P_hdm_formulas
  have hF_eq : ∀ ν, reducedAugLag ce5P ce5UStar ν 0 1 = ν 0 := fun ν ↦ by
    rw [reducedAugLag_def, hal]; simp [ce5UStar]
  have hF_grad : ∀ x, gradient (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1) x = ce5OneVec :=
    fun x ↦ by rw [ce5_gradient_fin1_of_hasDerivAt hF_eq (hasDerivAt_id (x 0))]
  have hlu : ∀ i : Fin 1, ce5P.μl i ≤ ce5P.μu i := fun _ ↦ by norm_num [ce5P]
  have hχ_F : ∀ k, ‖critMeasure (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1)
      ce5P.μl ce5P.μu (ce5Mu k)‖ = 1 / 2 + ce5Mu k 0 := fun k ↦ by
    rw [critMeasure_def, ce5_norm_fin1, PiLp.sub_apply, (boxProj_apply_eq_cases hlu _ 0).1]
    · dsimp [ce5P]; rw [abs_of_neg (by linarith [(ce5_step_bounds k).2.2.2.1])]; ring
    · rw [hF_grad]; simp [ce5OneVec]; linarith [(ce5_step_bounds k).2.2.2.2.1]
  have hAH := ce5_hdmRegularity
  have hAR : ∀ k, EqpRegularity ce5P (ce5Phi k) ce5Rcal (Ycal k) 0 1 (ce5YTildeStar k) :=
    fun k ↦ ce5_eqpRegularity k
  have hB_eqp : ∀ k, ∀ ρ ∈ ce5Rcal, EqpParamDerivBounded ce5P (ce5Phi k) (Ycal k) ρ :=
    fun k ρ _ ↦ (eqpParamDerivBounded_iff ce5P (ce5Phi k) (Ycal k) ρ).mpr
      (ce5_paramDeriv_const_zero _ _ _ (fun y ↦ ⟨_, (ce5P_eqp_formulas k).1 ρ y⟩))
  have hseq := ce5_isHyperreducedTRSeq
  refine ⟨ce5P, ce5UStar, 0, 1, 1 / 4, 1 / 2, 1, 1 / 4, 3 / 4, 24, 1, 1, 1, 1, 1, 1, 1,
    elemVol, ce5Rcal, Xi, ce5Mu, ce5CheckMu, ce5Delta, ce5RhoRatio, (fun _ ↦ 0), (fun _ ↦ 0),
    hp, hq, ce5YHatStar, ce5LamHatStar, ce5DyHatStar, ce5YTildeStar, ce5Deltas, ce5Rho,
    Ucal, Ycal, by decide, by decide, by decide, by decide,
    Metric.isOpen_ball, convex_ball 0 2, Metric.isBounded_ball,
    fun k ↦ ⟨Metric.isOpen_ball, convex_ball 0 (R_k k), Metric.isBounded_ball⟩,
    hseq, fun _ ↦ ⟨rfl, rfl, rfl⟩,
    fun k ρ hρ ↦ Or.inr (Set.mem_iUnion.mpr ⟨k, hρ⟩),
    ?_, ?_, ?_, hAH,
    (hdmParamDerivBounded_iff ce5P Ucal).mpr
      (ce5_paramDeriv_const_zero _ _ _ (fun u ↦ ⟨_, hres u⟩)),
    differentiableOn_const _, ?_, hAR, hB_eqp, fun _ _ _ ↦ differentiableOn_const _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1) = ⇑(ce5CoordCLM (0 : Fin 1)) from
      funext hF_eq]
    exact (ce5CoordCLM (0 : Fin 1)).contDiff.contDiffOn
  · refine ⟨-1 / 2, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    change -1 / 2 ≤ reducedAugLag ce5P ce5UStar μ 0 1
    rw [hF_eq]; exact (Optimization.mem_euclideanBox_iff.mp hμ 0).1
  · refine ⟨1, one_pos, 2, one_lt_two, fun x _ ↦ ?_, fun k ↦ ?_⟩
    · rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
        (by rw [funext hF_grad]; exact hasFDerivAt_const ce5OneVec x), norm_zero]; norm_num
    · have heqp_al := (ce5P_eqp_formulas k).2.2.1
      have hS_ne : ce5S k ≠ 0 := (ce5_step_bounds k).2.2.2.2.2.1.ne
      have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
      have hn_y1 := (ce5Y1_props k).1
      have hρ0_pos : 0 < ce5Rho k 0 := by
        have hle := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
        change 0 < 1 - (ce5Deltas k).δlga; linarith
      have hy_val : ce5YTildeStar k (ce5Rho k) = fun _ ↦ (-(ce5N k / (24 * ce5S k))) • ce5Y1 k := by
        funext ν; dsimp only [ce5YTildeStar]; congr 1
        have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
        have h1 : ce5Rho k 1 = 0 := rfl
        rw [h0, h1, sub_zero, add_zero]
        have h0_ne : 1 - (ce5Deltas k).δlga ≠ 0 := h0 ▸ hρ0_pos.ne'
        field_simp [hS_ne, h0_ne]
      have hfT : ∀ ν, eqpReducedAugLag ce5P (ce5Phi k)
          (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1 =
          3 * (1 - (ce5Deltas k).δlga) * ν 0 := fun ν ↦ by
        rw [eqpReducedAugLag_def, heqp_al, hy_val]
        dsimp only
        have h0 : ce5Rho k 0 = 1 - (ce5Deltas k).δlga := rfl
        have h1 : ce5Rho k 1 = 0 := rfl
        rw [h0, h1, zero_div, zero_smul, inner_zero_left, add_zero, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, hn_y1]
        field_simp [hN_pos.ne', hS_ne]; ring
      have hg : gradient (fun ν ↦ eqpReducedAugLag ce5P (ce5Phi k)
          (ce5YTildeStar k (ce5Rho k)) ν (ce5Rho k) 0 1) =
          fun _ ↦ (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec := funext fun ν ↦ by
        have hd := ce5_hasDerivAt_const_mul_fn (3 * (1 - (ce5Deltas k).δlga)) (hasDerivAt_id (ν 0))
        rw [ce5_gradient_fin1_of_hasDerivAt hfT (by simpa using hd)]
        ext i; obtain rfl : i = 0 := Fin.ext (by omega); simp [ce5OneVec]
      rw [Optimization.gradHessian_eq_of_hasFDerivAt (H := 0)
        (by rw [hg]; exact hasFDerivAt_const _ _), norm_zero]
      norm_num
  · intro _ _; simp [Ucal, ce5UStar]
  · intro k; rw [isUniqueRomPrimalSol_iff]; intro μ _
    have hr := (ce5P_eqp_formulas k).2.2.2
    simp_rw [hr, ce5YHatStar]; exact ⟨trivial, fun _ hy ↦ hy⟩
  · intro k ν hν; rw [mem_singleton_iff.mp hν]
    have hr_cd : DifferentiableAt ℝ (fun u ↦ residual ce5P u (ce5Mu k))
        (matToCLM (ce5Phi k) (ce5YHatStar k (ce5Mu k))) := by
      rw [show (fun u ↦ residual ce5P u (ce5Mu k)) = fun u ↦
          ContinuousLinearMap.id ℝ E(2) u + 0 from funext fun u ↦ hres u (ce5Mu k)]
      exact ((ContinuousLinearMap.id ℝ E(2)).hasFDerivAt.add_const 0).differentiableAt
    have hl_cd : DifferentiableAt ℝ (fun u ↦ augLag ce5P u (ce5Mu k) 0 1)
        (matToCLM (ce5Phi k) (ce5YHatStar k (ce5Mu k))) := by
      rw [show (fun u ↦ augLag ce5P u (ce5Mu k) 0 1) = fun u ↦
          u 0 + (1 - 48 * u 1) * ce5Mu k 0 from funext fun u ↦ hal u (ce5Mu k)]
      exact ((ce5CoordCLM (0 : Fin 2)).hasFDerivAt.add
        (((hasFDerivAt_const (1 : ℝ) _).sub
          ((ce5CoordCLM (1 : Fin 2)).hasFDerivAt.const_mul 48)).mul_const
            (ce5Mu k 0))).differentiableAt
    rw [romAdjointResidual_eq_proj _ _ _ _ _ _ _ hr_cd hl_cd, ce5YHatStar, map_zero]
    have hlam : matToCLM (ce5Phi k) (ce5LamHatStar k (ce5Mu k)) = ce5V k := by
      have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
      have hlam_eq : ce5LamHatStar k (ce5Mu k) = ce5N k • ce5Y1 k := by
        dsimp [ce5LamHatStar]
        have hsq : ce5N k ^ 2 = 1 + ce5S k ^ 2 := by
          dsimp [ce5N]; rw [ce5_norm_fin2, Real.sq_sqrt (by positivity)]; simp [ce5V]
        congr 1; rw [show ce5S k = -48 * ce5Mu k 0 from rfl] at hsq ⊢
        field_simp [hN_pos.ne']; rw [hsq]; ring
      rw [hlam_eq, map_smul, (ce5Phi_orth k).2.2, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
    have hgrad_al : gradient (fun v ↦ augLag ce5P v (ce5Mu k) 0 1) 0 = ce5V k := by
      have hg : HasGradientAt (fun v ↦ augLag ce5P v (ce5Mu k) 0 1) (ce5V k) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt,
          show (fun v ↦ augLag ce5P v (ce5Mu k) 0 1) = fun v ↦
            ((ce5CoordCLM (0 : Fin 2) + (-48 * ce5Mu k 0) • ce5CoordCLM (1 : Fin 2)) v +
              ce5Mu k 0) from funext fun v ↦ by rw [hal]; simp [ce5_coordCLM_apply]; ring]
        refine ((ce5CoordCLM (0 : Fin 2) +
          (-48 * ce5Mu k 0) • ce5CoordCLM (1 : Fin 2)).hasFDerivAt.add_const
          (ce5Mu k 0)).congr_fderiv ?_
        ext w; simp [ce5_inner_fin2, ce5V, ce5S, ce5_coordCLM_apply]
      exact hg.gradient
    rw [hlam, adjointResidual_def, show (fun v ↦ residual ce5P v (ce5Mu k)) =
        fun v ↦ ContinuousLinearMap.id ℝ E(2) v + 0 from funext fun v ↦ hres v (ce5Mu k),
      ce5_fderiv_clm_add_const, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      hgrad_al, sub_self, map_zero]
  · intro k ν _; simp only [ce5YHatStar, Ycal, Metric.mem_ball, dist_zero_right, norm_zero]
    have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
    have hS_pos : 0 < |ce5S k| := abs_pos.mpr (ce5_step_bounds k).2.2.2.2.2.1.ne
    dsimp [R_k]; positivity
  · intro k ρ hρ ν _
    obtain ⟨h0_ge, h0_le, h1_ge, h1_le⟩ := ce5_elem_bounds_of_mem_Rcal hρ
    have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
    have hS_ne : ce5S k ≠ 0 := (ce5_step_bounds k).2.2.2.2.2.1.ne
    have hS_pos : 0 < |ce5S k| := abs_pos.mpr hS_ne
    have hden_ge : (47 / 48 : ℝ) * ce5S k ^ 2 ≤ ρ 0 * ce5S k ^ 2 + ρ 1 := by
      nlinarith [sq_pos_of_ne_zero hS_ne]
    have hden_pos : 0 < (24 : ℝ) * (ρ 0 * ce5S k ^ 2 + ρ 1) := by
      nlinarith [sq_pos_of_ne_zero hS_ne]
    have hnum_le : |ρ 0 - ρ 1| ≤ 4 := (abs_sub _ _).trans (by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg h1_ge]; linarith)
    simp only [Ycal, Metric.mem_ball, dist_zero_right, ce5YTildeStar, norm_smul, Real.norm_eq_abs,
      (ce5Y1_props k).1, mul_one]
    rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos hN_pos, abs_of_pos hden_pos]
    have hlt : |ρ 0 - ρ 1| * |ce5S k| * ce5N k / (24 * (ρ 0 * ce5S k ^ 2 + ρ 1)) ≤
        4 * |ce5S k| * ce5N k / (24 * ((47 / 48 : ℝ) * ce5S k ^ 2)) := by
      apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hnum_le hS_pos.le) hN_pos.le)
        (mul_pos (by norm_num) (by linarith [sq_pos_of_ne_zero hS_ne]))
        (mul_le_mul_of_nonneg_left hden_ge (by norm_num))
    have hlt2 : 4 * |ce5S k| * ce5N k / (24 * ((47 / 48 : ℝ) * ce5S k ^ 2)) <
        |ce5S k|⁻¹ * ce5N k + 1 := by
      have hsq_eq : ce5S k ^ 2 = |ce5S k| * |ce5S k| := by rw [← sq_abs, sq]
      rw [hsq_eq]
      have hsimpl : 4 * |ce5S k| * ce5N k / (24 * ((47 / 48 : ℝ) * (|ce5S k| * |ce5S k|))) =
          (8 / 47 : ℝ) * (|ce5S k|⁻¹ * ce5N k) := by
        field_simp [hS_pos.ne']; ring
      rw [hsimpl]
      have hnn : 0 ≤ |ce5S k|⁻¹ * ce5N k := by positivity
      linarith
    exact hlt.trans_lt hlt2
  · intro k
    exact ⟨uStar_mem_romBasisRange_reducedBasis ce5P ce5UStar ce5Mu 0 1 k (hp k) (hq k),
      adjointSol_mem_romBasisRange_reducedBasis ce5P ce5UStar ce5Mu 0 1 k (hp k) (hq k)⟩
  · rw [uniformEqpBounds_iff]
    rintro ⟨_, _, _, _, _, MDT, _, _, _, _, _, _, _, _, _, _, _, hD_bnd, _⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (2304 * MDT + 1)
    have hD_eq : eqpJacobianAvg ce5P (ce5Phi k) 0 0 0 (ce5Rho k) =
        ((ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2) • ContinuousLinearMap.id ℝ E(ce5Dim k) := by
      rw [ce5_eqpJacobianAvg_of_linear _ _ _ _ (ce5P_eqp_formulas k |>.1 (ce5Rho k))]
      have h1 : ce5Rho k 1 = 0 := rfl
      simp [h1]
    have hS_ne : ce5S k ≠ 0 := (ce5_step_bounds k).2.2.2.2.2.1.ne
    have hN_pos : 0 < ce5N k := by linarith [(ce5_step_bounds k).2.2.2.2.2.2.1]
    have hρ0_pos : 0 < ce5Rho k 0 := by
      have hle := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
      change 0 < 1 - (ce5Deltas k).δlga; linarith
    have hρ0_le : ce5Rho k 0 ≤ 1 := by
      have hpos := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.1
      change 1 - (ce5Deltas k).δlga ≤ 1; linarith
    have hcoeff_pos : 0 < (ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2 :=
      div_pos (mul_pos hρ0_pos (sq_pos_of_ne_zero hS_ne)) (sq_pos_of_pos hN_pos)
    have h0_mem : (0 : E(ce5Dim k)) ∈ Ycal k := by
      simp only [Ycal, Metric.mem_ball, dist_zero_right, norm_zero]
      have hS_pos : 0 < |ce5S k| := abs_pos.mpr hS_ne
      dsimp [R_k]; positivity
    have hinv := (hD_bnd k 0 h0_mem 0 h0_mem 0 (Metric.mem_ball_self two_pos)).2
    rw [hD_eq, ce5_inverse_smul_id _ hcoeff_pos.ne'] at hinv
    have hv : ‖(((ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2)⁻¹) • ce5Y1 k‖ ≤
        ‖(((ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2)⁻¹) • ContinuousLinearMap.id ℝ E(ce5Dim k)‖ *
          ‖ce5Y1 k‖ := by
      simpa only [smul_apply, ContinuousLinearMap.id_apply] using
        ContinuousLinearMap.le_opNorm
          ((((ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2)⁻¹) • ContinuousLinearMap.id ℝ E(ce5Dim k))
          (ce5Y1 k)
    rw [norm_smul, Real.norm_eq_abs, (ce5Y1_props k).1, mul_one, mul_one,
      abs_of_pos (inv_pos.mpr hcoeff_pos)] at hv
    have hN_ge : 1 ≤ ce5N k := (ce5_step_bounds k).2.2.2.2.2.2.1
    have hlb : 1 / ce5S k ^ 2 ≤ ((ce5Rho k 0 * ce5S k ^ 2) / ce5N k ^ 2)⁻¹ := by
      rw [inv_div, le_div_iff₀ (mul_pos hρ0_pos (sq_pos_of_ne_zero hS_ne))]
      have hN1 : 1 ≤ ce5N k ^ 2 := by nlinarith
      calc (1 / ce5S k ^ 2) * (ce5Rho k 0 * ce5S k ^ 2)
          = ce5Rho k 0 := by field_simp [hS_ne]
        _ ≤ 1 := hρ0_le
        _ ≤ ce5N k ^ 2 := hN1
    have hgrow : (k : ℝ) / 2304 < 1 / ce5S k ^ 2 := by
      have h4 : (k : ℝ) < (4 : ℝ) ^ (k + 1) := by
        exact_mod_cast lt_trans (Nat.lt_succ_self k)
          (Nat.lt_pow_self (by norm_num : 1 < 4) : k + 1 < 4 ^ (k + 1))
      have hS_eq : ce5S k ^ 2 = 2304 / (4 : ℝ) ^ (k + 1) := by
        dsimp [ce5S, ce5Mu]
        have h4pow : ((2 : ℝ) ^ (k + 1)) ^ 2 = (4 : ℝ) ^ (k + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [one_div, inv_pow,
          show (-48 * ((2 ^ (k + 1))⁻¹ : ℝ)) ^ 2 = 2304 / ((2 : ℝ) ^ (k + 1)) ^ 2 by ring,
          h4pow]
      rw [hS_eq, one_div, inv_div]
      linarith
    linarith [hv.trans hinv]
  · refine ⟨?_, ?_⟩
    · rintro ⟨ξ, hξ, hbound⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ξ
      have h := hbound k
      obtain ⟨_, hgm, _, hcrit⟩ := ce5M_formula k
      change ‖gradient (ce5M k) (ce5Mu k) -
          gradient (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1) (ce5Mu k)‖ ≤
        ξ * min ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ (ce5Delta k) at h
      have hmin :
          min ‖critMeasure (ce5M k) ce5P.μl ce5P.μu (ce5Mu k)‖ (ce5Delta k) = ce5Delta k := by
        rw [hcrit]
        exact min_eq_right (by linarith [(ce5_step_bounds k).2.2.1, (ce5_step_bounds k).2.2.2.1])
      rw [hgm, hF_grad, hmin,
        show (3 * (1 - (ce5Deltas k).δlga)) • ce5OneVec - ce5OneVec =
          (3 * (1 - (ce5Deltas k).δlga) - 1) • ce5OneVec by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, ce5_norm_fin1, show ce5OneVec 0 = 1 from rfl,
        abs_one, mul_one] at h
      have h1 : (3 / 2 : ℝ) ≤ |3 * (1 - (ce5Deltas k).δlga) - 1| := by
        have hlga := (ce5_step_bounds k).2.2.2.2.2.2.2.2.2.2
        rw [abs_of_pos (by linarith)]; linarith
      have h2 : (1 / (ce5Delta k) : ℝ) > 2 * (k : ℝ) := by
        simp only [ce5Delta, one_div, inv_pow, inv_inv]
        have : (k : ℝ) < (2 : ℝ) ^ k := by
          exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
        rw [pow_add]; linarith
      have h3 : (3 / 2 : ℝ) ≤ ξ * ce5Delta k := h1.trans h
      have h4 : (3 / 2 : ℝ) * (ce5Delta k)⁻¹ ≤ ξ := by
        rw [mul_inv_le_iff₀ (ce5_step_bounds k).2.1]; linarith
      rw [one_div] at h2
      nlinarith
    · have hge : ∀ k, (1 / 2 : ℝ) ≤ ‖critMeasure (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1)
          ce5P.μl ce5P.μu (ce5Mu k)‖ := fun k ↦ by
        rw [hχ_F k]; linarith [(ce5_step_bounds k).2.2.2.1]
      have hle : (1 / 2 : ℝ) ≤ Filter.liminf (fun k ↦ ‖critMeasure
          (fun ν ↦ reducedAugLag ce5P ce5UStar ν 0 1) ce5P.μl ce5P.μu (ce5Mu k)‖)
          Filter.atTop :=
        Filter.le_liminf_of_le (Filter.IsCoboundedUnder.of_frequently_le (a := (1 : ℝ))
          (f := Filter.atTop)
          (by
            rw [Filter.frequently_atTop]
            intro N
            refine ⟨N, le_rfl, ?_⟩
            rw [hχ_F N]; linarith [(ce5_step_bounds N).2.2.2.2.1]))
          (Filter.Eventually.of_forall hge)
      intro h_eq
      rw [h_eq] at hle
      norm_num at hle

end

end Papers.arxiv_2405_14827
