module
/- Source paper attribution (adapted work):
   Adapted from: Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo Ferrari-Trecate,
   "Optimal distributed control with stability guarantees by training a network of neural
   closed-loop maps", arXiv:2404.02820v1, https://arxiv.org/abs/2404.02820v1.
   Copyright (c) 2024 Danilo Saccani, Leonardo Massai, Luca Furieri, and Giancarlo
   Ferrari-Trecate, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Recurrent Equilibrium Networks and Unconstrained Dissipative Parametrizations

This module formalizes the local nonlinear sub-operator dissipativity framework and the
unconstrained (free) Recurrent Equilibrium Network (REN) parametrization used as the building
block of distributed stabilizing neural controllers in Saccani, Massai, Furieri, and
Ferrari-Trecate (`arXiv:2404.02820v1`), proved under standard Lean axioms.

Specifically, we establish three pillars:

1. **Slope-restricted scalar activations and the Cayley--Banach implicit equilibrium theorem**:
   for any scalar activation $\sigma : \mathbb{R} \to \mathbb{R}$ with $\sigma(0) = 0$ and slope
   restricted to $[0, 1]$, the Cayley reflection $x \mapsto 2\sigma(x) - x$ is $1$-Lipschitz;
   consequently, whenever a positive diagonal multiplier $\Lambda = \mathrm{diag}(\lambda)$
   satisfies $2\Lambda - (\Lambda D + D^\top \Lambda) \succ 0$, the implicit neuron equation
   $\nu = D \sigma(\nu) + b$ admits a unique solution $\nu \in \mathbb{R}^S$ for every bias vector
   $b \in \mathbb{R}^S$.
2. **State-space sub-operators and $\mathcal{L}_2$-gain dissipativity**: causal congruence of
   discrete-time state-space sub-operators, the quadratic $\mathcal{L}_2$-gain supply rate
   $s(v, z) = \gamma^2 \|v\|_2^2 - \|z\|_2^2$, telescoping finite-horizon energy inequalities, and
   preservation of square-summable sequences (`Memℓp · 2`).
3. **Recurrent Equilibrium Networks and the Revay--Wang--Manchester free parametrization**:
   explicit weight bundles `(A₁, B₁, B₂, C₁, D₁₁, D₁₂, C₂, D₂₁, D₂₂)`, equivalence between the
   implicit recurrence starting from $\xi_{-1} = 0$ and the induced state-space sub-operator, and
   the unconstrained map $Z(\theta, \gamma)$ (`renFreeWeights`) together with its exact algebraic
   step-dissipation and strict neuron-margin inequality (`renFreeWeights_step_ineq`), guaranteeing
   well-posedness, quadratic storage dissipativity, and bounded $\mathcal{L}_2$ gain $\le \gamma$
   for all unconstrained parameters $\theta$.

## Main declarations

* `Papers.arxiv_2404_02820.IsSlopeRestricted01`: scalar activations $\sigma : \mathbb{R} \to
  \mathbb{R}$ with $\sigma(0) = 0$, monotonicity, and Lipschitz constant $1$, instantiated on
  `Papers.arxiv_2404_02820.reluAct`, `0`, and `id`.
* `Papers.arxiv_2404_02820.existsUnique_renEquilibrium`, `Papers.arxiv_2404_02820.renEquilibrium`:
  existence, uniqueness, and canonical witness for implicit equilibrium equations
  $\nu = D \sigma(\nu) + b$ under positive diagonal multiplier monotonicity
  $2\Lambda - (\Lambda D + D^\top \Lambda) \succ 0$.
* `Papers.arxiv_2404_02820.SubOperator`, `Papers.arxiv_2404_02820.supplyRateL2`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp`: discrete-time state-space sub-operators, quadratic
  $\mathcal{L}_2$-gain supply rates, causal congruence, and finite/infinite-horizon $\ell_2$ energy
  bounds.
* `Papers.arxiv_2404_02820.RENWeights`, `Papers.arxiv_2404_02820.RENFreeParam`,
  `Papers.arxiv_2404_02820.renFreeWeights`, `Papers.arxiv_2404_02820.renFreeSubOp`: Recurrent
  Equilibrium Network weight matrices, unconstrained parameter tuples, the free
  $\mathcal{L}_2$-bounded parametrization $Z(\theta, \gamma)$, the algebraic step inequality
  `Papers.arxiv_2404_02820.renFreeWeights_step_ineq`, and unconditional dissipativity
  `Papers.arxiv_2404_02820.isDissipativeSubOp_renFreeSubOp`.

## Source correspondence

* Section III.A, state-space sub-operator `\eqref{eq:nonlinsuboperlocal}`, storage dissipation
  inequality `\eqref{eq:diss}`, and quadratic supply rate `\eqref{eq:supplyREN}`:
  `Papers.arxiv_2404_02820.SubOperator`, `Papers.arxiv_2404_02820.supplyRateL2`,
  `Papers.arxiv_2404_02820.supplyRateL2_eq_fromBlocks`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp.sum_norm_eval_sq_le`,
  `Papers.arxiv_2404_02820.IsDissipativeSubOp.memℓp_eval`.
* Section III.B, Recurrent Equilibrium Network dynamics `\eqref{eq:REN}` and local sub-operator
  REN model `\eqref{eq:singleREN}` with slope-restricted activations (lines 608--651):
  `Papers.arxiv_2404_02820.IsSlopeRestricted01`,
  `Papers.arxiv_2404_02820.existsUnique_renEquilibrium`, `Papers.arxiv_2404_02820.RENWeights`,
  `Papers.arxiv_2404_02820.RENWeights.recurrence_iff_toSubOp`,
  `Papers.arxiv_2404_02820.RENFreeParam`, `Papers.arxiv_2404_02820.renFreeWeights`,
  `Papers.arxiv_2404_02820.renFreeWeights_step_ineq`,
  `Papers.arxiv_2404_02820.isDissipativeSubOp_renFreeSubOp`,
  `Papers.arxiv_2404_02820.renFreeSubOp_sum_norm_eval_sq_le`,
  `Papers.arxiv_2404_02820.renFreeSubOp_memℓp_eval`,
  `Papers.arxiv_2404_02820.dotProduct_renFreeWeights_B₂_pos`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2404_02820

/-! ### Slope-restricted scalar activations -/

/-- A scalar activation function `σ : ℝ → ℝ` is `[0, 1]`-slope-restricted and centered at the
origin if `σ 0 = 0`, `σ` is monotone nondecreasing, and `σ` is `1`-Lipschitz. Every piecewise
differentiable function vanishing at `0` with derivative in `[0, 1]` satisfies this condition. -/
@[expose] def IsSlopeRestricted01 (σ : ℝ → ℝ) : Prop := σ 0 = 0 ∧ Monotone σ ∧ LipschitzWith 1 σ

/-- Definitional unfolding of `IsSlopeRestricted01`. -/
theorem isSlopeRestricted01_def (σ : ℝ → ℝ) :
    IsSlopeRestricted01 σ ↔ σ 0 = 0 ∧ Monotone σ ∧ LipschitzWith 1 σ := Iff.rfl
/-- A `[0, 1]`-slope-restricted activation maps `0` to `0`. -/
theorem IsSlopeRestricted01.map_zero {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) : σ 0 = 0 := hσ.1
/-- A `[0, 1]`-slope-restricted activation is monotone nondecreasing. -/
theorem IsSlopeRestricted01.monotone {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) : Monotone σ :=
  hσ.2.1
/-- A `[0, 1]`-slope-restricted activation is `1`-Lipschitz. -/
theorem IsSlopeRestricted01.lipschitzWith {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) :
    LipschitzWith 1 σ := hσ.2.2

/-- Increments of a `[0, 1]`-slope-restricted activation are bounded by input increments. -/
theorem IsSlopeRestricted01.abs_sub_le {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (x y : ℝ) :
    |σ x - σ y| ≤ |x - y| := by simpa [Real.dist_eq] using hσ.lipschitzWith.dist_le_mul x y

/-- Incremental `[0, 1]`-sector inequality for a `[0, 1]`-slope-restricted activation:
`0 ≤ (σ x - σ y) * ((x - y) - (σ x - σ y))` for all `x, y : ℝ`. -/
theorem IsSlopeRestricted01.sector_nonneg {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (x y : ℝ) :
    0 ≤ (σ x - σ y) * ((x - y) - (σ x - σ y)) := by
  have habs := hσ.abs_sub_le x y
  rcases le_total y x with hxy | hyx
  · have hmono : 0 ≤ σ x - σ y := sub_nonneg.mpr (hσ.monotone hxy)
    have hle : σ x - σ y ≤ x - y := by
      rwa [abs_of_nonneg hmono, abs_of_nonneg (sub_nonneg.mpr hxy)] at habs
    exact mul_nonneg hmono (sub_nonneg.mpr hle)
  · have hmono : σ x - σ y ≤ 0 := sub_nonpos.mpr (hσ.monotone hyx)
    have hle : (x - y) - (σ x - σ y) ≤ 0 := by
      rw [abs_of_nonpos hmono, abs_of_nonpos (sub_nonpos.mpr hyx)] at habs; linarith
    exact mul_nonneg_of_nonpos_of_nonpos hmono hle

/-- Pointwise `[0, 1]`-sector inequality at the origin: `0 ≤ σ x * (x - σ x)` for all `x : ℝ`. -/
theorem IsSlopeRestricted01.mul_sub_nonneg {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (x : ℝ) :
    0 ≤ σ x * (x - σ x) := by simpa [hσ.map_zero] using hσ.sector_nonneg x 0

/-- The Cayley reflection `x ↦ 2 * σ x - x` of a `[0, 1]`-slope-restricted activation is
nonexpansive in absolute value. -/
theorem IsSlopeRestricted01.abs_two_mul_sub_le {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ)
    (x y : ℝ) : |(2 * σ x - x) - (2 * σ y - y)| ≤ |x - y| := by
  have hsec := hσ.sector_nonneg x y
  exact sq_le_sq.mp (by nlinarith [sq_nonneg ((2 * σ x - x) - (2 * σ y - y)), sq_nonneg (x - y)])

/-- The Cayley reflection `x ↦ 2 * σ x - x` of a `[0, 1]`-slope-restricted activation is
`1`-Lipschitz. -/
theorem IsSlopeRestricted01.lipschitzWith_two_mul_sub {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) :
    LipschitzWith 1 (fun x ↦ 2 * σ x - x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]; exact hσ.abs_two_mul_sub_le x y

/-- Rectified linear unit (ReLU) scalar activation `x ↦ max x 0`. -/
@[expose] def reluAct (x : ℝ) : ℝ := max x 0
/-- Definitional unfolding of `reluAct`. -/
theorem reluAct_def (x : ℝ) : reluAct x = max x 0 := rfl
@[simp, grind =] theorem reluAct_zero : reluAct 0 = 0 := max_self 0
/-- Evaluation of `reluAct` on nonnegative inputs. -/
theorem reluAct_of_nonneg {x : ℝ} (hx : 0 ≤ x) : reluAct x = x := max_eq_left hx
/-- Evaluation of `reluAct` on nonpositive inputs. -/
theorem reluAct_of_nonpos {x : ℝ} (hx : x ≤ 0) : reluAct x = 0 := max_eq_right hx

/-- The rectified linear unit `reluAct` is `[0, 1]`-slope-restricted. -/
@[simp] theorem isSlopeRestricted01_reluAct : IsSlopeRestricted01 reluAct := by
  refine ⟨reluAct_zero, fun x y hxy ↦ max_le_max_right 0 hxy, ?_⟩
  change LipschitzWith 1 (fun x ↦ max x 0)
  simpa using LipschitzWith.id.max (LipschitzWith.const (0 : ℝ))

/-- The identically zero activation is `[0, 1]`-slope-restricted. -/
@[simp] theorem isSlopeRestricted01_zero : IsSlopeRestricted01 0 :=
  ⟨rfl, monotone_const, LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp⟩

/-- The identity activation `id` is `[0, 1]`-slope-restricted. -/
@[simp] theorem isSlopeRestricted01_id : IsSlopeRestricted01 id :=
  ⟨rfl, monotone_id, LipschitzWith.id⟩

/-! ### Private matrix and operator-norm helpers -/

private lemma dotProduct_transpose_mulVec {S T : Type*} [Fintype S] [Fintype T]
    (M : Matrix T S ℝ) (x : T → ℝ) (y : S → ℝ) : x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]
private lemma dotProduct_transpose_self {S : Type*} [Fintype S] (M : Matrix S S ℝ) (x : S → ℝ) :
    x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_transpose_mulVec, Matrix.transpose_transpose, dotProduct_comm]
private lemma dotProduct_skew_self {S : Type*} [Fintype S] (M : Matrix S S ℝ) (x : S → ℝ) :
    x ⬝ᵥ ((M - Mᵀ) *ᵥ x) = 0 := by
  rw [Matrix.sub_mulVec, dotProduct_sub, dotProduct_transpose_self, sub_self]

private lemma isUnit_of_add_transpose_posDef {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : (M + Mᵀ).PosDef) : IsUnit M := by
  refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hmul : M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hpos := hM.dotProduct_mulVec_pos hz
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, dotProduct_transpose_self, hmul,
    dotProduct_zero, add_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma mul_inv_of_isUnit {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
private lemma inv_mul_of_isUnit {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
private lemma euclidean_norm_sq_eq_dotProduct {S : Type*} [Fintype S]
    (v : EuclideanSpace ℝ S) : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ sq (v.ofLp i)

private lemma opNorm_lt_one_of_norm_lt {S : Type*} [Fintype S]
    (T : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S)
    (hT : ∀ v : EuclideanSpace ℝ S, v ≠ 0 → ‖T v‖ < ‖v‖) : ‖T‖ < 1 := by
  classical
  rcases isEmpty_or_nonempty S with hS | ⟨⟨i₀⟩⟩
  · simp [Subsingleton.elim T 0]
  · let e₀ : EuclideanSpace ℝ S := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
    have he₀_norm : ‖e₀‖ = 1 := by
      have hsq : ‖e₀‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i₀]
        · simp [e₀]
        · intro j _ hj; simp [e₀, hj]
        · exact fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))
      nlinarith [norm_nonneg e₀]
    obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ S) 1).exists_isMaxOn
      ⟨e₀, by simp [he₀_norm]⟩ (continuous_norm.comp T.continuous).continuousOn
    have hv₀_norm : ‖v₀‖ = 1 := by simpa using hv₀_mem
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    refine (T.opNorm_le_bound (norm_nonneg _) fun v ↦ ?_).trans_lt
      ((hT v₀ hv₀_ne).trans_eq hv₀_norm)
    rcases eq_or_ne v 0 with rfl | hv; · simp
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hle : ‖T (‖v‖⁻¹ • v)‖ ≤ ‖T v₀‖ := hv₀_max (by simp [norm_smul, inv_mul_cancel₀ hv_pos.ne'])
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hle
    rw [mul_comm]; exact (inv_mul_le_iff₀ hv_pos).mp hle

private lemma cayley_lin_opNorm_lt_one {S : Type*} [Fintype S] [DecidableEq S]
    (Dt : Matrix S S ℝ) (hM : (2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ)).PosDef) :
    let A : Matrix S S ℝ := 1 - (1 / 2 : ℝ) • Dt
    let B : Matrix S S ℝ := (1 / 2 : ℝ) • Dt
    IsUnit A ∧ ‖(Matrix.toEuclideanLin (A⁻¹ * B)).toContinuousLinearMap‖ < 1 := by
  intro A B
  let M : Matrix S S ℝ := 2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ)
  have hAAt_eq : A + Aᵀ = 1 + (1 / 2 : ℝ) • M := by
    ext i j; by_cases hij : i = j <;> simp [A, M, two_smul, hij] <;> ring
  have hA_unit : IsUnit A := isUnit_of_add_transpose_posDef <| by
    rw [hAAt_eq]; exact Matrix.PosDef.one.add (hM.smul (by norm_num : (0 : ℝ) < 1 / 2))
  have hA_mul_inv : A * A⁻¹ = 1 := mul_inv_of_isUnit hA_unit
  let Tlin : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
    (Matrix.toEuclideanLin (A⁻¹ * B)).toContinuousLinearMap
  refine ⟨hA_unit, opNorm_lt_one_of_norm_lt Tlin fun v hv ↦ ?_⟩
  let u : EuclideanSpace ℝ S := Tlin v
  let w : S → ℝ := (1 / 2 : ℝ) • (u.ofLp + v.ofLp)
  have hAu : A *ᵥ u.ofLp = B *ᵥ v.ofLp := by
    change A *ᵥ ((A⁻¹ * B) *ᵥ v.ofLp) = B *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA_mul_inv, Matrix.one_mul]
  have huv : u.ofLp + v.ofLp = (2 : ℝ) • w := by ext k; simp [w]; ring
  have hv_eq : v.ofLp = (2 : ℝ) • w - Dt *ᵥ w := by
    calc v.ofLp = (B + A) *ᵥ v.ofLp := by rw [add_sub_cancel, Matrix.one_mulVec]
      _ = A *ᵥ (u.ofLp + v.ofLp) := by rw [Matrix.add_mulVec, ← hAu, Matrix.mulVec_add]
      _ = (2 : ℝ) • (A *ᵥ w) := by rw [huv, Matrix.mulVec_smul]
      _ = (2 : ℝ) • w - Dt *ᵥ w := by ext k; simp [A, Matrix.sub_mulVec, Matrix.smul_mulVec]; ring
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by ext k; simp [hv_eq, hw0]
  have hdiff_eq : v.ofLp - u.ofLp = (2 : ℝ) • w - (2 : ℝ) • (Dt *ᵥ w) := by
    ext k; have hk := congr_fun huv k; have hvk := congr_fun hv_eq k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk hvk ⊢; linarith
  have hnorm_diff : ‖v‖ ^ 2 - ‖u‖ ^ 2 = 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    rw [euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct]
    have hsq : v.ofLp ⬝ᵥ v.ofLp - u.ofLp ⬝ᵥ u.ofLp = (u.ofLp + v.ofLp) ⬝ᵥ (v.ofLp - u.ofLp) := by
      simp only [add_dotProduct, dotProduct_sub, dotProduct_comm u.ofLp v.ofLp]; ring
    have hMw : w ⬝ᵥ (M *ᵥ w) = 2 * (w ⬝ᵥ w) - 2 * (w ⬝ᵥ (Dt *ᵥ w)) := by
      change w ⬝ᵥ ((2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ)) *ᵥ w) = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec,
        dotProduct_sub, dotProduct_smul, dotProduct_add, dotProduct_transpose_self, nsmul_eq_mul]
      ring
    rw [hsq, huv, hdiff_eq, hMw]
    simp only [smul_dotProduct, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
  have hMw_pos : 0 < w ⬝ᵥ (M *ᵥ w) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_pos hw_ne
  nlinarith [norm_nonneg u, norm_nonneg v]

private lemma scaled_cayley_lipschitz {S : Type*} [Fintype S] {s sinv : S → ℝ}
    (hs_pos : ∀ k, 0 < s k) (hs_sinv : ∀ k, s k * sinv k = 1)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) :
    LipschitzWith 1 (fun y : EuclideanSpace ℝ S ↦
      WithLp.toLp 2 (fun k ↦ 2 * s k * σ (sinv k * y.ofLp k) - y.ofLp k)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun k _ ↦ sq_le_sq.mpr ?_
  change |(2 * s k * σ (sinv k * y₁.ofLp k) - y₁.ofLp k) -
      (2 * s k * σ (sinv k * y₂.ofLp k) - y₂.ofLp k)| ≤ |y₁.ofLp k - y₂.ofLp k|
  have hk_id : (2 * s k * σ (sinv k * y₁.ofLp k) - y₁.ofLp k) -
      (2 * s k * σ (sinv k * y₂.ofLp k) - y₂.ofLp k) =
      s k * ((2 * σ (sinv k * y₁.ofLp k) - sinv k * y₁.ofLp k) -
        (2 * σ (sinv k * y₂.ofLp k) - sinv k * y₂.ofLp k)) := by
    calc (2 * s k * σ (sinv k * y₁.ofLp k) - y₁.ofLp k) -
          (2 * s k * σ (sinv k * y₂.ofLp k) - y₂.ofLp k)
        = 2 * s k * σ (sinv k * y₁.ofLp k) - (s k * sinv k) * y₁.ofLp k -
          (2 * s k * σ (sinv k * y₂.ofLp k) - (s k * sinv k) * y₂.ofLp k) := by
            rw [hs_sinv k, one_mul, one_mul]
      _ = _ := by ring
  rw [hk_id, abs_mul, abs_of_pos (hs_pos k)]
  refine (mul_le_mul_of_nonneg_left (hσ.abs_two_mul_sub_le _ _) (hs_pos k).le).trans_eq ?_
  rw [← abs_of_pos (hs_pos k), ← abs_mul]
  congr 1
  calc s k * (sinv k * y₁.ofLp k - sinv k * y₂.ofLp k)
      = (s k * sinv k) * y₁.ofLp k - (s k * sinv k) * y₂.ofLp k := by ring
    _ = y₁.ofLp k - y₂.ofLp k := by rw [hs_sinv k, one_mul, one_mul]

/-! ### Cayley--Banach implicit equilibrium theorem -/

section Equilibrium

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- **Cayley--Banach implicit equilibrium theorem**: if `lam : S → ℝ` has strictly positive
entries, `(2 • diag(lam) - (diag(lam) * D + Dᵀ * diag(lam))).PosDef`, and `σ` is
`[0, 1]`-slope-restricted, then for every bias vector `b : S → ℝ` the implicit equilibrium
equation `ν = D *ᵥ (σ ∘ ν) + b` has a unique solution `ν : S → ℝ`. -/
theorem existsUnique_renEquilibrium (D : Matrix S S ℝ) (lam : S → ℝ) (hlam : ∀ k, 0 < lam k)
    (hD : (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (b : S → ℝ) :
    ∃! ν : S → ℝ, ν = D *ᵥ (σ ∘ ν) + b := by
  let s : S → ℝ := fun k ↦ Real.sqrt (lam k)
  let sinv : S → ℝ := fun k ↦ (Real.sqrt (lam k))⁻¹
  have hs_pos : ∀ k, 0 < s k := fun k ↦ Real.sqrt_pos.mpr (hlam k)
  have hs_sinv : ∀ k, s k * sinv k = 1 := fun k ↦ mul_inv_cancel₀ (hs_pos k).ne'
  have hsinv_s : ∀ k, sinv k * s k = 1 := fun k ↦ inv_mul_cancel₀ (hs_pos k).ne'
  have hsinv_lam : ∀ k, sinv k * lam k = s k := fun k ↦ by
    have hsq : lam k = s k * s k := (Real.mul_self_sqrt (hlam k).le).symm
    calc sinv k * lam k = (sinv k * s k) * s k := by rw [hsq]; ring
      _ = s k := by rw [hsinv_s k, one_mul]
  let Λ : Matrix S S ℝ := Matrix.diagonal lam
  let Λh : Matrix S S ℝ := Matrix.diagonal s
  let Λih : Matrix S S ℝ := Matrix.diagonal sinv
  have hΛh_ih : Λh * Λih = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with k; exact hs_sinv k
  have hΛih_h : Λih * Λh = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with k; exact hsinv_s k
  have hΛih_inj : Function.Injective Λih.mulVec := fun x y hxy ↦ by
    calc x = Λh *ᵥ (Λih *ᵥ x) := by rw [Matrix.mulVec_mulVec, hΛh_ih, Matrix.one_mulVec]
      _ = Λh *ᵥ (Λih *ᵥ y) := by rw [hxy]
      _ = y := by rw [Matrix.mulVec_mulVec, hΛh_ih, Matrix.one_mulVec]
  let Dt : Matrix S S ℝ := Λh * D * Λih
  have hM : (2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ)).PosDef := by
    have hih_Λ : Λih * Λ = Λh := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; exact hsinv_lam k
    have hΛ_ih : Λ * Λih = Λh := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; funext k; rw [mul_comm]; exact hsinv_lam k
    have h1 : Λih * Λ * Λih = 1 := by rw [hih_Λ, hΛh_ih]
    have h2 : Λih * (Λ * D) * Λih = Dt := by rw [← Matrix.mul_assoc, hih_Λ]
    have h3 : Λih * (Dᵀ * Λ) * Λih = Dtᵀ := by
      have hDtT : Dtᵀ = Λih * Dᵀ * Λh := by simp [Dt, Λh, Λih, Matrix.mul_assoc]
      rw [hDtT, Matrix.mul_assoc, Matrix.mul_assoc, hΛ_ih, ← Matrix.mul_assoc]
    have hM_eq : 2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ) =
        Λihᴴ * (2 • Λ - (Λ * D + Dᵀ * Λ)) * Λih := by
      have hct : Λihᴴ = Λih := by simp [Λih]
      calc 2 • (1 : Matrix S S ℝ) - (Dt + Dtᵀ)
          = 2 • (Λih * Λ * Λih) - (Λih * (Λ * D) * Λih + Λih * (Dᵀ * Λ) * Λih) := by
            rw [h1, h2, h3]
        _ = Λihᴴ * (2 • Λ - (Λ * D + Dᵀ * Λ)) * Λih := by
            rw [hct, two_smul, two_smul]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
              Matrix.mul_assoc]
    rw [hM_eq]; exact hD.conjTranspose_mul_mul_same hΛih_inj
  let A : Matrix S S ℝ := 1 - (1 / 2 : ℝ) • Dt
  let B : Matrix S S ℝ := (1 / 2 : ℝ) • Dt
  obtain ⟨hA_unit, hTlin_op⟩ := cayley_lin_opNorm_lt_one Dt hM
  have hA_mul_inv : A * A⁻¹ = 1 := mul_inv_of_isUnit hA_unit
  have hA_inv_mul : A⁻¹ * A = 1 := inv_mul_of_isUnit hA_unit
  let Tlin : EuclideanSpace ℝ S →L[ℝ] EuclideanSpace ℝ S :=
    (Matrix.toEuclideanLin (A⁻¹ * B)).toContinuousLinearMap
  let φ : EuclideanSpace ℝ S → EuclideanSpace ℝ S :=
    fun y ↦ WithLp.toLp 2 (fun k ↦ 2 * s k * σ (sinv k * y.ofLp k) - y.ofLp k)
  have hφ_lip : LipschitzWith 1 φ := scaled_cayley_lipschitz hs_pos hs_sinv hσ
  let F : EuclideanSpace ℝ S → EuclideanSpace ℝ S :=
    fun y ↦ Tlin (φ y) + WithLp.toLp 2 (A⁻¹ *ᵥ (Λh *ᵥ b))
  have hF_lip : LipschitzWith ‖Tlin‖₊ F := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    have hcomp := Tlin.lipschitzWith.comp hφ_lip; rw [mul_one] at hcomp
    simpa [F, dist_add_right] using hcomp.dist_le_mul y₁ y₂
  have hF_contr : ContractingWith ‖Tlin‖₊ F := ⟨by exact_mod_cast hTlin_op, hF_lip⟩
  have h_equiv (y : EuclideanSpace ℝ S) :
      F y = y ↔ (Λih *ᵥ y.ofLp) = D *ᵥ (σ ∘ (Λih *ᵥ y.ofLp)) + b := by
    let ν : S → ℝ := Λih *ᵥ y.ofLp
    have hy_ν : y.ofLp = Λh *ᵥ ν := by simp [ν, Matrix.mulVec_mulVec, hΛh_ih]
    have hφ_eq : (φ y).ofLp = (2 : ℝ) • (Λh *ᵥ (σ ∘ ν)) - y.ofLp := by
      ext k
      have hk : s k * σ (sinv k * y.ofLp k) = (Λh *ᵥ (σ ∘ ν)) k := by
        simp [Λh, Λih, ν, Matrix.mulVec_diagonal]
      change 2 * s k * σ (sinv k * y.ofLp k) - y.ofLp k = 2 * (Λh *ᵥ (σ ∘ ν)) k - y.ofLp k
      linarith
    have hDt_σ : Dt *ᵥ (Λh *ᵥ (σ ∘ ν)) = Λh *ᵥ (D *ᵥ (σ ∘ ν)) := by
      simp [Dt, Matrix.mulVec_mulVec, Matrix.mul_assoc, hΛih_h]
    constructor
    · intro hFy
      have hFy' : (A⁻¹ * B) *ᵥ (φ y).ofLp + A⁻¹ *ᵥ (Λh *ᵥ b) = y.ofLp :=
        congr_arg WithLp.ofLp hFy
      have hAy : B *ᵥ (φ y).ofLp + Λh *ᵥ b = A *ᵥ y.ofLp := by
        calc B *ᵥ (φ y).ofLp + Λh *ᵥ b
            = A *ᵥ ((A⁻¹ * B) *ᵥ (φ y).ofLp + A⁻¹ *ᵥ (Λh *ᵥ b)) := by
              rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hA_mul_inv,
                Matrix.one_mul, Matrix.mulVec_mulVec, hA_mul_inv, Matrix.one_mulVec]
          _ = A *ᵥ y.ofLp := by rw [hFy']
      have hy_Dt : y.ofLp = Dt *ᵥ (Λh *ᵥ (σ ∘ ν)) + Λh *ᵥ b := by
        rw [hφ_eq] at hAy
        ext k; have hk := congr_fun hAy k
        simp only [A, B, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hk ⊢
        linarith
      rw [hDt_σ, hy_ν] at hy_Dt
      calc ν = Λih *ᵥ (Λh *ᵥ ν) := by rw [Matrix.mulVec_mulVec, hΛih_h, Matrix.one_mulVec]
        _ = Λih *ᵥ (Λh *ᵥ (D *ᵥ (σ ∘ ν)) + Λh *ᵥ b) := by rw [hy_Dt]
        _ = D *ᵥ (σ ∘ ν) + b := by
            simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hΛih_h,
              Matrix.one_mul, Matrix.one_mulVec]
    · intro hν
      have hy_Dt : y.ofLp = Dt *ᵥ (Λh *ᵥ (σ ∘ ν)) + Λh *ᵥ b := by
        calc y.ofLp = Λh *ᵥ ν := hy_ν
          _ = Λh *ᵥ (D *ᵥ (σ ∘ ν) + b) := congr_arg (Λh *ᵥ ·) hν
          _ = Dt *ᵥ (Λh *ᵥ (σ ∘ ν)) + Λh *ᵥ b := by rw [Matrix.mulVec_add, hDt_σ]
      have hAy : B *ᵥ (φ y).ofLp + Λh *ᵥ b = A *ᵥ y.ofLp := by
        rw [hφ_eq]; ext j; have hj := congr_fun hy_Dt j
        simp only [A, B, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at hj ⊢
        linarith
      ext k
      change ((A⁻¹ * B) *ᵥ (φ y).ofLp + A⁻¹ *ᵥ (Λh *ᵥ b)) k = y.ofLp k
      exact congr_fun (by
        calc (A⁻¹ * B) *ᵥ (φ y).ofLp + A⁻¹ *ᵥ (Λh *ᵥ b)
            = A⁻¹ *ᵥ (B *ᵥ (φ y).ofLp + Λh *ᵥ b) := by
              rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec]
          _ = y.ofLp := by rw [hAy, Matrix.mulVec_mulVec, hA_inv_mul, Matrix.one_mulVec]) k
  let y_star := ContractingWith.fixedPoint F hF_contr
  refine ⟨Λih *ᵥ y_star.ofLp, (h_equiv y_star).mp hF_contr.fixedPoint_isFixedPt, fun ν' hν' ↦ ?_⟩
  let y' : EuclideanSpace ℝ S := WithLp.toLp 2 (Λh *ᵥ ν')
  have hν'_eq : Λih *ᵥ y'.ofLp = ν' := by simp [y', Matrix.mulVec_mulVec, hΛih_h]
  have hy'_eq : y' = y_star := hF_contr.fixedPoint_unique ((h_equiv y').mpr (by rwa [hν'_eq]))
  rw [← hν'_eq, hy'_eq]

/-- Canonical solution `ν : S → ℝ` of the implicit neuron equilibrium equation
`ν = D *ᵥ (σ ∘ ν) + b` when the multiplier monotonicity and `[0, 1]`-slope-restriction
conditions hold, defaulting to `0` otherwise. -/
noncomputable def renEquilibrium (D : Matrix S S ℝ) (lam : S → ℝ) (σ : ℝ → ℝ) (b : S → ℝ) :
    S → ℝ := by
  classical
  exact if h : (∀ k, 0 < lam k) ∧ (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef ∧ IsSlopeRestricted01 σ
    then (existsUnique_renEquilibrium D lam h.1 h.2.1 h.2.2 b).choose else 0

/-- Specification of `renEquilibrium`: under positive multipliers `lam`, positive definiteness of
`2 • diag(lam) - (diag(lam) * D + Dᵀ * diag(lam))`, and `[0, 1]`-slope-restriction of `σ`,
`renEquilibrium D lam σ b` satisfies `ν = D *ᵥ (σ ∘ ν) + b`. -/
theorem renEquilibrium_spec {D : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ k, 0 < lam k)
    (hD : (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (b : S → ℝ) :
    renEquilibrium D lam σ b = D *ᵥ (σ ∘ renEquilibrium D lam σ b) + b := by
  classical
  have h : (∀ k, 0 < lam k) ∧ (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef ∧ IsSlopeRestricted01 σ :=
    ⟨hlam, hD, hσ⟩
  rw [renEquilibrium, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_renEquilibrium D lam h.1 h.2.1 h.2.2 b).choose_spec.1

/-- Uniqueness of `renEquilibrium`: any solution `ν` of `ν = D *ᵥ (σ ∘ ν) + b` coincides with
`renEquilibrium D lam σ b`. -/
theorem renEquilibrium_unique {D : Matrix S S ℝ} {lam : S → ℝ} (hlam : ∀ k, 0 < lam k)
    (hD : (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) {b ν : S → ℝ} (hν : ν = D *ᵥ (σ ∘ ν) + b) :
    ν = renEquilibrium D lam σ b := by
  classical
  have h : (∀ k, 0 < lam k) ∧ (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef ∧ IsSlopeRestricted01 σ :=
    ⟨hlam, hD, hσ⟩
  rw [renEquilibrium, dite_eq_left_of_eq_true (eq_true h)]
  exact (existsUnique_renEquilibrium D lam h.1 h.2.1 h.2.2 b).choose_spec.2 ν hν

/-- At zero bias `b = 0`, the equilibrium vector `renEquilibrium D lam σ 0` is identically zero. -/
@[simp, grind =] theorem renEquilibrium_zero (D : Matrix S S ℝ) (lam : S → ℝ) (σ : ℝ → ℝ) :
    renEquilibrium D lam σ 0 = 0 := by
  classical
  by_cases h : (∀ k, 0 < lam k) ∧ (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * D + Dᵀ * Matrix.diagonal lam)).PosDef ∧ IsSlopeRestricted01 σ
  · refine (renEquilibrium_unique h.1 h.2.1 h.2.2 ?_).symm
    have hσ0 : σ ∘ (0 : S → ℝ) = 0 := funext fun _ ↦ h.2.2.map_zero; simp [hσ0]
  · rw [renEquilibrium, dite_eq_right_of_eq_false (eq_false h)]

end Equilibrium

/-! ### State-space sub-operators and dissipativity -/

/-- A discrete-time state-space sub-operator with internal state type `Ξ`, input type `V`, and
output type `Z`, evolving via `ξ_{t+1} = step ξ_t v_t` and `z_t = readout ξ_t v_t`. -/
@[ext]
structure SubOperator (Ξ V Z : Type*) where
  /-- One-step state transition map `ρ(ξ, v)`. -/
  step : Ξ → V → Ξ
  /-- Instantaneous output readout map `χ(ξ, v)`. -/
  readout : Ξ → V → Z

/-- State trajectory `ξ_t` of a state-space sub-operator `S` starting from initial state `ξ₀` and
driven by input sequence `v : ℕ → V`. -/
@[expose] def SubOperator.stateTraj {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ)
    (v : ℕ → V) : ℕ → Ξ
  | 0 => ξ₀
  | t + 1 => S.step (S.stateTraj ξ₀ v t) (v t)

@[simp, grind =] theorem SubOperator.stateTraj_zero {Ξ V Z : Type*} (S : SubOperator Ξ V Z)
    (ξ₀ : Ξ) (v : ℕ → V) : S.stateTraj ξ₀ v 0 = ξ₀ := rfl
@[simp, grind =] theorem SubOperator.stateTraj_succ {Ξ V Z : Type*} (S : SubOperator Ξ V Z)
    (ξ₀ : Ξ) (v : ℕ → V) (t : ℕ) :
    S.stateTraj ξ₀ v (t + 1) = S.step (S.stateTraj ξ₀ v t) (v t) := rfl

/-- Input-output evaluation `z_t = χ(ξ_t, v_t)` of a state-space sub-operator `S` from initial
state `ξ₀` along input sequence `v : ℕ → V`. -/
@[expose] def SubOperator.eval {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ) (v : ℕ → V)
    (t : ℕ) : Z := S.readout (S.stateTraj ξ₀ v t) (v t)

/-- Definitional unfolding of `SubOperator.eval`. -/
theorem SubOperator.eval_def {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ) (v : ℕ → V)
    (t : ℕ) : S.eval ξ₀ v t = S.readout (S.stateTraj ξ₀ v t) (v t) := rfl
@[simp, grind =] theorem SubOperator.eval_zero {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ)
    (v : ℕ → V) : S.eval ξ₀ v 0 = S.readout ξ₀ (v 0) := rfl

/-- Strict causality of the internal state trajectory: `S.stateTraj ξ₀ v t` depends only on
inputs `v s` for `s < t`. -/
theorem SubOperator.stateTraj_congr {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ)
    {v₁ v₂ : ℕ → V} {t : ℕ} (h : ∀ s < t, v₁ s = v₂ s) :
    S.stateTraj ξ₀ v₁ t = S.stateTraj ξ₀ v₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [stateTraj_succ]
    rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h t (Nat.lt_succ_self t)]

/-- Causality of the input-output map: `S.eval ξ₀ v t` depends only on inputs `v s` for `s ≤ t`. -/
theorem SubOperator.eval_congr {Ξ V Z : Type*} (S : SubOperator Ξ V Z) (ξ₀ : Ξ)
    {v₁ v₂ : ℕ → V} {t : ℕ} (h : ∀ s ≤ t, v₁ s = v₂ s) :
    S.eval ξ₀ v₁ t = S.eval ξ₀ v₂ t := by
  rw [SubOperator.eval_def, SubOperator.eval_def,
    S.stateTraj_congr ξ₀ (fun s hs ↦ h s hs.le), h t le_rfl]

section Dissipativity

variable {Ξ ι_v ι_z : Type*} [Fintype ι_v] [Fintype ι_z]

/-- Quadratic `L₂`-gain supply rate `s(v, z) = γ ^ 2 * ‖v‖ ^ 2 - ‖z‖ ^ 2`. -/
@[expose] noncomputable def supplyRateL2 (γ : ℝ) (v : EuclideanSpace ℝ ι_v)
    (z : EuclideanSpace ℝ ι_z) : ℝ := γ ^ 2 * ‖v‖ ^ 2 - ‖z‖ ^ 2

/-- Definitional unfolding of `supplyRateL2`. -/
theorem supplyRateL2_def (γ : ℝ) (v : EuclideanSpace ℝ ι_v) (z : EuclideanSpace ℝ ι_z) :
    supplyRateL2 γ v z = γ ^ 2 * ‖v‖ ^ 2 - ‖z‖ ^ 2 := rfl
@[simp, grind =] theorem supplyRateL2_zero_zero (γ : ℝ) :
    supplyRateL2 γ (0 : EuclideanSpace ℝ ι_v) (0 : EuclideanSpace ℝ ι_z) = 0 := by
  simp [supplyRateL2]

/-- Block-matrix quadratic form representation of `supplyRateL2`:
`[v; z]ᵀ diag(γ² I, -I) [v; z] = supplyRateL2 γ v z`. -/
theorem supplyRateL2_eq_fromBlocks [DecidableEq ι_v] [DecidableEq ι_z] (γ : ℝ)
    (v : EuclideanSpace ℝ ι_v) (z : EuclideanSpace ℝ ι_z) :
    Sum.elim v.ofLp z.ofLp ⬝ᵥ
      (Matrix.fromBlocks (γ ^ 2 • (1 : Matrix ι_v ι_v ℝ)) 0 0
          (-(1 : Matrix ι_z ι_z ℝ)) *ᵥ Sum.elim v.ofLp z.ofLp) = supplyRateL2 γ v z := by
  rw [supplyRateL2_def, euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    sumElim_dotProduct_sumElim, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.neg_mulVec, dotProduct_smul, dotProduct_neg, smul_eq_mul]; ring

/-- Dissipativity of a state-space sub-operator `S` with respect to `supplyRateL2 γ` and a
nonnegative storage function `storage : Ξ → ℝ`. -/
@[expose] def IsDissipativeSubOp
    (S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z))
    (γ : ℝ) (storage : Ξ → ℝ) : Prop :=
  (∀ ξ, 0 ≤ storage ξ) ∧
    ∀ ξ v, storage (S.step ξ v) - storage ξ ≤ supplyRateL2 γ v (S.readout ξ v)

/-- Definitional unfolding of `IsDissipativeSubOp`. -/
theorem isDissipativeSubOp_def (S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z))
    (γ : ℝ) (storage : Ξ → ℝ) :
    IsDissipativeSubOp S γ storage ↔ (∀ ξ, 0 ≤ storage ξ) ∧
      ∀ ξ v, storage (S.step ξ v) - storage ξ ≤ supplyRateL2 γ v (S.readout ξ v) := Iff.rfl

/-- Nonnegativity of the storage function of a dissipative sub-operator. -/
theorem IsDissipativeSubOp.storage_nonneg
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ : Ξ) : 0 ≤ storage ξ := hS.1 ξ

/-- One-step storage dissipation inequality of a dissipative sub-operator. -/
theorem IsDissipativeSubOp.step_le
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ : Ξ) (v : EuclideanSpace ℝ ι_v) :
    storage (S.step ξ v) - storage ξ ≤ supplyRateL2 γ v (S.readout ξ v) := hS.2 ξ v

/-- Trajectory-level one-step dissipation inequality along any input sequence `v`. -/
theorem IsDissipativeSubOp.storage_stateTraj_succ_sub_le
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) (v : ℕ → EuclideanSpace ℝ ι_v) (t : ℕ) :
    storage (S.stateTraj ξ₀ v (t + 1)) - storage (S.stateTraj ξ₀ v t) ≤
      γ ^ 2 * ‖v t‖ ^ 2 - ‖S.eval ξ₀ v t‖ ^ 2 :=
  hS.step_le (S.stateTraj ξ₀ v t) (v t)

/-- Finite-horizon telescoping energy inequality over `Finset.range N` for a dissipative
sub-operator. -/
theorem IsDissipativeSubOp.sum_range_norm_eval_sq_le
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) (v : ℕ → EuclideanSpace ℝ ι_v) (N : ℕ) :
    ∑ t ∈ Finset.range N, ‖S.eval ξ₀ v t‖ ^ 2 ≤
      storage ξ₀ + γ ^ 2 * ∑ t ∈ Finset.range N, ‖v t‖ ^ 2 := by
  have hsum :
      ∑ t ∈ Finset.range N,
          (storage (S.stateTraj ξ₀ v (t + 1)) - storage (S.stateTraj ξ₀ v t)) ≤
        ∑ t ∈ Finset.range N, (γ ^ 2 * ‖v t‖ ^ 2 - ‖S.eval ξ₀ v t‖ ^ 2) :=
    Finset.sum_le_sum fun t _ ↦ hS.storage_stateTraj_succ_sub_le ξ₀ v t
  rw [Finset.sum_range_sub (fun t ↦ storage (S.stateTraj ξ₀ v t)) N, SubOperator.stateTraj_zero,
    Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  linarith [hS.storage_nonneg (S.stateTraj ξ₀ v N)]

/-- Finite-horizon telescoping energy inequality over `t ∈ {0, …, T}` (`Finset.range (T + 1)`):
`∑_{t=0}^T ‖z_t‖² ≤ storage ξ₀ + γ² ∑_{t=0}^T ‖v_t‖²`. -/
theorem IsDissipativeSubOp.sum_norm_eval_sq_le
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) (v : ℕ → EuclideanSpace ℝ ι_v) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ‖S.eval ξ₀ v t‖ ^ 2 ≤
      storage ξ₀ + γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖v t‖ ^ 2 :=
  hS.sum_range_norm_eval_sq_le ξ₀ v (T + 1)

/-- Zero-initial-storage finite-horizon `L₂`-gain bound over `t ∈ {0, …, T}`. -/
theorem IsDissipativeSubOp.sum_norm_eval_sq_le_of_storage_eq_zero
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) {ξ₀ : Ξ} (hξ₀ : storage ξ₀ = 0)
    (v : ℕ → EuclideanSpace ℝ ι_v) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ‖S.eval ξ₀ v t‖ ^ 2 ≤
      γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖v t‖ ^ 2 := by
  simpa [hξ₀] using hS.sum_norm_eval_sq_le ξ₀ v T

/-- Every dissipative state-space sub-operator maps square-summable input sequences
(`Memℓp v 2`) to square-summable output sequences (`Memℓp (S.eval ξ₀ v) 2`) from any initial
state `ξ₀`. -/
theorem IsDissipativeSubOp.memℓp_eval
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) {v : ℕ → EuclideanSpace ℝ ι_v}
    (hv : Memℓp v 2) : Memℓp (S.eval ξ₀ v) 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hv_bound := (memℓp_gen_iff' hp).mp hv
  refine memℓp_gen' (C := storage ξ₀ + γ ^ 2 * ∑' t, ‖v t‖ ^ (2 : ENNReal).toReal) fun s ↦ ?_
  let N : ℕ := s.sup id + 1
  have hs_sub : s ⊆ Finset.range N := fun t ht ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht))
  calc ∑ t ∈ s, ‖S.eval ξ₀ v t‖ ^ (2 : ENNReal).toReal
      = ∑ t ∈ s, ‖S.eval ξ₀ v t‖ ^ 2 := Finset.sum_congr rfl fun t _ ↦ by norm_num
    _ ≤ ∑ t ∈ Finset.range N, ‖S.eval ξ₀ v t‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun t _ _ ↦ sq_nonneg _
    _ ≤ storage ξ₀ + γ ^ 2 * ∑ t ∈ Finset.range N, ‖v t‖ ^ 2 :=
        hS.sum_range_norm_eval_sq_le ξ₀ v N
    _ = storage ξ₀ + γ ^ 2 * ∑ t ∈ Finset.range N, ‖v t‖ ^ (2 : ENNReal).toReal := by
        congr 2; exact Finset.sum_congr rfl fun t _ ↦ by norm_num
    _ ≤ storage ξ₀ + γ ^ 2 * ∑' t, ‖v t‖ ^ (2 : ENNReal).toReal := by
        gcongr; exact hv_bound (Finset.range N)

/-- Infinite-horizon energy inequality for a dissipative sub-operator driven by a square-summable
input sequence `v`. -/
theorem IsDissipativeSubOp.tsum_norm_eval_sq_le
    {S : SubOperator Ξ (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z)} {γ : ℝ} {storage : Ξ → ℝ}
    (hS : IsDissipativeSubOp S γ storage) (ξ₀ : Ξ) {v : ℕ → EuclideanSpace ℝ ι_v}
    (hv : Memℓp v 2) :
    ∑' t, ‖S.eval ξ₀ v t‖ ^ 2 ≤ storage ξ₀ + γ ^ 2 * ∑' t, ‖v t‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hz_sum : Summable (fun t ↦ ‖S.eval ξ₀ v t‖ ^ 2) := by
    simpa using (memℓp_gen_iff hp).mp (hS.memℓp_eval ξ₀ hv)
  have hv_sum : Summable (fun t ↦ ‖v t‖ ^ 2) := by simpa using (memℓp_gen_iff hp).mp hv
  refine Summable.tsum_le_of_sum_range_le hz_sum fun N ↦ ?_
  refine (hS.sum_range_norm_eval_sq_le ξ₀ v N).trans ?_
  gcongr; exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _) hv_sum

end Dissipativity

/-! ### Recurrent Equilibrium Network weights and implicit recurrence -/

/-- Weight matrices `(A₁, B₁, B₂, C₁, D₁₁, D₁₂, C₂, D₂₁, D₂₂)` defining a Recurrent Equilibrium
Network (REN) with hidden-state dimension `c`, neuron count `s`, input index type `ι_v`, and
output index type `ι_z`. -/
@[ext]
structure RENWeights (c s : ℕ) (ι_v ι_z : Type*) where
  /-- State-to-state transition matrix `A₁ ∈ ℝ^{c × c}`. -/
  A₁ : Matrix (Fin c) (Fin c) ℝ
  /-- Activated-neuron-to-state matrix `B₁ ∈ ℝ^{c × s}`. -/
  B₁ : Matrix (Fin c) (Fin s) ℝ
  /-- Input-to-state matrix `B₂ ∈ ℝ^{c × |ι_v|}`. -/
  B₂ : Matrix (Fin c) ι_v ℝ
  /-- State-to-neuron matrix `C₁ ∈ ℝ^{s × c}`. -/
  C₁ : Matrix (Fin s) (Fin c) ℝ
  /-- Neuron-to-neuron implicit feedback matrix `D₁₁ ∈ ℝ^{s × s}`. -/
  D₁₁ : Matrix (Fin s) (Fin s) ℝ
  /-- Input-to-neuron matrix `D₁₂ ∈ ℝ^{s × |ι_v|}`. -/
  D₁₂ : Matrix (Fin s) ι_v ℝ
  /-- State-to-output matrix `C₂ ∈ ℝ^{|ι_z| × c}`. -/
  C₂ : Matrix ι_z (Fin c) ℝ
  /-- Activated-neuron-to-output matrix `D₂₁ ∈ ℝ^{|ι_z| × s}`. -/
  D₂₁ : Matrix ι_z (Fin s) ℝ
  /-- Direct feedthrough matrix `D₂₂ ∈ ℝ^{|ι_z| × |ι_v|}`. -/
  D₂₂ : Matrix ι_z ι_v ℝ

/-- Zero weight bundle for `RENWeights`. -/
instance instZeroRENWeights {c s : ℕ} {ι_v ι_z : Type*} : Zero (RENWeights c s ι_v ι_z) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Default `Inhabited` instance for `RENWeights`, inhabited by `0`. -/
instance instInhabitedRENWeights {c s : ℕ} {ι_v ι_z : Type*} :
    Inhabited (RENWeights c s ι_v ι_z) := ⟨0⟩

@[simp, grind =] theorem RENWeights.zero_A₁ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).A₁ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_B₁ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).B₁ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_B₂ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).B₂ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_C₁ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).C₁ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_D₁₁ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).D₁₁ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_D₁₂ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).D₁₂ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_C₂ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).C₂ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_D₂₁ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).D₂₁ = 0 := rfl
@[simp, grind =] theorem RENWeights.zero_D₂₂ {c s : ℕ} {ι_v ι_z : Type*} :
    (0 : RENWeights c s ι_v ι_z).D₂₂ = 0 := rfl

/-- The `3 × 3` partitioned system matrix `[[A₁, B₁, B₂], [C₁, D₁₁, D₁₂], [C₂, D₂₁, D₂₂]]`
associated with `W : RENWeights c s ι_v ι_z`. -/
def RENWeights.toBlockMatrix {c s : ℕ} {ι_v ι_z : Type*} (W : RENWeights c s ι_v ι_z) :
    Matrix ((Fin c ⊕ Fin s) ⊕ ι_z) ((Fin c ⊕ Fin s) ⊕ ι_v) ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks W.A₁ W.B₁ W.C₁ W.D₁₁) (Matrix.of (Sum.elim W.B₂ W.D₁₂))
    (Matrix.of fun i ↦ Sum.elim (W.C₂ i) (W.D₂₁ i)) W.D₂₂

/-- Action of `RENWeights.toBlockMatrix` on a stacked vector `(ξ_prev, w_ν, v)`. -/
theorem RENWeights.toBlockMatrix_mulVec {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (ξ_prev : Fin c → ℝ) (w_ν : Fin s → ℝ) (v : ι_v → ℝ) :
    W.toBlockMatrix *ᵥ Sum.elim (Sum.elim ξ_prev w_ν) v =
      Sum.elim (Sum.elim (W.A₁ *ᵥ ξ_prev + W.B₁ *ᵥ w_ν + W.B₂ *ᵥ v)
        (W.C₁ *ᵥ ξ_prev + W.D₁₁ *ᵥ w_ν + W.D₁₂ *ᵥ v))
        (W.C₂ *ᵥ ξ_prev + W.D₂₁ *ᵥ w_ν + W.D₂₂ *ᵥ v) := by
  ext ((i | k) | j) <;>
    · simp only [RENWeights.toBlockMatrix, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, add_assoc]
      rfl

/-- Implicit neuron equilibrium map `(ξ, v) ↦ ν` associated with `W : RENWeights c s ι_v ι_z`,
multiplier vector `lam : Fin s → ℝ`, and scalar activation `σ : ℝ → ℝ`. -/
noncomputable def RENWeights.neuronEq {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (lam : Fin s → ℝ) (σ : ℝ → ℝ) (ξ : Fin c → ℝ)
    (v : EuclideanSpace ℝ ι_v) : Fin s → ℝ :=
  renEquilibrium W.D₁₁ lam σ (W.C₁ *ᵥ ξ + W.D₁₂ *ᵥ v.ofLp)

/-- State-space `SubOperator` induced by `W : RENWeights c s ι_v ι_z`, multiplier vector
`lam : Fin s → ℝ`, and activation `σ : ℝ → ℝ`, where internal state `ξ_prev : Fin c → ℝ`
at step `t` represents `ξ_{t-1}` (initialized at `ξ_{-1} = 0`). -/
noncomputable def RENWeights.toSubOp {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (lam : Fin s → ℝ) (σ : ℝ → ℝ) :
    SubOperator (Fin c → ℝ) (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z) where
  step ξ v := W.A₁ *ᵥ ξ + W.B₁ *ᵥ (σ ∘ W.neuronEq lam σ ξ v) + W.B₂ *ᵥ v.ofLp
  readout ξ v := WithLp.toLp 2 (W.C₂ *ᵥ ξ + W.D₂₁ *ᵥ (σ ∘ W.neuronEq lam σ ξ v) + W.D₂₂ *ᵥ v.ofLp)

/-- Definitional unfolding of `RENWeights.neuronEq`. -/
theorem RENWeights.neuronEq_def {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (lam : Fin s → ℝ) (σ : ℝ → ℝ) (ξ : Fin c → ℝ)
    (v : EuclideanSpace ℝ ι_v) :
    W.neuronEq lam σ ξ v = renEquilibrium W.D₁₁ lam σ (W.C₁ *ᵥ ξ + W.D₁₂ *ᵥ v.ofLp) := by rfl

@[simp, grind =] theorem RENWeights.toSubOp_step {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (lam : Fin s → ℝ) (σ : ℝ → ℝ) (ξ : Fin c → ℝ)
    (v : EuclideanSpace ℝ ι_v) :
    (W.toSubOp lam σ).step ξ v =
      W.A₁ *ᵥ ξ + W.B₁ *ᵥ (σ ∘ W.neuronEq lam σ ξ v) + W.B₂ *ᵥ v.ofLp := by rfl

@[simp, grind =] theorem RENWeights.toSubOp_readout {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) (lam : Fin s → ℝ) (σ : ℝ → ℝ) (ξ : Fin c → ℝ)
    (v : EuclideanSpace ℝ ι_v) :
    (W.toSubOp lam σ).readout ξ v =
      WithLp.toLp 2 (W.C₂ *ᵥ ξ + W.D₂₁ *ᵥ (σ ∘ W.neuronEq lam σ ξ v) + W.D₂₂ *ᵥ v.ofLp) := by rfl

/-- Equivalence between the implicit REN recurrence starting from `ξ_{-1} = 0`
(`ξ̃_0 = 0`, `ξ̃_{t+1} = ξ_t`) and the trajectory/evaluation of `W.toSubOp lam σ` from initial
state `0`. -/
theorem RENWeights.recurrence_iff_toSubOp {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v]
    (W : RENWeights c s ι_v ι_z) {lam : Fin s → ℝ} (hlam : ∀ k, 0 < lam k)
    (hD : (2 • Matrix.diagonal lam -
      (Matrix.diagonal lam * W.D₁₁ + W.D₁₁ᵀ * Matrix.diagonal lam)).PosDef)
    {σ : ℝ → ℝ} (hσ : IsSlopeRestricted01 σ) (v : ℕ → EuclideanSpace ℝ ι_v)
    (ξ : ℕ → Fin c → ℝ) (ν : ℕ → Fin s → ℝ) (z : ℕ → EuclideanSpace ℝ ι_z) :
    (∀ t,
      let ξ_prev : Fin c → ℝ := match t with | 0 => 0 | t + 1 => ξ t
      ξ t = W.A₁ *ᵥ ξ_prev + W.B₁ *ᵥ (σ ∘ ν t) + W.B₂ *ᵥ (v t).ofLp ∧
      ν t = W.C₁ *ᵥ ξ_prev + W.D₁₁ *ᵥ (σ ∘ ν t) + W.D₁₂ *ᵥ (v t).ofLp ∧
      (z t).ofLp = W.C₂ *ᵥ ξ_prev + W.D₂₁ *ᵥ (σ ∘ ν t) + W.D₂₂ *ᵥ (v t).ofLp) ↔
      ∀ t,
        ξ t = (W.toSubOp lam σ).stateTraj 0 v (t + 1) ∧
        ν t = W.neuronEq lam σ ((W.toSubOp lam σ).stateTraj 0 v t) (v t) ∧
        z t = (W.toSubOp lam σ).eval 0 v t := by
  let ξ_prev : ℕ → Fin c → ℝ := fun t ↦ match t with | 0 => 0 | t + 1 => ξ t
  constructor
  · intro hrec
    have hstate_ν : ∀ t,
        ξ_prev t = (W.toSubOp lam σ).stateTraj 0 v t ∧
        ν t = W.neuronEq lam σ ((W.toSubOp lam σ).stateTraj 0 v t) (v t) := by
      intro t
      induction t with
      | zero =>
        refine ⟨rfl, renEquilibrium_unique hlam hD hσ ?_⟩
        have h0 : ν 0 = W.C₁ *ᵥ 0 + W.D₁₁ *ᵥ (σ ∘ ν 0) + W.D₁₂ *ᵥ (v 0).ofLp := (hrec 0).2.1
        calc ν 0 = W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v 0 + W.D₁₁ *ᵥ (σ ∘ ν 0) +
              W.D₁₂ *ᵥ (v 0).ofLp := h0
          _ = W.D₁₁ *ᵥ (σ ∘ ν 0) +
              (W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v 0 + W.D₁₂ *ᵥ (v 0).ofLp) := by abel
      | succ t ih =>
        have hprev_succ : ξ_prev (t + 1) = (W.toSubOp lam σ).stateTraj 0 v (t + 1) := by
          have h1 : ξ t = W.A₁ *ᵥ ξ_prev t + W.B₁ *ᵥ (σ ∘ ν t) + W.B₂ *ᵥ (v t).ofLp := (hrec t).1
          change ξ t = _
          rw [h1, ih.1, ih.2]; rfl
        refine ⟨hprev_succ, renEquilibrium_unique hlam hD hσ ?_⟩
        have ht1 : ν (t + 1) = W.C₁ *ᵥ ξ_prev (t + 1) + W.D₁₁ *ᵥ (σ ∘ ν (t + 1)) +
            W.D₁₂ *ᵥ (v (t + 1)).ofLp := (hrec (t + 1)).2.1
        rw [hprev_succ] at ht1
        calc ν (t + 1) = W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v (t + 1) +
              W.D₁₁ *ᵥ (σ ∘ ν (t + 1)) + W.D₁₂ *ᵥ (v (t + 1)).ofLp := ht1
          _ = W.D₁₁ *ᵥ (σ ∘ ν (t + 1)) +
              (W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v (t + 1) +
                W.D₁₂ *ᵥ (v (t + 1)).ofLp) := by abel
    intro t
    obtain ⟨hprev_t, hν_t⟩ := hstate_ν t
    have h1 : ξ t = W.A₁ *ᵥ ξ_prev t + W.B₁ *ᵥ (σ ∘ ν t) + W.B₂ *ᵥ (v t).ofLp := (hrec t).1
    have h3 : (z t).ofLp = W.C₂ *ᵥ ξ_prev t + W.D₂₁ *ᵥ (σ ∘ ν t) + W.D₂₂ *ᵥ (v t).ofLp :=
      (hrec t).2.2
    refine ⟨by rw [h1, hprev_t, hν_t]; rfl, hν_t, ?_⟩
    ext i; have hz_t := congr_fun h3 i; rwa [hprev_t, hν_t] at hz_t
  · intro htraj t
    have hprev_eq : (match t with | 0 => (0 : Fin c → ℝ) | s + 1 => ξ s) =
        (W.toSubOp lam σ).stateTraj 0 v t := by
      cases t with | zero => rfl | succ s => exact (htraj s).1
    obtain ⟨hξ_t, hν_t, hz_t⟩ := htraj t
    dsimp only
    refine ⟨by rw [hprev_eq, hν_t, hξ_t]; rfl, ?_, by rw [hprev_eq, hν_t, hz_t]; rfl⟩
    rw [hprev_eq, hν_t]
    have hspec := renEquilibrium_spec hlam hD hσ
      (W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v t + W.D₁₂ *ᵥ (v t).ofLp)
    calc W.neuronEq lam σ ((W.toSubOp lam σ).stateTraj 0 v t) (v t)
        = W.D₁₁ *ᵥ (σ ∘ W.neuronEq lam σ ((W.toSubOp lam σ).stateTraj 0 v t) (v t)) +
            (W.C₁ *ᵥ (W.toSubOp lam σ).stateTraj 0 v t + W.D₁₂ *ᵥ (v t).ofLp) := hspec
      _ = _ := by abel

/-! ### Revay--Wang--Manchester unconstrained free parametrization -/

/-- Unconstrained real parameter bundle `θ` for the free `L₂`-bounded Recurrent Equilibrium
Network parametrization `Z(θ, γ)` with hidden-state dimension `c`, neuron count `s`, input index
type `ι_v`, and output index type `ι_z`. -/
@[ext]
structure RENFreeParam (c s : ℕ) (ι_v ι_z : Type*) where
  /-- Unconstrained factor `X` in `H = Xᵀ X + I + 𝒞ᵀ 𝒞 + Φ R⁻¹ Φᵀ`. -/
  X : Matrix ((Fin c ⊕ Fin s) ⊕ Fin c) ((Fin c ⊕ Fin s) ⊕ Fin c) ℝ
  /-- Unconstrained skew-symmetry generator `Y₁ ∈ ℝ^{c × c}` in `E`. -/
  Y₁ : Matrix (Fin c) (Fin c) ℝ
  /-- Unconstrained skew-symmetry generator `Y₁₁ ∈ ℝ^{s × s}` in `D₁₁`. -/
  Y₁₁ : Matrix (Fin s) (Fin s) ℝ
  /-- Unconstrained log-multiplier vector `dLambda ∈ ℝ^s` giving `Λ = diag(exp(dLambda))`. -/
  dLambda : Fin s → ℝ
  /-- Unconstrained scaled input-to-state matrix `B₂E = E B₂ ∈ ℝ^{c × |ι_v|}`. -/
  B₂E : Matrix (Fin c) ι_v ℝ
  /-- Unconstrained input-to-neuron matrix `D₁₂ ∈ ℝ^{s × |ι_v|}`. -/
  D₁₂ : Matrix (Fin s) ι_v ℝ
  /-- Unconstrained state-to-output matrix `C₂ ∈ ℝ^{|ι_z| × c}`. -/
  C₂ : Matrix ι_z (Fin c) ℝ
  /-- Unconstrained neuron-to-output matrix `D₂₁ ∈ ℝ^{|ι_z| × s}`. -/
  D₂₁ : Matrix ι_z (Fin s) ℝ
  /-- Unconstrained raw feedthrough matrix `N₂₂ ∈ ℝ^{|ι_z| × |ι_v|}`. -/
  N₂₂ : Matrix ι_z ι_v ℝ

/-- Zero parameter bundle for `RENFreeParam`. -/
instance instZeroRENFreeParam {c s : ℕ} {ι_v ι_z : Type*} : Zero (RENFreeParam c s ι_v ι_z) :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- Default `Inhabited` instance for `RENFreeParam`, inhabited by `0`. -/
instance instInhabitedRENFreeParam {c s : ℕ} {ι_v ι_z : Type*} :
    Inhabited (RENFreeParam c s ι_v ι_z) := ⟨0⟩

/-- Positive multiplier vector `λ_k = exp(θ.dLambda k)` of an unconstrained REN parameter `θ`. -/
@[expose] noncomputable def renFreeLambdaVec {c s : ℕ} {ι_v ι_z : Type*}
    (θ : RENFreeParam c s ι_v ι_z) : Fin s → ℝ := fun k ↦ Real.exp (θ.dLambda k)

/-- Definitional unfolding of `renFreeLambdaVec`. -/
theorem renFreeLambdaVec_def {c s : ℕ} {ι_v ι_z : Type*} (θ : RENFreeParam c s ι_v ι_z)
    (k : Fin s) : renFreeLambdaVec θ k = Real.exp (θ.dLambda k) := rfl

/-- Every coordinate of `renFreeLambdaVec θ` is strictly positive. -/
theorem renFreeLambdaVec_pos {c s : ℕ} {ι_v ι_z : Type*} (θ : RENFreeParam c s ι_v ι_z)
    (k : Fin s) : 0 < renFreeLambdaVec θ k := Real.exp_pos (θ.dLambda k)

section FreeConstruction

variable {c s : ℕ} {ι_v ι_z : Type*} [Fintype ι_v] [Fintype ι_z]

private noncomputable def renFreeD22 (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) : Matrix ι_z ι_v ℝ :=
  (γ / Real.sqrt (Matrix.trace (θ.N₂₂ᵀ * θ.N₂₂) + 1)) • θ.N₂₂
private noncomputable def renFreeR (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) : Matrix ι_v ι_v ℝ := by
  classical exact γ ^ 2 • (1 : Matrix ι_v ι_v ℝ) - (renFreeD22 θ γ)ᵀ * renFreeD22 θ γ
private def renFreeC (θ : RENFreeParam c s ι_v ι_z) :
    Matrix ι_z ((Fin c ⊕ Fin s) ⊕ Fin c) ℝ :=
  Matrix.of fun i ↦ Sum.elim (Sum.elim (θ.C₂ i) (θ.D₂₁ i)) 0
private noncomputable def renFreePhi (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix ((Fin c ⊕ Fin s) ⊕ Fin c) ι_v ℝ :=
  Matrix.of (Sum.elim (Sum.elim (θ.C₂ᵀ * renFreeD22 θ γ)
    (θ.D₂₁ᵀ * renFreeD22 θ γ + Matrix.diagonal (renFreeLambdaVec θ) * θ.D₁₂)) (-θ.B₂E))
private noncomputable def renFreeH (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix ((Fin c ⊕ Fin s) ⊕ Fin c) ((Fin c ⊕ Fin s) ⊕ Fin c) ℝ := by
  classical exact θ.Xᵀ * θ.X + 1 + (renFreeC θ)ᵀ * renFreeC θ +
    renFreePhi θ γ * (renFreeR θ γ)⁻¹ * (renFreePhi θ γ)ᵀ
private lemma trace_transpose_mul_self_nonneg (N : Matrix ι_z ι_v ℝ) :
    0 ≤ Matrix.trace (Nᵀ * N) :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (N i j)
private lemma dotProduct_transpose_mul_self_le_trace (N : Matrix ι_z ι_v ℝ) (v : ι_v → ℝ) :
    v ⬝ᵥ ((Nᵀ * N) *ᵥ v) ≤ Matrix.trace (Nᵀ * N) * (v ⬝ᵥ v) := by
  have lhs_eq : v ⬝ᵥ ((Nᵀ * N) *ᵥ v) = ∑ i : ι_z, (∑ j : ι_v, N i j * v j) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    simp only [dotProduct, Matrix.mulVec, sq]
  have rhs_eq : Matrix.trace (Nᵀ * N) = ∑ i : ι_z, ∑ j : ι_v, (N i j) ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  have hvv : v ⬝ᵥ v = ∑ j : ι_v, (v j) ^ 2 := by simp [dotProduct, sq]
  rw [lhs_eq, rhs_eq, hvv, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (N i) v

private lemma renFreeR_posDef (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeR θ γ).PosDef := by
  classical
  have hR_eq : renFreeR θ γ =
      γ ^ 2 • (1 : Matrix ι_v ι_v ℝ) - (renFreeD22 θ γ)ᵀ * renFreeD22 θ γ := by
    simp [renFreeR]
  have hR_symm : (renFreeR θ γ).IsHermitian := by
    rw [hR_eq]
    exact ((Matrix.PosDef.one.smul (sq_pos_of_pos hγ)).isHermitian).sub
      (Matrix.posSemidef_conjTranspose_mul_self (renFreeD22 θ γ)).isHermitian
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hR_symm fun v hv ↦ ?_
  rw [star_trivial, hR_eq]
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.mp hv
  have hv_pos : 0 < v ⬝ᵥ v :=
    (mul_self_pos.mpr hj₀).trans_le
      (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ j₀))
  let τ : ℝ := Matrix.trace (θ.N₂₂ᵀ * θ.N₂₂)
  have hτ1_pos : 0 < τ + 1 := by linarith [trace_transpose_mul_self_nonneg θ.N₂₂]
  have hD22_eq : (renFreeD22 θ γ)ᵀ * renFreeD22 θ γ = (γ ^ 2 / (τ + 1)) • (θ.N₂₂ᵀ * θ.N₂₂) := by
    simp only [renFreeD22, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hτ1_pos.le]
  rw [hD22_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hγ2_pos : 0 < γ ^ 2 := sq_pos_of_pos hγ
  have hfrac_le : (γ ^ 2 / (τ + 1)) * (v ⬝ᵥ ((θ.N₂₂ᵀ * θ.N₂₂) *ᵥ v)) ≤
      (γ ^ 2 * τ / (τ + 1)) * (v ⬝ᵥ v) := by
    calc (γ ^ 2 / (τ + 1)) * (v ⬝ᵥ ((θ.N₂₂ᵀ * θ.N₂₂) *ᵥ v))
        ≤ (γ ^ 2 / (τ + 1)) * (τ * (v ⬝ᵥ v)) :=
          mul_le_mul_of_nonneg_left (dotProduct_transpose_mul_self_le_trace θ.N₂₂ v)
            (div_nonneg hγ2_pos.le hτ1_pos.le)
      _ = (γ ^ 2 * τ / (τ + 1)) * (v ⬝ᵥ v) := by ring
  have hdiff : γ ^ 2 - γ ^ 2 * τ / (τ + 1) = γ ^ 2 / (τ + 1) := by field_simp [hτ1_pos.ne']; ring
  have hpos_coeff : 0 < γ ^ 2 - γ ^ 2 * τ / (τ + 1) := hdiff ▸ div_pos hγ2_pos hτ1_pos
  nlinarith

private lemma renFreeH_posDef (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeH θ γ).PosDef := by
  classical
  have hH_eq : renFreeH θ γ = θ.Xᵀ * θ.X + 1 + (renFreeC θ)ᵀ * renFreeC θ +
      renFreePhi θ γ * (renFreeR θ γ)⁻¹ * (renFreePhi θ γ)ᵀ := by
    simp [renFreeH]
  rw [hH_eq]
  have hRinv : (renFreeR θ γ)⁻¹.PosDef := (renFreeR_posDef θ hγ).inv
  have hX : (θ.Xᵀ * θ.X).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self θ.X
  have hC : ((renFreeC θ)ᵀ * renFreeC θ).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self (renFreeC θ)
  have hPhi : (renFreePhi θ γ * (renFreeR θ γ)⁻¹ * (renFreePhi θ γ)ᵀ).PosSemidef := by
    have hRinv_symm : ((renFreeR θ γ)⁻¹)ᵀ = (renFreeR θ γ)⁻¹ := hRinv.isHermitian
    have hsymm : (renFreePhi θ γ * (renFreeR θ γ)⁻¹ * (renFreePhi θ γ)ᵀ).IsHermitian := by
      simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc,
        hRinv_symm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun ψ ↦ ?_
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
    have hp := hRinv.posSemidef.dotProduct_mulVec_nonneg ((renFreePhi θ γ)ᵀ *ᵥ ψ)
    rwa [star_trivial] at hp
  exact ((Matrix.PosDef.posSemidef_add hX Matrix.PosDef.one).add_posSemidef hC).add_posSemidef hPhi

private noncomputable def renFreeBlock₁₁ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin c) ℝ := (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl)
private noncomputable def renFreeBlock₂₁ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin s) (Fin c) ℝ := (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inl)
private noncomputable def renFreeBlock₂₂ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin s) (Fin s) ℝ := (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inr) (Sum.inl ∘ Sum.inr)
private noncomputable def renFreeBlock₃₁ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin c) ℝ := (renFreeH θ γ).submatrix Sum.inr (Sum.inl ∘ Sum.inl)
private noncomputable def renFreeBlock₃₂ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin s) ℝ := (renFreeH θ γ).submatrix Sum.inr (Sum.inl ∘ Sum.inr)
private noncomputable def renFreeBlock₃₃ (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin c) ℝ := (renFreeH θ γ).submatrix Sum.inr Sum.inr
private noncomputable def renFreeE (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin c) ℝ :=
  (1 / 2 : ℝ) • (renFreeBlock₃₃ θ γ + renFreeBlock₁₁ θ γ + θ.Y₁ - θ.Y₁ᵀ)
private lemma renFreeBlock₁₁_posDef (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeBlock₁₁ θ γ).PosDef :=
  (renFreeH_posDef θ hγ).submatrix (Sum.inl_injective.comp Sum.inl_injective)
private lemma renFreeBlock₂₂_posDef (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeBlock₂₂ θ γ).PosDef :=
  (renFreeH_posDef θ hγ).submatrix (Sum.inl_injective.comp Sum.inr_injective)
private lemma renFreeBlock₃₃_posDef (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeBlock₃₃ θ γ).PosDef := (renFreeH_posDef θ hγ).submatrix Sum.inr_injective

private lemma renFreeE_isUnit (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (renFreeE θ γ) := by
  have h11 := renFreeBlock₁₁_posDef θ hγ
  have h33 := renFreeBlock₃₃_posDef θ hγ
  have h11_symm : (renFreeBlock₁₁ θ γ)ᵀ = renFreeBlock₁₁ θ γ := h11.isHermitian
  have h33_symm : (renFreeBlock₃₃ θ γ)ᵀ = renFreeBlock₃₃ θ γ := h33.isHermitian
  have hEEt : renFreeE θ γ + (renFreeE θ γ)ᵀ = renFreeBlock₃₃ θ γ + renFreeBlock₁₁ θ γ := by
    ext i j
    have h11_ij := congr_fun (congr_fun h11_symm i) j
    have h33_ij := congr_fun (congr_fun h33_symm i) j
    simp only [renFreeE, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.transpose_apply, smul_eq_mul] at h11_ij h33_ij ⊢
    linarith
  exact isUnit_of_add_transpose_posDef (hEEt ▸ h33.add h11)

private lemma renFreeH_quad_blocks (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ)
    (ξ_prev : Fin c → ℝ) (w_ν : Fin s → ℝ) (ξ_next : Fin c → ℝ) :
    let ψ := Sum.elim (Sum.elim ξ_prev w_ν) (-ξ_next)
    ψ ⬝ᵥ (renFreeH θ γ *ᵥ ψ) =
      ξ_prev ⬝ᵥ (renFreeBlock₁₁ θ γ *ᵥ ξ_prev) +
      w_ν ⬝ᵥ (renFreeBlock₂₂ θ γ *ᵥ w_ν) +
      ξ_next ⬝ᵥ (renFreeBlock₃₃ θ γ *ᵥ ξ_next) +
      2 * (w_ν ⬝ᵥ (renFreeBlock₂₁ θ γ *ᵥ ξ_prev)) -
      2 * (ξ_next ⬝ᵥ (renFreeBlock₃₁ θ γ *ᵥ ξ_prev)) -
      2 * (ξ_next ⬝ᵥ (renFreeBlock₃₂ θ γ *ᵥ w_ν)) := by
  intro ψ
  have hH_symm : (renFreeH θ γ)ᵀ = renFreeH θ γ := (renFreeH_posDef θ hγ).isHermitian
  have h12 : ξ_prev ⬝ᵥ ((renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) *ᵥ w_ν) =
      w_ν ⬝ᵥ (renFreeBlock₂₁ θ γ *ᵥ ξ_prev) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]; congr 2; ext k i
    simpa [renFreeBlock₂₁] using
      (congr_fun (congr_fun hH_symm (Sum.inl (Sum.inl i))) (Sum.inl (Sum.inr k))).symm
  have h13 : ξ_prev ⬝ᵥ ((renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inl) Sum.inr *ᵥ ξ_next) =
      ξ_next ⬝ᵥ (renFreeBlock₃₁ θ γ *ᵥ ξ_prev) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]; congr 2; ext j i
    simpa [renFreeBlock₃₁] using
      (congr_fun (congr_fun hH_symm (Sum.inl (Sum.inl i))) (Sum.inr j)).symm
  have h23 : w_ν ⬝ᵥ ((renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inr) Sum.inr *ᵥ ξ_next) =
      ξ_next ⬝ᵥ (renFreeBlock₃₂ θ γ *ᵥ w_ν) := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]; congr 2; ext j k
    simpa [renFreeBlock₃₂] using
      (congr_fun (congr_fun hH_symm (Sum.inl (Sum.inr k))) (Sum.inr j)).symm
  have hsplit : renFreeH θ γ *ᵥ ψ =
      Sum.elim
        (Sum.elim
          (renFreeBlock₁₁ θ γ *ᵥ ξ_prev +
            (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inr) *ᵥ w_ν -
            (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inl) Sum.inr *ᵥ ξ_next)
          (renFreeBlock₂₁ θ γ *ᵥ ξ_prev + renFreeBlock₂₂ θ γ *ᵥ w_ν -
            (renFreeH θ γ).submatrix (Sum.inl ∘ Sum.inr) Sum.inr *ᵥ ξ_next))
        (renFreeBlock₃₁ θ γ *ᵥ ξ_prev + renFreeBlock₃₂ θ γ *ᵥ w_ν -
          renFreeBlock₃₃ θ γ *ᵥ ξ_next) := by
    ext idx
    rcases idx with (i | k) | j <;>
      simp [ψ, renFreeBlock₁₁, renFreeBlock₂₁, renFreeBlock₂₂, renFreeBlock₃₁, renFreeBlock₃₂,
        renFreeBlock₃₃, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg, add_assoc]
  rw [hsplit]
  simp only [ψ, sumElim_dotProduct_sumElim, dotProduct_sub, dotProduct_add, neg_dotProduct,
    h12, h13, h23]
  ring

/-- Lyapunov storage matrix `P(θ, γ) ∈ ℝ^{c × c}` associated with the free REN parametrization,
equal to the `(1, 1)`-block `H₁₁` when `0 < γ` and the identity matrix `1` when `γ ≤ 0`. -/
noncomputable def renFreeLyapunovP (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    Matrix (Fin c) (Fin c) ℝ := if 0 < γ then renFreeBlock₁₁ θ γ else 1

/-- Positive definiteness of the Lyapunov matrix `renFreeLyapunovP θ γ`. -/
theorem renFreeLyapunovP_posDef (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    (renFreeLyapunovP θ γ).PosDef := by
  by_cases hγ : 0 < γ <;> simp only [renFreeLyapunovP, hγ, ↓reduceIte]
  · exact renFreeBlock₁₁_posDef θ hγ
  · exact Matrix.PosDef.one

/-- Symmetry of the Lyapunov matrix `renFreeLyapunovP θ γ`. -/
theorem renFreeLyapunovP_isSymm (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    (renFreeLyapunovP θ γ).IsSymm := (renFreeLyapunovP_posDef θ γ).isHermitian

/-- Revay--Wang--Manchester unconstrained free parametrization `Z(θ, γ)` mapping any free
parameter bundle `θ : RENFreeParam c s ι_v ι_z` and gain bound `γ : ℝ` to well-posed,
`L₂`-dissipative `RENWeights` (returning `0` when `γ ≤ 0`). -/
noncomputable def renFreeWeights (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    RENWeights c s ι_v ι_z :=
  if 0 < γ then
    let Λinv := Matrix.diagonal fun k ↦ Real.exp (-θ.dLambda k)
    let E := renFreeE θ γ
    { A₁ := E⁻¹ * renFreeBlock₃₁ θ γ, B₁ := E⁻¹ * renFreeBlock₃₂ θ γ, B₂ := E⁻¹ * θ.B₂E,
      C₁ := -(Λinv * renFreeBlock₂₁ θ γ),
      D₁₁ := 1 - (1 / 2 : ℝ) • (Λinv * (renFreeBlock₂₂ θ γ + θ.Y₁₁ - θ.Y₁₁ᵀ)),
      D₁₂ := θ.D₁₂, C₂ := θ.C₂, D₂₁ := θ.D₂₁, D₂₂ := renFreeD22 θ γ }
  else 0

/-- For `γ ≤ 0`, `renFreeWeights θ γ` reduces to the zero weight bundle. -/
theorem renFreeWeights_of_nonpos (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : γ ≤ 0) :
    renFreeWeights θ γ = 0 := by simp [renFreeWeights, not_lt.mpr hγ]

@[simp] theorem renFreeWeights_D₁₂ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeWeights θ γ).D₁₂ = θ.D₁₂ := by simp [renFreeWeights, hγ]
@[simp] theorem renFreeWeights_C₂ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeWeights θ γ).C₂ = θ.C₂ := by simp [renFreeWeights, hγ]
@[simp] theorem renFreeWeights_D₂₁ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeWeights θ γ).D₂₁ = θ.D₂₁ := by simp [renFreeWeights, hγ]
/-- Explicit direct feedthrough formula for `(renFreeWeights θ γ).D₂₂` when `0 < γ`. -/
theorem renFreeWeights_D₂₂ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    (renFreeWeights θ γ).D₂₂ = (γ / Real.sqrt (Matrix.trace (θ.N₂₂ᵀ * θ.N₂₂) + 1)) • θ.N₂₂ := by
  simp [renFreeWeights, renFreeD22, hγ]

/-- Strict positive alignment between `θ.B₂E *ᵥ v` and `(renFreeWeights θ γ).B₂ *ᵥ v` whenever
`0 < γ` and `θ.B₂E *ᵥ v ≠ 0`. -/
theorem dotProduct_renFreeWeights_B₂_pos (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ)
    {v : ι_v → ℝ} (hv : θ.B₂E *ᵥ v ≠ 0) :
    0 < (θ.B₂E *ᵥ v) ⬝ᵥ ((renFreeWeights θ γ).B₂ *ᵥ v) := by
  let u := θ.B₂E *ᵥ v
  let y := (renFreeWeights θ γ).B₂ *ᵥ v
  have hEy : renFreeE θ γ *ᵥ y = u := by
    have hB₂ : (renFreeWeights θ γ).B₂ = (renFreeE θ γ)⁻¹ * θ.B₂E := by simp [renFreeWeights, hγ]
    rw [show y = (renFreeWeights θ γ).B₂ *ᵥ v from rfl, hB₂, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, mul_inv_of_isUnit (renFreeE_isUnit θ hγ), Matrix.one_mul]
  have hy_ne : y ≠ 0 := fun h0 ↦ hv (by change u = 0; rw [← hEy, h0, Matrix.mulVec_zero])
  have hpos := ((renFreeBlock₃₃_posDef θ hγ).add (renFreeBlock₁₁_posDef θ hγ)).dotProduct_mulVec_pos
    hy_ne
  rw [star_trivial] at hpos
  have hexp : 2 * (u ⬝ᵥ y) = y ⬝ᵥ ((renFreeBlock₃₃ θ γ + renFreeBlock₁₁ θ γ) *ᵥ y) := by
    have hskew := dotProduct_skew_self θ.Y₁ y
    rw [← hEy, dotProduct_comm]
    simp only [renFreeE, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, add_sub_assoc,
      Matrix.add_mulVec, dotProduct_add]
    linarith
  linarith

/-- Strict feedthrough bound `γ² I - D₂₂ᵀ D₂₂ ≻ 0` for `renFreeWeights θ γ` whenever `0 < γ`. -/
theorem renFreeWeights_feedthrough_posDef [DecidableEq ι_v] (θ : RENFreeParam c s ι_v ι_z)
    {γ : ℝ} (hγ : 0 < γ) :
    (γ ^ 2 • (1 : Matrix ι_v ι_v ℝ) -
      (renFreeWeights θ γ).D₂₂ᵀ * (renFreeWeights θ γ).D₂₂).PosDef := by
  have hD22 : (renFreeWeights θ γ).D₂₂ = renFreeD22 θ γ := by simp [renFreeWeights, hγ]
  have hR_eq : γ ^ 2 • (1 : Matrix ι_v ι_v ℝ) -
      (renFreeWeights θ γ).D₂₂ᵀ * (renFreeWeights θ γ).D₂₂ = renFreeR θ γ := by
    rw [hD22]; ext i j; by_cases hij : i = j <;> simp [renFreeR, hij]
  rw [hR_eq]; exact renFreeR_posDef θ hγ

private lemma renFreeWeights_mul_D₁₁ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ) :
    Matrix.diagonal (renFreeLambdaVec θ) * (renFreeWeights θ γ).D₁₁ =
      Matrix.diagonal (renFreeLambdaVec θ) -
        (1 / 2 : ℝ) • (renFreeBlock₂₂ θ γ + θ.Y₁₁ - θ.Y₁₁ᵀ) := by
  let Λ := Matrix.diagonal (renFreeLambdaVec θ)
  let Λinv : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal (fun k ↦ Real.exp (-θ.dLambda k))
  have hΛ_inv : Λ * Λinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    simp [renFreeLambdaVec, ← Real.exp_add]
  have hD11 : (renFreeWeights θ γ).D₁₁ =
      1 - (1 / 2 : ℝ) • (Λinv * (renFreeBlock₂₂ θ γ + θ.Y₁₁ - θ.Y₁₁ᵀ)) := by
    simp [renFreeWeights, hγ, Λinv]
  rw [hD11, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hΛ_inv,
    Matrix.one_mul]

private lemma renFreeWeights_wellPosed_eq_block₂₂ (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ}
    (hγ : 0 < γ) :
    let Λ := Matrix.diagonal (renFreeLambdaVec θ)
    let W := renFreeWeights θ γ
    2 • Λ - (Λ * W.D₁₁ + W.D₁₁ᵀ * Λ) = renFreeBlock₂₂ θ γ := by
  intro Λ W
  have hΛD11 : Λ * W.D₁₁ = Λ - (1 / 2 : ℝ) • (renFreeBlock₂₂ θ γ + θ.Y₁₁ - θ.Y₁₁ᵀ) :=
    renFreeWeights_mul_D₁₁ θ hγ
  have hH22_symm : (renFreeBlock₂₂ θ γ)ᵀ = renFreeBlock₂₂ θ γ :=
    (renFreeBlock₂₂_posDef θ hγ).isHermitian
  have hΛ_symm : Λᵀ = Λ := Matrix.diagonal_transpose _
  have hD11T_Λ : W.D₁₁ᵀ * Λ = Λ - (1 / 2 : ℝ) • (renFreeBlock₂₂ θ γ + θ.Y₁₁ᵀ - θ.Y₁₁) := by
    calc W.D₁₁ᵀ * Λ = (Λ * W.D₁₁)ᵀ := by rw [Matrix.transpose_mul, hΛ_symm]
      _ = Λ - (1 / 2 : ℝ) • (renFreeBlock₂₂ θ γ + θ.Y₁₁ᵀ - θ.Y₁₁) := by
          rw [hΛD11]; ext i j
          have hij := congr_fun (congr_fun hH22_symm i) j
          have hΛij := congr_fun (congr_fun hΛ_symm i) j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
            Matrix.transpose_apply, smul_eq_mul] at hij hΛij ⊢
          linarith
  rw [hΛD11, hD11T_Λ, two_smul]
  ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Unconditional positive definiteness of `2 • Λ - (Λ * D₁₁ + D₁₁ᵀ * Λ)` for the free
parametrization `renFreeWeights θ γ` across all `θ` and `γ`. -/
theorem renFreeWeights_wellPosed_posDef (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) :
    let Λ := Matrix.diagonal (renFreeLambdaVec θ)
    let W := renFreeWeights θ γ
    (2 • Λ - (Λ * W.D₁₁ + W.D₁₁ᵀ * Λ)).PosDef := by
  by_cases hγ : 0 < γ
  · dsimp only; rw [renFreeWeights_wellPosed_eq_block₂₂ θ hγ]; exact renFreeBlock₂₂_posDef θ hγ
  · dsimp only; rw [renFreeWeights_of_nonpos θ (not_lt.mp hγ)]
    simp only [RENWeights.zero_D₁₁, Matrix.mul_zero, Matrix.transpose_zero, Matrix.zero_mul,
      add_zero, sub_zero, two_smul]
    have hdiag := Matrix.PosDef.diagonal (renFreeLambdaVec_pos θ)
    exact hdiag.add hdiag

/-- **Algebraic step-dissipation and strict neuron-margin inequality**: for any `0 < γ`, any
unconstrained `θ : RENFreeParam c s ι_v ι_z`, and **arbitrary** vectors `ξ_prev : Fin c → ℝ`,
`w_ν : Fin s → ℝ`, and `v : ι_v → ℝ` (without assuming `w_ν = σ ∘ ν`), the linear combinations
`ξ_next`, `ν`, and `z` generated by `W = renFreeWeights θ γ` satisfy
`(ξ_nextᵀ P ξ_next - ξ_prevᵀ P ξ_prev) + 2 w_νᵀ Λ (ν - w_ν) + ‖w_ν‖² + ‖z‖² ≤ γ² ‖v‖²`. -/
theorem renFreeWeights_step_ineq (θ : RENFreeParam c s ι_v ι_z) {γ : ℝ} (hγ : 0 < γ)
    (ξ_prev : Fin c → ℝ) (w_ν : Fin s → ℝ) (v : ι_v → ℝ) :
    let W := renFreeWeights θ γ
    let P := renFreeLyapunovP θ γ
    let Λ := Matrix.diagonal (renFreeLambdaVec θ)
    let ξ_next := W.A₁ *ᵥ ξ_prev + W.B₁ *ᵥ w_ν + W.B₂ *ᵥ v
    let ν := W.C₁ *ᵥ ξ_prev + W.D₁₁ *ᵥ w_ν + W.D₁₂ *ᵥ v
    let z := W.C₂ *ᵥ ξ_prev + W.D₂₁ *ᵥ w_ν + W.D₂₂ *ᵥ v
    (ξ_next ⬝ᵥ (P *ᵥ ξ_next) - ξ_prev ⬝ᵥ (P *ᵥ ξ_prev)) +
      2 * (w_ν ⬝ᵥ (Λ *ᵥ (ν - w_ν))) + (w_ν ⬝ᵥ w_ν) + (z ⬝ᵥ z) ≤ γ ^ 2 * (v ⬝ᵥ v) := by
  classical
  intro W P Λ ξ_next ν z
  let ψ : (Fin c ⊕ Fin s) ⊕ Fin c → ℝ := Sum.elim (Sum.elim ξ_prev w_ν) (-ξ_next)
  have hP_eq : P = renFreeBlock₁₁ θ γ := by simp [P, renFreeLyapunovP, hγ]
  have hE_mul_inv : renFreeE θ γ * (renFreeE θ γ)⁻¹ = 1 := mul_inv_of_isUnit (renFreeE_isUnit θ hγ)
  have hE_ξ : renFreeE θ γ *ᵥ ξ_next =
      renFreeBlock₃₁ θ γ *ᵥ ξ_prev + renFreeBlock₃₂ θ γ *ᵥ w_ν + θ.B₂E *ᵥ v := by
    have hξ_def : ξ_next = ((renFreeE θ γ)⁻¹ * renFreeBlock₃₁ θ γ) *ᵥ ξ_prev +
        ((renFreeE θ γ)⁻¹ * renFreeBlock₃₂ θ γ) *ᵥ w_ν + ((renFreeE θ γ)⁻¹ * θ.B₂E) *ᵥ v := by
      simp [ξ_next, W, renFreeWeights, hγ]
    rw [hξ_def, Matrix.mulVec_add, Matrix.mulVec_add]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hE_mul_inv, Matrix.one_mul]
  have hH33_quad : ξ_next ⬝ᵥ (renFreeBlock₃₃ θ γ *ᵥ ξ_next) =
      2 * (ξ_next ⬝ᵥ (renFreeE θ γ *ᵥ ξ_next)) - ξ_next ⬝ᵥ (P *ᵥ ξ_next) := by
    have hskew := dotProduct_skew_self θ.Y₁ ξ_next
    rw [hP_eq]
    have hexp : 2 * (ξ_next ⬝ᵥ (renFreeE θ γ *ᵥ ξ_next)) =
        ξ_next ⬝ᵥ (renFreeBlock₃₃ θ γ *ᵥ ξ_next) + ξ_next ⬝ᵥ (renFreeBlock₁₁ θ γ *ᵥ ξ_next) +
        ξ_next ⬝ᵥ ((θ.Y₁ - θ.Y₁ᵀ) *ᵥ ξ_next) := by
      simp only [renFreeE, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        add_sub_assoc, Matrix.add_mulVec, dotProduct_add]; ring
    linarith
  have hH21_eq : renFreeBlock₂₁ θ γ = -(Λ * W.C₁) := by
    let Λinv : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal (fun k ↦ Real.exp (-θ.dLambda k))
    have hΛ_inv : Λ * Λinv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with k; simp [renFreeLambdaVec, ← Real.exp_add]
    have hC1 : W.C₁ = -(Λinv * renFreeBlock₂₁ θ γ) := by simp [W, renFreeWeights, hγ, Λinv]
    rw [hC1, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hΛ_inv, Matrix.one_mul]
  have hneuron_quad : w_ν ⬝ᵥ (renFreeBlock₂₂ θ γ *ᵥ w_ν) +
      2 * (w_ν ⬝ᵥ (renFreeBlock₂₁ θ γ *ᵥ ξ_prev)) =
      -2 * (w_ν ⬝ᵥ (Λ *ᵥ (ν - w_ν))) + 2 * (w_ν ⬝ᵥ ((Λ * θ.D₁₂) *ᵥ v)) := by
    have hΛD11 : Λ * W.D₁₁ = Λ - (1 / 2 : ℝ) • (renFreeBlock₂₂ θ γ + θ.Y₁₁ - θ.Y₁₁ᵀ) :=
      renFreeWeights_mul_D₁₁ θ hγ
    have hH22_quad : w_ν ⬝ᵥ (renFreeBlock₂₂ θ γ *ᵥ w_ν) =
        2 * (w_ν ⬝ᵥ (Λ *ᵥ w_ν)) - 2 * (w_ν ⬝ᵥ ((Λ * W.D₁₁) *ᵥ w_ν)) := by
      have hskew := dotProduct_skew_self θ.Y₁₁ w_ν
      have hexp : w_ν ⬝ᵥ ((Λ * W.D₁₁) *ᵥ w_ν) =
          w_ν ⬝ᵥ (Λ *ᵥ w_ν) - (1 / 2 : ℝ) * (w_ν ⬝ᵥ (renFreeBlock₂₂ θ γ *ᵥ w_ν)) -
          (1 / 2 : ℝ) * (w_ν ⬝ᵥ ((θ.Y₁₁ - θ.Y₁₁ᵀ) *ᵥ w_ν)) := by
        rw [hΛD11]
        simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, add_sub_assoc, Matrix.add_mulVec, dotProduct_add]; ring
      linarith
    have hD12 : W.D₁₂ = θ.D₁₂ := by simp [W, renFreeWeights, hγ]
    rw [hH22_quad, hH21_eq]
    simp only [ν, hD12, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_sub,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_add]; ring
  have hψH_simplified : ψ ⬝ᵥ (renFreeH θ γ *ᵥ ψ) =
      (ξ_prev ⬝ᵥ (P *ᵥ ξ_prev) - ξ_next ⬝ᵥ (P *ᵥ ξ_next)) -
      2 * (w_ν ⬝ᵥ (Λ *ᵥ (ν - w_ν))) +
      2 * (w_ν ⬝ᵥ ((Λ * θ.D₁₂) *ᵥ v)) + 2 * (ξ_next ⬝ᵥ (θ.B₂E *ᵥ v)) := by
    have hblocks := renFreeH_quad_blocks θ hγ ξ_prev w_ν ξ_next
    dsimp only at hblocks; rw [← hP_eq] at hblocks
    have hE_dot : ξ_next ⬝ᵥ (renFreeE θ γ *ᵥ ξ_next) =
        ξ_next ⬝ᵥ (renFreeBlock₃₁ θ γ *ᵥ ξ_prev) +
        ξ_next ⬝ᵥ (renFreeBlock₃₂ θ γ *ᵥ w_ν) + ξ_next ⬝ᵥ (θ.B₂E *ᵥ v) := by
      rw [hE_ξ, dotProduct_add, dotProduct_add]
    linarith [hblocks, hH33_quad, hneuron_quad, hE_dot]
  let R := renFreeR θ γ
  let u_φ : ι_v → ℝ := (renFreePhi θ γ)ᵀ *ᵥ ψ
  have hCψ : renFreeC θ *ᵥ ψ = θ.C₂ *ᵥ ξ_prev + θ.D₂₁ *ᵥ w_ν := by
    ext i; simp [renFreeC, ψ, Matrix.mulVec, sumElim_dotProduct_sumElim]
  have hz_eq : z = renFreeC θ *ᵥ ψ + renFreeD22 θ γ *ᵥ v := by
    rw [hCψ]; simp [z, W, renFreeWeights, hγ, add_assoc]
  have huφ_v : u_φ ⬝ᵥ v =
      (renFreeC θ *ᵥ ψ) ⬝ᵥ (renFreeD22 θ γ *ᵥ v) +
      w_ν ⬝ᵥ ((Λ * θ.D₁₂) *ᵥ v) + ξ_next ⬝ᵥ (θ.B₂E *ᵥ v) := by
    have h1 : u_φ ⬝ᵥ v = ψ ⬝ᵥ (renFreePhi θ γ *ᵥ v) :=
      (dotProduct_transpose_mulVec (renFreePhi θ γ) ψ v).symm
    have hPhi_v : renFreePhi θ γ *ᵥ v = Sum.elim
        (Sum.elim ((θ.C₂ᵀ * renFreeD22 θ γ) *ᵥ v)
          ((θ.D₂₁ᵀ * renFreeD22 θ γ + Λ * θ.D₁₂) *ᵥ v)) ((-θ.B₂E) *ᵥ v) := by
      ext idx; rcases idx with (i | k) | j <;> rfl
    rw [h1, hPhi_v]
    dsimp only [ψ]
    rw [sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim, Matrix.add_mulVec,
      Matrix.neg_mulVec, dotProduct_add, dotProduct_neg, neg_dotProduct, neg_neg,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec θ.C₂ᵀ, Matrix.transpose_transpose,
      dotProduct_transpose_mulVec θ.D₂₁ᵀ, Matrix.transpose_transpose, hCψ]
    simp only [add_dotProduct]
    ring
  have hz_sq : z ⬝ᵥ z = (renFreeC θ *ᵥ ψ) ⬝ᵥ (renFreeC θ *ᵥ ψ) +
      2 * ((renFreeC θ *ᵥ ψ) ⬝ᵥ (renFreeD22 θ γ *ᵥ v)) +
      γ ^ 2 * (v ⬝ᵥ v) - v ⬝ᵥ (R *ᵥ v) := by
    have hR_def : R = γ ^ 2 • (1 : Matrix ι_v ι_v ℝ) - (renFreeD22 θ γ)ᵀ * renFreeD22 θ γ := by
      simp [R, renFreeR]
    have hD22_v : (renFreeD22 θ γ *ᵥ v) ⬝ᵥ (renFreeD22 θ γ *ᵥ v) =
        γ ^ 2 * (v ⬝ᵥ v) - v ⬝ᵥ (R *ᵥ v) := by
      have h1 : (renFreeD22 θ γ *ᵥ v) ⬝ᵥ (renFreeD22 θ γ *ᵥ v) =
          v ⬝ᵥ (((renFreeD22 θ γ)ᵀ * renFreeD22 θ γ) *ᵥ v) := by
        rw [dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [h1, hR_def]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    rw [hz_eq]
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm (renFreeD22 θ γ *ᵥ v), hD22_v]
    ring
  have hψH_def : ψ ⬝ᵥ (renFreeH θ γ *ᵥ ψ) = (θ.X *ᵥ ψ) ⬝ᵥ (θ.X *ᵥ ψ) +
      (ξ_prev ⬝ᵥ ξ_prev + w_ν ⬝ᵥ w_ν + ξ_next ⬝ᵥ ξ_next) +
      (renFreeC θ *ᵥ ψ) ⬝ᵥ (renFreeC θ *ᵥ ψ) + u_φ ⬝ᵥ (R⁻¹ *ᵥ u_φ) := by
    have hH_eq : renFreeH θ γ = θ.Xᵀ * θ.X + 1 + (renFreeC θ)ᵀ * renFreeC θ +
        renFreePhi θ γ * R⁻¹ * (renFreePhi θ γ)ᵀ := by simp [renFreeH, R]
    have hXψ : ψ ⬝ᵥ ((θ.Xᵀ * θ.X) *ᵥ ψ) = (θ.X *ᵥ ψ) ⬝ᵥ (θ.X *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    have hCψ_sq : ψ ⬝ᵥ (((renFreeC θ)ᵀ * renFreeC θ) *ᵥ ψ) =
        (renFreeC θ *ᵥ ψ) ⬝ᵥ (renFreeC θ *ᵥ ψ) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec, Matrix.transpose_transpose]
    have hPhi_sq : ψ ⬝ᵥ ((renFreePhi θ γ * R⁻¹ * (renFreePhi θ γ)ᵀ) *ᵥ ψ) =
        u_φ ⬝ᵥ (R⁻¹ *ᵥ u_φ) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec]
    have h1ψ : ψ ⬝ᵥ ψ = ξ_prev ⬝ᵥ ξ_prev + w_ν ⬝ᵥ w_ν + ξ_next ⬝ᵥ ξ_next := by
      simp [ψ, sumElim_dotProduct_sumElim, add_assoc]
    rw [hH_eq]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    rw [hXψ, h1ψ, hCψ_sq, hPhi_sq]
  have hR_pos : R.PosDef := renFreeR_posDef θ hγ
  have hR_symm : Rᵀ = R := hR_pos.isHermitian
  have hR_mul_inv : R * R⁻¹ = 1 := mul_inv_of_isUnit hR_pos.isUnit
  let q : ι_v → ℝ := R⁻¹ *ᵥ u_φ - v
  have hRq_nonneg : 0 ≤ q ⬝ᵥ (R *ᵥ q) := by
    have hp := hR_pos.posSemidef.dotProduct_mulVec_nonneg q
    rwa [star_trivial] at hp
  have hRq_eq : q ⬝ᵥ (R *ᵥ q) = u_φ ⬝ᵥ (R⁻¹ *ᵥ u_φ) + v ⬝ᵥ (R *ᵥ v) - 2 * (u_φ ⬝ᵥ v) := by
    have hR_Rinv_u : R *ᵥ (R⁻¹ *ᵥ u_φ) = u_φ := by
      rw [Matrix.mulVec_mulVec, hR_mul_inv, Matrix.one_mulVec]
    have hcross : (R⁻¹ *ᵥ u_φ) ⬝ᵥ (R *ᵥ v) = u_φ ⬝ᵥ v := by
      rw [dotProduct_transpose_mulVec, hR_symm, hR_Rinv_u]
    simp only [q, Matrix.mulVec_sub, hR_Rinv_u, dotProduct_sub, sub_dotProduct, hcross,
      dotProduct_comm (R⁻¹ *ᵥ u_φ) u_φ, dotProduct_comm v u_φ]; ring
  have hX_nonneg : 0 ≤ (θ.X *ᵥ ψ) ⬝ᵥ (θ.X *ᵥ ψ) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hξp_nonneg : 0 ≤ ξ_prev ⬝ᵥ ξ_prev := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hξn_nonneg : 0 ≤ ξ_next ⬝ᵥ ξ_next := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  linarith [hψH_simplified, hψH_def, hz_sq, huφ_v, hRq_eq, hRq_nonneg, hX_nonneg, hξp_nonneg,
    hξn_nonneg]

/-- State-space `SubOperator` generated by the unconstrained free REN parametrization
`renFreeWeights θ γ` with multiplier `renFreeLambdaVec θ` and scalar activation `σ`. -/
@[expose] noncomputable def renFreeSubOp (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ) :
    SubOperator (Fin c → ℝ) (EuclideanSpace ℝ ι_v) (EuclideanSpace ℝ ι_z) :=
  (renFreeWeights θ γ).toSubOp (renFreeLambdaVec θ) σ

/-- Definitional unfolding of `renFreeSubOp`. -/
theorem renFreeSubOp_def (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ) :
    renFreeSubOp θ γ σ = (renFreeWeights θ γ).toSubOp (renFreeLambdaVec θ) σ := rfl

/-- Well-posedness of the implicit neuron equation of `renFreeWeights θ γ` for every unconstrained
`θ`, every `γ : ℝ`, every `[0, 1]`-slope-restricted `σ`, and every `(ξ, v)`. -/
theorem renFreeSubOp_wellPosed (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsSlopeRestricted01 σ) (ξ : Fin c → ℝ) (v : EuclideanSpace ℝ ι_v) :
    ∃! ν : Fin s → ℝ,
      ν = (renFreeWeights θ γ).C₁ *ᵥ ξ + (renFreeWeights θ γ).D₁₁ *ᵥ (σ ∘ ν) +
        (renFreeWeights θ γ).D₁₂ *ᵥ v.ofLp := by
  have hcomm : ∀ ν : Fin s → ℝ,
      (renFreeWeights θ γ).C₁ *ᵥ ξ + (renFreeWeights θ γ).D₁₁ *ᵥ (σ ∘ ν) +
        (renFreeWeights θ γ).D₁₂ *ᵥ v.ofLp =
      (renFreeWeights θ γ).D₁₁ *ᵥ (σ ∘ ν) +
        ((renFreeWeights θ γ).C₁ *ᵥ ξ + (renFreeWeights θ γ).D₁₂ *ᵥ v.ofLp) :=
    fun _ ↦ by abel
  simp_rw [hcomm]
  exact existsUnique_renEquilibrium (renFreeWeights θ γ).D₁₁ (renFreeLambdaVec θ)
    (renFreeLambdaVec_pos θ) (renFreeWeights_wellPosed_posDef θ γ) hσ _

/-- Full trajectory characterization of the implicit REN recurrence from `ξ_{-1} = 0` for the
free parametrization `renFreeSubOp θ γ σ`. -/
theorem renFreeSubOp_recurrence_iff (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsSlopeRestricted01 σ) (v : ℕ → EuclideanSpace ℝ ι_v)
    (ξ : ℕ → Fin c → ℝ) (ν : ℕ → Fin s → ℝ) (z : ℕ → EuclideanSpace ℝ ι_z) :
    (∀ t,
      let W := renFreeWeights θ γ
      let ξ_prev : Fin c → ℝ := match t with | 0 => 0 | t + 1 => ξ t
      ξ t = W.A₁ *ᵥ ξ_prev + W.B₁ *ᵥ (σ ∘ ν t) + W.B₂ *ᵥ (v t).ofLp ∧
      ν t = W.C₁ *ᵥ ξ_prev + W.D₁₁ *ᵥ (σ ∘ ν t) + W.D₁₂ *ᵥ (v t).ofLp ∧
      (z t).ofLp = W.C₂ *ᵥ ξ_prev + W.D₂₁ *ᵥ (σ ∘ ν t) + W.D₂₂ *ᵥ (v t).ofLp) ↔
      ∀ t,
        ξ t = (renFreeSubOp θ γ σ).stateTraj 0 v (t + 1) ∧
        ν t = (renFreeWeights θ γ).neuronEq (renFreeLambdaVec θ) σ
          ((renFreeSubOp θ γ σ).stateTraj 0 v t) (v t) ∧
        z t = (renFreeSubOp θ γ σ).eval 0 v t :=
  (renFreeWeights θ γ).recurrence_iff_toSubOp (renFreeLambdaVec_pos θ)
    (renFreeWeights_wellPosed_posDef θ γ) hσ v ξ ν z

/-- **Unconditional `L₂`-gain dissipativity of the free REN parametrization**: for every
unconstrained parameter `θ`, every gain `γ : ℝ`, and every `[0, 1]`-slope-restricted activation
`σ`, `renFreeSubOp θ γ σ` is dissipative with gain bound `γ` and quadratic storage function
`ξ ↦ ξ ⬝ᵥ (renFreeLyapunovP θ γ *ᵥ ξ)`. -/
theorem isDissipativeSubOp_renFreeSubOp (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsSlopeRestricted01 σ) :
    IsDissipativeSubOp (renFreeSubOp θ γ σ) γ (fun ξ ↦ ξ ⬝ᵥ (renFreeLyapunovP θ γ *ᵥ ξ)) := by
  refine ⟨fun ξ ↦ by
      simpa using (renFreeLyapunovP_posDef θ γ).posSemidef.dotProduct_mulVec_nonneg ξ,
    fun ξ v ↦ ?_⟩
  rw [supplyRateL2_def, euclidean_norm_sq_eq_dotProduct, euclidean_norm_sq_eq_dotProduct]
  by_cases hγ : 0 < γ
  · let W := renFreeWeights θ γ
    let ν := W.neuronEq (renFreeLambdaVec θ) σ ξ v
    let w_ν : Fin s → ℝ := σ ∘ ν
    have hν_eq : ν = W.C₁ *ᵥ ξ + W.D₁₁ *ᵥ w_ν + W.D₁₂ *ᵥ v.ofLp := by
      have hspec := renEquilibrium_spec (renFreeLambdaVec_pos θ)
        (renFreeWeights_wellPosed_posDef θ γ) hσ (W.C₁ *ᵥ ξ + W.D₁₂ *ᵥ v.ofLp)
      calc ν = W.D₁₁ *ᵥ w_ν + (W.C₁ *ᵥ ξ + W.D₁₂ *ᵥ v.ofLp) := hspec
        _ = W.C₁ *ᵥ ξ + W.D₁₁ *ᵥ w_ν + W.D₁₂ *ᵥ v.ofLp := by abel
    have hstep := renFreeWeights_step_ineq θ hγ ξ w_ν v.ofLp
    dsimp only at hstep; rw [← hν_eq] at hstep
    have hsec_nonneg : 0 ≤ w_ν ⬝ᵥ (Matrix.diagonal (renFreeLambdaVec θ) *ᵥ (ν - w_ν)) := by
      rw [dotProduct]; refine Finset.sum_nonneg fun k _ ↦ ?_
      simp only [w_ν, Function.comp_apply, Matrix.mulVec_diagonal, Pi.sub_apply]
      nlinarith [(renFreeLambdaVec_pos θ k).le, hσ.mul_sub_nonneg (ν k)]
    have hw_nonneg : 0 ≤ w_ν ⬝ᵥ w_ν := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    change ((W.A₁ *ᵥ ξ + W.B₁ *ᵥ w_ν + W.B₂ *ᵥ v.ofLp) ⬝ᵥ
        (renFreeLyapunovP θ γ *ᵥ (W.A₁ *ᵥ ξ + W.B₁ *ᵥ w_ν + W.B₂ *ᵥ v.ofLp))) -
      ξ ⬝ᵥ (renFreeLyapunovP θ γ *ᵥ ξ) ≤ γ ^ 2 * (v.ofLp ⬝ᵥ v.ofLp) -
        (W.C₂ *ᵥ ξ + W.D₂₁ *ᵥ w_ν + W.D₂₂ *ᵥ v.ofLp) ⬝ᵥ
          (W.C₂ *ᵥ ξ + W.D₂₁ *ᵥ w_ν + W.D₂₂ *ᵥ v.ofLp)
    linarith
  · have hW0 : renFreeWeights θ γ = 0 := renFreeWeights_of_nonpos θ (not_lt.mp hγ)
    have hσ0 : σ ∘ (0 : Fin s → ℝ) = 0 := funext fun _ ↦ hσ.map_zero
    have hstep0 : (renFreeSubOp θ γ σ).step ξ v = 0 := by
      simp [renFreeSubOp, RENWeights.neuronEq, hW0, hσ0]
    have hread0 : ((renFreeSubOp θ γ σ).readout ξ v).ofLp = 0 := by
      simp [renFreeSubOp, RENWeights.neuronEq, hW0, hσ0]
    have hV_nonneg : 0 ≤ ξ ⬝ᵥ (renFreeLyapunovP θ γ *ᵥ ξ) := by
      simpa using (renFreeLyapunovP_posDef θ γ).posSemidef.dotProduct_mulVec_nonneg ξ
    have hv_nonneg : 0 ≤ γ ^ 2 * (v.ofLp ⬝ᵥ v.ofLp) :=
      mul_nonneg (sq_nonneg γ) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    rw [hstep0, hread0]; simp only [Matrix.mulVec_zero, dotProduct_zero, zero_sub]; linarith

/-- Starting from `ξ_{-1} = 0`, `renFreeSubOp θ γ σ` satisfies the finite-horizon `L₂`-gain bound
`∑_{t=0}^T ‖z_t‖² ≤ γ² ∑_{t=0}^T ‖v_t‖²` for every unconstrained parameter `θ`. -/
theorem renFreeSubOp_sum_norm_eval_sq_le (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsSlopeRestricted01 σ) (v : ℕ → EuclideanSpace ℝ ι_v) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), ‖(renFreeSubOp θ γ σ).eval 0 v t‖ ^ 2 ≤
      γ ^ 2 * ∑ t ∈ Finset.range (T + 1), ‖v t‖ ^ 2 :=
  (isDissipativeSubOp_renFreeSubOp θ γ hσ).sum_norm_eval_sq_le_of_storage_eq_zero (by simp) v T

/-- Starting from `ξ_{-1} = 0`, `renFreeSubOp θ γ σ` maps every square-summable input sequence
`v` (`Memℓp v 2`) to a square-summable output sequence (`Memℓp ((renFreeSubOp θ γ σ).eval 0 v) 2`)
for every unconstrained parameter `θ`. -/
theorem renFreeSubOp_memℓp_eval (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) {σ : ℝ → ℝ}
    (hσ : IsSlopeRestricted01 σ) {v : ℕ → EuclideanSpace ℝ ι_v} (hv : Memℓp v 2) :
    Memℓp ((renFreeSubOp θ γ σ).eval 0 v) 2 :=
  (isDissipativeSubOp_renFreeSubOp θ γ hσ).memℓp_eval 0 hv

/-- Causal congruence of `renFreeSubOp θ γ σ` along inputs agreeing up to time `t`. -/
theorem renFreeSubOp_eval_congr (θ : RENFreeParam c s ι_v ι_z) (γ : ℝ) (σ : ℝ → ℝ)
    (ξ₀ : Fin c → ℝ) {v₁ v₂ : ℕ → EuclideanSpace ℝ ι_v} {t : ℕ} (h : ∀ s ≤ t, v₁ s = v₂ s) :
    (renFreeSubOp θ γ σ).eval ξ₀ v₁ t = (renFreeSubOp θ γ σ).eval ξ₀ v₂ t :=
  (renFreeSubOp θ γ σ).eval_congr ξ₀ h

end FreeConstruction

end Papers.arxiv_2404_02820

end
