module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fathima Zarin Faizal, Asuman Ozdaglar,
   Martin J. Wainwright, "Finite-Sample Guarantees for Learning Dynamics in Zero-Sum Polymatrix
   Games", arXiv:2407.20128, https://arxiv.org/abs/2407.20128. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20128.Defs
public import Papers.arxiv_2407_20128.LyapunovBasic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.GameTheory.RegularizedMatrixGame
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Smoothness, Gradient, Hessian, and Drift Properties of the Strategy Lyapunov Function

Formalizes the analytic properties of the regularized strategy Lyapunov function `stratLyap`
($\mathcal{V}$) and the $\tau$-regularized best-response map `regBestResp` ($\sigma_\tau$) from
`PolymatrixArxiv.tex` under standard Lean axioms:

1. Euclidean coordinates `jointEuclidEquiv` on `(∀ i, A i → ℝ)`, the explicit gradient formula
   `gradStratLyap`, and its adjoint pairing identity
   `sum_gradStratLyap_mul`.
2. Exact representation of `stratLyap` via `Finset.logSumExp`, Fréchet derivatives of `logSumExp`,
   `softmax`, and `regBestResp`, $C^\infty$ (and hence $C^2$) smoothness of `stratLyapVec`,
   explicit first and second Fréchet derivatives (`gradStratLyap`, `hessStratLyapVec`),
   the Hessian operator norm bound `‖∇² V‖ ≤ ‖R‖² / τ` (`\label{EqnStratLsmooth}`, Lemma
   `\label{LemVprops}(a)`), and the resulting gradient Lipschitz and quadratic Taylor bounds.
3. Global $\tau^{-1}$-Lipschitz continuity of `regBestResp` in the $\ell^2$ norm.
4. Negative drift of `stratLyap` along the $\tau$-regularized best-response direction
   (`gradStratLyap_inner_regBestResp_sub_le`, Lemma
   `\label{LemVprops}(b)`).
5. Quadratic lower bound (`stratLyap_ge_half_tau_mul_norm_sq`, Lemma `\label{LemVpropsPartial}(a)`
   under the standing zero-sum assumption `IsZeroSumPolymatrixGame R`) and perturbation
   inner-product bound (`gradStratLyap_inner_regBestResp_perturbation_le`, Lemma
   `\label{LemVpropsPartial}(b)`).
-/

noncomputable section

open scoped BigOperators ContDiff Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology
open Finset GameTheory InformationTheory ProbabilityTheory Set

namespace Papers.arxiv_2407_20128

public section

private lemma finiteShannonEntropy_eq_log_card_sub_shiftedNegEntropy {X : Type*} [Fintype X]
    (p : X → ℝ) :
    finiteShannonEntropy p = Real.log (Fintype.card X) - GameTheory.shiftedNegEntropy p := by
  rw [finiteShannonEntropy_def, GameTheory.shiftedNegEntropy_apply]
  ring

/-! ### 1. Euclidean Space Coordinates, Norms, and Danskin Gradient -/

section JointEuclid

variable {ι : Type*} {A : ι → Type*}

/-- Continuous linear equivalence identifying `(∀ i, A i → ℝ)` with `EuclideanSpace ℝ (Σ i, A i)`
so that Fréchet derivatives and operator norms use the Euclidean $\ell^2$ norm. -/
def jointEuclidEquiv :
    (∀ i, A i → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Σ i, A i) where
  toFun x := WithLp.toLp 2 (jointVec x)
  invFun v := splitVec v.ofLp
  left_inv x := splitVec_jointVec x
  right_inv v := by dsimp only; rw [jointVec_splitVec, WithLp.toLp_ofLp]
  map_add' x y := by rw [jointVec_add, WithLp.toLp_add]
  map_smul' c x := by rw [jointVec_smul, WithLp.toLp_smul]; rfl
  continuous_toFun := by
    rw [show (fun x : ∀ i, A i → ℝ ↦ WithLp.toLp 2 (jointVec x)) =
        (EuclideanSpace.equiv (Σ i, A i) ℝ).symm ∘ fun x p ↦ x p.1 p.2 from
      funext fun x ↦ by rw [jointVec_def]; rfl]
    exact (EuclideanSpace.equiv (Σ i, A i) ℝ).symm.continuous.comp
      (continuous_pi fun ⟨i, a⟩ ↦ (continuous_apply a).comp (continuous_apply i))
  continuous_invFun := by
    rw [show (fun v : EuclideanSpace ℝ (Σ i, A i) ↦ splitVec v.ofLp) =
        (fun (g : (Σ i, A i) → ℝ) i a ↦ g ⟨i, a⟩) ∘ (EuclideanSpace.equiv (Σ i, A i) ℝ) from
      funext fun v ↦ by rw [splitVec_def]; rfl]
    exact (continuous_pi fun i ↦ continuous_pi fun a ↦
      continuous_apply (⟨i, a⟩ : Σ i, A i)).comp (EuclideanSpace.equiv (Σ i, A i) ℝ).continuous

/-- Underlying `WithLp.toLp 2` expansion of `jointEuclidEquiv`. -/
lemma jointEuclidEquiv_toLp (x : ∀ i, A i → ℝ) :
    jointEuclidEquiv x = WithLp.toLp 2 (jointVec x) := by rfl

/-- Underlying `splitVec` expansion of `jointEuclidEquiv.symm`. -/
lemma jointEuclidEquiv_symm_eq (v : EuclideanSpace ℝ (Σ i, A i)) :
    jointEuclidEquiv.symm v = splitVec v.ofLp := by rfl

/-- Coordinate evaluation of `jointEuclidEquiv`. -/
@[simp, grind =] lemma jointEuclidEquiv_apply (x : ∀ i, A i → ℝ) (p : Σ i, A i) :
    jointEuclidEquiv x p = x p.1 p.2 := by
  rw [jointEuclidEquiv_toLp]
  change (WithLp.toLp 2 (jointVec x)).ofLp p = _
  rw [WithLp.ofLp_toLp, jointVec_apply]

/-- Coordinate evaluation of `jointEuclidEquiv.symm`. -/
@[simp, grind =] lemma jointEuclidEquiv_symm_apply
    (v : EuclideanSpace ℝ (Σ i, A i)) (i : ι) (a : A i) :
    jointEuclidEquiv.symm v i a = v ⟨i, a⟩ := by
  rw [jointEuclidEquiv_symm_eq, splitVec_apply]

/-- Splitting `jointEuclidEquiv π` recovers `π`. -/
@[simp] lemma splitVec_jointEuclidEquiv (π : ∀ i, A i → ℝ) :
    splitVec (jointEuclidEquiv π).ofLp = π := by
  rw [jointEuclidEquiv_toLp, WithLp.ofLp_toLp, splitVec_jointVec]

/-- Squared Euclidean $\ell^2$ norm $\sum_i \sum_a x^i(a)^2$ on `(∀ i, A i → ℝ)`. -/
def jointL2NormSq [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) : ℝ :=
  ∑ i : ι, ∑ a : A i, (x i a) ^ 2

/-- Unfolding formula for `jointL2NormSq`. -/
lemma jointL2NormSq_def [Fintype ι] [∀ i, Fintype (A i)] :
    jointL2NormSq (ι := ι) (A := A) = fun x ↦ ∑ i : ι, ∑ a : A i, (x i a) ^ 2 := by rfl

/-- Evaluation formula for `jointL2NormSq`. -/
lemma jointL2NormSq_apply [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    jointL2NormSq x = ∑ i : ι, ∑ a : A i, (x i a) ^ 2 := by rfl

/-- `jointL2NormSq` is always nonnegative. -/
theorem jointL2NormSq_nonneg [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    0 ≤ jointL2NormSq x := by
  rw [jointL2NormSq_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Euclidean $\ell^2$ norm $\sqrt{\sum_i \sum_a x^i(a)^2}$ on `(∀ i, A i → ℝ)`. -/
def jointL2Norm [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) : ℝ :=
  Real.sqrt (jointL2NormSq x)

/-- Unfolding formula for `jointL2Norm`. -/
lemma jointL2Norm_def [Fintype ι] [∀ i, Fintype (A i)] :
    jointL2Norm (ι := ι) (A := A) = fun x ↦ Real.sqrt (jointL2NormSq x) := by rfl

/-- Evaluation formula for `jointL2Norm`. -/
lemma jointL2Norm_apply [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    jointL2Norm x = Real.sqrt (jointL2NormSq x) := by rfl

/-- `jointL2Norm` is always nonnegative. -/
theorem jointL2Norm_nonneg [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    0 ≤ jointL2Norm x := by
  rw [jointL2Norm_apply]; exact Real.sqrt_nonneg _

private lemma norm_sq_euclideanSpace_sigma [Fintype ι] [∀ i, Fintype (A i)]
    (v : EuclideanSpace ℝ (Σ i, A i)) :
    ‖v‖ ^ 2 = ∑ i : ι, ∑ a : A i, (v ⟨i, a⟩) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sigma]

private lemma norm_euclideanSpace_sigma [Fintype ι] [∀ i, Fintype (A i)]
    (v : EuclideanSpace ℝ (Σ i, A i)) :
    ‖v‖ = Real.sqrt (∑ i : ι, ∑ a : A i, (v ⟨i, a⟩) ^ 2) := by
  rw [← norm_sq_euclideanSpace_sigma, Real.sqrt_sq (norm_nonneg v)]

/-- Euclidean inner product on `EuclideanSpace ℝ (Σ i, A i)` expressed as a nested sum. -/
theorem inner_euclideanSpace_sigma [Fintype ι] [∀ i, Fintype (A i)]
    (u v : EuclideanSpace ℝ (Σ i, A i)) :
    ⟪u, v⟫ = ∑ i : ι, ∑ a : A i, u ⟨i, a⟩ * v ⟨i, a⟩ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- `‖jointEuclidEquiv x‖ ^ 2 = jointL2NormSq x`. -/
theorem norm_sq_jointEuclidEquiv [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    ‖jointEuclidEquiv x‖ ^ 2 = jointL2NormSq x := by
  rw [norm_sq_euclideanSpace_sigma, jointL2NormSq_apply]; simp only [jointEuclidEquiv_apply]

/-- `‖jointEuclidEquiv x‖ = jointL2Norm x`. -/
theorem norm_jointEuclidEquiv [Fintype ι] [∀ i, Fintype (A i)] (x : ∀ i, A i → ℝ) :
    ‖jointEuclidEquiv x‖ = jointL2Norm x := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_jointEuclidEquiv, jointL2Norm_apply]

/-- Danskin gradient $\nabla_{\pi^i} \mathcal{V}(\boldsymbol{\pi}) =
\sum_{j} (R^{(j,i)})^\top \sigma_\tau(q^j(\pi^{-j}))$. -/
def gradStratLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) : ∀ i, A i → ℝ :=
  fun i a ↦ ∑ j : ι, ∑ b : A j, R ⟨j, b⟩ ⟨i, a⟩ * regBestResp τ (expectedPayoff R π j) b

/-- Unfolding formula for `gradStratLyap`. -/
lemma gradStratLyap_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    gradStratLyap R τ π = fun i a ↦
      ∑ j : ι, ∑ b : A j, R ⟨j, b⟩ ⟨i, a⟩ * regBestResp τ (expectedPayoff R π j) b := by rfl

/-- Coordinate evaluation of `gradStratLyap`. -/
@[simp, grind =] lemma gradStratLyap_apply [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) (i : ι) (a : A i) :
    gradStratLyap R τ π i a =
      ∑ j : ι, ∑ b : A j, R ⟨j, b⟩ ⟨i, a⟩ * regBestResp τ (expectedPayoff R π j) b := by rfl

/-- Matrix-vector form of the Danskin gradient:
`jointVec (gradStratLyap R τ π) =
  Rᵀ *ᵥ jointVec (fun j ↦ regBestResp τ (expectedPayoff R π j))`. -/
theorem jointVec_gradStratLyap [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    jointVec (gradStratLyap R τ π) =
      Rᵀ *ᵥ jointVec (fun j ↦ regBestResp τ (expectedPayoff R π j)) := by
  ext ⟨i, a⟩
  rw [jointVec_apply, gradStratLyap_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma]
  simp only [Matrix.row_apply, Matrix.transpose_apply, jointVec_apply]

/-- Adjoint pairing identity:
`∑ i, ∑ a, gradStratLyap R τ π i a * h i a = ∑ j, ∑ b, σ_τ(q^j(π)) b * expectedPayoff R h j b`. -/
theorem sum_gradStratLyap_mul [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π h : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * h i a =
      ∑ j : ι, ∑ b : A j, regBestResp τ (expectedPayoff R π j) b * expectedPayoff R h j b := by
  simp only [gradStratLyap_apply, expectedPayoff_apply, Finset.sum_mul, Finset.mul_sum]
  have hL : (∑ i : ι, ∑ a : A i, ∑ j : ι, ∑ b : A j,
      R ⟨j, b⟩ ⟨i, a⟩ * regBestResp τ (expectedPayoff R π j) b * h i a) =
      ∑ p : Σ i, A i, ∑ q : Σ j, A j,
        R q p * regBestResp τ (expectedPayoff R π q.1) q.2 * h p.1 p.2 := by
    simp_rw [Fintype.sum_sigma]
  have hR : (∑ j : ι, ∑ b : A j, ∑ i : ι, ∑ a : A i,
      regBestResp τ (expectedPayoff R π j) b * (R ⟨j, b⟩ ⟨i, a⟩ * h i a)) =
      ∑ q : Σ j, A j, ∑ p : Σ i, A i,
        regBestResp τ (expectedPayoff R π q.1) q.2 * (R q p * h p.1 p.2) := by
    simp_rw [Fintype.sum_sigma]
  rw [hL, hR, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end JointEuclid

/-! ### 2. Log-Sum-Exp Representation and Fréchet Calculus -/

section StratLyapRepresentation

variable {ι : Type*} {A : ι → Type*}

private lemma isProbDist_iff_isSimplexWeightOn {X : Type*} [Fintype X] (p : X → ℝ) :
    IsProbDist p ↔ Finset.univ.IsSimplexWeightOn p := by
  rw [isProbDist_iff, Finset.isSimplexWeightOn_iff]
  simp only [Finset.mem_univ, forall_true_left]

private lemma playerObj_eq_tau_mul {X : Type*} [Fintype X] {τ : ℝ} (hτ : 0 < τ)
    (q p : X → ℝ) :
    (∑ a : X, p a * q a) + τ * finiteShannonEntropy p =
      τ * (∑ a : X, p a * (τ⁻¹ * q a) - ∑ a : X, p a * Real.log (p a)) := by
  rw [finiteShannonEntropy_def, mul_sub]
  have hq : τ * ∑ a : X, p a * (τ⁻¹ * q a) = ∑ a : X, p a * q a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by
      rw [← mul_assoc, mul_comm τ (p a), mul_assoc, mul_inv_cancel_left₀ hτ.ne']
  rw [hq]; ring

private lemma playerObj_regBestResp_eq {X : Type*} [Fintype X] [Nonempty X] {τ : ℝ}
    (hτ : 0 < τ) (q : X → ℝ) :
    (∑ a : X, regBestResp τ q a * q a) + τ * finiteShannonEntropy (regBestResp τ q) =
      τ * Finset.univ.logSumExp (fun a : X ↦ τ⁻¹ * q a) := by
  rw [playerObj_eq_tau_mul hτ]
  have hsm := (isProbDist_iff_isSimplexWeightOn _).mp (isProbDist_regBestResp τ q)
  rw [(Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hsm (fun a ↦ τ⁻¹ * q a)).mpr
    fun a _ ↦ by rw [regBestResp_apply, Finset.softmax_apply]]

private lemma playerOpt_eq_tau_mul_logSumExp {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (q : X → ℝ) :
    IsGreatest
      ((fun p : X → ℝ ↦ (∑ a : X, p a * q a) + τ * finiteShannonEntropy p) '' {p | IsProbDist p})
      (τ * Finset.univ.logSumExp (fun a : X ↦ τ⁻¹ * q a)) := by
  refine ⟨⟨regBestResp τ q, isProbDist_regBestResp τ q, playerObj_regBestResp_eq hτ q⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  dsimp only
  rw [playerObj_eq_tau_mul hτ]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_mul_sub_sum_mul_log_le_logSumExp ((isProbDist_iff_isSimplexWeightOn p).mp hp) _)
    hτ.le

/-- Exact variational attainment for `stratLyap`: for `0 < τ` and any `π : ∀ i, A i → ℝ`,
`stratLyap R τ π` is attained by `regBestResp τ (expectedPayoff R π i)` for every player `i`. -/
theorem stratLyap_eq_sum_regBestResp [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) (π : ∀ i, A i → ℝ) :
    stratLyap R τ π = ∑ i : ι,
      ((∑ a : A i, regBestResp τ (expectedPayoff R π i) a * expectedPayoff R π i a) +
        τ * finiteShannonEntropy (regBestResp τ (expectedPayoff R π i))) := by
  rw [stratLyap_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [(playerOpt_eq_tau_mul_logSumExp hτ (expectedPayoff R π i)).csSup_eq,
      playerObj_regBestResp_eq hτ]

end StratLyapRepresentation

section FrechetLogSumExpSoftmax

variable {X : Type*} [Fintype X] [Nonempty X]

private lemma sum_exp_pos_fun (u : X → ℝ) : 0 < ∑ a : X, Real.exp (u a) :=
  Finset.sum_exp_pos Finset.univ_nonempty u

/-- `Finset.univ.logSumExp : (X → ℝ) → ℝ` is $C^\infty$ on `X → ℝ`. -/
theorem contDiff_logSumExp : ContDiff ℝ ∞ (Finset.univ.logSumExp : (X → ℝ) → ℝ) := by
  have hfun : (Finset.univ.logSumExp : (X → ℝ) → ℝ) =
      fun u ↦ Real.log (∑ a : X, Real.exp (ContinuousLinearMap.proj (R := ℝ) a u)) := by
    ext u; rw [Finset.logSumExp_def]; rfl
  rw [hfun]
  exact ContDiff.log (ContDiff.sum fun a _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a).contDiff.exp)
    (fun u ↦ (sum_exp_pos_fun u).ne')

/-- Fréchet derivative of `Finset.univ.logSumExp : (X → ℝ) → ℝ` at `u`. -/
theorem hasFDerivAt_logSumExp (u : X → ℝ) :
    HasFDerivAt (Finset.univ.logSumExp : (X → ℝ) → ℝ)
      (∑ a : X, Finset.univ.softmax u a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a) u := by
  have hsum : HasFDerivAt (fun v : X → ℝ ↦ ∑ a : X, Real.exp (v a))
      (∑ a : X, Real.exp (u a) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a) u :=
    HasFDerivAt.fun_sum fun a _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a).hasFDerivAt.exp
  refine ((Real.hasDerivAt_log (sum_exp_pos_fun u).ne').comp_hasFDerivAt u hsum).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, Finset.softmax_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

private lemma softmax_apply_eq_exp_sub_logSumExp (u : X → ℝ) (y : X) :
    Finset.univ.softmax u y = Real.exp (u y - Finset.univ.logSumExp u) := by
  rw [Finset.softmax_apply, Real.exp_sub, Finset.exp_logSumExp Finset.univ_nonempty]

/-- Each coordinate `u ↦ Finset.univ.softmax u y` is $C^\infty$ on `X → ℝ`. -/
theorem contDiff_softmax_apply (y : X) :
    ContDiff ℝ ∞ (fun u : X → ℝ ↦ Finset.univ.softmax u y) := by
  rw [show (fun u : X → ℝ ↦ Finset.univ.softmax u y) =
      fun u ↦ Real.exp (ContinuousLinearMap.proj (R := ℝ) y u - Finset.univ.logSumExp u) from
    funext fun u ↦ softmax_apply_eq_exp_sub_logSumExp u y]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y).contDiff.sub
    contDiff_logSumExp).exp

/-- Fréchet derivative of `u ↦ Finset.univ.softmax u y` at `u`. -/
theorem hasFDerivAt_softmax_apply (u : X → ℝ) (y : X) :
    HasFDerivAt (fun v : X → ℝ ↦ Finset.univ.softmax v y)
      (Finset.univ.softmax u y •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y -
          ∑ a : X, Finset.univ.softmax u a •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a)) u := by
  rw [show (fun v : X → ℝ ↦ Finset.univ.softmax v y) =
      fun v ↦ Real.exp (v y - Finset.univ.logSumExp v) from
    funext fun v ↦ softmax_apply_eq_exp_sub_logSumExp v y, softmax_apply_eq_exp_sub_logSumExp u y]
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y).hasFDerivAt.sub
    (hasFDerivAt_logSumExp u)).exp

/-- Fréchet derivative of `u ↦ regBestResp τ u y` on `X → ℝ`. -/
theorem hasFDerivAt_regBestResp_apply (τ : ℝ) (u : X → ℝ) (y : X) :
    HasFDerivAt (fun v : X → ℝ ↦ regBestResp τ v y)
      ((τ⁻¹ * regBestResp τ u y) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y -
          ∑ a : X, regBestResp τ u a •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a)) u := by
  have hfun : (fun v : X → ℝ ↦ regBestResp τ v y) =
      (fun w : X → ℝ ↦ Finset.univ.softmax w y) ∘ (τ⁻¹ • ContinuousLinearMap.id ℝ (X → ℝ)) := by
    ext v; rw [Function.comp_apply, regBestResp_apply, Finset.softmax_apply]; rfl
  rw [hfun]
  refine ((hasFDerivAt_softmax_apply (τ⁻¹ • u) y).comp u
    (τ⁻¹ • ContinuousLinearMap.id ℝ (X → ℝ)).hasFDerivAt).congr_fderiv ?_
  ext h
  have hsm : ∀ a : X, Finset.univ.softmax (τ⁻¹ • u) a = regBestResp τ u a := fun a ↦ by
    rw [regBestResp_apply, Finset.softmax_apply]; rfl
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, hsm]
  have hs : ∑ x : X, regBestResp τ u x * (τ⁻¹ * h x) =
      τ⁻¹ * ∑ x : X, regBestResp τ u x * h x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs]; ring

end FrechetLogSumExpSoftmax

/-! ### 3. Smoothness, Gradient, and Hessian Bound of `stratLyapVec` -/

section StratLyapCalculus

variable {ι : Type*} {A : ι → Type*}

/-- Euclidean-space wrapper $\mathcal{V}_{\mathrm{vec}}(x) = \mathcal{V}(\mathrm{splitVec}(x))$
for Fréchet calculus on `EuclideanSpace ℝ (Σ i, A i)`. -/
def stratLyapVec [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Σ i, A i)) : ℝ :=
  stratLyap R τ (splitVec x.ofLp)

/-- Unfolding formula for `stratLyapVec`. -/
lemma stratLyapVec_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) :
    stratLyapVec R τ = fun x ↦ stratLyap R τ (splitVec x.ofLp) := by rfl

/-- Evaluation formula for `stratLyapVec`. -/
@[simp, grind =] lemma stratLyapVec_apply [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (x : EuclideanSpace ℝ (Σ i, A i)) :
    stratLyapVec R τ x = stratLyap R τ (splitVec x.ofLp) := by rfl

/-- `stratLyapVec` evaluated at `jointEuclidEquiv π` recovers `stratLyap`. -/
lemma stratLyapVec_jointEuclidEquiv [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ) (π : ∀ i, A i → ℝ) :
    stratLyapVec R τ (jointEuclidEquiv π) = stratLyap R τ π := by
  rw [stratLyapVec_apply, splitVec_jointEuclidEquiv]

/-- Continuous linear map sending `x : EuclideanSpace ℝ (Σ j, A j)` to player `i`'s expected
payoff vector `expectedPayoff R (splitVec x.ofLp) i : A i → ℝ`. -/
def expectedPayoffCLM [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι) :
    EuclideanSpace ℝ (Σ j, A j) →L[ℝ] (A i → ℝ) :=
  ContinuousLinearMap.pi fun a ↦
    ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨j, b⟩

/-- Unfolding formula for `expectedPayoffCLM`. -/
lemma expectedPayoffCLM_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι) :
    expectedPayoffCLM R i = ContinuousLinearMap.pi fun a ↦
      ∑ j : ι, ∑ b : A j, R ⟨i, a⟩ ⟨j, b⟩ • EuclideanSpace.proj (𝕜 := ℝ) ⟨j, b⟩ := by rfl

/-- Coordinate evaluation of `expectedPayoffCLM` in terms of `expectedPayoff`. -/
@[simp, grind =] lemma expectedPayoffCLM_apply [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Σ j, A j)) (a : A i) :
    expectedPayoffCLM R i x a = expectedPayoff R (splitVec x.ofLp) i a := by
  rw [expectedPayoffCLM_def, ContinuousLinearMap.pi_apply, expectedPayoff_apply]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, splitVec_apply]

/-- Function-level evaluation of `expectedPayoffCLM`. -/
lemma expectedPayoffCLM_eq [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι) (x : EuclideanSpace ℝ (Σ j, A j)) :
    expectedPayoffCLM R i x = expectedPayoff R (splitVec x.ofLp) i :=
  funext fun a ↦ expectedPayoffCLM_apply R i x a

/-- Matrix-vector evaluation of `expectedPayoffCLM`. -/
lemma expectedPayoffCLM_apply_mulVec [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (i : ι)
    (x : EuclideanSpace ℝ (Σ j, A j)) (a : A i) :
    expectedPayoffCLM R i x a = (R *ᵥ x.ofLp) ⟨i, a⟩ := by
  rw [expectedPayoffCLM_apply, ← jointVec_apply (expectedPayoff R (splitVec x.ofLp)),
    jointVec_expectedPayoff, jointVec_splitVec]

private lemma stratLyapVec_eq_sum_logSumExp [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    stratLyapVec R τ = fun x ↦
      ∑ i : ι, τ * Finset.univ.logSumExp ((τ⁻¹ • expectedPayoffCLM R i) x) := by
  ext x; rw [stratLyapVec_apply, stratLyap_eq_sum_logSumExp R hτ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show (τ⁻¹ • expectedPayoffCLM R i) x = fun a ↦ τ⁻¹ * expectedPayoff R (splitVec x.ofLp) i a
    from funext fun a ↦ by simp [smul_eq_mul]]

/-- Smoothness ($C^\infty$) of `stratLyapVec R τ` on `EuclideanSpace ℝ (Σ i, A i)` for `τ > 0`. -/
theorem contDiff_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ ∞ (stratLyapVec R τ) := by
  rw [stratLyapVec_eq_sum_logSumExp R hτ]
  exact ContDiff.sum fun i _ ↦
    contDiff_const.mul (contDiff_logSumExp.comp (τ⁻¹ • expectedPayoffCLM R i).contDiff)

/-- Twice continuous differentiability (`ContDiff ℝ 2`) of `stratLyapVec R τ` (`LemVprops(a)`). -/
theorem contDiff_two_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ 2 (stratLyapVec R τ) :=
  (contDiff_stratLyapVec R hτ).of_le (by simp)

/-- First Fréchet derivative of `stratLyapVec R τ` at `x`, expressed via `innerSL` and
`gradStratLyap`. -/
theorem hasFDerivAt_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    HasFDerivAt (stratLyapVec R τ)
      (innerSL ℝ (jointEuclidEquiv (gradStratLyap R τ (splitVec x.ofLp)))) x := by
  rw [stratLyapVec_eq_sum_logSumExp R hτ]
  have hterm : ∀ i : ι, HasFDerivAt
      (fun y ↦ τ * Finset.univ.logSumExp ((τ⁻¹ • expectedPayoffCLM R i) y))
      (τ • (∑ a : A i, Finset.univ.softmax ((τ⁻¹ • expectedPayoffCLM R i) x) a •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A i ↦ ℝ) a).comp
        (τ⁻¹ • expectedPayoffCLM R i)) x := fun i ↦
    ((hasFDerivAt_logSumExp ((τ⁻¹ • expectedPayoffCLM R i) x)).comp x
      (τ⁻¹ • expectedPayoffCLM R i).hasFDerivAt).const_mul τ
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Finset.sum_apply,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    innerSL_apply_apply, inner_euclideanSpace_sigma, jointEuclidEquiv_apply]
  have hsm : ∀ (i : ι) (a : A i),
      Finset.univ.softmax (τ⁻¹ • expectedPayoffCLM R i x) a =
        regBestResp τ (expectedPayoff R (splitVec x.ofLp) i) a := fun i a ↦ by
    simp [regBestResp_apply, Finset.softmax_apply]
  simp_rw [hsm, expectedPayoffCLM_apply, Finset.mul_sum,
    show ∀ (c d : ℝ), τ * (c * (τ⁻¹ * d)) = c * d from fun c d ↦ by
      rw [mul_left_comm τ c (τ⁻¹ * d), ← mul_assoc τ τ⁻¹ d, mul_inv_cancel₀ hτ.ne', one_mul],
    ← splitVec_apply h.ofLp]
  exact (sum_gradStratLyap_mul R τ (splitVec x.ofLp) (splitVec h.ofLp)).symm

/-- Exact formula for `fderiv ℝ (stratLyapVec R τ) x`. -/
theorem fderiv_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    fderiv ℝ (stratLyapVec R τ) x =
      innerSL ℝ (jointEuclidEquiv (gradStratLyap R τ (splitVec x.ofLp))) :=
  (hasFDerivAt_stratLyapVec R hτ x).fderiv

/-- Linear-combination expansion of `fderiv ℝ (stratLyapVec R τ) x` in terms of `regBestResp` and
constant payoff projections. -/
theorem fderiv_stratLyapVec_eq_sum [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    fderiv ℝ (stratLyapVec R τ) x = ∑ j : ι, ∑ b : A j,
      (regBestResp τ (expectedPayoffCLM R j x) b) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b).comp
          (expectedPayoffCLM R j)) := by
  rw [fderiv_stratLyapVec R hτ x]
  ext h
  simp only [innerSL_apply_apply, inner_euclideanSpace_sigma, jointEuclidEquiv_apply,
    FunLike.coe_sum, FunLike.coe_smul, ContinuousLinearMap.coe_comp, Finset.sum_apply,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    expectedPayoffCLM_eq]
  simp_rw [← splitVec_apply h.ofLp]
  exact sum_gradStratLyap_mul R τ (splitVec x.ofLp) (splitVec h.ofLp)

/-- Explicit second Fréchet derivative (Hessian bilinear map) of `stratLyapVec R τ` at `x`. -/
def hessStratLyapVec [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    EuclideanSpace ℝ (Σ i, A i) →L[ℝ] EuclideanSpace ℝ (Σ i, A i) →L[ℝ] ℝ :=
  ∑ j : ι, ∑ b : A j,
    ((τ⁻¹ * regBestResp τ (expectedPayoffCLM R j x) b) •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b -
        ∑ c : A j, regBestResp τ (expectedPayoffCLM R j x) c •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) c).comp
        (expectedPayoffCLM R j))).smulRight
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b).comp
        (expectedPayoffCLM R j))

/-- Unfolding formula for `hessStratLyapVec`. -/
lemma hessStratLyapVec_def [Fintype ι] [∀ i, Fintype (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    hessStratLyapVec R τ x = ∑ j : ι, ∑ b : A j,
      ((τ⁻¹ * regBestResp τ (expectedPayoffCLM R j x) b) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b -
          ∑ c : A j, regBestResp τ (expectedPayoffCLM R j x) c •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) c).comp
          (expectedPayoffCLM R j))).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b).comp
          (expectedPayoffCLM R j)) := by rfl

private lemma sum_prob_mul_centered_mul_centered {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (u v : X → ℝ) :
    ∑ b : X, p b * (u b - ∑ c : X, p c * u c) * (v b - ∑ c : X, p c * v c) =
      ∑ b : X, p b * (u b - ∑ c : X, p c * u c) * v b := by
  set μu := ∑ c : X, p c * u c
  have h0 : ∑ b : X, p b * (u b - μu) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    exact sub_self _
  have h1 : ∀ b : X, p b * (u b - μu) * (v b - ∑ c : X, p c * v c) =
      p b * (u b - μu) * v b - p b * (u b - μu) * (∑ c : X, p c * v c) := fun _ ↦ by ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero]

/-- Symmetric covariance form of `hessStratLyapVec R τ x h h'`. -/
@[simp, grind =] theorem hessStratLyapVec_apply [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) (τ : ℝ)
    (x h h' : EuclideanSpace ℝ (Σ i, A i)) :
    hessStratLyapVec R τ x h h' = τ⁻¹ * ∑ j : ι, ∑ b : A j,
      regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) b *
        ((R *ᵥ h.ofLp) ⟨j, b⟩ - ∑ c : A j,
          regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) c * (R *ᵥ h.ofLp) ⟨j, c⟩) *
        ((R *ᵥ h'.ofLp) ⟨j, b⟩ - ∑ c : A j,
          regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) c * (R *ᵥ h'.ofLp) ⟨j, c⟩) := by
  rw [hessStratLyapVec_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
    Function.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    expectedPayoffCLM_apply_mulVec]
  simp_rw [expectedPayoffCLM_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sum_prob_mul_centered_mul_centered (isProbDist_regBestResp τ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- Second Fréchet derivative of `stratLyapVec R τ` at `x`. -/
theorem hasFDerivAt_fderiv_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    HasFDerivAt (fun y ↦ fderiv ℝ (stratLyapVec R τ) y) (hessStratLyapVec R τ x) x := by
  rw [show (fun y ↦ fderiv ℝ (stratLyapVec R τ) y) = _ from
      funext fun y ↦ fderiv_stratLyapVec_eq_sum R hτ y, hessStratLyapVec_def]
  exact HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun b _ ↦
    ((hasFDerivAt_regBestResp_apply τ (expectedPayoffCLM R j x) b).comp x
      (expectedPayoffCLM R j).hasFDerivAt).smul_const
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A j ↦ ℝ) b).comp (expectedPayoffCLM R j))

/-- `fderiv ℝ (fun y ↦ fderiv ℝ (stratLyapVec R τ) y) x = hessStratLyapVec R τ x`. -/
theorem fderiv_fderiv_stratLyapVec [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (stratLyapVec R τ) y) x = hessStratLyapVec R τ x :=
  (hasFDerivAt_fderiv_stratLyapVec R hτ x).fderiv

/-- Covariance bound for any finite probability distribution `p`:
`|\mathrm{Cov}_p(u, v)| ≤ \sqrt{\sum_b u(b)^2} \sqrt{\sum_b v(b)^2}`. -/
theorem abs_cov_le_sqrt_mul_sqrt {X : Type*} [Fintype X] {p : X → ℝ} (hp : IsProbDist p)
    (u v : X → ℝ) :
    |∑ b : X, p b * (u b - ∑ c : X, p c * u c) * (v b - ∑ c : X, p c * v c)| ≤
      Real.sqrt (∑ b : X, u b ^ 2) * Real.sqrt (∑ b : X, v b ^ 2) := by
  set μu : ℝ := ∑ c : X, p c * u c
  set μv : ℝ := ∑ c : X, p c * v c
  have hrew : (∑ b : X, p b * (u b - μu) * (v b - μv)) =
      ∑ b : X, (Real.sqrt (p b) * (u b - μu)) * (Real.sqrt (p b) * (v b - μv)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      conv_lhs => rw [← Real.mul_self_sqrt (hp.nonneg b)]
      ring
  have hsq : ∀ w : X → ℝ,
      (∑ b : X, (Real.sqrt (p b) * (w b - ∑ c : X, p c * w c)) ^ 2) =
        ∑ b : X, p b * (w b - ∑ c : X, p c * w c) ^ 2 := fun w ↦
    Finset.sum_congr rfl fun b _ ↦ by rw [mul_pow, Real.sq_sqrt (hp.nonneg b)]
  have hcs : (∑ b : X, p b * (u b - μu) * (v b - μv)) ^ 2 ≤
      (∑ b : X, p b * (u b - μu) ^ 2) * (∑ b : X, p b * (v b - μv) ^ 2) := by
    rw [hrew, ← hsq u, ← hsq v]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hvar_le : ∀ w : X → ℝ,
      ∑ b : X, p b * (w b - ∑ c : X, p c * w c) ^ 2 ≤ ∑ b : X, w b ^ 2 := fun w ↦ by
    set μw : ℝ := ∑ c : X, p c * w c
    have hexp : ∀ b : X, p b * (w b - μw) ^ 2 =
        p b * w b ^ 2 - 2 * μw * (p b * w b) + μw ^ 2 * p b := fun _ ↦ by ring
    have hsum : ∑ b : X, p b * (w b - μw) ^ 2 = (∑ b : X, p b * w b ^ 2) - μw ^ 2 := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ b : X, p b * w b ^ 2) - 2 * μw * μw + μw ^ 2 * ∑ b : X, p b = _
      rw [hp.sum_eq_one]; ring
    have hle1 := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
      mul_le_of_le_one_left (sq_nonneg (w b)) (hp.le_one b)
    nlinarith [sq_nonneg μw]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul (hvar_le u) (hvar_le v)
    (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp.nonneg b) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

/-- Tighter covariance bound for any finite probability distribution `p`:
`|\mathrm{Cov}_p(u, v)| ≤ (1 / 2) * \sqrt{\sum_b u(b)^2} \sqrt{\sum_b v(b)^2}`. -/
theorem abs_cov_le_half_sqrt_mul_sqrt {X : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (u v : X → ℝ) :
    |∑ b : X, p b * (u b - ∑ c : X, p c * u c) * (v b - ∑ c : X, p c * v c)| ≤
      (1 / 2 : ℝ) * Real.sqrt (∑ b : X, u b ^ 2) * Real.sqrt (∑ b : X, v b ^ 2) := by
  classical
  set μu : ℝ := ∑ c : X, p c * u c
  set μv : ℝ := ∑ c : X, p c * v c
  have hrew : (∑ b : X, p b * (u b - μu) * (v b - μv)) =
      ∑ b : X, (Real.sqrt (p b) * (u b - μu)) * (Real.sqrt (p b) * (v b - μv)) :=
    Finset.sum_congr rfl fun b _ ↦ by
      conv_lhs => rw [← Real.mul_self_sqrt (hp.nonneg b)]
      ring
  have hsq : ∀ w : X → ℝ,
      (∑ b : X, (Real.sqrt (p b) * (w b - ∑ c : X, p c * w c)) ^ 2) =
        ∑ b : X, p b * (w b - ∑ c : X, p c * w c) ^ 2 := fun w ↦
    Finset.sum_congr rfl fun b _ ↦ by rw [mul_pow, Real.sq_sqrt (hp.nonneg b)]
  have hcs : (∑ b : X, p b * (u b - μu) * (v b - μv)) ^ 2 ≤
      (∑ b : X, p b * (u b - μu) ^ 2) * (∑ b : X, p b * (v b - μv) ^ 2) := by
    rw [hrew, ← hsq u, ← hsq v]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hvar_half : ∀ w : X → ℝ,
      ∑ b : X, p b * (w b - ∑ c : X, p c * w c) ^ 2 ≤ (1 / 2 : ℝ) * ∑ b : X, w b ^ 2 := by
    intro w
    set μw : ℝ := ∑ c : X, p c * w c
    have hexp : ∀ b : X, p b * (w b - μw) ^ 2 =
        p b * w b ^ 2 - 2 * μw * (p b * w b) + μw ^ 2 * p b := fun _ ↦ by ring
    have hvar_eq : ∑ b : X, p b * (w b - μw) ^ 2 = (∑ b : X, p b * w b ^ 2) - μw ^ 2 := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      change (∑ b : X, p b * w b ^ 2) - 2 * μw * μw + μw ^ 2 * ∑ b : X, p b = _
      rw [hp.sum_eq_one]; ring
    have hpair : ∑ a : X, ∑ b : X, p a * p b * (w a - w b) ^ 2 =
        2 * ((∑ a : X, p a * w a ^ 2) - μw ^ 2) := by
      have hid (a b : X) : p a * p b * (w a - w b) ^ 2 =
          (p a * w a ^ 2) * p b - 2 * (p a * w a) * (p b * w b) + p a * (p b * w b ^ 2) := by
        ring
      have h1 : ∑ a : X, ∑ b : X, (p a * w a ^ 2) * p b = ∑ a : X, p a * w a ^ 2 :=
        Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum, hp.sum_eq_one, mul_one]
      have h2 : ∑ a : X, ∑ b : X, 2 * (p a * w a) * (p b * w b) = 2 * μw ^ 2 := by
        calc ∑ a : X, ∑ b : X, 2 * (p a * w a) * (p b * w b)
            = ∑ b : X, ∑ a : X, 2 * (p a * w a) * (p b * w b) := Finset.sum_comm
          _ = ∑ b : X, (2 * ∑ a : X, p a * w a) * (p b * w b) :=
              Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
          _ = (2 * ∑ a : X, p a * w a) * ∑ b : X, p b * w b := by rw [← Finset.mul_sum]
          _ = 2 * μw ^ 2 := by change (2 * μw) * μw = _; ring
      have h3 : ∑ a : X, ∑ b : X, p a * (p b * w b ^ 2) = ∑ b : X, p b * w b ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]; ring
    have hdiag (a : X) : ∑ b : X, p a * p b * (w a - w b) ^ 2 =
        ∑ b ∈ Finset.univ.erase a, p a * p b * (w a - w b) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_pow two_ne_zero,
        mul_zero, zero_add]
    have hle_dbl : ∑ a : X, ∑ b : X, p a * p b * (w a - w b) ^ 2 ≤ ∑ a : X, w a ^ 2 := by
      have h1 : ∀ a : X, ∑ b ∈ Finset.univ.erase a, p a * p b * w a ^ 2 =
          p a * (1 - p a) * w a ^ 2 := fun a ↦ by
        rw [← Finset.sum_mul, ← Finset.mul_sum,
          show ∑ b ∈ Finset.univ.erase a, p b = 1 - p a from by
            linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ a), hp.sum_eq_one]]
      have h2 : ∑ a : X, ∑ b ∈ Finset.univ.erase a, p a * p b * w b ^ 2 =
          ∑ b : X, p b * (1 - p b) * w b ^ 2 := by
        have hflt (c : X) : Finset.univ.erase c = Finset.univ.filter (· ≠ c) := by
          ext d; simp [Finset.mem_erase, Finset.mem_filter]
        calc ∑ a : X, ∑ b ∈ Finset.univ.erase a, p a * p b * w b ^ 2
            = ∑ a : X, ∑ b : X, if b ≠ a then p a * p b * w b ^ 2 else 0 :=
              Finset.sum_congr rfl fun a _ ↦ by rw [hflt a, Finset.sum_filter]
          _ = ∑ b : X, ∑ a : X, if a ≠ b then p a * p b * w b ^ 2 else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
                simp only [ne_comm]
          _ = ∑ b : X, ∑ a ∈ Finset.univ.erase b, p a * p b * w b ^ 2 :=
              Finset.sum_congr rfl fun b _ ↦ by rw [hflt b, Finset.sum_filter]
          _ = ∑ b : X, p b * (1 - p b) * w b ^ 2 := Finset.sum_congr rfl fun b _ ↦ by
              have hsum_a : ∑ a ∈ Finset.univ.erase b, p a = 1 - p b := by
                linarith [Finset.add_sum_erase Finset.univ p (Finset.mem_univ b), hp.sum_eq_one]
              rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_a]; ring
      calc ∑ a : X, ∑ b : X, p a * p b * (w a - w b) ^ 2
          = ∑ a : X, ∑ b ∈ Finset.univ.erase a, p a * p b * (w a - w b) ^ 2 :=
            Finset.sum_congr rfl fun a _ ↦ hdiag a
        _ ≤ ∑ a : X, ∑ b ∈ Finset.univ.erase a, 2 * (p a * p b * w a ^ 2 + p a * p b * w b ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
              have hpa := hp.nonneg a; have hpb := hp.nonneg b
              nlinarith [sq_nonneg (w a + w b), mul_nonneg hpa hpb]
        _ = 4 * ∑ a : X, p a * (1 - p a) * w a ^ 2 := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ ↦ h1 a,
              h2]
            ring
        _ ≤ ∑ a : X, w a ^ 2 := by
            calc 4 * ∑ a : X, p a * (1 - p a) * w a ^ 2
                = ∑ a : X, (4 * p a * (1 - p a)) * w a ^ 2 := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ a : X, 1 * w a ^ 2 := Finset.sum_le_sum fun a _ ↦
                  mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (p a - 1 / 2)]) (sq_nonneg _)
              _ = ∑ a : X, w a ^ 2 := by simp
    linarith
  rw [← Real.sqrt_sq_eq_abs, show (1 / 2 : ℝ) * Real.sqrt (∑ b : X, u b ^ 2) *
      Real.sqrt (∑ b : X, v b ^ 2) = Real.sqrt (((1 / 2 : ℝ) * ∑ b : X, u b ^ 2) *
        ((1 / 2 : ℝ) * ∑ b : X, v b ^ 2)) from by
      rw [Real.sqrt_mul (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
        Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), ← mul_assoc,
        mul_assoc (Real.sqrt (1 / 2)), mul_comm (Real.sqrt (∑ b, u b ^ 2)) (Real.sqrt (1 / 2)),
        ← mul_assoc (Real.sqrt (1 / 2)), Real.mul_self_sqrt (by norm_num)]]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul (hvar_half u) (hvar_half v)
    (Finset.sum_nonneg fun b _ ↦ mul_nonneg (hp.nonneg b) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))

/-- Operator norm bound on the Hessian of `stratLyapVec` (`\label{EqnStratLsmooth}`,
Lemma `\label{LemVprops}(a)`): `‖∇² V(x)‖ ≤ ‖R‖² / τ`. -/
theorem l2_opNorm_hessStratLyapVec_le [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Σ i, A i)) :
    ‖fderiv ℝ (fun y ↦ fderiv ℝ (stratLyapVec R τ) y) x‖ ≤ ‖R‖ ^ 2 / τ := by
  rw [fderiv_fderiv_stratLyapVec R hτ x]
  let S (v : EuclideanSpace ℝ (Σ i, A i)) (j : ι) : ℝ :=
    Real.sqrt (∑ b : A j, (R *ᵥ v.ofLp) ⟨j, b⟩ ^ 2)
  have hS_bd : ∀ v : EuclideanSpace ℝ (Σ i, A i),
      Real.sqrt (∑ j : ι, S v j ^ 2) ≤ ‖R‖ * ‖v‖ := fun v ↦ by
    have hsq : ∑ j : ι, S v j ^ 2 = ∑ j : ι, ∑ b : A j, (R *ᵥ v.ofLp) ⟨j, b⟩ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have heq : ‖(EuclideanSpace.equiv (Σ i, A i) ℝ).symm (R *ᵥ v.ofLp)‖ =
        Real.sqrt (∑ j : ι, ∑ b : A j, (R *ᵥ v.ofLp) ⟨j, b⟩ ^ 2) := by
      rw [norm_euclideanSpace_sigma]; rfl
    simpa [hsq, ← heq] using Matrix.l2_opNorm_mulVec R v
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (sq_nonneg ‖R‖) hτ.le) fun h ↦
    ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (div_nonneg (sq_nonneg ‖R‖) hτ.le) (norm_nonneg h)) fun h' ↦ ?_
  rw [Real.norm_eq_abs, hessStratLyapVec_apply, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
  have hsum_abs : |∑ j : ι, ∑ b : A j,
      regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) b *
        ((R *ᵥ h.ofLp) ⟨j, b⟩ - ∑ c : A j,
          regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) c * (R *ᵥ h.ofLp) ⟨j, c⟩) *
        ((R *ᵥ h'.ofLp) ⟨j, b⟩ - ∑ c : A j,
          regBestResp τ (expectedPayoff R (splitVec x.ofLp) j) c * (R *ᵥ h'.ofLp) ⟨j, c⟩)| ≤
      ∑ j : ι, S h j * S h' j :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
      abs_cov_le_sqrt_mul_sqrt (isProbDist_regBestResp τ _) _ _)
  have hcs_j : ∑ j : ι, S h j * S h' j ≤ (‖R‖ * ‖h‖) * (‖R‖ * ‖h'‖) := by
    have h1 : ∑ j : ι, S h j * S h' j ≤
        Real.sqrt (∑ j : ι, S h j ^ 2) * Real.sqrt (∑ j : ι, S h' j ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (S h) (S h'))
    exact h1.trans (mul_le_mul (hS_bd h) (hS_bd h') (Real.sqrt_nonneg _)
      (mul_nonneg (norm_nonneg R) (norm_nonneg h)))
  exact (mul_le_mul_of_nonneg_left (hsum_abs.trans hcs_j) (inv_pos.mpr hτ).le).trans_eq (by ring)

/-- Gradient Lipschitz continuity on `EuclideanSpace ℝ (Σ i, A i)`:
`‖fderiv ℝ (stratLyapVec R τ) x - fderiv ℝ (stratLyapVec R τ) y‖ ≤ (‖R‖ ^ 2 / τ) * ‖x - y‖`. -/
theorem norm_fderiv_stratLyapVec_sub_le [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ)
    (x y : EuclideanSpace ℝ (Σ i, A i)) :
    ‖fderiv ℝ (stratLyapVec R τ) x - fderiv ℝ (stratLyapVec R τ) y‖ ≤
      (‖R‖ ^ 2 / τ) * ‖x - y‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hasFDerivAt_fderiv_stratLyapVec R hτ z).differentiableAt)
    (fun z _ ↦ l2_opNorm_hessStratLyapVec_le R hτ z) (mem_univ y) (mem_univ x)

/-- Euclidean gradient Lipschitz continuity of `gradStratLyap R τ` on `(∀ i, A i → ℝ)`:
`jointL2Norm (gradStratLyap R τ π - gradStratLyap R τ π') ≤
  (‖R‖ ^ 2 / τ) * jointL2Norm (π - π')`. -/
theorem l2_norm_gradStratLyap_sub_le [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) (π π' : ∀ i, A i → ℝ) :
    jointL2Norm (gradStratLyap R τ π - gradStratLyap R τ π') ≤
      (‖R‖ ^ 2 / τ) * jointL2Norm (π - π') := by
  have h1 := norm_fderiv_stratLyapVec_sub_le R hτ (jointEuclidEquiv π) (jointEuclidEquiv π')
  rwa [fderiv_stratLyapVec R hτ, fderiv_stratLyapVec R hτ, splitVec_jointEuclidEquiv,
    splitVec_jointEuclidEquiv, ← map_sub, ← map_sub, innerSL_apply_norm,
    ← map_sub (jointEuclidEquiv : (∀ i, A i → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Σ i, A i)),
    norm_jointEuclidEquiv, norm_jointEuclidEquiv] at h1

/-- Quadratic Taylor descent bound (`L`-smoothness upper bound) for `stratLyap` with
`L = ‖R‖ ^ 2 / τ`. -/
theorem stratLyap_le_add_grad_add_sq [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [DecidableEq ι] [∀ i, DecidableEq (A i)]
    (R : Matrix (Σ i, A i) (Σ i, A i) ℝ) {τ : ℝ} (hτ : 0 < τ) (π π' : ∀ i, A i → ℝ) :
    stratLyap R τ π' ≤ stratLyap R τ π +
      (∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (π' i a - π i a)) +
      (‖R‖ ^ 2 / (2 * τ)) * (∑ i : ι, ∑ a : A i, (π' i a - π i a) ^ 2) := by
  set x := jointEuclidEquiv π
  set y := jointEuclidEquiv π'
  set g₀ := jointEuclidEquiv (gradStratLyap R τ π)
  set L : ℝ := ‖R‖ ^ 2 / τ
  let φ : ℝ → ℝ := fun t ↦ stratLyapVec R τ (x + t • (y - x))
  let B : ℝ → ℝ := fun t ↦ stratLyapVec R τ x + t * ⟪g₀, y - x⟫ + (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hφ : ∀ t : ℝ, HasDerivAt φ
      ⟪jointEuclidEquiv (gradStratLyap R τ (splitVec (x + t • (y - x)).ofLp)), y - x⟫ t :=
    fun t ↦ by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hasFDerivAt_stratLyapVec R hτ (x + t • (y - x))).comp_hasDerivAt t (hline t)
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g₀, y - x⟫ + L * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ stratLyapVec R τ x + s * ⟪g₀, y - x⟫) ⟪g₀, y - x⟫ t := by
      simpa using ((hasDerivAt_id' t).mul_const ⟪g₀, y - x⟫).const_add (stratLyapVec R τ x)
    have h2 : HasDerivAt (fun s : ℝ ↦ L / 2 * s ^ 2 * ‖y - x‖ ^ 2) (L * t * ‖y - x‖ ^ 2) t :=
      (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)).congr_deriv (by ring)
    exact h1.add h2
  have hmono : MonotoneOn (fun t ↦ B t - φ t) (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      ((continuous_iff_continuousAt.mpr fun t ↦ (hB t).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt)).continuousOn
      (fun t _ ↦ ((hB t).sub (hφ t)).hasDerivWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hmvt := norm_fderiv_stratLyapVec_sub_le R hτ (x + t • (y - x)) x
    rw [fderiv_stratLyapVec R hτ, fderiv_stratLyapVec R hτ, splitVec_jointEuclidEquiv, ← map_sub,
      innerSL_apply_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hmvt
    have hsub_le :
        ⟪jointEuclidEquiv (gradStratLyap R τ (splitVec (x + t • (y - x)).ofLp)) - g₀,
          y - x⟫ ≤ L * t * ‖y - x‖ ^ 2 :=
      ((real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right hmvt (norm_nonneg _))).trans_eq (by ring)
    rw [inner_sub_left] at hsub_le; linarith
  have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hin : ⟪g₀, y - x⟫ = ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (π' i a - π i a) := by
    rw [inner_euclideanSpace_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [g₀, x, y]
  have hnorm : ‖y - x‖ ^ 2 = ∑ i : ι, ∑ a : A i, (π' i a - π i a) ^ 2 := by
    rw [← map_sub, norm_sq_jointEuclidEquiv, jointL2NormSq_apply]; rfl
  have hφ0 : φ 0 = stratLyap R τ π := by simp [φ, x]
  have hφ1 : φ 1 = stratLyap R τ π' := by simp [φ, y]
  have hB0 : B 0 = stratLyap R τ π := by simp [B, x]
  have hB1 : B 1 = stratLyap R τ π +
      (∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (π' i a - π i a)) +
      (‖R‖ ^ 2 / (2 * τ)) * (∑ i : ι, ∑ a : A i, (π' i a - π i a) ^ 2) := by
    simp only [B, L, one_mul, one_pow, mul_one, stratLyapVec_jointEuclidEquiv, x, hin, hnorm]
    ring
  linarith

end StratLyapCalculus

/-! ### 4. `1/τ`-Lipschitzness of `regBestResp` -/

section RegBestRespLipschitz

private def regBestRespVec {X : Type*} [Fintype X] (τ : ℝ) (w : EuclideanSpace ℝ X) :
    EuclideanSpace ℝ X :=
  WithLp.toLp 2 (regBestResp τ w.ofLp)

private def regBestRespFDeriv {X : Type*} [Fintype X] (τ : ℝ) (w : EuclideanSpace ℝ X) :
    EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ X :=
  (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun y ↦
      ((τ⁻¹ * regBestResp τ w.ofLp y) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y -
          ∑ a : X, regBestResp τ w.ofLp a •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a)).comp
        (EuclideanSpace.equiv X ℝ).toContinuousLinearMap)

private lemma hasFDerivAt_regBestRespVec {X : Type*} [Fintype X] [Nonempty X] (τ : ℝ)
    (w : EuclideanSpace ℝ X) :
    HasFDerivAt (regBestRespVec τ) (regBestRespFDeriv τ w) w := by
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ X ↦ regBestResp τ v.ofLp)
      (ContinuousLinearMap.pi fun y ↦
        ((τ⁻¹ * regBestResp τ w.ofLp y) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) y -
            ∑ a : X, regBestResp τ w.ofLp a •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ ℝ) a)).comp
          (EuclideanSpace.equiv X ℝ).toContinuousLinearMap) w := by
    rw [hasFDerivAt_pi]
    exact fun y ↦ (hasFDerivAt_regBestResp_apply τ w.ofLp y).comp w
      (EuclideanSpace.equiv X ℝ).toContinuousLinearMap.hasFDerivAt
  exact (EuclideanSpace.equiv X ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp w hpi

/-- Sharp $\ell^2$-Lipschitz continuity of `regBestResp τ` with constant `(2 * τ)⁻¹` on a single
player's payoff vectors. -/
theorem l2_norm_regBestResp_sub_le_half {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (u v : X → ℝ) :
    Real.sqrt (∑ a : X, (regBestResp τ u a - regBestResp τ v a) ^ 2) ≤
      (2 * τ)⁻¹ * Real.sqrt (∑ a : X, (u a - v a) ^ 2) := by
  classical
  have h2τ : 0 ≤ (2 * τ)⁻¹ := by positivity
  have hbound : ∀ w : EuclideanSpace ℝ X, ‖fderiv ℝ (regBestRespVec τ) w‖ ≤ (2 * τ)⁻¹ := fun w ↦ by
    rw [(hasFDerivAt_regBestRespVec τ w).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ h2τ fun h ↦ ?_
    set D := regBestRespFDeriv τ w
    set p := regBestResp τ w.ofLp
    have hp := isProbDist_regBestResp τ w.ofLp
    have hinner : ‖D h‖ ^ 2 ≤ (2 * τ)⁻¹ * ‖h‖ * ‖D h‖ := by
      have h2 : ‖D h‖ ^ 2 = τ⁻¹ * ∑ y : X,
          p y * (h y - ∑ a : X, p a * h a) * ((D h) y - ∑ a : X, p a * (D h) a) := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [star_trivial]
        rw [sum_prob_mul_centered_mul_centered hp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hDy : (D h) y = τ⁻¹ * p y * (h y - ∑ a : X, p a * h a) := by
          simp only [D, regBestRespFDeriv, p, ContinuousLinearMap.comp_apply,
            ContinuousLinearEquiv.coe_coe, PiLp.coe_symm_continuousLinearEquiv,
            PiLp.coe_continuousLinearEquiv, WithLp.ofLp_toLp, ContinuousLinearMap.pi_apply,
            FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum, Pi.smul_apply, Pi.sub_apply,
            Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        have hofD : (D h).ofLp y = (D h) y := rfl
        rw [hofD, hDy]; ring
      have hn : ∀ z : EuclideanSpace ℝ X, √(∑ b : X, z.ofLp b ^ 2) = ‖z‖ := fun z ↦ by
        rw [← Real.sqrt_sq (norm_nonneg z), EuclideanSpace.real_norm_sq_eq]
      have hcov := abs_cov_le_half_sqrt_mul_sqrt hp (fun y ↦ h y) (fun y ↦ (D h) y)
      rw [show (∑ b : X, h b ^ 2) = ∑ b : X, h.ofLp b ^ 2 from rfl,
        show (∑ b : X, (D h) b ^ 2) = ∑ b : X, (D h).ofLp b ^ 2 from rfl, hn h, hn (D h)] at hcov
      rw [h2]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcov)
        (inv_pos.mpr hτ).le).trans_eq (by ring)
    rcases eq_or_lt_of_le (norm_nonneg (D h)) with h0 | hpos
    · rw [← h0]; exact mul_nonneg h2τ (norm_nonneg h)
    · exact le_of_mul_le_mul_right (by simpa [sq] using hinner) hpos
  have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun w _ ↦ (hasFDerivAt_regBestRespVec τ w).differentiableAt)
    (fun w _ ↦ hbound w) (mem_univ (WithLp.toLp 2 v)) (mem_univ (WithLp.toLp 2 u))
  have hL : ‖regBestRespVec τ (WithLp.toLp 2 u) - regBestRespVec τ (WithLp.toLp 2 v)‖ =
      Real.sqrt (∑ a : X, (regBestResp τ u a - regBestResp τ v a) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; congr 1
  have hR : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ X) - WithLp.toLp 2 v‖ =
      Real.sqrt (∑ a : X, (u a - v a) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]; rfl
  rwa [hL, hR] at hmvt

/-- Squared sharp $\ell^2$-Lipschitz inequality for `regBestResp τ` with constant `(2 * τ)⁻¹`. -/
theorem sum_sq_regBestResp_sub_le_half {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (u v : X → ℝ) :
    ∑ a : X, (regBestResp τ u a - regBestResp τ v a) ^ 2 ≤
      (2 * τ)⁻¹ ^ 2 * ∑ a : X, (u a - v a) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (l2_norm_regBestResp_sub_le_half hτ u v) 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

/-- Joint squared sharp $\ell^2$-Lipschitz inequality for `regBestResp τ` across players. -/
theorem sum_sum_sq_regBestResp_sub_le_half {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 0 < τ) (u v : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, (regBestResp τ (u i) a - regBestResp τ (v i) a) ^ 2 ≤
      (2 * τ)⁻¹ ^ 2 * ∑ i : ι, ∑ a : A i, (u i a - v i a) ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ sum_sq_regBestResp_sub_le_half hτ (u i) (v i)

/-- Joint sharp $\ell^2$-Lipschitz inequality for `regBestResp τ` with constant `(2 * τ)⁻¹`. -/
theorem l2_norm_joint_regBestResp_sub_le_half {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 0 < τ) (u v : ∀ i, A i → ℝ) :
    Real.sqrt (∑ i : ι, ∑ a : A i, (regBestResp τ (u i) a - regBestResp τ (v i) a) ^ 2) ≤
      (2 * τ)⁻¹ * Real.sqrt (∑ i : ι, ∑ a : A i, (u i a - v i a) ^ 2) := by
  have h := Real.sqrt_le_sqrt (sum_sum_sq_regBestResp_sub_le_half hτ u v)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h

/-- $\ell^2$-Lipschitz continuity of `regBestResp τ` with constant `τ⁻¹` on a single player's
payoff vectors. -/
theorem l2_norm_regBestResp_sub_le {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (u v : X → ℝ) :
    Real.sqrt (∑ a : X, (regBestResp τ u a - regBestResp τ v a) ^ 2) ≤
      τ⁻¹ * Real.sqrt (∑ a : X, (u a - v a) ^ 2) :=
  (l2_norm_regBestResp_sub_le_half hτ u v).trans <| mul_le_mul_of_nonneg_right
    (inv_anti₀ hτ (by linarith)) (Real.sqrt_nonneg _)

/-- Squared $\ell^2$-Lipschitz inequality for `regBestResp τ` on a single player's payoffs. -/
theorem sum_sq_regBestResp_sub_le {X : Type*} [Fintype X] [Nonempty X]
    {τ : ℝ} (hτ : 0 < τ) (u v : X → ℝ) :
    ∑ a : X, (regBestResp τ u a - regBestResp τ v a) ^ 2 ≤
      τ⁻¹ ^ 2 * ∑ a : X, (u a - v a) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (l2_norm_regBestResp_sub_le hτ u v) 2
  rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq

/-- Joint squared $\ell^2$-Lipschitz inequality for `regBestResp τ` across all players `i : ι`. -/
theorem sum_sum_sq_regBestResp_sub_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 0 < τ) (u v : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i, (regBestResp τ (u i) a - regBestResp τ (v i) a) ^ 2 ≤
      τ⁻¹ ^ 2 * ∑ i : ι, ∑ a : A i, (u i a - v i a) ^ 2 := by
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ sum_sq_regBestResp_sub_le hτ (u i) (v i)

/-- Joint $\ell^2$-Lipschitz inequality for `regBestResp τ` across all players `i : ι`. -/
theorem l2_norm_joint_regBestResp_sub_le {ι : Type*} {A : ι → Type*}
    [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {τ : ℝ} (hτ : 0 < τ) (u v : ∀ i, A i → ℝ) :
    Real.sqrt (∑ i : ι, ∑ a : A i, (regBestResp τ (u i) a - regBestResp τ (v i) a) ^ 2) ≤
      τ⁻¹ * Real.sqrt (∑ i : ι, ∑ a : A i, (u i a - v i a) ^ 2) := by
  have h := Real.sqrt_le_sqrt (sum_sum_sq_regBestResp_sub_le hτ u v)
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_pos.mpr hτ).le] at h

end RegBestRespLipschitz

/-! ### 5. Negative Drift of `stratLyap` (`LemVprops(b)`) -/

section NegativeDrift

variable {ι : Type*} {A : ι → Type*}

/-- Negative drift inequality for `stratLyap` (`\label{EqnStratNegativeDrift}`,
Lemma `\label{LemVprops}(b)`):
`∑ i, ∑ a, gradStratLyap R τ π i a * (regBestResp τ (expectedPayoff R π i) a - π i a) ≤
  -stratLyap R τ π + (Fintype.card ι : ℝ) * τ * Real.log (maxActions A)`. -/
theorem gradStratLyap_inner_regBestResp_sub_le [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [Nonempty ι]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ} (_hπ : ∀ i, IsProbDist (π i)) :
    ∑ i : ι, ∑ a : A i,
        gradStratLyap R τ π i a * (regBestResp τ (expectedPayoff R π i) a - π i a) ≤
      -stratLyap R τ π + (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
  set σ := fun i ↦ regBestResp τ (expectedPayoff R π i)
  have hσ : ∀ i, IsProbDist (σ i) := fun i ↦ isProbDist_regBestResp τ _
  have hinner : ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (σ i a - π i a) =
      -∑ j : ι, ∑ b : A j, σ j b * expectedPayoff R π j b := by
    rw [sum_gradStratLyap_mul R τ π (fun i a ↦ σ i a - π i a)]
    have hexp : ∀ j (b : A j), expectedPayoff R (fun i a ↦ σ i a - π i a) j b =
        expectedPayoff R σ j b - expectedPayoff R π j b := fun j b ↦ by
      simp only [expectedPayoff_apply, mul_sub, Finset.sum_sub_distrib]
    simp_rw [hexp, mul_sub, Finset.sum_sub_distrib]
    rw [hR.sum_payoff_eq_zero hσ, zero_sub]
  rw [hinner, stratLyap_eq_sum_regBestResp R hτ π]
  have hsum_ent : ∑ j : ι, τ * finiteShannonEntropy (σ j) ≤
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
    calc ∑ j : ι, τ * finiteShannonEntropy (σ j)
        ≤ ∑ _j : ι, τ * Real.log (maxActions A) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left ((finiteShannonEntropy_le_log_card (hσ j)).trans
            (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
              (Nat.cast_le.mpr (card_le_maxActions j)))) hτ.le
      _ = (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  simp only [Finset.sum_add_distrib, neg_add] at *; linarith

end NegativeDrift

/-! ### 6. Quadratic Lower Bound and Perturbation Bound (`LemVpropsPartial`) -/

section LemVpropsPartial

variable {ι : Type*} {A : ι → Type*}

/-- Quadratic lower bound (`\label{LemVpropsPartial}(a)`): under the standing zero-sum assumption
`IsZeroSumPolymatrixGame R`, `0 < τ`, and `∀ i, IsProbDist (π i)`,
`(τ / 2) * ∑ i, ∑ a, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 ≤ stratLyap R τ π`. -/
theorem stratLyap_ge_half_tau_mul_norm_sq [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ : ℝ} (hτ : 0 < τ) {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) :
    (τ / 2) * ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 ≤
      stratLyap R τ π := by
  have hplayer : ∀ i : ι,
      (τ / 2) * ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 ≤
        ((∑ a : A i, regBestResp τ (expectedPayoff R π i) a * expectedPayoff R π i a) +
          τ * finiteShannonEntropy (regBestResp τ (expectedPayoff R π i))) -
          ((∑ a : A i, π i a * expectedPayoff R π i a) + τ * finiteShannonEntropy (π i)) := by
    intro i
    set q := expectedPayoff R π i
    set σ := regBestResp τ q
    let g : (A i → ℝ) → ℝ := fun p ↦ (∑ a : A i, p a * q a) + τ * finiteShannonEntropy p
    have hsc_ent : TauCeti.IsStronglyConvexWrt {p : A i → ℝ | IsProbDist p}
        l1NormVec τ (fun p ↦ τ * shiftedNegEntropy p) := by
      simpa only [mul_one] using isStronglyConvexWrt_l1NormVec_shiftedNegEntropy.const_mul hτ.le
    let L : (A i → ℝ) →ₗ[ℝ] ℝ := ∑ a : A i, (-q a) • LinearMap.proj a
    have hL_eval : ∀ p : A i → ℝ, L p = -(∑ a : A i, p a * q a) := fun p ↦ by
      simp [L, mul_comm, Finset.sum_neg_distrib]
    have haff : TauCeti.IsStronglyConvexWrt {p : A i → ℝ | IsProbDist p} l1NormVec 0
        (fun p ↦ -(∑ a : A i, p a * q a) - τ * Real.log (Fintype.card (A i))) :=
      TauCeti.isStronglyConvexWrt_zero_iff.mpr
        (((L.convexOn convex_isProbDist).add_const (-(τ * Real.log (Fintype.card (A i))))).congr
          fun p _ ↦ by dsimp only [Pi.add_apply]; linarith [hL_eval p])
    have hneg_g : TauCeti.IsStronglyConvexWrt {p : A i → ℝ | IsProbDist p} l1NormVec τ
        (fun p ↦ -g p) := by
      have hsc_sum := haff.add hsc_ent
      rw [zero_add] at hsc_sum
      refine ⟨hsc_sum.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simpa only [g, finiteShannonEntropy_eq_log_card_sub_shiftedNegEntropy, sub_eq_add_neg,
        mul_add, mul_neg, neg_add, neg_neg, add_assoc, add_left_comm] using
        hsc_sum.2 hx hy ha hb hab
    have hmax : IsMaxOn g {p : A i → ℝ | IsProbDist p} σ := fun p hp ↦ by
      rw [show g σ = τ * Finset.univ.logSumExp (fun a : A i ↦ τ⁻¹ * q a) from
        playerObj_regBestResp_eq hτ q]
      exact (playerOpt_eq_tau_mul_logSumExp hτ q).2 ⟨p, hp, rfl⟩
    have hgrowth := mul_sq_le_sub_of_isStronglyConvexWrt_neg_isMaxOn hneg_g l1NormVec_neg
      (isProbDist_regBestResp τ q) hmax (hπ i)
    have hl2_le_l1 : ∑ a : A i, (σ a - π i a) ^ 2 ≤ (l1NormVec (σ - π i)) ^ 2 := by
      rw [l1NormVec_apply]
      exact (Finset.sum_congr rfl fun _ _ ↦ (sq_abs _).symm).trans_le
        (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _)
    rw [l1NormVec_sub_comm] at hgrowth
    exact (mul_le_mul_of_nonneg_left hl2_le_l1 (div_nonneg hτ.le (by norm_num))).trans hgrowth
  have hsum : (τ / 2) * ∑ i : ι, ∑ a : A i, (regBestResp τ (expectedPayoff R π i) a - π i a) ^ 2 ≤
      stratLyap R τ π - ((∑ i : ι, ∑ a : A i, π i a * expectedPayoff R π i a) +
        τ * ∑ i : ι, finiteShannonEntropy (π i)) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ ↦ hplayer i).trans_eq ?_
    rw [Finset.sum_sub_distrib, ← stratLyap_eq_sum_regBestResp R hτ π, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hzs := hR.sum_payoff_eq_zero hπ
  have hent : 0 ≤ τ * ∑ i : ι, finiteShannonEntropy (π i) :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun i _ ↦ finiteShannonEntropy_nonneg (hπ i))
  linarith

/-- Sharp perturbation inner-product bound (underlying `\label{LemVpropsPartial}(b)`):
for `0 < τ`, `0 < r`, any mixed strategy profile `π`, and any payoff estimate `u`:
`∑ i, ∑ a, gradStratLyap R τ π i a *
    (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) ≤
  (r * τ / 2) * (Fintype.card ι : ℝ) +
    (‖R‖ ^ 2 / (2 * r * τ ^ 3)) * ∑ i, ∑ a, (expectedPayoff R π i a - u i a) ^ 2`. -/
theorem gradStratLyap_inner_regBestResp_perturbation_le_sharp [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [Nonempty ι] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ r : ℝ} (hτ : 0 < τ) (hr0 : 0 < r)
    (π u : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i,
        gradStratLyap R τ π i a *
          (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) ≤
      (r * τ / 2) * (Fintype.card ι : ℝ) +
        (‖R‖ ^ 2 / (2 * r * τ ^ 3)) *
          ∑ i : ι, ∑ a : A i, (expectedPayoff R π i a - u i a) ^ 2 := by
  set q := expectedPayoff R π
  set σq := fun i ↦ regBestResp τ (q i)
  set σu := fun i ↦ regBestResp τ (u i)
  have hσq : ∀ i, IsProbDist (σq i) := fun i ↦ isProbDist_regBestResp τ (q i)
  have hσu : ∀ i, IsProbDist (σu i) := fun i ↦ isProbDist_regBestResp τ (u i)
  have hlhs : ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a * (σu i a - σq i a) =
      ∑ j : ι, ∑ b : A j, (σq j b - σu j b) * expectedPayoff R σu j b := by
    rw [sum_gradStratLyap_mul R τ π (fun i a ↦ σu i a - σq i a)]
    have hexp : ∀ j (b : A j), expectedPayoff R (fun i a ↦ σu i a - σq i a) j b =
        expectedPayoff R σu j b - expectedPayoff R σq j b := fun j b ↦ by
      simp only [expectedPayoff_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [hexp, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hR.sum_payoff_eq_zero hσq, hR.sum_payoff_eq_zero hσu]
  rw [hlhs]
  set D : ℝ := ∑ i : ι, ∑ a : A i, (q i a - u i a) ^ 2
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hσ_diff : ‖jointEuclidEquiv (σq - σu)‖ ≤ τ⁻¹ * Real.sqrt D := by
    rw [norm_jointEuclidEquiv, jointL2Norm_apply, jointL2NormSq_apply]
    exact l2_norm_joint_regBestResp_sub_le hτ q u
  have hσu_norm : ‖jointEuclidEquiv σu‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    rw [norm_jointEuclidEquiv, jointL2Norm_apply, jointL2NormSq_apply]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i : ι, ∑ a : A i, (σu i a) ^ 2
        ≤ ∑ i : ι, ∑ a : A i, σu i a := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
          fun a _ ↦ by nlinarith [(hσu i).nonneg a, (hσu i).le_one a]
      _ = (Fintype.card ι : ℝ) := by simp [fun i ↦ (hσu i).sum_eq_one]
  have hinner_bd : ∑ j : ι, ∑ b : A j, (σq j b - σu j b) * expectedPayoff R σu j b ≤
      τ⁻¹ * Real.sqrt D * ‖R‖ * Real.sqrt (Fintype.card ι : ℝ) := by
    have hid : ∑ j : ι, ∑ b : A j, (σq j b - σu j b) * expectedPayoff R σu j b =
        ⟪jointEuclidEquiv (σq - σu),
          (EuclideanSpace.equiv (Σ i, A i) ℝ).symm (R *ᵥ jointVec σu)⟫ := by
      rw [inner_euclideanSpace_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      change _ = jointEuclidEquiv (σq - σu) ⟨j, b⟩ * (R *ᵥ jointVec σu) ⟨j, b⟩
      rw [jointEuclidEquiv_apply, ← jointVec_expectedPayoff, jointVec_apply]; rfl
    have hR_bd : ‖(EuclideanSpace.equiv (Σ i, A i) ℝ).symm (R *ᵥ jointVec σu)‖ ≤
        ‖R‖ * ‖jointEuclidEquiv σu‖ := by
      simpa [jointEuclidEquiv_toLp, WithLp.ofLp_toLp] using
        Matrix.l2_opNorm_mulVec R (jointEuclidEquiv σu)
    have hprod := mul_le_mul hσ_diff (hR_bd.trans (mul_le_mul_of_nonneg_left hσu_norm
      (norm_nonneg R))) (norm_nonneg _) (mul_nonneg (inv_pos.mpr hτ).le (Real.sqrt_nonneg _))
    rw [hid]
    exact ((real_inner_le_norm _ _).trans hprod).trans_eq (by ring)
  have hyoung : τ⁻¹ * Real.sqrt D * ‖R‖ * Real.sqrt (Fintype.card ι : ℝ) ≤
      (‖R‖ ^ 2 / (2 * r * τ ^ 3)) * D + (r * τ / 2) * (Fintype.card ι : ℝ) := by
    have h2ab : 2 * (‖R‖ * Real.sqrt D) * (r * τ ^ 2 * Real.sqrt (Fintype.card ι : ℝ)) ≤
        ‖R‖ ^ 2 * D + r ^ 2 * τ ^ 4 * (Fintype.card ι : ℝ) := by
      have h1 : (‖R‖ * Real.sqrt D) ^ 2 = ‖R‖ ^ 2 * D := by rw [mul_pow, Real.sq_sqrt hD_nn]
      have h2 : (r * τ ^ 2 * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 =
          r ^ 2 * τ ^ 4 * (Fintype.card ι : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      nlinarith [sq_nonneg (‖R‖ * Real.sqrt D - r * τ ^ 2 * Real.sqrt (Fintype.card ι : ℝ))]
    calc τ⁻¹ * Real.sqrt D * ‖R‖ * Real.sqrt (Fintype.card ι : ℝ)
        = (2 * (‖R‖ * Real.sqrt D) * (r * τ ^ 2 * Real.sqrt (Fintype.card ι : ℝ))) /
            (2 * r * τ ^ 3) := by field_simp [hr0.ne', hτ.ne']
      _ ≤ (‖R‖ ^ 2 * D + r ^ 2 * τ ^ 4 * (Fintype.card ι : ℝ)) / (2 * r * τ ^ 3) :=
          div_le_div_of_nonneg_right h2ab (by positivity)
      _ = (‖R‖ ^ 2 / (2 * r * τ ^ 3)) * D + (r * τ / 2) * (Fintype.card ι : ℝ) := by
          field_simp [hr0.ne', hτ.ne']
  exact (hinner_bd.trans hyoung).trans_eq (add_comm _ _)

/-- Perturbation inner-product bound (`\label{LemVpropsPartial}(b)`): for `0 < τ`, `r ∈ (0, 1)`,
any mixed strategy profile `π`, and any payoff estimate `u`:
`∑ i, ∑ a, gradStratLyap R τ π i a *
    (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) ≤
  (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) + r * stratLyap R τ π +
    (‖R‖ ^ 2 / (2 * r * τ ^ 3)) * ∑ i, ∑ a, (expectedPayoff R π i a - u i a) ^ 2`. -/
theorem gradStratLyap_inner_regBestResp_perturbation_le [Fintype ι] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [Nonempty ι] [DecidableEq ι] [∀ i, DecidableEq (A i)]
    {R : Matrix (Σ i, A i) (Σ i, A i) ℝ} (hR : IsZeroSumPolymatrixGame R)
    {τ r : ℝ} (hτ : 0 < τ) (hr : r ∈ Set.Ioo 0 1)
    {π : ∀ i, A i → ℝ} (hπ : ∀ i, IsProbDist (π i)) (u : ∀ i, A i → ℝ) :
    ∑ i : ι, ∑ a : A i,
        gradStratLyap R τ π i a *
          (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) ≤
      (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) + r * stratLyap R τ π +
        (‖R‖ ^ 2 / (2 * r * τ ^ 3)) *
          ∑ i : ι, ∑ a : A i, (expectedPayoff R π i a - u i a) ^ 2 := by
  have hr0 : 0 < r := hr.1
  have hsharp := gradStratLyap_inner_regBestResp_perturbation_le_sharp hR hτ hr0 π u
  have hV_nn : 0 ≤ stratLyap R τ π := stratLyap_nonneg hR hτ.le hπ
  by_cases hA : maxActions A = 1
  · have hsub : ∀ i : ι, Subsingleton (A i) := fun i ↦
      Fintype.card_le_one_iff_subsingleton.mp (hA ▸ card_le_maxActions i)
    have h0 : ∑ i : ι, ∑ a : A i, gradStratLyap R τ π i a *
        (regBestResp τ (u i) a - regBestResp τ (expectedPayoff R π i) a) = 0 := by
      have hp1 : ∀ i (p : A i → ℝ) (a : A i), IsProbDist p → p a = 1 := fun i p a hp ↦ by
        simpa [Finset.sum_eq_single a (fun c _ hca ↦ absurd ((hsub i).elim c a) hca)
          (fun ha ↦ absurd (Finset.mem_univ a) ha)] using hp.sum_eq_one
      exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ by
        rw [hp1 i _ a (isProbDist_regBestResp τ (u i)),
          hp1 i _ a (isProbDist_regBestResp τ (expectedPayoff R π i)), sub_self, mul_zero]
    rw [h0, hA, Nat.cast_one, Real.log_one, mul_zero, zero_add]
    exact add_nonneg (mul_nonneg hr0.le hV_nn) (mul_nonneg (div_nonneg (sq_nonneg _)
      (by positivity)) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · have hA2 : 2 ≤ maxActions A := by have hpos := maxActions_pos (A := A); omega
    have hlog2 : (1 / 2 : ℝ) < Real.log (maxActions A) :=
      (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) < Real.log 2).trans_le
        (Real.log_le_log (by norm_num) (by exact_mod_cast hA2))
    have hlog_bd : (r * τ / 2) * (Fintype.card ι : ℝ) ≤
        (Fintype.card ι : ℝ) * τ * Real.log (maxActions A) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) hτ.le, hr.2, hlog2]
    linarith [mul_nonneg hr0.le hV_nn]

end LemVpropsPartial

end

end Papers.arxiv_2407_20128

end
