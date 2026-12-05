module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Compression.Contractive
public import PaperLib.Optimization.Compression.Unbiased
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinatewise Preconditioners, Assumptions, and Constants for MicroAdam

Coordinatewise Euclidean operations, adaptive preconditioners, compression and smoothness
assumptions, and convergence constants for MicroAdam (`arXiv:2405.15593v1`, Section 4 and
Appendix E), formalized under standard Lean axioms on canonical `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Coordinatewise Euclidean operations & norms**: `vecSq`, `vecMaxEntry`, `vecMul`,
  `adamPrecond`, `l1Norm`, `norm_le_l1Norm`, `norm_vecMul_le_norm_mul_l1Norm`.
- **Compression and objective assumptions**: `IsContractiveGradCompressor`,
  `IsUnbiasedErrorCompressor`, `IsSmoothLowerBounded`, `IsPLCondition`,
  `isPolyakLojasiewicz_iff_lowerBounded_and_isPLCondition`.
- **Convergence constants**: `qOmega`, `constC0`, `constC2`, `constC1`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`):
  - `\label{ass:quant}` (Assumption 1, line 434): `IsContractiveGradCompressor`.
  - `\label{ass:quant-error}` (Assumption 2, line 445): `IsUnbiasedErrorCompressor`.
  - `\label{ass:smooth}` (Assumption 3, line 489): `IsSmoothLowerBounded`.
  - `\label{ass:PL}` (Assumption 6, line 535): `IsPLCondition` (bridged to
    `TauCeti.IsPolyakLojasiewicz`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-! ### Coordinatewise Euclidean operations and `ℓ¹` / `ℓ²` bridges -/

/-- Coordinatewise square $u \mapsto (u_i^2)_{i=1}^d$ on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (u i) ^ 2

/-- Definitional unfolding of `vecSq`. -/
theorem vecSq_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    vecSq u = WithLp.toLp 2 fun i ↦ (u i) ^ 2 := rfl

@[simp, grind =]
theorem vecSq_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecSq u i = (u i) ^ 2 := rfl

@[simp]
theorem vecSq_zero {d : ℕ} : vecSq (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp

/-- Continuity of `vecSq`. -/
theorem continuous_vecSq {d : ℕ} :
    Continuous (vecSq : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  unfold vecSq
  fun_prop

/-- Coordinatewise maximum $(u, v) \mapsto (\max(u_i, v_i))_{i=1}^d$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecMaxEntry {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ max (u i) (v i)

/-- Definitional unfolding of `vecMaxEntry`. -/
theorem vecMaxEntry_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    vecMaxEntry u v = WithLp.toLp 2 fun i ↦ max (u i) (v i) := rfl

@[simp, grind =]
theorem vecMaxEntry_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecMaxEntry u v i = max (u i) (v i) := rfl

/-- Joint continuity of `vecMaxEntry`. -/
theorem continuous_vecMaxEntry {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      vecMaxEntry p.1 p.2) := by
  unfold vecMaxEntry
  fun_prop

/-- Coordinatewise (Hadamard) product $u \otimes v = (u_i v_i)_{i=1}^d$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def vecMul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u i * v i

/-- Definitional unfolding of `vecMul`. -/
theorem vecMul_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    vecMul u v = WithLp.toLp 2 fun i ↦ u i * v i := rfl

@[simp, grind =]
theorem vecMul_apply {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecMul u v i = u i * v i := rfl

/-- Coordinatewise AMSGrad/Adam preconditioning $u / \sqrt{\hat{v} + \epsilon}$ on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def adamPrecond {d : ℕ} (u vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u i / Real.sqrt (vHat i + ε)

/-- Definitional unfolding of `adamPrecond`. -/
theorem adamPrecond_def {d : ℕ} (u vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    adamPrecond u vHat ε = WithLp.toLp 2 fun i ↦ u i / Real.sqrt (vHat i + ε) := rfl

@[simp, grind =]
theorem adamPrecond_apply {d : ℕ} (u vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) (i : Fin d) :
    adamPrecond u vHat ε i = u i / Real.sqrt (vHat i + ε) := rfl

@[simp]
theorem adamPrecond_zero_left {d : ℕ} (vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    adamPrecond 0 vHat ε = 0 := by
  ext i; simp

/-- Joint Borel measurability of `adamPrecond`. -/
theorem measurable_adamPrecond {d : ℕ} {ε : ℝ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      adamPrecond p.1 p.2 ε) := by
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_fst)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.2 i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)
  exact h1.div (Real.continuous_sqrt.measurable.comp (h2.add measurable_const))

/-- Squared norm bound $\|u / \sqrt{\hat{v} + \epsilon}\|^2 \le \|u\|^2 / \epsilon$ when
$\hat{v}_i \ge 0$ and $\epsilon > 0$. -/
theorem norm_adamPrecond_sq_le {d : ℕ} {u vHat : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hv : ∀ i, 0 ≤ vHat i) (hε : 0 < ε) :
    ‖adamPrecond u vHat ε‖ ^ 2 ≤ ‖u‖ ^ 2 / ε := by
  rw [le_div_iff₀ hε, PiLp.norm_sq_eq_of_L2, Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hden_pos : 0 < vHat i + ε := by linarith [hv i]
  simp only [adamPrecond_apply, Real.norm_eq_abs, sq_abs]
  rw [div_pow, Real.sq_sqrt hden_pos.le, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  nlinarith [sq_nonneg (u i), hv i]

/-- Norm bound $\|u / \sqrt{\hat{v} + \epsilon}\| \le \|u\| / \sqrt{\epsilon}$ when
$\hat{v}_i \ge 0$ and $\epsilon > 0$. -/
theorem norm_adamPrecond_le {d : ℕ} {u vHat : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hv : ∀ i, 0 ≤ vHat i) (hε : 0 < ε) :
    ‖adamPrecond u vHat ε‖ ≤ ‖u‖ / Real.sqrt ε := by
  have hsq := Real.sqrt_le_sqrt (norm_adamPrecond_sq_le (u := u) hv hε)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at hsq

/-- The $\ell^1$ norm $\|u\|_1 = \sum_{i=1}^d |u_i|$ via canonical `PiLp 1`. -/
noncomputable def l1Norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp 1 (WithLp.ofLp u)‖

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    l1Norm u = ‖WithLp.toLp 1 (WithLp.ofLp u)‖ := rfl

/-- Coordinate-sum representation $\|u\|_1 = \sum_{i=1}^d |u_i|$. -/
theorem l1Norm_eq_sum_abs {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    l1Norm u = ∑ i : Fin d, |u i| := by
  rw [l1Norm_def, PiLp.norm_eq_of_nat 1 (by norm_num)]
  simp only [pow_one, Real.norm_eq_abs, Nat.cast_one, div_one, Real.rpow_one]

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : 0 ≤ l1Norm u :=
  norm_nonneg _

/-- Continuity of `l1Norm`. -/
theorem continuous_l1Norm {d : ℕ} : Continuous (l1Norm (d := d)) := by
  have heq : (l1Norm (d := d)) = fun u ↦ ∑ i : Fin d, |u i| := funext l1Norm_eq_sum_abs
  rw [heq]
  fun_prop

/-- Euclidean norm is bounded by the $\ell^1$ norm: $\|u\| \le \|u\|_1$. -/
theorem norm_le_l1Norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : ‖u‖ ≤ l1Norm u := by
  have hnonneg : 0 ≤ l1Norm u := l1Norm_nonneg u
  rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_sq hnonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2, l1Norm_eq_sum_abs]
  simp_rw [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u i)

/-- Coordinatewise bound $|u_i| \le \|u\|$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_apply_le_norm {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |u i| ≤ ‖u‖ := by
  have hsq : (u i) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hterm : (u i) ^ 2 = ‖u i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg u)] using Real.sqrt_le_sqrt hsq

/-- Hadamard product norm inequality
$\|d_{\mathrm{vec}} \otimes w\| \le \|w\| \|d_{\mathrm{vec}}\|_1$. -/
theorem norm_vecMul_le_norm_mul_l1Norm {d : ℕ} (dVec w : EuclideanSpace ℝ (Fin d)) :
    ‖vecMul dVec w‖ ≤ ‖w‖ * l1Norm dVec := by
  calc ‖vecMul dVec w‖ ≤ l1Norm (vecMul dVec w) := norm_le_l1Norm _
    _ = ∑ i : Fin d, |dVec i| * |w i| := by
        rw [l1Norm_eq_sum_abs]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecMul_apply, abs_mul]
    _ ≤ ∑ i : Fin d, |dVec i| * ‖w‖ :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (abs_apply_le_norm w i) (abs_nonneg _)
    _ = ‖w‖ * l1Norm dVec := by
        rw [← Finset.sum_mul, mul_comm, l1Norm_eq_sum_abs]

/-! ### Analytical assumptions and constants -/

/-- Deterministic Borel-measurable $q$-contractive gradient compressor
$\mathcal{C} : \mathbb{R}^d \to \mathbb{R}^d$ with $0 \le q < 1$ and
$\|\mathcal{C}(x) - x\| \le q \|x\|$ for all $x \in \mathbb{R}^d$. -/
def IsContractiveGradCompressor {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (q : ℝ) : Prop :=
  Measurable C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖C x - x‖ ≤ q * ‖x‖

/-- Definitional unfolding of `IsContractiveGradCompressor`. -/
theorem isContractiveGradCompressor_def {d : ℕ}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (q : ℝ) :
    IsContractiveGradCompressor C q =
      (Measurable C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖C x - x‖ ≤ q * ‖x‖) := rfl

@[simp, grind =]
theorem isContractiveGradCompressor_iff {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : ℝ} :
    IsContractiveGradCompressor C q ↔
      Measurable C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ x, ‖C x - x‖ ≤ q * ‖x‖ := Iff.rfl

/-- Every $q$-contractive gradient compressor is a deterministic $(1 - q^2)$-contractive
compressor in the sense of `Optimization.IsDetContractiveCompressor`. -/
theorem IsContractiveGradCompressor.isDetContractiveCompressor {d : ℕ}
    {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {q : ℝ}
    (hC : IsContractiveGradCompressor C q) :
    Optimization.IsDetContractiveCompressor C (1 - q ^ 2) := by
  intro u
  have hle := pow_le_pow_left₀ (norm_nonneg _) (hC.2.2.2 u) 2
  linarith [hle]

/-- Unbiased and pointwise $\omega$-bounded stochastic error compressor
$\mathcal{Q} : \Xi_q \to \mathbb{R}^d \to \mathbb{R}^d$ with $\omega \ge 0$,
$\mathbb{E}[\mathcal{Q}(x)] = x$, and $\|\mathcal{Q}(x) - x\| \le \omega \|x\|$. -/
def IsUnbiasedErrorCompressor {d : ℕ} {Ξ_q : Type*} [MeasurableSpace Ξ_q]
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_q : Measure Ξ_q) (ω : ℝ) : Prop :=
  0 ≤ ω ∧ StronglyMeasurable (Function.uncurry Q) ∧
    (∀ x, ∫ ξ, Q ξ x ∂μ_q = x) ∧ ∀ ξ x, ‖Q ξ x - x‖ ≤ ω * ‖x‖

/-- Definitional unfolding of `IsUnbiasedErrorCompressor`. -/
theorem isUnbiasedErrorCompressor_def {d : ℕ} {Ξ_q : Type*} [MeasurableSpace Ξ_q]
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_q : Measure Ξ_q) (ω : ℝ) :
    IsUnbiasedErrorCompressor Q μ_q ω =
      (0 ≤ ω ∧ StronglyMeasurable (Function.uncurry Q) ∧
        (∀ x, ∫ ξ, Q ξ x ∂μ_q = x) ∧ ∀ ξ x, ‖Q ξ x - x‖ ≤ ω * ‖x‖) := rfl

@[simp, grind =]
theorem isUnbiasedErrorCompressor_iff {d : ℕ} {Ξ_q : Type*} [MeasurableSpace Ξ_q]
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_q : Measure Ξ_q} {ω : ℝ} :
    IsUnbiasedErrorCompressor Q μ_q ω ↔
      0 ≤ ω ∧ StronglyMeasurable (Function.uncurry Q) ∧
        (∀ x, ∫ ξ, Q ξ x ∂μ_q = x) ∧ ∀ ξ x, ‖Q ξ x - x‖ ≤ ω * ‖x‖ := Iff.rfl

/-- Every unbiased $\omega$-bounded error compressor on a probability space is an unbiased
$\omega^2$-compressor in `Optimization.IsUnbiasedCompressor`. -/
theorem IsUnbiasedErrorCompressor.isUnbiasedCompressor {d : ℕ} {Ξ_q : Type*}
    [MeasurableSpace Ξ_q] {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_q : Measure Ξ_q} {ω : ℝ} [IsProbabilityMeasure μ_q]
    (hQ : IsUnbiasedErrorCompressor Q μ_q ω) :
    Optimization.IsUnbiasedCompressor Q μ_q (ω ^ 2) := by
  refine ⟨fun u ↦ ?_, hQ.2.2.1, fun u ↦ ?_⟩
  · have hsm : StronglyMeasurable (fun ξ ↦ Q ξ u) :=
      hQ.2.1.comp_measurable (measurable_id.prodMk measurable_const)
    refine MemLp.of_bound hsm.aestronglyMeasurable ((1 + ω) * ‖u‖) (ae_of_all _ fun ξ ↦ ?_)
    have htri : ‖Q ξ u‖ ≤ ‖u‖ + ‖Q ξ u - u‖ := norm_le_insert' (Q ξ u) u
    linarith [hQ.2.2.2 ξ u]
  · calc ∫ ξ, ‖Q ξ u - u‖ ^ 2 ∂μ_q
      _ ≤ ∫ _ξ, (ω * ‖u‖) ^ 2 ∂μ_q := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            (integrable_const _) (ae_of_all _ fun ξ ↦ ?_)
          exact pow_le_pow_left₀ (norm_nonneg _) (hQ.2.2.2 ξ u) 2
      _ = ω ^ 2 * ‖u‖ ^ 2 := by simp [mul_pow]

/-- Pointwise bound $\|\mathcal{Q}(\xi, x)\| \le (1 + \omega) \|x\|$. -/
theorem IsUnbiasedErrorCompressor.norm_apply_le {d : ℕ} {Ξ_q : Type*} [MeasurableSpace Ξ_q]
    {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ_q : Measure Ξ_q} {ω : ℝ} (hQ : IsUnbiasedErrorCompressor Q μ_q ω)
    (ξ : Ξ_q) (x : EuclideanSpace ℝ (Fin d)) :
    ‖Q ξ x‖ ≤ (1 + ω) * ‖x‖ := by
  have htri : ‖Q ξ x‖ ≤ ‖x‖ + ‖Q ξ x - x‖ := norm_le_insert' (Q ξ x) x
  linarith [hQ.2.2.2 ξ x]

/-- Differentiable objective $f : \mathbb{R}^d \to \mathbb{R}$ bounded below by $f^*$ with
$L$-Lipschitz gradient ($L > 0$). -/
def IsSmoothLowerBounded {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧ (∀ θ, fStar ≤ f θ) ∧
    ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ L * ‖θ - θ'‖

/-- Definitional unfolding of `IsSmoothLowerBounded`. -/
theorem isSmoothLowerBounded_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar L : ℝ) :
    IsSmoothLowerBounded f fStar L =
      (0 < L ∧ Differentiable ℝ f ∧ (∀ θ, fStar ≤ f θ) ∧
        ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ L * ‖θ - θ'‖) := rfl

@[simp, grind =]
theorem isSmoothLowerBounded_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L : ℝ} :
    IsSmoothLowerBounded f fStar L ↔
      0 < L ∧ Differentiable ℝ f ∧ (∀ θ, fStar ≤ f θ) ∧
        ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ L * ‖θ - θ'‖ := Iff.rfl

/-- Bridge from `IsSmoothLowerBounded` to `TauCeti.HasLipschitzGrad`. -/
theorem IsSmoothLowerBounded.hasLipschitzGrad {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L : ℝ} (hf : IsSmoothLowerBounded f fStar L) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hf.1.le, fun x ↦ (hf.2.1 x).hasGradientAt.hasFDerivAt, hf.2.2.2⟩

/-- Global Polyak–Łojasiewicz inequality $\|\nabla f(\theta)\|^2 \ge 2 \mu (f(\theta) - f^*)$
with $\mu > 0$. -/
def IsPLCondition {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar μ : ℝ) : Prop :=
  0 < μ ∧ ∀ θ, 2 * μ * (f θ - fStar) ≤ ‖gradient f θ‖ ^ 2

/-- Definitional unfolding of `IsPLCondition`. -/
theorem isPLCondition_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (fStar μ : ℝ) :
    IsPLCondition f fStar μ =
      (0 < μ ∧ ∀ θ, 2 * μ * (f θ - fStar) ≤ ‖gradient f θ‖ ^ 2) := rfl

@[simp, grind =]
theorem isPLCondition_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar μ : ℝ} :
    IsPLCondition f fStar μ ↔
      0 < μ ∧ ∀ θ, 2 * μ * (f θ - fStar) ≤ ‖gradient f θ‖ ^ 2 := Iff.rfl

/-- Equivalence between `TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)` and lower boundedness
by $f^*$ together with `IsPLCondition f fStar μ`. -/
theorem isPolyakLojasiewicz_iff_lowerBounded_and_isPLCondition {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar μ : ℝ} :
    TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f) ↔
      (∀ θ, fStar ≤ f θ) ∧ IsPLCondition f fStar μ := by
  simp only [TauCeti.isPolyakLojasiewicz_iff, isPLCondition_iff]
  exact ⟨fun ⟨hμ, h⟩ ↦ ⟨fun θ ↦ (h θ).1, hμ, fun θ ↦ (h θ).2⟩,
    fun ⟨hlb, hμ, hpl⟩ ↦ ⟨hμ, fun θ ↦ ⟨hlb θ, hpl θ⟩⟩⟩

/-- Projection from `TauCeti.IsPolyakLojasiewicz` to `IsPLCondition`. -/
theorem IsPLCondition.of_isPolyakLojasiewicz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar μ : ℝ} (h : TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f)) :
    IsPLCondition f fStar μ :=
  (isPolyakLojasiewicz_iff_lowerBounded_and_isPLCondition.mp h).2

/-- Upgrading `IsPLCondition` with global lower boundedness yields `TauCeti.IsPolyakLojasiewicz`. -/
theorem IsPLCondition.isPolyakLojasiewicz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar μ : ℝ}
    (hpl : IsPLCondition f fStar μ) (hlb : ∀ θ, fStar ≤ f θ) :
    TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f) :=
  isPolyakLojasiewicz_iff_lowerBounded_and_isPLCondition.mpr ⟨hlb, hpl⟩

/-- Combining `IsSmoothLowerBounded` and `IsPLCondition` yields `TauCeti.IsPolyakLojasiewicz`. -/
theorem IsSmoothLowerBounded.isPolyakLojasiewicz {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {fStar L μ : ℝ} (hf : IsSmoothLowerBounded f fStar L) (hpl : IsPLCondition f fStar μ) :
    TauCeti.IsPolyakLojasiewicz μ fStar f (gradient f) :=
  hpl.isPolyakLojasiewicz hf.2.2.1

/-- Combined compression contraction constant $q_\omega = (1 + \omega) q$. -/
def qOmega (q ω : ℝ) : ℝ := (1 + ω) * q

/-- Definitional unfolding of `qOmega`. -/
theorem qOmega_def (q ω : ℝ) : qOmega q ω = (1 + ω) * q := rfl

@[simp, grind =]
theorem qOmega_apply (q ω : ℝ) : qOmega q ω = (1 + ω) * q := rfl

/-- Constant $C_0 = \sqrt{\frac{4(1 + q_\omega^2)^3}{(1 - q_\omega^2)^2} G^2 + \epsilon}$. -/
noncomputable def constC0 (q ω G ε : ℝ) : ℝ :=
  Real.sqrt (4 * (1 + qOmega q ω ^ 2) ^ 3 / (1 - qOmega q ω ^ 2) ^ 2 * G ^ 2 + ε)

/-- Definitional unfolding of `constC0`. -/
theorem constC0_def (q ω G ε : ℝ) :
    constC0 q ω G ε =
      Real.sqrt (4 * (1 + qOmega q ω ^ 2) ^ 3 / (1 - qOmega q ω ^ 2) ^ 2 * G ^ 2 + ε) := rfl

/-- Constant $C_2 = \omega q \left(1 + \frac{2 q_\omega}{1 - q_\omega^2}\right)$. -/
noncomputable def constC2 (q ω : ℝ) : ℝ :=
  ω * q * (1 + 2 * qOmega q ω / (1 - qOmega q ω ^ 2))

/-- Definitional unfolding of `constC2`. -/
theorem constC2_def (q ω : ℝ) :
    constC2 q ω = ω * q * (1 + 2 * qOmega q ω / (1 - qOmega q ω ^ 2)) := rfl

/-- Constant $C_1 = \frac{\beta_1}{1 - \beta_1}(1 + C_2) + \frac{2 q_\omega}{1 - q_\omega^2}$. -/
noncomputable def constC1 (β₁ q ω : ℝ) : ℝ :=
  β₁ / (1 - β₁) * (1 + constC2 q ω) + 2 * qOmega q ω / (1 - qOmega q ω ^ 2)

/-- Definitional unfolding of `constC1`. -/
theorem constC1_def (β₁ q ω : ℝ) :
    constC1 β₁ q ω =
      β₁ / (1 - β₁) * (1 + constC2 q ω) + 2 * qOmega q ω / (1 - qOmega q ω ^ 2) := rfl

/-- Lower bound $\sqrt{\epsilon} \le C_0$. -/
theorem sqrt_eps_le_constC0 {q ω G ε : ℝ} :
    Real.sqrt ε ≤ constC0 q ω G ε := by
  rw [constC0_def]
  refine Real.sqrt_le_sqrt ?_
  have hterm : 0 ≤ 4 * (1 + qOmega q ω ^ 2) ^ 3 / (1 - qOmega q ω ^ 2) ^ 2 * G ^ 2 := by
    positivity
  linarith

/-- Strict positivity $C_0 > 0$ when $\epsilon > 0$. -/
theorem constC0_pos {q ω G ε : ℝ} (hε : 0 < ε) : 0 < constC0 q ω G ε :=
  (Real.sqrt_pos.mpr hε).trans_le sqrt_eps_le_constC0

/-- Nonnegativity of $q_\omega$ for $q, \omega \ge 0$. -/
theorem qOmega_nonneg {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) : 0 ≤ qOmega q ω := by
  rw [qOmega_def]; positivity

/-- Strict positivity $1 - q_\omega^2 > 0$ for $0 \le q_\omega < 1$. -/
theorem one_sub_qOmega_sq_pos {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (hqω : qOmega q ω < 1) :
    0 < 1 - qOmega q ω ^ 2 := by
  have h0 := qOmega_nonneg hq hω
  nlinarith

/-- Nonnegativity of $C_2$ for $q, \omega \ge 0$ and $q_\omega < 1$. -/
theorem constC2_nonneg {q ω : ℝ} (hq : 0 ≤ q) (hω : 0 ≤ ω) (hqω : qOmega q ω < 1) :
    0 ≤ constC2 q ω := by
  rw [constC2_def]
  have h0 := qOmega_nonneg hq hω
  have hden := one_sub_qOmega_sq_pos hq hω hqω
  positivity

/-- Nonnegativity of $C_1$ for $\beta_1 \in (0, 1)$, $q, \omega \ge 0$, and $q_\omega < 1$. -/
theorem constC1_nonneg {β₁ q ω : ℝ} (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1)
    (hq : 0 ≤ q) (hω : 0 ≤ ω) (hqω : qOmega q ω < 1) :
    0 ≤ constC1 β₁ q ω := by
  rw [constC1_def]
  have h0 := qOmega_nonneg hq hω
  have hden := one_sub_qOmega_sq_pos hq hω hqω
  have hC2 := constC2_nonneg hq hω hqω
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  positivity

end Papers.arxiv_2405_15593
