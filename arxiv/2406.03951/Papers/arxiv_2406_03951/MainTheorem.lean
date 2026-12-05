module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lee, C. A. Morales, "L-shadowing lemma
   for the Cauchy equation", arXiv:2406.03951v1, https://arxiv.org/abs/2406.03951. Original paper
   Copyright © 2024 K. Lee, C. A. Morales, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03951.PreliminaryLemmas
public import PaperLib.Analysis.Spectral.HolomorphicCalculus
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.Analysis.Normed.Operator.Exponential
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic

/-!
# Proof of the Main Theorem (Section 3)

This module formalizes Section 3 (`\label{sec3}`, Proof of the theorem) of K. Lee and
C. A. Morales, *L-shadowing lemma for the Cauchy equation* (`arXiv:2406.03951v1`), together with
the bounded-operator spectral theorem and literal-typo counterexample for Example 1
(`main.tex:173`):

* **Bounded-generator complex semigroups & Example 1, Part 2 (`main.tex:173-174`)**:
  `ofBounded_restrictScalars_apply`, `ofBounded_restrictScalars_isComplexLinear`,
  `ofBounded_restrictScalars_complexLinearOperator`, `exp_complex_eq_holoCalc_exp`,
  `spectrum_exp_complex`, `isUniformlyExponentiallyStable_ofBounded_of_spectrum_re_neg`,
  `cauchyHasLShadowing_ofBounded_of_spectrum_re_neg`, and
  `cauchyHasShadowing_ofBounded_of_spectrum_re_neg`.
* **Rotation semiflow $T(t)x = e^{i\theta t}x$ (`\eqref{futil}`, `main.tex:708-714`) & Example 1
  erratum disproof**:
  `rotationSemiflow`, `isSemiflow_rotationSemiflow`, `not_hasLShadowing_rotationSemiflow`,
  `not_hasShadowing_rotationSemiflow`, and `example1_imag_neg_counterexample` (disproving the
  literal $\mathrm{Im}(z) < 0$ misprint in Example 1 on `main.tex:173` via $A = -i I$ on
  $\mathbb{C}$).
* **Main Theorem (`\label{thA}`, `main.tex:208-212`, `main.tex:621-721`) and Remark 1
  (`\label{walker}`, `main.tex:220-228`)**:
  - Forward direction (`main.tex:629-691`): `hasStrongLShadowing_of_hasExponentialDichotomy`,
    `hasStrongShadowing_of_hasExponentialDichotomy`, `cauchyHasLShadowing_of_isHyperbolicSemigroup`,
    and `cauchyHasShadowing_of_isHyperbolicSemigroup`.
  - Finite-dimensional uniform continuity / bounded generator (`main.tex:693-698`):
    `exists_eq_ofBounded_of_finiteDimensional`.
  - Converse direction (`main.tex:700-721`): `isHyperbolicSemigroup_of_cauchyHasLShadowing` and
    `isHyperbolicSemigroup_of_cauchyHasShadowing` via the Fitting decomposition (`X = M ⊕ N`) and
    Lemma 3 (`lemma_lanza`).
  - Combined equivalences: `theorem_thA` and `remark_walker`.

All proofs run under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Metric NormedSpace Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2406_03951

/-! ### Section 3.1: Bounded-generator complex semigroups and Example 1, Part 2 -/

private theorem restrictScalars_pow_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (A : X →L[ℂ] X) (n : ℕ) (x : X) :
    ((A.restrictScalars ℝ) ^ n) x = (A ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      ContinuousLinearMap.coe_restrictScalars', ih]

private theorem smul_restrictScalars_pow_apply {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (A : X →L[ℂ] X) (t : ℝ) (n : ℕ) (x : X) :
    ((t • A.restrictScalars ℝ) ^ n) x = (((t : ℂ) • A) ^ n) x := by
  rw [smul_pow, smul_pow, smul_apply, smul_apply,
    restrictScalars_pow_apply, ← Complex.coe_smul, Complex.ofReal_pow]

/-- The real and complex operator exponentials of `t • A` agree pointwise on a complex Banach
space `X`. -/
theorem exp_real_restrictScalars_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) (t : ℝ) (x : X) :
    NormedSpace.exp (t • A.restrictScalars ℝ) x = NormedSpace.exp ((t : ℂ) • A) x := by
  have hR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A.restrictScalars ℝ)).mapL
    (ContinuousLinearMap.apply ℝ X x)
  have hC := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • A)).mapL
    (ContinuousLinearMap.apply ℂ X x)
  have hterm : (fun n : ℕ ↦ (ContinuousLinearMap.apply ℝ X x)
      ((n.factorial : ℝ)⁻¹ • (t • A.restrictScalars ℝ) ^ n)) =
      (fun n : ℕ ↦ (ContinuousLinearMap.apply ℂ X x)
      ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • A) ^ n)) := by
    ext n
    change (n.factorial : ℝ)⁻¹ • ((t • A.restrictScalars ℝ) ^ n) x =
      (n.factorial : ℂ)⁻¹ • (((t : ℂ) • A) ^ n) x
    rw [smul_restrictScalars_pow_apply]
    have hcast : ((n.factorial : ℂ)⁻¹ : ℂ) = (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast]
    exact (Complex.coe_smul ((n.factorial : ℝ)⁻¹) ((((t : ℂ) • A) ^ n) x)).symm
  rw [hterm] at hR
  exact hR.unique hC

/-- Pointwise evaluation of `StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)` as the
complex operator exponential `exp ((t : ℂ) • A)`. -/
theorem ofBounded_restrictScalars_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) (t : ℝ≥0) (x : X) :
    StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t x =
      NormedSpace.exp ((t : ℂ) • A) x := by
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply, exp_real_restrictScalars_apply]

/-- For a bounded complex-linear operator `A : X →L[ℂ] X`, the uniformly continuous semigroup
`ofBounded (A.restrictScalars ℝ)` is complex-linear. -/
theorem ofBounded_restrictScalars_isComplexLinear {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) :
    (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)).IsComplexLinear := by
  rw [StronglyContinuousSemigroup.isComplexLinear_iff]
  intro t z x
  rw [ofBounded_restrictScalars_apply, ofBounded_restrictScalars_apply, map_smul]

/-- The bundled complex-linear operator of `ofBounded (A.restrictScalars ℝ)` at time `t : ℝ≥0` is
`NormedSpace.exp ((t : ℂ) • A)`. -/
@[simp, grind =]
theorem ofBounded_restrictScalars_complexLinearOperator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (A : X →L[ℂ] X) (t : ℝ≥0) :
    (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)).complexLinearOperator
      (ofBounded_restrictScalars_isComplexLinear A) t = NormedSpace.exp ((t : ℂ) • A) := by
  ext x
  rw [StronglyContinuousSemigroup.complexLinearOperator_apply, ofBounded_restrictScalars_apply]

/-- The operator exponential `NormedSpace.exp A` of a bounded complex-linear operator `A` coincides
with the Riesz–Dunford holomorphic functional calculus `A.holoCalc Set.univ Complex.exp`. -/
theorem exp_complex_eq_holoCalc_exp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) :
    NormedSpace.exp A = A.holoCalc Set.univ Complex.exp := by
  have hspec_ball : spectrum ℂ A ⊆ Metric.ball (0 : ℂ) (‖A‖ + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hle : ‖z‖ ≤ ‖A‖ :=
      (spectrum.norm_le_norm_mul_of_mem hz).trans
        (mul_le_of_le_one_right (norm_nonneg A) ContinuousLinearMap.norm_id_le)
    linarith
  have hholo := A.holoCalc_hasSum_pow (U := Set.univ) (R := ‖A‖ + 1) (φ := Complex.exp)
    (c := fun n : ℕ ↦ (n.factorial : ℂ)⁻¹) isOpen_univ (subset_univ _) hspec_ball
    Complex.differentiable_exp.differentiableOn
    (fun z _ ↦ by
      rw [Complex.exp_eq_exp_ℂ]
      simpa only [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z)
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).unique hholo

/-- **Spectral mapping theorem for the operator exponential on a complex Banach space**:
$\sigma(e^A) = \exp(\sigma(A))$ for every bounded linear operator `A : X →L[ℂ] X`. -/
theorem spectrum_exp_complex {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (A : X →L[ℂ] X) :
    spectrum ℂ (NormedSpace.exp A) = Complex.exp '' spectrum ℂ A := by
  rw [exp_complex_eq_holoCalc_exp,
    A.spectrum_holoCalc isOpen_univ (subset_univ _) Complex.differentiable_exp.differentiableOn]

/-- **Theorem 4.3, p. 118 in Pazy (`main.tex:173-174`)**: if the spectrum of a bounded complex
linear operator `A : X →L[ℂ] X` lies in the open left half-plane $\{z \in \mathbb{C} :
\mathrm{Re}(z) < 0\}$, then the generated semigroup $e^{tA}$ is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_ofBounded_of_spectrum_re_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : X →L[ℂ] X) (hspec : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    (StronglyContinuousSemigroup.ofBounded
      (A.restrictScalars ℝ)).IsUniformlyExponentiallyStable := by
  let S := StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)
  have hS : S.IsComplexLinear := ofBounded_restrictScalars_isComplexLinear A
  rw [S.isUniformlyExponentiallyStable_iff_spectralRadius_lt_one hS]
  have hT1 : S.complexLinearOperator hS 1 = NormedSpace.exp A := by
    rw [ofBounded_restrictScalars_complexLinearOperator, NNReal.coe_one, Complex.ofReal_one,
      one_smul]
  rw [hT1]
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · rw [spectrum.SpectralRadius.of_subsingleton]
    exact zero_lt_one
  · have : Nontrivial (X →L[ℂ] X) := by
      obtain ⟨x, hx⟩ := exists_ne (0 : X)
      exact ⟨⟨1, 0, fun h ↦ hx (by simpa using DFunLike.congr_fun h x)⟩⟩
    exact_mod_cast spectrum.spectralRadius_lt_of_forall_lt (NormedSpace.exp A) (r := 1)
      fun w hw ↦ by
        rw [spectrum_exp_complex] at hw
        obtain ⟨z, hz, rfl⟩ := hw
        have hlt : ‖Complex.exp z‖ < 1 := by
          rw [Complex.norm_exp]
          exact Real.exp_lt_one_iff.mpr (hspec z hz)
        exact_mod_cast hlt

/-- **Example 1, Part 2 (`main.tex:173-174`, corrected from $\mathrm{Im}(z) < 0$ to
$\mathrm{Re}(z) < 0$)**: the semigroup $e^{tA}$ generated by a bounded linear operator
`A : X →L[ℂ] X` whose spectrum lies in $\{z \in \mathbb{C} : \mathrm{Re}(z) < 0\}$ has the
L-shadowing property. -/
theorem cauchyHasLShadowing_ofBounded_of_spectrum_re_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : X →L[ℂ] X) (hspec : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    CauchyHasLShadowing (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) :=
  cauchyHasLShadowing_of_isUniformlyExponentiallyStable
    (isUniformlyExponentiallyStable_ofBounded_of_spectrum_re_neg A hspec)

/-- Shadowing counterpart of **Example 1, Part 2 (`main.tex:173-174`)**: if
$\sigma(A) \subseteq \{z \in \mathbb{C} : \mathrm{Re}(z) < 0\}$, then $e^{tA}$ has the shadowing
property. -/
theorem cauchyHasShadowing_ofBounded_of_spectrum_re_neg
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (A : X →L[ℂ] X) (hspec : ∀ z ∈ spectrum ℂ A, z.re < 0) :
    CauchyHasShadowing (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) :=
  cauchyHasShadowing_of_isUniformlyExponentiallyStable
    (isUniformlyExponentiallyStable_ofBounded_of_spectrum_re_neg A hspec)

/-! ### Section 3.2: Rotation semiflow `\eqref{futil}` and Example 1 `Im(z) < 0` counterexample -/

/-- The rotation semiflow $T(t)x = e^{i\theta t}x$ (`\eqref{futil}`, `main.tex:708-710`), clamped
via `t.toNNReal` for $t < 0$ to match `semigroupSemiflow`. -/
def rotationSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (t : ℝ) (x : X) : X :=
  Complex.exp ((((t.toNNReal : ℝ) * θ : ℝ) : ℂ) * Complex.I) • x

theorem rotationSemiflow_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (t : ℝ) (x : X) :
    rotationSemiflow θ t x =
      Complex.exp ((((t.toNNReal : ℝ) * θ : ℝ) : ℂ) * Complex.I) • x := by
  rfl

theorem rotationSemiflow_of_nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : X) :
    rotationSemiflow θ t x = Complex.exp (((t * θ : ℝ) : ℂ) * Complex.I) • x := by
  rw [rotationSemiflow_def, Real.coe_toNNReal t ht]

@[simp, grind =]
theorem rotationSemiflow_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (x : X) :
    rotationSemiflow θ 0 x = x := by
  rw [rotationSemiflow_of_nonneg θ le_rfl, zero_mul, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_smul]

theorem rotationSemiflow_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : X) :
    rotationSemiflow θ (s + t) x = rotationSemiflow θ s (rotationSemiflow θ t x) := by
  rw [rotationSemiflow_of_nonneg θ (add_nonneg hs ht), rotationSemiflow_of_nonneg θ hs,
    rotationSemiflow_of_nonneg θ ht, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp, grind =]
theorem norm_rotationSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (t : ℝ) (x : X) :
    ‖rotationSemiflow θ t x‖ = ‖x‖ := by
  rw [rotationSemiflow_def, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem rotationSemiflow_map_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (t : ℝ) (x y : X) :
    rotationSemiflow θ t (x + y) = rotationSemiflow θ t x + rotationSemiflow θ t y := by
  rw [rotationSemiflow_def, rotationSemiflow_def, rotationSemiflow_def, smul_add]

theorem rotationSemiflow_map_smul_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) (t : ℝ) (c : ℝ) (x : X) :
    rotationSemiflow θ t (c • x) = c • rotationSemiflow θ t x := by
  rw [rotationSemiflow_def, rotationSemiflow_def, smul_comm]

/-- The rotation family `rotationSemiflow θ` is a semiflow on `X` (`main.tex:709-713`). -/
theorem isSemiflow_rotationSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (θ : ℝ) : IsSemiflow (rotationSemiflow θ (X := X)) := by
  rw [isSemiflow_iff]
  refine ⟨fun t _ ↦ ?_, rotationSemiflow_zero θ,
    fun s t hs ht x ↦ rotationSemiflow_add θ hs ht x⟩
  have hfun : rotationSemiflow θ (X := X) t =
      fun x : X ↦ Complex.exp ((((t.toNNReal : ℝ) * θ : ℝ) : ℂ) * Complex.I) • x := by
    ext x
    rw [rotationSemiflow_def]
  rw [hfun]
  exact continuous_const.smul continuous_id

/-- Core harmonic-rotation pseudo-orbit construction showing that if a continuous real-linear map
`Q : V →L[ℝ] X` intertwines an additive semiflow `T` on `V` with `rotationSemiflow θ` on `X`, and
there is a step family `v : ℝ → ℝ → ℕ → V` with `‖v c R i‖ = c * ((i : ℝ) + 1)⁻¹ * ‖w‖` and
`Q (v c R i) = (c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) (Q w)` for some
`w : V` with `Q w ≠ 0`, then `T` admits a `(δ, R)`-pseudo-orbit with jump sizes tending to `0` that
cannot be shadowed within `ε = 1` along any reparametrization (`main.tex:713-720`). -/
private theorem exists_unshadowable_pseudoOrbit_of_intertwining_rotation
    {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : ℝ → V → V) (hT0 : ∀ y : V, T 0 y = y)
    (θ : ℝ) (Q : V →L[ℝ] X) (w : V) (hQw : Q w ≠ 0)
    (hQ_intertwine : ∀ (t : ℝ) (y : V), Q (T t y) = rotationSemiflow θ t (Q y))
    (v : ℝ → ℝ → ℕ → V)
    (hv_norm : ∀ (c R : ℝ), 0 ≤ c → ∀ i : ℕ, ‖v c R i‖ = c * ((i : ℝ) + 1)⁻¹ * ‖w‖)
    (hQv : ∀ (c R : ℝ) (i : ℕ),
      Q (v c R i) = (c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) (Q w))
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ (x : ℕ → V) (t : ℕ → ℝ),
      IsPseudoOrbit T δ R x t ∧
      Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) ∧
      ∀ (y : V) (h : ℝ → ℝ),
        ¬ (∀ τ : ℝ, 0 ≤ τ → dist (T (h τ) y) (pseudoTrajectory T x t τ) < 1) := by
  let c : ℝ := δ / (2 * (‖w‖ + 1))
  have hc_pos : 0 < c := div_pos hδ (by positivity)
  let x : ℕ → V := fun n ↦ Nat.rec 0 (fun i xi ↦ T R xi + v c R i) n
  let t : ℕ → ℝ := fun _ ↦ R
  have hx_zero : x 0 = 0 := rfl
  have hx_succ : ∀ i : ℕ, x (i + 1) = T R (x i) + v c R i := fun _ ↦ rfl
  have hjump : ∀ i : ℕ, dist (T (t i) (x i)) (x (i + 1)) = c * ((i : ℝ) + 1)⁻¹ * ‖w‖ := by
    intro i
    change dist (T R (x i)) (x (i + 1)) = _
    rw [hx_succ i, dist_eq_norm, sub_add_cancel_left, norm_neg, hv_norm c R hc_pos.le i]
  have hcw_lt : c * ‖w‖ < δ := by
    have hw_lt : ‖w‖ < 2 * (‖w‖ + 1) := by linarith [norm_nonneg w]
    calc c * ‖w‖
        = δ * (‖w‖ / (2 * (‖w‖ + 1))) := by dsimp only [c]; ring
      _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hw_lt) hδ
      _ = δ := mul_one δ
  have hpo : IsPseudoOrbit T δ R x t := by
    rw [isPseudoOrbit_iff]
    intro i
    refine ⟨le_rfl, ?_⟩
    rw [hjump i, mul_right_comm]
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have hinv_le : ((i : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc c * ‖w‖ * ((i : ℝ) + 1)⁻¹
        ≤ c * ‖w‖ * 1 := mul_le_mul_of_nonneg_left hinv_le (mul_nonneg hc_pos.le (norm_nonneg w))
      _ = c * ‖w‖ := mul_one _
      _ < δ := hcw_lt
  have hlim : Tendsto (fun i : ℕ ↦ dist (T (t i) (x i)) (x (i + 1))) atTop (𝓝 0) := by
    simp_rw [hjump, mul_right_comm c _ ‖w‖]
    have h0 : (0 : ℝ) = (c * ‖w‖) * 0 := (mul_zero _).symm
    rw [h0]
    exact (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul (c * ‖w‖)
  have hQx : ∀ n : ℕ,
      Q (x n) = (c * harmonicPartialSum n) • rotationSemiflow θ ((n : ℝ) * R) (Q w) := by
    intro n
    induction n with
    | zero =>
      rw [hx_zero, map_zero, harmonicPartialSum_zero, mul_zero, zero_smul]
    | succ n ih =>
      rw [hx_succ n, map_add, hQ_intertwine R (x n), ih, hQv c R n,
        rotationSemiflow_map_smul_real]
      have hn_nn : 0 ≤ (n : ℝ) * R := mul_nonneg (Nat.cast_nonneg n) hR.le
      rw [← rotationSemiflow_add θ hR.le hn_nn (Q w)]
      have htime : R + (n : ℝ) * R = ((n + 1 : ℕ) : ℝ) * R := by
        push_cast
        ring
      rw [htime, ← add_smul, harmonicPartialSum_succ, mul_add]
  refine ⟨x, t, hpo, hlim, fun y h hbound ↦ ?_⟩
  have hQw_pos : 0 < ‖Q w‖ := norm_pos_iff.mpr hQw
  have hcw_pos : 0 < c * ‖Q w‖ := mul_pos hc_pos hQw_pos
  obtain ⟨n, hn⟩ := exists_harmonicPartialSum_gt ((‖Q y‖ + ‖Q‖ + 1) / (c * ‖Q w‖))
  have hτ_nn : 0 ≤ accumTime t n := accumTime_nonneg hR.le (fun _ ↦ le_rfl) n
  have hbn := hbound (accumTime t n) hτ_nn
  rw [pseudoTrajectory_accumTime hT0 x hR (fun _ ↦ le_rfl) n, dist_eq_norm] at hbn
  have hQ_diff : ‖Q (T (h (accumTime t n)) y) - Q (x n)‖ ≤ ‖Q‖ := by
    rw [← map_sub]
    calc ‖Q (T (h (accumTime t n)) y - x n)‖
        ≤ ‖Q‖ * ‖T (h (accumTime t n)) y - x n‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * 1 := mul_le_mul_of_nonneg_left hbn.le (norm_nonneg Q)
      _ = ‖Q‖ := mul_one ‖Q‖
  have hQ_Ty : ‖Q (T (h (accumTime t n)) y)‖ = ‖Q y‖ := by
    rw [hQ_intertwine, norm_rotationSemiflow]
  have hQ_xn : ‖Q (x n)‖ = c * ‖Q w‖ * harmonicPartialSum n := by
    rw [hQx n, norm_smul, norm_rotationSemiflow, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc_pos.le (harmonicPartialSum_nonneg n))]
    ring
  have htri : ‖Q (x n)‖ - ‖Q (T (h (accumTime t n)) y)‖ ≤
      ‖Q (T (h (accumTime t n)) y) - Q (x n)‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le (Q (x n)) (Q (T (h (accumTime t n)) y))
  have hgt : ‖Q y‖ + ‖Q‖ + 1 < c * ‖Q w‖ * harmonicPartialSum n := by
    have hmul := (div_lt_iff₀ hcw_pos).mp hn
    linarith [mul_comm (harmonicPartialSum n) (c * ‖Q w‖)]
  linarith

/-- **Section 3 (`\eqref{futil}`, `main.tex:709-714`)**: for any $\theta \in \mathbb{R}$, the
rotation semiflow $T(t)x = e^{i\theta t}x$ on a nontrivial complex normed space `X` does not have
the L-shadowing property. -/
theorem not_hasLShadowing_rotationSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (θ : ℝ) : ¬ HasLShadowing (rotationSemiflow θ (X := X)) := by
  rw [hasLShadowing_iff]
  intro hL
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  obtain ⟨δ, hδ, R, hR, htr⟩ := hL 1 zero_lt_one
  obtain ⟨x, t, hpo, hlim, hno⟩ :=
    exists_unshadowable_pseudoOrbit_of_intertwining_rotation
      (rotationSemiflow θ (X := X)) (rotationSemiflow_zero θ) θ
      (ContinuousLinearMap.id ℝ X) w hw (fun _ _ ↦ rfl)
      (fun c R i ↦ (c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) w)
      (fun c R hc i ↦ by
        rw [norm_smul, norm_rotationSemiflow, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc (by positivity))])
      (fun _ _ _ ↦ rfl) hδ hR
  obtain ⟨y, h, -, hbound, -⟩ := htr x t hpo hlim
  exact hno y h hbound

/-- For any $\theta \in \mathbb{R}$, the rotation semiflow $T(t)x = e^{i\theta t}x$ on a
nontrivial complex normed space `X` also fails to have the shadowing property (`main.tex:713-714`,
Remark 1). -/
theorem not_hasShadowing_rotationSemiflow {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [Nontrivial X] (θ : ℝ) : ¬ HasShadowing (rotationSemiflow θ (X := X)) := by
  rw [hasShadowing_iff]
  intro hS
  obtain ⟨w, hw⟩ := exists_ne (0 : X)
  obtain ⟨δ, hδ, R, hR, htr⟩ := hS 1 zero_lt_one
  obtain ⟨x, t, hpo, -, hno⟩ :=
    exists_unshadowable_pseudoOrbit_of_intertwining_rotation
      (rotationSemiflow θ (X := X)) (rotationSemiflow_zero θ) θ
      (ContinuousLinearMap.id ℝ X) w hw (fun _ _ ↦ rfl)
      (fun c R i ↦ (c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) w)
      (fun c R hc i ↦ by
        rw [norm_smul, norm_rotationSemiflow, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc (by positivity))])
      (fun _ _ _ ↦ rfl) hδ hR
  obtain ⟨y, h, -, hbound⟩ := htr x t hpo
  exact hno y h hbound

/-- **Counterexample to the literal $\mathrm{Im}(z) < 0$ misprint in Example 1 (`main.tex:173`)**:
the bounded linear operator $A = -i I$ on $\mathbb{C}$ satisfies
$\sigma(A) = \{-i\} \subseteq \{z \in \mathbb{C} : \mathrm{Im}(z) < 0\}$, yet its generated
$C_0$-semigroup $e^{tA} = e^{-it}$ does not have the L-shadowing property (nor the shadowing
property). The theorem referenced there (Pazy, Theorem 4.3, p. 118) requires $\mathrm{Re}(z) < 0$,
formalized above in `cauchyHasLShadowing_ofBounded_of_spectrum_re_neg`. -/
theorem example1_imag_neg_counterexample :
    ∃ A : ℂ →L[ℂ] ℂ,
      (∀ z ∈ spectrum ℂ A, z.im < 0) ∧
      ¬ CauchyHasLShadowing (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) ∧
      ¬ CauchyHasShadowing (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) := by
  let A : ℂ →L[ℂ] ℂ := (-Complex.I) • ContinuousLinearMap.id ℂ ℂ
  have hspec : ∀ z ∈ spectrum ℂ A, z.im < 0 := by
    intro z hz
    have hzeq : z = -Complex.I := by
      by_contra hne
      have hsub_ne : z - (-Complex.I) ≠ 0 := sub_ne_zero.mpr hne
      have hunit : IsUnit (algebraMap ℂ (ℂ →L[ℂ] ℂ) z - A) := by
        have hrew : algebraMap ℂ (ℂ →L[ℂ] ℂ) z - A =
            algebraMap ℂ (ℂ →L[ℂ] ℂ) (z - (-Complex.I)) := by
          dsimp only [A]
          rw [map_sub, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
            ContinuousLinearMap.one_def]
        rw [hrew]
        exact (Units.mk0 (z - (-Complex.I)) hsub_ne).isUnit.map (algebraMap ℂ (ℂ →L[ℂ] ℂ))
      exact hz hunit
    subst hzeq
    simp
  have hsf : semigroupSemiflow (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)) =
      rotationSemiflow (-1) := by
    ext t x
    rw [semigroupSemiflow_apply, StronglyContinuousSemigroup.realOperator_def,
      ofBounded_restrictScalars_apply, rotationSemiflow_def]
    have hAx : A x = (-Complex.I) • x := rfl
    have htAx : (((t.toNNReal : ℝ) : ℂ) • A) x =
        ((((t.toNNReal : ℝ) * (-1) : ℝ) : ℂ) * Complex.I) • x := by
      rw [smul_apply, hAx, smul_smul]
      congr 1
      push_cast
      ring
    rw [Complex.exp_eq_exp_ℂ]
    exact ContinuousLinearMap.exp_apply_of_apply_eq_smul (((t.toNNReal : ℝ) : ℂ) • A) htAx
  refine ⟨A, hspec, ?_, ?_⟩
  · rw [cauchyHasLShadowing_iff, hsf]
    exact not_hasLShadowing_rotationSemiflow (-1)
  · rw [cauchyHasShadowing_iff, hsf]
    exact not_hasShadowing_rotationSemiflow (-1)

/-! ### Section 3.3: Forward direction of Theorem `\label{thA}` and Remark 1 -/

/-- Helper extracting the restricted stable/unstable sub-semigroups and their strong L-shadowing and
strong shadowing properties from an exponential dichotomy (`main.tex:631-645`). -/
private theorem hasExponentialDichotomy_restricted_shadowing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hd : S.HasExponentialDichotomy hS) :
    ∃ (P : X →L[ℂ] X)
      (hM_inv : ∀ (t : ℝ) (x : X),
        x ∈ LinearMap.range P.toLinearMap →
        semigroupSemiflow S t x ∈ LinearMap.range P.toLinearMap)
      (hK_inv : ∀ (t : ℝ) (x : X),
        x ∈ LinearMap.ker P.toLinearMap →
        semigroupSemiflow S t x ∈ LinearMap.ker P.toLinearMap),
      IsIdempotentElem P ∧
      (∀ (t : ℝ) (x : X), P (S.realOperator t x) = S.realOperator t (P x)) ∧
      HasStrongLShadowing
        (restrictSubmoduleSemiflow (semigroupSemiflow S)
          (LinearMap.range P.toLinearMap) hM_inv) ∧
      HasStrongShadowing
        (restrictSubmoduleSemiflow (semigroupSemiflow S)
          (LinearMap.range P.toLinearMap) hM_inv) ∧
      HasStrongLShadowing
        (restrictSubmoduleSemiflow (semigroupSemiflow S)
          (LinearMap.ker P.toLinearMap) hK_inv) ∧
      HasStrongShadowing
        (restrictSubmoduleSemiflow (semigroupSemiflow S)
          (LinearMap.ker P.toLinearMap) hK_inv) := by
  obtain ⟨P, hP, N₀, hN₀, α, hα, hcomm, hstab, hunstab⟩ :=
    (S.hasExponentialDichotomy_iff hS).mp hd
  let Q : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - P
  have hPP : ∀ x : X, P (P x) = P x := fun x ↦ by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  have hP_comm_real : ∀ (t : ℝ) (x : X), P (S.realOperator t x) = S.realOperator t (P x) := by
    intro t x
    rw [S.realOperator_def]
    have hc := DFunLike.congr_fun (hcomm t.toNNReal) x
    simp only [mul_apply_eq_comp, S.complexLinearOperator_apply] at hc
    exact hc.symm
  let M : Submodule ℂ X := LinearMap.range P.toLinearMap
  let K : Submodule ℂ X := LinearMap.ker P.toLinearMap
  have hM_eq_kerQ : (M : Set X) = (LinearMap.ker Q.toLinearMap : Set X) := by
    ext x
    change x ∈ LinearMap.range P.toLinearMap ↔ x ∈ LinearMap.ker Q.toLinearMap
    simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe,
      LinearMap.mem_ker, Q, sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]
    refine ⟨?_, fun hx ↦ ⟨x, hx.symm⟩⟩
    rintro ⟨z, rfl⟩
    exact (hPP z).symm
  have hM_closed : IsClosed (M : Set X) := by
    rw [hM_eq_kerQ]
    exact Q.isClosed_ker
  have hK_closed : IsClosed (K : Set X) := P.isClosed_ker
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hM_inv : ∀ (t : ℝ) (x : X), x ∈ M → semigroupSemiflow S t x ∈ M := by
    rintro t x ⟨z, rfl⟩
    rw [semigroupSemiflow_apply]
    exact ⟨S.realOperator t z, hP_comm_real t z⟩
  have hK_inv : ∀ (t : ℝ) (x : X), x ∈ K → semigroupSemiflow S t x ∈ K := by
    intro t x hx
    have hx' : P x = 0 := hx
    change P (semigroupSemiflow S t x) = 0
    rw [semigroupSemiflow_apply, hP_comm_real t x, hx', map_zero]
  let T_M : ℝ → M → M := restrictSubmoduleSemiflow (semigroupSemiflow S) M hM_inv
  let T_K : ℝ → K → K := restrictSubmoduleSemiflow (semigroupSemiflow S) K hK_inv
  have hTM_sf : IsSemiflow T_M := by
    rw [isSemiflow_iff]
    refine ⟨fun t ht ↦ ?_, fun x ↦ Subtype.ext ?_, fun s t hs ht x ↦ Subtype.ext ?_⟩
    · dsimp only [T_M]
      rw [restrictSubmoduleSemiflow_def]
      exact (((isSemiflow_iff.mp (isSemiflow_semigroupSemiflow S)).1 t ht).comp
        continuous_subtype_val).subtype_mk _
    · rw [coe_restrictSubmoduleSemiflow_apply, (isSemiflow_semigroupSemiflow S).map_zero]
    · rw [coe_restrictSubmoduleSemiflow_apply, coe_restrictSubmoduleSemiflow_apply,
        coe_restrictSubmoduleSemiflow_apply, (isSemiflow_semigroupSemiflow S).map_add hs ht]
  have hTM_contr : IsEventuallyContractive T_M N₀ α := by
    rw [isEventuallyContractive_iff]
    refine ⟨hN₀, hα, fun x y t ht ↦ ?_⟩
    have hdiff : ((T_M t x - T_M t y : M) : X) = S t.toNNReal ((x - y : M) : X) := by
      rw [Submodule.coe_sub, coe_restrictSubmoduleSemiflow_apply,
        coe_restrictSubmoduleSemiflow_apply, semigroupSemiflow_apply, semigroupSemiflow_apply,
        StronglyContinuousSemigroup.realOperator_def, ← map_sub, Submodule.coe_sub]
    rw [dist_eq_norm, dist_eq_norm, ← Submodule.norm_coe, hdiff]
    refine (hstab t.toNNReal (x - y)).trans_eq ?_
    rw [Real.coe_toNNReal t ht]
  let T_K_op : ℝ → K →L[ℝ] K :=
    fun t ↦ (((hunstab t.toNNReal).choose : K →L[ℂ] K).restrictScalars ℝ)
  let T_K_inv : ℝ → K →L[ℝ] K :=
    fun t ↦ (((hunstab t.toNNReal).choose.symm : K →L[ℂ] K).restrictScalars ℝ)
  have hTK_coe : ∀ (t : ℝ) (x : K), (T_K_op t x : X) = S.realOperator t (x : X) := by
    intro t x
    rw [S.realOperator_def]
    exact ((hunstab t.toNNReal).choose_spec.1 x)
  have hTK_eq : (fun s z ↦ T_K_op s z) = T_K := by
    ext t x
    rw [hTK_coe, coe_restrictSubmoduleSemiflow_apply, semigroupSemiflow_apply]
  have hTK_zero : T_K_op 0 = ContinuousLinearMap.id ℝ K := by
    ext x
    rw [hTK_coe, S.realOperator_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  have hTK_add : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      T_K_op (s + t) = (T_K_op s).comp (T_K_op t) := by
    intro s t hs ht
    ext x
    rw [ContinuousLinearMap.comp_apply, hTK_coe, hTK_coe, hTK_coe, S.realOperator_add s t hs ht,
      ContinuousLinearMap.comp_apply]
  have hTK_right_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : K, T_K_op t (T_K_inv t x) = x := by
    intro t _ x
    exact (hunstab t.toNNReal).choose.apply_symm_apply x
  have hTK_left_inv : ∀ t : ℝ, 0 ≤ t → ∀ x : K, T_K_inv t (T_K_op t x) = x := by
    intro t _ x
    exact (hunstab t.toNNReal).choose.symm_apply_apply x
  have hTK_inv_bound : ∀ t : ℝ, 0 ≤ t → ∀ x : K,
      ‖T_K_inv t x‖ ≤ N₀ * Real.exp (-t * α) * ‖x‖ := by
    intro t ht x
    refine ((hunstab t.toNNReal).choose_spec.2 x).trans_eq ?_
    rw [Real.coe_toNNReal t ht, show -α * t = -t * α by ring]
  have hL_K : HasStrongLShadowing T_K := by
    rw [← hTK_eq]
    exact hasStrongLShadowing_of_invertible_decay hTK_zero hTK_add hTK_right_inv hTK_left_inv
      hN₀ hα hTK_inv_bound
  have hS_K : HasStrongShadowing T_K := by
    rw [← hTK_eq]
    exact hasStrongShadowing_of_invertible_decay hTK_zero hTK_add hTK_right_inv hTK_left_inv
      hN₀ hα hTK_inv_bound
  exact ⟨P, hM_inv, hK_inv, hP, hP_comm_real,
    hasStrongLShadowing_of_isEventuallyContractive hTM_sf hTM_contr,
    hasStrongShadowing_of_isEventuallyContractive hTM_sf hTM_contr,
    hL_K, hS_K⟩

/-- **Forward direction of Theorem `\label{thA}` (Strong L-shadowing form, `main.tex:228`,
`main.tex:629-691`)**: if a complex-linear $C_0$-semigroup `S` on a complex Banach space `X` admits
an exponential dichotomy, then `S` has the strong L-shadowing property (with identity
reparametrization $h(t) = t$). -/
theorem hasStrongLShadowing_of_hasExponentialDichotomy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hd : S.HasExponentialDichotomy hS) :
    HasStrongLShadowing (semigroupSemiflow S) := by
  obtain ⟨P, hM_inv, hK_inv, hP, hP_comm_real, hL_M, -, hL_K, -⟩ :=
    hasExponentialDichotomy_restricted_shadowing hd
  let Q : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - P
  have hPP : ∀ x : X, P (P x) = P x := fun x ↦ by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  have hQP : ∀ x : X, Q x ∈ LinearMap.ker P.toLinearMap := fun x ↦ by
    change P (x - P x) = 0
    rw [map_sub, hPP x, sub_self]
  have hQ_comm_real : ∀ (t : ℝ) (x : X), Q (S.realOperator t x) = S.realOperator t (Q x) := by
    intro t x
    dsimp only [Q]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, hP_comm_real]
  let M : Submodule ℂ X := LinearMap.range P.toLinearMap
  let K : Submodule ℂ X := LinearMap.ker P.toLinearMap
  let T_M : ℝ → M → M := restrictSubmoduleSemiflow (semigroupSemiflow S) M hM_inv
  let T_K : ℝ → K → K := restrictSubmoduleSemiflow (semigroupSemiflow S) K hK_inv
  rw [hasStrongLShadowing_iff] at hL_M hL_K ⊢
  intro ε hε
  obtain ⟨δ_M, hδ_M, R_M, hR_M, htr_M⟩ := hL_M (ε / 2) (half_pos hε)
  obtain ⟨δ_K, hδ_K, R_K, hR_K, htr_K⟩ := hL_K (ε / 2) (half_pos hε)
  let C_P : ℝ := max (‖P‖ + 1) (‖Q‖ + 1)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := min (δ_M / C_P) (δ_K / C_P)
  have hδ_pos : 0 < δ := lt_min (div_pos hδ_M hCP_pos) (div_pos hδ_K hCP_pos)
  let R : ℝ := max R_M R_K
  have hR_pos : 0 < R := lt_of_lt_of_le hR_M (le_max_left _ _)
  refine ⟨δ, hδ_pos, R, hR_pos, fun x t hpo hlim ↦ ?_⟩
  let x_M : ℕ → M := fun i ↦ ⟨P (x i), ⟨x i, rfl⟩⟩
  let x_K : ℕ → K := fun i ↦ ⟨Q (x i), hQP (x i)⟩
  have hjump_M_le : ∀ i : ℕ,
      dist (T_M (t i) (x_M i)) (x_M (i + 1)) ≤
        ‖P‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := by
    intro i
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
      semigroupSemiflow_apply, semigroupSemiflow_apply, ← hP_comm_real (t i) (x i), ← map_sub]
    exact P.le_opNorm _
  have hjump_K_le : ∀ i : ℕ,
      dist (T_K (t i) (x_K i)) (x_K (i + 1)) ≤
        ‖Q‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := by
    intro i
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
      semigroupSemiflow_apply, semigroupSemiflow_apply, ← hQ_comm_real (t i) (x i), ← map_sub]
    exact Q.le_opNorm _
  have hpo_M : IsPseudoOrbit T_M δ_M R_M x_M t := by
    rw [isPseudoOrbit_iff]
    intro i
    refine ⟨(le_max_left R_M R_K).trans (hpo.le_time i), ?_⟩
    have hP_lt : ‖P‖ < C_P :=
      (lt_add_one ‖P‖).trans_le (le_max_left (‖P‖ + 1) (‖Q‖ + 1))
    calc dist (T_M (t i) (x_M i)) (x_M (i + 1))
        ≤ ‖P‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := hjump_M_le i
      _ ≤ ‖P‖ * δ := mul_le_mul_of_nonneg_left (hpo.dist_lt i).le (norm_nonneg P)
      _ < C_P * δ := mul_lt_mul_of_pos_right hP_lt hδ_pos
      _ ≤ C_P * (δ_M / C_P) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCP_pos.le
      _ = δ_M := mul_div_cancel₀ δ_M hCP_pos.ne'
  have hpo_K : IsPseudoOrbit T_K δ_K R_K x_K t := by
    rw [isPseudoOrbit_iff]
    intro i
    refine ⟨(le_max_right R_M R_K).trans (hpo.le_time i), ?_⟩
    have hQ_lt : ‖Q‖ < C_P :=
      (lt_add_one ‖Q‖).trans_le (le_max_right (‖P‖ + 1) (‖Q‖ + 1))
    calc dist (T_K (t i) (x_K i)) (x_K (i + 1))
        ≤ ‖Q‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := hjump_K_le i
      _ ≤ ‖Q‖ * δ := mul_le_mul_of_nonneg_left (hpo.dist_lt i).le (norm_nonneg Q)
      _ < C_P * δ := mul_lt_mul_of_pos_right hQ_lt hδ_pos
      _ ≤ C_P * (δ_K / C_P) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCP_pos.le
      _ = δ_K := mul_div_cancel₀ δ_K hCP_pos.ne'
  have hlim_M : Tendsto (fun i : ℕ ↦ dist (T_M (t i) (x_M i)) (x_M (i + 1))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hjump_M_le (by simpa using hlim.const_mul ‖P‖)
  have hlim_K : Tendsto (fun i : ℕ ↦ dist (T_K (t i) (x_K i)) (x_K (i + 1))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) hjump_K_le (by simpa using hlim.const_mul ‖Q‖)
  obtain ⟨y_M, hbound_M, hdecay_M⟩ := htr_M x_M t hpo_M hlim_M
  obtain ⟨y_K, hbound_K, hdecay_K⟩ := htr_K x_K t hpo_K hlim_K
  let y : X := (y_M : X) + (y_K : X)
  have hdist_le : ∀ τ : ℝ,
      dist (semigroupSemiflow S τ y) (pseudoTrajectory (semigroupSemiflow S) x t τ) ≤
        dist (T_M τ y_M) (pseudoTrajectory T_M x_M t τ) +
        dist (T_K τ y_K) (pseudoTrajectory T_K x_K t τ) := by
    intro τ
    rw [dist_eq_norm, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm,
      coe_restrictSubmoduleSemiflow_apply, coe_restrictSubmoduleSemiflow_apply,
      coe_pseudoTrajectory_restrictSubmoduleSemiflow,
      coe_pseudoTrajectory_restrictSubmoduleSemiflow]
    have htraj_split :
        pseudoTrajectory (semigroupSemiflow S) x t τ =
          pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_M i : X)) t τ +
          pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_K i : X)) t τ := by
      rw [pseudoTrajectory_def, pseudoTrajectory_def, pseudoTrajectory_def,
        semigroupSemiflow_apply, semigroupSemiflow_apply, semigroupSemiflow_apply,
        ← map_add]
      congr 1
      dsimp only [x_M, x_K, Q]
      rw [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
    have hy_split : semigroupSemiflow S τ y =
        semigroupSemiflow S τ (y_M : X) + semigroupSemiflow S τ (y_K : X) := by
      rw [semigroupSemiflow_apply, semigroupSemiflow_apply, semigroupSemiflow_apply, map_add]
    rw [hy_split, htraj_split, add_sub_add_comm]
    exact norm_add_le _ _
  refine ⟨y, fun τ hτ ↦ ?_, ?_⟩
  · calc dist (semigroupSemiflow S τ y) (pseudoTrajectory (semigroupSemiflow S) x t τ)
        ≤ dist (T_M τ y_M) (pseudoTrajectory T_M x_M t τ) +
          dist (T_K τ y_K) (pseudoTrajectory T_K x_K t τ) := hdist_le τ
      _ < ε / 2 + ε / 2 := add_lt_add (hbound_M τ hτ) (hbound_K τ hτ)
      _ = ε := add_halves ε
  · refine squeeze_zero (fun _ ↦ dist_nonneg) hdist_le ?_
    simpa using hdecay_M.add hdecay_K

/-- **Forward direction of Remark 1 (`\label{walker}`, Strong shadowing form, `main.tex:220-228`)**:
every complex-linear $C_0$-semigroup `S` on a complex Banach space `X` admitting an exponential
dichotomy has the strong shadowing property. -/
theorem hasStrongShadowing_of_hasExponentialDichotomy
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hd : S.HasExponentialDichotomy hS) :
    HasStrongShadowing (semigroupSemiflow S) := by
  obtain ⟨P, hM_inv, hK_inv, hP, hP_comm_real, -, hS_M, -, hS_K⟩ :=
    hasExponentialDichotomy_restricted_shadowing hd
  let Q : X →L[ℂ] X := ContinuousLinearMap.id ℂ X - P
  have hPP : ∀ x : X, P (P x) = P x := fun x ↦ by
    simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x
  have hQP : ∀ x : X, Q x ∈ LinearMap.ker P.toLinearMap := fun x ↦ by
    change P (x - P x) = 0
    rw [map_sub, hPP x, sub_self]
  have hQ_comm_real : ∀ (t : ℝ) (x : X), Q (S.realOperator t x) = S.realOperator t (Q x) := by
    intro t x
    dsimp only [Q]
    rw [sub_apply, ContinuousLinearMap.id_apply, sub_apply, ContinuousLinearMap.id_apply,
      map_sub, hP_comm_real]
  let M : Submodule ℂ X := LinearMap.range P.toLinearMap
  let K : Submodule ℂ X := LinearMap.ker P.toLinearMap
  let T_M : ℝ → M → M := restrictSubmoduleSemiflow (semigroupSemiflow S) M hM_inv
  let T_K : ℝ → K → K := restrictSubmoduleSemiflow (semigroupSemiflow S) K hK_inv
  rw [hasStrongShadowing_iff] at hS_M hS_K ⊢
  intro ε hε
  obtain ⟨δ_M, hδ_M, R_M, hR_M, htr_M⟩ := hS_M (ε / 2) (half_pos hε)
  obtain ⟨δ_K, hδ_K, R_K, hR_K, htr_K⟩ := hS_K (ε / 2) (half_pos hε)
  let C_P : ℝ := max (‖P‖ + 1) (‖Q‖ + 1)
  have hCP_pos : 0 < C_P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let δ : ℝ := min (δ_M / C_P) (δ_K / C_P)
  have hδ_pos : 0 < δ := lt_min (div_pos hδ_M hCP_pos) (div_pos hδ_K hCP_pos)
  let R : ℝ := max R_M R_K
  have hR_pos : 0 < R := lt_of_lt_of_le hR_M (le_max_left _ _)
  refine ⟨δ, hδ_pos, R, hR_pos, fun x t hpo ↦ ?_⟩
  let x_M : ℕ → M := fun i ↦ ⟨P (x i), ⟨x i, rfl⟩⟩
  let x_K : ℕ → K := fun i ↦ ⟨Q (x i), hQP (x i)⟩
  have hpo_M : IsPseudoOrbit T_M δ_M R_M x_M t := by
    rw [isPseudoOrbit_iff]
    intro i
    refine ⟨(le_max_left R_M R_K).trans (hpo.le_time i), ?_⟩
    have hP_lt : ‖P‖ < C_P :=
      (lt_add_one ‖P‖).trans_le (le_max_left (‖P‖ + 1) (‖Q‖ + 1))
    have hle : dist (T_M (t i) (x_M i)) (x_M (i + 1)) ≤
        ‖P‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
        semigroupSemiflow_apply, semigroupSemiflow_apply, ← hP_comm_real (t i) (x i), ← map_sub]
      exact P.le_opNorm _
    calc dist (T_M (t i) (x_M i)) (x_M (i + 1))
        ≤ ‖P‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := hle
      _ ≤ ‖P‖ * δ := mul_le_mul_of_nonneg_left (hpo.dist_lt i).le (norm_nonneg P)
      _ < C_P * δ := mul_lt_mul_of_pos_right hP_lt hδ_pos
      _ ≤ C_P * (δ_M / C_P) := mul_le_mul_of_nonneg_left (min_le_left _ _) hCP_pos.le
      _ = δ_M := mul_div_cancel₀ δ_M hCP_pos.ne'
  have hpo_K : IsPseudoOrbit T_K δ_K R_K x_K t := by
    rw [isPseudoOrbit_iff]
    intro i
    refine ⟨(le_max_right R_M R_K).trans (hpo.le_time i), ?_⟩
    have hQ_lt : ‖Q‖ < C_P :=
      (lt_add_one ‖Q‖).trans_le (le_max_right (‖P‖ + 1) (‖Q‖ + 1))
    have hle : dist (T_K (t i) (x_K i)) (x_K (i + 1)) ≤
        ‖Q‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
        semigroupSemiflow_apply, semigroupSemiflow_apply, ← hQ_comm_real (t i) (x i), ← map_sub]
      exact Q.le_opNorm _
    calc dist (T_K (t i) (x_K i)) (x_K (i + 1))
        ≤ ‖Q‖ * dist (semigroupSemiflow S (t i) (x i)) (x (i + 1)) := hle
      _ ≤ ‖Q‖ * δ := mul_le_mul_of_nonneg_left (hpo.dist_lt i).le (norm_nonneg Q)
      _ < C_P * δ := mul_lt_mul_of_pos_right hQ_lt hδ_pos
      _ ≤ C_P * (δ_K / C_P) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCP_pos.le
      _ = δ_K := mul_div_cancel₀ δ_K hCP_pos.ne'
  obtain ⟨y_M, hbound_M⟩ := htr_M x_M t hpo_M
  obtain ⟨y_K, hbound_K⟩ := htr_K x_K t hpo_K
  let y : X := (y_M : X) + (y_K : X)
  refine ⟨y, fun τ hτ ↦ ?_⟩
  rw [dist_eq_norm]
  have htraj_split :
      pseudoTrajectory (semigroupSemiflow S) x t τ =
        pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_M i : X)) t τ +
        pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_K i : X)) t τ := by
    rw [pseudoTrajectory_def, pseudoTrajectory_def, pseudoTrajectory_def,
      semigroupSemiflow_apply, semigroupSemiflow_apply, semigroupSemiflow_apply,
      ← map_add]
    congr 1
    dsimp only [x_M, x_K, Q]
    rw [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
  have hy_split : semigroupSemiflow S τ y =
      semigroupSemiflow S τ (y_M : X) + semigroupSemiflow S τ (y_K : X) := by
    rw [semigroupSemiflow_apply, semigroupSemiflow_apply, semigroupSemiflow_apply, map_add]
  rw [hy_split, htraj_split, add_sub_add_comm]
  have hM_eq : ‖semigroupSemiflow S τ (y_M : X) -
      pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_M i : X)) t τ‖ =
      dist (T_M τ y_M) (pseudoTrajectory T_M x_M t τ) := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
      coe_pseudoTrajectory_restrictSubmoduleSemiflow]
  have hK_eq : ‖semigroupSemiflow S τ (y_K : X) -
      pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_K i : X)) t τ‖ =
      dist (T_K τ y_K) (pseudoTrajectory T_K x_K t τ) := by
    rw [Subtype.dist_eq, dist_eq_norm, coe_restrictSubmoduleSemiflow_apply,
      coe_pseudoTrajectory_restrictSubmoduleSemiflow]
  calc ‖(semigroupSemiflow S τ (y_M : X) -
          pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_M i : X)) t τ) +
        (semigroupSemiflow S τ (y_K : X) -
          pseudoTrajectory (semigroupSemiflow S) (fun i ↦ (x_K i : X)) t τ)‖
      ≤ dist (T_M τ y_M) (pseudoTrajectory T_M x_M t τ) +
        dist (T_K τ y_K) (pseudoTrajectory T_K x_K t τ) := by
        rw [← hM_eq, ← hK_eq]
        exact norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hbound_M τ hτ) (hbound_K τ hτ)
    _ = ε := add_halves ε

/-- **Theorem `\label{thA}` (forward direction, `main.tex:210`, `main.tex:629-691`)**: if the Cauchy
problem $\dot{u} = Au$ in a complex Banach space `X` is hyperbolic, then it has the L-shadowing
property. -/
theorem cauchyHasLShadowing_of_isHyperbolicSemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    CauchyHasLShadowing S := by
  rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp
  rw [cauchyHasLShadowing_iff]
  exact (hasStrongLShadowing_of_hasExponentialDichotomy hHyp).hasLShadowing

/-- **Remark 1 (`\label{walker}`, forward direction, `main.tex:220-224`)**: if the Cauchy problem
$\dot{u} = Au$ in a complex Banach space `X` is hyperbolic, then it has the shadowing property. -/
theorem cauchyHasShadowing_of_isHyperbolicSemigroup
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    (hHyp : IsHyperbolicSemigroup S hS) :
    CauchyHasShadowing S := by
  rw [isHyperbolicSemigroup_iff_hasExponentialDichotomy] at hHyp
  rw [cauchyHasShadowing_iff]
  exact (hasStrongShadowing_of_hasExponentialDichotomy hHyp).hasShadowing

/-! ### Section 3.4: Finite-dimensional converse of Theorem `\label{thA}` and Remark 1 -/

/-- **Finite-dimensional semigroups are uniformly continuous (`main.tex:693-698`)**: every
complex-linear $C_0$-semigroup `S` on a finite-dimensional complex Banach space `X` is generated by
a bounded complex-linear operator `A : X →L[ℂ] X` and satisfies
`S = StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)` (i.e. $S(t) = e^{tA}$). -/
theorem exists_eq_ofBounded_of_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    ∃ A : X →L[ℂ] X, S = StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) := by
  have hdense : Dense (S.complexDomain hS : Set X) := S.dense_complexDomain hS
  have hclosed : IsClosed (S.complexDomain hS : Set X) :=
    (S.complexDomain hS).isClosed_of_finiteDimensional
  have hdom_univ : (S.complexDomain hS : Set X) = Set.univ :=
    hclosed.closure_eq ▸ hdense.closure_eq
  have hmem_all : ∀ x : X, x ∈ (S.complexGenerator hS).domain := by
    intro x
    rw [S.complexGenerator_domain hS, ← SetLike.mem_coe, hdom_univ]
    exact Set.mem_univ x
  let A_lin : X →ₗ[ℂ] X :=
    { toFun := fun x ↦ S.complexGenerator hS ⟨x, hmem_all x⟩
      map_add' := fun x y ↦ (S.complexGenerator hS).map_add ⟨x, hmem_all x⟩ ⟨y, hmem_all y⟩
      map_smul' := fun c x ↦ (S.complexGenerator hS).map_smul c ⟨x, hmem_all x⟩ }
  let A : X →L[ℂ] X := A_lin.toContinuousLinearMap
  have hdom_eq : S.generator.domain = ((A.restrictScalars ℝ : X →ₗ[ℝ] X).toPMap ⊤).domain := by
    refine Submodule.ext fun x ↦ ?_
    simp only [LinearMap.toPMap_domain, Submodule.mem_top, iff_true]
    rw [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
    exact hmem_all x
  refine ⟨A, S.eq_ofBounded_of_generator_eq (A.restrictScalars ℝ) ?_⟩
  refine LinearPMap.ext hdom_eq fun x hx1 _ ↦ ?_
  change S.generator ⟨x, hx1⟩ = A x
  dsimp only [A, A_lin]
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    S.complexGenerator_apply hS]

/-- In a finite-dimensional complex normed space `X`, if a bounded operator `B : X →L[ℂ] X` is
nilpotent on a submodule `V` (`∀ y ∈ V, (B ^ m) y = 0`) and `V` contains a nonzero vector `x₀`
with `B x₀ = 0`, then there exist an exponent `k : ℕ` and a vector `w ∈ V` such that
`(B ^ k) w ≠ 0` while `B ((B ^ k) y) = 0` for all `y ∈ V`. -/
private theorem exists_top_nilpotent_power_on_submodule
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (B : X →L[ℂ] X) (V : Submodule ℂ X) {x₀ : X} (hx₀_mem : x₀ ∈ V) (hx₀_ne : x₀ ≠ 0) :
    ∀ m : ℕ, (∀ y ∈ V, (B ^ m) y = 0) →
      ∃ k : ℕ, (∃ w ∈ V, (B ^ k) w ≠ 0) ∧ ∀ y ∈ V, B ((B ^ k) y) = 0 := by
  intro m
  induction m with
  | zero =>
    intro h0
    exfalso
    exact hx₀_ne (h0 x₀ hx₀_mem)
  | succ m ih =>
    intro hm
    by_cases hpow : ∃ w ∈ V, (B ^ m) w ≠ 0
    · refine ⟨m, hpow, fun y hy ↦ ?_⟩
      have hmy := hm y hy
      rwa [pow_succ', mul_apply_eq_comp] at hmy
    · push Not at hpow
      exact ih hpow

/-- If two bounded complex-linear operators `C, D : X →L[ℂ] X` on a complex Banach space commute,
then `NormedSpace.exp C` commutes with `D`. -/
private theorem commute_exp_left
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {C D : X →L[ℂ] X} (hCD : Commute C D) :
    Commute (NormedSpace.exp C) D := by
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) C
  have hL := hsum.mapL ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip D)
  have hR := hsum.mapL (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) D)
  have hterm :
      (fun n : ℕ ↦ ((ContinuousLinearMap.mul ℂ (X →L[ℂ] X)).flip D)
        ((n.factorial : ℂ)⁻¹ • C ^ n)) =
      (fun n : ℕ ↦ (ContinuousLinearMap.mul ℂ (X →L[ℂ] X) D)
        ((n.factorial : ℂ)⁻¹ • C ^ n)) := by
    funext n
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']
    exact ((hCD.pow_left n).smul_left (n.factorial : ℂ)⁻¹).eq
  rw [hterm] at hL
  exact hL.unique hR

/-- Core spectral-circle contradiction for the finite-dimensional converse of Theorem `\label{thA}`
and Remark 1 (`\label{walker}`, `main.tex:693-721`): if `[FiniteDimensional ℂ X]` and
$\sigma(S(1)) \cap S^1 \neq \emptyset$, then by the Jordan/Fitting decomposition $X = V \oplus W$
and Lemma 3 (`lemma_lanza`), the restricted semigroup $S|_V$ admits a $(\delta, R)$-pseudo-orbit
with jump sizes tending to $0$ that cannot be shadowed within $\epsilon = 1$, so `S` has neither
the L-shadowing property nor the shadowing property. -/
private theorem not_shadowing_of_exists_unitCircle_spectrum_finiteDimensional
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hμ : ∃ μ ∈ spectrum ℂ (S.complexLinearOperator hS 1), ‖μ‖ = 1) :
    ¬ CauchyHasLShadowing S ∧ ¬ CauchyHasShadowing S := by
  obtain ⟨A, rfl⟩ := exists_eq_ofBounded_of_finiteDimensional S hS
  obtain ⟨μ, hμ_spec, hμ_norm⟩ := hμ
  rw [ofBounded_restrictScalars_complexLinearOperator, NNReal.coe_one, Complex.ofReal_one,
    one_smul, spectrum_exp_complex] at hμ_spec
  obtain ⟨lam, hlam_spec, rfl⟩ := hμ_spec
  have hlam_re : lam.re = 0 := by
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at hμ_norm
    exact hμ_norm
  let θ : ℝ := lam.im
  have hlam_eq : lam = (θ : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [hlam_re]
    · simp [θ]
  have : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have : Subsingleton (X →L[ℂ] X) := inferInstance
    rw [spectrum.of_subsingleton (R := ℂ) (a := A)] at hlam_spec
    exact Set.notMem_empty lam hlam_spec
  have hEig : Module.End.HasEigenvalue A.toLinearMap lam := by
    rwa [Module.End.hasEigenvalue_iff_mem_spectrum, ← ContinuousLinearMap.spectrum_eq]
  obtain ⟨x₀, hx₀⟩ := hEig.exists_hasEigenvector
  have hx₀_eq : A x₀ = lam • x₀ := Module.End.mem_eigenspace_iff.mp hx₀.1
  let B : X →L[ℂ] X := A - lam • ContinuousLinearMap.id ℂ X
  have hBx₀ : B x₀ = 0 := by
    dsimp only [B]
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, hx₀_eq, sub_self]
  obtain ⟨N_fit, hN_fit⟩ :=
    eventually_atTop.mp (B.toLinearMap).eventually_isCompl_ker_pow_range_pow
  let m : ℕ := max N_fit 1
  have hm_ge1 : 1 ≤ m := le_max_right N_fit 1
  have hCompl_C :
      IsCompl (LinearMap.ker ((B.toLinearMap) ^ m)) (LinearMap.range ((B.toLinearMap) ^ m)) :=
    hN_fit m (le_max_left N_fit 1)
  let V : Submodule ℂ X := LinearMap.ker ((B.toLinearMap) ^ m)
  let W : Submodule ℂ X := LinearMap.range ((B.toLinearMap) ^ m)
  have hBm_coe : ∀ y : X, ((B.toLinearMap) ^ m) y = (B ^ m) y := by
    intro y
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
        ContinuousLinearMap.coe_coe]
  have hx₀_V : x₀ ∈ V := by
    change ((B.toLinearMap) ^ m) x₀ = 0
    rw [hBm_coe]
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm_ge1)
    rw [hm', pow_succ, mul_apply_eq_comp, hBx₀, map_zero]
  obtain ⟨k, ⟨w, hwV, hBw_ne⟩, hBk_ker⟩ :=
    exists_top_nilpotent_power_on_submodule B V hx₀_V hx₀.2 m (fun y hy ↦ by
      rw [← hBm_coe]
      exact hy)
  have hcomm_AB : Commute A B := by
    dsimp only [B]
    rw [← ContinuousLinearMap.one_def]
    exact (Commute.refl A).sub_right ((Commute.one_right A).smul_right lam)
  have hcomm_exp_Bm : ∀ t : ℝ≥0,
      Commute (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t)
        ((B ^ m).restrictScalars ℝ) := by
    intro t
    ext y
    change StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t ((B ^ m) y) =
      (B ^ m) (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t y)
    rw [ofBounded_restrictScalars_apply, ofBounded_restrictScalars_apply]
    have hcomm_exp : Commute (NormedSpace.exp ((t : ℂ) • A)) (B ^ m) :=
      commute_exp_left ((hcomm_AB.pow_right m).smul_left (t : ℂ))
    exact DFunLike.congr_fun hcomm_exp.eq y
  have hV_inv : ∀ t : ℝ≥0, ∀ x ∈ V.restrictScalars ℝ,
      StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t x ∈ V.restrictScalars ℝ := by
    intro t x hx
    change ((B.toLinearMap) ^ m)
      (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t x) = 0
    have hx' : (B ^ m) x = 0 := by rwa [← hBm_coe]
    have hcomm_apply := DFunLike.congr_fun (hcomm_exp_Bm t).eq x
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars'] at hcomm_apply
    rw [hBm_coe, ← hcomm_apply, hx', map_zero]
  have hW_inv : ∀ t : ℝ≥0, ∀ x ∈ W.restrictScalars ℝ,
      StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t x ∈ W.restrictScalars ℝ := by
    intro t x hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ) t z, ?_⟩
    have hcomm_apply := DFunLike.congr_fun (hcomm_exp_Bm t).eq z
    simp only [mul_apply_eq_comp, ContinuousLinearMap.coe_restrictScalars'] at hcomm_apply
    rw [hBm_coe, hBm_coe, hcomm_apply]
  have hCompl_R : IsCompl (V.restrictScalars ℝ) (W.restrictScalars ℝ) := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rw [Submodule.eq_bot_iff]
      rintro x ⟨hxV, hxW⟩
      have hx : x ∈ V ⊓ W := ⟨hxV, hxW⟩
      rwa [disjoint_iff.mp hCompl_C.disjoint, Submodule.mem_bot] at hx
    · ext x
      simp only [Submodule.mem_top, iff_true]
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp
        (Submodule.eq_top_iff'.mp (codisjoint_iff.mp hCompl_C.codisjoint) x)
      exact Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩
  have hV_closed : IsClosed ((V.restrictScalars ℝ : Submodule ℝ X) : Set X) :=
    V.isClosed_of_finiteDimensional
  have hW_closed : IsClosed ((W.restrictScalars ℝ : Submodule ℝ X) : Set X) :=
    W.isClosed_of_finiteDimensional
  let S_V := (StronglyContinuousSemigroup.ofBounded (A.restrictScalars ℝ)).restrict
    (V.restrictScalars ℝ) hV_inv
  let Q : (V.restrictScalars ℝ) →L[ℝ] X :=
    ((B ^ k).restrictScalars ℝ).comp (V.restrictScalars ℝ).subtypeL
  let wV : V.restrictScalars ℝ := ⟨w, hwV⟩
  have hQw : Q wV ≠ 0 := hBw_ne
  have hQ_intertwine : ∀ (t : ℝ) (y : V.restrictScalars ℝ),
      Q (semigroupSemiflow S_V t y) = rotationSemiflow θ t (Q y) := by
    intro t y
    dsimp only [Q]
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ContinuousLinearMap.coe_restrictScalars', semigroupSemiflow_apply,
      StronglyContinuousSemigroup.realOperator_def,
      StronglyContinuousSemigroup.coe_restrict_apply,
      ofBounded_restrictScalars_apply, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, ContinuousLinearMap.coe_restrictScalars', rotationSemiflow_def]
    have hcomm_exp : Commute (NormedSpace.exp ((t.toNNReal : ℂ) • A)) (B ^ k) :=
      commute_exp_left ((hcomm_AB.pow_right k).smul_left (t.toNNReal : ℂ))
    have hcomm_y := (DFunLike.congr_fun hcomm_exp.eq (y : X)).symm
    simp only [mul_apply_eq_comp] at hcomm_y
    rw [hcomm_y]
    have hAy : A ((B ^ k) (y : X)) = lam • (B ^ k) (y : X) := by
      have hBy := hBk_ker (y : X) y.2
      dsimp only [B] at hBy
      rwa [sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hBy
    have htAy : (((t.toNNReal : ℝ) : ℂ) • A) ((B ^ k) (y : X)) =
        ((((t.toNNReal : ℝ) * θ : ℝ) : ℂ) * Complex.I) • (B ^ k) (y : X) := by
      rw [smul_apply, hAy, hlam_eq, smul_smul]
      congr 1
      push_cast
      ring
    rw [Complex.exp_eq_exp_ℂ]
    exact ContinuousLinearMap.exp_apply_of_apply_eq_smul (((t.toNNReal : ℝ) : ℂ) • A) htAy
  let v : ℝ → ℝ → ℕ → V.restrictScalars ℝ := fun c R i ↦
    ⟨(c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) w, by
      change (c * ((i : ℝ) + 1)⁻¹) •
        (Complex.exp ((((((i + 1 : ℕ) : ℝ) * R).toNNReal : ℝ) * θ : ℝ) * Complex.I) • w) ∈ V
      rw [← Complex.coe_smul]
      exact V.smul_mem _ (V.smul_mem _ hwV)⟩
  have hv_norm : ∀ (c R : ℝ), 0 ≤ c → ∀ i : ℕ, ‖v c R i‖ = c * ((i : ℝ) + 1)⁻¹ * ‖wV‖ := by
    intro c R hc i
    change ‖(c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) w‖ = _
    rw [norm_smul, norm_rotationSemiflow, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hc (by positivity))]
    rfl
  have hQv : ∀ (c R : ℝ) (i : ℕ),
      Q (v c R i) = (c * ((i : ℝ) + 1)⁻¹) • rotationSemiflow θ (((i + 1 : ℕ) : ℝ) * R) (Q wV) := by
    intro c R i
    dsimp only [Q, v]
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      ((B ^ k).restrictScalars ℝ).map_smul, ContinuousLinearMap.coe_restrictScalars',
      rotationSemiflow_def, (B ^ k).map_smul, ← rotationSemiflow_def]
    rfl
  have hT0 : ∀ y : V.restrictScalars ℝ, semigroupSemiflow S_V 0 y = y :=
    (isSemiflow_semigroupSemiflow S_V).map_zero
  refine ⟨fun hL ↦ ?_, fun hSh ↦ ?_⟩
  · have hL_V := (lemma_lanza _ hL (V.restrictScalars ℝ) (W.restrictScalars ℝ) hCompl_R
      hV_closed hW_closed hV_inv hW_inv).1
    rw [cauchyHasLShadowing_iff, hasLShadowing_iff] at hL_V
    obtain ⟨δ, hδ, R, hR, htr⟩ := hL_V 1 zero_lt_one
    obtain ⟨x, t, hpo, hlim, hno⟩ :=
      exists_unshadowable_pseudoOrbit_of_intertwining_rotation
        (semigroupSemiflow S_V) hT0 θ Q wV hQw hQ_intertwine v hv_norm hQv hδ hR
    obtain ⟨y, h, -, hbound, -⟩ := htr x t hpo hlim
    exact hno y h hbound
  · have hSh_V := (lemma_lanza_shadowing _ hSh (V.restrictScalars ℝ) (W.restrictScalars ℝ)
      hCompl_R hV_closed hW_closed hV_inv hW_inv).1
    rw [cauchyHasShadowing_iff, hasShadowing_iff] at hSh_V
    obtain ⟨δ, hδ, R, hR, htr⟩ := hSh_V 1 zero_lt_one
    obtain ⟨x, t, hpo, -, hno⟩ :=
      exists_unshadowable_pseudoOrbit_of_intertwining_rotation
        (semigroupSemiflow S_V) hT0 θ Q wV hQw hQ_intertwine v hv_norm hQv hδ hR
    obtain ⟨y, h, -, hbound⟩ := htr x t hpo
    exact hno y h hbound

/-- **Theorem `\label{thA}` (converse direction, `main.tex:211`, `main.tex:693-721`)**: if `X` is a
finite-dimensional complex Banach space and a complex-linear $C_0$-semigroup `S` on `X` has the
L-shadowing property, then `S` is hyperbolic. -/
theorem isHyperbolicSemigroup_of_cauchyHasLShadowing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hL : CauchyHasLShadowing S) :
    IsHyperbolicSemigroup S hS := by
  rw [isHyperbolicSemigroup_iff, Set.disjoint_left]
  intro μ hμ_spec hμ_sphere
  rw [mem_sphere_zero_iff_norm] at hμ_sphere
  exact (not_shadowing_of_exists_unitCircle_spectrum_finiteDimensional S hS
    ⟨μ, hμ_spec, hμ_sphere⟩).1 hL

/-- **Remark 1 (`\label{walker}`, converse direction, `main.tex:220-224`)**: if `X` is a
finite-dimensional complex Banach space and a complex-linear $C_0$-semigroup `S` on `X` has the
shadowing property, then `S` is hyperbolic. -/
theorem isHyperbolicSemigroup_of_cauchyHasShadowing
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [FiniteDimensional ℂ X]
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hSh : CauchyHasShadowing S) :
    IsHyperbolicSemigroup S hS := by
  rw [isHyperbolicSemigroup_iff, Set.disjoint_left]
  intro μ hμ_spec hμ_sphere
  rw [mem_sphere_zero_iff_norm] at hμ_sphere
  exact (not_shadowing_of_exists_unitCircle_spectrum_finiteDimensional S hS
    ⟨μ, hμ_spec, hμ_sphere⟩).2 hSh

/-- **Main Theorem (`\label{thA}`, `main.tex:208-212`, `main.tex:621-721`)**:
(1) If the Cauchy problem $\dot{u} = Au$ in a complex Banach space `X` is hyperbolic, then it has
the L-shadowing property;
(2) Conversely, if $\dim(X) < \infty$ and the Cauchy problem has the L-shadowing property, then it
is hyperbolic. -/
theorem theorem_thA
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (IsHyperbolicSemigroup S hS → CauchyHasLShadowing S) ∧
      (FiniteDimensional ℂ X → CauchyHasLShadowing S → IsHyperbolicSemigroup S hS) :=
  ⟨cauchyHasLShadowing_of_isHyperbolicSemigroup,
    fun _ hL ↦ isHyperbolicSemigroup_of_cauchyHasLShadowing hS hL⟩

/-- **Remark 1 (`\label{walker}`, `main.tex:220-224`)**: the analogous characterization obtained by
replacing the L-shadowing property by the shadowing property in Theorem `\label{thA}` also holds. -/
theorem remark_walker
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    (IsHyperbolicSemigroup S hS → CauchyHasShadowing S) ∧
      (FiniteDimensional ℂ X → CauchyHasShadowing S → IsHyperbolicSemigroup S hS) :=
  ⟨cauchyHasShadowing_of_isHyperbolicSemigroup,
    fun _ hSh ↦ isHyperbolicSemigroup_of_cauchyHasShadowing hS hSh⟩

end Papers.arxiv_2406_03951

end
