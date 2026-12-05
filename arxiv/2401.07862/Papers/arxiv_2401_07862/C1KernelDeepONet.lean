module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.NeuralOperatorApprox

import PaperLib.Analysis.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Polynomial.Bernstein

/-!
# Time Chain Rule and Strengthened $C^1$ DeepONet Kernel Approximation

This module formalizes the strengthened $C^1$ neural-operator approximation result and time chain
rule corresponding to Section 3 and Section 5
(`\label{eq:kt_weak_bound}`, line 665) of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

- **Joint continuity and time chain rule**: establishes joint continuity
  (`continuous_deeponet_evalScalar`) and the relative/two-sided time chain rules along
  differentiable sensor trajectories (`hasDerivWithinAt_deeponet_evalScalar_time`,
  `hasDerivAt_deeponet_evalScalar_time`) for `Real.tanh`-activated scalar DeepONets.
- **Strengthened $C^1$ DeepONet kernel approximation**: constructs a single-hidden-layer
  `Real.tanh` DeepONet `D` (`branch.length = 2`, `trunk.length = 2`) that simultaneously
  approximates $\mathcal{K}(\alpha)(x)$ in supremum norm and $\mathcal{K}_1(\alpha, \alpha_1)(x)$
  via the directional Fréchet derivative of its branch realization at the sensor-encoded input
  (`exists_c1_deeponet_approx_kernel`).

See `Papers.arxiv_2401_07862.LyapunovCounterexample` for the closed-loop counterexample showing
that $C^0$-only kernel pair approximation does not suffice for the
Lyapunov decay estimate `\label{eq-bound-Vdot}`.

## Main declarations

- `Papers.arxiv_2401_07862.continuous_deeponet_evalScalar`
- `Papers.arxiv_2401_07862.hasDerivWithinAt_deeponet_evalScalar_time`
- `Papers.arxiv_2401_07862.hasDerivAt_deeponet_evalScalar_time`
- `Papers.arxiv_2401_07862.exists_c1_deeponet_approx_kernel`

## Source correspondence

- `\label{theorem:NO_k}`, `\label{eq:khat_property}` (Section 3, lines 397–405) and
  `\label{eq:kt_weak_bound}` (Section 5, line 665):
  `exists_c1_deeponet_approx_kernel`, `continuous_deeponet_evalScalar`,
  `hasDerivWithinAt_deeponet_evalScalar_time`, `hasDerivAt_deeponet_evalScalar_time`.

## Formalization Notes

In `arXiv:2401.07862v1`, `\label{theorem:NO_k}` asserts the existence
of two separate networks $(\hat{\mathcal{K}}, \hat{\mathcal{K}}_1)$ approximating $\mathcal{K}$ and
$\mathcal{K}_1$ in $C^0$, whereas the proof of `\label{lemma:V_bound}` at line 665 differentiates
$\hat{k}(\cdot, t) = \hat{\mathcal{K}}(\hat{\beta}(\cdot, t))$ in time and bounds
$\|\hat{k}_t(t) - \breve{k}_t(t)\| \le \varepsilon$ as if $\hat{k}_t$ agreed with
$\hat{\mathcal{K}}_1(\hat{\beta}, \hat{\beta}_t)$. Strengthening `\label{theorem:NO_k}` to
simultaneous $C^1$ branch approximation of a single DeepONet (`exists_c1_deeponet_approx_kernel`)
supplies the exact derivative compatibility needed by line 665; see
`Papers.arxiv_2401_07862.LyapunovCounterexample` for the counterexample when only
`\label{eq:khat_property}` is assumed.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter intervalIntegral
open scoped Nat

/-! ### 1. Time Chain Rule and $C^1$ DeepONet Kernel Approximation -/

section C1DeepONetKernelApprox

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  fun_prop

private lemma continuousOn_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {A : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) A := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma toLp_eq_sum_single {m : ℕ} (w : Fin m → ℝ) :
    WithLp.toLp 2 w = ∑ j : Fin m, w j • EuclideanSpace.single j (1 : ℝ) := by
  ext i; simp [Finset.sum_apply, Pi.single_apply]

private lemma differentiable_deeponet_evalScalar_branch {m p : ℕ}
    (D : DeepOperator.DeepONet m 1 1 p) (x : ℝ) : Differentiable ℝ
      (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) := by
  change Differentiable ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
    ∑ k : Fin (1 * p), D.branchEval Real.tanh v.ofLp k * D.trunkEval Real.tanh (toEuclid1 x) k)
  exact Differentiable.fun_sum fun k _ ↦ (((differentiable_apply k).comp
    ((D.contDiff_branchEval (NeuralNetwork.contDiff_tanh (k := 1))).differentiable
      one_ne_zero)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).differentiable).mul_const _

/-- Joint continuity of `(v, x) ↦ D.evalScalar Real.tanh v (toEuclid1 x)` on
`(Fin m → ℝ) × ℝ`. -/
theorem continuous_deeponet_evalScalar {m p : ℕ} (D : DeepOperator.DeepONet m 1 1 p) :
    Continuous (fun q : (Fin m → ℝ) × ℝ ↦ D.evalScalar Real.tanh q.1 (toEuclid1 q.2)) := by
  have hfun : (fun q : (Fin m → ℝ) × ℝ ↦ D.evalScalar Real.tanh q.1 (toEuclid1 q.2)) =
      fun q ↦ (D.eval Real.tanh q.1 (toEuclid1 q.2)).ofLp 0 :=
    funext fun q ↦ D.evalScalar_eq_eval_zero Real.tanh q.1 (toEuclid1 q.2)
  exact hfun ▸ (continuous_apply (0 : Fin 1)).comp ((PiLp.continuous_ofLp 2 _).comp
    ((D.continuous_eval_uncurry (NeuralNetwork.contDiff_tanh (k := 0)).continuous).comp
      (continuous_fst.prodMk (continuous_toEuclid1.comp continuous_snd))))

/-- Relative time chain rule for a `Real.tanh`-activated scalar `DeepONet` evaluated along a
sensor-sampled space-time profile `βhat`: if `s ↦ βhat (sensors j).1 s` has derivative
`βhat_t (sensors j).1 t` within `S` at `t` for every sensor `j`, then
`s ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 s) (toEuclid1 x)` is differentiable within
`S` at `t` with derivative given by the branch Fréchet derivative applied to the encoded
`βhat_t` vector. -/
theorem hasDerivWithinAt_deeponet_evalScalar_time {m p : ℕ}
    (D : DeepOperator.DeepONet m 1 1 p) (sensors : Fin m → Set.Icc (0 : ℝ) 1)
    {βhat βhat_t : ℝ → ℝ → ℝ} {S : Set ℝ} {t : ℝ}
    (hderiv : ∀ j : Fin m,
      HasDerivWithinAt (fun s ↦ βhat (sensors j).1 s) (βhat_t (sensors j).1 t) S t) (x : ℝ) :
    HasDerivWithinAt
      (fun s ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 s) (toEuclid1 x))
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
        (WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t))
        (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))) S t := by
  let γ : ℝ → EuclideanSpace ℝ (Fin m) := fun s ↦ WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 s)
  have hγ : HasDerivWithinAt γ (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t)) S t := by
    have heq : γ = ∑ j ∈ (Finset.univ : Finset (Fin m)),
        fun s ↦ βhat (sensors j).1 s • EuclideanSpace.single j (1 : ℝ) := by
      ext s i; simp [γ, Finset.sum_apply, Pi.single_apply]
    rw [heq, toLp_eq_sum_single]
    exact HasDerivWithinAt.sum fun j _ ↦ (hderiv j).smul_const (EuclideanSpace.single j (1 : ℝ))
  exact (differentiable_deeponet_evalScalar_branch D x (γ t)).hasFDerivAt.comp_hasDerivWithinAt t hγ

/-- Two-sided `HasDerivAt` time chain rule for a `Real.tanh`-activated scalar `DeepONet` along
a differentiable sensor trajectory. -/
theorem hasDerivAt_deeponet_evalScalar_time {m p : ℕ}
    (D : DeepOperator.DeepONet m 1 1 p) (sensors : Fin m → Set.Icc (0 : ℝ) 1)
    {βhat βhat_t : ℝ → ℝ → ℝ} {t : ℝ}
    (hderiv : ∀ j : Fin m, HasDerivAt (fun s ↦ βhat (sensors j).1 s) (βhat_t (sensors j).1 t) t)
    (x : ℝ) :
    HasDerivAt
      (fun s ↦ D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 s) (toEuclid1 x))
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
        (WithLp.toLp 2 (fun j ↦ βhat (sensors j).1 t))
        (WithLp.toLp 2 (fun j ↦ βhat_t (sensors j).1 t))) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_deeponet_evalScalar_time D sensors (fun j ↦ (hderiv j).hasDerivWithinAt) x

private noncomputable def bernsteinSensors (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (N + 1)) : Set.Icc (0 : ℝ) 1 :=
  ⟨(j : ℝ) / (N : ℝ), div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))⟩

private noncomputable def bernsteinVec (N : ℕ) (v : Fin (N + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin (N + 1), v j * (bernsteinPolynomial ℝ N j.1).eval x

private lemma sum_bernsteinPolynomial_fin (N : ℕ) (x : ℝ) :
    ∑ j : Fin (N + 1), (bernsteinPolynomial ℝ N j.1).eval x = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ N k).eval x) (N + 1),
    ← Polynomial.eval_finsetSum, bernsteinPolynomial.sum ℝ N, Polynomial.eval_one]

private lemma abs_bernsteinVec_le {N : ℕ} {M : ℝ} {v : Fin (N + 1) → ℝ}
    (hv : ∀ j, |v j| ≤ M) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |bernsteinVec N v x| ≤ M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hle : ∑ j : Fin (N + 1), |v j * (bernsteinPolynomial ℝ N j.1).eval x| ≤
      ∑ j : Fin (N + 1), M * (bernsteinPolynomial ℝ N j.1).eval x := Finset.sum_le_sum fun j _ ↦ by
    have hnn := Polynomial.bernsteinPolynomial_eval_nonneg (n := N) (k := j.1) hx.1 hx.2
    rw [abs_mul, abs_of_nonneg hnn]; exact mul_le_mul_of_nonneg_right (hv j) hnn
  rwa [← Finset.mul_sum, sum_bernsteinPolynomial_fin, mul_one] at hle

private lemma abs_extend01_sub_bernsteinVec_le {N : ℕ} (hN : 1 ≤ N) {M K η : ℝ}
    (hK : 0 ≤ K) (hη : 0 < η) {α : C(Icc (0 : ℝ) 1, ℝ)} (hα : α ∈ lipBoundedSet01 M K)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |extend01 α x - bernsteinVec N (fun j ↦ α (bernsteinSensors N hN j)) x| ≤
      K * (η / 2 + 1 / (8 * η * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hvar := congrArg (Polynomial.evalRingHom x) (bernsteinPolynomial.variance ℝ N)
  simp only [Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow, map_sub,
    map_natCast, map_one, Polynomial.eval_X, nsmul_eq_mul] at hvar
  have hvar_bd : ∑ j : Fin (N + 1),
      (x - (bernsteinSensors N hN j).1) ^ 2 * (bernsteinPolynomial ℝ N j.1).eval x ≤
      1 / (4 * (N : ℝ)) := by
    have hrew : ∑ j : Fin (N + 1),
          (x - (bernsteinSensors N hN j).1) ^ 2 * (bernsteinPolynomial ℝ N j.1).eval x =
        (1 / (N : ℝ) ^ 2) * ∑ k ∈ Finset.range (N + 1),
          ((N : ℝ) * x - (k : ℝ)) ^ 2 * (bernsteinPolynomial ℝ N k).eval x := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [bernsteinSensors]; field_simp [hN_pos.ne']
    rw [hrew, hvar]
    have hx_q : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [show (1 / (N : ℝ) ^ 2) * ((N : ℝ) * x * (1 - x)) = x * (1 - x) / (N : ℝ) by
      field_simp [hN_pos.ne']]
    exact (div_le_div_of_nonneg_right hx_q hN_pos.le).trans_eq (by ring)
  have hsplit : extend01 α x - bernsteinVec N (fun j ↦ α (bernsteinSensors N hN j)) x =
      ∑ j : Fin (N + 1),
        (α ⟨x, hx⟩ - α (bernsteinSensors N hN j)) * (bernsteinPolynomial ℝ N j.1).eval x := by
    rw [extend01_of_mem α hx, bernsteinVec]; simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_bernsteinPolynomial_fin, mul_one]
  rw [hsplit]
  have h1 : |∑ j : Fin (N + 1),
        (α ⟨x, hx⟩ - α (bernsteinSensors N hN j)) * (bernsteinPolynomial ℝ N j.1).eval x| ≤
      ∑ j : Fin (N + 1), K * ((η / 2) * (bernsteinPolynomial ℝ N j.1).eval x + (1 / (2 * η)) *
        ((x - (bernsteinSensors N hN j).1) ^ 2 * (bernsteinPolynomial ℝ N j.1).eval x)) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      have hnn := Polynomial.bernsteinPolynomial_eval_nonneg (n := N) (k := j.1) hx.1 hx.2
      have h2 : 2 * η * |x - (bernsteinSensors N hN j).1| ≤
          η ^ 2 + (x - (bernsteinSensors N hN j).1) ^ 2 := by
        nlinarith [sq_nonneg (|x - (bernsteinSensors N hN j).1| - η),
          sq_abs (x - (bernsteinSensors N hN j).1)]
      have hd_am : |x - (bernsteinSensors N hN j).1| ≤
          η / 2 + (x - (bernsteinSensors N hN j).1) ^ 2 / (2 * η) := by
        rw [← div_le_div_iff_of_pos_right (by positivity : 0 < 2 * η)] at h2
        have ha1 : 2 * η * |x - (bernsteinSensors N hN j).1| / (2 * η) =
            |x - (bernsteinSensors N hN j).1| := by field_simp [hη.ne']
        have ha2 : (η ^ 2 + (x - (bernsteinSensors N hN j).1) ^ 2) / (2 * η) =
            η / 2 + (x - (bernsteinSensors N hN j).1) ^ 2 / (2 * η) := by field_simp [hη.ne']
        linarith
      rw [abs_mul, abs_of_nonneg hnn]
      exact (mul_le_mul_of_nonneg_right (((mem_lipBoundedSet01_iff.mp hα).2 ⟨x, hx⟩
        (bernsteinSensors N hN j)).trans (mul_le_mul_of_nonneg_left hd_am hK)) hnn).trans_eq
        (by ring))
  refine h1.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_bernsteinPolynomial_fin, mul_one]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hvar_bd (by positivity))) hK).trans_eq ?_
  congr 1; field_simp [hη.ne', hN_pos.ne']; ring

private lemma halfLineConv_sum_right_of_continuousOn {ι : Type*} (s : Finset ι)
    {f : ℝ → ℝ} {g : ι → ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv f (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, halfLineConv f (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [halfLineConv_apply]
  | @insert a s ha ih =>
      have hsc := continuousOn_sum_finset s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      rw [show (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + fun y ↦ ∑ i ∈ s, g i y from
          funext fun y ↦ Finset.sum_insert ha,
        halfLineConv_add_right_of_continuousOn hf (hg a (Finset.mem_insert_self a s)) hsc hx,
        Finset.sum_insert ha, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma abs_halfLineConv_le_mul_of_bdd {f g : ℝ → ℝ} {Cf Cg : ℝ} (hCf : 0 ≤ Cf)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, |f y| ≤ Cf) (hg : ∀ y ∈ Icc (0 : ℝ) 1, |g y| ≤ Cg)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |halfLineConv f g x| ≤ Cf * Cg := by
  have hCg : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hg 0 ⟨le_rfl, zero_le_one⟩)
  rw [halfLineConv_eq_intervalIntegral f g hx.1, ← Real.norm_eq_abs]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (f := fun y ↦ f y * g (x - y)) (C := Cf * Cg) fun y hy ↦ by
      rw [uIoc_of_le hx.1] at hy; rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf y ⟨hy.1.le, hy.2.trans hx.2⟩)
        (hg (x - y) ⟨sub_nonneg.mpr hy.2, (sub_le_self x hy.1.le).trans hx.2⟩) (abs_nonneg _) hCf
  rw [sub_zero, abs_of_nonneg hx.1] at h1
  exact h1.trans (mul_le_of_le_one_right (mul_nonneg hCf hCg) hx.2)

private lemma abs_of_backsteppingOp_le {ξ η : ℝ → ℝ} {M R : ℝ}
    (hξ : ContinuousOn ξ (Icc (0 : ℝ) 1)) (hη : ContinuousOn η (Icc (0 : ℝ) 1))
    (hM : 0 ≤ M) (hη_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |η y| ≤ M)
    (hback : ∀ y ∈ Icc (0 : ℝ) 1, |backsteppingOp ξ η y| ≤ R)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |ξ x| ≤ (1 + M * Real.exp M) * R := by
  let ζ := backsteppingOp ξ η
  rw [((backsteppingOp_eq_iff hξ (continuousOn_backsteppingOp hξ hη) hη).mp fun _ _ ↦ rfl) hx,
    backsteppingOp_apply]
  have hc := abs_halfLineConv_le_mul_of_bdd (mul_nonneg hM (Real.exp_pos M).le)
    (fun y hy ↦ abs_exactKernelOp_le_exp hM hη_bdd hy) hback hx
  linarith [abs_sub (ζ x) (halfLineConv (exactKernelOp η) ζ x), hback x hx]

private noncomputable def neumannPartialSum (β₀ : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range J, kernelNeumannTerm β₀ n x

private noncomputable def neumannDerivPartialSum (β₀ β₁ : ℝ → ℝ) (J : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range J, kernelNeumannDerivTerm β₀ β₁ n x

private lemma abs_neumannPartialSum_sub_exactKernelOp_le {β₀ : ℝ → ℝ} {M : ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hM : 0 ≤ M)
    (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ M) (J : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |neumannPartialSum β₀ (J + 1) x - exactKernelOp β₀ x| ≤
      (1 + M * Real.exp M) * (M ^ (J + 2) / ((J + 1)! : ℝ)) := by
  have hS_cont : ∀ n, ContinuousOn (neumannPartialSum β₀ n) (Icc (0 : ℝ) 1) := fun n ↦
    continuousOn_sum_finset _ fun k _ ↦ continuousOn_kernelNeumannTerm hβ₀ k
  refine abs_of_backsteppingOp_le ((hS_cont (J + 1)).sub (continuousOn_exactKernelOp hβ₀))
    hβ₀ hM hβ₀_bdd (fun y hy ↦ ?_) hx
  have hs1 : neumannPartialSum β₀ (J + 1) y =
      -β₀ y + halfLineConv β₀ (neumannPartialSum β₀ J) y := by
    rw [neumannPartialSum, Finset.sum_range_succ', kernelNeumannTerm_zero_apply, add_comm]
    congr 1
    rw [show neumannPartialSum β₀ J = fun z ↦ ∑ n ∈ Finset.range J, kernelNeumannTerm β₀ n z from
        rfl, halfLineConv_sum_right_of_continuousOn _ hβ₀
        (fun n _ ↦ continuousOn_kernelNeumannTerm hβ₀ n) hy]
    exact Finset.sum_congr rfl fun n _ ↦ kernelNeumannTerm_succ_eq_halfLineConv β₀ n hy.1
  have hs2 : halfLineConv β₀ (neumannPartialSum β₀ (J + 1)) y =
      halfLineConv β₀ (neumannPartialSum β₀ J) y + kernelNeumannTerm β₀ (J + 1) y := by
    rw [show neumannPartialSum β₀ (J + 1) = neumannPartialSum β₀ J + kernelNeumannTerm β₀ J from
        funext fun z ↦ Finset.sum_range_succ _ _,
      halfLineConv_add_right_of_continuousOn hβ₀ (hS_cont J)
        (continuousOn_kernelNeumannTerm hβ₀ J) hy,
      ← kernelNeumannTerm_succ_eq_halfLineConv β₀ J hy.1]
  have hback : backsteppingOp (neumannPartialSum β₀ (J + 1) - exactKernelOp β₀) β₀ y =
      -kernelNeumannTerm β₀ (J + 1) y := by
    rw [backsteppingOp_apply, Pi.sub_apply, halfLineConv_sub_right_of_continuousOn hβ₀
      (hS_cont (J + 1)) (continuousOn_exactKernelOp hβ₀) hy]
    linarith [exactKernelOp_eq hβ₀ hy]
  rw [hback, abs_neg]
  calc |kernelNeumannTerm β₀ (J + 1) y| ≤ M ^ (J + 2) * y ^ (J + 1) / ((J + 1)! : ℝ) :=
        abs_kernelNeumannTerm_le hM hβ₀_bdd (J + 1) hy
    _ ≤ M ^ (J + 2) * 1 ^ (J + 1) / ((J + 1)! : ℝ) := by have := hy.1; have := hy.2; gcongr
    _ = M ^ (J + 2) / ((J + 1)! : ℝ) := by rw [one_pow, mul_one]

private lemma nat_succ_le_two_pow_aux : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := nat_succ_le_two_pow_aux n
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      push_cast; linarith [show (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n from pow_succ' 2 n]

private lemma abs_neumannDerivPartialSum_sub_kernelDerivOp_le {β₀ β₁ : ℝ → ℝ} {M : ℝ}
    (hβ₀ : ContinuousOn β₀ (Icc (0 : ℝ) 1)) (hβ₁ : ContinuousOn β₁ (Icc (0 : ℝ) 1))
    (hM : 0 ≤ M) (hβ₀_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₀ y| ≤ M)
    (hβ₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β₁ y| ≤ M) (J : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |neumannDerivPartialSum β₀ β₁ (J + 2) x - kernelDerivOp β₀ β₁ x| ≤
      (1 + M * Real.exp M) ^ 2 * M ^ 2 * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)) +
        (1 + M * Real.exp M) * M ^ 2 * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)) := by
  have hS_cont : ∀ n, ContinuousOn (neumannPartialSum β₀ n) (Icc (0 : ℝ) 1) := fun n ↦
    continuousOn_sum_finset _ fun k _ ↦ continuousOn_kernelNeumannTerm hβ₀ k
  have hD_cont : ∀ n, ContinuousOn (neumannDerivPartialSum β₀ β₁ n) (Icc (0 : ℝ) 1) := fun n ↦
    continuousOn_sum_finset _ fun k _ ↦ continuousOn_kernelNeumannDerivTerm hβ₀ hβ₁ k
  set R₁ : ℝ := M * ((1 + M * Real.exp M) * (M ^ (J + 2) / ((J + 1)! : ℝ)))
  set R₂ : ℝ := M * (M * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)))
  have hle := abs_of_backsteppingOp_le ((hD_cont (J + 2)).sub (continuousOn_kernelDerivOp hβ₀ hβ₁))
    hβ₀ hM hβ₀_bdd (R := R₁ + R₂) (fun y hy ↦ ?_) hx
  · have hpow : M ^ (J + 2) ≤ M * (2 * M) ^ (J + 1) := by
      rw [pow_succ' M (J + 1)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (by linarith) (J + 1)) hM
    have hR₁_le :
        R₁ ≤ M ^ 2 * (1 + M * Real.exp M) * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)) := by
      have hd : M ^ (J + 2) / ((J + 1)! : ℝ) ≤ M * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)) := by
        rw [← mul_div_assoc]; gcongr
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (by positivity)) hM).trans_eq
        (by ring)
    exact hle.trans ((mul_le_mul_of_nonneg_left (add_le_add hR₁_le (le_rfl : R₂ ≤ R₂))
      (by positivity : 0 ≤ 1 + M * Real.exp M)).trans_eq (by dsimp [R₂]; ring))
  · have hd1 : neumannDerivPartialSum β₀ β₁ (J + 2) y =
        -β₁ y + halfLineConv β₁ (neumannPartialSum β₀ (J + 1)) y +
          halfLineConv β₀ (neumannDerivPartialSum β₀ β₁ (J + 1)) y := by
      rw [neumannDerivPartialSum, Finset.sum_range_succ', kernelNeumannDerivTerm_zero]
      simp_rw [kernelNeumannDerivTerm_succ, Finset.sum_add_distrib]
      rw [show neumannPartialSum β₀ (J + 1) =
          fun z ↦ ∑ n ∈ Finset.range (J + 1), kernelNeumannTerm β₀ n z from rfl,
        halfLineConv_sum_right_of_continuousOn _ hβ₁
          (fun n _ ↦ continuousOn_kernelNeumannTerm hβ₀ n) hy,
        show neumannDerivPartialSum β₀ β₁ (J + 1) =
          fun z ↦ ∑ n ∈ Finset.range (J + 1), kernelNeumannDerivTerm β₀ β₁ n z from rfl,
        halfLineConv_sum_right_of_continuousOn _ hβ₀
          (fun n _ ↦ continuousOn_kernelNeumannDerivTerm hβ₀ hβ₁ n) hy]
      ring
    have hd2 : halfLineConv β₀ (neumannDerivPartialSum β₀ β₁ (J + 2)) y =
        halfLineConv β₀ (neumannDerivPartialSum β₀ β₁ (J + 1)) y +
          halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ (J + 1)) y := by
      have hsp : neumannDerivPartialSum β₀ β₁ (J + 2) =
          neumannDerivPartialSum β₀ β₁ (J + 1) + kernelNeumannDerivTerm β₀ β₁ (J + 1) :=
        funext fun z ↦ Finset.sum_range_succ _ _
      rw [hsp, halfLineConv_add_right_of_continuousOn hβ₀ (hD_cont (J + 1))
        (continuousOn_kernelNeumannDerivTerm hβ₀ hβ₁ (J + 1)) hy]
    have hback : backsteppingOp (neumannDerivPartialSum β₀ β₁ (J + 2) - kernelDerivOp β₀ β₁) β₀ y =
        halfLineConv β₁ (neumannPartialSum β₀ (J + 1) - exactKernelOp β₀) y -
          halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ (J + 1)) y := by
      rw [backsteppingOp_apply, Pi.sub_apply, halfLineConv_sub_right_of_continuousOn hβ₀
        (hD_cont (J + 2)) (continuousOn_kernelDerivOp hβ₀ hβ₁) hy]
      linarith [kernelDerivOp_volterra_eq hβ₀ hβ₁ hy, halfLineConv_sub_right_of_continuousOn hβ₁
        (hS_cont (J + 1)) (continuousOn_exactKernelOp hβ₀) hy]
    rw [hback]
    have hb₁ := abs_halfLineConv_le_mul_of_bdd hM hβ₁_bdd
      (fun z hz ↦ abs_neumannPartialSum_sub_exactKernelOp_le hβ₀ hM hβ₀_bdd J hz) hy
    have hb₂ : |halfLineConv β₀ (kernelNeumannDerivTerm β₀ β₁ (J + 1)) y| ≤ R₂ := by
      refine abs_halfLineConv_le_mul_of_bdd hM hβ₀_bdd (fun z hz ↦ ?_) hy
      calc |kernelNeumannDerivTerm β₀ β₁ (J + 1) z|
          ≤ (((J + 1 : ℕ) : ℝ) + 1) * M ^ (J + 1) * M * z ^ (J + 1) / ((J + 1)! : ℝ) :=
            abs_kernelNeumannDerivTerm_le hM hβ₀_bdd hβ₁_bdd (J + 1) hz
        _ ≤ (2 : ℝ) ^ (J + 1) * M ^ (J + 1) * M * 1 ^ (J + 1) / ((J + 1)! : ℝ) := by
            have := nat_succ_le_two_pow_aux (J + 1); have := hz.1; have := hz.2; gcongr
        _ = M * ((2 * M) ^ (J + 1) / ((J + 1)! : ℝ)) := by rw [one_pow, mul_pow]; ring
    exact (abs_sub _ _).trans (add_le_add hb₁ hb₂)

private noncomputable def neumannTrunkBasis (N : ℕ) :
    (n : ℕ) → (Fin (n + 1) → Fin (N + 1)) → ℝ → ℝ
  | 0, I => fun x ↦ -(bernsteinPolynomial ℝ N (I 0).1).eval x
  | n + 1, I => halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N (I 0).1).eval y)
      (neumannTrunkBasis N n (fun r ↦ I r.succ))

private lemma continuousOn_neumannTrunkBasis (N : ℕ) :
    ∀ (n : ℕ) (I : Fin (n + 1) → Fin (N + 1)),
      ContinuousOn (neumannTrunkBasis N n I) (Icc (0 : ℝ) 1)
  | 0, I => (bernsteinPolynomial ℝ N (I 0).1).continuous.neg.continuousOn
  | n + 1, I => continuousOn_halfLineConv (bernsteinPolynomial ℝ N (I 0).1).continuous.continuousOn
      (continuousOn_neumannTrunkBasis N n (fun r ↦ I r.succ))

private noncomputable def neumannBranchPoly {m : ℕ} (n : ℕ) (I : Fin (n + 1) → Fin m) :
    MvPolynomial (Fin m) ℝ := ∏ r : Fin (n + 1), MvPolynomial.X (I r)

private lemma differentiable_eval_neumannBranchPoly {m : ℕ} :
    ∀ (n : ℕ) (I : Fin (n + 1) → Fin m), Differentiable ℝ
      (fun z : EuclideanSpace ℝ (Fin m) ↦ MvPolynomial.eval z.ofLp (neumannBranchPoly n I))
  | 0, I =>
      (show (fun z : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval z.ofLp (neumannBranchPoly 0 I)) = EuclideanSpace.proj (I 0) from by
        ext z; simp [neumannBranchPoly]) ▸
      ContinuousLinearMap.differentiable (EuclideanSpace.proj (I 0) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
  | n + 1, I =>
      (show (fun z : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval z.ofLp (neumannBranchPoly (n + 1) I)) =
          fun z ↦ EuclideanSpace.proj (I 0) z *
            MvPolynomial.eval z.ofLp (neumannBranchPoly n (fun r ↦ I r.succ)) from by
        ext z; simp [neumannBranchPoly, Fin.prod_univ_succ]) ▸
      (ContinuousLinearMap.differentiable (EuclideanSpace.proj (I 0) :
        EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)).mul (differentiable_eval_neumannBranchPoly n _)

private lemma halfLineConv_bernsteinVec_sum_aux (N n : ℕ) (v : Fin (N + 1) → ℝ)
    (c : (Fin (n + 1) → Fin (N + 1)) → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    halfLineConv (bernsteinVec N v)
      (fun y ↦ ∑ J : Fin (n + 1) → Fin (N + 1), c J * neumannTrunkBasis N n J y) x =
    ∑ j : Fin (N + 1), ∑ J : Fin (n + 1) → Fin (N + 1), (v j * c J) *
      halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N j.1).eval y)
        (neumannTrunkBasis N n J) x := by
  have hcJ : ∀ J, ContinuousOn (fun y ↦ c J * neumannTrunkBasis N n J y) (Icc (0 : ℝ) 1) :=
    fun J ↦ continuousOn_const.mul (continuousOn_neumannTrunkBasis N n J)
  rw [show bernsteinVec N v = fun y ↦ ∑ j : Fin (N + 1), v j * (bernsteinPolynomial ℝ N j.1).eval y
      from rfl, halfLineConv_comm,
    halfLineConv_sum_right_of_continuousOn _ (continuousOn_sum_finset _ fun J _ ↦ hcJ J)
      (fun j _ ↦ (continuous_const.mul (bernsteinPolynomial ℝ N j.1).continuous).continuousOn) hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [halfLineConv_comm, halfLineConv_const_mul, halfLineConv_sum_right_of_continuousOn Finset.univ
    (g := fun J y ↦ c J * neumannTrunkBasis N n J y)
    (bernsteinPolynomial ℝ N j.1).continuous.continuousOn (fun J _ ↦ hcJ J) hx, Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ ↦ by rw [halfLineConv_mul_const]; ring

private noncomputable def finConsEquiv (m n : ℕ) : (Fin m × (Fin (n + 1) → Fin m)) ≃
    (Fin (n + 2) → Fin m) :=
  ⟨fun p ↦ Fin.cons p.1 p.2, fun I ↦ (I 0, fun r ↦ I r.succ),
    fun _ ↦ by ext <;> simp, fun I ↦ Fin.cons_self_tail I⟩

private lemma kernelNeumannTerm_bernsteinVec_eq_sum (N : ℕ) (u : Fin (N + 1) → ℝ) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → kernelNeumannTerm (bernsteinVec N u) n x =
      ∑ I : Fin (n + 1) → Fin (N + 1),
        MvPolynomial.eval u (neumannBranchPoly n I) * neumannTrunkBasis N n I x
  | 0, x, _ => by
      rw [kernelNeumannTerm_zero_apply, bernsteinVec, ← Finset.sum_neg_distrib]
      let e0 : Fin (N + 1) ≃ (Fin 1 → Fin (N + 1)) := (Equiv.funUnique (Fin 1) (Fin (N + 1))).symm
      rw [← e0.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [neumannBranchPoly, neumannTrunkBasis, show e0 j 0 = j from rfl]
  | n + 1, x, hx => by
      rw [kernelNeumannTerm_succ_eq_halfLineConv _ n hx.1, halfLineConv_congr_Icc (fun _ _ ↦ rfl)
        (fun y hy ↦ kernelNeumannTerm_bernsteinVec_eq_sum N u n hy) hx,
        halfLineConv_bernsteinVec_sum_aux N n u _ hx, ← Fintype.sum_prod_type',
        ← (finConsEquiv (N + 1) n).sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      let I := finConsEquiv (N + 1) n p
      have hI0 : I 0 = p.1 := rfl
      have hIs : ∀ r : Fin (n + 1), I r.succ = p.2 r :=
        fun r ↦ Fin.cons_succ (α := fun _ ↦ Fin (N + 1)) p.1 p.2 r
      have heval : MvPolynomial.eval u (neumannBranchPoly (n + 1) I) =
          u p.1 * MvPolynomial.eval u (neumannBranchPoly n p.2) := by
        simp [neumannBranchPoly, Fin.prod_univ_succ, hI0, hIs]
      have htr : neumannTrunkBasis N (n + 1) I x =
          halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N p.1.1).eval y)
            (neumannTrunkBasis N n p.2) x := by
        change halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N (I 0).1).eval y)
          (neumannTrunkBasis N n (fun r ↦ I r.succ)) x = _
        simp_rw [hI0, hIs]
      exact (congrArg₂ (· * ·) heval htr).symm

private lemma kernelNeumannDerivTerm_bernsteinVec_eq_sum (N : ℕ) (u w : Fin (N + 1) → ℝ) :
    ∀ (n : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
      kernelNeumannDerivTerm (bernsteinVec N u) (bernsteinVec N w) n x =
        ∑ I : Fin (n + 1) → Fin (N + 1),
          (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
              MvPolynomial.eval z.ofLp (neumannBranchPoly n I))
            (WithLp.toLp 2 u) (WithLp.toLp 2 w)) * neumannTrunkBasis N n I x
  | 0, x, _ => by
      rw [kernelNeumannDerivTerm_zero, bernsteinVec, ← Finset.sum_neg_distrib]
      let e0 : Fin (N + 1) ≃ (Fin 1 → Fin (N + 1)) := (Equiv.funUnique (Fin 1) (Fin (N + 1))).symm
      rw [← e0.sum_comp]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : e0 j 0 = j := rfl
      have hfn : (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
          MvPolynomial.eval z.ofLp (neumannBranchPoly 0 (e0 j))) =
          ⇑(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ) := by
        ext z; simp [neumannBranchPoly, hj]
      rw [hfn, ContinuousLinearMap.fderiv]; simp [neumannTrunkBasis, hj]
  | n + 1, x, hx => by
      rw [kernelNeumannDerivTerm_succ]
      let zu : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 u
      let zw : EuclideanSpace ℝ (Fin (N + 1)) := WithLp.toLp 2 w
      rw [halfLineConv_congr_Icc (fun _ _ ↦ rfl)
        (fun y hy ↦ kernelNeumannTerm_bernsteinVec_eq_sum N u n hy) hx,
        halfLineConv_congr_Icc (fun _ _ ↦ rfl)
        (fun y hy ↦ kernelNeumannDerivTerm_bernsteinVec_eq_sum N u w n hy) hx,
        halfLineConv_bernsteinVec_sum_aux N n w _ hx,
        halfLineConv_bernsteinVec_sum_aux N n u _ hx,
        ← Finset.sum_add_distrib]; simp_rw [← Finset.sum_add_distrib]
      rw [← Fintype.sum_prod_type', ← (finConsEquiv (N + 1) n).sum_comp]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      let I := finConsEquiv (N + 1) n p
      have hI0 : I 0 = p.1 := rfl
      have hIs : ∀ r : Fin (n + 1), I r.succ = p.2 r :=
        fun r ↦ Fin.cons_succ (α := fun _ ↦ Fin (N + 1)) p.1 p.2 r
      have hfn : (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
          MvPolynomial.eval z.ofLp (neumannBranchPoly (n + 1) I)) =
          ⇑(EuclideanSpace.proj p.1 : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ) *
            fun z ↦ MvPolynomial.eval z.ofLp (neumannBranchPoly n p.2) := by
        ext z; simp [neumannBranchPoly, Fin.prod_univ_succ, hI0, hIs]
      have hfd := ((EuclideanSpace.proj p.1 :
        EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ).hasFDerivAt (x := zu)).mul
          (differentiable_eval_neumannBranchPoly n p.2 zu).hasFDerivAt
      have htr : neumannTrunkBasis N (n + 1) I x =
          halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N p.1.1).eval y)
            (neumannTrunkBasis N n p.2) x := by
        change halfLineConv (fun y ↦ (bernsteinPolynomial ℝ N (I 0).1).eval y)
          (neumannTrunkBasis N n (fun r ↦ I r.succ)) x = _
        simp_rw [hI0, hIs]
      change (w p.1 * MvPolynomial.eval u (neumannBranchPoly n p.2)) * _ +
        (u p.1 * (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
            MvPolynomial.eval z.ofLp (neumannBranchPoly n p.2)) zu zw)) * _ =
        (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (N + 1)) ↦
            MvPolynomial.eval z.ofLp (neumannBranchPoly (n + 1) I)) zu zw) *
          neumannTrunkBasis N (n + 1) I x
      rw [hfn, hfd.fderiv, htr]; simp [zu, zw]; ring

private lemma exists_bound_fin_compact_real {ι E : Type*} [Finite ι] [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {F : ι → E → ℝ} (hF : ∀ q, ContinuousOn (F q) K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ q (x : E), x ∈ K → |F q x| ≤ B := by
  cases nonempty_fintype ι
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, le_rfl, fun _ _ hx ↦ False.elim hx⟩
  · rcases isEmpty_or_nonempty ι with hι | _
    · exact ⟨1, le_rfl, fun q ↦ hι.elim q⟩
    · have hq : ∀ q : ι, ∃ B : ℝ, ∀ x ∈ K, |F q x| ≤ B := fun q ↦ by
        obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hF q)
        exact ⟨B, fun x hx ↦ by simpa [Real.norm_eq_abs] using hB x hx⟩
      choose B hB using hq
      exact ⟨max 1 (Finset.univ.sup' Finset.univ_nonempty B), le_max_left _ _, fun q x hx ↦
        (hB q x hx).trans ((Finset.le_sup' B (Finset.mem_univ q)).trans (le_max_right _ _))⟩

private lemma abs_mul_sub_mul_lt {a₁ a₂ b₁ b₂ ea eb Ba Bb : ℝ}
    (hea : |a₁ - a₂| < ea) (heb : |b₁ - b₂| < eb) (ha : |a₂| ≤ Ba) (hb : |b₁| ≤ Bb)
    (hBb : 0 < Bb) (hBa : 0 < Ba) : |a₁ * b₁ - a₂ * b₂| < ea * Bb + Ba * eb := by
  have h1 : |(a₁ - a₂) * b₁| < ea * Bb := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right hea hBb)
  have h2 : |a₂ * (b₁ - b₂)| < Ba * eb := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left heb hBa)
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  exact (abs_add_le _ _).trans_lt (add_lt_add h1 h2)

private lemma exists_c1_separable_mvPoly_deepONet {m p : ℕ} (hp_pos : 0 < p) {M : ℝ}
    (P_br : Fin p → MvPolynomial (Fin m) ℝ) (ψ_tr : Fin p → ℝ → ℝ)
    (hψ_tr : ∀ k : Fin p, ContinuousOn (ψ_tr k) (Icc (0 : ℝ) 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : DeepOperator.DeepONet m 1 1 p,
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ (u w : Fin m → ℝ), (∀ j, |u j| ≤ M) → (∀ j, |w j| ≤ M) → ∀ x ∈ Icc (0 : ℝ) 1,
        |(∑ k : Fin p, MvPolynomial.eval u (P_br k) * ψ_tr k x) -
            D.evalScalar Real.tanh u (toEuclid1 x)| +
          |(∑ k : Fin p, (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
                MvPolynomial.eval v.ofLp (P_br k)) (WithLp.toLp 2 u) (WithLp.toLp 2 w)) *
                ψ_tr k x) -
            fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
              D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
              (WithLp.toLp 2 u) (WithLp.toLp 2 w)| < δ := by
  have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
  let K_b : Set (EuclideanSpace ℝ (Fin m)) :=
    (WithLp.toLp 2) '' (Set.pi Set.univ fun _ : Fin m ↦ Icc (-M) M)
  have hKb : IsCompact K_b :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  obtain ⟨M_ψ, hMψ_ge, hMψ⟩ := exists_bound_fin_compact_real isCompact_Icc (F := ψ_tr) hψ_tr
  obtain ⟨R_w, hRw_ge, hRw_bdd⟩ := exists_bound_fin_compact_real hKb
    (F := fun (_ : Unit) z ↦ ‖z‖) (fun _ ↦ continuous_norm.continuousOn)
  have hMψ_pos : 0 < M_ψ := by linarith
  have hRw_pos : 0 < R_w := by linarith
  let δ_b : ℝ := δ / (2 * (p : ℝ) * M_ψ * (1 + R_w))
  have hδ_b_pos : 0 < δ_b := div_pos hδ (by positivity)
  have hbr_ex : ∀ k : Fin p, ∃ (Nk : ℕ) (W₁ : Matrix (Fin Nk) (Fin m) ℝ) (b₁ w₂ : Fin Nk → ℝ),
      let Φ := NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁ b₁ w₂
      ∀ z ∈ K_b,
        |Φ.realizeEuclidScalar Real.tanh rfl rfl z - MvPolynomial.eval z.ofLp (P_br k)| < δ_b ∧
        ‖fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
            Φ.realizeEuclidScalar Real.tanh rfl rfl v) z -
          fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
            MvPolynomial.eval v.ofLp (P_br k)) z‖ < δ_b := fun k ↦
    NeuralNetwork.exists_singleHiddenLayerZeroBias_c1_poly_approx_compact hKb (P_br k) hδ_b_pos
  choose Nk W₁_k b₁_k w₂_k hNk_approx using hbr_ex
  let H_idx := Σ k : Fin p, Fin (Nk k); let N_b : ℕ := Fintype.card H_idx
  let eH : Fin N_b ≃ H_idx := (Fintype.equivFin H_idx).symm
  let W₁_b : Matrix (Fin N_b) (Fin m) ℝ := Matrix.of fun r j ↦ W₁_k (eH r).1 (eH r).2 j
  let b₁_b : Fin N_b → ℝ := fun r ↦ b₁_k (eH r).1 (eH r).2
  let W₂_b : Matrix (Fin (1 * p)) (Fin N_b) ℝ := Matrix.of fun q r ↦
    if (finProdFinEquiv.symm q).2 = (eH r).1 then w₂_k (eH r).1 (eH r).2 else 0
  let brFun : Fin p → EuclideanSpace ℝ (Fin m) → ℝ := fun k z ↦
    (NeuralNetwork.ANN.singleHiddenLayerZeroBias (W₁_k k) (b₁_k k) (w₂_k k)).realizeEuclidScalar
      Real.tanh rfl rfl z
  have hbr_cd : ∀ k : Fin p, ContDiff ℝ 2 (brFun k) := fun k ↦
    (NeuralNetwork.ANN.singleHiddenLayerZeroBias
      (W₁_k k) (b₁_k k) (w₂_k k)).contDiff_realizeEuclidScalar_tanh rfl rfl (k := 2)
  obtain ⟨M_bval, hMbv_ge, hMb_val⟩ := exists_bound_fin_compact_real hKb
    (F := brFun) (fun k ↦ (hbr_cd k).continuous.continuousOn)
  obtain ⟨M_bder, hMbd_ge, hMb_der⟩ := exists_bound_fin_compact_real hKb
    (F := fun k z ↦ ‖fderiv ℝ (brFun k) z‖)
    (fun k ↦ ((hbr_cd k).continuous_fderiv (by norm_num)).norm.continuousOn)
  let M_b : ℝ := M_bval + M_bder * R_w + 1
  have hMb_pos : 0 < M_b := by dsimp [M_b]; positivity
  let X_tr : Set (EuclideanSpace ℝ (Fin 1)) := toEuclid1 '' Icc (0 : ℝ) 1
  let δ_t : ℝ := δ / (2 * (p : ℝ) * M_b)
  have hδ_t_pos : 0 < δ_t := div_pos hδ (by positivity)
  have hψ_cont : ∀ q : Fin (1 * p),
      ContinuousOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ ψ_tr (finProdFinEquiv.symm q).2 (y 0))
        X_tr := fun q ↦
    (hψ_tr (finProdFinEquiv.symm q).2).comp
      (((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).continuousOn)
      (by rintro _ ⟨x, hx, rfl⟩; simpa using hx)
  obtain ⟨N_t, W₁_t, b₁_t, W₂_t, htr_approx⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh
      (isCompact_Icc.image continuous_toEuclid1) hψ_cont hδ_t_pos
  let D : DeepOperator.DeepONet m 1 1 p :=
    DeepOperator.DeepONet.ofSingleHiddenLayer W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t
  refine ⟨D, DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
    DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length .., fun u w hu_bdd hw_bdd x hx ↦ ?_⟩
  have hbr_eq : ∀ (v : EuclideanSpace ℝ (Fin m)) (k : Fin p),
      D.branchEval Real.tanh v.ofLp (finProdFinEquiv (0, k)) = brFun k v := fun v k ↦ by
    refine (DeepOperator.DeepONet.ofSingleHiddenLayer_branchEval_apply W₁_b b₁_b W₂_b W₁_t b₁_t
      W₂_t Real.tanh v.ofLp (finProdFinEquiv (0, k))).trans ?_
    refine (Fintype.sum_equiv eH _ (fun r : H_idx ↦ if k = r.1 then
        w₂_k r.1 r.2 * Real.tanh ((W₁_k r.1).mulVec v.ofLp r.2 + b₁_k r.1 r.2) else 0)
      fun r ↦ ?_).trans ?_
    · have h1 : (W₁_b.mulVec v.ofLp) r = (W₁_k (eH r).1).mulVec v.ofLp (eH r).2 := by
        simp [W₁_b, Matrix.mulVec, dotProduct]
      dsimp only [W₂_b, b₁_b]; rw [Matrix.of_apply, Equiv.symm_apply_apply, h1]
      by_cases hkk : k = (eH r).1 <;> simp [hkk]
    · rw [Fintype.sum_sigma]
      have hterm : ∀ k' : Fin p, (∑ i : Fin (Nk k'), if k = k' then
            w₂_k k' i * Real.tanh ((W₁_k k').mulVec v.ofLp i + b₁_k k' i) else 0) =
          if k = k' then brFun k' v else 0 := fun k' ↦ by
        by_cases hkk : k = k'
        · subst hkk; simp only [↓reduceIte]
          exact (NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias
            (W₁_k k) (b₁_k k) (w₂_k k) Real.tanh v).symm
        · simp [hkk]
      simp_rw [hterm]; simp
  have heval_sum : ∀ v : EuclideanSpace ℝ (Fin m),
      D.evalScalar Real.tanh v.ofLp (toEuclid1 x) =
        ∑ k : Fin p, brFun k v * D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)) :=
    fun v ↦ by
      rw [D.evalScalar_eq_eval_zero, DeepOperator.DeepONet.eval_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hbr_eq v k]
  let zu : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 u
  let zw : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 w
  have hzu_Kb : zu ∈ K_b := ⟨u, fun j _ ↦ abs_le.mp (hu_bdd j), rfl⟩
  have hzw_norm : ‖zw‖ ≤ R_w := by
    simpa only [abs_norm] using hRw_bdd () zw ⟨w, fun j _ ↦ abs_le.mp (hw_bdd j), rfl⟩
  have hfderiv_sum : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) zu zw =
        ∑ k : Fin p, (fderiv ℝ (brFun k) zu zw) *
          D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)) := by
    have hfn : (fun v : EuclideanSpace ℝ (Fin m) ↦ D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) =
        ∑ k ∈ (Finset.univ : Finset (Fin p)),
          D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)) • brFun k := by
      ext v; rw [heval_sum]; simp [Finset.sum_apply, smul_eq_mul, mul_comm]
    have hfd := HasFDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin p))) ↦
      (((hbr_cd k).differentiable (by norm_num) zu).hasFDerivAt).const_smul
        (D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)))
    rw [hfn, hfd.fderiv, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [show D.evalScalar Real.tanh u (toEuclid1 x) =
      D.evalScalar Real.tanh zu.ofLp (toEuclid1 x) from rfl, heval_sum zu, hfderiv_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have htr_k : ∀ k : Fin p,
      |ψ_tr k x - D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k))| < δ_t :=
    fun k ↦ by
      let q := finProdFinEquiv ((0 : Fin 1), k)
      have htr_def : D.trunkEval Real.tanh (toEuclid1 x) q =
          (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize
            Real.tanh (toEuclid1 x).ofLp q := by
        rw [show D = DeepOperator.DeepONet.ofSingleHiddenLayer
            W₁_b b₁_b W₂_b W₁_t b₁_t W₂_t from rfl,
          DeepOperator.DeepONet.ofSingleHiddenLayer_trunkEval_apply,
          NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
      rw [abs_sub_comm]; have h := (htr_approx (toEuclid1 x) ⟨x, hx, rfl⟩).2 q
      rwa [← htr_def, Equiv.symm_apply_apply, toEuclid1_apply] at h
  have : Nonempty (Fin p) := ⟨⟨0, hp_pos⟩⟩
  have hval_k : ∀ k : Fin p, |MvPolynomial.eval u (P_br k) * ψ_tr k x -
        brFun k zu * D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k))| <
      δ_b * M_ψ + M_bval * δ_t := fun k ↦
    abs_mul_sub_mul_lt (by rw [abs_sub_comm]; exact (hNk_approx k zu hzu_Kb).1)
      (htr_k k) (hMb_val k zu hzu_Kb) (hMψ k x hx) hMψ_pos (by linarith)
  have hder_k : ∀ k : Fin p, |(fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (P_br k)) zu zw) * ψ_tr k x - (fderiv ℝ (brFun k) zu zw) *
        D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k))| <
      (δ_b * R_w) * M_ψ + (M_bder * R_w) * δ_t := fun k ↦ by
    have hbd_err : |fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (P_br k)) zu zw - fderiv ℝ (brFun k) zu zw| < δ_b * R_w := by
      rw [show fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
            MvPolynomial.eval v.ofLp (P_br k)) zu zw - fderiv ℝ (brFun k) zu zw =
          -(fderiv ℝ (brFun k) zu - fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
            MvPolynomial.eval v.ofLp (P_br k)) zu) zw by simp, abs_neg, ← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_lt
        ((mul_le_mul_of_nonneg_left hzw_norm (norm_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right (hNk_approx k zu hzu_Kb).2 hRw_pos))
    have hbd_bound : |fderiv ℝ (brFun k) zu zw| ≤ M_bder * R_w := by
      have hnd : ‖fderiv ℝ (brFun k) zu‖ ≤ M_bder := by
        simpa only [abs_norm] using hMb_der k zu hzu_Kb
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnd hzw_norm (norm_nonneg _) (by positivity))
    exact abs_mul_sub_mul_lt hbd_err (htr_k k) hbd_bound (hMψ k x hx) hMψ_pos (by positivity)
  have hs1 : |∑ k : Fin p, (MvPolynomial.eval u (P_br k) * ψ_tr k x -
        brFun k zu * D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)))| <
      (p : ℝ) * (δ_b * M_ψ + M_bval * δ_t) := by
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hval_k k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt hlt
  have hs2 : |∑ k : Fin p, ((fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (P_br k)) zu zw) * ψ_tr k x - (fderiv ℝ (brFun k) zu zw) *
        D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)))| <
      (p : ℝ) * (δ_b * R_w * M_ψ + M_bder * R_w * δ_t) := by
    have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hder_k k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    exact (Finset.abs_sum_le_sum_abs _ _).trans_lt (hlt.trans_eq (by ring))
  have hb_part : (p : ℝ) * δ_b * M_ψ * (1 + R_w) = δ / 2 := by
    dsimp [δ_b]; field_simp [hp_real.ne', hMψ_pos.ne', show 1 + R_w ≠ 0 by positivity]
  have ht_part : (p : ℝ) * (M_bval + M_bder * R_w) * δ_t ≤ δ / 2 := by
    have hMb_le : M_bval + M_bder * R_w ≤ M_b := by dsimp [M_b]; linarith
    calc (p : ℝ) * (M_bval + M_bder * R_w) * δ_t
        ≤ (p : ℝ) * M_b * δ_t := by gcongr
      _ = δ / 2 := by dsimp [δ_t]; field_simp [hp_real.ne', hMb_pos.ne']
  have hsum_eq : (p : ℝ) * (δ_b * M_ψ + M_bval * δ_t) +
      (p : ℝ) * (δ_b * R_w * M_ψ + M_bder * R_w * δ_t) =
      (p : ℝ) * δ_b * M_ψ * (1 + R_w) + (p : ℝ) * (M_bval + M_bder * R_w) * δ_t := by ring
  change |∑ k : Fin p, (MvPolynomial.eval u (P_br k) * ψ_tr k x -
        brFun k zu * D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)))| +
      |∑ k : Fin p, ((fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (P_br k)) zu zw) * ψ_tr k x - (fderiv ℝ (brFun k) zu zw) *
        D.trunkEval Real.tanh (toEuclid1 x) (finProdFinEquiv (0, k)))| < δ
  linarith [hs1, hs2, hsum_eq, hb_part, ht_part]

/-- Strengthened simultaneous $C^1$ DeepONet approximation of $(\mathcal{K}, \mathcal{K}_1)$ on
`lipBoundedSet01 M K`: for every $M, K$ and $\varepsilon > 0$, there exist $m, p \in \mathbb{N}$,
sensor points `sensors : Fin m → Set.Icc 0 1`, and a single-hidden-layer `Real.tanh` `DeepONet`
`D` (`branch.length = 2`, `trunk.length = 2`) whose value approximates `exactKernelOp` and whose
directional branch Fréchet derivative approximates `kernelDerivOp` with combined uniform error
$< \varepsilon$ across all $\alpha, \alpha_1 \in H_{M, K}$ and $x \in [0, 1]$. -/
theorem exists_c1_deeponet_approx_kernel (M K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m p : ℕ) (sensors : Fin m → Set.Icc (0 : ℝ) 1)
      (D : DeepOperator.DeepONet m 1 1 p),
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ ⦃α : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ ⦃α₁ : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K →
          ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
              (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                (fun z ↦ extend01 α (z 0)))
              (toEuclid1 x)| +
            |kernelDerivOp (extend01 α) (extend01 α₁) x -
              fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
                D.evalScalar Real.tanh v.ofLp (toEuclid1 x))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                  (fun z ↦ extend01 α (z 0))))
                (WithLp.toLp 2 (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
                  (fun z ↦ extend01 α₁ (z 0))))| < ε := by
  rcases (lipBoundedSet01 M K).eq_empty_or_nonempty with hempty | ⟨α₀, hα₀⟩
  · refine ⟨0, 0, Fin.elim0, DeepOperator.DeepONet.ofSingleHiddenLayer
      (0 : Matrix (Fin 0) (Fin 0) ℝ) 0 0 (0 : Matrix (Fin 0) (Fin 1) ℝ) 0 0,
      DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
      DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length .., fun α hα ↦ ?_⟩
    rw [hempty] at hα; exact False.elim hα
  rcases mem_lipBoundedSet01_iff.mp hα₀ with ⟨hα₀_bdd, hα₀_lip⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hα₀_bdd ⟨0, le_rfl, zero_le_one⟩)
  have hK : 0 ≤ K := by
    have h01 := hα₀_lip ⟨0, le_rfl, zero_le_one⟩ ⟨1, zero_le_one, le_rfl⟩
    rw [show |(0 : ℝ) - 1| = 1 by norm_num, mul_one] at h01; exact (abs_nonneg _).trans h01
  let L_disc : ℝ :=
    (1 + M * Real.exp M) * Real.exp M + (1 + M * Real.exp M) ^ 2 * (1 + 2 * M * Real.exp M)
  have hL_disc_pos : 0 < L_disc := by dsimp [L_disc]; positivity
  let δ_disc : ℝ := ε / (6 * L_disc)
  let η_disc : ℝ := δ_disc / (K + 1)
  have hη_disc_pos : 0 < η_disc := div_pos (div_pos hε (by positivity)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((K + 1) / (4 * η_disc * δ_disc))
  let N : ℕ := max 1 N₀; have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN_gt : (K + 1) / (4 * η_disc * δ_disc) < (N : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr (le_max_right 1 N₀))
  let m : ℕ := N + 1; let sensors : Fin m → Icc (0 : ℝ) 1 := bernsteinSensors N hN1
  have hdisc_pt : ∀ ⦃α : C(Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K → ∀ y ∈ Icc (0 : ℝ) 1,
      |extend01 α y - bernsteinVec N (fun j ↦ α (sensors j)) y| ≤ δ_disc := fun α hα y hy ↦ by
    have h1 := abs_extend01_sub_bernsteinVec_le hN1 hK hη_disc_pos hα hy
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hterm2 : K * (1 / (8 * η_disc * (N : ℝ))) ≤ δ_disc / 2 := by
      have hlt : (K + 1) / (8 * η_disc * (N : ℝ)) < δ_disc / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(div_lt_iff₀ (by positivity : 0 < 4 * η_disc * δ_disc)).mp hN_gt]
      exact (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (by positivity)).trans
        (by rw [mul_one_div]; exact hlt.le)
    have hterm1 : K * (η_disc / 2) ≤ δ_disc / 2 :=
      (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) (by positivity)).trans_eq
        (by dsimp [η_disc]; field_simp [show K + 1 ≠ 0 by positivity])
    linarith [show K * (η_disc / 2 + 1 / (8 * η_disc * (N : ℝ))) =
      K * (η_disc / 2) + K * (1 / (8 * η_disc * (N : ℝ))) by ring]
  let C_tr : ℝ := (1 + M * Real.exp M) * M ^ 2 +
    (1 + M * Real.exp M) ^ 2 * M ^ 2 + (1 + M * Real.exp M) * M ^ 2 + 1
  have hC_tr_pos : 0 < C_tr := by dsimp [C_tr]; positivity
  obtain ⟨J₀, hJ₀_all⟩ := Metric.tendsto_atTop.mp
    ((Real.summable_pow_div_factorial (2 * M)).tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1))
    (ε / (3 * C_tr)) (div_pos hε (by positivity))
  have hJ₀ := hJ₀_all J₀ le_rfl; let J : ℕ := J₀ + 2
  have hJ_rem : C_tr * ((2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ)) < ε / 3 := by
    have hJ₀' : (2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ) < ε / (3 * C_tr) := by
      have habs : |((2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ))| < ε / (3 * C_tr) := by
        simpa only [Function.comp_apply, Real.dist_eq, sub_zero] using hJ₀
      rwa [abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (Nat.cast_nonneg _))] at habs
    exact (mul_lt_mul_of_pos_left hJ₀' hC_tr_pos).trans_eq (by field_simp [hC_tr_pos.ne'])
  let Idx := Σ n : Fin J, (Fin (n.1 + 1) → Fin m); let p : ℕ := Fintype.card Idx
  let eIdx : Fin p ≃ Idx := (Fintype.equivFin Idx).symm
  have hp_pos : 0 < p :=
    @Fintype.card_pos Idx _ ⟨⟨⟨0, by dsimp [J]; omega⟩, fun _ ↦ ⟨0, by dsimp [m]; omega⟩⟩⟩
  obtain ⟨D, hbr_len, htr_len, hD_approx⟩ := exists_c1_separable_mvPoly_deepONet hp_pos
    (fun k ↦ neumannBranchPoly (eIdx k).1.1 (eIdx k).2)
    (fun k ↦ neumannTrunkBasis N (eIdx k).1.1 (eIdx k).2)
    (fun k ↦ continuousOn_neumannTrunkBasis N (eIdx k).1.1 (eIdx k).2) (δ := ε / 3) (by positivity)
  refine ⟨m, p, sensors, D, hbr_len, htr_len, fun α hα α₁ hα₁ x hx ↦ ?_⟩
  let u_vec := DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
    (fun z ↦ extend01 α (z 0))
  let w_vec := DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
    (fun z ↦ extend01 α₁ (z 0))
  have hu_eq : u_vec = fun j ↦ α (sensors j) := funext fun j ↦ by
    simp [u_vec, DeepOperator.scalarSensorEncode_apply, (sensors j).2]
  have hw_eq : w_vec = fun j ↦ α₁ (sensors j) := funext fun j ↦ by
    simp [w_vec, DeepOperator.scalarSensorEncode_apply, (sensors j).2]
  have hu_bdd : ∀ j, |u_vec j| ≤ M := fun j ↦ hu_eq ▸ (mem_lipBoundedSet01_iff.mp hα).1 (sensors j)
  have hw_bdd : ∀ j, |w_vec j| ≤ M := fun j ↦ hw_eq ▸ (mem_lipBoundedSet01_iff.mp hα₁).1 (sensors j)
  let β_u := bernsteinVec N u_vec; let β_w := bernsteinVec N w_vec
  have hβ_cont : ∀ v : Fin (N + 1) → ℝ, ContinuousOn (bernsteinVec N v) (Icc (0 : ℝ) 1) :=
    fun v ↦ (continuous_sum_finset _ fun j _ ↦
      continuous_const.mul (bernsteinPolynomial ℝ N j.1).continuous).continuousOn
  have hβu_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β_u y| ≤ M := fun _ hy ↦ abs_bernsteinVec_le hu_bdd hy
  have hβw_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |β_w y| ≤ M := fun _ hy ↦ abs_bernsteinVec_le hw_bdd hy
  have hα_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α y| ≤ M := fun y hy ↦ by
    rw [extend01_of_mem α hy]; exact (mem_lipBoundedSet01_iff.mp hα).1 ⟨y, hy⟩
  have hα₁_bdd : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α₁ y| ≤ M := fun y hy ↦ by
    rw [extend01_of_mem α₁ hy]; exact (mem_lipBoundedSet01_iff.mp hα₁).1 ⟨y, hy⟩
  have herr_disc : |exactKernelOp (extend01 α) x - exactKernelOp β_u x| +
      |kernelDerivOp (extend01 α) (extend01 α₁) x - kernelDerivOp β_u β_w x| < ε / 3 := by
    have hdu : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α y - β_u y| ≤ δ_disc := fun y hy ↦ by
      simpa only [β_u, hu_eq] using hdisc_pt hα y hy
    have hdw : ∀ y ∈ Icc (0 : ℝ) 1, |extend01 α₁ y - β_w y| ≤ δ_disc := fun y hy ↦ by
      simpa only [β_w, hw_eq] using hdisc_pt hα₁ y hy
    have he1 := abs_exactKernelOp_sub_le (continuousOn_extend01 α) (hβ_cont _) hM hα_bdd hβu_bdd
      hdu hx
    have he2 := abs_kernelDerivOp_sub_le (continuousOn_extend01 α) (hβ_cont _)
      (continuousOn_extend01 α₁) (hβ_cont _) hM hα_bdd hβu_bdd hα₁_bdd hβw_bdd hdu hdw hx
    have hsum_le := (add_le_add he1 he2).trans_eq (show _ = δ_disc * L_disc by dsimp [L_disc]; ring)
    have hval : δ_disc * L_disc = ε / 6 := by dsimp [δ_disc]; field_simp [hL_disc_pos.ne']
    linarith
  have herr_trunc : |exactKernelOp β_u x - neumannPartialSum β_u J x| +
      |kernelDerivOp β_u β_w x - neumannDerivPartialSum β_u β_w J x| < ε / 3 := by
    have ht1 : |neumannPartialSum β_u (J₀ + 2) x - exactKernelOp β_u x| ≤
        (1 + M * Real.exp M) * M ^ 2 * ((2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ)) := by
      refine (abs_neumannPartialSum_sub_exactKernelOp_le (hβ_cont _) hM hβu_bdd (J₀ + 1) hx).trans
        ?_
      have hpow : M ^ (J₀ + 3) ≤ M ^ 2 * (2 * M) ^ (J₀ + 1) := by
        rw [show J₀ + 3 = 2 + (J₀ + 1) by omega, pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM (by linarith) (J₀ + 1)) (sq_nonneg M)
      have hdiv : M ^ (J₀ + 3) / ((J₀ + 2)! : ℝ) ≤
          M ^ 2 * ((2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div₀ (by positivity) hpow
          (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
      exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans_eq (by ring)
    have ht2 := abs_neumannDerivPartialSum_sub_kernelDerivOp_le (hβ_cont _) (hβ_cont _) hM
      hβu_bdd hβw_bdd J₀ hx
    rw [abs_sub_comm (exactKernelOp β_u x), abs_sub_comm (kernelDerivOp β_u β_w x)]
    have hle : |neumannPartialSum β_u J x - exactKernelOp β_u x| +
        |neumannDerivPartialSum β_u β_w J x - kernelDerivOp β_u β_w x| ≤
        C_tr * ((2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ)) := by
      refine (add_le_add ht1 ht2).trans ?_
      have hnn : 0 ≤ (2 * M) ^ (J₀ + 1) / ((J₀ + 1)! : ℝ) := by positivity
      dsimp [C_tr]; nlinarith
    exact hle.trans_lt hJ_rem
  have hS_eq : neumannPartialSum β_u J x = ∑ k : Fin p,
      MvPolynomial.eval u_vec (neumannBranchPoly (eIdx k).1.1 (eIdx k).2) *
        neumannTrunkBasis N (eIdx k).1.1 (eIdx k).2 x := by
    rw [neumannPartialSum, ← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun n _ ↦
      kernelNeumannTerm_bernsteinVec_eq_sum N u_vec n.1 hx).trans ?_
    exact ((eIdx.sum_comp fun q : Idx ↦ MvPolynomial.eval u_vec (neumannBranchPoly q.1.1 q.2) *
      neumannTrunkBasis N q.1.1 q.2 x).trans (Fintype.sum_sigma ..)).symm
  have hD_eq : neumannDerivPartialSum β_u β_w J x = ∑ k : Fin p,
      (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (neumannBranchPoly (eIdx k).1.1 (eIdx k).2))
        (WithLp.toLp 2 u_vec) (WithLp.toLp 2 w_vec)) *
        neumannTrunkBasis N (eIdx k).1.1 (eIdx k).2 x := by
    rw [neumannDerivPartialSum, ← Fin.sum_univ_eq_sum_range]
    refine (Finset.sum_congr rfl fun n _ ↦
      kernelNeumannDerivTerm_bernsteinVec_eq_sum N u_vec w_vec n.1 hx).trans ?_
    exact ((eIdx.sum_comp fun q : Idx ↦ (fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
          MvPolynomial.eval v.ofLp (neumannBranchPoly q.1.1 q.2))
        (WithLp.toLp 2 u_vec) (WithLp.toLp 2 w_vec)) *
      neumannTrunkBasis N q.1.1 q.2 x).trans (Fintype.sum_sigma ..)).symm
  have herr_nn := hD_approx u_vec w_vec hu_bdd hw_bdd x hx
  rw [← hS_eq, ← hD_eq] at herr_nn
  set D_val := D.evalScalar Real.tanh u_vec (toEuclid1 x)
  set D_der := fderiv ℝ (fun v : EuclideanSpace ℝ (Fin m) ↦
    D.evalScalar Real.tanh v.ofLp (toEuclid1 x)) (WithLp.toLp 2 u_vec) (WithLp.toLp 2 w_vec)
  have htri1 := abs_sub_le (exactKernelOp (extend01 α) x) (exactKernelOp β_u x) D_val
  have htri2 := abs_sub_le (exactKernelOp β_u x) (neumannPartialSum β_u J x) D_val
  have htri3 :=
    abs_sub_le (kernelDerivOp (extend01 α) (extend01 α₁) x) (kernelDerivOp β_u β_w x) D_der
  have htri4 :=
    abs_sub_le (kernelDerivOp β_u β_w x) (neumannDerivPartialSum β_u β_w J x) D_der
  change |exactKernelOp (extend01 α) x - D_val| +
    |kernelDerivOp (extend01 α) (extend01 α₁) x - D_der| < ε
  linarith

end C1DeepONetKernelApprox

end Papers.arxiv_2401_07862
