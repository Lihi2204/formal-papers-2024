module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Horning, Adam R. Gerlach, "A family
   of high-order accurate contour integral methods for strongly continuous semigroups",
   arXiv:2408.07691, https://arxiv.org/abs/2408.07691. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_07691.SimpleQuadrature
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.NegativeHalfAsymptotics

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# High-Order Contour Integral Schemes, Asymptotics, Parameter Selection, and Residual Bounds

This module formalizes the $m$th-order rational regularizer $r(z) = (2\delta - z)^{-m}$, the
high-order trapezoidal approximation (`highOrderTrapezoidalApprox`, Eq. (12)), the explicit
discretization and truncation error bounds (`high_order_trap_rule_error`, Theorem 3), the
coincidence with Theorem 2 at $a = \delta, m = 2$ (`trap_rule_bounds_eq_at_order_two`), the
large-$N$ truncation asymptotics (`asymptotic_truncation_bound`, Eq. (13)), the closed-form
parameter selection formulas (`chooseStepSize`, `chooseTruncationNodes`,
`choose_parameters_uniform_error_le`, Eqs. (14)--(15)), and the *a posteriori* resolvent residual
error bounds (`residual_error_bound`, `residual_error_bound_contraction`, Eq. (16)).

## Main declarations

* `Papers.arxiv_2408_07691.highOrderRegularizer`,
  `Papers.arxiv_2408_07691.highOrderRegularizerInvOp`: $r(z) = (2\delta - z)^{-m}$ and
  $r(A)^{-1} = (2\delta - A)^m$ on $D(A^m)$.
* `Papers.arxiv_2408_07691.highOrderTrapezoidalApprox`: $(2N + 1)$-node $m$th-order trapezoidal
  approximation on $\mathrm{Re}\,z = \delta$ with spacing $h$.
* `Papers.arxiv_2408_07691.high_order_trap_rule_error`: explicit discretization and truncation
  error bounds for any integer order $m \ge 2$ and $x \in D(A^m)$ (Theorem 3).
* `Papers.arxiv_2408_07691.trap_rule_bounds_eq_at_order_two`: exact equivalence of Theorem 2 at
  $a = \delta$ and Theorem 3 at $m = 2$.
* `Papers.arxiv_2408_07691.asymptotic_truncation_bound`: $\mathcal{O}(N^{-(m-1)})$ upper bound
  and large-$N$ asymptotic ratio limit $1$ for the truncation bound (Equation (13)).
* `Papers.arxiv_2408_07691.chooseStepSize`, `Papers.arxiv_2408_07691.chooseTruncationNodes`,
  `Papers.arxiv_2408_07691.choose_parameters_uniform_error_le`: automatic parameter selection
  and uniform error guarantee over $t \in (0, T]$ (Equations (14)--(15)).
* `Papers.arxiv_2408_07691.residual_error_bound`,
  `Papers.arxiv_2408_07691.residual_error_bound_contraction`: *a posteriori* resolvent error
  bounds from shifted linear system residuals (Equation (16)).

## Source correspondence

`sn-article.tex` (`arXiv:2408.07691`):
* Section 3.3, Equation (12), Theorem 3: `highOrderRegularizer`, `highOrderRegularizerInvOp`,
  `highOrderTrapezoidalApprox`, `highOrderDiscretizationError`, `highOrderTruncationError`,
  `highOrderDiscretizationBound`, `highOrderTruncationBound`, `high_order_trap_rule_error`.
* Section 3.3, Equation (13) & order-2 equivalence:
  `trap_rule_bounds_eq_at_order_two`, `asymptotic_truncation_bound`.
* Section 3.3, Equations (14)--(15):
  `chooseStepSize`, `chooseTruncationNodes`, `choose_parameters_uniform_error_le`.
* Section 4, Equation (16): `residual_error_bound`,
  `residual_error_bound_contraction`.

## Formalization Notes

See `README.md#formalization-notes` regarding Equation (16),
where the semigroup growth constant $M \ge 1$ from Theorem 1(b) is omitted in the printed bound
`\|\tilde u_k - u_k\| \le \|r_k\| / \delta` (which holds unconditionally for contraction
semigroups $M = 1$, `residual_error_bound_contraction`, and in general carries the factor $M$,
`residual_error_bound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval
open TauCeti.Semigroups

namespace Papers.arxiv_2408_07691

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) {U : Set ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : DifferentiableOn ℂ (f a) U := hf a (Finset.mem_insert_self a s)
    have h2 : DifferentiableOn ℂ (fun z ↦ ∏ i ∈ s, f i z) U :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : (fun z ↦ ∏ i ∈ insert a s, f i z) = fun z ↦ f a z * ∏ i ∈ s, f i z :=
      funext fun z ↦ Finset.prod_insert ha
    rw [hprod]
    exact h1.mul h2

section HighOrderScheme

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- $m$th-order rational regularizer $r(z) = (2\delta - z)^{-m}$. -/
@[expose] def highOrderRegularizer (m : ℕ) (δ : ℝ) : ℂ → ℂ :=
  poleRegularizer (fun _ : Fin m ↦ ((2 * δ : ℝ) : ℂ))

/-- Operator inverse $r(A)^{-1} = (2\delta - A)^m$ acting on $D(A^m)$. -/
@[expose] def highOrderRegularizerInvOp (A : X →ₗ.[ℂ] X) (m : ℕ) (δ : ℝ)
    (x : A.domainPow m) : X :=
  polePolyInvOp A (fun _ : Fin m ↦ ((2 * δ : ℝ) : ℂ)) x

theorem highOrderRegularizerInvOp_def (A : X →ₗ.[ℂ] X) (m : ℕ) (δ : ℝ)
    (x : A.domainPow m) :
    highOrderRegularizerInvOp A m δ x =
      polePolyInvOp A (fun _ : Fin m ↦ ((2 * δ : ℝ) : ℂ)) x := rfl

/-- $(2N + 1)$-node $m$th-order trapezoidal approximation to $\exp(At)x$ on
$\mathrm{Re}\,z = \delta$ with spacing $h$ (Equation (12)). -/
def highOrderTrapezoidalApprox (A : X →ₗ.[ℂ] X) (m : ℕ) (δ h : ℝ) (N : ℕ) (t : ℝ)
    (x : A.domainPow m) : X :=
  ((h / (2 * Real.pi) : ℝ)) •
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      regBromwichIntegrand A (highOrderRegularizer m δ) t (highOrderRegularizerInvOp A m δ x)
        ((δ : ℂ) + ((h * (k : ℝ) : ℝ) : ℂ) * Complex.I)

/-- Infinite trapezoidal quadrature series $S_h(t; \delta)$ for $r(z) = (2\delta - z)^{-m}$. -/
def highOrderInfiniteTrapSum (A : X →ₗ.[ℂ] X) (m : ℕ) (δ h t : ℝ)
    (x : A.domainPow m) : X :=
  (h : ℂ) •
    ∑' k : ℤ,
      regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t
        (highOrderRegularizerInvOp A m δ x) ((h * (k : ℝ) : ℝ) : ℂ)

/-- Discretization error $\|K(t)x - S_h(t; \delta)\|$ of the $m$th-order scheme. -/
def highOrderDiscretizationError (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (m : ℕ) (δ h t : ℝ)
    (x : (S.complexGenerator hS).domainPow m) : ℝ :=
  ‖S.realOperator t (x : X) - highOrderInfiniteTrapSum (S.complexGenerator hS) m δ h t x‖

/-- Truncation error $\|S_h(t; \delta) - S_h^N(t; \delta)\|$ of the $m$th-order scheme. -/
def highOrderTruncationError (A : X →ₗ.[ℂ] X) (m : ℕ) (δ h : ℝ) (N : ℕ)
    (t : ℝ) (x : A.domainPow m) : ℝ :=
  ‖highOrderInfiniteTrapSum A m δ h t x - highOrderTrapezoidalApprox A m δ h N t x‖

/-- Closed-form discretization error bound from Theorem 3. -/
def highOrderDiscretizationBound (M : ℝ) (m : ℕ) (δ h t normY : ℝ) : ℝ :=
  (M * Real.exp (3 * δ * t / 2) / (δ ^ m * (Real.exp (δ * Real.pi / h) - 1))) *
    (2 ^ (m + 1) * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
      (Real.pi * Real.Gamma ((m : ℝ) / 2))) * normY

/-- Closed-form hypergeometric truncation error bound from Theorem 3. -/
def highOrderTruncationBound (M : ℝ) (m : ℕ) (δ h : ℝ) (N : ℕ) (t normY : ℝ) : ℝ :=
  (M * Real.exp (δ * t) / δ ^ m) *
    (Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.pi * Real.Gamma ((m : ℝ) / 2)) -
      (h * (N : ℝ) / (Real.pi * δ)) *
        Real.pfaffHypergeometric (1 / 2) ((m : ℝ) / 2) (3 / 2)
          (-((h * (N : ℝ) / δ) ^ 2))) * normY

private lemma norm_highOrderRegularizer_vert (m : ℕ) (δ u v : ℝ) :
    ‖highOrderRegularizer m δ (((δ - u : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ =
      (((δ + u) ^ 2 + v ^ 2) ^ (-((m : ℝ) / 2))) := by
  rw [highOrderRegularizer, poleRegularizer_const, norm_pow, norm_inv]
  have hsq : ‖((2 * δ : ℝ) : ℂ) - (((δ - u : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
      (δ + u) ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, ofReal_re, add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, sub_im, zero_sub, add_im, zero_add, mul_im]
    ring
  have hnorm : ‖((2 * δ : ℝ) : ℂ) - (((δ - u : ℝ) : ℂ) + (v : ℂ) * Complex.I)‖ =
      ((δ + u) ^ 2 + v ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hnorm, inv_pow, ← Real.rpow_natCast _ m, ← Real.rpow_mul (by positivity),
    ← Real.rpow_neg (by positivity)]
  congr 1
  ring

/-- **High-order trapezoidal error bounds** (Theorem 3 of Horning--Gerlach): for any integer
order $m \ge 2$ (covering both all even
integers $m \ge 2$ and odd integers $m \ge 3$), $\delta > 0$, $h > 0$, $t > 0$,
$N \in \mathbb{N}$, and $x \in D(A^m)$:
$$E_{\rm D} \le \frac{M e^{3\delta t/2}}{\delta^m (e^{\delta\pi/h} - 1)}
\left[\frac{2^{m+1}\Gamma(3/2)\Gamma((m-1)/2)}{\pi\Gamma(m/2)}\right] \|(2\delta - A)^m x\|,$$
$$E_{\rm T} \le \frac{M e^{\delta t}}{\delta^m}
\left[\frac{\Gamma(3/2)\Gamma((m-1)/2)}{\pi\Gamma(m/2)} -
\frac{hN}{\pi\delta}\,{}_2F_1\!\left(\frac{1}{2}, \frac{m}{2}; \frac{3}{2};
-\left(\frac{hN}{\delta}\right)^2\right)\right] \|(2\delta - A)^m x\|.$$ -/
theorem high_order_trap_rule_error [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {m : ℕ} (hm : 2 ≤ m) {δ h t : ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (ht : 0 < t) (N : ℕ)
    (x : (S.complexGenerator hS).domainPow m) :
    highOrderDiscretizationError S hS m δ h t x ≤
        highOrderDiscretizationBound M m δ h t
          ‖highOrderRegularizerInvOp (S.complexGenerator hS) m δ x‖ ∧
      highOrderTruncationError (S.complexGenerator hS) m δ h N t x ≤
        highOrderTruncationBound M m δ h N t
          ‖highOrderRegularizerInvOp (S.complexGenerator hS) m δ x‖ ∧
      ‖S.realOperator t (x : X) -
          highOrderTrapezoidalApprox (S.complexGenerator hS) m δ h N t x‖ ≤
        highOrderDiscretizationError S hS m δ h t x +
          highOrderTruncationError (S.complexGenerator hS) m δ h N t x := by
  let A := S.complexGenerator hS
  let y := highOrderRegularizerInvOp A m δ x
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hM0 : 0 ≤ M := le_trans zero_le_one hb.one_le
  have hΓ_num_pos : 0 < Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) :=
    mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith))
  have hΓ_den_pos : 0 < Real.Gamma ((m : ℝ) / 2) :=
    Real.Gamma_pos_of_pos (by linarith)
  let C_r : ℝ :=
    2 ^ m * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
      (δ ^ (m - 1) * Real.Gamma ((m : ℝ) / 2))
  have hCr_nonneg : 0 ≤ C_r := by positivity
  -- 1. Uniform strip holomorphy and L¹ bound on |Im w| < δ / 2
  have hr_diff : DifferentiableOn ℂ (highOrderRegularizer m δ)
      {z : ℂ | δ / 2 < z.re ∧ z.re < 3 * δ / 2} := by
    dsimp [highOrderRegularizer]
    refine differentiableOn_finset_prod Finset.univ _ fun _ _ ↦ ?_
    refine ((differentiable_const _).sub differentiable_id).differentiableOn.inv fun z hz heq ↦ ?_
    have hre := congrArg Complex.re heq
    simp at hre
    linarith [hz.2]
  have hr_int : ∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2),
      Integrable
        (fun s : ℝ ↦ highOrderRegularizer m δ (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) := by
    intro b hb_mem
    have hδb_pos : 0 < δ + b := by linarith [hb_mem.1]
    have hcont : Continuous
        (fun s : ℝ ↦ highOrderRegularizer m δ (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) := by
      have h_eq : (fun s : ℝ ↦ highOrderRegularizer m δ (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)) =
          fun s : ℝ ↦ (((2 * δ : ℝ) : ℂ) - (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I))⁻¹ ^ m := by
        ext s; rw [highOrderRegularizer, poleRegularizer_const]
      rw [h_eq]
      refine ((continuous_const.sub (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).inv₀ fun s heq ↦ ?_).pow m
      have hre := congrArg Complex.re heq; simp at hre; linarith
    refine ((integrable_inv_one_add_sq.comp_div hδb_pos.ne').const_mul
        ((δ + b) ^ (-(m : ℝ)))).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ ?_)
    rw [norm_highOrderRegularizer_vert]
    have hsq_ge : (δ + b) ^ 2 * (1 + (s / (δ + b)) ^ 2) = (δ + b) ^ 2 + s ^ 2 := by
      field_simp [hδb_pos.ne']
    rw [← hsq_ge, Real.mul_rpow (by positivity) (by positivity)]
    have h1 : ((δ + b) ^ 2) ^ (-((m : ℝ) / 2)) = (δ + b) ^ (-(m : ℝ)) := by
      rw [← Real.rpow_natCast (δ + b) 2, ← Real.rpow_mul hδb_pos.le]
      congr 1; ring
    have h2 : (1 + (s / (δ + b)) ^ 2) ^ (-((m : ℝ) / 2)) ≤
        (1 + (s / (δ + b)) ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (s / (δ + b))]) ?_
      have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hr_L1 : ∀ b ∈ Set.Ioo (-(δ / 2)) (δ / 2),
      ∫ s : ℝ, ‖highOrderRegularizer m δ (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖ ≤ C_r := by
    intro b hb_mem
    have hδb_pos : 0 < δ + b := by linarith [hb_mem.1]
    have hδb_half : δ / 2 ≤ δ + b := by linarith [hb_mem.1]
    have heq : (fun s : ℝ ↦ ‖highOrderRegularizer m δ (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)‖) =
        fun s : ℝ ↦ ((δ + b) ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2)) := by
      ext s; exact norm_highOrderRegularizer_vert m δ b s
    rw [heq, Real.integral_rpow_add_sq_rpow_neg_half hm_real hδb_pos]
    have hpow_le : (δ / 2) ^ ((m : ℝ) - 1) ≤ (δ + b) ^ ((m : ℝ) - 1) :=
      Real.rpow_le_rpow (by positivity) hδb_half (by linarith)
    calc 2 * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
          ((δ + b) ^ ((m : ℝ) - 1) * Real.Gamma ((m : ℝ) / 2))
        ≤ 2 * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
            ((δ / 2) ^ ((m : ℝ) - 1) * Real.Gamma ((m : ℝ) / 2)) := by
          gcongr
      _ = C_r := by
          dsimp [C_r]
          have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hsub, Real.rpow_natCast, div_pow]
          have h2ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
          have hδne : δ ^ (m - 1) ≠ 0 := by positivity
          field_simp [h2ne, hδne, hΓ_den_pos.ne']
          have h2pow : 2 * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
            conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          rw [← h2pow]
          ring
  obtain ⟨hf_diff, hf_int, hf_L1⟩ := uniform_int_bound S hS hb hδ ht.le
    (highOrderRegularizer m δ) hr_diff hr_int hr_L1 y
  have hf_decay : ∀ b₀ ∈ Set.Ioo 0 (δ / 2), ∀ ε > 0, ∃ R : ℝ,
      ∀ s : ℝ, R ≤ |s| → ∀ b ∈ Set.Icc (-b₀) b₀,
        ‖regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
          ((s : ℂ) + (b : ℂ) * Complex.I)‖ ≤ ε := by
    intro b₀ hb₀ ε hε
    let K₀ : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (t * (δ + b₀)) * ((M / (δ - b₀)) * ‖y‖))
    have hδb₀_pos : 0 < δ - b₀ := by linarith [hb₀.2]
    have hK₀_nonneg : 0 ≤ K₀ := by positivity
    refine ⟨Real.sqrt (K₀ / ε) + 1, fun s hs b hb_cc ↦ ?_⟩
    have hs_ge1 : 1 ≤ |s| := by linarith [Real.sqrt_nonneg (K₀ / ε)]
    have hs_pos : 0 < |s| := lt_of_lt_of_le zero_lt_one hs_ge1
    have hsq_gt : K₀ / ε < s ^ 2 := by
      have h1 : Real.sqrt (K₀ / ε) < |s| := by linarith
      have h2 : (Real.sqrt (K₀ / ε)) ^ 2 < |s| ^ 2 :=
        pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (div_nonneg hK₀_nonneg hε.le), sq_abs] at h2
    have hK₀_le : K₀ ≤ ε * s ^ 2 := by
      have h' : K₀ < s ^ 2 * ε := (div_lt_iff₀ hε).mp hsq_gt
      linarith
    have h_shift : (δ : ℂ) + Complex.I * ((s : ℂ) + (b : ℂ) * Complex.I) =
        ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp; ring
    simp only [regBromwichStripIntegrand_apply, regBromwichIntegrand_apply]
    rw [h_shift, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_smul, norm_smul,
      Complex.norm_exp,
      show ((t : ℂ) * (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)).re = t * (δ - b) by simp,
      norm_highOrderRegularizer_vert]
    have hres_le : ‖A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y‖ ≤
        (M / (δ - b₀)) * ‖y‖ := by
      have hδb_ge : δ - b₀ ≤ δ - b := by linarith [hb_cc.2]
      refine (A.resolvent _).le_of_opNorm_le ?_ y
      have h1 := S.norm_resolvent_complexGenerator_le hS hb
        (lambda := ((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I)
        (by simpa using hδb₀_pos.trans_le hδb_ge)
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, sub_zero] at h1
      exact h1.trans (div_le_div_of_nonneg_left hM0 hδb₀_pos hδb_ge)
    have hexp_le : Real.exp (t * (δ - b)) ≤ Real.exp (t * (δ + b₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hb_cc.1]) ht.le)
    have hpow_le : (((δ + b) ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2))) ≤ (s ^ 2)⁻¹ := by
      have h1 : (((δ + b) ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2))) ≤
          ((s ^ 2) ^ (-((m : ℝ) / 2))) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (abs_pos.mp hs_pos))
          (by linarith [sq_nonneg (δ + b)]) (by linarith)
      have h2 : (s ^ 2) ^ (-((m : ℝ) / 2)) = |s| ^ (-(m : ℝ)) := by
        rw [← sq_abs s, ← Real.rpow_natCast |s| 2, ← Real.rpow_mul (abs_nonneg s)]
        congr 1; ring
      have h3 : |s| ^ (-(m : ℝ)) ≤ |s| ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs_ge1
          (by exact_mod_cast (by omega : -(m : ℤ) ≤ -2))
      rw [h2] at h1
      refine (h1.trans h3).trans_eq ?_
      rw [Real.rpow_neg (abs_nonneg s), Real.rpow_two, sq_abs]
    calc (2 * Real.pi)⁻¹ *
          ((((δ + b) ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2))) *
            (Real.exp (t * (δ - b)) * ‖A.resolvent (((δ - b : ℝ) : ℂ) + (s : ℂ) * Complex.I) y‖))
        ≤ (2 * Real.pi)⁻¹ *
            ((s ^ 2)⁻¹ * (Real.exp (t * (δ + b₀)) * ((M / (δ - b₀)) * ‖y‖))) := by
          gcongr
      _ = K₀ * (s ^ 2)⁻¹ := by dsimp [K₀]; ring
      _ ≤ (ε * s ^ 2) * (s ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hK₀_le (by positivity)
      _ = ε := mul_inv_cancel_right₀ (sq_pos_of_ne_zero (abs_pos.mp hs_pos)).ne' ε
  have h_inv_id : regBromwichIntegral A (highOrderRegularizer m δ) δ t y =
      S.realOperator t (x : X) :=
    regBromwichIntegral_poleRegularizer_eq_realOperator S hS hb hδ ht hm
      (fun _ : Fin m ↦ ((2 * δ : ℝ) : ℂ)) (fun _ ↦ by simp; linarith) x
  have h_disc : highOrderDiscretizationError S hS m δ h t x ≤
      highOrderDiscretizationBound M m δ h t ‖y‖ := by
    dsimp [highOrderDiscretizationError, highOrderInfiniteTrapSum]
    rw [← h_inv_id, regBromwichIntegral_eq_integral_strip]
    have h_quad := Approximation.banach_integral_sub_tsum_le_of_strip (by positivity : 0 < δ / 2)
      hh hf_diff hf_int hf_L1 hf_decay
    refine h_quad.trans_eq ?_
    have h2d : 2 * Real.pi * (δ / 2) / h = δ * Real.pi / h := by ring
    rw [h2d]
    dsimp [highOrderDiscretizationBound, C_r]
    have hδ_pow : δ ^ m = δ * δ ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hδ_pow, pow_succ']
    have hδne : δ ≠ 0 := hδ.ne'
    have hδm1 : δ ^ (m - 1) ≠ 0 := by positivity
    field_simp [hδne, hδm1, Real.pi_ne_zero, hΓ_den_pos.ne']
  -- 2. Truncation error bound via hypergeometric tail integral
  let C_T : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (δ * t) * ((M / δ) * ‖y‖))
  have hC_T_nonneg : 0 ≤ C_T := by positivity
  let φ : ℝ → ℝ := fun s ↦ (δ ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2))
  have hφ_cont : Continuous φ :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const fun s ↦
      Or.inl (ne_of_gt (by positivity : 0 < δ ^ 2 + s ^ 2))
  have hφ_nonneg : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ Real.rpow_nonneg (by positivity) _
  have hφ_even : ∀ s : ℝ, φ (-s) = φ s := fun s ↦ by dsimp [φ]; ring
  have hφ_anti : AntitoneOn φ (Set.Ici 0) := by
    intro u hu v hv huv
    dsimp [φ]
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith [mem_Ici.mp hu, mem_Ici.mp hv]) (by linarith)
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    have hfull : Integrable φ := by
      have h0 := (hr_int 0 ⟨by linarith, by positivity⟩).norm
      refine h0.congr (Eventually.of_forall fun s ↦ ?_)
      dsimp only [φ]
      have hnorm := norm_highOrderRegularizer_vert m δ 0 s
      rw [hnorm, add_zero]
    exact hfull.integrableOn
  obtain ⟨hφ_sum, hφ_tail⟩ :=
    even_antitone_tsum_tail_le hφ_cont hφ_nonneg hφ_even hφ_anti hφ_int hh N
  have h_pt_slice : ∀ s : ℝ,
      ‖regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y (s : ℂ)‖ ≤ C_T * φ s := by
    intro s
    rw [regBromwichStripIntegrand_ofReal]
    simp only [regBromwichIntegrand_apply]
    dsimp only [φ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_smul, norm_smul,
      Complex.norm_exp, show ((t : ℂ) * ((δ : ℂ) + (s : ℂ) * Complex.I)).re = t * δ by simp,
      mul_comm t δ]
    have h_norm_r : ‖highOrderRegularizer m δ ((δ : ℂ) + (s : ℂ) * Complex.I)‖ =
        (δ ^ 2 + s ^ 2) ^ (-((m : ℝ) / 2)) := by
      simpa [sub_zero] using norm_highOrderRegularizer_vert m δ 0 s
    rw [h_norm_r]
    have hres_le : ‖A.resolvent ((δ : ℂ) + (s : ℂ) * Complex.I) y‖ ≤ (M / δ) * ‖y‖ := by
      refine (A.resolvent _).le_of_opNorm_le ?_ y
      simpa using S.norm_resolvent_complexGenerator_le hS hb
        (lambda := (δ : ℂ) + (s : ℂ) * Complex.I) (by simpa using hδ)
    have h1 := mul_le_mul_of_nonneg_left hres_le (Real.exp_pos (δ * t)).le
    have h2 := mul_le_mul_of_nonneg_left h1
      (Real.rpow_nonneg (by positivity : 0 ≤ δ ^ 2 + s ^ 2) (-((m : ℝ) / 2)))
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 * Real.pi)⁻¹)
    refine h3.trans_eq ?_
    dsimp [C_T]; ring
  have h_summable_X : Summable (fun k : ℤ ↦
      regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y ((h * (k : ℝ) : ℝ) : ℂ)) :=
    Summable.of_norm_bounded (Summable.mul_left C_T hφ_sum) fun k ↦ h_pt_slice (h * (k : ℝ))
  have h_trunc : highOrderTruncationError A m δ h N t x ≤
      highOrderTruncationBound M m δ h N t ‖y‖ := by
    dsimp [highOrderTruncationError, highOrderInfiniteTrapSum, highOrderTrapezoidalApprox]
    have h_fin_eq : ((h / (2 * Real.pi) : ℝ)) •
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          regBromwichIntegrand A (highOrderRegularizer m δ) t y
            ((δ : ℂ) + ((h * (k : ℝ) : ℝ) : ℂ) * Complex.I) =
        (h : ℂ) • ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ) := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [regBromwichStripIntegrand_ofReal, Complex.coe_smul, smul_smul]
      congr 1
    rw [h_fin_eq, Complex.coe_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    have h_diff_norm :
        ‖(∑' k : ℤ, regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ)‖ ≤
        C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))) := by
      have h_lhs_eq :
          (∑' k : ℤ, regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ) =
          ∑' k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ),
            regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
              ((h * ((k : ℤ) : ℝ) : ℝ) : ℂ) :=
        sub_eq_of_eq_add' (h_summable_X.sum_add_tsum_compl).symm
      have h_real_sum : Summable (fun k : ℤ ↦ C_T * φ (h * (k : ℝ))) :=
        Summable.mul_left C_T hφ_sum
      have h_rhs_eq :
          C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ))) =
          ∑' k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ),
            C_T * φ (h * ((k : ℤ) : ℝ)) := by
        rw [mul_sub, ← Summable.tsum_mul_left C_T hφ_sum, Finset.mul_sum]
        exact sub_eq_of_eq_add' (h_real_sum.sum_add_tsum_compl).symm
      rw [h_lhs_eq, h_rhs_eq]
      have h_sub_rhs : Summable (fun k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ) ↦
          C_T * φ (h * ((k : ℤ) : ℝ))) :=
        h_real_sum.subtype _
      have h_sub_norm : Summable (fun k : ↥((Finset.Icc (-(N : ℤ)) (N : ℤ) : Set ℤ)ᶜ) ↦
          ‖regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
            ((h * ((k : ℤ) : ℝ) : ℝ) : ℂ)‖) :=
        h_sub_rhs.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun k ↦ h_pt_slice (h * ((k : ℤ) : ℝ)))
      exact (norm_tsum_le_tsum_norm h_sub_norm).trans
        (h_sub_norm.tsum_le_tsum (fun k ↦ h_pt_slice (h * ((k : ℤ) : ℝ))) h_sub_rhs)
    calc h * ‖(∑' k : ℤ, regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
            ((h * (k : ℝ) : ℝ) : ℂ)) -
          ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            regBromwichStripIntegrand A (highOrderRegularizer m δ) δ t y
              ((h * (k : ℝ) : ℝ) : ℂ)‖
        ≤ h * (C_T * ((∑' k : ℤ, φ (h * (k : ℝ))) -
            ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ (h * (k : ℝ)))) :=
          mul_le_mul_of_nonneg_left h_diff_norm hh.le
      _ ≤ h * (C_T * ((2 / h) * ∫ s in Set.Ioi (h * (N : ℝ)), φ s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ_tail hC_T_nonneg) hh.le
      _ = highOrderTruncationBound M m δ h N t ‖y‖ := by
          dsimp [φ]
          rw [Real.integral_Ioi_from_rpow_add_sq_rpow_neg_half hm_real hδ (by positivity)]
          dsimp [C_T, highOrderTruncationBound]
          have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hδ_pow : δ ^ m = δ * δ ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
          rw [hsub, Real.rpow_natCast, hδ_pow]
          have hhne : h ≠ 0 := hh.ne'
          have hδne : δ ≠ 0 := hδ.ne'
          have hδm1 : δ ^ (m - 1) ≠ 0 := by positivity
          field_simp [hhne, hδne, hδm1, Real.pi_ne_zero, hΓ_den_pos.ne']
  refine ⟨h_disc, h_trunc, ?_⟩
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Equivalence at order $m = 2$ with $a = \delta$** (Section 3.3, line 404): when $a = \delta$
in Theorem 2 and $m = 2$ in Theorem 3, the discretization and truncation error bounds coincide
identically. -/
theorem trap_rule_bounds_eq_at_order_two (A : X →ₗ.[ℂ] X) (M δ h t : ℝ) (N : ℕ)
    (x : A.domainPow 2) :
    (M * Real.exp (δ * t) / (δ * δ)) *
        (4 * Real.exp (min δ δ * t / 2) / (Real.exp (min δ δ * Real.pi / h) - 1)) *
        ‖simpleRegularizerInvOp A δ δ x‖ =
      highOrderDiscretizationBound M 2 δ h t ‖highOrderRegularizerInvOp A 2 δ x‖ ∧
    (M * Real.exp (δ * t) / (δ * δ)) *
        (1 / 2 - Real.arctan (h * (N : ℝ) / δ) / Real.pi) *
        ‖simpleRegularizerInvOp A δ δ x‖ =
      highOrderTruncationBound M 2 δ h N t ‖highOrderRegularizerInvOp A 2 δ x‖ := by
  have h_inv_eq : simpleRegularizerInvOp A δ δ x = highOrderRegularizerInvOp A 2 δ x := by
    rw [simpleRegularizerInvOp_def, highOrderRegularizerInvOp_def]
    congr 2; ext k; ring
  have h_gamma : Real.Gamma (3 / 2) * Real.Gamma (1 / 2) /
      (Real.pi * Real.Gamma 1) = 1 / 2 := by
    have h3 : (3 / 2 : ℝ) = 1 / 2 + 1 := by norm_num
    rw [h3, Real.Gamma_add_one (by norm_num), Real.Gamma_one, Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc (1 / 2) * Real.sqrt Real.pi * Real.sqrt Real.pi / (Real.pi * 1)
        = (1 / 2) * (Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.pi := by ring
      _ = (1 / 2) * Real.pi / Real.pi := by rw [hpi]
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rw [h_inv_eq]
  constructor
  · rw [highOrderDiscretizationBound, min_self]
    norm_num only
    have h_mul : 8 * Real.Gamma (3 / 2) * Real.Gamma (1 / 2) / (Real.pi * Real.Gamma 1) = 4 := by
      have h' : 8 * Real.Gamma (3 / 2) * Real.Gamma (1 / 2) / (Real.pi * Real.Gamma 1) =
          8 * (Real.Gamma (3 / 2) * Real.Gamma (1 / 2) / (Real.pi * Real.Gamma 1)) := by ring
      rw [h', h_gamma]
      norm_num
    rw [h_mul]
    have hexp : Real.exp (δ * t) * Real.exp (δ * t / 2) = Real.exp (3 * δ * t / 2) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc M * Real.exp (δ * t) / (δ * δ) *
          (4 * Real.exp (δ * t / 2) / (Real.exp (δ * Real.pi / h) - 1)) *
          ‖highOrderRegularizerInvOp A 2 δ x‖
        = M * (Real.exp (δ * t) * Real.exp (δ * t / 2)) *
            ((δ ^ 2)⁻¹ * (Real.exp (δ * Real.pi / h) - 1)⁻¹) * 4 *
            ‖highOrderRegularizerInvOp A 2 δ x‖ := by
          simp only [div_eq_mul_inv]; ring
      _ = M * (Real.exp (δ * t) * Real.exp (δ * t / 2)) /
            (δ ^ 2 * (Real.exp (δ * Real.pi / h) - 1)) * 4 *
            ‖highOrderRegularizerInvOp A 2 δ x‖ := by
          rw [← mul_inv, mul_comm (δ ^ 2) _, ← div_eq_mul_inv]
      _ = M * Real.exp (3 * δ * t / 2) /
            (δ ^ 2 * (Real.exp (δ * Real.pi / h) - 1)) * 4 *
            ‖highOrderRegularizerInvOp A 2 δ x‖ := by rw [hexp]
  · rw [highOrderTruncationBound]
    norm_num only
    rw [h_gamma, ← Real.pfaffHypergeometric_half_one_three_halves (h * (N : ℝ) / δ)]
    ring

/-- **Asymptotic truncation error bound** (Equation (13)): for any order $m \ge 2$, $\delta >
0$, $h > 0$,
$t \in \mathbb{R}$, $M \ge 0$, and $y \in X$:
1. For every $N \ge 1$, the hypergeometric truncation bound is bounded above by
   $\frac{M e^{\delta t}}{\pi \delta^m} \frac{1}{m - 1}
   \left(\frac{\delta}{h N}\right)^{m - 1} \|y\|$.
2. When $M > 0$ and $\|y\| > 0$, the ratio of the hypergeometric truncation bound to this
   leading-order asymptotic expression tends to $1$ as $N \to \infty$. -/
theorem asymptotic_truncation_bound {M δ h t normY : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ) (hh : 0 < h)
    (hY : 0 ≤ normY) {m : ℕ} (hm : 2 ≤ m) :
    (∀ N : ℕ, 1 ≤ N →
      highOrderTruncationBound M m δ h N t normY ≤
        (M * Real.exp (δ * t) / (Real.pi * δ ^ m)) *
          ((1 / ((m : ℝ) - 1)) * (δ / (h * (N : ℝ))) ^ (m - 1)) * normY) ∧
      (0 < M → 0 < normY →
        Tendsto
          (fun N : ℕ ↦
            highOrderTruncationBound M m δ h N t normY /
              ((M * Real.exp (δ * t) / (Real.pi * δ ^ m)) *
                ((1 / ((m : ℝ) - 1)) * (δ / (h * (N : ℝ))) ^ (m - 1)) * normY))
          atTop (𝓝 1)) := by
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have h_id : ∀ N : ℕ,
      highOrderTruncationBound M m δ h N t normY =
        (M * Real.exp (δ * t) / (Real.pi * δ)) * normY *
          ∫ v in Set.Ioi (h * (N : ℝ)), (δ ^ 2 + v ^ 2) ^ (-((m : ℝ) / 2)) := by
    intro N
    rw [Real.integral_Ioi_from_rpow_add_sq_rpow_neg_half hm_real hδ (by positivity)]
    dsimp [highOrderTruncationBound]
    have hδ_pow : δ ^ m = δ * δ ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hsub, Real.rpow_natCast, hδ_pow]
    have hδne : δ ≠ 0 := hδ.ne'
    have hδm1 : δ ^ (m - 1) ≠ 0 := by positivity
    field_simp [hδne, hδm1, Real.pi_ne_zero]
  have h_asymp_id : ∀ N : ℕ, 1 ≤ N →
      (M * Real.exp (δ * t) / (Real.pi * δ ^ m)) *
          ((1 / ((m : ℝ) - 1)) * (δ / (h * (N : ℝ))) ^ (m - 1)) * normY =
        (M * Real.exp (δ * t) / (Real.pi * δ)) * normY *
          ((1 / δ ^ ((m : ℝ) - 1)) *
            ((1 / ((m : ℝ) - 1)) * (δ / (h * (N : ℝ))) ^ ((m : ℝ) - 1))) := by
    intro N _
    have hδ_pow : δ ^ m = δ * δ ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [hsub, Real.rpow_natCast, Real.rpow_natCast, hδ_pow]
    have hδne : δ ≠ 0 := hδ.ne'
    have hδm1 : δ ^ (m - 1) ≠ 0 := by positivity
    field_simp [hδne, hδm1, Real.pi_ne_zero]
  refine ⟨fun N hN ↦ ?_, fun hM_pos hY_pos ↦ ?_⟩
  · rw [h_id N, h_asymp_id N hN]
    have hN_pos : (0 : ℝ) < h * (N : ℝ) := mul_pos hh (Nat.cast_pos.mpr (by omega))
    exact mul_le_mul_of_nonneg_left
      (Real.integral_Ioi_from_rpow_add_sq_rpow_neg_half_le hm_real hδ hN_pos) (by positivity)
  · have h_tend_real := (Real.tendsto_tail_rpow_add_sq_div_asymptotic hm_real hδ).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hh)
    refine h_tend_real.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    dsimp [Function.comp]
    rw [h_id N, h_asymp_id N hN]
    have hpref : (M * Real.exp (δ * t) / (Real.pi * δ)) * normY ≠ 0 := by positivity
    field_simp [hpref]

/-- Closed-form quadrature step size $h$ (Equation (14)). -/
def chooseStepSize (m : ℕ) (δ T ε normY : ℝ) : ℝ :=
  Real.pi * δ *
    (Real.log (1 + (1 / ε) * (Real.exp (3 * δ * T / 2) / δ ^ m) *
      (2 ^ (m + 1) * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
        (Real.pi * Real.Gamma ((m : ℝ) / 2))) * normY))⁻¹

/-- Closed-form truncation node count $N$ (Equation (15)). -/
def chooseTruncationNodes (m : ℕ) (δ h T ε normY : ℝ) : ℕ :=
  Nat.ceil ((1 / h) *
    ((1 / ε) * (Real.exp (δ * T) / (Real.pi * δ)) * (normY / ((m : ℝ) - 1))) ^
      (1 / ((m : ℝ) - 1)))

/-- **Near-optimal parameter selection guarantee** (Equations (14)--(15)): for any order $m \ge
2$, $\delta > 0$, time horizon $T > 0$, target
tolerance $\varepsilon > 0$, and positive regularizer norm $\mathrm{normY} > 0$, the parameters
$h = \mathrm{chooseStepSize}\,m\,\delta\,T\,\varepsilon\,\mathrm{normY}$ and
$N = \mathrm{chooseTruncationNodes}\,m\,\delta\,h\,T\,\varepsilon\,\mathrm{normY}$ satisfy
$h > 0$, $N \ge 1$, and for every $t \in (0, T]$ both the discretization error bound and the
truncation error bound are at most $M \varepsilon$ (hence total error $\le 2 M \varepsilon$, or
$\le \varepsilon$ when instantiated with tolerance $\varepsilon / (2 M)$). -/
theorem choose_parameters_uniform_error_le {M δ T ε normY : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hT : 0 < T) (hε : 0 < ε) (hY : 0 < normY) {m : ℕ} (hm : 2 ≤ m) :
    let h := chooseStepSize m δ T ε normY
    let N := chooseTruncationNodes m δ h T ε normY
    0 < h ∧ 1 ≤ N ∧
      ∀ t ∈ Set.Ioc 0 T,
        highOrderDiscretizationBound M m δ h t normY ≤ M * ε ∧
          highOrderTruncationBound M m δ h N t normY ≤ M * ε := by
  intro h N
  have _ : (0 : ℝ) < T := hT
  have hm_real : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hΓ_num_pos : 0 < Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) :=
    mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith))
  have hΓ_den_pos : 0 < Real.Gamma ((m : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  let A_h : ℝ := (1 / ε) * (Real.exp (3 * δ * T / 2) / δ ^ m) *
    (2 ^ (m + 1) * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
      (Real.pi * Real.Gamma ((m : ℝ) / 2))) * normY
  have hAh_pos : 0 < A_h := by positivity
  have hlog_pos : 0 < Real.log (1 + A_h) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by
    dsimp [h, chooseStepSize]
    exact mul_pos (by positivity) (inv_pos.mpr hlog_pos)
  let B_N : ℝ := (1 / ε) * (Real.exp (δ * T) / (Real.pi * δ)) * (normY / ((m : ℝ) - 1))
  have hBN_pos : 0 < B_N := by positivity
  have hN_ge1 : 1 ≤ N := by
    dsimp [N, chooseTruncationNodes]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  refine ⟨hh_pos, hN_ge1, fun t ht ↦ ?_⟩
  constructor
  · dsimp [highOrderDiscretizationBound]
    have hexp_arg : δ * Real.pi / h = Real.log (1 + A_h) := by
      dsimp [h, chooseStepSize, A_h]
      field_simp [hδ.ne', Real.pi_ne_zero, hlog_pos.ne']
    rw [hexp_arg, Real.exp_log (by linarith), add_sub_cancel_left]
    have hexp_t : Real.exp (3 * δ * t / 2) ≤ Real.exp (3 * δ * T / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hAh_ne : A_h ≠ 0 := hAh_pos.ne'
    calc (M * Real.exp (3 * δ * t / 2) / (δ ^ m * A_h)) *
          (2 ^ (m + 1) * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
            (Real.pi * Real.Gamma ((m : ℝ) / 2))) * normY
        ≤ (M * Real.exp (3 * δ * T / 2) / (δ ^ m * A_h)) *
            (2 ^ (m + 1) * Real.Gamma (3 / 2) * Real.Gamma (((m : ℝ) - 1) / 2) /
              (Real.pi * Real.Gamma ((m : ℝ) / 2))) * normY := by
          gcongr
      _ = M * ε := by
          dsimp [A_h]
          have hδm : δ ^ m ≠ 0 := by positivity
          field_simp [hδm, hε.ne', Real.pi_ne_zero, hΓ_den_pos.ne', hΓ_num_pos.ne', hY.ne']
  · have h_alg := (asymptotic_truncation_bound (t := t) hM hδ hh_pos hY.le hm).1 N hN_ge1
    refine h_alg.trans ?_
    have hN_real : (1 / h) * B_N ^ (1 / ((m : ℝ) - 1)) ≤ (N : ℝ) :=
      Nat.le_ceil _
    have h_hN : B_N ^ (1 / ((m : ℝ) - 1)) ≤ h * (N : ℝ) := by
      calc B_N ^ (1 / ((m : ℝ) - 1)) = h * ((1 / h) * B_N ^ (1 / ((m : ℝ) - 1))) := by
            field_simp [hh_pos.ne']
        _ ≤ h * (N : ℝ) := mul_le_mul_of_nonneg_left hN_real hh_pos.le
    have hsub : ((m : ℝ) - 1) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have h_pow_ge : B_N ≤ (h * (N : ℝ)) ^ (m - 1) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hBN_pos.le _) h_hN
        (by linarith : 0 ≤ (m : ℝ) - 1)
      rw [← Real.rpow_mul hBN_pos.le, one_div_mul_cancel (by linarith : (m : ℝ) - 1 ≠ 0),
        Real.rpow_one, hsub, Real.rpow_natCast] at h1
      exact h1
    have hexp_t : Real.exp (δ * t) ≤ Real.exp (δ * T) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hδ_pow : δ ^ m = δ * δ ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    rw [div_pow, hδ_pow]
    have hδne : δ ≠ 0 := hδ.ne'
    have hδm1 : δ ^ (m - 1) ≠ 0 := by positivity
    have hBN_ne : B_N ≠ 0 := hBN_pos.ne'
    have hhN_pos : 0 < h * (N : ℝ) := mul_pos hh_pos (Nat.cast_pos.mpr (by omega))
    calc (M * Real.exp (δ * t) / (Real.pi * (δ * δ ^ (m - 1)))) *
          ((1 / ((m : ℝ) - 1)) * (δ ^ (m - 1) / (h * (N : ℝ)) ^ (m - 1))) * normY
        ≤ (M * Real.exp (δ * T) / (Real.pi * (δ * δ ^ (m - 1)))) *
            ((1 / ((m : ℝ) - 1)) * (δ ^ (m - 1) / B_N)) * normY := by
          gcongr
      _ = M * ε := by
          dsimp [B_N]
          field_simp [hδne, hδm1, Real.pi_ne_zero, hε.ne', hY.ne', (by linarith : (m : ℝ) - 1 ≠ 0)]

/-- **A posteriori resolvent residual error bound** (Section 4, Equation (16)): if $\tilde u_k
\in D(A)$ approximates $u_k = R_A(z_k) x$ at a
quadrature node $z_k$ with $\mathrm{Re}\,z_k = \delta > 0$, then the residual
$r_k = (z_k - A)\tilde u_k - x$ satisfies $\|\tilde u_k - u_k\| \le \frac{M}{\delta} \|r_k\|$.
-/
theorem residual_error_bound [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M : ℝ} (hb : S.HasGrowthBound 0 M) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z.re = δ)
    (x : X) (u_tilde : (S.complexGenerator hS).domain) :
    ‖(u_tilde : X) - (S.complexGenerator hS).resolvent z x‖ ≤
      (M / δ) * ‖(z • (u_tilde : X) - S.complexGenerator hS u_tilde) - x‖ := by
  let A := S.complexGenerator hS
  have hz_res : z ∈ A.resolventSet := S.mem_resolventSet_complexGenerator hS hb (hz ▸ hδ)
  have h_id : A.resolvent z ((z • (u_tilde : X) - A u_tilde) - x) =
      (u_tilde : X) - A.resolvent z x := by
    rw [map_sub, (LinearPMap.isResolventAt_resolvent hz_res).apply_smul_sub u_tilde]
  rw [← h_id]
  refine (A.resolvent z).le_of_opNorm_le ?_ _
  have h_norm := S.norm_resolvent_complexGenerator_le hS hb (lambda := z) (hz ▸ hδ)
  simpa [hz] using h_norm

/-- Contraction-semigroup specialization ($M = 1$) of `residual_error_bound`, recovering the exact
constant $1 / \delta$ printed in Equation (16). -/
theorem residual_error_bound_contraction [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (hb : S.HasGrowthBound 0 1) {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z.re = δ)
    (x : X) (u_tilde : (S.complexGenerator hS).domain) :
    ‖(u_tilde : X) - (S.complexGenerator hS).resolvent z x‖ ≤
      ‖(z • (u_tilde : X) - S.complexGenerator hS u_tilde) - x‖ / δ := by
  simpa [one_div, inv_mul_eq_div] using residual_error_bound S hS hb hδ hz x u_tilde

end HighOrderScheme

end Papers.arxiv_2408_07691

end
