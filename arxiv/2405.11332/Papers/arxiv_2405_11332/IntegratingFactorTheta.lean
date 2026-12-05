module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "First Order Linear
   Proportional Difference Equation with Integration Factor the $(s,t)$-Pantograph Function",
   arXiv:2405.11332, https://arxiv.org/abs/2405.11332. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11332.IntegratingFactor
import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# Partial Theta Integrating Factor: Corollary 5 and Example 6

This module formalizes the partial-theta subsection of Section 4.1 of `arXiv:2405.11332`
(`main.tex:758–796`) under standard Lean axioms:

* `stPantographCompAt_one_neg_q`: series identification of the $(1, -q, q)$ pantograph composition
  with $\Theta_0[(1 - q) A(x), \varphi_{s,t}^{-1}]$.
* `corollary5_qPeriodic`, `corollary5_const`: repaired Corollary 5 with the true numerator
  $(\mathbf{D}_{s,t}\Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(x) =
  (D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square (\varphi_{s,t} A(x))$.
* `corollary5_literal_counterexample`: counterexample refuting the literal numerator
  $(D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(\varphi_{s,t} x)$ for non-constant
  $\alpha$.
* `example6_solution`, `example6_eval`, `example6_eval_literal_counterexample`: Example 6
  solution, repaired evaluation at $x = \varphi_{s,t}^{-1} / (1 - q)$, and counterexample to the
  literal evaluation omitting $1 / \varphi_{s,t}$.
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open LucasSequence (fibConst fibConstConj fibRatio)
open QCalculus (jacksonIntegral jacksonIntegralInterval)
open scoped BigOperators

/-! ### Private concrete-parameter helpers -/

private theorem fibConst_3_n2' : fibConst 3 (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibConstConj_3_n2' : fibConstConj 3 (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h
  norm_num at h; simpa using h

private theorem fibRatio_3_n2' : fibRatio 3 (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_3_n2', fibConstConj_3_n2']

private theorem stNum_3_n2' (n : ℕ) : stNum 3 (-2) n = (2 : ℂ) ^ n - 1 := by
  rw [stNum_eq_binet (by norm_num : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0),
    fibConst_3_n2', fibConstConj_3_n2', one_pow]; norm_num

private theorem jacksonIntegral_id_half' (r : ℂ) :
    jacksonIntegral (1 / 2 : ℂ) id r = (2 / 3 : ℂ) * r ^ 2 := by
  rw [QCalculus.jacksonIntegral_def]
  have hterm : ∀ n : ℕ, (1 / 2 : ℂ) ^ n * (r * (1 / 2 : ℂ) ^ n) = r * ((1 / 4 : ℂ) ^ n) :=
    fun n ↦ by
      rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) * (1 / 2 : ℂ) by norm_num, mul_pow]; ring
  simp_rw [id_eq, hterm, tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)]; ring

/-! ### Corollary 5 (Partial theta integrating factor) -/

/-- Series identification of the $(1, -q, q)$ pantograph composition with the partial theta
composition $\Theta_0[(1 - q) A(x), \varphi_{s,t}^{-1}]$. -/
theorem stPantographCompAt_one_neg_q {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) (η : ℂ) (A : ℂ → ℂ) (x : ℂ) :
    stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t) A x =
      ∑' n : ℕ, (fibConst s t)⁻¹ ^ (n.choose 2) *
        symPowAt s t η (fun r ↦ (1 - fibRatio s t) * A r) n x := by
  rw [stPantographCompAt_def, stCompABAt_def]
  refine tsum_congr fun n ↦ ?_
  rw [stDeformedPow_eq_qAddPow, QCalculus.qAddPow_one_neg_eq_qPochhammer,
    stFact_eq_pow_mul_qPochhammer_div hφ hdisc n, symPowAt_const_mul hφ hq0, inv_pow]
  have hpoch := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq n
  have h1q : 1 - fibRatio s t ≠ 0 := sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  field_simp [hφ, hpoch, h1q]

/-- Corollary 5 (with $G \in \mathbb{P}_{s,t}$, specializing Theorem 3's $d_q$-variant to
$(a, b, u) = (1, -q, q)$ with the true numerator
$(\mathbf{D}_{s,t}\Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(x) =
(D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square (\varphi_{s,t} A(x))$). -/
theorem corollary5_qPeriodic {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) (η : ℂ) (α β G : ℂ → ℂ)
    (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (fibConst s t * x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦ stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConst s t * x) /
      stFact s t n)
    (h2 : Summable fun n : ℕ ↦ stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConstConj s t * x) /
      stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦ fibRatio s t ^ k *
      (symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (jacksonIntegralInterval (fibRatio s t) α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦ 1 * (stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦ (-fibRatio s t) *
      (stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
        symPowAt s t η (fun r ↦ fibRatio s t * jacksonIntegralInterval (fibRatio s t) α η r) n x /
        stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * (β (x * fibRatio s t ^ n) *
      stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
        (jacksonIntegralInterval (fibRatio s t) α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let q := fibRatio s t; let A := jacksonIntegralInterval q α η
    let I := stPantographCompAt s t η 1 (-q) q A
    let N := fun r ↦ I r - q * stPantographCompAt s t η 1 (-q) q (fun w ↦ q * A w) r
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r)
    y η = G η ∧
      stDeriv s t y x +
        α (fibConst s t * x) * (N x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x := by
  intro q A I N y
  have hthm := theorem3_d_q_variant hφ hdisc hq0 (fun n ↦ stNum_succ_ne_zero hφ hdisc hq n)
    η 1 (-q) q α β G hG hx hα_sum hIφ hIφ' h1 h2 hjack hsa hsb hβ_sum
  dsimp only at hthm
  have hN : 1 * I x + (-q) * stPantographCompAt s t η 1 (-q) q (fun w ↦ q * A w) x = N x := by
    simp only [N]; ring
  rwa [hN] at hthm

/-- Corollary 5 (constant initial value $y(\eta) = \xi$). -/
theorem corollary5_const {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) (η ξ : ℂ) (α β : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (fibConst s t * x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦ stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConst s t * x) /
      stFact s t n)
    (h2 : Summable fun n : ℕ ↦ stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConstConj s t * x) /
      stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦ fibRatio s t ^ k *
      (symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (jacksonIntegralInterval (fibRatio s t) α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦ 1 * (stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦ (-fibRatio s t) *
      (stDeformedPow 1 (-fibRatio s t) (fibRatio s t) n *
        symPowAt s t η (fun r ↦ fibRatio s t * jacksonIntegralInterval (fibRatio s t) α η r) n x /
        stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * (β (x * fibRatio s t ^ n) *
      stPantographCompAt s t η 1 (-fibRatio s t) (fibRatio s t)
        (jacksonIntegralInterval (fibRatio s t) α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let q := fibRatio s t; let A := jacksonIntegralInterval q α η
    let I := stPantographCompAt s t η 1 (-q) q A
    let N := fun r ↦ I r - q * stPantographCompAt s t η 1 (-q) q (fun w ↦ q * A w) r
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + ξ)
    y η = ξ ∧
      stDeriv s t y x +
        α (fibConst s t * x) * (N x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x :=
  corollary5_qPeriodic hφ hdisc hq hq0 η α β (fun _ ↦ ξ) (isQPeriodic_const s t ξ) hx
    hα_sum hIφ hIφ' h1 h2 hjack hsa hsb hβ_sum

/-- Counterexample to the literal numerator $(D_q \Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square
A(\varphi_{s,t} x)$ of Corollary 5 (`main.tex:768, 777`) for non-constant $\alpha$: at
$(s, t) = (3, -2)$, $\alpha(r) = r$, $A(r) = \int_0^r w\,d_q w = \frac{2}{3} r^2$, and
$x = 1/10$, the literal numerator strictly exceeds the true numerator
$(\mathbf{D}_{s,t}\Theta_0((1 - q) x, \varphi_{s,t}^{-1})) \square A(x)$. -/
theorem corollary5_literal_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let q := fibRatio s t; let φ := fibConst s t
    let A : ℂ → ℂ := jacksonIntegralInterval q id 0
    let Ntrue := stPantographCompAt s t 0 1 (-q) q A (1 / 10 : ℂ) -
      q * stPantographCompAt s t 0 1 (-q) q (fun w ↦ q * A w) (1 / 10 : ℂ)
    let Nlit := ∑' m : ℕ, φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * (1 - q ^ (m + 1)) *
      φ⁻¹ ^ m * symPowAt s t 0 A m (φ * (1 / 10 : ℂ))
    Ntrue ≠ Nlit := by
  intro s t q φ A Ntrue Nlit
  have hφne : φ ≠ 0 := by rw [show φ = fibConst 3 (-2) from rfl, fibConst_3_n2']; norm_num
  have hdisc : s ^ 2 + 4 * t ≠ 0 := by norm_num [s, t]
  have hqnorm : ‖q‖ < 1 := by rw [show q = fibRatio 3 (-2) from rfl, fibRatio_3_n2']; norm_num
  have hq0 : q ≠ 0 := by rw [show q = fibRatio 3 (-2) from rfl, fibRatio_3_n2']; norm_num
  have hA : A = fun r ↦ ((2 / 3 : ℝ) : ℂ) * r ^ 2 := by
    ext r; simp only [A, QCalculus.jacksonIntegralInterval_zero_left, show q = fibRatio 3 (-2)
      from rfl, fibRatio_3_n2', jacksonIntegral_id_half']; push_cast; ring
  let aR : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m.choose 2) * (1 / 2 : ℝ) ^ m *
    (1 - (1 / 2 : ℝ) ^ (m + 1)) * (2 / 3 : ℝ) ^ m *
    (∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) * (3 : ℝ) ^ m /
    (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1)) * (1 / 10 : ℝ) ^ (2 * m)
  have hsym : ∀ (m : ℕ) (r : ℝ), symPowAt s t 0 A m (r : ℂ) =
      (((2 / 3 : ℝ) ^ m * ((∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) * (3 : ℝ) ^ m /
        (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1))) * r ^ (2 * m) : ℝ) : ℂ) := by
    intro m r; rw [hA, symPowAt_const_mul hφne hq0, ← symPow_def,
      symPow_pow hφne hdisc hqnorm (by norm_num : 1 ≤ 2) m (r : ℂ)]
    have hsf : stFact 3 (-2) m = ((∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1) : ℝ) : ℂ) := by
      rw [stFact_def, LucasSequence.fibFactorial_def]; push_cast
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have h := stNum_3_n2' k
      rw [stNum_def] at h; norm_num at h ⊢; exact h
    have hpr : (∏ j ∈ Finset.range m, stNum 3 (-2) ((j + 1) * 2)) =
        ((∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1) : ℝ) : ℂ) := by
      push_cast; exact Finset.prod_congr rfl fun j _ ↦ by rw [stNum_3_n2', mul_comm (j + 1) 2]
    rw [hsf, hpr, show stNum 3 (-2) 2 = 3 by rw [stNum_3_n2']; norm_num, mul_comm m 2]
    push_cast; ring
  have hhalf_ge : ∀ m : ℕ, (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    have : (1 / 2 : ℝ) ^ (m + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num)
      (Nat.succ_ne_zero m)
    linarith
  have haR_pos : ∀ m, 0 < aR m := fun m ↦ by
    have h1 : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ (m + 1) := by linarith [hhalf_ge m]
    have hp1 : 0 < ∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1) :=
      Finset.prod_pos fun k hk ↦ by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hk).1
        linarith
    have hp2 : 0 < ∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1) :=
      Finset.prod_pos fun j _ ↦ by
        have : (1 : ℝ) < (2 : ℝ) ^ (2 * (j + 1)) := one_lt_pow₀ (by norm_num) (by omega)
        linarith
    simp only [aR]; positivity
  have haR_le : ∀ m, (2 : ℝ) ^ m * aR m ≤ (1 / 25 : ℝ) ^ m := fun m ↦ by
    have hp1_nn : 0 ≤ ∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1) :=
      Finset.prod_nonneg fun k hk ↦ by
        have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k :=
          pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hk).1
        linarith
    have hp2_pos : 0 < ∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1) :=
      Finset.prod_pos fun j _ ↦ by
        have : (1 : ℝ) < (2 : ℝ) ^ (2 * (j + 1)) := one_lt_pow₀ (by norm_num) (by omega)
        linarith
    have hrat : (∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) /
        (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1)) ≤ 1 := by
      rw [div_le_one hp2_pos]
      clear hp1_nn hp2_pos
      induction m with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_range_succ]
        have hn1 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
          linarith
        have hle : (2 : ℝ) ^ (n + 1) - 1 ≤ (2 : ℝ) ^ (2 * (n + 1)) - 1 := by
          have : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ (2 * (n + 1)) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        have hprod_nn : 0 ≤ ∏ j ∈ Finset.range n, ((2 : ℝ) ^ (2 * (j + 1)) - 1) :=
          Finset.prod_nonneg fun j _ ↦ by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j + 1)) := one_le_pow₀ (by norm_num)
            linarith
        exact mul_le_mul ih hle hn1 hprod_nn
    have h1 : (1 / 2 : ℝ) ^ (m.choose 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 1 - (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
      linarith
    have hpow50 : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m * (2 / 3 : ℝ) ^ m * (3 : ℝ) ^ m *
        (1 / 10 : ℝ) ^ (2 * m) = (1 / 50 : ℝ) ^ m := by
      rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have hrew : (2 : ℝ) ^ m * aR m = (1 / 2 : ℝ) ^ (m.choose 2) * (1 - (1 / 2 : ℝ) ^ (m + 1)) *
        ((∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) /
          (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1))) * (1 / 50 : ℝ) ^ m := by
      rw [← hpow50]; simp only [aR]; ring
    rw [hrew]
    have hle1 : (1 / 2 : ℝ) ^ (m.choose 2) * (1 - (1 / 2 : ℝ) ^ (m + 1)) *
        ((∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) /
          (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1))) ≤ 1 := by
      have h12 : (1 / 2 : ℝ) ^ (m.choose 2) * (1 - (1 / 2 : ℝ) ^ (m + 1)) ≤ 1 := by
        calc (1 / 2 : ℝ) ^ (m.choose 2) * (1 - (1 / 2 : ℝ) ^ (m + 1))
            ≤ 1 * 1 := mul_le_mul h1 h2 (by linarith [hhalf_ge m]) zero_le_one
          _ = 1 := one_mul 1
      calc _ ≤ 1 * 1 := mul_le_mul h12 hrat (div_nonneg hp1_nn hp2_pos.le) zero_le_one
        _ = 1 := one_mul 1
    calc _ ≤ 1 * (1 / 50 : ℝ) ^ m := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ ≤ (1 / 25 : ℝ) ^ m := by
        rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hsLit : Summable fun m : ℕ ↦ (2 : ℝ) ^ m * aR m :=
    Summable.of_nonneg_of_le (fun m ↦ by have := haR_pos m; positivity) haR_le
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hsTrue : Summable aR := Summable.of_nonneg_of_le (fun m ↦ (haR_pos m).le)
    (fun m ↦ by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith [haR_pos m]) hsLit
  have hnorm_term : ∀ m : ℕ,
      ‖φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * symPowAt s t 0 A m (1 / 10 : ℂ)‖ ≤ 2 * aR m := by
    intro m
    rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl, hsym m (1 / 10),
      show φ = fibConst 3 (-2) from rfl, show q = fibRatio 3 (-2) from rfl,
      fibConst_3_n2', fibRatio_3_n2']
    have hne : 1 - (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by linarith [hhalf_ge m]
    have hneC : (1 - (1 / 2 : ℂ) ^ (m + 1)) ≠ 0 := by
      rw [show (1 - (1 / 2 : ℂ) ^ (m + 1)) = ((1 - (1 / 2 : ℝ) ^ (m + 1) : ℝ) : ℂ) by
        push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr hne
    have heq : ((2 : ℂ)⁻¹ ^ (m.choose 2) * (1 - 1 / 2) ^ m *
        (((2 / 3 : ℝ) ^ m * ((∏ k ∈ Finset.Icc 1 m, ((2 : ℝ) ^ k - 1)) * (3 : ℝ) ^ m /
          (∏ j ∈ Finset.range m, ((2 : ℝ) ^ (2 * (j + 1)) - 1))) *
          (1 / 10 : ℝ) ^ (2 * m) : ℝ) : ℂ)) =
        (((1 - (1 / 2 : ℝ) ^ (m + 1))⁻¹ * aR m : ℝ) : ℂ) := by
      simp only [aR]; push_cast
      rw [show (2 : ℂ)⁻¹ = 1 / 2 by norm_num, show (1 - 1 / 2 : ℂ) = 1 / 2 by norm_num]
      field_simp [hneC]
    rw [heq, Complex.norm_real, Real.norm_of_nonneg (by
      have := hhalf_ge m; have := haR_pos m; positivity)]
    have hinv : (1 - (1 / 2 : ℝ) ^ (m + 1))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith [hhalf_ge m]) (by norm_num)]; linarith [hhalf_ge m]
    nlinarith [haR_pos m]
  have hNtrue : Ntrue = ((∑' m : ℕ, aR m : ℝ) : ℂ) := by
    have h1 : Summable fun m : ℕ ↦
        φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * symPowAt s t 0 A m (1 / 10 : ℂ) :=
      Summable.of_norm_bounded (hsTrue.mul_left 2) hnorm_term
    have h2 : Summable fun m : ℕ ↦ q * (φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m *
        q ^ m * symPowAt s t 0 A m (1 / 10 : ℂ)) := by
      refine Summable.of_norm_bounded (hsTrue.mul_left 2) fun m ↦ ?_
      have hrew : q * (φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * q ^ m *
            symPowAt s t 0 A m (1 / 10 : ℂ)) =
          q ^ (m + 1) * (φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * symPowAt s t 0 A m (1 / 10 : ℂ)) := by
        rw [pow_succ']; ring
      rw [hrew, norm_mul, norm_pow]
      have hqle : ‖q‖ ^ (m + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hqnorm.le
      calc ‖q‖ ^ (m + 1) * ‖φ⁻¹ ^ (m.choose 2) * (1 - q) ^ m * symPowAt s t 0 A m (1 / 10 : ℂ)‖
          ≤ 1 * (2 * aR m) := mul_le_mul hqle (hnorm_term m) (norm_nonneg _) zero_le_one
        _ = 2 * aR m := one_mul _
    simp only [Ntrue]
    rw [stPantographCompAt_one_neg_q hφne hdisc hqnorm hq0,
      stPantographCompAt_one_neg_q hφne hdisc hqnorm hq0, ← tsum_mul_left]
    have h1' : Summable fun m : ℕ ↦
        φ⁻¹ ^ (m.choose 2) * symPowAt s t 0 (fun r ↦ (1 - q) * A r) m (1 / 10 : ℂ) :=
      h1.congr fun m ↦ by rw [symPowAt_const_mul hφne hq0]; ring
    have h2' : Summable fun m : ℕ ↦
        q * (φ⁻¹ ^ (m.choose 2) *
          symPowAt s t 0 (fun r ↦ (1 - q) * (q * A r)) m (1 / 10 : ℂ)) :=
      h2.congr fun m ↦ by
        rw [symPowAt_const_mul hφne hq0, symPowAt_const_mul hφne hq0]; ring
    rw [← h1'.tsum_sub h2', Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [symPowAt_const_mul hφne hq0, symPowAt_const_mul hφne hq0, symPowAt_const_mul hφne hq0,
      show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl, hsym m (1 / 10),
      show φ = fibConst 3 (-2) from rfl, show q = fibRatio 3 (-2) from rfl,
      fibConst_3_n2', fibRatio_3_n2']
    simp only [aR]; push_cast; norm_num; ring
  have hNlit : Nlit = ((∑' m : ℕ, (2 : ℝ) ^ m * aR m : ℝ) : ℂ) := by
    simp only [Nlit, Complex.ofReal_tsum]
    refine tsum_congr fun m ↦ ?_
    rw [show φ * (1 / 10 : ℂ) = ((1 / 5 : ℝ) : ℂ) by
      rw [show φ = fibConst 3 (-2) from rfl, fibConst_3_n2']; push_cast; ring,
      hsym m (1 / 5), show φ = fibConst 3 (-2) from rfl, show q = fibRatio 3 (-2) from rfl,
      fibConst_3_n2', fibRatio_3_n2']
    simp only [aR]
    have hpow : (1 / 5 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (2 * m) * (1 / 10 : ℝ) ^ (2 * m) := by
      rw [← mul_pow]; norm_num
    rw [hpow, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    push_cast
    have h24 : (2 : ℂ)⁻¹ ^ m * (4 : ℂ) ^ m = (2 : ℂ) ^ m := by rw [← mul_pow]; norm_num
    have h2inv : (2 : ℂ)⁻¹ = 1 / 2 := by norm_num
    have h12 : (1 - 1 / 2 : ℂ) = 1 / 2 := by norm_num
    calc (2 : ℂ)⁻¹ ^ (m.choose 2) * (1 - 1 / 2) ^ m * (1 - (1 / 2) ^ (m + 1)) * (2 : ℂ)⁻¹ ^ m *
            ((2 / 3) ^ m * ((∏ k ∈ Finset.Icc 1 m, ((2 : ℂ) ^ k - 1)) * 3 ^ m /
              (∏ j ∈ Finset.range m, ((2 : ℂ) ^ (2 * (j + 1)) - 1))) *
              (4 ^ m * (1 / 10) ^ (2 * m)))
        = (2 : ℂ)⁻¹ ^ (m.choose 2) * (1 - 1 / 2) ^ m * (1 - (1 / 2) ^ (m + 1)) *
            ((2 : ℂ)⁻¹ ^ m * 4 ^ m) * ((2 / 3) ^ m *
            ((∏ k ∈ Finset.Icc 1 m, ((2 : ℂ) ^ k - 1)) * 3 ^ m /
              (∏ j ∈ Finset.range m, ((2 : ℂ) ^ (2 * (j + 1)) - 1))) * (1 / 10) ^ (2 * m)) := by
          ring
      _ = _ := by rw [h24, h2inv, h12]; ring
  rw [hNtrue, hNlit]
  intro heq
  have hlt : ∑' m : ℕ, aR m < ∑' m : ℕ, (2 : ℝ) ^ m * aR m :=
    hsTrue.tsum_lt_tsum (i := 1) (fun m ↦ by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      nlinarith [haR_pos m]) (by simp only [pow_one]; linarith [haR_pos 1]) hsLit
  exact hlt.ne (Complex.ofReal_injective heq)

/-! ### Example 6 (Partial theta initial value problem and evaluation) -/

/-- Example 6: the partial theta series solution $y(x)$ satisfies $y(0) = \xi$, agrees with the
$(s,t)$-integral representation, and solves
$\mathbf{D}_{s,t} y(x) + \frac{\mathbf{D}_{s,t}\Theta_0((1 - q) x, \varphi_{s,t}^{-1})}
{\Theta_0((1 - q) \varphi_{s,t} x, \varphi_{s,t}^{-1})} y(\varphi'_{s,t} x) = 1$. -/
theorem example6_solution {s t ξ : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hφ1 : 1 < ‖fibConst s t‖) {x : ℂ} (hx : x ≠ 0)
    (hIφ : partialTheta ((1 - fibRatio s t) * (fibConst s t * x)) (fibConst s t)⁻¹ ≠ 0)
    (hIφ' : partialTheta ((1 - fibRatio s t) * (fibConstConj s t * x)) (fibConst s t)⁻¹ ≠ 0) :
    let q := fibRatio s t
    let φ := fibConst s t
    let I : ℂ → ℂ := fun r ↦ partialTheta ((1 - q) * r) φ⁻¹
    let y : ℂ → ℂ := fun r ↦
      (1 / (φ * I r)) * ∑' k : ℕ, (partialTheta ((1 - q) * q ^ k * (φ * r)) φ⁻¹ - 1) + ξ / I r
    y 0 = ξ ∧
      y x = (1 / I x) *
        (stIntegralFromZero s t (fun r ↦ partialTheta ((1 - q) * (φ * r)) φ⁻¹) x + ξ) ∧
      stDeriv s t y x + (stDeriv s t I x / I (φ * x)) * y (fibConstConj s t * x) = 1 := by
  intro q φ I y
  have hy_inv : ‖φ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hφ1
  have hint_eq : ∀ r : ℂ,
      (1 / φ) * ∑' k : ℕ, (partialTheta ((1 - q) * q ^ k * (φ * r)) φ⁻¹ - 1) =
        stIntegralFromZero s t (fun w ↦ partialTheta ((1 - q) * (φ * w)) φ⁻¹) r := by
    intro r
    rw [stIntegralFromZero_def, QCalculus.jacksonIntegral_def, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [partialTheta_sub_one _ hy_inv,
      show φ⁻¹ * ((1 - q) * q ^ k * (φ * r)) = (1 - q) * (φ * (r * q ^ k / φ)) by field_simp [hφ]]
    change (1 / φ) * (((1 - q) * q ^ k * (φ * r)) *
        partialTheta ((1 - q) * (φ * (r * q ^ k / φ))) φ⁻¹) = _
    rw [show (1 / φ) * (((1 - q) * q ^ k * (φ * r)) *
        partialTheta ((1 - q) * (φ * (r * q ^ k / φ))) φ⁻¹) =
      (φ / φ) * ((1 - q) * r * (q ^ k * partialTheta ((1 - q) * (φ * (r * q ^ k / φ))) φ⁻¹)) by
      ring, div_self hφ, one_mul]
  have h1 : (fun w ↦ 1 * I (φ * w)) = fun w ↦ partialTheta ((1 - q) * (φ * w)) φ⁻¹ := by
    ext w; simp [I]
  have hy_rep : ∀ r : ℂ, y r = (1 / I r) * (stIntegral s t (fun w ↦ 1 * I (φ * w)) 0 r + ξ) :=
    fun r ↦ by
      rw [h1, stIntegral_zero_left, ← hint_eq r]; simp only [y, div_eq_mul_inv, mul_inv]; ring
  refine ⟨by rw [hy_rep 0]; simp [I], by rw [hy_rep x, h1, stIntegral_zero_left], ?_⟩
  have hβ_sum : Summable fun n : ℕ ↦ q ^ n * (1 * I (φ * (x * q ^ n))) := by
    set w0 := (1 - q) * (φ * x)
    have hsw := summable_norm_partialTheta_term w0 hy_inv
    set M := ∑' m : ℕ, ‖φ⁻¹ ^ (m.choose 2) * w0 ^ m‖
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left M) fun n ↦ ?_
    rw [one_mul, norm_mul, norm_pow, mul_comm M]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) n)
    have hle : ∀ m : ℕ, ‖φ⁻¹ ^ (m.choose 2) * ((1 - q) * (φ * (x * q ^ n))) ^ m‖ ≤
        ‖φ⁻¹ ^ (m.choose 2) * w0 ^ m‖ := fun m ↦ by
      rw [show (1 - q) * (φ * (x * q ^ n)) = q ^ n * w0 by dsimp only [w0]; ring,
        mul_pow, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      have hqn : (‖q‖ ^ n) ^ m ≤ 1 :=
        pow_le_one₀ (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hq.le)
      calc ‖φ⁻¹‖ ^ (m.choose 2) * ((‖q‖ ^ n) ^ m * ‖w0 ^ m‖)
          ≤ ‖φ⁻¹‖ ^ (m.choose 2) * (1 * ‖w0 ^ m‖) := by gcongr
        _ = ‖φ⁻¹‖ ^ (m.choose 2) * ‖w0 ^ m‖ := by rw [one_mul]
    have hsum_n : Summable fun m : ℕ ↦ ‖φ⁻¹ ^ (m.choose 2) * ((1 - q) * (φ * (x * q ^ n))) ^ m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hsw
    simp only [I, partialTheta_def]
    exact (norm_tsum_le_tsum_norm hsum_n).trans (hsum_n.tsum_le_tsum hle hsw)
  have hsol := stDeriv_integratingFactor_sol hφ hdisc I (fun _ ↦ 1) (fun _ ↦ ξ) 0
    (isQPeriodic_const s t ξ) hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rwa [← funext hy_rep, ← hy_rep (fibConstConj s t * x)] at hsol

/-- Repaired evaluation in Example 6 at $x = \varphi_{s,t}^{-1} / (1 - q)$ (restoring the
$1 / \varphi_{s,t}$ factor omitted in the final display of Section 4.1). -/
theorem example6_eval {s t ξ : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hφ1 : 1 < ‖fibConst s t‖) :
    let q := fibRatio s t; let φ := fibConst s t
    let I : ℂ → ℂ := fun r ↦ partialTheta ((1 - q) * r) φ⁻¹
    let y : ℂ → ℂ := fun r ↦
      (1 / (φ * I r)) * ∑' k : ℕ, (partialTheta ((1 - q) * q ^ k * (φ * r)) φ⁻¹ - 1) + ξ / I r
    y (φ⁻¹ / (1 - q)) =
      (1 / φ) * (TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) /
          TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2)) *
        (∑' k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1)) +
      (TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) /
        TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2)) * ξ := by
  intro q φ I y
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφ hdisc).symm
  have hy_inv : ‖φ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hφ1
  have hI_eval : I (φ⁻¹ / (1 - q)) =
      TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2) / TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) := by
    simp only [I]; rw [mul_div_cancel₀ _ h1q]; exact partialTheta_diag_eq_div_qPochhammerInf hy_inv
  have harg : ∀ k : ℕ, (1 - q) * q ^ k * (φ * (φ⁻¹ / (1 - q))) = q ^ k := fun k ↦ by
    field_simp [hφ, h1q]; exact mul_div_cancel_right₀ (q ^ k) hφ
  simp only [y, hI_eval, harg]
  have hdiv2 : ∀ a b c : ℂ, c / (a / b) = (b / a) * c := fun a b c ↦ by
    rw [div_div_eq_mul_div, mul_comm c b, mul_div_right_comm]
  rw [hdiv2]; congr 1; rw [one_div, mul_inv, inv_div]; ring

/-- Counterexample to the literal evaluation at $x = \varphi_{s,t}^{-1}/(1 - q)$ in
Example 6 (which omitted the $1 / \varphi_{s,t}$ factor): at $(s, t) = (3, -2)$ and $\xi = 0$,
the true value differs from the literal expression. -/
theorem example6_eval_literal_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let q := fibRatio s t; let φ := fibConst s t
    let I : ℂ → ℂ := fun r ↦ partialTheta ((1 - q) * r) φ⁻¹
    let y : ℂ → ℂ := fun r ↦
      (1 / (φ * I r)) * ∑' k : ℕ, (partialTheta ((1 - q) * q ^ k * (φ * r)) φ⁻¹ - 1)
    y (φ⁻¹ / (1 - q)) ≠
      (TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) / TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2)) *
        ∑' k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1) := by
  intro s t q φ I y
  have hφ : φ = 2 := fibConst_3_n2'; have hq : q = 1 / 2 := fibRatio_3_n2'
  have hφne : φ ≠ 0 := by rw [hφ]; norm_num
  have hdisc : s ^ 2 + 4 * t ≠ 0 := by norm_num [s, t]
  have hφ1 : 1 < ‖φ‖ := by rw [hφ]; norm_num
  have hqnorm : ‖q‖ < 1 := by rw [hq]; norm_num
  have heval := example6_eval (ξ := 0) hφne hdisc hφ1
  dsimp only at heval; simp only [zero_div, add_zero, mul_zero] at heval
  change (1 / (φ * I (φ⁻¹ / (1 - q)))) *
    ∑' k : ℕ, (partialTheta ((1 - q) * q ^ k * (φ * (φ⁻¹ / (1 - q)))) φ⁻¹ - 1) ≠ _
  rw [heval]
  have hpoch1 : TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rw [hφ]; norm_num) (by rw [hφ]; norm_num)
  have hpoch2 : TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one (by rw [hφ]; norm_num) (by rw [hφ]; norm_num)
  let g : ℕ → ℝ := fun k ↦
    ∑' n : ℕ, (1 / 2 : ℝ) ^ ((n + 1).choose 2) * ((1 / 2 : ℝ) ^ k) ^ (n + 1)
  have hre_term : ∀ k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1) = (g k : ℂ) := fun k ↦ by
    have hs := summable_partialTheta_term (q ^ k) (by rw [hφ]; norm_num : ‖φ⁻¹‖ < 1)
    rw [partialTheta_def, hs.tsum_eq_zero_add,
      show φ⁻¹ ^ ((0 : ℕ).choose 2) * (q ^ k) ^ 0 = 1 by simp,
      add_sub_cancel_left, Complex.ofReal_tsum]
    exact tsum_congr fun n ↦ by rw [hφ, hq]; push_cast; norm_num
  have hs_re : Summable g := by
    refine (Complex.reCLM.summable
      (summable_partialTheta_sub_one hqnorm hφ1 (1 / (1 - q)))).congr fun k ↦ ?_
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (LucasSequence.fibRatio_ne_one hφne hdisc).symm
    rw [show (1 - q) * q ^ k * (1 / (1 - q)) = q ^ k by field_simp [h1q], hre_term k,
      Complex.reCLM_apply, Complex.ofReal_re]
  have hsum_ne : (∑' k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1)) ≠ 0 := by
    have h0_sum : Summable fun n : ℕ ↦
        (1 / 2 : ℝ) ^ ((n + 1).choose 2) * ((1 / 2 : ℝ) ^ 0) ^ (n + 1) := by
      have hsc := summable_partialTheta_term (q ^ 0) (by rw [hφ]; norm_num : ‖φ⁻¹‖ < 1)
      refine ((summable_nat_add_iff 1).mpr (Complex.reCLM.summable hsc)).congr fun n ↦ ?_
      rw [hφ, hq, pow_zero, one_pow, mul_one, pow_zero, one_pow, mul_one,
        show ((2 : ℂ)⁻¹ : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
        ← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re]
    have h0_le : g 0 ≤ ∑' k : ℕ, g k :=
      hs_re.le_tsum 0 fun k _ ↦ tsum_nonneg fun n ↦ by positivity
    have h0_pos : (1 : ℝ) ≤ g 0 := by simpa [g] using h0_sum.le_tsum 0 fun n _ ↦ by positivity
    intro heq
    have hcast : (∑' k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1)) = ((∑' k : ℕ, g k) : ℝ) := by
      rw [Complex.ofReal_tsum]; exact tsum_congr hre_term
    rw [hcast] at heq; linarith [Complex.ofReal_eq_zero.mp heq]
  set F := (TauCeti.qPochhammerInf φ⁻¹ (φ⁻¹ ^ 2) / TauCeti.qPochhammerInf (φ⁻¹ ^ 2) (φ⁻¹ ^ 2)) *
    (∑' k : ℕ, (partialTheta (q ^ k) φ⁻¹ - 1))
  intro heq
  have hinv := mul_right_cancel₀ (mul_ne_zero (div_ne_zero hpoch1 hpoch2) hsum_ne)
    (by rw [← mul_assoc, one_mul]; exact heq : (1 / φ) * F = 1 * F)
  rw [hφ] at hinv; norm_num at hinv

end

end Papers.arxiv_2405_11332
