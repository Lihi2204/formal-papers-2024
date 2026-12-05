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

public import Papers.arxiv_2405_11332.Defs
public import Papers.arxiv_2405_11332.Preliminaries
public import Papers.arxiv_2405_11332.ChainRule
import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer

/-!
# First-Order Linear Proportional Difference Equations via the $(s,t)$-Pantograph Integrating Factor

This module formalizes Section 4.1 of `arXiv:2405.11332` under standard Lean axioms:

* **Integrating-factor mechanism**: general and symmetric $(s,t)$-integrating-factor reductions
  (`stDeriv_integratingFactor_sol`, `stDeriv_integratingFactor_sol_symmetric`) and $(s,t)$-calculus
  differentiation of the Jackson $d_q$-integral (`stDeriv_jacksonIntegralInterval`).
* **Theorem 3**: general first-order proportional difference equation with the $(s,t)$-pantograph
  integrating factor (`theorem3_qPeriodic`, `theorem3_const`, `theorem3_d_q_variant`,
  `theorem3_symmetric`), together with counterexamples for the literal $d_q$-integral typo
  and omitted $+\xi$ constant (`theorem3_literal_dq_counterexample`,
  `theorem3_literal_eq16_missing_xi_counterexample`).
* **Corollary 3 & Example 2**: deformed exponential specialization (`corollary3_qPeriodic`,
  `corollary3_const`), the monomial scaling identity (`stExpCompAt_pow_fibConst_mul`), repaired
  Example 2 (`example2_repaired`), and a counterexample to the literal equation
  (`example2_literal_counterexample`).
* **Corollary 4 & Examples 3–5**: counterexamples for non-constant $\alpha$
  (`corollary4_nonconst_counterexample`, `corollary4_literal_dq_counterexample`), repaired
  constant-coefficient Corollary 4 (`corollary4_const_alpha_qPeriodic`,
  `corollary4_const_alpha_const`), Example 3 (`example3_antideriv`, `example3_solution`), and
  repaired Examples 4–5 with literal counterexamples (`example4_repaired`,
  `example4_literal_counterexample`, `example5_repaired`, `example5_literal_counterexample`).

Corollary 5 and Example 6 (partial theta integrating factor) are formalized in
`Papers.arxiv_2405_11332.IntegratingFactorTheta`.
-/

namespace Papers.arxiv_2405_11332

public section

open Filter Topology
open LucasSequence (fibConst fibConstConj fibRatio)
open QCalculus (jacksonIntegral jacksonIntegralInterval)
open scoped BigOperators

/-! ### Private algebraic, disk, and concrete-parameter helpers -/

private theorem fibConst_3_n2 : fibConst 3 (-2) = 2 := by
  have h := LucasSequence.fibConst_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h; norm_num at h; simpa using h

private theorem fibConstConj_3_n2 : fibConstConj 3 (-2) = 1 := by
  have h := LucasSequence.fibConstConj_real_eq (s := 3) (t := -2) (by norm_num)
  rw [show Real.sqrt ((3 : ℝ) ^ 2 + 4 * (-2)) = 1 by norm_num] at h; norm_num at h; simpa using h

private theorem fibRatio_3_n2 : fibRatio 3 (-2) = 1 / 2 := by
  rw [LucasSequence.fibRatio_def, fibConst_3_n2, fibConstConj_3_n2]

private theorem stNum_3_n2 (n : ℕ) : stNum 3 (-2) n = (2 : ℂ) ^ n - 1 := by
  rw [stNum_eq_binet (by norm_num : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0),
    fibConst_3_n2, fibConstConj_3_n2, one_pow]; norm_num

private theorem fibRatio_mul_fibConst_eq {s t : ℂ} (hφ : fibConst s t ≠ 0) :
    fibRatio s t * fibConst s t = fibConstConj s t := by
  rw [LucasSequence.fibRatio_def]; exact div_mul_cancel₀ _ hφ

private theorem norm_conj_disk_lt_one {s t c x : ℂ} (hφ : fibConst s t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hcx : ‖(1 - fibRatio s t) * (c * (fibConst s t * x))‖ < 1) :
    ‖(1 - fibRatio s t) * (c * (fibConstConj s t * x))‖ < 1 := by
  rw [show (1 - fibRatio s t) * (c * (fibConstConj s t * x)) =
      fibRatio s t * ((1 - fibRatio s t) * (c * (fibConst s t * x))) by
    rw [← fibRatio_mul_fibConst_eq hφ]; ring, norm_mul]
  calc ‖fibRatio s t‖ * ‖(1 - fibRatio s t) * (c * (fibConst s t * x))‖
      ≤ 1 * ‖(1 - fibRatio s t) * (c * (fibConst s t * x))‖ := by gcongr
    _ < 1 := by simpa using hcx

private theorem stExpPhi_ne_zero_of_disk {s t z : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1)
    (hz : ‖(1 - fibRatio s t) * z‖ < 1) : stExpPhi s t z ≠ 0 := by
  intro heq; have hmul := stExpPhi_mul_stExpPhiConj_neg hφ hdisc hq hz
  rw [heq, zero_mul] at hmul; exact zero_ne_one hmul

private theorem stDeriv_prod_ifactor {s t : ℂ} (hφ : fibConst s t ≠ 0) (I H : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0) (hIφ : I (fibConst s t * x) ≠ 0)
    (hIφ' : I (fibConstConj s t * x) ≠ 0) :
    stDeriv s t (fun r ↦ I r * ((1 / I r) * H r)) x = stDeriv s t H x := by
  rw [stDeriv_of_ne_zero hφ _ hx, stDeriv_of_ne_zero hφ _ hx,
    show I (fibConst s t * x) * ((1 / I (fibConst s t * x)) * H (fibConst s t * x)) =
      H (fibConst s t * x) by field_simp [hIφ],
    show I (fibConstConj s t * x) * ((1 / I (fibConstConj s t * x)) * H (fibConstConj s t * x)) =
      H (fibConstConj s t * x) by field_simp [hIφ']]

private theorem stDeriv_div_ifactor {s t : ℂ} (hφ : fibConst s t ≠ 0) (I H : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0) (hIφ : I (fibConst s t * x) ≠ 0)
    (hIφ' : I (fibConstConj s t * x) ≠ 0) :
    stDeriv s t (fun r ↦ (1 / I r) * H r) x + (stDeriv s t I x / I (fibConst s t * x)) *
        ((1 / I (fibConstConj s t * x)) * H (fibConstConj s t * x)) =
      stDeriv s t H x / I (fibConst s t * x) := by
  have hrule := stDeriv_mul hφ I (fun r ↦ (1 / I r) * H r) hx
  rw [stDeriv_prod_ifactor hφ I H hx hIφ hIφ'] at hrule
  rw [hrule]; field_simp [hIφ]

private theorem stDeriv_div_ifactor_symm {s t : ℂ} (hφ : fibConst s t ≠ 0) (I H : ℂ → ℂ)
    {x : ℂ} (hx : x ≠ 0) (hIφ : I (fibConst s t * x) ≠ 0)
    (hIφ' : I (fibConstConj s t * x) ≠ 0) :
    stDeriv s t (fun r ↦ (1 / I r) * H r) x + (stDeriv s t I x / I (fibConstConj s t * x)) *
        ((1 / I (fibConst s t * x)) * H (fibConst s t * x)) =
      stDeriv s t H x / I (fibConstConj s t * x) := by
  have hrule := stDeriv_mul' hφ I (fun r ↦ (1 / I r) * H r) hx
  rw [stDeriv_prod_ifactor hφ I H hx hIφ hIφ'] at hrule
  rw [hrule]; field_simp [hIφ']; ring

/-! ### Core integrating-factor lemmas and $d_q$-integral differentiation -/

/-- General $(s,t)$-integrating-factor identity for
$y(r) = I(r)^{-1} (\int_\eta^r \beta(w) I(\varphi_{s,t} w)\,d_{s,t}w + G(r))$ with
$G \in \mathbb{P}_{s,t}$. -/
theorem stDeriv_integratingFactor_sol {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (I β G : ℂ → ℂ) (η : ℂ) (hG : IsQPeriodic s t G)
    {x : ℂ} (hx : x ≠ 0) (hIφ : I (fibConst s t * x) ≠ 0)
    (hIφ' : I (fibConstConj s t * x) ≠ 0)
    (hβ_sum : Summable fun n : ℕ ↦
      fibRatio s t ^ n * (β (x * fibRatio s t ^ n) * I (fibConst s t * (x * fibRatio s t ^ n)))) :
    let y := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r)
    stDeriv s t y x +
        (stDeriv s t I x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x := by
  intro y
  let H := fun r ↦ stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r
  have hH : stDeriv s t H x = β x * I (fibConst s t * x) := by
    rw [stDeriv_add hφ _ _ hx, stDeriv_stIntegral hφ hdisc _ η hx hβ_sum,
      stDeriv_eq_zero_of_isQPeriodic hφ hG hx, add_zero]
  have hmain := stDeriv_div_ifactor hφ I H hx hIφ hIφ'
  rwa [hH, mul_div_cancel_right₀ _ hIφ] at hmain

/-- Symmetric $(s,t)$-integrating-factor identity with $\varphi_{s,t}$ and $\varphi'_{s,t}$
interchanged. -/
theorem stDeriv_integratingFactor_sol_symmetric {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (I β G : ℂ → ℂ) (η : ℂ) (hG : IsQPeriodic s t G)
    {x : ℂ} (hx : x ≠ 0) (hIφ : I (fibConst s t * x) ≠ 0)
    (hIφ' : I (fibConstConj s t * x) ≠ 0)
    (hβ_sum : Summable fun n : ℕ ↦
      fibRatio s t ^ n *
        (β (x * fibRatio s t ^ n) * I (fibConstConj s t * (x * fibRatio s t ^ n)))) :
    let y := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConstConj s t * w)) η r + G r)
    stDeriv s t y x +
        (stDeriv s t I x / I (fibConstConj s t * x)) * y (fibConst s t * x) = β x := by
  intro y
  let H := fun r ↦ stIntegral s t (fun w ↦ β w * I (fibConstConj s t * w)) η r + G r
  have hH : stDeriv s t H x = β x * I (fibConstConj s t * x) := by
    rw [stDeriv_add hφ _ _ hx, stDeriv_stIntegral hφ hdisc _ η hx hβ_sum,
      stDeriv_eq_zero_of_isQPeriodic hφ hG hx, add_zero]
  have hmain := stDeriv_div_ifactor_symm hφ I H hx hIφ hIφ'
  rwa [hH, mul_div_cancel_right₀ _ hIφ'] at hmain

/-- The $(s,t)$-derivative of the Jackson $d_q$-integral $\int_\eta^x \alpha(r)\,d_q r$ equals
$\alpha(\varphi_{s,t} x)$ (not $\alpha(x)$) at $x \ne 0$. -/
theorem stDeriv_jacksonIntegralInterval {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (α : ℂ → ℂ) (η : ℂ) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (fibConst s t * x * fibRatio s t ^ n)) :
    stDeriv s t (jacksonIntegralInterval (fibRatio s t) α η) x = α (fibConst s t * x) := by
  rw [show jacksonIntegralInterval (fibRatio s t) α η =
      fun r ↦ jacksonIntegral (fibRatio s t) α r - jacksonIntegral (fibRatio s t) α η from
      funext fun r ↦ QCalculus.jacksonIntegralInterval_def _ _ η r,
    stDeriv_sub hφ _ _ hx, stDeriv_const, sub_zero, stDeriv_def]
  exact QCalculus.qDeriv_jacksonIntegral (LucasSequence.fibRatio_ne_one hφ hdisc) α
    (mul_ne_zero hφ hx) hα_sum

/-! ### Theorem 3 (General first-order equation) and counterexamples -/

/-- Theorem 3 (repaired with $A(x) = \int_\eta^x \alpha(r)\,d_{s,t}r$ and
$G \in \mathbb{P}_{s,t}$): initial value $y(\eta) = G(\eta)$ and satisfaction of the general
first-order proportional difference equation. -/
theorem theorem3_qPeriodic {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u : ℂ)
    (α β G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      fibRatio s t ^ k * (symPowAt s t η (stIntegral s t α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (stIntegral s t α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n *
        symPowAt s t η (fun r ↦ u * stIntegral s t α η r) n x / stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦
      fibRatio s t ^ n * (β (x * fibRatio s t ^ n) * stPantographCompAt s t η a b u
        (stIntegral s t α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let A := stIntegral s t α η; let I := stPantographCompAt s t η a b u A
    let N := fun r ↦ a * I r + b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r)
    y η = G η ∧
      stDeriv s t y x + α x * (N x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x := by
  intro A I N y; refine ⟨by simp [y, I], ?_⟩
  have hdI : stDeriv s t I x = N x * α x := by
    have hchain := stDeriv_stPantographCompAt hφ hdisc hq0 hne η a b u A hx h1 h2 hjack hsa hsb
    rwa [stDeriv_stIntegral hφ hdisc α η hx hα_sum] at hchain
  have hsol := stDeriv_integratingFactor_sol hφ hdisc I β G η hG hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rw [hdI, mul_comm (N x) (α x), mul_div_assoc] at hsol; exact hsol

/-- Theorem 3 (repaired constant-initial-value form with $+\xi$): initial value $y(\eta) = \xi$
and satisfaction of the general first-order equation. -/
theorem theorem3_const {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u ξ : ℂ)
    (α β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      fibRatio s t ^ k * (symPowAt s t η (stIntegral s t α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (stIntegral s t α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n *
        symPowAt s t η (fun r ↦ u * stIntegral s t α η r) n x / stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦
      fibRatio s t ^ n * (β (x * fibRatio s t ^ n) * stPantographCompAt s t η a b u
        (stIntegral s t α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let A := stIntegral s t α η; let I := stPantographCompAt s t η a b u A
    let N := fun r ↦ a * I r + b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + ξ)
    y η = ξ ∧
      stDeriv s t y x + α x * (N x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x :=
  theorem3_qPeriodic hφ hdisc hq0 hne η a b u α β (fun _ ↦ ξ) (isQPeriodic_const s t ξ) hx
    hα_sum hIφ hIφ' h1 h2 hjack hsa hsb hβ_sum

/-- Theorem 3 ($d_q$-integral variant): when $A(x) = \int_\eta^x \alpha(r)\,d_q r$, the
integrating-factor formula solves the equation with coefficient $\alpha(\varphi_{s,t} x)$. -/
theorem theorem3_d_q_variant {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u : ℂ)
    (α β G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (fibConst s t * x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η a b u
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η a b u
      (jacksonIntegralInterval (fibRatio s t) α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦ stDeformedPow a b u n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConst s t * x) /
      stFact s t n)
    (h2 : Summable fun n : ℕ ↦ stDeformedPow a b u n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (fibConstConj s t * x) /
      stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦ fibRatio s t ^ k *
      (symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (jacksonIntegralInterval (fibRatio s t) α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦ a * (stDeformedPow a b u n *
      symPowAt s t η (jacksonIntegralInterval (fibRatio s t) α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦ b * (stDeformedPow a b u n *
      symPowAt s t η (fun r ↦ u * jacksonIntegralInterval (fibRatio s t) α η r) n x /
      stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * (β (x * fibRatio s t ^ n) *
      stPantographCompAt s t η a b u (jacksonIntegralInterval (fibRatio s t) α η)
        (fibConst s t * (x * fibRatio s t ^ n)))) :
    let A := jacksonIntegralInterval (fibRatio s t) α η; let I := stPantographCompAt s t η a b u A
    let N := fun r ↦ a * I r + b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r)
    y η = G η ∧
      stDeriv s t y x +
        α (fibConst s t * x) * (N x / I (fibConst s t * x)) * y (fibConstConj s t * x) = β x := by
  intro A I N y; refine ⟨by simp [y, I], ?_⟩
  have hdI : stDeriv s t I x = N x * α (fibConst s t * x) := by
    have hchain := stDeriv_stPantographCompAt hφ hdisc hq0 hne η a b u A hx h1 h2 hjack hsa hsb
    rwa [stDeriv_jacksonIntegralInterval hφ hdisc α η hx hα_sum] at hchain
  have hsol := stDeriv_integratingFactor_sol hφ hdisc I β G η hG hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rw [hdI, mul_comm (N x), mul_div_assoc] at hsol; exact hsol

/-- Theorem 3 (symmetric form with $\varphi_{s,t}$ and $\varphi'_{s,t}$ interchanged). -/
theorem theorem3_symmetric {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η a b u : ℂ)
    (α β G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (x * fibRatio s t ^ n))
    (hIφ : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stPantographCompAt s t η a b u (stIntegral s t α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConst s t * x) /
        stFact s t n)
    (h2 : Summable fun n : ℕ ↦
      stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n (fibConstConj s t * x) /
        stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦
      fibRatio s t ^ k * (symPowAt s t η (stIntegral s t α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (stIntegral s t α η) (x * fibRatio s t ^ k)))
    (hsa : Summable fun n : ℕ ↦
      a * (stDeformedPow a b u n * symPowAt s t η (stIntegral s t α η) n x / stFact s t n))
    (hsb : Summable fun n : ℕ ↦
      b * (stDeformedPow a b u n *
        symPowAt s t η (fun r ↦ u * stIntegral s t α η r) n x / stFact s t n))
    (hβ_sum : Summable fun n : ℕ ↦
      fibRatio s t ^ n * (β (x * fibRatio s t ^ n) * stPantographCompAt s t η a b u
        (stIntegral s t α η) (fibConstConj s t * (x * fibRatio s t ^ n)))) :
    let A := stIntegral s t α η; let I := stPantographCompAt s t η a b u A
    let N := fun r ↦ a * I r + b * stPantographCompAt s t η a b u (fun w ↦ u * A w) r
    let y := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConstConj s t * w)) η r + G r)
    y η = G η ∧
      stDeriv s t y x + α x * (N x / I (fibConstConj s t * x)) * y (fibConst s t * x) = β x := by
  intro A I N y; refine ⟨by simp [y, I], ?_⟩
  have hdI : stDeriv s t I x = N x * α x := by
    have hchain := stDeriv_stPantographCompAt hφ hdisc hq0 hne η a b u A hx h1 h2 hjack hsa hsb
    rwa [stDeriv_stIntegral hφ hdisc α η hx hα_sum] at hchain
  have hsol := stDeriv_integratingFactor_sol_symmetric hφ hdisc I β G η hG hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rw [hdI, mul_comm (N x) (α x), mul_div_assoc] at hsol; exact hsol

private theorem jacksonIntegral_id_half (r : ℂ) :
    jacksonIntegral (1 / 2 : ℂ) id r = (2 / 3 : ℂ) * r ^ 2 := by
  rw [QCalculus.jacksonIntegral_def]
  have hterm : ∀ n : ℕ, (1 / 2 : ℂ) ^ n * (r * (1 / 2 : ℂ) ^ n) = r * ((1 / 4 : ℂ) ^ n) := fun n ↦
    by rw [show (1 / 4 : ℂ) = (1 / 2 : ℂ) * (1 / 2 : ℂ) by norm_num, mul_pow]; ring
  simp_rw [id_eq, hterm, tsum_mul_left]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 4 : ℂ)‖ < 1)]; ring

private theorem stExpCompAt_zero_u (s t η : ℂ) (f : ℂ → ℂ) (r : ℂ) :
    stExpCompAt s t η 0 f r = 1 + symPowAt s t η f 1 r := by
  rw [stExpCompAt_def, stCompAt_def, tsum_eq_sum (s := {0, 1})]
  · simp
  · intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [zero_pow (Nat.choose_pos (by omega)).ne', zero_mul, zero_mul, zero_div]

private theorem stIntegral_zero_fn (s t a b : ℂ) : stIntegral s t (fun _ ↦ (0 : ℂ)) a b = 0 := by
  rw [stIntegral_def, stIntegralFromZero_def, stIntegralFromZero_def,
    QCalculus.jacksonIntegral_def, QCalculus.jacksonIntegral_def]; simp

/-- Counterexample to the literal $d_q$-integral statement of Theorem 3: for
$(s, t) = (3, -2)$, $a = 0 \ne -1 = -b$, $u = 0$, $\alpha(r) = r$, $\beta(r) = 0$, $G \equiv 1$,
$\eta = 1 > 0$, and $x = 2$, $A_q(r) = \int_1^r w\,d_q w$ satisfies
$\mathbf{D}_{3,-2} A_q(2) = 4 \ne 2 = \alpha(2)$ and the literal formula fails Eq. (15) with
coefficient $\alpha(2)$. -/
theorem theorem3_literal_dq_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let η : ℂ := 1; let α : ℂ → ℂ := id
    let A : ℂ → ℂ := jacksonIntegralInterval (fibRatio s t) α η
    let I : ℂ → ℂ := stPantographCompAt s t η 0 1 0 A
    let N : ℂ → ℂ := fun r ↦ 0 * I r + 1 * stPantographCompAt s t η 0 1 0 (fun w ↦ 0 * A w) r
    let y : ℂ → ℂ := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ 0 * I (fibConst s t * w)) η r + 1)
    stDeriv s t A 2 ≠ α 2 ∧
      stDeriv s t y 2 + α 2 * (N 2 / I (fibConst s t * 2)) * y (fibConstConj s t * 2) ≠ 0 := by
  intro s t η α A I N y
  have hφ : fibConst s t = 2 := fibConst_3_n2; have hφ' : fibConstConj s t = 1 := fibConstConj_3_n2
  have hq : fibRatio s t = 1 / 2 := fibRatio_3_n2
  have hφne : fibConst s t ≠ 0 := by rw [hφ]; norm_num
  have hA : ∀ r : ℂ, A r = (2 / 3 : ℂ) * r ^ 2 - (2 / 3 : ℂ) := fun r ↦ by
    simp only [A, QCalculus.jacksonIntegralInterval_def, hq, α, jacksonIntegral_id_half]; ring
  have hdA : ∀ r ≠ 0, stDeriv s t A r = 2 * r := fun r hr ↦ by
    rw [show A = fun w ↦ (2 / 3 : ℂ) * w ^ 2 - (2 / 3 : ℂ) from funext hA,
      stDeriv_sub hφne _ _ hr, stDeriv_const, sub_zero, stDeriv_const_mul hφne _ _ hr,
      stDeriv_pow hφne (by norm_num [s, t]) 2 r, stNum_3_n2 2]; norm_num; ring
  have hsym1 : ∀ r : ℂ, symPowAt s t η A 1 r = (2 / 3 : ℂ) * r ^ 2 - (2 / 3 : ℂ) := fun r ↦ by
    rw [symPowAt_succ, stNum_one, one_mul,
      stIntegral_congr_ne_zero hφne (by rw [hq]; norm_num) (g := fun w ↦ 2 * w ^ 1)
        (fun w hw ↦ by rw [symPowAt_zero, one_mul, hdA w hw, pow_one]) η r,
      stIntegral_const_mul, stIntegral_pow hφne (by norm_num [s, t]) (by rw [hq]; norm_num) 1 η r,
      stNum_3_n2 2]; simp only [η]; norm_num; ring
  have hI : ∀ r : ℂ, I r = (1 / 3 : ℂ) + (2 / 3 : ℂ) * r ^ 2 := fun r ↦ by
    simp only [I, stPantographCompAt_zero_one, stExpCompAt_zero_u, hsym1 r]; ring
  have hN : N 2 = 1 := by
    have hzero_sym : symPowAt s t η (fun _ ↦ (0 : ℂ)) 1 2 = 0 := by
      rw [symPowAt_succ, stNum_one, one_mul,
        show (fun w ↦ symPowAt s t η (fun _ ↦ (0 : ℂ)) 0 w *
          stDeriv s t (fun _ ↦ (0 : ℂ)) w) = fun _ ↦ (0 : ℂ) by ext w; simp,
        stIntegral_zero_fn]
    simp only [N, zero_mul, zero_add, one_mul, stPantographCompAt_zero_one, stExpCompAt_zero_u]
    rw [hzero_sym, add_zero]
  have hy : ∀ r : ℂ, y r = 1 / I r := fun r ↦ by
    simp only [y, show (fun w ↦ 0 * I (fibConst s t * w)) = fun _ ↦ (0 : ℂ) by ext w; simp,
      stIntegral_zero_fn, zero_add, mul_one]
  refine ⟨by rw [hdA 2 (by norm_num)]; norm_num [α], ?_⟩
  rw [stDeriv_of_ne_zero hφne y (by norm_num), hφ, hφ', hy, hy, hI, hI, hN]; norm_num [α]

/-- Counterexample to the literal constant-initial-value formula in Theorem 3 (missing
$+\xi$): at $x = \eta$, the formula evaluates to $0 \ne 1$. -/
theorem theorem3_literal_eq16_missing_xi_counterexample (s t η a b u : ℂ) (α β : ℂ → ℂ) :
    let I := stPantographCompAt s t η a b u (stIntegral s t α η)
    let yLit := fun r ↦ (1 / I r) * stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r
    yLit η ≠ (1 : ℂ) := by
  intro I yLit; simp [yLit]

/-! ### Corollary 3 and Example 2 -/

/-- Corollary 3 (repaired with $A(x) = \int_\eta^x \alpha(r)\,d_{s,t}r$ and
$G \in \mathbb{P}_{s,t}$): exponential specialization $(a, b) = (0, 1)$ of Theorem 3. -/
theorem corollary3_qPeriodic {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η u : ℂ)
    (α β G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (x * fibRatio s t ^ n))
    (hIφ : stExpCompAt s t η u (stIntegral s t α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stExpCompAt s t η u (stIntegral s t α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * symPowAt s t η (stIntegral s t α η) n (fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦ u ^ (n.choose 2) *
      symPowAt s t η (stIntegral s t α η) n (fibConstConj s t * x) / stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦ fibRatio s t ^ k *
      (symPowAt s t η (stIntegral s t α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (stIntegral s t α η) (x * fibRatio s t ^ k)))
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * (β (x * fibRatio s t ^ n) *
      stExpCompAt s t η u (stIntegral s t α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let A := stIntegral s t α η
    let I := stExpCompAt s t η u A
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + G r)
    y η = G η ∧
      stDeriv s t y x +
        α x * (stExpCompAt s t η u (fun w ↦ u * A w) x / I (fibConst s t * x)) *
          y (fibConstConj s t * x) = β x := by
  intro A I y
  refine ⟨by simp [y, I], ?_⟩
  have hdI : stDeriv s t I x = stExpCompAt s t η u (fun w ↦ u * A w) x * α x := by
    have hchain := stDeriv_stExpCompAt hφ hdisc hq0 hne η u A hx h1 h2 hjack
    rwa [stDeriv_stIntegral hφ hdisc α η hx hα_sum] at hchain
  have hsol := stDeriv_integratingFactor_sol hφ hdisc I β G η hG hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rw [hdI] at hsol
  have hrew : stExpCompAt s t η u (fun w ↦ u * A w) x * α x / I (fibConst s t * x) =
      α x * (stExpCompAt s t η u (fun w ↦ u * A w) x / I (fibConst s t * x)) := by ring
  rwa [hrew] at hsol

/-- Corollary 3 (constant initial value $y(\eta) = \xi$). -/
theorem corollary3_const {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq0 : fibRatio s t ≠ 0) (hne : ∀ n : ℕ, stNum s t (n + 1) ≠ 0) (η u ξ : ℂ)
    (α β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (hα_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * α (x * fibRatio s t ^ n))
    (hIφ : stExpCompAt s t η u (stIntegral s t α η) (fibConst s t * x) ≠ 0)
    (hIφ' : stExpCompAt s t η u (stIntegral s t α η) (fibConstConj s t * x) ≠ 0)
    (h1 : Summable fun n : ℕ ↦
      u ^ (n.choose 2) * symPowAt s t η (stIntegral s t α η) n (fibConst s t * x) / stFact s t n)
    (h2 : Summable fun n : ℕ ↦ u ^ (n.choose 2) *
      symPowAt s t η (stIntegral s t α η) n (fibConstConj s t * x) / stFact s t n)
    (hjack : ∀ n : ℕ, Summable fun k : ℕ ↦ fibRatio s t ^ k *
      (symPowAt s t η (stIntegral s t α η) n (x * fibRatio s t ^ k) *
        stDeriv s t (stIntegral s t α η) (x * fibRatio s t ^ k)))
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n * (β (x * fibRatio s t ^ n) *
      stExpCompAt s t η u (stIntegral s t α η) (fibConst s t * (x * fibRatio s t ^ n)))) :
    let A := stIntegral s t α η
    let I := stExpCompAt s t η u A
    let y := fun r ↦ (1 / I r) * (stIntegral s t (fun w ↦ β w * I (fibConst s t * w)) η r + ξ)
    y η = ξ ∧
      stDeriv s t y x +
        α x * (stExpCompAt s t η u (fun w ↦ u * A w) x / I (fibConst s t * x)) *
          y (fibConstConj s t * x) = β x :=
  corollary3_qPeriodic hφ hdisc hq0 hne η u α β (fun _ ↦ ξ) (isQPeriodic_const s t ξ) hx
    hα_sum hIφ hIφ' h1 h2 hjack hβ_sum

/-- Scaling identity for monomial $(s,t)$-exponential compositions:
$\exp_{s,t}[(\varphi_{s,t} x)^n, u] = \exp_{s,t}[\varphi_{s,t}^n x^n, u]$. -/
theorem stExpCompAt_pow_fibConst_mul {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) (u : ℂ) (n : ℕ) (x : ℂ) :
    stExpCompAt s t 0 u (fun r ↦ r ^ n) (fibConst s t * x) =
      stExpCompAt s t 0 u (fun r ↦ fibConst s t ^ n * r ^ n) x := by
  rw [stExpCompAt_def, stExpCompAt_def, stCompAt_def, stCompAt_def]
  refine tsum_congr fun k ↦ ?_
  rw [← symPow_def, symPow_pow_mul hφ hdisc hq n k (fibConst s t) x,
    symPow_def, symPowAt_const_mul hφ hq0, ← pow_mul, mul_comm n k]

private theorem sum_pred_mul_eq (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range k, ((j + 1) * n - 1) = n * k.choose 2 + (n - 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ k 1, Nat.choose_one_right]
    have hpos : 1 ≤ (k + 1) * n := Nat.mul_pos (Nat.succ_pos k) hn
    zify [hn, hpos]; ring

private theorem summable_stExpCompAt_pow_series {s t u : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hu : ‖u‖ < ‖fibConst s t‖ ^ n) (r : ℂ) :
    Summable fun k : ℕ ↦ u ^ (k.choose 2) * symPowAt s t 0 (fun w ↦ w ^ n) k r / stFact s t k := by
  have hφpos : 0 < ‖fibConst s t‖ := norm_pos_iff.mpr hφ
  have hq1 : fibRatio s t ≠ 1 := LucasSequence.fibRatio_ne_one hφ hdisc
  set C : ℝ := ‖1 - fibRatio s t‖ / (1 - ‖fibRatio s t‖)
  have hCpos : 0 < C := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq1.symm)) (sub_pos.mpr hq)
  set ρ : ℝ := ‖u‖ / ‖fibConst s t‖ ^ n
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one (pow_pos hφpos n)).mpr hu
  set M : ℝ := ‖stNum s t n‖ * C * ‖r‖ ^ n / ‖fibConst s t‖ ^ (n - 1)
  have hdom : Summable fun k : ℕ ↦ ρ ^ (k.choose 2) * M ^ k := by
    have htend : Tendsto (fun K : ℕ ↦ ρ ^ K * M) atTop (𝓝 (0 * M)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const M
    rw [zero_mul] at htend
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    filter_upwards [Filter.eventually_ge_atTop (2 * K + 1)] with k hk
    rw [Real.norm_of_nonneg (by positivity)]
    have hch : K * k ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have : 2 * (K * k) ≤ k * (k - 1) := by
        rw [show 2 * (K * k) = k * (2 * K) by ring]; exact Nat.mul_le_mul_left k (by omega)
      omega
    calc ρ ^ (k.choose 2) * M ^ k ≤ (ρ ^ K) ^ k * M ^ k := by
            rw [← pow_mul]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ0 hρ1.le hch) (by positivity)
      _ = (ρ ^ K * M) ^ k := (mul_pow _ _ k).symm
      _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hK.le k
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have hfact : stFact s t k ≠ 0 := stFact_ne_zero hφ hdisc hq k
  rw [← symPow_def, symPow_pow hφ hdisc hq hn k r,
    show u ^ (k.choose 2) * ((stFact s t k * stNum s t n ^ k /
        ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n)) * r ^ (k * n)) / stFact s t k =
      u ^ (k.choose 2) * stNum s t n ^ k * r ^ (k * n) /
        ∏ j ∈ Finset.range k, stNum s t ((j + 1) * n) by field_simp [hfact],
    norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_prod]
  have hprod_ge : ‖fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k ≤
      ∏ j ∈ Finset.range k, ‖stNum s t ((j + 1) * n)‖ := by
    rw [show ‖fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k =
        ∏ j ∈ Finset.range k, (‖fibConst s t‖ ^ ((j + 1) * n - 1) * C⁻¹) by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_pred_mul_eq n k hn,
        Finset.prod_const, Finset.card_range]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.pos_iff_ne_zero.mp (Nat.mul_pos (Nat.succ_pos j) hn))
    rw [hm, stNum_succ_eq_pow_mul_qInt hφ hdisc m, QCalculus.qInt_eq_one_sub_pow_div hq1,
      norm_mul, norm_pow, norm_div, Nat.succ_sub_one]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hφpos.le m)
    rw [show C⁻¹ = (1 - ‖fibRatio s t‖) / ‖1 - fibRatio s t‖ by simp [C]]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    have hpow : ‖fibRatio s t‖ ^ (m + 1) ≤ ‖fibRatio s t‖ := by
      rw [pow_succ]; exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hq.le)
        (norm_nonneg _)).trans_eq (one_mul _)
    have htri : 1 - ‖fibRatio s t ^ (m + 1)‖ ≤ ‖1 - fibRatio s t ^ (m + 1)‖ := by
      simpa [norm_one] using norm_sub_norm_le (1 : ℂ) (fibRatio s t ^ (m + 1))
    rw [norm_pow] at htri; linarith
  calc ‖u‖ ^ (k.choose 2) * ‖stNum s t n‖ ^ k * ‖r‖ ^ (k * n) /
        ∏ j ∈ Finset.range k, ‖stNum s t ((j + 1) * n)‖
      ≤ ‖u‖ ^ (k.choose 2) * ‖stNum s t n‖ ^ k * ‖r‖ ^ (k * n) /
          (‖fibConst s t‖ ^ (n * k.choose 2 + (n - 1) * k) * C⁻¹ ^ k) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hprod_ge
    _ = ρ ^ (k.choose 2) * M ^ k := by
        simp only [ρ, M]
        rw [div_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add,
          inv_pow, mul_comm k n]; field_simp [hφpos.ne', hCpos.ne']

/-- Repaired Example 2: for $n \ge 1$ and $|u| < |\varphi_{s,t}|^n$, let
$I(x) = \exp_{s,t}[x^n, u]$ and $y(x) = (I(x) - 1)/(\{n\}_{s,t} I(x)) + \xi / I(x)$. Then
$y(0) = \xi$, $y(x)$ matches the integral representation via Example 1, and $y$ satisfies the
repaired differential equation with factor $\{n\}_{s,t}$ and ratio
$\exp_{s,t}[u x^n, u] / \exp_{s,t}[\varphi_{s,t}^n x^n, u]$. -/
theorem example2_repaired {s t u ξ : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hu : ‖u‖ < ‖fibConst s t‖ ^ n) {x : ℂ} (hx : x ≠ 0)
    (hIφ : stExpCompAt s t 0 u (fun r ↦ r ^ n) (fibConst s t * x) ≠ 0)
    (hIφ' : stExpCompAt s t 0 u (fun r ↦ r ^ n) (fibConstConj s t * x) ≠ 0) :
    let I := stExpCompAt s t 0 u (fun r ↦ r ^ n)
    let y := fun r ↦ (I r - 1) / (stNum s t n * I r) + ξ / I r
    y 0 = ξ ∧
      y x = (1 / I x) *
        (stIntegral s t (fun r ↦ r ^ (n - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ n) r) 0 x +
          ξ) ∧
      stDeriv s t y x +
        stNum s t n * x ^ (n - 1) *
          (stExpCompAt s t 0 u (fun w ↦ u * w ^ n) x /
            stExpCompAt s t 0 u (fun w ↦ fibConst s t ^ n * w ^ n) x) *
          y (fibConstConj s t * x) =
        x ^ (n - 1) *
          (stExpCompAt s t 0 u (fun w ↦ u * w ^ n) x /
            stExpCompAt s t 0 u (fun w ↦ fibConst s t ^ n * w ^ n) x) := by
  intro I y
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  have hne : ∀ k : ℕ, stNum s t (k + 1) ≠ 0 := fun k ↦ stNum_succ_ne_zero hφ hdisc hq k
  refine ⟨by simp [y, I], ?_, ?_⟩
  · have hint : stIntegral s t
        (fun r ↦ r ^ (m + 1 - 1) * stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) r) 0 x =
        (I x - 1) / stNum s t (m + 1) := by
      rw [eq_div_iff (hne m), mul_comm]; exact example1_ftc hφ hdisc hq hq0 hn hu x
    rw [hint]; simp only [y, div_eq_mul_inv, mul_inv]; ring
  · have hjack : ∀ k : ℕ, Summable fun j : ℕ ↦
        fibRatio s t ^ j * (symPowAt s t 0 (fun w ↦ w ^ (m + 1)) k (x * fibRatio s t ^ j) *
          stDeriv s t (fun w ↦ w ^ (m + 1)) (x * fibRatio s t ^ j)) := fun k ↦ by
      set c : ℂ := (stFact s t k * stNum s t (m + 1) ^ k /
          ∏ i ∈ Finset.range k, stNum s t ((i + 1) * (m + 1))) *
        stNum s t (m + 1) * x ^ (k * (m + 1) + m)
      have hnorm : ‖fibRatio s t ^ ((k + 1) * (m + 1))‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by positivity)
      refine ((summable_geometric_of_norm_lt_one hnorm).mul_left c).congr fun j ↦ ?_
      rw [← symPow_def, symPow_pow hφ hdisc hq hn k, stDeriv_pow hφ hdisc (m + 1),
        Nat.add_sub_cancel, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
        show (k + 1) * (m + 1) * j = j + (j * (k * (m + 1)) + j * m) by ring, pow_add, pow_add]
      simp only [c, Nat.succ_eq_add_one, pow_add]; ring
    have hdI : stDeriv s t I x =
        stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) x * (stNum s t (m + 1) * x ^ m) := by
      rw [stDeriv_stExpCompAt hφ hdisc hq0 hne 0 u (fun w ↦ w ^ (m + 1)) hx
        (summable_stExpCompAt_pow_series hφ hdisc hq hn hu _)
        (summable_stExpCompAt_pow_series hφ hdisc hq hn hu _) hjack,
        stDeriv_pow hφ hdisc (m + 1) x, Nat.add_sub_cancel]
    let H : ℂ → ℂ := fun r ↦ (I r - 1) / stNum s t (m + 1) + ξ
    have hy_eq : (fun r ↦ (1 / I r) * H r) = y := by
      ext r; simp only [y, H, div_eq_mul_inv, mul_inv]; ring
    have hdH : stDeriv s t H x = stDeriv s t I x / stNum s t (m + 1) := by
      rw [show H = fun r ↦ (1 / stNum s t (m + 1)) * (I r - 1) + ξ by ext r; simp only [H]; ring,
        stDeriv_add hφ _ _ hx, stDeriv_const, add_zero, stDeriv_const_mul hφ _ _ hx,
        stDeriv_sub hφ _ _ hx, stDeriv_const, sub_zero]; ring
    have hmain := stDeriv_div_ifactor hφ I H hx hIφ hIφ'
    rw [hy_eq, congrFun hy_eq (fibConstConj s t * x), hdH, hdI] at hmain
    rw [← stExpCompAt_pow_fibConst_mul hφ hdisc hq hq0 u (m + 1) x]
    rw [show stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) x * (stNum s t (m + 1) * x ^ m) /
        I (fibConst s t * x) = stNum s t (m + 1) * x ^ m *
        (stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) x / I (fibConst s t * x)) by ring,
      show stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) x * (stNum s t (m + 1) * x ^ m) /
        stNum s t (m + 1) / I (fibConst s t * x) =
        x ^ m * (stExpCompAt s t 0 u (fun w ↦ u * w ^ (m + 1)) x / I (fibConst s t * x)) by
        field_simp [hne m, hIφ]] at hmain
    simpa only [Nat.succ_sub_one] using hmain

/-- Counterexample to the literal equation of Example 2 (missing $\{n\}_{s,t}$ and ratio
factor on the right-hand side): at $(s, t) = (3, -2)$, $n = 2$, $u = 0$, $\xi = 0$, $x = 1$,
$y(r) = (\exp_{3,-2}[r^2, 0] - 1)/(\{2\}_{3,-2} \exp_{3,-2}[r^2, 0])$ yields LHS $2/15 \ne 1$. -/
theorem example2_literal_counterexample :
    let s : ℂ := 3; let t : ℂ := -2
    let I : ℂ → ℂ := stExpCompAt s t 0 0 (fun r ↦ r ^ 2)
    let y : ℂ → ℂ := fun r ↦ (I r - 1) / (stNum s t 2 * I r)
    stDeriv s t y 1 + (1 : ℂ) ^ (2 - 1) *
        (stExpCompAt s t 0 0 (fun w ↦ 0 * w ^ 2) 1 /
          stExpCompAt s t 0 0 (fun w ↦ fibConst s t ^ 2 * w ^ 2) 1) *
        y (fibConstConj s t * 1) ≠ (1 : ℂ) ^ (2 - 1) := by
  intro s t I y
  have hφ : fibConst s t = 2 := fibConst_3_n2; have hφ' : fibConstConj s t = 1 := fibConstConj_3_n2
  have hq : fibRatio s t = 1 / 2 := fibRatio_3_n2
  have hφne : fibConst s t ≠ 0 := by rw [hφ]; norm_num
  have hq0 : fibRatio s t ≠ 0 := by rw [hq]; norm_num
  have hsym_sq : ∀ r : ℂ, symPowAt s t 0 (fun w ↦ w ^ 2) 1 r = r ^ 2 := fun r ↦ by
    rw [← symPow_def, symPow_pow hφne (by norm_num [s, t]) (by rw [hq]; norm_num)
      (by norm_num : 1 ≤ 2) 1 r]
    simp only [stFact_one, pow_one, Finset.prod_range_one, zero_add, one_mul]
    have hne : stNum s t 2 ≠ 0 := by rw [stNum_3_n2]; norm_num
    field_simp [hne]
  have hI : ∀ r : ℂ, I r = 1 + r ^ 2 := fun r ↦ by simp only [I, stExpCompAt_zero_u, hsym_sq]
  have hI0 : stExpCompAt s t 0 0 (fun w ↦ 0 * w ^ 2) 1 = 1 := by
    rw [stExpCompAt_zero_u, symPowAt_const_mul hφne hq0]; simp
  have hIφ2 : stExpCompAt s t 0 0 (fun w ↦ fibConst s t ^ 2 * w ^ 2) 1 = 5 := by
    rw [stExpCompAt_zero_u, symPowAt_const_mul hφne hq0, hsym_sq, hφ]; norm_num
  rw [stDeriv_of_ne_zero hφne y one_ne_zero, hI0, hIφ2, hφ, hφ']
  simp only [y, hI]; rw [stNum_3_n2 2]; norm_num

/-! ### Corollary 4: non-constant $\alpha$ counterexamples and constant-$\alpha$ repair -/

private noncomputable def c4Coeff (c : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (k.choose 2) * (3 * c) ^ k / ∏ j ∈ Finset.range k, ((2 : ℝ) ^ (2 * (j + 1)) - 1)

private theorem c4Coeff_zero (c : ℝ) : c4Coeff c 0 = 1 := by simp [c4Coeff]
private theorem c4Coeff_one (c : ℝ) : c4Coeff c 1 = c := by simp [c4Coeff]; ring

private theorem c4Coeff_two (c : ℝ) : c4Coeff c 2 = (2 / 5 : ℝ) * c ^ 2 := by
  simp only [c4Coeff, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]; norm_num; ring

private theorem c4Coeff_succ (c : ℝ) (k : ℕ) :
    c4Coeff c (k + 1) =
      c4Coeff c k * ((2 : ℝ) ^ k * (3 * c) / ((2 : ℝ) ^ (2 * (k + 1)) - 1)) := by
  simp only [c4Coeff, Finset.prod_range_succ, Nat.choose_succ_succ k 1, Nat.choose_one_right,
    pow_add, pow_succ]
  rw [div_mul_div_comm]; congr 1; ring

private theorem c4Coeff_nonneg {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : 0 ≤ c4Coeff c k :=
  div_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (j + 1)) := one_le_pow₀ (by norm_num); linarith)

private theorem c4Coeff_le {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : c4Coeff c k ≤ c ^ k := by
  induction k with
  | zero => simp [c4Coeff_zero]
  | succ k ih =>
    rw [c4Coeff_succ, pow_succ]
    have hpow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (4 : ℝ) ^ k := by
      rw [Nat.mul_add, pow_add, pow_mul]; norm_num; ring
    have hden_ge : 3 * (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * (k + 1)) - 1 := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith
    have hden_pos : 0 < (2 : ℝ) ^ (2 * (k + 1)) - 1 := by
      have : (0 : ℝ) < 3 * (4 : ℝ) ^ k := by positivity
      linarith
    have hstep : (2 : ℝ) ^ k * (3 * c) / ((2 : ℝ) ^ (2 * (k + 1)) - 1) ≤ c := by
      rw [div_le_iff₀ hden_pos]
      have : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      nlinarith
    exact mul_le_mul ih hstep (div_nonneg (by positivity) hden_pos.le) (pow_nonneg hc k)

private theorem stExpCompAt_3_n2_quad (c x : ℝ) :
    stExpCompAt 3 (-2) 0 (fibConst 3 (-2)) (fun r ↦ (c : ℂ) * r ^ 2) (x : ℂ) =
      ((∑' k : ℕ, c4Coeff c k * x ^ (2 * k)) : ℝ) := by
  have hφne : fibConst 3 (-2) ≠ 0 := by rw [fibConst_3_n2]; norm_num
  have hdisc : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0 := by norm_num
  have hqnorm : ‖fibRatio 3 (-2)‖ < 1 := by rw [fibRatio_3_n2]; norm_num
  have hq0 : fibRatio 3 (-2) ≠ 0 := by rw [fibRatio_3_n2]; norm_num
  rw [stExpCompAt_def, stCompAt_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  rw [fibConst_3_n2, symPowAt_const_mul hφne hq0, ← symPow_def,
    symPow_pow hφne hdisc hqnorm (by norm_num : 1 ≤ 2) k (x : ℂ)]
  have hfact : stFact 3 (-2) k ≠ 0 := stFact_ne_zero hφne hdisc hqnorm k
  have hprod : (∏ j ∈ Finset.range k, stNum 3 (-2) ((j + 1) * 2)) =
      ((∏ j ∈ Finset.range k, ((2 : ℝ) ^ (2 * (j + 1)) - 1)) : ℝ) := by
    push_cast; exact Finset.prod_congr rfl fun j _ ↦ by rw [stNum_3_n2, mul_comm (j + 1) 2]
  rw [hprod, show stNum 3 (-2) 2 = 3 by rw [stNum_3_n2]; norm_num]
  simp only [c4Coeff, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [mul_comm k 2]; field_simp [hfact]; ring

private theorem c4_quad_summable {c r : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hr : |r| ≤ 1 / 2) :
    Summable fun k : ℕ ↦ c4Coeff c k * r ^ (2 * k) := by
  have hgeom : Summable fun k : ℕ ↦ (c * r ^ 2) ^ k :=
    summable_geometric_of_lt_one (by positivity) <| by
      have : r ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg r) hr 2
      nlinarith
  refine Summable.of_nonneg_of_le
    (fun k ↦ mul_nonneg (c4Coeff_nonneg hc0 k) (by rw [pow_mul]; positivity)) (fun k ↦ ?_) hgeom
  rw [mul_pow, pow_mul]
  exact mul_le_mul_of_nonneg_right (c4Coeff_le hc0 k) (pow_nonneg (sq_nonneg r) k)

private theorem c4_quad_counterexample_of_ne {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {A : ℂ → ℂ} (hA : A = fun r ↦ (c : ℂ) * r ^ 2)
    (hne : (∑' k : ℕ, c4Coeff c k * (1 / 5 : ℝ) ^ (2 * k)) -
        (∑' k : ℕ, c4Coeff c k * (1 / 10 : ℝ) ^ (2 * k)) ≠
      (1 / 10 : ℝ) ^ 2 * (∑' k : ℕ, c4Coeff c k * (1 / 5 : ℝ) ^ (2 * k))) :
    let I : ℂ → ℂ := stExpCompAt 3 (-2) 0 (fibConst 3 (-2)) A
    let y : ℂ → ℂ := fun r ↦
      (1 / I r) * (stIntegral 3 (-2) (fun w ↦ 0 * I (fibConst 3 (-2) * w)) 0 r + 1)
    stDeriv 3 (-2) y (1 / 10 : ℂ) +
        (1 / 10 : ℂ) * y (fibConstConj 3 (-2) * (1 / 10 : ℂ)) ≠ 0 := by
  intro I y
  have hφne : fibConst 3 (-2) ≠ 0 := by rw [fibConst_3_n2]; norm_num
  set S1 : ℝ := ∑' k : ℕ, c4Coeff c k * (1 / 10 : ℝ) ^ (2 * k)
  set S2 : ℝ := ∑' k : ℕ, c4Coeff c k * (1 / 5 : ℝ) ^ (2 * k)
  have hS1_ge : (1 : ℝ) ≤ S1 := by
    simpa only [c4Coeff_zero, mul_zero, pow_zero, mul_one] using
      (c4_quad_summable hc0 hc1 (by norm_num : |(1 / 10 : ℝ)| ≤ 1 / 2)).le_tsum 0
        fun k _ ↦ mul_nonneg (c4Coeff_nonneg hc0 k) (by positivity)
  have hS2_ge : (1 : ℝ) ≤ S2 := by
    simpa only [c4Coeff_zero, mul_zero, pow_zero, mul_one] using
      (c4_quad_summable hc0 hc1 (by norm_num : |(1 / 5 : ℝ)| ≤ 1 / 2)).le_tsum 0
        fun k _ ↦ mul_nonneg (c4Coeff_nonneg hc0 k) (by positivity)
  have hI1 : I (1 / 10 : ℂ) = (S1 : ℂ) := by
    rw [show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl]
    simp only [I, hA]; exact stExpCompAt_3_n2_quad c (1 / 10)
  have hI2 : I (2 * (1 / 10 : ℂ)) = (S2 : ℂ) := by
    rw [show (2 : ℂ) * (1 / 10 : ℂ) = ((1 / 5 : ℝ) : ℂ) by push_cast; ring]
    simp only [I, hA]; exact stExpCompAt_3_n2_quad c (1 / 5)
  have hy : ∀ r : ℂ, y r = 1 / I r := fun r ↦ by
    simp only [y, show (fun w ↦ 0 * I (fibConst 3 (-2) * w)) = fun _ ↦ (0 : ℂ) by ext w; simp,
      stIntegral_zero_fn, zero_add, mul_one]
  rw [stDeriv_of_ne_zero hφne y (by norm_num), fibConst_3_n2, fibConstConj_3_n2, one_mul,
    hy, hy, hI1, hI2]
  have hS1_ne : (S1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hS2_ne : (S2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  intro heq
  have hmul : ((1 / 10 : ℂ) * (S1 : ℂ) * (S2 : ℂ)) *
      ((1 / (S2 : ℂ) - 1 / (S1 : ℂ)) / ((2 - 1) * (1 / 10 : ℂ)) +
        (1 / 10 : ℂ) * (1 / (S1 : ℂ))) = 0 := by rw [heq, mul_zero]
  rw [show ((1 / 10 : ℂ) * (S1 : ℂ) * (S2 : ℂ)) *
      ((1 / (S2 : ℂ) - 1 / (S1 : ℂ)) / ((2 - 1) * (1 / 10 : ℂ)) +
        (1 / 10 : ℂ) * (1 / (S1 : ℂ))) =
      (((1 / 10 : ℝ) ^ 2 * S2 - (S2 - S1) : ℝ) : ℂ) by
    push_cast; field_simp [hS1_ne, hS2_ne]; ring] at hmul
  exact hne (by linarith [Complex.ofReal_eq_zero.mp hmul])

/-- Counterexample to Corollary 4 for non-constant $\alpha$ (even after repairing
$d_q \mapsto d_{s,t}$): for $(s, t) = (3, -2)$, $\alpha(r) = r$, $\beta(r) = 0$, $\eta = 0$,
$\xi = 1$, and $A(r) = \int_0^r w\,d_{3,-2} w = r^2 / 3$, the formula
$y(r) = \mathrm{Exp}_{3,-2}[A(r)]^{-1}$ fails $\mathbf{D}_{3,-2} y(x) + x y(\varphi'_{3,-2} x)
= 0$ at $x = 1/10$. -/
theorem corollary4_nonconst_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let α : ℂ → ℂ := id
    let A : ℂ → ℂ := stIntegral s t α 0
    let I : ℂ → ℂ := stExpCompAt s t 0 (fibConst s t) A
    let y : ℂ → ℂ := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ 0 * I (fibConst s t * w)) 0 r + 1)
    stDeriv s t y (1 / 10 : ℂ) + α (1 / 10 : ℂ) * y (fibConstConj s t * (1 / 10 : ℂ)) ≠ 0 := by
  have hφne : fibConst 3 (-2) ≠ 0 := by rw [fibConst_3_n2]; norm_num
  have hdisc : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0 := by norm_num
  have hqnorm : ‖fibRatio 3 (-2)‖ < 1 := by rw [fibRatio_3_n2]; norm_num
  have hA : stIntegral 3 (-2) id 0 = fun r ↦ ((1 / 3 : ℝ) : ℂ) * r ^ 2 := by
    ext r
    rw [show (id : ℂ → ℂ) = fun w ↦ w ^ 1 by ext w; simp, stIntegral_zero_left,
      stIntegralFromZero_pow hφne hdisc hqnorm 1 r]
    change r ^ 2 / stNum 3 (-2) 2 = _; rw [stNum_3_n2 2]; norm_num; ring
  have hS1_sum := c4_quad_summable (c := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num : |(1 / 10 : ℝ)| ≤ 1 / 2)
  have hS2_sum := c4_quad_summable (c := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num : |(1 / 5 : ℝ)| ≤ 1 / 2)
  have hS2_ge : (1 : ℝ) + (1 / 3 : ℝ) * (1 / 5 : ℝ) ^ 2 ≤
      ∑' k : ℕ, c4Coeff (1 / 3) k * (1 / 5 : ℝ) ^ (2 * k) := by
    have hfin := hS2_sum.sum_le_tsum (Finset.range 2) fun k _ ↦
      mul_nonneg (c4Coeff_nonneg (by norm_num) k) (by positivity)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c4Coeff_zero,
      c4Coeff_one] at hfin; linarith
  have hdiff_lt : (∑' k : ℕ, c4Coeff (1 / 3) k * (1 / 5 : ℝ) ^ (2 * k)) -
      (∑' k : ℕ, c4Coeff (1 / 3) k * (1 / 10 : ℝ) ^ (2 * k)) <
      (1 / 10 : ℝ) ^ 2 * (∑' k : ℕ, c4Coeff (1 / 3) k * (1 / 5 : ℝ) ^ (2 * k)) := by
    let d : ℕ → ℝ := fun k ↦ c4Coeff (1 / 3) k * ((1 / 5 : ℝ) ^ (2 * k) - (1 / 10 : ℝ) ^ (2 * k))
    have hd_sum : Summable d := (hS2_sum.sub hS1_sum).congr fun k ↦ by simp only [d]; ring
    rw [← hS2_sum.tsum_sub hS1_sum,
      show (∑' k : ℕ, (c4Coeff (1 / 3) k * (1 / 5 : ℝ) ^ (2 * k) -
        c4Coeff (1 / 3) k * (1 / 10 : ℝ) ^ (2 * k))) = ∑' k : ℕ, d k from
        tsum_congr fun k ↦ by simp only [d]; ring,
      ← hd_sum.sum_add_tsum_nat_add 3]
    have hhead : ∑ k ∈ Finset.range 3, d k = (1 / 100 : ℝ) + (1 / 15000 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, d,
        c4Coeff_zero, c4Coeff_one, c4Coeff_two]; norm_num
    have htail_le : ∑' k : ℕ, d (k + 3) ≤ ((1 / 75 : ℝ) ^ 3) * (1 - 1 / 75 : ℝ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 75) (by norm_num),
        ← tsum_mul_left]
      refine ((summable_nat_add_iff 3).mpr hd_sum).tsum_le_tsum (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      have h1 : (1 / 5 : ℝ) ^ (2 * (k + 3)) - (1 / 10 : ℝ) ^ (2 * (k + 3)) ≤
          (1 / 25 : ℝ) ^ (k + 3) := by
        have hsq : (1 / 5 : ℝ) ^ (2 * (k + 3)) = (1 / 25 : ℝ) ^ (k + 3) := by
          rw [pow_mul]; norm_num
        have hpos : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (2 * (k + 3)) := by positivity
        linarith
      calc d (k + 3)
          ≤ (1 / 3 : ℝ) ^ (k + 3) * (1 / 25 : ℝ) ^ (k + 3) :=
            mul_le_mul (c4Coeff_le (by norm_num) (k + 3)) h1
              (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (by positivity)
        _ = (1 / 75 : ℝ) ^ 3 * (1 / 75 : ℝ) ^ k := by rw [← mul_pow, pow_add]; norm_num; ring
    rw [hhead]; nlinarith
  exact c4_quad_counterexample_of_ne (by norm_num) (by norm_num) hA hdiff_lt.ne

/-- Counterexample to the literal $d_q$-integral statement of Corollary 4 for non-constant
$\alpha$: for $(s, t) = (3, -2)$, $\alpha(r) = r$, $\beta(r) = 0$, $\eta = 0$, $\xi = 1$, and
$A_q(r) = \int_0^r w\,d_q w = \frac{2}{3} r^2$, the formula
$y(r) = \mathrm{Exp}_{3,-2}[A_q(r)]^{-1}$ fails $\mathbf{D}_{3,-2} y(x) + x y(\varphi'_{3,-2} x)
= 0$ at $x = 1/10$. -/
theorem corollary4_literal_dq_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let α : ℂ → ℂ := id
    let A : ℂ → ℂ := jacksonIntegralInterval (fibRatio s t) α 0
    let I : ℂ → ℂ := stExpCompAt s t 0 (fibConst s t) A
    let y : ℂ → ℂ := fun r ↦
      (1 / I r) * (stIntegral s t (fun w ↦ 0 * I (fibConst s t * w)) 0 r + 1)
    stDeriv s t y (1 / 10 : ℂ) + α (1 / 10 : ℂ) * y (fibConstConj s t * (1 / 10 : ℂ)) ≠ 0 := by
  have hA : jacksonIntegralInterval (fibRatio 3 (-2)) id 0 =
      fun r ↦ ((2 / 3 : ℝ) : ℂ) * r ^ 2 := by
    ext r
    rw [QCalculus.jacksonIntegralInterval_zero_left, fibRatio_3_n2, jacksonIntegral_id_half]
    push_cast; ring
  have hS1_sum := c4_quad_summable (c := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num : |(1 / 10 : ℝ)| ≤ 1 / 2)
  have hS2_sum := c4_quad_summable (c := 2 / 3) (by norm_num) (by norm_num)
    (by norm_num : |(1 / 5 : ℝ)| ≤ 1 / 2)
  have hS2_le : ∑' k : ℕ, c4Coeff (2 / 3) k * (1 / 5 : ℝ) ^ (2 * k) ≤ (1 - 2 / 75 : ℝ)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 75) (by norm_num)]
    refine hS2_sum.tsum_le_tsum (fun k ↦ ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    calc c4Coeff (2 / 3) k * (1 / 5 : ℝ) ^ (2 * k)
        ≤ (2 / 3 : ℝ) ^ k * (1 / 25 : ℝ) ^ k := by
          rw [pow_mul]; exact mul_le_mul (c4Coeff_le (by norm_num) k) (by norm_num)
            (by positivity) (by positivity)
      _ = (2 / 75 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have hdiff_ge : (2 / 100 : ℝ) ≤ (∑' k : ℕ, c4Coeff (2 / 3) k * (1 / 5 : ℝ) ^ (2 * k)) -
      (∑' k : ℕ, c4Coeff (2 / 3) k * (1 / 10 : ℝ) ^ (2 * k)) := by
    rw [← hS2_sum.tsum_sub hS1_sum]
    have h1 := (hS2_sum.sub hS1_sum).le_tsum 1 fun k _ ↦ by
      have : (1 / 10 : ℝ) ^ (2 * k) ≤ (1 / 5 : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      nlinarith [c4Coeff_nonneg (c := 2 / 3) (by norm_num) k]
    simp only [c4Coeff_one] at h1; linarith
  norm_num at hS2_le
  exact c4_quad_counterexample_of_ne (by norm_num) (by norm_num) hA (by linarith)

/-- Identification of the exponential composition for a constant integrand $\alpha \equiv c$:
$\mathrm{Exp}_{s,t}[\int_0^x c\,d_{s,t}r] = \mathrm{Exp}_{s,t}(c x)$. -/
theorem stExpCompAt_const_stIntegral {s t : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (hq0 : fibRatio s t ≠ 0) (c x : ℂ) :
    stExpCompAt s t 0 (fibConst s t) (stIntegral s t (fun _ ↦ c) 0) x = stExpPhi s t (c * x) := by
  have hA : stIntegral s t (fun _ ↦ c) 0 = fun r ↦ c * id r := by
    ext r
    rw [show (fun _ : ℂ ↦ c) = fun w ↦ c * w ^ 0 by ext w; simp, stIntegral_const_mul,
      stIntegral_zero_left, stIntegralFromZero_pow hφ hdisc hq 0 r]; simp
  rw [hA, stExpCompAt_def, stCompAt_def, stExpPhi_def, stExp_def]
  refine tsum_congr fun n ↦ ?_
  rw [symPowAt_const_mul hφ hq0, ← symPow_def, symPow_id hφ hdisc hq n x, mul_pow]; ring

/-- Repaired Corollary 4 for constant coefficient $\alpha \equiv c$ and $G \in \mathbb{P}_{s,t}$:
$y(x) = \mathrm{Exp}_{s,t}(c x)^{-1} (\int_0^x \beta(r) \mathrm{Exp}_{s,t}(c \varphi_{s,t} r)\,
d_{s,t} r + G(x))$ satisfies $y(0) = G(0)$ and $\mathbf{D}_{s,t} y(x) + c y(\varphi'_{s,t} x)
= \beta(x)$. -/
theorem corollary4_const_alpha_qPeriodic {s t c : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (β G : ℂ → ℂ)
    (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hcx : ‖(1 - fibRatio s t) * (c * (fibConst s t * x))‖ < 1)
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n *
      (β (x * fibRatio s t ^ n) * stExpPhi s t (c * (fibConst s t * (x * fibRatio s t ^ n))))) :
    let y := fun r ↦ (1 / stExpPhi s t (c * r)) *
      (stIntegral s t (fun w ↦ β w * stExpPhi s t (c * (fibConst s t * w))) 0 r + G r)
    y 0 = G 0 ∧ stDeriv s t y x + c * y (fibConstConj s t * x) = β x := by
  intro y; refine ⟨by simp [y], ?_⟩
  let I : ℂ → ℂ := fun r ↦ stExpPhi s t (c * r)
  have hIφ : I (fibConst s t * x) ≠ 0 := stExpPhi_ne_zero_of_disk hφ hdisc hq hcx
  have hIφ' : I (fibConstConj s t * x) ≠ 0 :=
    stExpPhi_ne_zero_of_disk hφ hdisc hq (norm_conj_disk_lt_one hφ hq hcx)
  have hdI : stDeriv s t I x = c * I (fibConst s t * x) := by
    simp only [I]
    rw [stDeriv_comp_mul_left hφ c (fun r ↦ stExpPhi s t r) hx,
      stDeriv_stExpPhi hφ hdisc hq (by
        rwa [show (1 - fibRatio s t) * (fibConst s t * (c * x)) =
          (1 - fibRatio s t) * (c * (fibConst s t * x)) by ring])]
    congr 2; ring
  have hsol := stDeriv_integratingFactor_sol hφ hdisc I β G 0 hG hx hIφ hIφ' hβ_sum
  dsimp only at hsol; rwa [hdI, mul_div_cancel_right₀ _ hIφ] at hsol

/-- Repaired Corollary 4 for constant coefficient $\alpha \equiv c$ and initial value
$y(0) = \xi$. -/
theorem corollary4_const_alpha_const {s t c ξ : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (β : ℂ → ℂ) {x : ℂ} (hx : x ≠ 0)
    (hcx : ‖(1 - fibRatio s t) * (c * (fibConst s t * x))‖ < 1)
    (hβ_sum : Summable fun n : ℕ ↦ fibRatio s t ^ n *
      (β (x * fibRatio s t ^ n) * stExpPhi s t (c * (fibConst s t * (x * fibRatio s t ^ n))))) :
    let y := fun r ↦ (1 / stExpPhi s t (c * r)) *
      (stIntegral s t (fun w ↦ β w * stExpPhi s t (c * (fibConst s t * w))) 0 r + ξ)
    y 0 = ξ ∧ stDeriv s t y x + c * y (fibConstConj s t * x) = β x :=
  corollary4_const_alpha_qPeriodic hφ hdisc hq β (fun _ ↦ ξ) (isQPeriodic_const s t ξ) hx hcx hβ_sum

/-! ### Examples 3, 4, and 5 -/

private theorem example3_poly_identity {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hφ' : fibConstConj s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1)
    (m : ℕ) {x : ℂ} (hx : x ≠ 0) :
    let P : ℂ → ℂ := fun r ↦
      ∑ k ∈ Finset.range (m + 1),
        fibConstConj s t ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) *
          (stFact s t m / stFact s t (m - k)) * r ^ (m - k)
    P (fibConstConj s t * x) - stDeriv s t P x = x ^ m := by
  intro P; set φ' := fibConstConj s t
  let term : ℕ → ℂ := fun k ↦
    φ' ^ (-(m * k : ℤ) + (k.choose 2 : ℤ)) * (stFact s t m / stFact s t (m - k)) * x ^ (m - k)
  have hPφ' : P (φ' * x) = ∑ k ∈ Finset.range (m + 1), term k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hexp : (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) + ((m - k : ℕ) : ℤ) =
        -(m * k : ℤ) + (k.choose 2 : ℤ) := by
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]; push_cast [hkm]; ring
    rw [mul_pow, show φ' ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) *
        (stFact s t m / stFact s t (m - k)) * (φ' ^ (m - k) * x ^ (m - k)) =
      (φ' ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) * φ' ^ ((m - k : ℕ) : ℤ)) *
        (stFact s t m / stFact s t (m - k)) * x ^ (m - k) by rw [zpow_natCast]; ring,
      ← zpow_add₀ hφ', hexp]
  have hdP : stDeriv s t P x = ∑ k ∈ Finset.range m, term (k + 1) := by
    simp only [P]
    rw [stDeriv_fun_sum (Finset.range (m + 1)) hφ _ hx, Finset.sum_range_succ,
      show stDeriv s t (fun r ↦ φ' ^ (-(m * (m + 1) : ℤ) + ((m + 1).choose 2 : ℤ)) *
        (stFact s t m / stFact s t (m - m)) * r ^ (m - m)) x = 0 by simp, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    rw [stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m - k) x,
      show m - k = (m - (k + 1)) + 1 by omega, Nat.add_sub_cancel, stFact_succ]
    have hne : stNum s t (m - (k + 1) + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq (m - (k + 1))
    have hfact_ne : stFact s t (m - (k + 1)) ≠ 0 := stFact_ne_zero hφ hdisc hq (m - (k + 1))
    simp only [term]
    rw [show -(m * ((k : ℤ) + 1)) + ((k + 1).choose 2 : ℤ) =
      -(m * ((k + 1 : ℕ) : ℤ)) + ((k + 1).choose 2 : ℤ) by push_cast; ring]
    field_simp [hne, hfact_ne]; ring
  rw [hPφ', hdP, Finset.sum_range_succ', add_sub_cancel_left]
  simp only [term, Nat.sub_zero, Nat.cast_zero, mul_zero, neg_zero,
    div_self (stFact_ne_zero hφ hdisc hq m)]; norm_num

/-- Example 3 (intermediate antiderivative identity):
$\mathbf{D}_{s,t}\left(-\left(\sum_{k=0}^m \varphi'_{s,t}{}^{-m(k+1) + \binom{k+1}{2}}
\frac{\{m\}_{s,t}!}{\{m-k\}_{s,t}!} x^{m-k}\right) \mathrm{Exp}_{s,t}(-x)\right) =
x^m \mathrm{Exp}_{s,t}(-\varphi_{s,t} x)$. -/
theorem example3_antideriv {s t : ℂ} (hφ : fibConst s t ≠ 0) (hφ' : fibConstConj s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (m : ℕ) {x : ℂ} (hx : x ≠ 0)
    (hx_disk : ‖(1 - fibRatio s t) * (fibConst s t * x)‖ < 1) :
    let P : ℂ → ℂ := fun r ↦
      ∑ k ∈ Finset.range (m + 1),
        fibConstConj s t ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) *
          (stFact s t m / stFact s t (m - k)) * r ^ (m - k)
    stDeriv s t (fun r ↦ -P r * stExpPhi s t (-r)) x =
      x ^ m * stExpPhi s t (-(fibConst s t * x)) := by
  intro P
  have hdE : stDeriv s t (fun r ↦ stExpPhi s t (-r)) x = -stExpPhi s t (-(fibConst s t * x)) := by
    rw [show (fun r ↦ stExpPhi s t (-r)) = fun r ↦ stExpPhi s t ((-1 : ℂ) * r) by ext r; ring_nf,
      stDeriv_comp_mul_left hφ (-1 : ℂ) (fun r ↦ stExpPhi s t r) hx,
      stDeriv_stExpPhi hφ hdisc hq (by
        rw [show (1 - fibRatio s t) * (fibConst s t * ((-1 : ℂ) * x)) =
          -((1 - fibRatio s t) * (fibConst s t * x)) by ring, norm_neg]; exact hx_disk),
      show fibConst s t * ((-1 : ℂ) * x) = -(fibConst s t * x) by ring]; ring
  rw [show (fun r ↦ -P r * stExpPhi s t (-r)) = fun r ↦ -(stExpPhi s t (-r) * P r) by ext r; ring,
    stDeriv_neg hφ _ hx, stDeriv_mul hφ (fun r ↦ stExpPhi s t (-r)) P hx, hdE]
  have hpoly := example3_poly_identity hφ hφ' hdisc hq m hx
  rw [show -(stExpPhi s t (-(fibConst s t * x)) * stDeriv s t P x +
      -stExpPhi s t (-(fibConst s t * x)) * P (fibConstConj s t * x)) =
      (P (fibConstConj s t * x) - stDeriv s t P x) * stExpPhi s t (-(fibConst s t * x)) by ring,
    hpoly]

/-- Example 3: for every $m \ge 0$ and $G \in \mathbb{P}_{s,t}$,
$y(x) = G(x) \mathrm{Exp}'_{s,t}(x) - \sum_{k=0}^m \varphi'_{s,t}{}^{-m(k+1) + \binom{k+1}{2}}
\frac{\{m\}_{s,t}!}{\{m-k\}_{s,t}!} x^{m-k}$ solves
$\mathbf{D}_{s,t} y(x) - y(\varphi'_{s,t} x) = x^m$ for all $x \ne 0$. -/
theorem example3_solution {s t : ℂ} (hφ : fibConst s t ≠ 0) (hφ' : fibConstConj s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (m : ℕ) (G : ℂ → ℂ)
    (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0) :
    let y : ℂ → ℂ := fun r ↦
      G r * stExpPhiConj s t r -
        ∑ k ∈ Finset.range (m + 1),
          fibConstConj s t ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) *
            (stFact s t m / stFact s t (m - k)) * r ^ (m - k)
    stDeriv s t y x - y (fibConstConj s t * x) = x ^ m := by
  intro y
  let P : ℂ → ℂ := fun r ↦
    ∑ k ∈ Finset.range (m + 1),
      fibConstConj s t ^ (-(m * (k + 1) : ℤ) + ((k + 1).choose 2 : ℤ)) *
        (stFact s t m / stFact s t (m - k)) * r ^ (m - k)
  have hd_hom : stDeriv s t (fun r ↦ G r * stExpPhiConj s t r) x =
      G (fibConstConj s t * x) * stExpPhiConj s t (fibConstConj s t * x) := by
    rw [stDeriv_mul hφ G (fun r ↦ stExpPhiConj s t r) hx, stDeriv_stExpPhiConj hφ hdisc hq x,
      stDeriv_eq_zero_of_isQPeriodic hφ hG hx, zero_mul, add_zero, (isQPeriodic_def s t G).mp hG x]
  change stDeriv s t (fun r ↦ G r * stExpPhiConj s t r - P r) x -
    (G (fibConstConj s t * x) * stExpPhiConj s t (fibConstConj s t * x) -
      P (fibConstConj s t * x)) = x ^ m
  rw [stDeriv_sub hφ _ _ hx, hd_hom]
  linear_combination example3_poly_identity hφ hφ' hdisc hq m hx

private theorem stDeriv_qPeriodic_div_stExpPhi {s t : ℂ} (hφ : fibConst s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (G : ℂ → ℂ)
    (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hx_disk : ‖(1 - fibRatio s t) * (fibConst s t * x)‖ < 1) :
    stDeriv s t (fun r ↦ G r / stExpPhi s t r) x +
        G (fibConstConj s t * x) / stExpPhi s t (fibConstConj s t * x) = 0 := by
  have hIφ : stExpPhi s t (fibConst s t * x) ≠ 0 := stExpPhi_ne_zero_of_disk hφ hdisc hq hx_disk
  have hIφ' : stExpPhi s t (fibConstConj s t * x) ≠ 0 := stExpPhi_ne_zero_of_disk hφ hdisc hq
    (by simpa [one_mul] using
      norm_conj_disk_lt_one (c := 1) hφ hq (by simpa [one_mul] using hx_disk))
  have hmain := stDeriv_div_ifactor hφ (fun r ↦ stExpPhi s t r) G hx hIφ hIφ'
  rw [show (fun r ↦ (1 / stExpPhi s t r) * G r) = fun r ↦ G r / stExpPhi s t r by ext r; ring,
    show (1 / stExpPhi s t (fibConstConj s t * x)) * G (fibConstConj s t * x) =
      G (fibConstConj s t * x) / stExpPhi s t (fibConstConj s t * x) by ring,
    stDeriv_stExpPhi hφ hdisc hq hx_disk, div_self hIφ, one_mul,
    stDeriv_eq_zero_of_isQPeriodic hφ hG hx, zero_div] at hmain
  exact hmain

/-- Repaired Example 4: with $y(\varphi'_{s,t} x)$ in the equation and $\varphi'_{s,t} + \beta
\ne 0$, $y(x) = \frac{\alpha \varphi'_{s,t}}{\varphi'_{s,t} + \beta}
\mathrm{Exp}'_{s,t}(\beta x / \varphi'_{s,t}) + G(x) / \mathrm{Exp}_{s,t}(x)$ solves
$\mathbf{D}_{s,t} y(x) + y(\varphi'_{s,t} x) = \alpha \mathrm{Exp}'_{s,t}(\beta x)$. -/
theorem example4_repaired {s t α β : ℂ} (hφ : fibConst s t ≠ 0) (hφ' : fibConstConj s t ≠ 0)
    (hdisc : s ^ 2 + 4 * t ≠ 0) (hq : ‖fibRatio s t‖ < 1) (hden : fibConstConj s t + β ≠ 0)
    (G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hx_disk : ‖(1 - fibRatio s t) * (fibConst s t * x)‖ < 1) :
    let y : ℂ → ℂ := fun r ↦
      (α * fibConstConj s t / (fibConstConj s t + β)) *
          stExpPhiConj s t (β * r / fibConstConj s t) +
        G r / stExpPhi s t r
    stDeriv s t y x + y (fibConstConj s t * x) = α * stExpPhiConj s t (β * x) := by
  intro y; set φ' := fibConstConj s t
  let y₁ : ℂ → ℂ := fun r ↦ (α * φ' / (φ' + β)) * stExpPhiConj s t (β * r / φ')
  let y₂ : ℂ → ℂ := fun r ↦ G r / stExpPhi s t r
  have hy1 : stDeriv s t y₁ x + y₁ (φ' * x) = α * stExpPhiConj s t (β * x) := by
    have hd : stDeriv s t y₁ x = (α * β / (φ' + β)) * stExpPhiConj s t (β * x) := by
      simp only [y₁]
      rw [stDeriv_const_mul hφ _ _ hx,
        show (fun r ↦ stExpPhiConj s t (β * r / φ')) = fun r ↦ stExpPhiConj s t ((β / φ') * r) by
          ext r; congr 1; ring,
        stDeriv_comp_mul_left hφ (β / φ') (fun r ↦ stExpPhiConj s t r) hx,
        stDeriv_stExpPhiConj hφ hdisc hq, show φ' * (β / φ' * x) = β * x by field_simp [hφ']]
      field_simp [hφ', hden]
    have hval : y₁ (φ' * x) = (α * φ' / (φ' + β)) * stExpPhiConj s t (β * x) := by
      simp only [y₁]; congr 2; field_simp [hφ']
    rw [hd, hval]; field_simp [hden]; ring
  change stDeriv s t (fun r ↦ y₁ r + y₂ r) x + (y₁ (φ' * x) + y₂ (φ' * x)) = _
  rw [stDeriv_add hφ y₁ y₂ hx]
  linear_combination hy1 + stDeriv_qPeriodic_div_stExpPhi hφ hdisc hq G hG hx hx_disk

private theorem stExpPhi_3_n2_ne :
    stExpPhi 3 (-2) (1 / 10 : ℂ) ≠ stExpPhi 3 (-2) (2 * (1 / 10 : ℂ)) := by
  have hφ : fibConst 3 (-2) = 2 := fibConst_3_n2
  have hq : fibRatio 3 (-2) = 1 / 2 := fibRatio_3_n2
  have hφne : fibConst 3 (-2) ≠ 0 := by rw [hφ]; norm_num
  have hdisc : (3 : ℂ) ^ 2 + 4 * (-2) ≠ 0 := by norm_num
  have hqnorm : ‖fibRatio 3 (-2)‖ < 1 := by rw [hq]; norm_num
  let f : ℝ → ℕ → ℝ := fun r n ↦
    (2 : ℝ) ^ (n.choose 2) * r ^ n / ∏ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1)
  have hterm_real : ∀ (r : ℝ) (n : ℕ),
      (2 : ℂ) ^ (n.choose 2) * (r : ℂ) ^ n / stFact 3 (-2) n = (f r n : ℂ) := fun r n ↦ by
    have hfact : stFact 3 (-2) n = ((∏ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k - 1)) : ℝ) := by
      rw [stFact_def, LucasSequence.fibFactorial_def]; push_cast
      exact Finset.prod_congr rfl fun k _ ↦ by rw [← stNum_def, stNum_3_n2]
    rw [hfact]; simp only [f]; push_cast; rfl
  have hsum : ∀ r : ℝ, |r| ≤ 1 / 2 → Summable (f r) := fun r hr ↦ by
    have hnorm : ‖(1 - fibRatio 3 (-2)) * (r : ℂ)‖ < 1 := by
      rw [hq, show (1 - (1 / 2 : ℂ)) * (r : ℂ) = (((1 / 2 : ℝ) * r : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    have hsc := summable_stExp_term hφne hdisc hqnorm (by rw [div_self hφne, norm_one]) hnorm
    exact (Complex.reCLM.summable hsc).congr fun n ↦ by
      rw [hφ, hterm_real r n, Complex.reCLM_apply, Complex.ofReal_re]
  have hre_eq : ∀ r : ℝ, (stExpPhi 3 (-2) (r : ℂ)).re = ∑' n : ℕ, f r n := fun r ↦ by
    rw [stExpPhi_def, stExp_def, hφ,
      show (∑' n : ℕ, (2 : ℂ) ^ (n.choose 2) * (r : ℂ) ^ n / stFact 3 (-2) n) =
        ((∑' n : ℕ, f r n) : ℝ) by rw [Complex.ofReal_tsum]; exact tsum_congr (hterm_real r),
      Complex.ofReal_re]
  have hlt : ∑' n : ℕ, f (1 / 10) n < ∑' n : ℕ, f (1 / 5) n :=
    (hsum (1 / 10) (by norm_num)).tsum_lt_tsum (i := 1)
      (fun n ↦ div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity))
        (Finset.prod_nonneg fun k _ ↦ by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num); linarith))
      (by simp only [f]; norm_num) (hsum (1 / 5) (by norm_num))
  intro heq
  rw [show (2 : ℂ) * (1 / 10 : ℂ) = ((1 / 5 : ℝ) : ℂ) by push_cast; ring,
    show (1 / 10 : ℂ) = ((1 / 10 : ℝ) : ℂ) by push_cast; rfl] at heq
  have hre := congrArg Complex.re heq
  rw [hre_eq (1 / 10), hre_eq (1 / 5)] at hre; linarith

/-- Counterexample to the literal equation of Example 4 (which wrote $y(\varphi_{s,t} x)$
instead of $y(\varphi'_{s,t} x)$): at $(s, t) = (3, -2)$, $\alpha = 0$, $\beta = 0$, $G \equiv 1$,
and $x = 1/10$, $y(r) = 1 / \mathrm{Exp}_{3,-2}(r)$ satisfies
$\mathbf{D}_{3,-2} y(1/10) + y(\varphi_{3,-2} \cdot (1/10)) \ne 0$. -/
theorem example4_literal_counterexample :
    let s : ℂ := 3; let t : ℂ := -2; let y : ℂ → ℂ := fun r ↦ 1 / stExpPhi s t r
    stDeriv s t y (1 / 10 : ℂ) + y (fibConst s t * (1 / 10 : ℂ)) ≠ 0 := by
  intro s t y
  have hφ : fibConst s t = 2 := fibConst_3_n2
  have hφ' : fibConstConj s t = 1 := fibConstConj_3_n2
  have hq : fibRatio s t = 1 / 2 := fibRatio_3_n2
  have hrep := stDeriv_qPeriodic_div_stExpPhi (by rw [hφ]; norm_num) (by norm_num [s, t])
    (by rw [hq]; norm_num) (fun _ ↦ 1) (isQPeriodic_const s t 1) (by norm_num : (1 / 10 : ℂ) ≠ 0)
    (by rw [hq, hφ]; norm_num)
  intro heq
  have hsub : y (fibConst s t * (1 / 10 : ℂ)) = y (fibConstConj s t * (1 / 10 : ℂ)) :=
    add_left_cancel (heq.trans hrep.symm)
  simp only [y, hφ, hφ', one_mul] at hsub
  have hinv : (stExpPhi s t (2 * (1 / 10 : ℂ)))⁻¹ = (stExpPhi s t (1 / 10 : ℂ))⁻¹ := by
    simpa [one_div] using hsub
  exact stExpPhi_3_n2_ne (inv_injective hinv).symm

/-- Repaired Example 5: with $y(\varphi'_{s,t} x)$ in the equation,
$y(x) = \frac{\alpha}{\{m+1\}_{s,t}} \frac{x^{m+1}}{\mathrm{Exp}_{s,t}(x)} +
\frac{G(x)}{\mathrm{Exp}_{s,t}(x)}$ solves
$\mathbf{D}_{s,t} y(x) + y(\varphi'_{s,t} x) = \alpha x^m \mathrm{Exp}'_{s,t}(-\varphi_{s,t} x)$. -/
theorem example5_repaired {s t α : ℂ} (hφ : fibConst s t ≠ 0) (hdisc : s ^ 2 + 4 * t ≠ 0)
    (hq : ‖fibRatio s t‖ < 1) (m : ℕ) (G : ℂ → ℂ) (hG : IsQPeriodic s t G) {x : ℂ} (hx : x ≠ 0)
    (hx_disk : ‖(1 - fibRatio s t) * (fibConst s t * x)‖ < 1) :
    let y : ℂ → ℂ := fun r ↦
      (α / stNum s t (m + 1)) * (r ^ (m + 1) / stExpPhi s t r) + G r / stExpPhi s t r
    stDeriv s t y x + y (fibConstConj s t * x) =
      α * x ^ m * stExpPhiConj s t (-(fibConst s t * x)) := by
  intro y
  have hne : stNum s t (m + 1) ≠ 0 := stNum_succ_ne_zero hφ hdisc hq m
  have hIφ : stExpPhi s t (fibConst s t * x) ≠ 0 := stExpPhi_ne_zero_of_disk hφ hdisc hq hx_disk
  have hIφ' : stExpPhi s t (fibConstConj s t * x) ≠ 0 := stExpPhi_ne_zero_of_disk hφ hdisc hq
    (by simpa [one_mul] using
      norm_conj_disk_lt_one (c := 1) hφ hq (by simpa [one_mul] using hx_disk))
  let H : ℂ → ℂ := fun r ↦ (α / stNum s t (m + 1)) * r ^ (m + 1) + G r
  have hy_eq : (fun r ↦ (1 / stExpPhi s t r) * H r) = y := by ext r; simp only [y, H]; ring
  have hdH : stDeriv s t H x = α * x ^ m := by
    simp only [H]
    rw [stDeriv_add hφ _ _ hx, stDeriv_const_mul hφ _ _ hx, stDeriv_pow hφ hdisc (m + 1) x,
      Nat.add_sub_cancel, stDeriv_eq_zero_of_isQPeriodic hφ hG hx, add_zero]; field_simp [hne]
  have hmain := stDeriv_div_ifactor hφ (fun r ↦ stExpPhi s t r) H hx hIφ hIφ'
  rw [hy_eq, congrFun hy_eq (fibConstConj s t * x), stDeriv_stExpPhi hφ hdisc hq hx_disk,
    div_self hIφ, one_mul, hdH] at hmain
  have hinv : 1 / stExpPhi s t (fibConst s t * x) = stExpPhiConj s t (-(fibConst s t * x)) := by
    rw [div_eq_iff hIφ, mul_comm]; exact (stExpPhi_mul_stExpPhiConj_neg hφ hdisc hq hx_disk).symm
  rw [hmain, div_eq_mul_one_div, hinv]

/-- Counterexample to the literal equation of Example 5 (which wrote $y(\varphi_{s,t} x)$
instead of $y(\varphi'_{s,t} x)$): at $(s, t) = (3, -2)$, $\alpha = 0$, $G \equiv 1$, and
$x = 1/10$, the solution fails the literal equation for every $m : \mathbb{N}$. -/
theorem example5_literal_counterexample (m : ℕ) :
    let s : ℂ := 3; let t : ℂ := -2
    let y : ℂ → ℂ := fun r ↦
      ((0 : ℂ) / stNum s t (m + 1)) * (r ^ (m + 1) / stExpPhi s t r) + 1 / stExpPhi s t r
    stDeriv s t y (1 / 10 : ℂ) + y (fibConst s t * (1 / 10 : ℂ)) ≠
      (0 : ℂ) * (1 / 10 : ℂ) ^ m * stExpPhiConj s t (-(fibConst s t * (1 / 10 : ℂ))) := by
  intro s t y
  have hy : y = fun r ↦ 1 / stExpPhi s t r := by ext r; simp [y]
  rw [hy, zero_mul, zero_mul]; exact example4_literal_counterexample

end

end Papers.arxiv_2405_11332
