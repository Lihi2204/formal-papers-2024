module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Martingale.Convergence

/-!
# Predictive Central Limit Theorem, Fourth-Moment Criterion, and Hybrid Resampling

This module formalizes Section 3 and Appendices B, D, and E of Edwin Fong and Andrew Yiu,
*"Asymptotics for parametric martingale posteriors"* (`arXiv:2410.17692v1`):

1. **Fourth-moment uniform integrability criterion (`Proposition 1`, `\ref{prop:Z4}`, Appendix D)**:
   if `E_θ[Z(θ, Y)^4] ≤ B + C θ^4` for all `θ ∈ Θ` and `∑_{N > n} α_N^2 < ∞`, then
   `sup_{N > n} E[θ_N^4] < ∞`, `sup_{N > n} E[Z_N^4] < ∞`, and `(Z_N^2)_{N > n}` is uniformly
   integrable (`prop_Z4_fourth_moment_bdd`, `prop_Z4_satisfiesUI`).
2. **`L²`-bounded martingale convergence (`Lemma 1`, `\ref{lem:L2}`, Appendix E)**:
   under Assumption 2 (`\ref{as:UI}`), `(ℐ(θ_{N-1})⁻¹)_{N > n}` is uniformly integrable via
   Williams' conditional expectation closure, `(θ_N)` is an `L²`-bounded martingale, and
   `θ_N → θ_∞` `P`-almost surely and in `L²(P)` (`lem_L2_unifIntegrable_inv_fisherInfo`,
   `lem_L2_tailSumMartingaleDiffSeq`).
3. **Predictive variance ratio and unconditional Lindeberg condition (`Lemmas B.1–B.2`,
   `\ref{app:lem:var}`, `\ref{app:lem:lind}`)**: `r_N^{-2} V_N^2 → ℐ(θ_∞)⁻¹` `P`-a.e.,
   `r_N^{-2} s_N^2 → E[ℐ(θ_∞)⁻¹]`, `V_N^2 / s_N^2 → ℐ(θ_∞)⁻¹ / E[ℐ(θ_∞)⁻¹]` `P`-a.e., and the
   unconditional tail Lindeberg condition holds (`lem_var_tendsto_ratio`,
   `lem_lind_uncondLindebergTail`).
4. **Predictive CLT (`Theorem 1`, `\ref{th:pred_CLT}`), plug-in variance (`Corollary 1`,
   `\ref{corr:approx_variance}`) & Algorithm 1 (`\ref{alg:hybrid}`)**:
   `s_N⁻¹ (θ_∞ - θ_N)` converges `ℱ_∞`-stably to `N(0, ℐ(θ_∞)⁻¹ / E[ℐ(θ_∞)⁻¹])`,
   `V_N⁻¹ (θ_∞ - θ_N) → N(0, 1)` `ℱ_∞`-mixing and in distribution, and replacing `V_N` by
   `\widehat{V}_N = (ℐ(θ_N)⁻¹ r_N^2)^{1/2}` preserves `ℱ_∞`-mixing convergence to `N(0, 1)`.

## Source correspondence

* Proposition 1 (`\ref{prop:Z4}`, Appendix D): `prop_Z4_fourth_moment_bdd`, `prop_Z4_satisfiesUI`.
* Lemma 1 (`\ref{lem:L2}`, Appendix E): `lem_L2_condExp_naturalGrad_sq`,
  `lem_L2_unifIntegrable_inv_fisherInfo`, `lem_L2_tailSumMartingaleDiffSeq`.
* Lemma B.1 (`\ref{app:lem:var}`): `lem_var_tendsto_ratio`.
* Lemma B.2 (`\ref{app:lem:lind}`): `lem_lind_uncondLindebergTail`.
* Theorem 1 (`\ref{th:pred_CLT}`): `th_pred_CLT`.
* Corollary 1 (`\ref{corr:approx_variance}`) & Algorithm 1 (`\ref{alg:hybrid}`):
  `corr_approx_variance`, `alg_hybrid_standard_normal_law`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Elementary Moment & Discrete Grönwall Helpers (Appendix D) -/

section MomentAlgebra

private lemma sq_mul_sq_le_pow_four_add (x z : ℝ) : x ^ 2 * z ^ 2 ≤ x ^ 4 + z ^ 4 := by
  nlinarith [sq_nonneg (x ^ 2 - z ^ 2), sq_nonneg (x * z)]

lemma mul_pow_three_le_pow_four_add (x z : ℝ) : x * z ^ 3 ≤ x ^ 4 + z ^ 4 := by
  have h1 : x * z ^ 3 ≤ |x| * |z| ^ 3 := by
    calc x * z ^ 3 ≤ |x * z ^ 3| := le_abs_self _
      _ = |x| * |z| ^ 3 := by rw [abs_mul, abs_pow]
  have h2 : |x| * |z| ^ 3 ≤ x ^ 4 + z ^ 4 := by
    rcases le_total |x| |z| with hxz | hzx
    · have : |x| * |z| ^ 3 ≤ |z| * |z| ^ 3 :=
        mul_le_mul_of_nonneg_right hxz (pow_nonneg (abs_nonneg z) 3)
      have hz4 : |z| * |z| ^ 3 = z ^ 4 := by
        have hsq : |z| ^ 2 = z ^ 2 := sq_abs z
        calc |z| * |z| ^ 3 = (|z| ^ 2) ^ 2 := by ring
          _ = (z ^ 2) ^ 2 := by rw [hsq]
          _ = z ^ 4 := by ring
      linarith [show (0 : ℝ) ≤ x ^ 4 by positivity]
    · have : |x| * |z| ^ 3 ≤ |x| * |x| ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzx 3) (abs_nonneg x)
      have hx4 : |x| * |x| ^ 3 = x ^ 4 := by
        have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
        calc |x| * |x| ^ 3 = (|x| ^ 2) ^ 2 := by ring
          _ = (x ^ 2) ^ 2 := by rw [hsq]
          _ = x ^ 4 := by ring
      linarith [show (0 : ℝ) ≤ z ^ 4 by positivity]
  linarith

lemma pow_four_step_bound {x z a α_sup : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ α_sup) :
    (x + a * z) ^ 4 ≤
      (1 + (6 + 4 * α_sup) * a ^ 2) * x ^ 4 + 4 * a * x ^ 3 * z +
        ((6 + 4 * α_sup + α_sup ^ 2) * a ^ 2) * z ^ 4 := by
  have hα_nn : 0 ≤ α_sup := ha0.trans ha
  have ha3 : a ^ 3 ≤ a ^ 2 * α_sup := by
    calc a ^ 3 = a ^ 2 * a := by ring
      _ ≤ a ^ 2 * α_sup := mul_le_mul_of_nonneg_left ha (sq_nonneg a)
  have ha4 : a ^ 4 ≤ a ^ 2 * α_sup ^ 2 := by
    calc a ^ 4 = a ^ 2 * a ^ 2 := by ring
      _ ≤ a ^ 2 * α_sup ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg a)
  have h22 := sq_mul_sq_le_pow_four_add x z
  have h13 := mul_pow_three_le_pow_four_add x z
  have hx4z4 : 0 ≤ x ^ 4 + z ^ 4 := by positivity
  have hz4 : 0 ≤ z ^ 4 := by positivity
  have hexp : (x + a * z) ^ 4 =
      x ^ 4 + 4 * a * x ^ 3 * z + 6 * a ^ 2 * (x ^ 2 * z ^ 2) +
        4 * a ^ 3 * (x * z ^ 3) + a ^ 4 * z ^ 4 := by ring
  calc (x + a * z) ^ 4
      ≤ x ^ 4 + 4 * a * x ^ 3 * z + 6 * a ^ 2 * (x ^ 4 + z ^ 4) +
          4 * (a ^ 2 * α_sup) * (x ^ 4 + z ^ 4) + (a ^ 2 * α_sup ^ 2) * z ^ 4 := by
        rw [hexp]
        have t1 : 6 * a ^ 2 * (x ^ 2 * z ^ 2) ≤ 6 * a ^ 2 * (x ^ 4 + z ^ 4) :=
          mul_le_mul_of_nonneg_left h22 (by positivity)
        have t2 : 4 * a ^ 3 * (x * z ^ 3) ≤ 4 * (a ^ 2 * α_sup) * (x ^ 4 + z ^ 4) := by
          calc 4 * a ^ 3 * (x * z ^ 3) ≤ 4 * a ^ 3 * (x ^ 4 + z ^ 4) :=
                mul_le_mul_of_nonneg_left h13 (by positivity)
            _ ≤ 4 * (a ^ 2 * α_sup) * (x ^ 4 + z ^ 4) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha3 zero_le_four) hx4z4
        have t3 : a ^ 4 * z ^ 4 ≤ (a ^ 2 * α_sup ^ 2) * z ^ 4 :=
          mul_le_mul_of_nonneg_right ha4 hz4
        linarith
    _ = (1 + (6 + 4 * α_sup) * a ^ 2) * x ^ 4 + 4 * a * x ^ 3 * z +
          ((6 + 4 * α_sup + α_sup ^ 2) * a ^ 2) * z ^ 4 := by ring

private lemma finset_prod_one_add_le_exp {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, (1 + f i) ≤ Real.exp (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add]
      have h1 : 1 + f a ≤ Real.exp (f a) := by linarith [Real.add_one_le_exp (f a)]
      have h2 : 0 ≤ ∏ i ∈ s, (1 + f i) :=
        Finset.prod_nonneg fun i hi ↦ by linarith [hf i (Finset.mem_insert_of_mem hi)]
      exact mul_le_mul h1 (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) h2
        (Real.exp_nonneg _)

/-- Discrete Grönwall / recursive product inequality (`Appendix D`, eqs. 966–978): if
`u_{k+1} ≤ (1 + a_k) u_k + b_k` with `u_0 ≥ 0`, `a_k, b_k ≥ 0`, and `∑ a_k, ∑ b_k < ∞`, then
`u_k ≤ exp(∑' j, a_j) (u_0 + ∑' j, b_j)` for all `k`. -/
lemma linear_recurrence_bdd_of_summable {u a b : ℕ → ℝ} (hu0 : 0 ≤ u 0)
    (ha_nn : ∀ k, 0 ≤ a k) (hb_nn : ∀ k, 0 ≤ b k)
    (ha_sum : Summable a) (hb_sum : Summable b)
    (hrec : ∀ k, u (k + 1) ≤ (1 + a k) * u k + b k) :
    ∀ k, u k ≤ Real.exp (∑' j, a j) * (u 0 + ∑' j, b j) := by
  let P_exp : ℝ := Real.exp (∑' j, a j)
  have hind : ∀ k, u k ≤ (∏ i ∈ Finset.range k, (1 + a i)) * u 0 +
      ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Ico (i + 1) k, (1 + a j)) * b i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        calc u (k + 1) ≤ (1 + a k) * u k + b k := hrec k
          _ ≤ (1 + a k) * ((∏ i ∈ Finset.range k, (1 + a i)) * u 0 +
                ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Ico (i + 1) k, (1 + a j)) * b i) + b k := by
              gcongr; linarith [ha_nn k]
          _ = (∏ i ∈ Finset.range (k + 1), (1 + a i)) * u 0 +
                ∑ i ∈ Finset.range (k + 1),
                  (∏ j ∈ Finset.Ico (i + 1) (k + 1), (1 + a j)) * b i := by
              rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self,
                Finset.prod_empty, one_mul, mul_add, Finset.mul_sum, ← add_assoc]
              congr 1
              refine congrArg₂ (· + ·) (by ring) ?_
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
              rw [Finset.prod_Ico_succ_top hik]
              ring
  intro k
  have hprod_all : ∏ i ∈ Finset.range k, (1 + a i) ≤ P_exp := by
    refine (finset_prod_one_add_le_exp fun i _ ↦ ha_nn i).trans ?_
    exact Real.exp_le_exp.mpr (ha_sum.sum_le_tsum (Finset.range k) fun i _ ↦ ha_nn i)
  have hprod_ico (i : ℕ) : ∏ j ∈ Finset.Ico (i + 1) k, (1 + a j) ≤ P_exp := by
    refine (finset_prod_one_add_le_exp fun j _ ↦ ha_nn j).trans ?_
    exact Real.exp_le_exp.mpr (ha_sum.sum_le_tsum (Finset.Ico (i + 1) k) fun j _ ↦ ha_nn j)
  calc u k ≤ (∏ i ∈ Finset.range k, (1 + a i)) * u 0 +
          ∑ i ∈ Finset.range k, (∏ j ∈ Finset.Ico (i + 1) k, (1 + a j)) * b i := hind k
    _ ≤ P_exp * u 0 + ∑ i ∈ Finset.range k, P_exp * b i := by
        refine add_le_add (mul_le_mul_of_nonneg_right hprod_all hu0) ?_
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hprod_ico i) (hb_nn i)
    _ = P_exp * (u 0 + ∑ i ∈ Finset.range k, b i) := by rw [← Finset.mul_sum]; ring
    _ ≤ P_exp * (u 0 + ∑' j, b j) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact add_le_add_right (hb_sum.sum_le_tsum (Finset.range k) fun j _ ↦ hb_nn j) _

end MomentAlgebra

/-! ### 2. Predictive Law Conditional Expectation Helpers -/

section PredictiveConditional

lemma PredictiveResamplingProcess.integrable_and_condExp_naturalGrad_eq_zero
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (proc : PredictiveResamplingProcess M (Ω := Ω)) {m : ℕ} (hm : proc.n ≤ m) :
    Integrable (fun ω ↦ proc.naturalGradSeq (m + 1) ω) proc.P ∧
      proc.P[fun ω ↦ proc.naturalGradSeq (m + 1) ω | proc.ℱ m] =ᵐ[proc.P] 0 := by
  have hint_m (θ : ℝ) (hθ : θ ∈ M.Θ) :
      Integrable (fun y ↦ M.naturalGrad θ y * M.p θ y) M.μ := by
    have heq : (fun y ↦ M.naturalGrad θ y * M.p θ y) =
        fun y ↦ (M.fisherInfo θ)⁻¹ * (M.s θ y * M.p θ y) := by
      ext y; simp [UnivariateParametricModel.naturalGrad_apply, mul_assoc]
    rw [heq]; exact (hEx.integrable_score θ hθ).const_mul _
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm M.naturalGrad
    M.measurable_naturalGrad_uncurry hint_m
  refine ⟨hint, hce.mono fun ω hω ↦ ?_⟩
  simp only [PredictiveResamplingProcess.naturalGradSeq_def, Nat.add_sub_cancel,
    Pi.zero_apply] at hω ⊢
  rw [hω, hEx.integral_naturalGrad_eq_zero (proc.θ_mem m ω)]

/-- `E[Z_{m+1}^2 | ℱ_m] =ᵐ[P] ℐ(θ_m)⁻¹` for `m ≥ n` (`Appendix E`, line 992). -/
lemma PredictiveResamplingProcess.integrable_and_condExp_naturalGrad_sq
    {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (proc : PredictiveResamplingProcess M (Ω := Ω)) {m : ℕ} (hm : proc.n ≤ m) :
    Integrable (fun ω ↦ proc.naturalGradSeq (m + 1) ω ^ 2) proc.P ∧
      proc.P[fun ω ↦ proc.naturalGradSeq (m + 1) ω ^ 2 | proc.ℱ m] =ᵐ[proc.P]
        fun ω ↦ (M.fisherInfo (proc.θ m ω))⁻¹ := by
  let g : ℝ → 𝒴 → ℝ := fun θ y ↦ M.naturalGrad θ y ^ 2
  have hg_meas : Measurable (Function.uncurry g) :=
    M.measurable_naturalGrad_uncurry.pow_const 2
  have hint_m (θ : ℝ) (hθ : θ ∈ M.Θ) : Integrable (fun y ↦ g θ y * M.p θ y) M.μ := by
    have heq : (fun y ↦ g θ y * M.p θ y) =
        fun y ↦ ((M.fisherInfo θ)⁻¹) ^ 2 * (M.s θ y ^ 2 * M.p θ y) := by
      ext y; dsimp [g]; ring
    rw [heq]; exact (hEx.integrable_score_sq θ hθ).const_mul _
  obtain ⟨hint, hce⟩ := proc.condExp_predictive m hm g hg_meas hint_m
  refine ⟨hint, hce.mono fun ω hω ↦ ?_⟩
  simp only [PredictiveResamplingProcess.naturalGradSeq_def, Nat.add_sub_cancel] at hω ⊢
  rw [hω, hEx.integral_naturalGrad_sq_eq_inv (proc.θ_mem m ω)]

end PredictiveConditional

/-! ### 3. Proposition 1 (`\ref{prop:Z4}`, Appendix D): Fourth-Moment Uniform Integrability -/

section PropositionZ4

private lemma add_pow_four_le_eight (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h1 : 0 ≤ (x - y) ^ 2 * (5 * (x + y) ^ 2 + 2 * (x ^ 2 + y ^ 2)) := by positivity
  linarith

/-- Explicit constant `D₃(B, C, S)` in the affine fourth-moment bound of Proposition 1. -/
noncomputable def z4BoundD3 (B C S : ℝ) : ℝ :=
  let α_sup : ℝ := Real.sqrt S
  let c₁ : ℝ := (6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C
  (1 + C) * Real.exp (c₁ * S) + B

/-- Explicit constant `D₄(B, C, S)` in the affine fourth-moment bound of Proposition 1. -/
noncomputable def z4BoundD4 (B C S : ℝ) : ℝ :=
  let α_sup : ℝ := Real.sqrt S
  let c₁ : ℝ := (6 + 4 * α_sup) + (6 + 4 * α_sup + α_sup ^ 2) * C
  let c₂ : ℝ := (6 + 4 * α_sup + α_sup ^ 2) * B
  (1 + C) * Real.exp (c₁ * S) * c₂

/-- **Proposition 1 (`\ref{prop:Z4}`, Appendix D, moment bound)**: under Assumption 1
(`\ref{as:existence}`), Robbins–Monro square-summable step sizes (`\ref{eq:alpha}`), and the
polynomial fourth-moment growth bound `E_θ[Z(θ, Y)^4] ≤ B + C θ^4`, the parameter fourth moments
`E[θ_{n+k}^4]` and natural-gradient fourth moments `E[Z_{n+1+k}^4]` are uniformly bounded in `k`
by an explicit affine function of `θ_n^4`. -/
theorem prop_Z4_fourth_moment_bdd_of_step_le {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {B C : ℝ} (hB_nn : 0 ≤ B) (hC_nn : 0 ≤ C)
    (hBC : ∀ θ ∈ M.Θ, Integrable (fun y ↦ M.naturalGrad θ y ^ 4 * M.p θ y) M.μ ∧
      ∫ y, M.naturalGrad θ y ^ 4 * M.p θ y ∂M.μ ≤ B + C * θ ^ 4)
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (S : ℝ)
    (hS : tailStepSqSum proc.α proc.n ≤ S) :
    0 ≤ z4BoundD3 B C S ∧ 0 ≤ z4BoundD4 B C S ∧
      (∀ k : ℕ, Integrable (fun ω ↦ proc.θ (proc.n + k) ω ^ 4) proc.P ∧
        ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P ≤
          z4BoundD3 B C S * proc.θ_init ^ 4 + z4BoundD4 B C S * S) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) proc.P ∧
        ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P ≤
          z4BoundD3 B C S * (1 + proc.θ_init ^ 4) + z4BoundD4 B C S * S) := by
  have htail_nn : 0 ≤ tailStepSqSum proc.α proc.n := tsum_nonneg fun _ ↦ sq_nonneg _
  have hS_nn : 0 ≤ S := htail_nn.trans hS
  let α_sup : ℝ := Real.sqrt S
  have hα_sq_le (k : ℕ) : proc.α (proc.n + 1 + k) ^ 2 ≤ S :=
    (Summable.le_tsum proc.robbinsMonro.summable_sq k fun _ _ ↦ sq_nonneg _).trans hS
  have hα_le (k : ℕ) : proc.α (proc.n + 1 + k) ≤ α_sup := by
    have hnn := proc.robbinsMonro.nonneg (proc.n + 1 + k) (by omega)
    exact (Real.sqrt_sq hnn).symm.trans_le (Real.sqrt_le_sqrt (hα_sq_le k))
  let K₁ : ℝ := 6 + 4 * α_sup
  let K₂ : ℝ := 6 + 4 * α_sup + α_sup ^ 2
  let c₁ : ℝ := K₁ + K₂ * C
  let c₂ : ℝ := K₂ * B
  have hc₁_nn : 0 ≤ c₁ := by positivity
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let g₄ : ℝ → 𝒴 → ℝ := fun θ y ↦ M.naturalGrad θ y ^ 4
  have hg₄_meas : Measurable (Function.uncurry g₄) :=
    M.measurable_naturalGrad_uncurry.pow_const 4
  have hstep (k : ℕ) (hθ_int : Integrable (fun ω ↦ proc.θ (proc.n + k) ω ^ 4) proc.P) :
      Integrable (fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) proc.P ∧
        ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P ≤
          B + C * ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P ∧
      Integrable (fun ω ↦ proc.θ (proc.n + (k + 1)) ω ^ 4) proc.P ∧
        ∫ ω, proc.θ (proc.n + (k + 1)) ω ^ 4 ∂proc.P ≤
          (1 + c₁ * proc.α (proc.n + 1 + k) ^ 2) * ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P +
            c₂ * proc.α (proc.n + 1 + k) ^ 2 := by
    let m : ℕ := proc.n + k
    have hm : proc.n ≤ m := Nat.le_add_right _ _
    obtain ⟨hZ4_int, hZ4_ce⟩ :=
      proc.condExp_predictive m hm g₄ hg₄_meas fun θ hθ ↦ (hBC θ hθ).1
    have hZ4_eq : (fun ω ↦ g₄ (proc.θ m ω) (proc.Y (m + 1) ω)) =
        fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 := by
      ext ω
      simp [g₄, PredictiveResamplingProcess.naturalGradSeq_def, m, Nat.add_assoc, Nat.add_comm]
    rw [hZ4_eq] at hZ4_int hZ4_ce
    have hZ4_mom : ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P ≤
        B + C * ∫ ω, proc.θ m ω ^ 4 ∂proc.P := by
      have h1 : ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P =
          ∫ ω, proc.P[fun ω' ↦ proc.naturalGradSeq (proc.n + 1 + k) ω' ^ 4 | proc.ℱ m] ω ∂proc.P :=
        (integral_condExp (proc.ℱ.le m)).symm
      rw [h1, integral_congr_ae hZ4_ce]
      have h2 : ∫ ω, (∫ y, g₄ (proc.θ m ω) y * M.p (proc.θ m ω) y ∂M.μ) ∂proc.P ≤
          ∫ ω, (B + C * proc.θ m ω ^ 4) ∂proc.P :=
        integral_mono_of_nonneg
          (.of_forall fun ω ↦ integral_nonneg fun y ↦
            mul_nonneg (by positivity) (M.p_nonneg _ (proc.θ_mem m ω) y))
          ((integrable_const B).add (hθ_int.const_mul C))
          (.of_forall fun ω ↦ (hBC (proc.θ m ω) (proc.θ_mem m ω)).2)
      rw [integral_add (integrable_const B) (hθ_int.const_mul C), integral_const,
        probReal_univ, smul_eq_mul, one_mul, integral_const_mul] at h2
      exact h2
    have hθ_succ_eq (ω : Ω) : proc.θ (proc.n + (k + 1)) ω =
        proc.θ m ω + proc.α (proc.n + 1 + k) * proc.naturalGradSeq (proc.n + 1 + k) ω := by
      have hidx1 : proc.n + (k + 1) = proc.n + 1 + k := by omega
      have hidx2 : proc.n + 1 + k - 1 = m := by omega
      rw [hidx1, proc.update_eq (proc.n + 1 + k) (by omega) ω,
        PredictiveResamplingProcess.naturalGradSeq_def, hidx2]
    have hθ_succ_aem : AEStronglyMeasurable (fun ω ↦ proc.θ (proc.n + (k + 1)) ω ^ 4) proc.P :=
      ((proc.stronglyMeasurable_θ (proc.n + (k + 1))).mono
        (proc.ℱ.le (proc.n + (k + 1)))).pow 4 |>.aestronglyMeasurable
    have hθ_succ_int : Integrable (fun ω ↦ proc.θ (proc.n + (k + 1)) ω ^ 4) proc.P := by
      refine Integrable.mono' ((hθ_int.const_mul 8).add
        (hZ4_int.const_mul (8 * proc.α (proc.n + 1 + k) ^ 4))) hθ_succ_aem (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity), hθ_succ_eq ω]
      calc (proc.θ m ω + proc.α (proc.n + 1 + k) * proc.naturalGradSeq (proc.n + 1 + k) ω) ^ 4
          ≤ 8 * (proc.θ m ω ^ 4 +
              (proc.α (proc.n + 1 + k) * proc.naturalGradSeq (proc.n + 1 + k) ω) ^ 4) :=
            add_pow_four_le_eight _ _
        _ = 8 * proc.θ m ω ^ 4 +
              8 * proc.α (proc.n + 1 + k) ^ 4 * proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 := by
            ring
    obtain ⟨hZ1_int, hZ1_ce⟩ := proc.integrable_and_condExp_naturalGrad_eq_zero hEx hm
    have hZ1_eq : (fun ω ↦ proc.naturalGradSeq (m + 1) ω) =
        fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω := by
      ext ω; congr 1; omega
    rw [hZ1_eq] at hZ1_int hZ1_ce
    have hcross_int : Integrable (fun ω ↦
        4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 * proc.naturalGradSeq (proc.n + 1 + k) ω)
        proc.P := by
      have hY_meas : Measurable (proc.Y (proc.n + 1 + k)) :=
        Measurable.mono (proc.stronglyMeasurable_Y (proc.n + 1 + k))
          (proc.ℱ.le (proc.n + 1 + k)) le_rfl
      have hθ_prev_meas : Measurable (proc.θ (proc.n + 1 + k - 1)) :=
        ((proc.stronglyMeasurable_θ (proc.n + 1 + k - 1)).mono
          (proc.ℱ.le (proc.n + 1 + k - 1))).measurable
      have hZ_sm : StronglyMeasurable (proc.naturalGradSeq (proc.n + 1 + k)) :=
        (M.measurable_naturalGrad_uncurry.comp (hθ_prev_meas.prodMk hY_meas)).stronglyMeasurable
      have haem : AEStronglyMeasurable (fun ω ↦
          4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 * proc.naturalGradSeq (proc.n + 1 + k) ω)
          proc.P :=
        ((stronglyMeasurable_const.mul
          (((proc.stronglyMeasurable_θ m).mono (proc.ℱ.le m)).pow 3)).mul
          hZ_sm).aestronglyMeasurable
      refine Integrable.mono' ((hθ_int.add hZ4_int).const_mul (4 * proc.α (proc.n + 1 + k)))
        haem (.of_forall fun ω ↦ ?_)
      have ha_nn := proc.robbinsMonro.nonneg (proc.n + 1 + k) (by omega)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg zero_le_four,
        abs_of_nonneg ha_nn, abs_pow]
      have hyoung : |proc.θ m ω| ^ 3 * |proc.naturalGradSeq (proc.n + 1 + k) ω| ≤
          proc.θ m ω ^ 4 + proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 := by
        have h1 := mul_pow_three_le_pow_four_add |proc.naturalGradSeq (proc.n + 1 + k) ω|
          |proc.θ m ω|
        have hsq1 : |proc.naturalGradSeq (proc.n + 1 + k) ω| ^ 4 =
            proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 := by
          calc |proc.naturalGradSeq (proc.n + 1 + k) ω| ^ 4
              = (|proc.naturalGradSeq (proc.n + 1 + k) ω| ^ 2) ^ 2 := by ring
            _ = (proc.naturalGradSeq (proc.n + 1 + k) ω ^ 2) ^ 2 := by rw [sq_abs]
            _ = proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 := by ring
        have hsq2 : |proc.θ m ω| ^ 4 = proc.θ m ω ^ 4 := by
          calc |proc.θ m ω| ^ 4 = (|proc.θ m ω| ^ 2) ^ 2 := by ring
            _ = (proc.θ m ω ^ 2) ^ 2 := by rw [sq_abs]
            _ = proc.θ m ω ^ 4 := by ring
        rw [hsq1, hsq2] at h1
        linarith
      calc 4 * proc.α (proc.n + 1 + k) * |proc.θ m ω| ^ 3 *
              |proc.naturalGradSeq (proc.n + 1 + k) ω|
          = 4 * proc.α (proc.n + 1 + k) *
              (|proc.θ m ω| ^ 3 * |proc.naturalGradSeq (proc.n + 1 + k) ω|) := by ring
        _ ≤ 4 * proc.α (proc.n + 1 + k) *
              (proc.θ m ω ^ 4 + proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) :=
            mul_le_mul_of_nonneg_left hyoung (by positivity)
    have hcross_int_eq_zero : ∫ ω,
        4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 * proc.naturalGradSeq (proc.n + 1 + k) ω
        ∂proc.P = 0 := by
      have hrew : (fun ω ↦
          4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 * proc.naturalGradSeq (proc.n + 1 + k) ω) =
          (fun ω ↦ 4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3) *
            proc.naturalGradSeq (proc.n + 1 + k) := by ext ω; simp only [Pi.mul_apply]
      rw [hrew] at hcross_int ⊢
      have hsm_left : StronglyMeasurable[proc.ℱ m]
          (fun ω ↦ 4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3) :=
        stronglyMeasurable_const.mul ((proc.stronglyMeasurable_θ m).pow 3)
      rw [← integral_condExp (proc.ℱ.le m)]
      have hpull := condExp_mul_of_stronglyMeasurable_left hsm_left hcross_int hZ1_int
      have hae0 : proc.P[(fun ω ↦ 4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3) *
          proc.naturalGradSeq (proc.n + 1 + k) | proc.ℱ m] =ᵐ[proc.P] 0 := by
        filter_upwards [hpull, hZ1_ce] with ω h1 h2
        simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
        rw [h1, h2, mul_zero]
      rw [integral_congr_ae hae0]
      simp
    have hθ_succ_mom : ∫ ω, proc.θ (proc.n + (k + 1)) ω ^ 4 ∂proc.P ≤
        (1 + c₁ * proc.α (proc.n + 1 + k) ^ 2) * ∫ ω, proc.θ m ω ^ 4 ∂proc.P +
          c₂ * proc.α (proc.n + 1 + k) ^ 2 := by
      have ha_nn := proc.robbinsMonro.nonneg (proc.n + 1 + k) (by omega)
      have h_rhs_int : Integrable (fun ω ↦
          (1 + K₁ * proc.α (proc.n + 1 + k) ^ 2) * proc.θ m ω ^ 4 +
            4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 *
              proc.naturalGradSeq (proc.n + 1 + k) ω +
            K₂ * proc.α (proc.n + 1 + k) ^ 2 *
              proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) proc.P :=
        ((hθ_int.const_mul _).add hcross_int).add (hZ4_int.const_mul _)
      have hpt : ∫ ω, proc.θ (proc.n + (k + 1)) ω ^ 4 ∂proc.P ≤
          ∫ ω, ((1 + K₁ * proc.α (proc.n + 1 + k) ^ 2) * proc.θ m ω ^ 4 +
            4 * proc.α (proc.n + 1 + k) * proc.θ m ω ^ 3 *
              proc.naturalGradSeq (proc.n + 1 + k) ω +
            K₂ * proc.α (proc.n + 1 + k) ^ 2 *
              proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) ∂proc.P := by
        refine integral_mono hθ_succ_int h_rhs_int fun ω ↦ ?_
        rw [hθ_succ_eq ω]
        exact pow_four_step_bound ha_nn (hα_le k)
      have h_split1 := integral_add ((hθ_int.const_mul (1 + K₁ * proc.α (proc.n + 1 + k) ^ 2)).add
        hcross_int) (hZ4_int.const_mul (K₂ * proc.α (proc.n + 1 + k) ^ 2))
      have h_split2 := integral_add (hθ_int.const_mul (1 + K₁ * proc.α (proc.n + 1 + k) ^ 2))
        hcross_int
      simp only [Pi.add_apply] at h_split1 h_split2
      rw [h_split1, h_split2, integral_const_mul, integral_const_mul,
        hcross_int_eq_zero, add_zero] at hpt
      calc ∫ ω, proc.θ (proc.n + (k + 1)) ω ^ 4 ∂proc.P
          ≤ (1 + K₁ * proc.α (proc.n + 1 + k) ^ 2) * ∫ ω, proc.θ m ω ^ 4 ∂proc.P +
              K₂ * proc.α (proc.n + 1 + k) ^ 2 *
                ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P := hpt
        _ ≤ (1 + K₁ * proc.α (proc.n + 1 + k) ^ 2) * ∫ ω, proc.θ m ω ^ 4 ∂proc.P +
              K₂ * proc.α (proc.n + 1 + k) ^ 2 * (B + C * ∫ ω, proc.θ m ω ^ 4 ∂proc.P) := by
            gcongr
        _ = (1 + c₁ * proc.α (proc.n + 1 + k) ^ 2) * ∫ ω, proc.θ m ω ^ 4 ∂proc.P +
              c₂ * proc.α (proc.n + 1 + k) ^ 2 := by
            dsimp only [c₁, c₂]; ring
    exact ⟨hZ4_int, hZ4_mom, hθ_succ_int, hθ_succ_mom⟩
  have hθ_all : ∀ k : ℕ, Integrable (fun ω ↦ proc.θ (proc.n + k) ω ^ 4) proc.P ∧
      ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P ≤
        Real.exp (c₁ * tailStepSqSum proc.α proc.n) *
          (proc.θ_init ^ 4 + c₂ * tailStepSqSum proc.α proc.n) := by
    have hind_int : ∀ k : ℕ, Integrable (fun ω ↦ proc.θ (proc.n + k) ω ^ 4) proc.P := by
      intro k; induction k with
      | zero =>
          have h0 : (fun ω ↦ proc.θ (proc.n + 0) ω ^ 4) = fun _ ↦ proc.θ_init ^ 4 := by
            ext ω; simp [proc.θ_eq_init proc.n le_rfl ω]
          rw [h0]; exact integrable_const _
      | succ k ih => exact (hstep k ih).2.2.1
    let u : ℕ → ℝ := fun k ↦ ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P
    let a : ℕ → ℝ := fun k ↦ c₁ * proc.α (proc.n + 1 + k) ^ 2
    let b : ℕ → ℝ := fun k ↦ c₂ * proc.α (proc.n + 1 + k) ^ 2
    have hu0 : u 0 = proc.θ_init ^ 4 := by
      have h0 : (fun ω ↦ proc.θ (proc.n + 0) ω ^ 4) = fun _ ↦ proc.θ_init ^ 4 := by
        ext ω; simp [proc.θ_eq_init proc.n le_rfl ω]
      dsimp only [u]
      rw [h0, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hgron := linear_recurrence_bdd_of_summable (u := u) (a := a) (b := b)
      (by rw [hu0]; positivity)
      (fun k ↦ by dsimp [a]; positivity)
      (fun k ↦ by dsimp [b]; positivity)
      (Summable.mul_left c₁ proc.robbinsMonro.summable_sq)
      (Summable.mul_left c₂ proc.robbinsMonro.summable_sq)
      (fun k ↦ (hstep k (hind_int k)).2.2.2)
    intro k
    refine ⟨hind_int k, ?_⟩
    have htsum_a : ∑' j, a j = c₁ * tailStepSqSum proc.α proc.n :=
      Summable.tsum_mul_left c₁ proc.robbinsMonro.summable_sq
    have htsum_b : ∑' j, b j = c₂ * tailStepSqSum proc.α proc.n :=
      Summable.tsum_mul_left c₂ proc.robbinsMonro.summable_sq
    have hk := hgron k
    rw [hu0, htsum_a, htsum_b] at hk
    exact hk
  let E_exp : ℝ := Real.exp (c₁ * S)
  have hE_exp_le : Real.exp (c₁ * tailStepSqSum proc.α proc.n) ≤ E_exp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hS hc₁_nn)
  let D₃ : ℝ := z4BoundD3 B C S
  let D₄ : ℝ := z4BoundD4 B C S
  refine ⟨by dsimp [D₃, z4BoundD3]; positivity, by dsimp [D₄, z4BoundD4]; positivity,
    fun k ↦ ?_, fun k ↦ ?_⟩
  · refine ⟨(hθ_all k).1, (hθ_all k).2.trans ?_⟩
    have hE1 : E_exp ≤ D₃ := by
      dsimp [D₃, z4BoundD3, E_exp, α_sup, c₁]; nlinarith [Real.exp_pos (c₁ * S), hC_nn]
    have hE2 : E_exp * c₂ ≤ D₄ := by
      calc E_exp * c₂ = 1 * (E_exp * c₂) := by ring
        _ ≤ (1 + C) * (E_exp * c₂) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Real.exp_pos _).le hc₂_nn)
        _ = D₄ := by dsimp [D₄, z4BoundD4, E_exp, α_sup, c₁, c₂]; ring
    have hth4 : 0 ≤ proc.θ_init ^ 4 := by positivity
    calc Real.exp (c₁ * tailStepSqSum proc.α proc.n) *
            (proc.θ_init ^ 4 + c₂ * tailStepSqSum proc.α proc.n)
        ≤ E_exp * (proc.θ_init ^ 4 + c₂ * S) := by gcongr
      _ = E_exp * proc.θ_init ^ 4 + (E_exp * c₂) * S := by ring
      _ ≤ D₃ * proc.θ_init ^ 4 + D₄ * S := by gcongr
  · obtain ⟨hZ4_int, hZ4_mom, _, _⟩ := hstep k (hθ_all k).1
    refine ⟨hZ4_int, hZ4_mom.trans ?_⟩
    have hth4 : 0 ≤ proc.θ_init ^ 4 := by positivity
    have hE_ge1 : 1 ≤ E_exp := Real.one_le_exp (mul_nonneg hc₁_nn hS_nn)
    calc B + C * ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P
        ≤ B + C * (Real.exp (c₁ * tailStepSqSum proc.α proc.n) *
            (proc.θ_init ^ 4 + c₂ * tailStepSqSum proc.α proc.n)) := by
            gcongr; exact (hθ_all k).2
      _ ≤ B + C * (E_exp * (proc.θ_init ^ 4 + c₂ * S)) := by gcongr
      _ = B + C * E_exp * proc.θ_init ^ 4 + C * E_exp * c₂ * S := by ring
      _ ≤ ((1 + C) * E_exp + B) * (1 + proc.θ_init ^ 4) +
            ((1 + C) * E_exp * c₂) * S := by
            have hE0 : 0 ≤ E_exp := (Real.exp_pos _).le
            have h_rem : 0 ≤ E_exp + C * E_exp + E_exp * proc.θ_init ^ 4 + B * proc.θ_init ^ 4 +
                E_exp * c₂ * S := by positivity
            linarith [show ((1 + C) * E_exp + B) * (1 + proc.θ_init ^ 4) +
              ((1 + C) * E_exp * c₂) * S =
              (B + C * E_exp * proc.θ_init ^ 4 + C * E_exp * c₂ * S) +
              (E_exp + C * E_exp + E_exp * proc.θ_init ^ 4 + B * proc.θ_init ^ 4 +
                E_exp * c₂ * S) by ring]
      _ = D₃ * (1 + proc.θ_init ^ 4) + D₄ * S := by
            dsimp only [D₃, D₄, z4BoundD3, z4BoundD4, E_exp, α_sup, c₁, c₂]

/-- **Proposition 1 (`\ref{prop:Z4}`, Appendix D, moment bound)**: under Assumption 1
(`\ref{as:existence}`), Robbins–Monro square-summable step sizes (`\ref{eq:alpha}`), and the
polynomial fourth-moment growth bound `E_θ[Z(θ, Y)^4] ≤ B + C θ^4`, the parameter fourth moments
`E[θ_{n+k}^4]` and natural-gradient fourth moments `E[Z_{n+1+k}^4]` are uniformly bounded in `k`
by an explicit affine function of `θ_n^4`. -/
theorem prop_Z4_fourth_moment_bdd {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M)
    (proc : PredictiveResamplingProcess M (Ω := Ω)) :
    ∃ D₃ D₄ : ℝ, 0 ≤ D₃ ∧ 0 ≤ D₄ ∧
      (∀ k : ℕ, Integrable (fun ω ↦ proc.θ (proc.n + k) ω ^ 4) proc.P ∧
        ∫ ω, proc.θ (proc.n + k) ω ^ 4 ∂proc.P ≤
          D₃ * proc.θ_init ^ 4 + D₄ * tailStepSqSum proc.α proc.n) ∧
      (∀ k : ℕ, Integrable (fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4) proc.P ∧
        ∫ ω, proc.naturalGradSeq (proc.n + 1 + k) ω ^ 4 ∂proc.P ≤
          D₃ * (1 + proc.θ_init ^ 4) + D₄ * tailStepSqSum proc.α proc.n) := by
  obtain ⟨B, C, hB_nn, hC_nn, hBC⟩ := hZ4
  exact ⟨z4BoundD3 B C _, z4BoundD4 B C _,
    prop_Z4_fourth_moment_bdd_of_step_le hEx hB_nn hC_nn hBC proc _ le_rfl⟩

/-- **Proposition 1 (`\ref{prop:Z4}`)**: under Assumption 1 (`\ref{as:existence}`), Robbins–Monro
square-summable step sizes (`\ref{eq:alpha}`), and the fourth-moment polynomial bound
`E_θ[Z(θ, Y)^4] ≤ B + C θ^4`, Assumption 2 (`\ref{as:UI}`) holds (`(Z_N^2)_{N > n}` is uniformly
integrable). -/
theorem prop_Z4_satisfiesUI {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    (hZ4 : SatisfiesFourthMomentPolyBound M)
    (proc : PredictiveResamplingProcess M (Ω := Ω)) :
    SatisfiesUIAssumption proc := by
  obtain ⟨D₃, D₄, _, _, _, hZ_bdd⟩ := prop_Z4_fourth_moment_bdd hEx hZ4 proc
  refine isUnifIntegrable_sq_of_pow_four_bdd
    (C := D₃ * (1 + proc.θ_init ^ 4) + D₄ * tailStepSqSum proc.α proc.n)
    (fun k ↦ ?_) (fun k ↦ (hZ_bdd k).1) (fun k ↦ (hZ_bdd k).2)
  exact (M.measurable_naturalGrad_uncurry.comp
    (((proc.stronglyMeasurable_θ _).mono (proc.ℱ.le _)).measurable.prodMk
      (Measurable.mono (proc.stronglyMeasurable_Y _) (proc.ℱ.le _)
        le_rfl))).aestronglyMeasurable

end PropositionZ4

/-! ### 4. Lemma 1 (`\ref{lem:L2}`, Appendix E): `L²`-Bounded Martingale & Tail Sums -/

section LemmaL2

/-- **Lemma 1 (`\ref{lem:L2}`, Part 1, Appendix E)**: under Assumptions 1 and 2, the sequence of
inverse Fisher informations `(ℐ(θ_{N-1})⁻¹)_{N > n}` is uniformly integrable. -/
theorem lem_L2_unifIntegrable_inv_fisherInfo {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc) :
    IsUnifIntegrable (fun k : ℕ ↦ fun ω ↦ (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹)
      (fun _ ↦ proc.P) := by
  have hce_ui := hUI.condExp (m := fun k : ℕ ↦ proc.ℱ (proc.n + k))
    (fun k ↦ proc.ℱ.le (proc.n + k))
  refine hce_ui.congr_ae fun k ↦ ?_
  have hidx : proc.n + 1 + k = (proc.n + k) + 1 := by omega
  have h1 := (proc.integrable_and_condExp_naturalGrad_sq hEx (Nat.le_add_right proc.n k)).2
  simpa only [hidx] using h1

/-- **Lemma 1 (`\ref{lem:L2}`, Part 2, Appendix E)**: under Assumptions 1 and 2 and
`∑_{N > n} α_N^2 < ∞`, the shifted increments `X_j = θ_{n+1+j} - θ_{n+j} = α_{n+1+j} Z_{n+1+j}`
form a square-integrable tail-sum martingale difference sequence (`IsTailSumMartingaleDiffSeq`)
with respect to `tailShiftFiltration proc.ℱ proc.n`, so `θ_N` converges `P`-almost surely and in
`L²(P)` to the limit process `θ_∞`. -/
theorem lem_L2_tailSumMartingaleDiffSeq {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc) :
    IsTailSumMartingaleDiffSeq (fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω)
      (tailShiftFiltration proc.ℱ proc.n) proc.P := by
  have hI_ui := lem_L2_unifIntegrable_inv_fisherInfo hEx hUI
  obtain ⟨K, hK_nn, hK_bdd⟩ := hI_ui.sup_integral_abs_le_prob
  have hdiff_eq (j : ℕ) (ω : Ω) :
      proc.diffSeq (proc.n + 1 + j) ω =
        proc.α (proc.n + 1 + j) * proc.naturalGradSeq (proc.n + 1 + j) ω := by
    have hgt : proc.n < proc.n + 1 + j := by omega
    simp [PredictiveResamplingProcess.diffSeq_def, hgt,
      proc.update_eq (proc.n + 1 + j) hgt ω, PredictiveResamplingProcess.naturalGradSeq_def]
  have hsq_int_val (j : ℕ) :
      ∫ ω, proc.diffSeq (proc.n + 1 + j) ω ^ 2 ∂proc.P =
        proc.α (proc.n + 1 + j) ^ 2 * ∫ ω, (M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹ ∂proc.P := by
    have hidx : proc.n + 1 + j = (proc.n + j) + 1 := by omega
    obtain ⟨hZ2_int, hZ2_ce⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j)
    have hZ2_eq : ∫ ω, proc.naturalGradSeq (proc.n + 1 + j) ω ^ 2 ∂proc.P =
        ∫ ω, (M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹ ∂proc.P := by
      rw [hidx, ← integral_condExp (proc.ℱ.le (proc.n + j)), integral_congr_ae hZ2_ce]
    have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω ^ 2) =
        fun ω ↦ proc.α (proc.n + 1 + j) ^ 2 * proc.naturalGradSeq (proc.n + 1 + j) ω ^ 2 := by
      ext ω; rw [hdiff_eq j ω]; ring
    rw [hfn, integral_const_mul, hZ2_eq]
  rw [isTailSumMartingaleDiffSeq_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hidx : proc.n + 1 + j = (proc.n + j) + 1 := by omega
    obtain ⟨hZ2_int, _⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
      (Nat.le_add_right proc.n j)
    obtain ⟨hZ1_int, hZ1_ce⟩ := proc.integrable_and_condExp_naturalGrad_eq_zero hEx
      (Nat.le_add_right proc.n j)
    rw [← hidx] at hZ2_int hZ1_int hZ1_ce
    have hsm : StronglyMeasurable[tailShiftFiltration proc.ℱ proc.n (j + 1)]
        (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω) := by
      rw [tailShiftFiltration_apply]
      have hidx2 : proc.n + (j + 1) = proc.n + 1 + j := by omega
      have hgt : proc.n < proc.n + 1 + j := by omega
      rw [hidx2]
      have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω) =
          fun ω ↦ proc.θ (proc.n + 1 + j) ω - proc.θ (proc.n + 1 + j - 1) ω := by
        ext ω; simp [PredictiveResamplingProcess.diffSeq_def, hgt]
      rw [hfn]
      exact (proc.stronglyMeasurable_θ _).sub
        ((proc.stronglyMeasurable_θ _).mono ((proc.ℱ).mono (by omega)))
    have hmem : MemLp (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω) 2 proc.P := by
      refine (memLp_two_iff_integrable_sq
        (hsm.mono ((tailShiftFiltration proc.ℱ proc.n).le (j + 1))).aestronglyMeasurable).mpr ?_
      have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω ^ 2) =
          fun ω ↦ proc.α (proc.n + 1 + j) ^ 2 * proc.naturalGradSeq (proc.n + 1 + j) ω ^ 2 := by
        ext ω; rw [hdiff_eq j ω]; ring
      rw [hfn]; exact hZ2_int.const_mul _
    refine ⟨hsm, hmem, hmem.integrable one_le_two, ?_⟩
    rw [tailShiftFiltration_apply]
    have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + j) ω) =
        proc.α (proc.n + 1 + j) • fun ω ↦ proc.naturalGradSeq (proc.n + 1 + j) ω := by
      ext ω; exact hdiff_eq j ω
    rw [hfn]
    filter_upwards [condExp_smul (proc.α (proc.n + 1 + j))
      (fun ω ↦ proc.naturalGradSeq (proc.n + 1 + j) ω) (proc.ℱ (proc.n + j)), hZ1_ce] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  · refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun j ↦ ?_)
      (Summable.mul_left K proc.robbinsMonro.summable_sq)
    rw [hsq_int_val j]
    have hle : ∫ ω, (M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹ ∂proc.P ≤ K := by
      have h1 := hK_bdd j
      have habs : (fun ω ↦ |(M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹|) =
          fun ω ↦ (M.fisherInfo (proc.θ (proc.n + j) ω))⁻¹ := by
        ext ω; exact abs_of_nonneg (inv_nonneg.mpr (hEx.fisherInfo_pos _ (proc.θ_mem _ ω)).le)
      rwa [habs] at h1
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- Canonical `P`-a.e. and `L²(P)` martingale posterior limit `θ_∞` defined via
`Filtration.limitProcess`. -/
noncomputable def PredictiveResamplingProcess.thetaLimit {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) : Ω → ℝ :=
  fun ω ↦ proc.θ_init +
    (tailShiftFiltration proc.ℱ proc.n).limitProcess
      (fun m ω' ↦ ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω') proc.P ω

lemma PredictiveResamplingProcess.thetaLimit_def {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (ω : Ω) :
    proc.thetaLimit ω = proc.θ_init +
      (tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω') proc.P ω := rfl

lemma PredictiveResamplingProcess.theta_add_eq_init_add_sum {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (m : ℕ) (ω : Ω) :
    proc.θ_init + ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω =
      proc.θ (proc.n + m) ω := by
  induction m with
  | zero => simp [proc.θ_eq_init proc.n le_rfl ω]
  | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have hidx1 : proc.n + (m + 1) = proc.n + 1 + m := by omega
      have hidx2 : proc.n + 1 + m - 1 = proc.n + m := by omega
      have hgt : proc.n < proc.n + 1 + m := by omega
      rw [hidx1]
      simp [PredictiveResamplingProcess.diffSeq_def, hgt, hidx2]

lemma PredictiveResamplingProcess.thetaLimit_sub_theta_eq {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (k : ℕ) (ω : Ω) :
    proc.thetaLimit ω - proc.θ (proc.n + k) ω =
      (tailShiftFiltration proc.ℱ proc.n).limitProcess
        (fun m ω' ↦ ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω') proc.P ω -
      ∑ j ∈ Finset.range k, proc.diffSeq (proc.n + 1 + j) ω := by
  dsimp only [PredictiveResamplingProcess.thetaLimit]
  rw [← proc.theta_add_eq_init_add_sum k ω]
  ring

end LemmaL2

/-! ### 5. Lemmas B.1 & B.2 (`\ref{app:lem:var}`, `\ref{app:lem:lind}`) and Theorem 1 -/

section PredictiveCLTMain

private lemma tailInvSqSum_weighted_tendsto (n : ℕ) {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto x atTop (𝓝 L)) :
    Tendsto (fun k : ℕ ↦ (tailInvSqSum (n + k))⁻¹ *
      ∑' j : ℕ, ((n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * x (k + j)) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds] at hx ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hx (ε / 2) (half_pos hε))
  refine eventually_atTop.mpr ⟨M₀, fun k hk ↦ ?_⟩
  let w : ℕ → ℝ := fun j ↦ ((n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2
  have hw_nn : ∀ j : ℕ, 0 ≤ w j := fun j ↦ by dsimp only [w]; positivity
  have hw_sum : Summable w := summable_tailInvSqSum (n + k)
  have hr_pos : 0 < tailInvSqSum (n + k) := tailInvSqSum_pos _
  have hsum1 : Summable (fun j : ℕ ↦ w j * x (k + j)) := by
    refine Summable.of_norm_bounded (g := fun j ↦ w j * (|L| + ε / 2))
      (hw_sum.mul_right (|L| + ε / 2)) fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn j)]
    have hdist : |x (k + j) - L| < ε / 2 := by
      simpa [Real.dist_eq] using hM₀ (k + j) (by omega)
    have hxb : |x (k + j)| ≤ |L| + ε / 2 := by
      have := abs_sub_abs_le_abs_sub (x (k + j)) L; linarith
    exact mul_le_mul_of_nonneg_left hxb (hw_nn j)
  have hsum2 : Summable (fun j : ℕ ↦ w j * L) := hw_sum.mul_right L
  have hdiff : (tailInvSqSum (n + k))⁻¹ * (∑' j : ℕ, w j * x (k + j)) - L =
      (tailInvSqSum (n + k))⁻¹ * ∑' j : ℕ, w j * (x (k + j) - L) := by
    have hL_eq : L = (tailInvSqSum (n + k))⁻¹ * ∑' j : ℕ, w j * L := by
      rw [tsum_mul_right]
      exact (inv_mul_cancel_left₀ hr_pos.ne' L).symm
    conv_lhs => rhs; rw [hL_eq]
    rw [← mul_sub, ← hsum1.tsum_sub hsum2]
    congr 1; refine tsum_congr fun j ↦ by ring
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_pos.le)]
  have htsum_bd : |∑' j : ℕ, w j * (x (k + j) - L)| ≤ tailInvSqSum (n + k) * (ε / 2) := by
    have hsub_sum : Summable (fun j : ℕ ↦ w j * (x (k + j) - L)) :=
      (hsum1.sub hsum2).congr fun j ↦ by ring
    have hsub_norm : Summable (fun j : ℕ ↦ |w j * (x (k + j) - L)|) :=
      hsub_sum.abs
    have hterm_le : ∀ j : ℕ, |w j * (x (k + j) - L)| ≤ w j * (ε / 2) := fun j ↦ by
      rw [abs_mul, abs_of_nonneg (hw_nn j)]
      have hdist : |x (k + j) - L| < ε / 2 := by
        simpa [Real.dist_eq] using hM₀ (k + j) (by omega)
      exact mul_le_mul_of_nonneg_left hdist.le (hw_nn j)
    calc |∑' j : ℕ, w j * (x (k + j) - L)|
        ≤ ∑' j : ℕ, |w j * (x (k + j) - L)| := by
          refine abs_le.mpr ⟨?_, Summable.tsum_le_tsum (fun j ↦ le_abs_self _) hsub_sum hsub_norm⟩
          rw [← tsum_neg]
          exact Summable.tsum_le_tsum (fun j ↦ neg_abs_le _) hsub_norm.neg hsub_sum
      _ ≤ ∑' j : ℕ, w j * (ε / 2) :=
          Summable.tsum_le_tsum hterm_le hsub_norm (hw_sum.mul_right (ε / 2))
      _ = tailInvSqSum (n + k) * (ε / 2) := tsum_mul_right
  calc (tailInvSqSum (n + k))⁻¹ * |∑' j : ℕ, w j * (x (k + j) - L)|
      ≤ (tailInvSqSum (n + k))⁻¹ * (tailInvSqSum (n + k) * (ε / 2)) :=
        mul_le_mul_of_nonneg_left htsum_bd (inv_nonneg.mpr hr_pos.le)
    _ = ε / 2 := by field_simp [hr_pos.ne']
    _ < ε := half_lt_self hε

/-- **Lemma B.1 (`\ref{app:lem:var}`)**: under Assumptions 1 and 2, for `r_N^2 = ∑_{i=N+1}^∞ i⁻²`,
`r_N^{-2} V_N^2 → ℐ(θ_∞)⁻¹` `P`-a.e., `r_N^{-2} s_N^2 → E[ℐ(θ_∞)⁻¹]`, and
`V_N^2 / s_N^2 → ℐ(θ_∞)⁻¹ / E[ℐ(θ_∞)⁻¹]` `P`-a.e. (provided `θ_∞ ∈ M.Θ` `P`-a.e.). -/
theorem lem_var_tendsto_ratio {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc)
    (hα : proc.α = invStep)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    let vLim : Ω → ℝ := fun ω ↦ (M.fisherInfo (proc.thetaLimit ω))⁻¹
    Integrable vLim proc.P ∧ 0 < ∫ ω, vLim ω ∂proc.P ∧
      (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
        (tailInvSqSum (proc.n + k))⁻¹ * proc.predCondVar (proc.n + k) ω) atTop (𝓝 (vLim ω))) ∧
      Tendsto (fun k : ℕ ↦
        (tailInvSqSum (proc.n + k))⁻¹ * proc.predUncondVar (proc.n + k)) atTop
        (𝓝 (∫ ω, vLim ω ∂proc.P)) ∧
      (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
        proc.predCondVar (proc.n + k) ω / proc.predUncondVar (proc.n + k)) atTop
        (𝓝 (vLim ω / ∫ ω', vLim ω' ∂proc.P))) := by
  intro vLim
  have hmds := lem_L2_tailSumMartingaleDiffSeq hEx hUI
  have hI_ui := lem_L2_unifIntegrable_inv_fisherInfo hEx hUI
  have hlim_ae := (hmds.tendsto_tail_limitProcess 0).1
  have hθ_tendsto : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦ proc.θ (proc.n + k) ω) atTop
      (𝓝 (proc.thetaLimit ω)) := by
    filter_upwards [hlim_ae] with ω hω
    have h0 : Tendsto (fun m : ℕ ↦ proc.θ_init +
        ∑ j ∈ Finset.range m, proc.diffSeq (proc.n + 1 + j) ω) atTop
        (𝓝 (proc.thetaLimit ω)) :=
      tendsto_const_nhds.add (by simpa using hω)
    exact h0.congr fun m ↦ proc.theta_add_eq_init_add_sum m ω
  have hI_tendsto_ae : ∀ᵐ ω ∂proc.P,
      Tendsto (fun k : ℕ ↦ (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹) atTop (𝓝 (vLim ω)) := by
    filter_upwards [hθ_tendsto, hlim_mem] with ω hω hmem
    exact (hEx.continuousAt_inv_fisherInfo hmem).tendsto.comp hω
  have hI_meas (k : ℕ) :
      AEStronglyMeasurable (fun ω ↦ (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹) proc.P :=
    (M.measurable_fisherInfo.inv.comp
      ((proc.stronglyMeasurable_θ (proc.n + k)).mono
        (proc.ℱ.le (proc.n + k))).measurable).aestronglyMeasurable
  obtain ⟨hvLim_int, hvLim_L1⟩ := hI_ui.tendsto_integral_abs_sub_of_tendsto_ae hI_tendsto_ae
  have hvLim_mean_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ ω, (M.fisherInfo (proc.θ (proc.n + k) ω))⁻¹ ∂proc.P) atTop
        (𝓝 (∫ ω, vLim ω ∂proc.P)) :=
    hI_ui.tendsto_integral_of_tendsto_ae hI_tendsto_ae
  have hvLim_pos_ae : ∀ᵐ ω ∂proc.P, 0 < vLim ω :=
    hlim_mem.mono fun ω hmem ↦ inv_pos.mpr (hEx.fisherInfo_pos _ hmem)
  have hvLim_mean_pos : 0 < ∫ ω, vLim ω ∂proc.P := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (hvLim_pos_ae.mono fun _ h ↦ h.le) hvLim_int]
    have hsupp : Function.support vLim =ᵐ[proc.P] Set.univ :=
      hvLim_pos_ae.mono fun ω hω ↦ by simp [Function.mem_support, hω.ne']
    rw [measure_congr hsupp, measure_univ]
    exact zero_lt_one
  have hVN_ae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ * proc.predCondVar (proc.n + k) ω) atTop (𝓝 (vLim ω)) := by
    filter_upwards [hI_tendsto_ae] with ω hω
    refine (tailInvSqSum_weighted_tendsto proc.n hω).congr fun k ↦ ?_
    congr 1; refine tsum_congr fun j ↦ ?_
    have hidx : proc.n + k + j = proc.n + (k + j) := by omega
    simp [hα, invStep_def, hidx]
  have hsN_lim : Tendsto (fun k : ℕ ↦
      (tailInvSqSum (proc.n + k))⁻¹ * proc.predUncondVar (proc.n + k)) atTop
      (𝓝 (∫ ω, vLim ω ∂proc.P)) := by
    refine (tailInvSqSum_weighted_tendsto proc.n hvLim_mean_tendsto).congr fun k ↦ ?_
    congr 1; refine tsum_congr fun j ↦ ?_
    have hidx : proc.n + k + j = proc.n + (k + j) := by omega
    simp [hα, invStep_def, hidx]
  have hratio_ae : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      proc.predCondVar (proc.n + k) ω / proc.predUncondVar (proc.n + k)) atTop
      (𝓝 (vLim ω / ∫ ω', vLim ω' ∂proc.P)) := by
    filter_upwards [hVN_ae] with ω hω
    have hdiv := hω.div hsN_lim hvLim_mean_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards with k
    have hr_ne : (tailInvSqSum (proc.n + k))⁻¹ ≠ 0 := (inv_pos.mpr (tailInvSqSum_pos _)).ne'
    simp only [Pi.div_apply]
    exact mul_div_mul_left _ _ hr_ne
  exact ⟨hvLim_int, hvLim_mean_pos, hVN_ae, hsN_lim, hratio_ae⟩

lemma PredictiveResamplingProcess.tailUncondVar_diffSeq {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (hEx : SatisfiesExistenceAssumption M) (proc : PredictiveResamplingProcess M (Ω := Ω))
    (k : ℕ) :
    tailUncondVar (fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω) proc.P k =
      proc.predUncondVar (proc.n + k) := by
  rw [tailUncondVar_def, PredictiveResamplingProcess.predUncondVar_def]
  refine tsum_congr fun j ↦ ?_
  have hidx1 : proc.n + 1 + (k + j) = proc.n + k + 1 + j := by omega
  have hidx2 : proc.n + (k + j) = proc.n + k + j := by omega
  have hgt : proc.n < proc.n + 1 + (k + j) := by omega
  obtain ⟨hZ2_int, hZ2_ce⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
    (Nat.le_add_right proc.n (k + j))
  have hZ2_eq : ∫ ω, proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2 ∂proc.P =
      ∫ ω, (M.fisherInfo (proc.θ (proc.n + (k + j)) ω))⁻¹ ∂proc.P := by
    have hidx3 : proc.n + 1 + (k + j) = (proc.n + (k + j)) + 1 := by omega
    rw [hidx3, ← integral_condExp (proc.ℱ.le (proc.n + (k + j))), integral_congr_ae hZ2_ce]
  have hfn : (fun ω ↦ proc.diffSeq (proc.n + 1 + (k + j)) ω ^ 2) =
      fun ω ↦ proc.α (proc.n + 1 + (k + j)) ^ 2 *
        proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2 := by
    ext ω
    simp [PredictiveResamplingProcess.diffSeq_def, hgt,
      proc.update_eq (proc.n + 1 + (k + j)) hgt ω,
      PredictiveResamplingProcess.naturalGradSeq_def, mul_pow]
  rw [hfn, integral_const_mul, hZ2_eq, hidx1, hidx2]

lemma PredictiveResamplingProcess.tailPredictableQuadVar_diffSeq {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (hEx : SatisfiesExistenceAssumption M) (proc : PredictiveResamplingProcess M (Ω := Ω))
    (k : ℕ) :
    tailPredictableQuadVar (fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω)
      (tailShiftFiltration proc.ℱ proc.n) proc.P k =ᵐ[proc.P]
      proc.predCondVar (proc.n + k) := by
  have hall : ∀ j : ℕ, ∀ᵐ ω ∂proc.P,
      (proc.P[fun ω' ↦ proc.diffSeq (proc.n + 1 + (k + j)) ω' ^ 2 |
        tailShiftFiltration proc.ℱ proc.n (k + j)]) ω =
        proc.α (proc.n + k + 1 + j) ^ 2 * (M.fisherInfo (proc.θ (proc.n + k + j) ω))⁻¹ := by
    intro j
    rw [tailShiftFiltration_apply]
    have hidx1 : proc.n + 1 + (k + j) = proc.n + k + 1 + j := by omega
    have hidx2 : proc.n + (k + j) = proc.n + k + j := by omega
    have hidx3 : proc.n + 1 + (k + j) = (proc.n + (k + j)) + 1 := by omega
    have hgt : proc.n < proc.n + 1 + (k + j) := by omega
    obtain ⟨_, hZ2_ce⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
      (Nat.le_add_right proc.n (k + j))
    rw [← hidx3] at hZ2_ce
    have hfn : (fun ω' ↦ proc.diffSeq (proc.n + 1 + (k + j)) ω' ^ 2) =
        proc.α (proc.n + 1 + (k + j)) ^ 2 •
          fun ω' ↦ proc.naturalGradSeq (proc.n + 1 + (k + j)) ω' ^ 2 := by
      ext ω'
      simp [PredictiveResamplingProcess.diffSeq_def, hgt,
        proc.update_eq (proc.n + 1 + (k + j)) hgt ω',
        PredictiveResamplingProcess.naturalGradSeq_def, mul_pow]
    rw [hfn]
    filter_upwards [condExp_smul (proc.α (proc.n + 1 + (k + j)) ^ 2)
      (fun ω' ↦ proc.naturalGradSeq (proc.n + 1 + (k + j)) ω' ^ 2)
      (proc.ℱ (proc.n + (k + j))), hZ2_ce] with ω h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, h2, hidx1, hidx2]
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  rw [tailPredictableQuadVar_def, PredictiveResamplingProcess.predCondVar_def]
  exact tsum_congr hω

/-- **Lemma B.2 (`\ref{app:lem:lind}`)**: under Assumptions 1 and 2 with `α_N = N⁻¹`, the shifted
martingale differences `j ↦ proc.diffSeq (proc.n + 1 + j)` satisfy the unconditional tail
Lindeberg condition `IsUncondLindebergTail`. -/
theorem lem_lind_uncondLindebergTail {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc)
    (hα : proc.α = invStep)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    IsUncondLindebergTail (fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω) proc.P := by
  let X : ℕ → Ω → ℝ := fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω
  obtain ⟨_, hD_pos, _, hsN_lim, _⟩ := lem_var_tendsto_ratio hEx hUI hα hlim_mem
  let D : ℝ := ∫ ω, (M.fisherInfo (proc.thetaLimit ω))⁻¹ ∂proc.P
  rw [isUncondLindebergTail_iff]
  intro ε hε
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hκ_pos : 0 < D / 2 := half_pos hD_pos
  have hev_s : ∀ᶠ k in atTop, D / 2 ≤ (tailInvSqSum (proc.n + k))⁻¹ *
      proc.predUncondVar (proc.n + k) := by
    have h1 := (Metric.tendsto_nhds.mp hsN_lim (D / 2) hκ_pos)
    refine h1.mono fun k hk ↦ ?_
    rw [Real.dist_eq] at hk
    linarith [(abs_lt.mp hk).1]
  let η_tol : ℝ := (δ / 2) / (2 / D)
  obtain ⟨K_ui, hK_ui_nn, hK_ui⟩ := (isUnifIntegrable_iff.mp hUI).2 η_tol (by positivity)
  let thr : ℝ := max (Real.sqrt K_ui) 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (thr ^ 2 / (ε ^ 2 * (D / 2)))
  have hX_meas (m : ℕ) : Measurable (fun ω ↦ X m ω) := by
    have hgt : proc.n < proc.n + 1 + m := by omega
    have heq : (fun ω ↦ X m ω) =
        fun ω ↦ proc.θ (proc.n + 1 + m) ω - proc.θ (proc.n + 1 + m - 1) ω := by
      ext ω; dsimp only [X]; rw [PredictiveResamplingProcess.diffSeq_def]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot
    rw [heq]
    exact ((proc.stronglyMeasurable_θ (proc.n + 1 + m)).mono (proc.ℱ.le _)).measurable.sub
      ((proc.stronglyMeasurable_θ (proc.n + 1 + m - 1)).mono (proc.ℱ.le _)).measurable
  filter_upwards [hev_s, eventually_ge_atTop N₀] with k hsk hkN₀
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ?_]
  swap
  · exact mul_nonneg (inv_nonneg.mpr (tailUncondVar_nonneg _ _ _))
      (tsum_nonneg fun j ↦ setIntegral_nonneg_ae
        (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
        (.of_forall fun _ _ ↦ sq_nonneg _))
  rw [proc.tailUncondVar_diffSeq hEx k]
  have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos _
  have hs_pos : 0 < proc.predUncondVar (proc.n + k) := by
    have h1 : 0 < tailInvSqSum (proc.n + k) * (D / 2) := mul_pos hr_pos hκ_pos
    have h2 : tailInvSqSum (proc.n + k) * (D / 2) ≤ proc.predUncondVar (proc.n + k) := by
      have := mul_le_mul_of_nonneg_left hsk hr_pos.le
      rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
    linarith
  have hs_inv_le : (proc.predUncondVar (proc.n + k))⁻¹ ≤
      (2 / D) * (tailInvSqSum (proc.n + k))⁻¹ := by
    have h1 : (tailInvSqSum (proc.n + k) * (D / 2)) ≤ proc.predUncondVar (proc.n + k) := by
      have := mul_le_mul_of_nonneg_left hsk hr_pos.le
      rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
    calc (proc.predUncondVar (proc.n + k))⁻¹
        ≤ (tailInvSqSum (proc.n + k) * (D / 2))⁻¹ :=
          inv_anti₀ (mul_pos hr_pos hκ_pos) h1
      _ = (2 / D) * (tailInvSqSum (proc.n + k))⁻¹ := by field_simp [hr_pos.ne', hD_pos.ne']
  have hterm (j : ℕ) :
      ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
        X (k + j) ω ^ 2 ∂proc.P ≤
      ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol := by
    have ha_pos : 0 < ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ := by positivity
    have hX_eq (ω : Ω) : X (k + j) ω =
        ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ * proc.naturalGradSeq (proc.n + 1 + (k + j)) ω := by
      have hidx : proc.n + 1 + (k + j) = proc.n + k + 1 + j := by omega
      have hgt : proc.n < proc.n + 1 + (k + j) := by omega
      dsimp only [X]
      rw [PredictiveResamplingProcess.diffSeq_def,
        ite_eq_left_iff.mpr fun hnot ↦ absurd hgt hnot,
        proc.update_eq (proc.n + 1 + (k + j)) hgt ω, add_sub_cancel_left]
      simp only [PredictiveResamplingProcess.naturalGradSeq_def, hα, invStep_def, hidx]
    have h_ir2 : ((proc.n + k + 1 : ℕ) : ℝ) ≤
        ((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum (proc.n + k) := by
      have hlow := inv_succ_le_tailInvSqSum (proc.n + k)
      have hge : ((proc.n + k + 1 : ℕ) : ℝ) ≤ ((proc.n + k + 1 + j : ℕ) : ℝ) := by
        exact_mod_cast (by omega : proc.n + k + 1 ≤ proc.n + k + 1 + j)
      calc ((proc.n + k + 1 : ℕ) : ℝ)
          = ((proc.n + k + 1 : ℕ) : ℝ) ^ 2 * ((proc.n + k + 1 : ℕ) : ℝ)⁻¹ := by
              field_simp
        _ ≤ ((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum (proc.n + k) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hge 2) hlow
                (by positivity) (by positivity)
    have hK_lt : K_ui < ε ^ 2 * (((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 *
        proc.predUncondVar (proc.n + k)) := by
      have h1 : thr ^ 2 < ε ^ 2 * (D / 2) * (k : ℝ) := by
        have hk' : (N₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN₀
        have hpos : 0 < ε ^ 2 * (D / 2) := by positivity
        have hN₀' : thr ^ 2 < ε ^ 2 * (D / 2) * (N₀ : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hN₀
          rwa [mul_comm] at this
        nlinarith [sq_pos_of_pos hε, hκ_pos]
      have hK_le_thr : K_ui ≤ thr ^ 2 := by
        calc K_ui = Real.sqrt K_ui ^ 2 := (Real.sq_sqrt hK_ui_nn).symm
          _ ≤ thr ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
      have h_nk1 : (k : ℝ) ≤ ((proc.n + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ proc.n + k + 1)
      have hs_low : tailInvSqSum (proc.n + k) * (D / 2) ≤ proc.predUncondVar (proc.n + k) := by
        have := mul_le_mul_of_nonneg_left hsk hr_pos.le
        rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
      calc K_ui ≤ thr ^ 2 := hK_le_thr
        _ < ε ^ 2 * (D / 2) * (k : ℝ) := h1
        _ ≤ ε ^ 2 * (D / 2) * ((proc.n + k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h_nk1 (by positivity)
        _ ≤ ε ^ 2 * (D / 2) *
              (((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 * tailInvSqSum (proc.n + k)) :=
            mul_le_mul_of_nonneg_left h_ir2 (by positivity)
        _ = ε ^ 2 * (((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 *
              (tailInvSqSum (proc.n + k) * (D / 2))) := by ring
        _ ≤ ε ^ 2 * (((proc.n + k + 1 + j : ℕ) : ℝ) ^ 2 * proc.predUncondVar (proc.n + k)) := by
            gcongr
    have hsub : {ω | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω|} ⊆
        {ω | K_ui < |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hX_eq ω, abs_mul, abs_of_pos ha_pos] at hω
      have hgt : ε * Real.sqrt (proc.predUncondVar (proc.n + k)) *
          ((proc.n + k + 1 + j : ℕ) : ℝ) <
          |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω| := by
        have h1 := mul_lt_mul_of_pos_right hω
          (by positivity : (0 : ℝ) < ((proc.n + k + 1 + j : ℕ) : ℝ))
        have hne : ((proc.n + k + 1 + j : ℕ) : ℝ) ≠ 0 := by positivity
        have heq : ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ *
            |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω| *
            ((proc.n + k + 1 + j : ℕ) : ℝ) =
            |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω| := by
          rw [mul_comm (((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹), mul_assoc,
            inv_mul_cancel₀ hne, mul_one]
        linarith
      have hsq := pow_lt_pow_left₀ hgt (by positivity) two_ne_zero
      rw [mul_pow, mul_pow, Real.sq_sqrt hs_pos.le, sq_abs] at hsq
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith
    obtain ⟨hZ2_int, _⟩ := proc.integrable_and_condExp_naturalGrad_sq hEx
      (Nat.le_add_right proc.n (k + j))
    have hidx3 : proc.n + 1 + (k + j) = (proc.n + (k + j)) + 1 := by omega
    rw [← hidx3] at hZ2_int
    have hZ2_abs_int : Integrable (fun ω ↦ |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2|)
        proc.P := hZ2_int.abs
    have hrew : (fun ω ↦ X (k + j) ω ^ 2) =
        fun ω ↦ ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 *
          |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2| := by
      ext ω
      rw [hX_eq ω, mul_pow,
        abs_of_nonneg (sq_nonneg (proc.naturalGradSeq (proc.n + 1 + (k + j)) ω))]
    rw [hrew, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmono : ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
          |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2| ∂proc.P ≤
        ∫ ω in {ω' | K_ui < |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω' ^ 2|},
          |proc.naturalGradSeq (proc.n + 1 + (k + j)) ω ^ 2| ∂proc.P :=
      setIntegral_mono_set hZ2_abs_int.integrableOn (.of_forall fun _ ↦ abs_nonneg _)
        hsub.eventuallySubset
    exact hmono.trans (hK_ui (k + j))
  -- Sum over `j : ℕ`
  have htsum_le : (∑' j : ℕ,
      ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
        X (k + j) ω ^ 2 ∂proc.P) ≤ tailInvSqSum (proc.n + k) * η_tol := by
    have hsum_lhs : Summable (fun j : ℕ ↦
        ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
          X (k + j) ω ^ 2 ∂proc.P) :=
      Summable.of_nonneg_of_le
        (fun j ↦ setIntegral_nonneg_ae
          (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
          (.of_forall fun _ _ ↦ sq_nonneg _))
        hterm ((summable_tailInvSqSum (proc.n + k)).mul_right η_tol)
    calc (∑' j : ℕ,
            ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
              X (k + j) ω ^ 2 ∂proc.P)
        ≤ ∑' j : ℕ, ((proc.n + k + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 * η_tol :=
          Summable.tsum_le_tsum hterm hsum_lhs
            ((summable_tailInvSqSum (proc.n + k)).mul_right η_tol)
      _ = tailInvSqSum (proc.n + k) * η_tol := tsum_mul_right
  calc (proc.predUncondVar (proc.n + k))⁻¹ *
        ∑' j : ℕ,
          ∫ ω in {ω' | ε * Real.sqrt (proc.predUncondVar (proc.n + k)) < |X (k + j) ω'|},
            X (k + j) ω ^ 2 ∂proc.P
      ≤ ((2 / D) * (tailInvSqSum (proc.n + k))⁻¹) * (tailInvSqSum (proc.n + k) * η_tol) :=
        mul_le_mul hs_inv_le htsum_le
          (tsum_nonneg fun j ↦
            setIntegral_nonneg_ae
              (measurableSet_Ioi.preimage (hX_meas (k + j)).norm)
              (.of_forall fun _ _ ↦ sq_nonneg _))
          (by positivity)
    _ = δ / 2 := by
        dsimp only [η_tol]
        have h2D : (2 / D) ≠ 0 := by positivity
        field_simp [hr_pos.ne', h2D, hD_pos.ne']
        exact div_self hD_pos.ne'
    _ < δ := half_lt_self hδ

/-- **Theorem 1 (`\ref{th:pred_CLT}`, Predictive Central Limit Theorem)**: under Assumptions 1 and 2
with learning rate `α_N = N⁻¹`,
1. `V_N^2 / s_N^2 → ℐ(θ_∞)⁻¹ / E[ℐ(θ_∞)⁻¹]` `P`-almost surely,
2. `s_N⁻¹ (θ_∞ - θ_N)` converges `(⨆ k, ℱ k)`-stably to `N(0, ℐ(θ_∞)⁻¹ / E[ℐ(θ_∞)⁻¹])`, and
3. `V_N⁻¹ (θ_∞ - θ_N)` converges `(⨆ k, ℱ k)`-mixing and in distribution to `N(0, 1)`. -/
theorem th_pred_CLT {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {proc : PredictiveResamplingProcess M (Ω := Ω)} (hUI : SatisfiesUIAssumption proc)
    (hα : proc.α = invStep)
    (hlim_mem : ∀ᵐ ω ∂proc.P, proc.thetaLimit ω ∈ M.Θ) :
    let vLim : Ω → ℝ := fun ω ↦ (M.fisherInfo (proc.thetaLimit ω))⁻¹
    let ηSq : Ω → ℝ := fun ω ↦ max 0 (vLim ω / ∫ ω', vLim ω' ∂proc.P)
    (∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      proc.predCondVar (proc.n + k) ω / proc.predUncondVar (proc.n + k)) atTop (𝓝 (ηSq ω))) ∧
    TendstoStablyKernel
      (fun k ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predUncondVar (proc.n + k))) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (ηSq ω) (le_max_left _ _)))
      (⨆ k, tailShiftFiltration proc.ℱ proc.n k) (m₀ := ‹MeasurableSpace Ω›) proc.P ∧
    @TendstoMixing ℕ Ω ℝ ℝ _ _
      (fun k ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predCondVar (proc.n + k) ω)) atTop
      (id : ℝ → ℝ) (⨆ k, tailShiftFiltration proc.ℱ proc.n k)
      ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1) := by
  intro vLim ηSq
  obtain ⟨_, hD_pos, hVN_ae, hsN_lim, hratio_ae⟩ := lem_var_tendsto_ratio hEx hUI hα hlim_mem
  have hmds := lem_L2_tailSumMartingaleDiffSeq hEx hUI
  have hlind := lem_lind_uncondLindebergTail hEx hUI hα hlim_mem
  let X : ℕ → Ω → ℝ := fun j ω ↦ proc.diffSeq (proc.n + 1 + j) ω
  let ℱ' : Filtration ℕ ‹MeasurableSpace Ω› := tailShiftFiltration proc.ℱ proc.n
  let D : ℝ := ∫ ω', vLim ω' ∂proc.P
  have hη_eq_ae : ∀ᵐ ω ∂proc.P, ηSq ω = vLim ω / D := by
    filter_upwards [hlim_mem] with ω hmem
    have hnn : 0 ≤ vLim ω / D :=
      div_nonneg (inv_nonneg.mpr (hEx.fisherInfo_pos _ hmem).le) hD_pos.le
    exact max_eq_right hnn
  have hη_pos_ae : ∀ᵐ ω ∂proc.P, 0 < ηSq ω := by
    filter_upwards [hlim_mem, hη_eq_ae] with ω hmem heq
    rw [heq]
    exact div_pos (inv_pos.mpr (hEx.fisherInfo_pos _ hmem)) hD_pos
  have h1 : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      proc.predCondVar (proc.n + k) ω / proc.predUncondVar (proc.n + k)) atTop (𝓝 (ηSq ω)) := by
    filter_upwards [hratio_ae, hη_eq_ae] with ω hω heq
    rwa [heq]
  have hθlim_m : Measurable[⨆ k, ℱ' k] proc.thetaLimit :=
    measurable_const.add Filtration.stronglyMeasurable_limitProcess.measurable
  have hη_m : Measurable[⨆ k, ℱ' k] ηSq :=
    measurable_const.max (((M.measurable_fisherInfo.comp hθlim_m).inv).div_const D)
  have hs_pos : ∀ᶠ k in atTop, 0 < tailUncondVar X proc.P k := by
    have h1' := (Metric.tendsto_nhds.mp hsN_lim (D / 2) (half_pos hD_pos))
    refine h1'.mono fun k hk ↦ ?_
    rw [proc.tailUncondVar_diffSeq hEx k]
    have hr_pos : 0 < tailInvSqSum (proc.n + k) := tailInvSqSum_pos _
    rw [Real.dist_eq] at hk
    have hlow : D / 2 ≤ (tailInvSqSum (proc.n + k))⁻¹ * proc.predUncondVar (proc.n + k) := by
      linarith [(abs_lt.mp hk).1]
    have hmul : tailInvSqSum (proc.n + k) * (D / 2) ≤ proc.predUncondVar (proc.n + k) := by
      have := mul_le_mul_of_nonneg_left hlow hr_pos.le
      rwa [mul_inv_cancel_left₀ hr_pos.ne'] at this
    linarith [mul_pos hr_pos (half_pos hD_pos)]
  let T_tail : ℕ → Ω → ℝ := fun k ω ↦ proc.thetaLimit ω - proc.θ (proc.n + k) ω
  have hT_meas (k : ℕ) : AEMeasurable (T_tail k) proc.P :=
    ((hθlim_m.mono (iSup_le ℱ'.le) le_rfl).sub
      ((proc.stronglyMeasurable_θ (proc.n + k)).mono (proc.ℱ.le _)).measurable).aemeasurable
  have hT_lim (k : ℕ) : Tendsto (fun m ↦ eLpNorm
      ((fun ω ↦ ∑ j ∈ Finset.range m, X (k + j) ω) - T_tail k) 2 proc.P) atTop (𝓝 0) := by
    refine (hmds.tendsto_tail_limitProcess k).2.1.congr fun m ↦
      eLpNorm_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply, X, T_tail, proc.thetaLimit_sub_theta_eq k ω]
  have hV_ae_lim : ∀ᵐ ω ∂proc.P, Tendsto (fun k : ℕ ↦
      tailPredictableQuadVar X ℱ' proc.P k ω / tailUncondVar X proc.P k) atTop (𝓝 (ηSq ω)) := by
    have hall_V : ∀ᵐ ω ∂proc.P, ∀ k : ℕ,
        tailPredictableQuadVar X ℱ' proc.P k ω = proc.predCondVar (proc.n + k) ω :=
      ae_all_iff.mpr fun k ↦ proc.tailPredictableQuadVar_diffSeq hEx k
    filter_upwards [h1, hall_V] with ω hω hVω
    refine hω.congr fun k ↦ ?_
    rw [hVω k, proc.tailUncondVar_diffSeq hEx k]
  have hV_aem (k : ℕ) :
      AEMeasurable (fun ω ↦ tailPredictableQuadVar X ℱ' proc.P k ω / tailUncondVar X proc.P k)
        proc.P := by
    rw [tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar]
    exact ((hmds.infiniteArray.summable_and_integrable_infiniteRowPredictableQuadVar
      k).2.1.aemeasurable).div_const _
  have hV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k ↦ proc.P.real {ω | ε ≤ |tailPredictableQuadVar X ℱ' proc.P k ω /
        tailUncondVar X proc.P k - ηSq ω|}) atTop (𝓝 0) := by
    intro ε hε
    have hm := tendstoInMeasure_of_tendsto_ae
      (fun k ↦ (hV_aem k).aestronglyMeasurable) hV_ae_lim
    simpa only [Real.dist_eq] using (tendstoInMeasure_iff_measureReal_dist.mp hm) ε hε
  obtain ⟨hst_raw, hmix_raw⟩ :=
    hmds.tendstoStablyKernel_and_mixing_of_uncondLindeberg (P' := gaussianReal 0 1)
      hT_meas hT_lim hs_pos (fun _ ↦ le_max_left _ _) hη_m hV_prob hlind
  have hst : TendstoStablyKernel
      (fun k ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predUncondVar (proc.n + k))) atTop
      (fun ω ↦ gaussianReal 0 (NNReal.mk (ηSq ω) (le_max_left _ _)))
      (⨆ k, ℱ' k) (m₀ := ‹MeasurableSpace Ω›) proc.P := by
    refine hst_raw.congr fun k ↦ Filter.EventuallyEq.of_eq (funext fun ω ↦ ?_)
    dsimp only [T_tail]; rw [proc.tailUncondVar_diffSeq hEx k]
  have hmix_s : @TendstoMixing ℕ Ω ℝ ℝ _ _
      (fun k ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
        Real.sqrt (proc.predCondVar (proc.n + k) ω)) atTop
      (id : ℝ → ℝ) (⨆ k, ℱ' k)
      ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1) := by
    have hmix0 := hmix_raw hη_pos_ae (HasLaw.id (μ := gaussianReal 0 1))
    obtain ⟨hst_div, hZ_aem⟩ := (@tendstoMixing_iff ℕ Ω ℝ ℝ _ _ _ atTop (id : ℝ → ℝ)
      (⨆ k, ℱ' k) ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1)).mp hmix0
    obtain ⟨hmInf, _, hκp, hκm, hdiv_lim⟩ :=
      (@tendstoStablyKernel_iff ℕ Ω ℝ _ _ _ atTop _ (⨆ k, ℱ' k)
        ‹MeasurableSpace Ω› proc.P).mp hst_div
    have hV_cond_aem (k : ℕ) : AEMeasurable (proc.predCondVar (proc.n + k)) proc.P := by
      have hae := proc.tailPredictableQuadVar_diffSeq hEx k
      have hm1 : AEMeasurable (tailPredictableQuadVar X ℱ' proc.P k) proc.P := by
        rw [tailPredictableQuadVar_eq_infiniteRowPredictableQuadVar]
        exact (hmds.infiniteArray.summable_and_integrable_infiniteRowPredictableQuadVar
          k).2.1.aemeasurable
      exact hm1.congr hae
    refine (@tendstoMixing_iff ℕ Ω ℝ ℝ _ _ _ atTop (id : ℝ → ℝ)
      (⨆ k, ℱ' k) ‹MeasurableSpace Ω› Real.measurableSpace proc.P (gaussianReal 0 1)).mpr
      ⟨(@tendstoStablyKernel_iff ℕ Ω ℝ _ _ _ atTop _ (⨆ k, ℱ' k)
        ‹MeasurableSpace Ω› proc.P).mpr
        ⟨hmInf, fun k ↦ (hT_meas k).div (hV_cond_aem k).sqrt, hκp, hκm, fun f hf h ↦ ?_⟩,
        hZ_aem⟩
    refine (hdiv_lim f hf h).congr fun k ↦ ?_
    have hae_k : (fun ω ↦ T_tail k ω / Real.sqrt (tailPredictableQuadVar X ℱ' proc.P k ω))
        =ᵐ[proc.P]
        fun ω ↦ (proc.thetaLimit ω - proc.θ (proc.n + k) ω) /
          Real.sqrt (proc.predCondVar (proc.n + k) ω) :=
      (proc.tailPredictableQuadVar_diffSeq hEx k).mono fun ω hω ↦ by
        dsimp only [T_tail]; rw [hω]
    have hce : proc.P[fun ω' ↦ h (T_tail k ω' /
        Real.sqrt (tailPredictableQuadVar X ℱ' proc.P k ω')) | ⨆ m, ℱ' m] =ᵐ[proc.P]
        proc.P[fun ω' ↦ h ((proc.thetaLimit ω' - proc.θ (proc.n + k) ω') /
          Real.sqrt (proc.predCondVar (proc.n + k) ω')) | ⨆ m, ℱ' m] :=
      condExp_congr_ae (hae_k.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    refine integral_congr_ae (hce.mono fun ω hω ↦ ?_)
    simp only [Pi.div_apply, T_tail] at hω ⊢
    rw [hω]
  exact ⟨h1, hst, hmix_s⟩

end PredictiveCLTMain

end Papers.arxiv_2410_17692
