module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Gelfreich, A. Vieiro, "On exponentially
   accurate approximation of a near the identity map by an autonomous flow", arXiv:2411.03188,
   https://arxiv.org/abs/2411.03188v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2411_03188.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Schwarz

/-!
# Finite-Difference and Interpolating Vector Field Bounds via the Maximum Modulus Principle

This module formalizes the first half of the proof of Theorem 1 (`\label{Thm:alaNeishtadt}`,
`main.tex:144-216`) in V. Gelfreich and A. Vieiro, *"On exponentially accurate approximation of a
near the identity map by an autonomous flow"* (`arXiv:2411.03188`):

1. **Iterate trapping and step bounds (`familyMap_iterate_mem_thickening_and_norm_sub_le`)**:
   for `|\mu| \le \mu_m` and `x_0 \in D_{\delta/3}`, the iterates `x_k = f_\mu^{[k]}(x_0)` remain
   in `D_\delta` and satisfy `\|x_{k+1} - x_k\| \le |\mu| \varepsilon` for `0 \le k \le m - 1`
   (`main.tex:156-158`).
2. **A priori finite-difference bound (`norm_finiteDiff_familyMap_le_two_pow`)**:
   using `\Delta_k(x_0) = \sum_{j=0}^{k-1} (-1)^{k-j-1} \binom{k-1}{j} \Delta_1(x_j)` and
   `\sum_{j=0}^{k-1} \binom{k-1}{j} = 2^{k-1}`, we obtain
   `\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} |\mu| \varepsilon` for `x_0 \in D_{\delta/3}` and
   `|\mu| \le \mu_k` (`main.tex:159-169`).
3. **Holomorphicity in `(\mu, x)` and vanishing order `\Delta_{k,\mu}(x_0) = O(\mu^k)`
   (`differentiableOn_mu_finiteDiff_familyMap`, `exists_norm_finiteDiff_familyMap_le_pow`)**:
   using the Schwarz Lipschitz estimate on shrinking balls around `x_0`, we prove inductively that
   `\|\Delta_{k,\mu}(x)\| \le C_k |\mu|^k` for small `|\mu|` (`main.tex:170-172`).
4. **Maximum modulus principle bound on `\Delta_{k,\mu}`
   (`norm_finiteDiff_familyMap_le_mmp`)**:
   applying the higher-order Schwarz / maximum modulus inequality (`main.tex:173-186`, Footnote 1)
   in `\mu` yields
   `\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} \mu_k \varepsilon (|\mu| / \mu_k)^k` for
   `x_0 \in D_{\delta/3}` and `|\mu| \le \mu_k`.
5. **Interpolating vector field analyticity and norm bounds
   (`differentiableOn_interpolatingVectorField_familyMap`,
   `norm_interpolatingVectorField_familyMap_le_geom`,
   `norm_interpolatingVectorField_familyMap_le_two_mul`,
   `norm_interpolatingVectorField_le_two_mul_eps`,
   `norm_interpolatingVectorField_familyMap_le_delta_div_three`)**:
   summing over `1 \le k \le m` gives analyticity of `X_{m,\mu}` on `D_{\delta/3}` and the bounds
   `\|X_{m,\mu}\|_{D_{\delta/3}} \le \frac{\varepsilon |\mu|}{1 - 2|\mu|/\mu_m}`,
   `\|X_{m,\mu}\|_{D_{\delta/3}} \le 2 \varepsilon |\mu|` for `|\mu| \le \mu_m / 4`,
   `\|X_m\|_{D_{\delta/3}} \le 2 \varepsilon` for `2 \le m \le M_\varepsilon + 1`, and
   `\|X_{m,\mu}\|_{D_{\delta/3}} \le \frac{\delta}{3(m-1)} \le \frac{\delta}{3}`
   (`main.tex:188-216`).

## Main declarations

- `Papers.arxiv_2411_03188.familyMap_iterate_mem_thickening_and_norm_sub_le`: trapping of
  `x_k = f_\mu^{[k]}(x_0)` in `D_\delta` for `x_0 \in D_{\delta/3}` and `|\mu| \le \mu_m`.
- `Papers.arxiv_2411_03188.norm_finiteDiff_familyMap_le_two_pow`: a priori bound
  `\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} |\mu| \varepsilon`.
- `Papers.arxiv_2411_03188.norm_finiteDiff_familyMap_le_mmp`: maximum modulus principle bound
  `\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} \mu_k \varepsilon (|\mu| / \mu_k)^k`.
- `Papers.arxiv_2411_03188.differentiableOn_interpolatingVectorField_familyMap`: complex
  differentiability of `X_{m,\mu}` on `D_{\delta/3}`.
- `Papers.arxiv_2411_03188.norm_interpolatingVectorField_familyMap_le_geom`,
  `Papers.arxiv_2411_03188.norm_interpolatingVectorField_familyMap_le_two_mul`,
  `Papers.arxiv_2411_03188.norm_interpolatingVectorField_le_two_mul_eps`,
  `Papers.arxiv_2411_03188.norm_interpolatingVectorField_familyMap_le_delta_div_three`:
  geometric-series and disk bounds on `X_{m,\mu}` and `X_m`.

## Source correspondence

- `main.tex` (`arXiv:2411.03188`):
  - Lines 150–158: `familyMap_iterate_mem_thickening_and_norm_sub_le`.
  - Lines 159–169: `norm_finiteDiff_familyMap_le_two_pow`.
  - Lines 170–186: `exists_norm_finiteDiff_familyMap_le_pow`,
    `norm_finiteDiff_familyMap_le_mmp`.
  - Lines 188–216: `differentiableOn_interpolatingVectorField_familyMap`,
    `norm_interpolatingVectorField_familyMap_le_geom`,
    `norm_interpolatingVectorField_familyMap_le_two_mul`,
    `norm_interpolatingVectorField_le_two_mul_eps`,
    `norm_interpolatingVectorField_familyMap_le_delta_div_three`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Metric Real Set
open scoped BigOperators Topology

namespace Papers.arxiv_2411_03188

variable {E : Type*} [NormedAddCommGroup E]

/-! ### 1. Thickening Containment and Iterate Trapping in `D_\delta` -/

/-- If `x₀ \in \mathrm{thickening}\ r_1\ D_0` and `\|x - x₀\| \le r_2`,
then `x \in \mathrm{thickening}\ (r_1 + r_2)\ D_0`. -/
theorem mem_thickening_add_of_norm_sub_le {D₀ : Set E} {r₁ r₂ : ℝ} {x₀ x : E}
    (hx₀ : x₀ ∈ thickening r₁ D₀) (hdist : ‖x - x₀‖ ≤ r₂) :
    x ∈ thickening (r₁ + r₂) D₀ := by
  rw [mem_thickening_iff] at hx₀ ⊢
  obtain ⟨y, hy, hyx₀⟩ := hx₀
  refine ⟨y, hy, ?_⟩
  have hxx₀ : dist x x₀ ≤ r₂ := by rwa [dist_eq_norm]
  calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
    _ < r₂ + r₁ := add_lt_add_of_le_of_lt hxx₀ hyx₀
    _ = r₁ + r₂ := add_comm r₂ r₁

variable [NormedSpace ℂ E]

/-- For `x_0 \in D_{\delta/3}` and `|\mu| \le \mu_m`, the iterates `x_k = f_\mu^{[k]}(x_0)`
satisfy `\|x_k - x_0\| \le k |\mu| \varepsilon`, `x_k \in D_\delta`, and
`\|x_{k+1} - x_k\| \le |\mu| \varepsilon` for all `0 \le k \le m - 1` (`main.tex:156-158`). -/
theorem familyMap_iterate_mem_thickening_and_norm_sub_le
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε m)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ∀ k ≤ m - 1,
      ‖(familyMap f μ)^[k] x₀ - x₀‖ ≤ (k : ℝ) * (‖μ‖ * ε) ∧
      (familyMap f μ)^[k] x₀ ∈ thickening δ D₀ ∧
      ‖(familyMap f μ)^[k + 1] x₀ - (familyMap f μ)^[k] x₀‖ ≤ ‖μ‖ * ε := by
  intro k hkm
  have hdist_le :
      ∀ j ≤ k, ‖(familyMap f μ)^[j] x₀ - x₀‖ ≤ (j : ℝ) * (‖μ‖ * ε) ∧
        (familyMap f μ)^[j] x₀ ∈ thickening δ D₀ := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      exact thickening_mono (by linarith) D₀ hx₀
    | succ j ih =>
      intro hjk
      obtain ⟨hj_norm, hj_mem⟩ := ih (by omega)
      have hstep : ‖(familyMap f μ)^[j + 1] x₀ - (familyMap f μ)^[j] x₀‖ ≤ ‖μ‖ * ε := by
        rw [Function.iterate_succ_apply', familyMap_sub_self, norm_smul]
        exact mul_le_mul_of_nonneg_left (hf_bound _ hj_mem) (norm_nonneg μ)
      have htot : ‖(familyMap f μ)^[j + 1] x₀ - x₀‖ ≤ ((j + 1 : ℕ) : ℝ) * (‖μ‖ * ε) := by
        calc ‖(familyMap f μ)^[j + 1] x₀ - x₀‖
            = ‖((familyMap f μ)^[j + 1] x₀ - (familyMap f μ)^[j] x₀) +
                ((familyMap f μ)^[j] x₀ - x₀)‖ := by abel_nf
          _ ≤ ‖(familyMap f μ)^[j + 1] x₀ - (familyMap f μ)^[j] x₀‖ +
                ‖(familyMap f μ)^[j] x₀ - x₀‖ := norm_add_le _ _
          _ ≤ ‖μ‖ * ε + (j : ℝ) * (‖μ‖ * ε) := add_le_add hstep hj_norm
          _ = ((j + 1 : ℕ) : ℝ) * (‖μ‖ * ε) := by push_cast; ring
      refine ⟨htot, ?_⟩
      have hm2 : 2 ≤ m := by omega
      have hrad : ((j + 1 : ℕ) : ℝ) * (‖μ‖ * ε) ≤ 2 * δ / 3 := by
        have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
          have hnat : j + 1 ≤ m - 1 := by omega
          have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast
          exact hcast
        have hμ_le : ‖μ‖ * ε ≤ 2 * δ / (3 * ((m : ℝ) - 1)) := by
          rw [muRadius_of_two_le δ ε hm2] at hμ
          have hm1_pos : 0 < (m : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
            linarith
          calc ‖μ‖ * ε ≤ (2 * δ / (3 * ε * ((m : ℝ) - 1))) * ε :=
                mul_le_mul_of_nonneg_right hμ hε.le
            _ = 2 * δ / (3 * ((m : ℝ) - 1)) := by
                field_simp [hε.ne', hm1_pos.ne']
        have hm1_pos : 0 < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        calc ((j + 1 : ℕ) : ℝ) * (‖μ‖ * ε)
            ≤ ((m : ℝ) - 1) * (2 * δ / (3 * ((m : ℝ) - 1))) :=
              mul_le_mul hj1_le hμ_le (by positivity) hm1_pos.le
          _ = 2 * δ / 3 := by field_simp [hm1_pos.ne']
      have hmem' := mem_thickening_add_of_norm_sub_le hx₀ (htot.trans hrad)
      have hsum : δ / 3 + 2 * δ / 3 = δ := by ring
      rwa [hsum] at hmem'
  obtain ⟨hk_norm, hk_mem⟩ := hdist_le k le_rfl
  refine ⟨hk_norm, hk_mem, ?_⟩
  rw [Function.iterate_succ_apply', familyMap_sub_self, norm_smul]
  exact mul_le_mul_of_nonneg_left (hf_bound _ hk_mem) (norm_nonneg μ)

/-! ### 2. A Priori Finite-Difference Bound
`\|\Delta_{k,\mu}\|_{D_{\delta/3}} \le 2^{k-1}|\mu|\varepsilon` -/

/-- A priori bound `\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} |\mu| \varepsilon` for `k \ge 1`,
`|\mu| \le \mu_k`, and `x_0 \in D_{\delta/3}` (`main.tex:166-168`). -/
theorem norm_finiteDiff_familyMap_le_two_pow
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε k)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖finiteDiff (familyMap f μ) k x₀‖ ≤ (2 : ℝ) ^ (k - 1) * ‖μ‖ * ε := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, finiteDiff_succ_eq_sum_finiteDiff_one_complex]
  have hiter := familyMap_iterate_mem_thickening_and_norm_sub_le hδ hε hf_bound hμ hx₀
  calc ‖∑ j ∈ range (n + 1),
          (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) •
            finiteDiff (familyMap f μ) 1 ((familyMap f μ)^[j] x₀))‖
      ≤ ∑ j ∈ range (n + 1),
          ‖(((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) •
            finiteDiff (familyMap f μ) 1 ((familyMap f μ)^[j] x₀))‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * (‖μ‖ * ε) := by
        refine sum_le_sum fun j hj ↦ ?_
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
        rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        have hmem : (familyMap f μ)^[j] x₀ ∈ thickening δ D₀ :=
          (hiter j (by omega)).2.1
        have h1 : ‖finiteDiff (familyMap f μ) 1 ((familyMap f μ)^[j] x₀)‖ ≤ ‖μ‖ * ε := by
          rw [finiteDiff_one_familyMap, norm_smul]
          exact mul_le_mul_of_nonneg_left (hf_bound _ hmem) (norm_nonneg μ)
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = (∑ j ∈ range (n + 1), (n.choose j : ℝ)) * (‖μ‖ * ε) := by rw [← sum_mul]
    _ = (2 : ℝ) ^ n * ‖μ‖ * ε := by
        have hchoose : (∑ j ∈ range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hchoose, mul_assoc]

/-! ### 3. Holomorphicity in `(\mu, x)` and Vanishing Order `\Delta_{k,\mu}(x_0) = O(\mu^k)` -/

/-- If `f` is complex differentiable on `U`, then `x \mapsto f_\mu(x)` is complex differentiable
on `U`. -/
theorem differentiableOn_familyMap {U : Set E} {f : E → E}
    (hf : DifferentiableOn ℂ f U) (μ : ℂ) :
    DifferentiableOn ℂ (familyMap f μ) U := by
  have hfun : familyMap f μ = fun x ↦ (1 - μ) • x + μ • f x := by
    ext x
    exact familyMap_apply f μ x
  rw [hfun]
  exact (differentiableOn_id.const_smul (1 - μ)).add (hf.const_smul μ)

/-- If `f` is complex differentiable on `U`, then `(\mu, x) \mapsto f_\mu(x)` is complex
differentiable on `\mathbb{C} \times U`. -/
theorem differentiableOn_uncurry_familyMap {U : Set E} {f : E → E}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun p : ℂ × E ↦ familyMap f p.1 p.2) (univ ×ˢ U) := by
  have hfun : (fun p : ℂ × E ↦ familyMap f p.1 p.2) =
      fun p : ℂ × E ↦ (1 - p.1) • p.2 + p.1 • f p.2 := by
    ext p
    exact familyMap_apply f p.1 p.2
  rw [hfun]
  have h1 : DifferentiableOn ℂ (fun p : ℂ × E ↦ (1 - p.1) • p.2) (univ ×ˢ U) :=
    ((differentiableOn_const (1 : ℂ)).sub differentiableOn_fst).smul differentiableOn_snd
  have h2 : DifferentiableOn ℂ (fun p : ℂ × E ↦ p.1 • f p.2) (univ ×ˢ U) :=
    differentiableOn_fst.smul (hf.comp differentiableOn_snd (fun _ hp ↦ hp.2))
  exact h1.add h2

/-- For each `x_0 \in D_{\delta/3}` and `k \ge 1`, the map
`\mu \mapsto (f_\mu)^[j](x_0)` (`0 \le j \le k - 1`) and `\mu \mapsto (f_\mu)^[j+1](x_0)` are
complex differentiable on the open disk `\mathrm{ball}\ 0\ \mu_k`. -/
theorem differentiableOn_familyMap_iterate {D₀ : Set E} {f : E → E} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k : ℕ} {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ∀ j ≤ k - 1,
      DifferentiableOn ℂ (fun μ : ℂ ↦ (familyMap f μ)^[j] x₀) (ball 0 (muRadius δ ε k)) ∧
      DifferentiableOn ℂ (fun μ : ℂ ↦ (familyMap f μ)^[j + 1] x₀) (ball 0 (muRadius δ ε k)) := by
  have hstep :
      ∀ j ≤ k - 1,
        DifferentiableOn ℂ (fun μ : ℂ ↦ (familyMap f μ)^[j] x₀) (ball 0 (muRadius δ ε k)) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact differentiableOn_const x₀
    | succ j ih =>
      intro hjk
      have hj_diff := ih (by omega)
      have hj_maps : MapsTo (fun μ : ℂ ↦ (familyMap f μ)^[j] x₀)
          (ball 0 (muRadius δ ε k)) (thickening δ D₀) := fun μ hμ ↦ by
        have hμ_le : ‖μ‖ ≤ muRadius δ ε k := (mem_ball_zero_iff.mp hμ).le
        exact (familyMap_iterate_mem_thickening_and_norm_sub_le hδ hε hf_bound hμ_le hx₀ j
          (by omega)).2.1
      have hcomp : DifferentiableOn ℂ (fun μ : ℂ ↦ f ((familyMap f μ)^[j] x₀))
          (ball 0 (muRadius δ ε k)) :=
        hf.comp hj_diff hj_maps
      have hfam :
          (fun μ : ℂ ↦ (familyMap f μ)^[j + 1] x₀) =
            fun μ : ℂ ↦ ((1 : ℂ) - μ) • ((familyMap f μ)^[j] x₀) +
              μ • f ((familyMap f μ)^[j] x₀) := by
        ext μ
        rw [Function.iterate_succ_apply', familyMap_apply]
      rw [hfam]
      exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).smul hj_diff).add
        (differentiableOn_id.smul hcomp)
  intro j hjk
  have hj_diff := hstep j hjk
  have hj_maps : MapsTo (fun μ : ℂ ↦ (familyMap f μ)^[j] x₀)
      (ball 0 (muRadius δ ε k)) (thickening δ D₀) := fun μ hμ ↦ by
    have hμ_le : ‖μ‖ ≤ muRadius δ ε k := (mem_ball_zero_iff.mp hμ).le
    exact (familyMap_iterate_mem_thickening_and_norm_sub_le hδ hε hf_bound hμ_le hx₀ j hjk).2.1
  have hcomp : DifferentiableOn ℂ (fun μ : ℂ ↦ f ((familyMap f μ)^[j] x₀))
      (ball 0 (muRadius δ ε k)) :=
    hf.comp hj_diff hj_maps
  have hfam :
      (fun μ : ℂ ↦ (familyMap f μ)^[j + 1] x₀) =
        fun μ : ℂ ↦ ((1 : ℂ) - μ) • ((familyMap f μ)^[j] x₀) +
          μ • f ((familyMap f μ)^[j] x₀) := by
    ext μ
    rw [Function.iterate_succ_apply', familyMap_apply]
  refine ⟨hj_diff, ?_⟩
  rw [hfam]
  exact (((differentiableOn_const (1 : ℂ)).sub differentiableOn_id).smul hj_diff).add
    (differentiableOn_id.smul hcomp)

private theorem differentiableOn_sum_finset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {F : ι → V → E} {U : Set V}
    (hF : ∀ i ∈ s, DifferentiableOn ℂ (F i) U) :
    DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, F i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [differentiableOn_const]
  | @insert a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ insert a s, F i z) =
        fun z ↦ F a z + ∑ i ∈ s, F i z := by
      ext z
      exact sum_insert ha
    rw [hfun]
    exact (hF a (mem_insert_self a s)).add (ih fun i hi ↦ hF i (mem_insert_of_mem hi))

/-- For fixed `x_0 \in D_{\delta/3}` and `k \ge 1`, the map
`\mu \mapsto \Delta_{k,\mu}(x_0)` is complex differentiable on the open disk
`|\mu| < \mu_k` (`main.tex:173-180`). -/
theorem differentiableOn_mu_finiteDiff_familyMap {D₀ : Set E} {f : E → E} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    DifferentiableOn ℂ (fun μ : ℂ ↦ finiteDiff (familyMap f μ) k x₀)
      (ball 0 (muRadius δ ε k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hiter := differentiableOn_familyMap_iterate (k := n + 1) hδ hε hf hf_bound hx₀
  have hfun :
      (fun μ : ℂ ↦ finiteDiff (familyMap f μ) (n + 1) x₀) =
        fun μ : ℂ ↦ ∑ j ∈ range (n + 1),
          (((-1 : ℂ) ^ (n - j) * (n.choose j : ℂ)) •
            ((familyMap f μ)^[j + 1] x₀ - (familyMap f μ)^[j] x₀)) := by
    ext μ
    rw [finiteDiff_succ_eq_sum_finiteDiff_one_complex]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [finiteDiff_one, Function.iterate_succ_apply']
  rw [hfun]
  refine differentiableOn_sum_finset (range (n + 1)) fun j hj ↦ ?_
  have hjn : j ≤ (n + 1) - 1 := by
    have : j < n + 1 := mem_range.mp hj
    omega
  obtain ⟨hj0, hj1⟩ := hiter j hjn
  exact (hj1.sub hj0).const_smul _

/-- Schwarz Lipschitz estimate on a sub-ball: if `g : E → E` is complex differentiable on
`ball x₀ (2 * r)` (`r > 0`) and satisfies `‖g y‖ ≤ M` on `ball x₀ (2 * r)`, then for every
`x ∈ ball x₀ r` and `y ∈ ball x r`, `‖g y - g x‖ ≤ (2 * M / r) * ‖y - x‖`. -/
theorem norm_sub_le_of_differentiableOn_ball {g : E → E} {x₀ : E} {r M : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball x₀ (2 * r)))
    (hM : ∀ y ∈ ball x₀ (2 * r), ‖g y‖ ≤ M)
    {x y : E} (hx : x ∈ ball x₀ r) (hy : y ∈ ball x r) :
    ‖g y - g x‖ ≤ (2 * M / r) * ‖y - x‖ := by
  have hsub : ball x r ⊆ ball x₀ (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hx hz ⊢
    calc dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
      _ < r + r := add_lt_add hz hx
      _ = 2 * r := by ring
  have hmaps : MapsTo g (ball x r) (closedBall (g x) (2 * M)) := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖g z - g x‖ ≤ ‖g z‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM z (hsub hz)) (hM x (hsub (mem_ball_self hr)))
      _ = 2 * M := by ring
  have hsch := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hg.mono hsub) hmaps hy
  simpa only [dist_eq_norm] using hsch

/-- For any open ball `ball x₀ R ⊆ D_\delta` (`R > 0`) and any `k \ge 1`, on the concentric ball
`ball x₀ (R / 2^k)`, there exist `η > 0` and `C \ge 0` such that for all `|\mu| < \eta` and all
`x \in ball x₀ (R / 2^k)`:
1. `y \mapsto \Delta_{k,\mu}(y)` is complex differentiable on `ball x₀ (R / 2^k)`, and
2. `\|\Delta_{k,\mu}(x)\| \le C |\mu|^k` (`main.tex:170-172`). -/
theorem exists_norm_finiteDiff_familyMap_le_pow
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hball : ball x₀ R ⊆ thickening δ D₀) (k : ℕ) (hk : 1 ≤ k) :
    ∃ η > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, ‖μ‖ < η →
      DifferentiableOn ℂ (finiteDiff (familyMap f μ) k) (ball x₀ (R / (2 : ℝ) ^ k)) ∧
      ∀ x ∈ ball x₀ (R / (2 : ℝ) ^ k), ‖finiteDiff (familyMap f μ) k x‖ ≤ C * ‖μ‖ ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero =>
    refine ⟨1, zero_lt_one, ε, hε.le, fun μ _ ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
    · have hsub : ball x₀ (R / (2 : ℝ) ^ 1) ⊆ thickening δ D₀ :=
        (ball_subset_ball (by linarith)).trans hball
      have hfun : finiteDiff (familyMap f μ) 1 = fun x ↦ μ • (f x - x) := by
        ext x
        exact finiteDiff_one_familyMap f μ x
      rw [hfun]
      exact ((hf.mono hsub).sub differentiableOn_id).const_smul μ
    · have hsub : ball x₀ (R / (2 : ℝ) ^ 1) ⊆ thickening δ D₀ :=
        (ball_subset_ball (by linarith)).trans hball
      rw [finiteDiff_one_familyMap, norm_smul, pow_one, mul_comm ε ‖μ‖]
      exact mul_le_mul_of_nonneg_left (hf_bound x (hsub hx)) (norm_nonneg μ)
  | succ n ih =>
    obtain ⟨η, hη, C, hC, hih⟩ := ih (by omega)
    let r : ℝ := R / (2 : ℝ) ^ (n + 2)
    have hr : 0 < r := div_pos hR (by positivity)
    have h2r : 2 * r = R / (2 : ℝ) ^ (n + 1) := by
      dsimp [r]
      rw [pow_succ']
      ring
    let η' : ℝ := min η (r / ε)
    have hη' : 0 < η' := lt_min hη (div_pos hr hε)
    let C' : ℝ := (2 * C / r) * ε
    have hC' : 0 ≤ C' := by positivity
    refine ⟨η', hη', C', hC', fun μ hμ ↦ ?_⟩
    have hμ_η : ‖μ‖ < η := lt_of_lt_of_le hμ (min_le_left _ _)
    have hμ_r : ‖μ‖ < r / ε := lt_of_lt_of_le hμ (min_le_right _ _)
    have hμ_ε_lt : ‖μ‖ * ε < r := (lt_div_iff₀ hε).mp hμ_r
    obtain ⟨hdiff_n, hbound_n⟩ := hih μ hμ_η
    rw [← h2r] at hdiff_n hbound_n
    have hball_2r_sub : ball x₀ (2 * r) ⊆ thickening δ D₀ := by
      rw [h2r]
      have hle : R / (2 : ℝ) ^ (n + 1) ≤ R :=
        div_le_self hR.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      exact (ball_subset_ball hle).trans hball
    have hmaps_fam : MapsTo (familyMap f μ) (ball x₀ r) (ball x₀ (2 * r)) := fun x hx ↦ by
      rw [mem_ball] at hx ⊢
      have hx_D : x ∈ thickening δ D₀ :=
        hball_2r_sub (ball_subset_ball (by linarith) hx)
      have hstep : ‖familyMap f μ x - x‖ ≤ ‖μ‖ * ε := by
        rw [familyMap_sub_self, norm_smul]
        exact mul_le_mul_of_nonneg_left (hf_bound x hx_D) (norm_nonneg μ)
      have hdist_lt : dist (familyMap f μ x) x < r := by
        rw [dist_eq_norm]
        exact hstep.trans_lt hμ_ε_lt
      calc dist (familyMap f μ x) x₀
          ≤ dist (familyMap f μ x) x + dist x x₀ := dist_triangle _ _ _
        _ < r + r := add_lt_add hdist_lt hx
        _ = 2 * r := by ring
    have hfam_diff : DifferentiableOn ℂ (familyMap f μ) (ball x₀ r) :=
      differentiableOn_familyMap
        (hf.mono ((ball_subset_ball (by linarith)).trans hball_2r_sub)) μ
    have hr_eq : R / (2 : ℝ) ^ (n + 1 + 1) = r := rfl
    rw [hr_eq]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have hfun :
          finiteDiff (familyMap f μ) (n + 1 + 1) =
            fun x ↦ finiteDiff (familyMap f μ) (n + 1) (familyMap f μ x) -
              finiteDiff (familyMap f μ) (n + 1) x := by
        ext x
        exact finiteDiff_succ (familyMap f μ) (n + 1) x
      rw [hfun]
      exact (hdiff_n.comp hfam_diff hmaps_fam).sub (hdiff_n.mono (ball_subset_ball (by linarith)))
    · rw [finiteDiff_succ]
      have hx_D : x ∈ thickening δ D₀ :=
        hball_2r_sub (ball_subset_ball (by linarith) hx)
      have hstep : ‖familyMap f μ x - x‖ ≤ ‖μ‖ * ε := by
        rw [familyMap_sub_self, norm_smul]
        exact mul_le_mul_of_nonneg_left (hf_bound x hx_D) (norm_nonneg μ)
      have hfy_ball : familyMap f μ x ∈ ball x r := by
        rw [mem_ball, dist_eq_norm]
        exact hstep.trans_lt hμ_ε_lt
      have hlip := norm_sub_le_of_differentiableOn_ball hr hdiff_n hbound_n hx hfy_ball
      calc ‖finiteDiff (familyMap f μ) (n + 1) (familyMap f μ x) -
              finiteDiff (familyMap f μ) (n + 1) x‖
          ≤ (2 * (C * ‖μ‖ ^ (n + 1)) / r) * ‖familyMap f μ x - x‖ := hlip
        _ ≤ (2 * (C * ‖μ‖ ^ (n + 1)) / r) * (‖μ‖ * ε) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = C' * ‖μ‖ ^ (n + 1 + 1) := by
            dsimp [C']
            rw [pow_succ (‖μ‖) (n + 1)]
            ring

/-- For fixed `x_0 \in D_{\delta/3}` and `k \ge 1`,
`(\mu \mapsto \Delta_{k,\mu}(x_0)) = o(\|\mu\|^{k-1})` as `\mu \to 0` (`main.tex:172`). -/
theorem isLittleO_finiteDiff_familyMap_zero
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    (fun μ : ℂ ↦ finiteDiff (familyMap f μ) k x₀ - finiteDiff (familyMap f 0) k x₀) =o[𝓝 (0 : ℂ)]
      (fun μ : ℂ ↦ ‖μ - 0‖ ^ (k - 1)) := by
  have hx₀_D : x₀ ∈ thickening δ D₀ :=
    thickening_mono (by linarith : δ / 3 ≤ δ) D₀ hx₀
  obtain ⟨R, hR, hball⟩ := isOpen_iff.mp isOpen_thickening x₀ hx₀_D
  obtain ⟨η, hη, C, _, hpow⟩ := exists_norm_finiteDiff_familyMap_le_pow hε hf hf_bound hR hball k hk
  have h0 : finiteDiff (familyMap f 0) k x₀ = 0 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [familyMap_zero, finiteDiff_id]
  have hx₀_mem : x₀ ∈ ball x₀ (R / (2 : ℝ) ^ k) :=
    mem_ball_self (div_pos hR (by positivity))
  have hBigO : (fun μ : ℂ ↦ finiteDiff (familyMap f μ) k x₀ - finiteDiff (familyMap f 0) k x₀)
      =O[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ ‖μ‖ ^ k) := by
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hη] with μ hμ
    rw [h0, sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg μ) k)]
    exact (hpow μ (mem_ball_zero_iff.mp hμ)).2 x₀ hx₀_mem
  have hLittleO_pow : (fun μ : ℂ ↦ ‖μ‖ ^ k) =o[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ ‖μ - 0‖ ^ (k - 1)) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hfun : (fun μ : ℂ ↦ ‖μ‖ ^ k) = fun μ : ℂ ↦ ‖μ - 0‖ ^ (k - 1) * ‖μ‖ := by
      ext μ
      rw [sub_zero, ← pow_succ, ← hk_eq]
    rw [hfun]
    have h1 : (fun μ : ℂ ↦ ‖μ - 0‖ ^ (k - 1)) =O[𝓝 (0 : ℂ)] (fun μ : ℂ ↦ ‖μ - 0‖ ^ (k - 1)) :=
      Asymptotics.isBigO_refl _ _
    have h2 : (fun μ : ℂ ↦ ‖μ‖) =o[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (1 : ℝ)) := by
      rw [Asymptotics.isLittleO_one_iff]
      exact continuous_norm.tendsto' 0 0 norm_zero
    simpa only [mul_one] using h1.mul_isLittleO h2
  exact hBigO.trans_isLittleO hLittleO_pow

/-! ### 4. Maximum Modulus Principle Bound on `\Delta_{k,\mu}` -/

/-- **Maximum modulus principle bound on `\Delta_{k,\mu}` (`main.tex:181-186`)**:
for `k \ge 1`, `|\mu| \le \mu_k`, and `x_0 \in D_{\delta/3}`,
`\|\Delta_{k,\mu}(x_0)\| \le 2^{k-1} \mu_k \varepsilon (|\mu| / \mu_k)^k`. -/
theorem norm_finiteDiff_familyMap_le_mmp
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k : ℕ} (hk : 1 ≤ k) {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε k)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖finiteDiff (familyMap f μ) k x₀‖ ≤
      (2 : ℝ) ^ (k - 1) * muRadius δ ε k * ε * (‖μ‖ / muRadius δ ε k) ^ k := by
  have hμk_pos : 0 < muRadius δ ε k := muRadius_pos hδ hε k
  rcases lt_or_eq_of_le hμ with hμ_lt | hμ_eq
  · let g : ℂ → E := fun z ↦ finiteDiff (familyMap f z) k x₀
    have hg0 : g 0 = 0 := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
      dsimp [g]
      rw [familyMap_zero, finiteDiff_id]
    have hg_diff : DifferentiableOn ℂ g (ball 0 (muRadius δ ε k)) :=
      differentiableOn_mu_finiteDiff_familyMap hδ hε hf hf_bound hk hx₀
    have hg_maps : MapsTo g (ball 0 (muRadius δ ε k))
        (closedBall (g 0) ((2 : ℝ) ^ (k - 1) * muRadius δ ε k * ε)) := fun z hz ↦ by
      rw [hg0, mem_closedBall_zero_iff]
      have hz_le : ‖z‖ ≤ muRadius δ ε k := (mem_ball_zero_iff.mp hz).le
      calc ‖g z‖ ≤ (2 : ℝ) ^ (k - 1) * ‖z‖ * ε :=
            norm_finiteDiff_familyMap_le_two_pow hδ hε hf_bound hk hz_le hx₀
        _ ≤ (2 : ℝ) ^ (k - 1) * muRadius δ ε k * ε := by gcongr
    have hg_o := isLittleO_finiteDiff_familyMap_zero hδ hε hf hf_bound hk hx₀
    have hsch := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO
      hg_diff hg_maps hg_o (mem_ball_zero_iff.mpr hμ_lt)
    have hk_eq : (k - 1) + 1 = k := by omega
    rw [dist_eq_norm, dist_zero_right, hg0, sub_zero, hk_eq] at hsch
    exact hsch
  · rw [hμ_eq, div_self hμk_pos.ne', one_pow, mul_one, ← hμ_eq]
    exact norm_finiteDiff_familyMap_le_two_pow hδ hε hf_bound hk hμ hx₀

/-! ### 5. Analyticity and Norm Bounds for the Interpolating Vector Field `X_{m,\mu}` and `X_m` -/

/-- For each `m \ge 1` and `|\mu| \le \mu_m`, the interpolating vector field `X_{m,\mu}` is
complex differentiable (analytic) on `D_{\delta/3}` (`main.tex:189`). -/
theorem differentiableOn_interpolatingVectorField_familyMap
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε m) :
    DifferentiableOn ℂ (interpolatingVectorField (familyMap f μ) m) (thickening (δ / 3) D₀) := by
  have hiter_diff :
      ∀ k ≤ m,
        DifferentiableOn ℂ ((familyMap f μ)^[k]) (thickening (δ / 3) D₀) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact differentiableOn_id
    | succ k ih =>
      intro hkm
      have hk_diff := ih (by omega)
      have hk_maps : MapsTo ((familyMap f μ)^[k]) (thickening (δ / 3) D₀) (thickening δ D₀) :=
        fun x hx ↦ (familyMap_iterate_mem_thickening_and_norm_sub_le hδ hε hf_bound hμ hx k
          (by omega)).2.1
      have hfam_diff : DifferentiableOn ℂ (familyMap f μ) (thickening δ D₀) :=
        differentiableOn_familyMap hf μ
      rw [Function.iterate_succ']
      exact hfam_diff.comp hk_diff hk_maps
  have hdiff_k :
      ∀ k ∈ Finset.Icc 1 m,
        DifferentiableOn ℂ (finiteDiff (familyMap f μ) k) (thickening (δ / 3) D₀) := by
    intro k hk
    obtain ⟨_, hkm⟩ := Finset.mem_Icc.mp hk
    have hfun :
        finiteDiff (familyMap f μ) k =
          fun x ↦ ∑ i ∈ range (k + 1),
            (((-1 : ℂ) ^ (k - i) * (k.choose i : ℂ)) • ((familyMap f μ)^[i] x)) := by
      ext x
      exact finiteDiff_eq_sum_iterate_complex (familyMap f μ) k x
    rw [hfun]
    refine differentiableOn_sum_finset (range (k + 1)) fun i hi ↦ ?_
    have hik : i ≤ m := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hkm
    exact (hiter_diff i hik).const_smul _
  have hX :
      interpolatingVectorField (familyMap f μ) m =
        fun x ↦ ∑ k ∈ Finset.Icc 1 m,
          (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff (familyMap f μ) k x) := by
    ext x
    exact interpolatingVectorField_def (familyMap f μ) m x
  rw [hX]
  exact differentiableOn_sum_finset (Finset.Icc 1 m) fun k hk ↦ (hdiff_k k hk).const_smul _

/-- For `1 \le k \le m`, `|\mu| \le \mu_m`, and `x_0 \in D_{\delta/3}`, monotonicity
`\mu_m \le \mu_k` implies
`\|\Delta_{k,\mu}(x_0)\| \le \frac{\varepsilon \mu_m}{2} (2 |\mu| / \mu_m)^k`
(`main.tex:194-196`). -/
theorem norm_finiteDiff_familyMap_le_muRadius_m
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε m)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖finiteDiff (familyMap f μ) k x₀‖ ≤
      (ε * muRadius δ ε m / 2) * (2 * ‖μ‖ / muRadius δ ε m) ^ k := by
  have hμm_pos : 0 < muRadius δ ε m := muRadius_pos hδ hε m
  have hμk_pos : 0 < muRadius δ ε k := muRadius_pos hδ hε k
  have hanti : muRadius δ ε m ≤ muRadius δ ε k := muRadius_anti hδ.le hε hk hkm
  have hμ_le_k : ‖μ‖ ≤ muRadius δ ε k := hμ.trans hanti
  have hmmp := norm_finiteDiff_familyMap_le_mmp hδ hε hf hf_bound hk hμ_le_k hx₀
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at hmmp
  have hpow_le :
      muRadius δ ε (n + 1) * (‖μ‖ / muRadius δ ε (n + 1)) ^ (n + 1) ≤
        muRadius δ ε m * (‖μ‖ / muRadius δ ε m) ^ (n + 1) := by
    have h1 :
        muRadius δ ε (n + 1) * (‖μ‖ / muRadius δ ε (n + 1)) ^ (n + 1) =
          ‖μ‖ ^ (n + 1) * (1 / muRadius δ ε (n + 1)) ^ n := by
      rw [div_pow, one_div, inv_pow, pow_succ' (muRadius δ ε (n + 1))]
      field_simp [hμk_pos.ne']
    have h2 :
        muRadius δ ε m * (‖μ‖ / muRadius δ ε m) ^ (n + 1) =
          ‖μ‖ ^ (n + 1) * (1 / muRadius δ ε m) ^ n := by
      rw [div_pow, one_div, inv_pow, pow_succ' (muRadius δ ε m)]
      field_simp [hμm_pos.ne']
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine pow_le_pow_left₀ (by positivity) ?_ n
    exact one_div_le_one_div_of_le hμm_pos hanti
  calc ‖finiteDiff (familyMap f μ) (n + 1) x₀‖
      ≤ (2 : ℝ) ^ n * muRadius δ ε (n + 1) * ε *
          (‖μ‖ / muRadius δ ε (n + 1)) ^ (n + 1) := hmmp
    _ = (2 : ℝ) ^ n * ε *
          (muRadius δ ε (n + 1) * (‖μ‖ / muRadius δ ε (n + 1)) ^ (n + 1)) := by ring
    _ ≤ (2 : ℝ) ^ n * ε *
          (muRadius δ ε m * (‖μ‖ / muRadius δ ε m) ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = (ε * muRadius δ ε m / 2) * (2 * ‖μ‖ / muRadius δ ε m) ^ (n + 1) := by
        have h2div : 2 * ‖μ‖ / muRadius δ ε m = 2 * (‖μ‖ / muRadius δ ε m) := by ring
        rw [h2div, mul_pow, pow_succ' (2 : ℝ)]
        ring

private theorem sum_Icc_one_pow_mul_one_sub_le {q : ℝ} (hq : 0 ≤ q) (m : ℕ) :
    (1 - q) * (∑ k ∈ Finset.Icc 1 m, q ^ k) ≤ q := by
  have hsum_shift :
      ∑ k ∈ Finset.Icc 1 m, q ^ k = q * ∑ j ∈ range m, q ^ j := by
    induction m with
    | zero => simp
    | succ r ihr =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        rw [Finset.ext_iff]
        intro k
        rw [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot : r + 1 ∉ Finset.Icc 1 r := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, sum_insert hnot, ihr, sum_range_succ, pow_succ']
      ring
  have htele : ∀ N : ℕ, (1 - q) * (∑ j ∈ range N, q ^ j) = 1 - q ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ r ihr =>
      rw [sum_range_succ, mul_add, ihr, pow_succ]
      ring
  have hqm : 0 ≤ q ^ m := pow_nonneg hq m
  calc (1 - q) * (∑ k ∈ Finset.Icc 1 m, q ^ k)
      = q * ((1 - q) * ∑ j ∈ range m, q ^ j) := by rw [hsum_shift]; ring
    _ = q * (1 - q ^ m) := by rw [htele m]
    _ ≤ q * 1 := mul_le_mul_of_nonneg_left (by linarith) hq
    _ = q := mul_one q

/-- Geometric series upper bound on `X_{m,\mu}` (`main.tex:192-199`):
for `m \ge 1`, `2 |\mu| < \mu_m`, and `x_0 \in D_{\delta/3}`,
`\|X_{m,\mu}(x_0)\| \le \frac{\varepsilon |\mu|}{1 - 2|\mu| / \mu_m}`. -/
theorem norm_interpolatingVectorField_familyMap_le_geom
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} {μ : ℂ} (hμ : 2 * ‖μ‖ < muRadius δ ε m)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖interpolatingVectorField (familyMap f μ) m x₀‖ ≤
      (ε * ‖μ‖) / (1 - 2 * ‖μ‖ / muRadius δ ε m) := by
  have hμm_pos : 0 < muRadius δ ε m := muRadius_pos hδ hε m
  have hμ_le : ‖μ‖ ≤ muRadius δ ε m := by linarith [norm_nonneg μ]
  let q : ℝ := 2 * ‖μ‖ / muRadius δ ε m
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := (div_lt_one hμm_pos).mpr hμ
  have h1_sub_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
  rw [interpolatingVectorField_def]
  calc ‖∑ k ∈ Finset.Icc 1 m, (((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff (familyMap f μ) k x₀)‖
      ≤ ∑ k ∈ Finset.Icc 1 m,
          ‖(((-1 : ℂ) ^ (k - 1) / (k : ℂ)) • finiteDiff (familyMap f μ) k x₀)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 m, (ε * muRadius δ ε m / 2) * q ^ k := by
        refine sum_le_sum fun k hk ↦ ?_
        obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
        rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
        have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have hinv_le : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk_ge_one (by positivity)
        calc (1 / (k : ℝ)) * ‖finiteDiff (familyMap f μ) k x₀‖
            ≤ 1 * ‖finiteDiff (familyMap f μ) k x₀‖ :=
              mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
          _ = ‖finiteDiff (familyMap f μ) k x₀‖ := one_mul _
          _ ≤ (ε * muRadius δ ε m / 2) * q ^ k :=
              norm_finiteDiff_familyMap_le_muRadius_m hδ hε hf hf_bound hk1 hkm hμ_le hx₀
    _ = (ε * muRadius δ ε m / 2) * ∑ k ∈ Finset.Icc 1 m, q ^ k := by rw [← mul_sum]
    _ ≤ (ε * muRadius δ ε m / 2) * (q / (1 - q)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (le_div_iff₀' h1_sub_pos).mpr (sum_Icc_one_pow_mul_one_sub_le hq_nonneg m)
    _ = (ε * ‖μ‖) / (1 - 2 * ‖μ‖ / muRadius δ ε m) := by
        dsimp [q]
        field_simp [hμm_pos.ne', h1_sub_pos.ne']

/-- For `|\mu| \le \mu_m / 4` and `x_0 \in D_{\delta/3}`,
`\|X_{m,\mu}(x_0)\| \le 2 \varepsilon |\mu|` (`main.tex:200-205`). -/
theorem norm_interpolatingVectorField_familyMap_le_two_mul
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε m / 4)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖interpolatingVectorField (familyMap f μ) m x₀‖ ≤ 2 * ε * ‖μ‖ := by
  have hμm_pos : 0 < muRadius δ ε m := muRadius_pos hδ hε m
  have h2μ_lt : 2 * ‖μ‖ < muRadius δ ε m := by linarith
  have hgeom := norm_interpolatingVectorField_familyMap_le_geom hδ hε hf hf_bound h2μ_lt hx₀
  have hden : 1 / 2 ≤ 1 - 2 * ‖μ‖ / muRadius δ ε m := by
    have : 2 * ‖μ‖ / muRadius δ ε m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hμm_pos two_pos]
      linarith
    linarith
  calc ‖interpolatingVectorField (familyMap f μ) m x₀‖
      ≤ (ε * ‖μ‖) / (1 - 2 * ‖μ‖ / muRadius δ ε m) := hgeom
    _ ≤ (ε * ‖μ‖) / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 * ε * ‖μ‖ := by ring

/-- For `2 \le m \le M_\varepsilon + 1` and `x_0 \in D_{\delta/3}`, setting `\mu = 1` gives
`\|X_m(x_0)\| \le 2 \varepsilon` (`main.tex:129, 206-211`). -/
theorem norm_interpolatingVectorField_le_two_mul_eps
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) (hmM : (m : ℝ) ≤ optimalOrderBound δ ε + 1)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖interpolatingVectorField f m x₀‖ ≤ 2 * ε := by
  have h4 : 4 ≤ muRadius δ ε m := (exp_one_le_muRadius_div_four hδ hε hm2 hmM).2
  have h1 : ‖(1 : ℂ)‖ ≤ muRadius δ ε m / 4 := by
    rw [norm_one]
    linarith
  have hbound := norm_interpolatingVectorField_familyMap_le_two_mul hδ hε hf hf_bound h1 hx₀
  simpa [familyMap_one] using hbound

/-- For `m \ge 2`, `|\mu| \le \mu_m / 4`, and `x_0 \in D_{\delta/3}`,
`\|X_{m,\mu}(x_0)\| \le \frac{\varepsilon \mu_m}{2} = \frac{\delta}{3(m-1)} \le \frac{\delta}{3}`
(`main.tex:212-216`). -/
theorem norm_interpolatingVectorField_familyMap_le_delta_div_three
    {D₀ : Set E} {f : E → E} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (thickening δ D₀))
    (hf_bound : ∀ x ∈ thickening δ D₀, ‖f x - x‖ ≤ ε)
    {m : ℕ} (hm2 : 2 ≤ m) {μ : ℂ} (hμ : ‖μ‖ ≤ muRadius δ ε m / 4)
    {x₀ : E} (hx₀ : x₀ ∈ thickening (δ / 3) D₀) :
    ‖interpolatingVectorField (familyMap f μ) m x₀‖ ≤ δ / (3 * ((m : ℝ) - 1)) ∧
      δ / (3 * ((m : ℝ) - 1)) ≤ δ / 3 := by
  have hm1_ge : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    linarith
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  have h2 := norm_interpolatingVectorField_familyMap_le_two_mul hδ hε hf hf_bound hμ hx₀
  have h1 : 2 * ε * ‖μ‖ ≤ δ / (3 * ((m : ℝ) - 1)) := by
    calc 2 * ε * ‖μ‖ ≤ 2 * ε * (muRadius δ ε m / 4) :=
          mul_le_mul_of_nonneg_left hμ (by positivity)
      _ = δ / (3 * ((m : ℝ) - 1)) := by
          rw [muRadius_of_two_le δ ε hm2]
          field_simp [hε.ne', hm1_pos.ne']
          ring
  refine ⟨h2.trans h1, ?_⟩
  exact div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)

end Papers.arxiv_2411_03188
