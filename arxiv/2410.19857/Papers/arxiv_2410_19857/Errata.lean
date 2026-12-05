module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Guillermo Venegas-Pineda, Hildeberto
   Jardón-Kojakhmetov, Ming Cao, "Co-evolutionary control of a class of coupled mixed-feedback
   systems", arXiv:2410.19857 (v2), https://arxiv.org/abs/2410.19857v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19857.ErrorDynamics
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Verification and Counterexample Theorems (`arXiv:2410.19857v2`)

This module collects compiling verification and counterexample theorems (under standard Lean axioms)
on the genuine ODE carriers of *Co-evolutionary control of a class of coupled mixed-feedback
systems* (`arXiv:2410.19857v2`), corresponding to the technical notes in
`Papers/arxiv_2410_19857/README.md`:

1. **Isolated node Hopf threshold (`Remark \ref{rem:hopf}`, `main.tex:110-112`)**:
   - `rem_hopf_alpha_star_global_exp_stable`: for $S = \tanh$, $\varepsilon = 1 / 2 \in (0, 1)$,
     and $\alpha = 9 / 8 > 1 = 1 / \tanh'(0)$, every trajectory of `isolatedNodeRHS` decays
     exponentially to $(0, 0)$ via the quadratic Lyapunov function $V(x, y) = x^2 - x y + 2 y^2$,
     and an explicit nontrivial global trajectory initialized at $(1, 0)$ via
     `exists_isStaticNetworkSolution` converges exponentially to $(0, 0)$ rather than to a limit
     cycle.
   - `rem_hopf_alpha_star_forall_eps_global_exp_stable`: for **every** $\varepsilon \in (0, 1)$
     and $\alpha = 1 + \varepsilon / 4 > 1 = 1 / \tanh'(0)$, every trajectory of `isolatedNodeRHS`
     decays exponentially at rate $\varepsilon^2 / 8$ via $V(x, y) = x^2 - x y +
     \frac{1}{\varepsilon} y^2$, and an explicit nontrivial global trajectory initialized at $(1,
     0)$ converges exponentially to $(0, 0)$.

2. **Printed product typo in `\eqref{eq:controlfull}` and `\eqref{eq:Fi}` (`main.tex:283, 290`)**:
   - `eq_controlfull_missing_plus_counterexample`: concrete single-node witness with strictly
     positive parameters $\alpha_r = 2, \alpha_p = 1, \beta_r = 2, \beta_p = 1$ and $A_r = A_p =
     1 \neq 0$ showing that the literal printed summand product yields $5$, whereas `forcingTerm`
     (matching `main.tex:280-281`) yields $6 \neq 5$, so substituting $u_0 = 5$ fails to match
     the reference sigmoid argument.

3. **Co-evolutionary deadzone residual inside $|x_c| < \delta$ (`main.tex:692-717`)**:
   - `coevIdeal_deadzone_closedLoop_counterexample`: global `IsCoevClosedLoopSolution` equilibrium
     under `coevIdealLaw` and `coevTargetCoupling` satisfying all standing hypotheses
     ($0 < \alpha_r, 0 < \alpha_p, 1 < \alpha_c, 0 < \beta_r, 0 < \beta_p, 0 < \varepsilon < 1$,
     $A_r = A_p = 1 \neq 0$) with strictly nonzero controller state
     $x_c(t) \equiv c_0 = \min(\delta / 2, 1 / 4) \in (0, \delta)$ and strictly positive constant
     tracking error $|e_{X_0}(t)| = 1 / 20 > 0$ for every $\tau_c > 0$.
   - `coevIdeal_zero_deadzone_closedLoop_counterexample`: global `IsCoevClosedLoopSolution`
     equilibrium satisfying all standing hypotheses ($0 < \alpha_r, 0 < \alpha_p, 1 < \alpha_c,
     0 < \beta_r, 0 < \beta_p, 0 < \varepsilon < 1$, $A_r = A_p = 1 \neq 0$) at
     $x_c(t) \equiv 0 \in [0, \delta)$ with $|e_{X_0}(t)| = 1 / 4 > 0$ for every $\tau_c > 0$.

4. **Sign reversal in printed `\eqref{eq:ai2}` (`main.tex:737`)**:
   - `eq_ai2_sign_counterexample`: concrete witness instantiating
     `coevHebbian_eq_ai2_sign_mismatch`, giving $-1$ for printed `\eqref{eq:ai2}` versus $1$ for
     the true product-rule derivative.
-/

@[expose] public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators Set

private theorem tanh_mul_factor {α : ℝ} (hα : 0 < α) (x : ℝ) :
    let θ : ℝ := if x = 0 then 0 else Real.tanh (α * x) / (α * x)
    0 ≤ θ ∧ θ ≤ 1 ∧ Real.tanh (α * x) = θ * (α * x) := by
  intro θ
  by_cases hx : x = 0
  · simp [θ, hx, Real.tanh_zero]
  · have hux : α * x ≠ 0 := mul_ne_zero hα.ne' hx
    have hθ : θ = Real.tanh (α * x) / (α * x) := by simp [θ, hx]
    have habs : |Real.tanh (α * x)| ≤ |α * x| := by
      simpa [Real.tanh_zero] using abs_tanh_sub_tanh_le (α * x) 0
    have hdiv_abs : |θ| ≤ 1 := by
      rw [hθ, abs_div]
      exact (div_le_one (abs_pos.mpr hux)).mpr habs
    have hnonneg : 0 ≤ θ := by
      rw [hθ]
      rcases lt_or_gt_of_ne hux with hlt | hgt
      · have hneg : Real.tanh (α * x) ≤ 0 := by
          have := Real.tanh_nonneg (show 0 ≤ -(α * x) by linarith)
          rw [Real.tanh_neg] at this
          linarith
        rw [← neg_div_neg_eq]
        exact div_nonneg (by linarith) (by linarith)
      · exact div_nonneg (Real.tanh_nonneg hgt.le) hgt.le
    refine ⟨hnonneg, (abs_le.mp hdiv_abs).2, ?_⟩
    rw [hθ, div_mul_cancel₀ _ hux]

private theorem hasDerivAt_fst_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : ℝ → A × B} {φ' : A × B} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => (φ s).1) φ'.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := A) (F := B) (p := φ t)).comp_hasDerivAt t hφ

private theorem hasDerivAt_snd_comp {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {φ : ℝ → A × B} {φ' : A × B} {t : ℝ}
    (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s => (φ s).2) φ'.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := A) (F := B) (p := φ t)).comp_hasDerivAt t hφ

private theorem isolatedNode_fst_hasDerivAt {S : ℝ → ℝ} {α ε s : ℝ} {x y : ℝ → ℝ}
    (hsol : HasDerivAt (fun r => (x r, y r)) (isolatedNodeRHS S α ε (x s, y s)) s) :
    HasDerivAt x (-x s - y s + S (α * x s)) s :=
  (hasDerivAt_fst_comp hsol).congr_deriv (by simp only [isolatedNodeRHS_def])

private theorem isolatedNode_snd_hasDerivAt {S : ℝ → ℝ} {α ε s : ℝ} {x y : ℝ → ℝ}
    (hsol : HasDerivAt (fun r => (x r, y r)) (isolatedNodeRHS S α ε (x s, y s)) s) :
    HasDerivAt y (ε * (x s - y s)) s :=
  (hasDerivAt_snd_comp hsol).congr_deriv (by simp only [isolatedNodeRHS_def])

/-- **Global exponential stability above $\alpha^* = 1 / S'(0)$ (`Remark \ref{rem:hopf}`,
`main.tex:110-112`)**:
For $S = \tanh$, $\varepsilon = 1 / 2 \in (0, 1)$, and $\alpha = 9 / 8 > 1 = 1 / \tanh'(0)$, sitting
between $\alpha^* = 1$ and the true Hopf threshold $(1 + \varepsilon) / \tanh'(0) = 3 / 2$:
1. Every trajectory $(x, y)$ solving `isolatedNodeRHS Real.tanh (9 / 8) (1 / 2)` on $[t_0, \infty)$
   satisfies $x(t)^2 + y(t)^2 \le 5 (x(t_0)^2 + y(t_0)^2) e^{-(t - t_0) / 20}$ for all $t \ge t_0$,
   via the global quadratic Lyapunov function $V(x, y) = x^2 - x y + 2 y^2$.
2. There exists a nontrivial global trajectory initialized at $(x(0), y(0)) = (1, 0)$ (obtained from
   `exists_isStaticNetworkSolution` with $N = 1$ and $A = 0$) solving `isolatedNodeRHS` on all of
   $\mathbb{R}$ and converging exponentially to $(0, 0)$, refuting convergence to a limit cycle at
   $\alpha = 9 / 8 > \alpha^* = 1$. -/
theorem rem_hopf_alpha_star_global_exp_stable :
    (1 / 2 : ℝ) ∈ Set.Ioo 0 1 ∧
    1 / deriv Real.tanh 0 = 1 ∧
    (1 : ℝ) < 9 / 8 ∧
    (∀ (t₀ : ℝ) (x y : ℝ → ℝ),
      (∀ s ∈ Set.Ici t₀,
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh (9 / 8 : ℝ) (1 / 2 : ℝ) (x s, y s)) s) →
      ∀ t ≥ t₀,
        x t ^ 2 + y t ^ 2 ≤
          5 * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(1 / 20 : ℝ) * (t - t₀))) ∧
    (∃ x y : ℝ → ℝ,
      x 0 = 1 ∧ y 0 = 0 ∧
      (∀ t ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh (9 / 8 : ℝ) (1 / 2 : ℝ) (x t, y t)) t) ∧
      (∀ t ≥ 0, x t ^ 2 + y t ^ 2 ≤ 5 * Real.exp (-(1 / 20 : ℝ) * t)) ∧
      Tendsto (fun t => x t ^ 2 + y t ^ 2) atTop (𝓝 0)) := by
  have hV_lb : ∀ a b : ℝ, (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + 2 * b ^ 2 := by
    intro a b
    nlinarith [sq_nonneg (a - b), sq_nonneg b]
  have hV_ub : ∀ a b : ℝ, a ^ 2 - a * b + 2 * b ^ 2 ≤ (5 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    intro a b
    nlinarith [sq_nonneg (a + b), sq_nonneg a]
  have hdecay : ∀ (t₀ : ℝ) (x y : ℝ → ℝ),
      (∀ s ∈ Set.Ici t₀,
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh (9 / 8 : ℝ) (1 / 2 : ℝ) (x s, y s)) s) →
      ∀ t ≥ t₀,
        x t ^ 2 + y t ^ 2 ≤
          5 * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(1 / 20 : ℝ) * (t - t₀)) := by
    intro t₀ x y hsol t ht
    let V : ℝ → ℝ := fun r => x r ^ 2 - x r * y r + 2 * y r ^ 2
    let V' : ℝ → ℝ := fun s =>
      let θ := if x s = 0 then 0 else Real.tanh ((9 / 8 : ℝ) * x s) / ((9 / 8 : ℝ) * x s)
      (1 - θ) * (-(5 / 2 : ℝ) * x s ^ 2 + (3 / 2 : ℝ) * x s * y s - y s ^ 2) +
        θ * (-(1 / 4 : ℝ) * x s ^ 2 + (3 / 8 : ℝ) * x s * y s - y s ^ 2)
    have hVderiv : ∀ s ∈ Set.Ici t₀, HasDerivAt V (V' s) s := by
      intro s hs
      set θ : ℝ := if x s = 0 then 0 else Real.tanh ((9 / 8 : ℝ) * x s) / ((9 / 8 : ℝ) * x s)
      have hθ : Real.tanh ((9 / 8 : ℝ) * x s) = θ * ((9 / 8 : ℝ) * x s) :=
        (tanh_mul_factor (by norm_num : (0 : ℝ) < 9 / 8) (x s)).2.2
      have hx : HasDerivAt x (-x s - y s + θ * ((9 / 8 : ℝ) * x s)) s := by
        simpa only [hθ] using isolatedNode_fst_hasDerivAt (hsol s hs)
      have hy : HasDerivAt y ((1 / 2 : ℝ) * (x s - y s)) s :=
        isolatedNode_snd_hasDerivAt (hsol s hs)
      have hx2 : HasDerivAt (fun r => x r ^ 2)
          (2 * x s * (-x s - y s + θ * ((9 / 8 : ℝ) * x s))) s :=
        (hx.pow 2).congr_deriv (by norm_num)
      have hxy : HasDerivAt (fun r => x r * y r)
          ((-x s - y s + θ * ((9 / 8 : ℝ) * x s)) * y s +
            x s * ((1 / 2 : ℝ) * (x s - y s))) s :=
        hx.mul hy
      have hy2 : HasDerivAt (fun r => 2 * y r ^ 2)
          (4 * y s * ((1 / 2 : ℝ) * (x s - y s))) s :=
        ((hy.pow 2).const_mul 2).congr_deriv (by norm_num; ring)
      refine ((hx2.sub hxy).add hy2).congr_deriv ?_
      dsimp only [V']
      change 2 * x s * (-x s - y s + θ * ((9 / 8 : ℝ) * x s)) -
          ((-x s - y s + θ * ((9 / 8 : ℝ) * x s)) * y s + x s * ((1 / 2 : ℝ) * (x s - y s))) +
          4 * y s * ((1 / 2 : ℝ) * (x s - y s)) =
        (1 - θ) * (-(5 / 2 : ℝ) * x s ^ 2 + (3 / 2 : ℝ) * x s * y s - y s ^ 2) +
          θ * (-(1 / 4 : ℝ) * x s ^ 2 + (3 / 8 : ℝ) * x s * y s - y s ^ 2)
      ring
    have hVle : ∀ s ∈ Set.Ici t₀, V' s ≤ -(1 / 20 : ℝ) * V s := by
      intro s _
      obtain ⟨hθ_nn, hθ_le, _⟩ :=
        tanh_mul_factor (by norm_num : (0 : ℝ) < 9 / 8) (x s)
      set θ : ℝ := if x s = 0 then 0 else Real.tanh ((9 / 8 : ℝ) * x s) / ((9 / 8 : ℝ) * x s)
      set q0 : ℝ := -(5 / 2 : ℝ) * x s ^ 2 + (3 / 2 : ℝ) * x s * y s - y s ^ 2
      set q1 : ℝ := -(1 / 4 : ℝ) * x s ^ 2 + (3 / 8 : ℝ) * x s * y s - y s ^ 2
      have hq0 : q0 ≤ -(1 / 8 : ℝ) * (x s ^ 2 + y s ^ 2) := by
        dsimp [q0]
        nlinarith [sq_nonneg (3 * x s - 2 * y s), sq_nonneg (x s), sq_nonneg (y s)]
      have hq1 : q1 ≤ -(1 / 8 : ℝ) * (x s ^ 2 + y s ^ 2) := by
        dsimp [q1]
        nlinarith [sq_nonneg (2 * x s - 3 * y s), sq_nonneg (y s)]
      have h1 : (1 - θ) * q0 ≤ (1 - θ) * (-(1 / 8 : ℝ) * (x s ^ 2 + y s ^ 2)) :=
        mul_le_mul_of_nonneg_left hq0 (sub_nonneg.mpr hθ_le)
      have h2 : θ * q1 ≤ θ * (-(1 / 8 : ℝ) * (x s ^ 2 + y s ^ 2)) :=
        mul_le_mul_of_nonneg_left hq1 hθ_nn
      have hV_s := hV_ub (x s) (y s)
      dsimp only [V', V]
      change (1 - θ) * q0 + θ * q1 ≤ -(1 / 20 : ℝ) * (x s ^ 2 - x s * y s + 2 * y s ^ 2)
      linarith
    have hVdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hVderiv hVle ht
    have hexp_nn : 0 ≤ Real.exp (-(1 / 20 : ℝ) * (t - t₀)) := (Real.exp_pos _).le
    have h1 := hV_lb (x t) (y t)
    have h2 := mul_le_mul_of_nonneg_right (hV_ub (x t₀) (y t₀)) hexp_nn
    have hrew : -((1 / 20 : ℝ) * (t - t₀)) = -(1 / 20 : ℝ) * (t - t₀) := by ring
    rw [hrew] at hVdecay
    dsimp only [V] at hVdecay
    linarith
  refine ⟨⟨by norm_num, by norm_num⟩, ?_, by norm_num, hdecay, ?_⟩
  · rw [deriv_tanh_zero, div_one]
  · obtain ⟨X, Y, hX0, hY0, hnet⟩ := exists_isStaticNetworkSolution
      (fun u v => by simpa only [one_mul] using abs_tanh_sub_tanh_le u v)
      zero_le_one (9 / 8 : ℝ) 0 (1 / 2 : ℝ) 0
      (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) (fun _ => 0)
    let x : ℝ → ℝ := fun t => X t 0
    let y : ℝ → ℝ := fun t => Y t 0
    have hx0 : x 0 = 1 := congrFun hX0 0
    have hy0 : y 0 = 0 := congrFun hY0 0
    have hiso : ∀ t ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh (9 / 8 : ℝ) (1 / 2 : ℝ) (x t, y t)) t := by
      intro t ht
      rcases hnet t ht 0 with ⟨hxt, hyt⟩
      refine (hxt.prodMk hyt).congr_deriv ?_
      simp [isolatedNodeRHS_def, staticFastRHS_def, staticSlowRHS_def, staticFastInput_def, x, y]
    have hbd : ∀ t ≥ (0 : ℝ), x t ^ 2 + y t ^ 2 ≤ 5 * Real.exp (-(1 / 20 : ℝ) * t) := by
      intro t ht
      have hd := hdecay 0 x y (fun s _ => hiso s (mem_univ s)) t ht
      simpa [hx0, hy0] using hd
    have hlin : Tendsto (fun t : ℝ => (1 / 20 : ℝ) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have hexp : Tendsto (fun t : ℝ => 5 * Real.exp (-(1 / 20 : ℝ) * t)) atTop (𝓝 0) := by
      have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul 5
      simpa [Function.comp_def, neg_mul, mul_zero] using h0
    have htend : Tendsto (fun t => x t ^ 2 + y t ^ 2) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
        (Eventually.of_forall fun t => by positivity)
        (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd t ht)
    exact ⟨x, y, hx0, hy0, hiso, hbd, htend⟩

/-- **Uniform $\forall \varepsilon \in (0, 1)$ global exponential stability above
$\alpha^* = 1 / S'(0)$ (`Remark \ref{rem:hopf}`, `main.tex:110-112`)**:
For every $\varepsilon \in (0, 1)$ (including arbitrarily small $0 < \varepsilon \ll 1$) and
$\alpha = 1 + \varepsilon / 4 > 1 = 1 / \tanh'(0)$, sitting between $\alpha^*$ and the true Hopf
threshold $1 + \varepsilon$:
1. Every trajectory $(x, y)$ solving `isolatedNodeRHS Real.tanh α ε` on $[t_0, \infty)$ satisfies
   $x(t)^2 + y(t)^2 \le \frac{4}{\varepsilon} (x(t_0)^2 + y(t_0)^2)
   e^{-(\varepsilon^2 / 8) (t - t_0)}$ for all $t \ge t_0$, via $V(x, y) = x^2 - x y +
   \frac{1}{\varepsilon} y^2$.
2. There exists a nontrivial global trajectory initialized at $(1, 0)$ solving `isolatedNodeRHS` on
   all of $\mathbb{R}$ and converging exponentially to $(0, 0)$, refuting convergence to a limit
   cycle at $\alpha = 1 + \varepsilon / 4 > \alpha^*$. -/
theorem rem_hopf_alpha_star_forall_eps_global_exp_stable
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    let α : ℝ := 1 + ε / 4
    1 / deriv Real.tanh 0 < α ∧
    (∀ (t₀ : ℝ) (x y : ℝ → ℝ),
      (∀ s ∈ Set.Ici t₀,
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh α ε (x s, y s)) s) →
      ∀ t ≥ t₀,
        x t ^ 2 + y t ^ 2 ≤
          (4 / ε) * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(ε ^ 2 / 8) * (t - t₀))) ∧
    (∃ x y : ℝ → ℝ,
      x 0 = 1 ∧ y 0 = 0 ∧
      (∀ t ∈ (Set.univ : Set ℝ),
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh α ε (x t, y t)) t) ∧
      (∀ t ≥ 0, x t ^ 2 + y t ^ 2 ≤ (4 / ε) * Real.exp (-(ε ^ 2 / 8) * t)) ∧
      Tendsto (fun t => x t ^ 2 + y t ^ 2) atTop (𝓝 0)) := by
  intro α
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_gt : 1 / deriv Real.tanh 0 < α := by
    rw [deriv_tanh_zero, div_one]
    dsimp [α]
    linarith
  have hV_lb : ∀ a b : ℝ,
      (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) ≤ a ^ 2 - a * b + (1 / ε) * b ^ 2 := by
    intro a b
    have hmul : 0 ≤ (ε / 2) * (a - b) ^ 2 + (1 - ε) * b ^ 2 :=
      add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
        (mul_nonneg (by linarith) (sq_nonneg _))
    have hε_prod : (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) * ε ≤
        (a ^ 2 - a * b + (1 / ε) * b ^ 2) * ε := by
      have hid : (a ^ 2 - a * b + (1 / ε) * b ^ 2) * ε - (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) * ε =
          (ε / 2) * (a - b) ^ 2 + (1 - ε) * b ^ 2 := by
        field_simp [hε₀.ne']
        ring
      linarith
    exact le_of_mul_le_mul_right hε_prod hε₀
  have hV_ub : ∀ a b : ℝ,
      a ^ 2 - a * b + (1 / ε) * b ^ 2 ≤ (2 / ε) * (a ^ 2 + b ^ 2) := by
    intro a b
    have hmul : 0 ≤ (ε / 2) * (a + b) ^ 2 + (2 - 3 * ε / 2) * a ^ 2 + (1 - ε / 2) * b ^ 2 :=
      add_nonneg
        (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
          (mul_nonneg (by linarith) (sq_nonneg _)))
        (mul_nonneg (by linarith) (sq_nonneg _))
    have hε_prod : (a ^ 2 - a * b + (1 / ε) * b ^ 2) * ε ≤
        (2 / ε) * (a ^ 2 + b ^ 2) * ε := by
      have hid : (2 / ε) * (a ^ 2 + b ^ 2) * ε - (a ^ 2 - a * b + (1 / ε) * b ^ 2) * ε =
          (ε / 2) * (a + b) ^ 2 + (2 - 3 * ε / 2) * a ^ 2 + (1 - ε / 2) * b ^ 2 := by
        field_simp [hε₀.ne']
        ring
      linarith
    exact le_of_mul_le_mul_right hε_prod hε₀
  have hdecay : ∀ (t₀ : ℝ) (x y : ℝ → ℝ),
      (∀ s ∈ Set.Ici t₀,
        HasDerivAt (fun r => (x r, y r))
          (isolatedNodeRHS Real.tanh α ε (x s, y s)) s) →
      ∀ t ≥ t₀,
        x t ^ 2 + y t ^ 2 ≤
          (4 / ε) * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(ε ^ 2 / 8) * (t - t₀)) := by
    intro t₀ x y hsol t ht
    let V : ℝ → ℝ := fun r => x r ^ 2 - x r * y r + (1 / ε) * y r ^ 2
    let V' : ℝ → ℝ := fun s =>
      let θ := if x s = 0 then 0 else Real.tanh (α * x s) / (α * x s)
      (1 - θ) * (-(2 + ε) * x s ^ 2 + (1 + ε) * x s * y s - y s ^ 2) +
        θ * (-(ε / 2) * x s ^ 2 + (3 * ε / 4) * x s * y s - y s ^ 2)
    have hVderiv : ∀ s ∈ Set.Ici t₀, HasDerivAt V (V' s) s := by
      intro s hs
      set θ : ℝ := if x s = 0 then 0 else Real.tanh (α * x s) / (α * x s)
      have hθ : Real.tanh (α * x s) = θ * (α * x s) := (tanh_mul_factor hα_pos (x s)).2.2
      have hx : HasDerivAt x (-x s - y s + θ * (α * x s)) s := by
        simpa only [hθ] using isolatedNode_fst_hasDerivAt (hsol s hs)
      have hy : HasDerivAt y (ε * (x s - y s)) s :=
        isolatedNode_snd_hasDerivAt (hsol s hs)
      have hx2 : HasDerivAt (fun r => x r ^ 2)
          (2 * x s * (-x s - y s + θ * (α * x s))) s :=
        (hx.pow 2).congr_deriv (by norm_num)
      have hxy : HasDerivAt (fun r => x r * y r)
          ((-x s - y s + θ * (α * x s)) * y s + x s * (ε * (x s - y s))) s :=
        hx.mul hy
      have hy2 : HasDerivAt (fun r => (1 / ε) * y r ^ 2)
          ((2 / ε) * y s * (ε * (x s - y s))) s :=
        ((hy.pow 2).const_mul (1 / ε)).congr_deriv (by ring)
      refine ((hx2.sub hxy).add hy2).congr_deriv ?_
      dsimp only [V']
      change 2 * x s * (-x s - y s + θ * (α * x s)) -
          ((-x s - y s + θ * (α * x s)) * y s + x s * (ε * (x s - y s))) +
          (2 / ε) * y s * (ε * (x s - y s)) =
        (1 - θ) * (-(2 + ε) * x s ^ 2 + (1 + ε) * x s * y s - y s ^ 2) +
          θ * (-(ε / 2) * x s ^ 2 + (3 * ε / 4) * x s * y s - y s ^ 2)
      dsimp [α]
      field_simp [hε₀.ne']
      ring
    have hVle : ∀ s ∈ Set.Ici t₀, V' s ≤ -(ε ^ 2 / 8) * V s := by
      intro s _
      obtain ⟨hθ_nn, hθ_le, _⟩ := tanh_mul_factor hα_pos (x s)
      set θ : ℝ := if x s = 0 then 0 else Real.tanh (α * x s) / (α * x s)
      set q0 : ℝ := -(2 + ε) * x s ^ 2 + (1 + ε) * x s * y s - y s ^ 2
      set q1 : ℝ := -(ε / 2) * x s ^ 2 + (3 * ε / 4) * x s * y s - y s ^ 2
      have hq0 : q0 ≤ -(ε / 4) * (x s ^ 2 + y s ^ 2) := by
        have h4ε : 0 < (4 - ε) * 4 := by linarith
        have hsq : 0 ≤ ((4 - ε) * y s - 2 * (1 + ε) * x s) ^ 2 +
            (28 - 4 * ε - 7 * ε ^ 2) * x s ^ 2 := by
          have h28 : 0 ≤ 28 - 4 * ε - 7 * ε ^ 2 := by nlinarith
          exact add_nonneg (sq_nonneg _) (mul_nonneg h28 (sq_nonneg _))
        have hid : (4 - ε) * 4 * (-(ε / 4) * (x s ^ 2 + y s ^ 2) - q0) =
            ((4 - ε) * y s - 2 * (1 + ε) * x s) ^ 2 + (28 - 4 * ε - 7 * ε ^ 2) * x s ^ 2 := by
          dsimp [q0]
          ring
        have hmul_nn : 0 ≤ (4 - ε) * 4 * (-(ε / 4) * (x s ^ 2 + y s ^ 2) - q0) := by linarith
        have hdiff_nn : 0 ≤ -(ε / 4) * (x s ^ 2 + y s ^ 2) - q0 :=
          nonneg_of_mul_nonneg_right hmul_nn h4ε
        linarith
      have hq1 : q1 ≤ -(ε / 4) * (x s ^ 2 + y s ^ 2) := by
        have hsq : 0 ≤ ε * (2 * x s - 3 * y s) ^ 2 + (16 - 13 * ε) * y s ^ 2 :=
          add_nonneg (mul_nonneg hε₀.le (sq_nonneg _))
            (mul_nonneg (by linarith) (sq_nonneg _))
        have hid : 16 * (-(ε / 4) * (x s ^ 2 + y s ^ 2) - q1) =
            ε * (2 * x s - 3 * y s) ^ 2 + (16 - 13 * ε) * y s ^ 2 := by
          dsimp [q1]
          ring
        linarith
      have h1 : (1 - θ) * q0 ≤ (1 - θ) * (-(ε / 4) * (x s ^ 2 + y s ^ 2)) :=
        mul_le_mul_of_nonneg_left hq0 (sub_nonneg.mpr hθ_le)
      have h2 : θ * q1 ≤ θ * (-(ε / 4) * (x s ^ 2 + y s ^ 2)) :=
        mul_le_mul_of_nonneg_left hq1 hθ_nn
      have hV_s : (ε / 2) * V s ≤ x s ^ 2 + y s ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left (hV_ub (x s) (y s)) (by positivity : 0 ≤ ε / 2)
        have hcancel : (ε / 2) * ((2 / ε) * (x s ^ 2 + y s ^ 2)) = x s ^ 2 + y s ^ 2 := by
          field_simp [hε₀.ne']
        dsimp only [V]
        linarith
      have hcomb : (1 - θ) * q0 + θ * q1 ≤ -(ε / 4) * (x s ^ 2 + y s ^ 2) := by linarith
      have hscale : -(ε / 4) * (x s ^ 2 + y s ^ 2) ≤ -(ε ^ 2 / 8) * V s := by
        have hmul := mul_le_mul_of_nonneg_left hV_s (by positivity : 0 ≤ ε / 4)
        linarith
      dsimp only [V']
      exact hcomb.trans hscale
    have hVdecay := TauCeti.le_mul_exp_of_hasDerivAt_le_neg_mul hVderiv hVle ht
    have hexp_nn : 0 ≤ Real.exp (-(ε ^ 2 / 8) * (t - t₀)) := (Real.exp_pos _).le
    have h1 := hV_lb (x t) (y t)
    have h2 := mul_le_mul_of_nonneg_right (hV_ub (x t₀) (y t₀)) hexp_nn
    have hrew : -((ε ^ 2 / 8) * (t - t₀)) = -(ε ^ 2 / 8) * (t - t₀) := by ring
    have h4 :
        2 * ((2 / ε) * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(ε ^ 2 / 8) * (t - t₀))) =
          (4 / ε) * (x t₀ ^ 2 + y t₀ ^ 2) * Real.exp (-(ε ^ 2 / 8) * (t - t₀)) := by
      ring
    rw [hrew] at hVdecay
    dsimp only [V] at hVdecay
    linarith
  refine ⟨hα_gt, hdecay, ?_⟩
  obtain ⟨X, Y, hX0, hY0, hnet⟩ := exists_isStaticNetworkSolution
    (fun u v => by simpa only [one_mul] using abs_tanh_sub_tanh_le u v)
    zero_le_one α 0 ε 0 (0 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1) (fun _ => 0)
  let x : ℝ → ℝ := fun t => X t 0
  let y : ℝ → ℝ := fun t => Y t 0
  have hx0 : x 0 = 1 := congrFun hX0 0
  have hy0 : y 0 = 0 := congrFun hY0 0
  have hiso : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun r => (x r, y r))
        (isolatedNodeRHS Real.tanh α ε (x t, y t)) t := by
    intro t ht
    rcases hnet t ht 0 with ⟨hxt, hyt⟩
    refine (hxt.prodMk hyt).congr_deriv ?_
    simp [isolatedNodeRHS_def, staticFastRHS_def, staticSlowRHS_def, staticFastInput_def, x, y]
  have hbd : ∀ t ≥ (0 : ℝ), x t ^ 2 + y t ^ 2 ≤ (4 / ε) * Real.exp (-(ε ^ 2 / 8) * t) := by
    intro t ht
    have hd := hdecay 0 x y (fun s _ => hiso s (mem_univ s)) t ht
    simpa [hx0, hy0] using hd
  have hlin : Tendsto (fun t : ℝ => (ε ^ 2 / 8) * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have hexp : Tendsto (fun t : ℝ => (4 / ε) * Real.exp (-(ε ^ 2 / 8) * t)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul (4 / ε)
    simpa [Function.comp_def, neg_mul, mul_zero] using h0
  have htend : Tendsto (fun t => x t ^ 2 + y t ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t => by positivity)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd t ht)
  exact ⟨x, y, hx0, hy0, hiso, hbd, htend⟩

private theorem one_matrix_fin1_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := fun h => by
  have h0 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ => M 0 0) h
  norm_num at h0

private theorem one_fourth_lt_artanh_half : (1 / 4 : ℝ) < Real.artanh (1 / 2 : ℝ) := by
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hbd : Real.tanh (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) := by
    have hlip := abs_tanh_sub_tanh_le (1 / 4 : ℝ) 0
    rw [Real.tanh_zero, sub_zero, sub_zero,
      abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)] at hlip
    exact (le_abs_self _).trans hlip
  have hlt : Real.tanh (1 / 4 : ℝ) < Real.tanh (Real.artanh (1 / 2 : ℝ)) := by
    rw [Real.tanh_artanh hmem_half]; linarith
  exact Real.tanh_strictMono.lt_iff_lt.mp hlt

/-- **Omitted `+` sign in printed `\eqref{eq:controlfull}` and `\eqref{eq:Fi}` (`main.tex:283,
290`)**:
For $N = 1$ with strictly positive standing parameters $\alpha_r = 2, \alpha_p = 1, \beta_r = 2,
\beta_p = 1$, $A_r = A_p = 1 \neq 0$, $x_0 = 1$, and $X_0 = 2$ ($e_{X_0} = 1$), the literal printed
product expression $\alpha_r e_{X_0} + (\alpha_r - \alpha_p) x_0 + \sum_j (\beta_r (A_r)_{0j}
e_{X_j}) ((\beta_r (A_r)_{0j} - \beta_p (A_p)_{0j}) x_j)$ equals $5$, whereas `forcingTerm`
(matching the expanded formula in `main.tex:280-281`) equals $6 \neq 5$, and substituting $u_0 = 5$
into `closedLoopPlantInput` fails to cancel `staticFastInput` in `\eqref{eq:error}`. -/
theorem eq_controlfull_missing_plus_counterexample :
    let α_r : ℝ := 2
    let α_p : ℝ := 1
    let β_r : ℝ := 2
    let β_p : ℝ := 1
    let A_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : Fin 1 → ℝ := fun _ => 1
    let X : Fin 1 → ℝ := fun _ => 2
    let e_X : Fin 1 → ℝ := errorCoord X x
    let printedRHS : ℝ :=
      α_r * e_X 0 + (α_r - α_p) * x 0 +
        ∑ j : Fin 1, (β_r * A_r 0 j * e_X j) * ((β_r * A_r 0 j - β_p * A_p 0 j) * x j)
    0 < α_r ∧ 0 < α_p ∧ 0 < β_r ∧ 0 < β_p ∧ A_r ≠ 0 ∧ A_p ≠ 0 ∧
    e_X 0 = 1 ∧
    printedRHS = 5 ∧
    forcingTerm α_r α_p β_r β_p A_p A_r x e_X 0 = 6 ∧
    forcingTerm α_r α_p β_r β_p A_p A_r x e_X 0 ≠ printedRHS ∧
    staticFastInput α_r β_r A_r X 0 ≠ closedLoopPlantInput α_p β_p A_p x (fun _ => 5) 0 := by
  intro α_r α_p β_r β_p A_r A_p x X e_X printedRHS
  have heX : e_X 0 = 1 := by
    simp [e_X, errorCoord_apply, X, x]
    norm_num
  have hpr : printedRHS = 5 := by
    simp only [printedRHS, e_X, errorCoord_apply, α_r, α_p, β_r, β_p, A_r, A_p, x, X,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
    norm_num
  have hF : forcingTerm α_r α_p β_r β_p A_p A_r x e_X 0 = 6 := by
    simp only [forcingTerm_def, e_X, errorCoord_apply, α_r, α_p, β_r, β_p, A_r, A_p, x, X,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
    norm_num
  have hst : staticFastInput α_r β_r A_r X 0 = 8 := by
    simp only [staticFastInput_def, α_r, β_r, A_r, X, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq]
    norm_num
  have hcl : closedLoopPlantInput α_p β_p A_p x (fun _ => 5) 0 = 7 := by
    simp only [closedLoopPlantInput_def, staticFastInput_def, α_p, β_p, A_p, x,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq]
    norm_num
  refine ⟨by norm_num [α_r], by norm_num [α_p], by norm_num [β_r], by norm_num [β_p],
    one_matrix_fin1_ne_zero, one_matrix_fin1_ne_zero, heX, hpr, hF, ?_, ?_⟩
  · rw [hF, hpr]; norm_num
  · rw [hst, hcl]; norm_num

/-- **Deadzone closed-loop equilibrium for `\eqref{eq:oneC}`–`\eqref{eq:ai}` at strictly nonzero
$x_c \equiv c_0 \in (0, \delta)$ (`main.tex:692-717`)**:
For any $\delta > 0$, set $c_0 = \min(\delta / 2, 1 / 4) \in (0, \delta)$,
$\alpha_c = \mathrm{artanh}(2 c_0) / c_0 > 1$, $\beta_r = 1 / 2 > 0$,
$\alpha_r = 4 \mathrm{artanh}(1 / 2) - 1 / 2 > 0$,
$\kappa = 5 (\mathrm{artanh}(2 / 5) - \frac{c_0}{\delta} \mathrm{artanh}(1 / 2)) /
(1 - c_0 / \delta) > 0$, $\alpha_p = \beta_p = \kappa / 2 > 0$, $\varepsilon = 1 / 100 \in (0, 1)$,
and $A_p = A_r = I_1 \neq 0$. Then with $x_c(t) \equiv c_0, y_c(t) \equiv c_0$,
$X_0(t) \equiv 1 / 4, Y_0(t) \equiv 1 / 4$, $x_0(t) \equiv 1 / 5, y_0(t) \equiv 1 / 5$, and
$a_0(t) \equiv \mathrm{coevTargetCoupling}\,\delta\,c_0\,F_0$, $(x, y, x_c, y_c, a, X, Y)$ is an
exact global `IsCoevClosedLoopSolution` under `coevIdealLaw` satisfying all standing hypotheses for
**every** $\tau_c > 0$, yet $|e_{X_0}(t)| = 1 / 20 > 0$ for all $t \in \mathbb{R}$, illustrating why
`main.tex:717` requires $|x_c| > \delta$ ($|x_c| \ge \delta$) for exact cancellation. -/
theorem coevIdeal_deadzone_closedLoop_counterexample (δ : ℝ) (hδ : 0 < δ) :
    let c₀ : ℝ := min (δ / 2) (1 / 4 : ℝ)
    let α_c : ℝ := Real.artanh (2 * c₀) / c₀
    let β_r : ℝ := (1 / 2 : ℝ)
    let α_r : ℝ := 4 * Real.artanh (1 / 2 : ℝ) - β_r
    let κ : ℝ :=
      5 * (Real.artanh (2 / 5 : ℝ) - (c₀ / δ) * Real.artanh (1 / 2 : ℝ)) / (1 - c₀ / δ)
    let α_p : ℝ := κ / 2
    let β_p : ℝ := κ / 2
    let ε : ℝ := (1 / 100 : ℝ)
    let A_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let p : ℝ := (1 / 5 : ℝ)
    let X : ℝ → Fin 1 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let Y : ℝ → Fin 1 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let x : ℝ → Fin 1 → ℝ := fun _ _ => p
    let y : ℝ → Fin 1 → ℝ := fun _ _ => p
    let x_c : ℝ → ℝ := fun _ => c₀
    let y_c : ℝ → ℝ := fun _ => c₀
    let F₀ : ℝ := forcingTerm α_r α_p β_r β_p A_p A_r (x 0) (errorCoord (X 0) (x 0)) 0
    let a : ℝ → Fin 1 → ℝ := fun _ _ => coevTargetCoupling δ c₀ F₀
    0 < c₀ ∧ c₀ < δ ∧ 1 < α_c ∧ 0 < α_r ∧ 0 < α_p ∧ 0 < β_r ∧ 0 < β_p ∧
    0 < ε ∧ ε < 1 ∧ A_r ≠ 0 ∧ A_p ≠ 0 ∧
    (∀ τ_c : ℝ, 0 < τ_c →
      IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_p A_r
        (fun j a_j xc _ xv _ eXv _ =>
          coevIdealLaw
            (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
        x y x_c y_c a X Y Set.univ) ∧
    (∀ t : ℝ, |errorCoord (X t) (x t) 0| = (1 / 20 : ℝ)) := by
  intro c₀ α_c β_r α_r κ α_p β_p ε A_r A_p p X Y x y x_c y_c F₀ a
  have hc₀_pos : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_half : c₀ ≤ δ / 2 := min_le_left _ _
  have hc₀_lt_δ : c₀ < δ := lt_of_le_of_lt hc₀_half (by linarith)
  have hc₀_le_q : c₀ ≤ (1 / 4 : ℝ) := min_le_right _ _
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hmem_two_fifths : (2 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hmem_2c : 2 * c₀ ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> linarith
  have hquarter_lt_artanh := one_fourth_lt_artanh_half
  have hartanh_half_pos : 0 < Real.artanh (1 / 2 : ℝ) := by linarith
  have hartanh_2c_pos : 0 < Real.artanh (2 * c₀) := by
    have h0 : Real.tanh 0 < Real.tanh (Real.artanh (2 * c₀)) := by
      rw [Real.tanh_zero, Real.tanh_artanh hmem_2c]; linarith
    exact Real.tanh_strictMono.lt_iff_lt.mp h0
  have hαc_gt_one : 1 < α_c := by
    have hlip := abs_tanh_sub_tanh_le (Real.artanh (2 * c₀)) 0
    rw [Real.tanh_zero, sub_zero, sub_zero, Real.tanh_artanh hmem_2c,
      abs_of_pos (by linarith), abs_of_pos hartanh_2c_pos] at hlip
    have hdiv : 2 ≤ α_c := by dsimp [α_c]; exact (le_div_iff₀ hc₀_pos).mpr hlip
    linarith
  have hαr_pos : 0 < α_r := by dsimp [α_r, β_r]; linarith
  have hratio_pos : 0 < c₀ / δ := div_pos hc₀_pos hδ
  have hratio_le_half : c₀ / δ ≤ (1 / 2 : ℝ) := (div_le_iff₀ hδ).mpr (by linarith)
  have h_oneminus_pos : 0 < 1 - c₀ / δ := by linarith
  have hartanh_cmp : (1 / 2 : ℝ) * Real.artanh (1 / 2 : ℝ) < Real.artanh (2 / 5 : ℝ) := by
    have h2 : Real.tanh (Real.artanh (2 / 5 : ℝ) + Real.artanh (2 / 5 : ℝ)) = 20 / 29 := by
      rw [Real.tanh_add, Real.tanh_artanh hmem_two_fifths]; norm_num
    have hlt : Real.tanh (Real.artanh (1 / 2 : ℝ)) < Real.tanh (2 * Real.artanh (2 / 5 : ℝ)) := by
      rw [Real.tanh_artanh hmem_half, two_mul, h2]; norm_num
    linarith [Real.tanh_strictMono.lt_iff_lt.mp hlt]
  have hnum_pos : 0 < Real.artanh (2 / 5 : ℝ) - (c₀ / δ) * Real.artanh (1 / 2 : ℝ) := by
    have hle : (c₀ / δ) * Real.artanh (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * Real.artanh (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hratio_le_half hartanh_half_pos.le
    linarith
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hαp_pos : 0 < α_p := half_pos hκ_pos
  have hβr_pos : 0 < β_r := by norm_num [β_r]
  have hβp_pos : 0 < β_p := half_pos hκ_pos
  have hF_eq : ∀ t : ℝ,
      forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) 0 =
        Real.artanh (1 / 2 : ℝ) - κ / 5 := by
    intro t
    rw [← staticFastInput_ref_sub_plant_eq_forcingTerm]
    simp only [staticFastInput_def, A_r, A_p, X, x, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.one_apply_eq, one_mul]
    dsimp [α_r, β_r, α_p, β_p, p]
    ring
  have hF₀_eq : F₀ = Real.artanh (1 / 2 : ℝ) - κ / 5 := hF_eq 0
  have ha_eq : coevTargetCoupling δ c₀ F₀ = (Real.artanh (1 / 2 : ℝ) - κ / 5) / δ := by
    rw [hF₀_eq, coevTargetCoupling_of_nonneg_lt hc₀_pos.le hc₀_lt_δ]
  refine ⟨hc₀_pos, hc₀_lt_δ, hαc_gt_one, hαr_pos, hαp_pos, hβr_pos, hβp_pos,
    by norm_num [ε], by norm_num [ε], one_matrix_fin1_ne_zero, one_matrix_fin1_ne_zero,
    fun τ_c _ t _ => ?_, fun t => ?_⟩
  · refine ⟨?_, ?_, fun i => ?_⟩
    · have h0 : coevControllerFastRHS Real.tanh α_c (x_c t) (y_c t) = 0 := by
        rw [coevControllerFastRHS_def]
        have hmul : α_c * c₀ = Real.artanh (2 * c₀) := by
          dsimp [α_c]; exact div_mul_cancel₀ _ hc₀_pos.ne'
        dsimp [x_c, y_c]; rw [hmul, Real.tanh_artanh hmem_2c]; ring
      rw [h0]; exact hasDerivAt_const t c₀
    · have h0 : coevControllerSlowRHS ε (x_c t) (y_c t) = 0 := by
        simp [coevControllerSlowRHS_def, x_c, y_c]
      rw [h0]; exact hasDerivAt_const t c₀
    · rcases Fin.eq_zero i with rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h0 : staticFastRHS Real.tanh α_r β_r A_r (X t) (Y t) 0 = 0 := by
          have hinput : staticFastInput (N := 1) α_r β_r A_r (X t) 0 =
              Real.artanh (1 / 2 : ℝ) := by
            simp only [staticFastInput_def, A_r, X, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, Matrix.one_apply_eq, one_mul]
            dsimp [α_r, β_r]; ring
          rw [staticFastRHS_def, hinput, Real.tanh_artanh hmem_half]; dsimp [X, Y]; norm_num
        rw [h0]; exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : staticSlowRHS ε (X t) (Y t) 0 = 0 := by simp [staticSlowRHS_def, X, Y]
        rw [h0]; exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : coevPlantFastRHS Real.tanh α_p β_p A_p (x t) (y t) (a t) (x_c t) 0 = 0 := by
          have harg : coevPlantInput (N := 1) α_p β_p A_p (x t) (a t) (x_c t) 0 =
              Real.artanh (2 / 5 : ℝ) := by
            simp only [coevPlantInput_def, staticFastInput_def, A_p, x, Finset.univ_unique,
              Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, one_mul]
            dsimp [a, x_c, α_p, β_p, p]
            rw [ha_eq]
            dsimp [κ]
            field_simp [hδ.ne', h_oneminus_pos.ne']
            ring
          rw [coevPlantFastRHS_def, harg, Real.tanh_artanh hmem_two_fifths]
          dsimp [x, y, p]; norm_num
        rw [h0]; exact hasDerivAt_const t p
      · have h0 : staticSlowRHS ε (x t) (y t) 0 = 0 := by simp [staticSlowRHS_def, x, y]
        rw [h0]; exact hasDerivAt_const t p
      · have h0 : τ_c * coevIdealLaw (coevTargetCoupling δ (x_c t)
            (forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) 0))
            (a t 0) = 0 := by
          dsimp [x_c, a]; rw [hF_eq t, ← hF₀_eq, coevIdealLaw_def, sub_self, mul_zero]
        rw [h0]; exact hasDerivAt_const t (coevTargetCoupling δ c₀ F₀)
  · simp only [errorCoord_apply, X, x, p]; norm_num

/-- **Deadzone closed-loop equilibrium for `\eqref{eq:oneC}`–`\eqref{eq:ai}` at $x_c \equiv 0$
(`main.tex:692-717`)**:
At the controller equilibrium $(x_c, y_c) \equiv (0, 0)$ (inside the $0 \le x_c < \delta$ branch of
`\eqref{eq:ai}`), for any $\delta > 0$, setting $\alpha_c = 2 > 1$, $\beta_r = 1 / 2 > 0$,
$\alpha_r = 4 \mathrm{artanh}(1 / 2) - 1 / 2 > 0$, $\alpha_p = 1 / 2 > 0$, $\beta_p = 1 / 2 > 0$,
$\varepsilon = 1 / 100 \in (0, 1)$, and $A_p = A_r = I_1 \neq 0$, the plant equilibrium
$(x, y) \equiv (0, 0)$ with reference $(X, Y) \equiv (1 / 4, 1 / 4)$ and $a_0 \equiv F_0 / \delta$
solves `IsCoevClosedLoopSolution` globally under all standing hypotheses for every $\tau_c > 0$,
yet $|e_{X_0}(t)| = 1 / 4 > 0$ for all $t \in \mathbb{R}$. -/
theorem coevIdeal_zero_deadzone_closedLoop_counterexample (δ : ℝ) (hδ : 0 < δ) :
    let α_c : ℝ := 2
    let β_r : ℝ := (1 / 2 : ℝ)
    let α_r : ℝ := 4 * Real.artanh (1 / 2 : ℝ) - β_r
    let α_p : ℝ := (1 / 2 : ℝ)
    let β_p : ℝ := (1 / 2 : ℝ)
    let ε : ℝ := (1 / 100 : ℝ)
    let A_r : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : ℝ → Fin 1 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let Y : ℝ → Fin 1 → ℝ := fun _ _ => (1 / 4 : ℝ)
    let x : ℝ → Fin 1 → ℝ := fun _ _ => 0
    let y : ℝ → Fin 1 → ℝ := fun _ _ => 0
    let x_c : ℝ → ℝ := fun _ => 0
    let y_c : ℝ → ℝ := fun _ => 0
    let F₀ : ℝ := forcingTerm α_r α_p β_r β_p A_p A_r (x 0) (errorCoord (X 0) (x 0)) 0
    let a_star : ℝ := coevTargetCoupling δ 0 F₀
    let a : ℝ → Fin 1 → ℝ := fun _ _ => a_star
    a_star = F₀ / δ ∧
    1 < α_c ∧ 0 < α_r ∧ 0 < α_p ∧ 0 < β_r ∧ 0 < β_p ∧ 0 < ε ∧ ε < 1 ∧
    A_r ≠ 0 ∧ A_p ≠ 0 ∧
    (∀ τ_c : ℝ, 0 < τ_c →
      IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_p A_r
        (fun j a_j xc _ xv _ eXv _ =>
          coevIdealLaw
            (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
        x y x_c y_c a X Y Set.univ) ∧
    (∀ t : ℝ, |errorCoord (X t) (x t) 0| = (1 / 4 : ℝ)) := by
  intro α_c β_r α_r α_p β_p ε A_r A_p X Y x y x_c y_c F₀ a_star a
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hquarter_lt_artanh := one_fourth_lt_artanh_half
  have hαr_pos : 0 < α_r := by dsimp [α_r, β_r]; linarith
  refine ⟨coevTargetCoupling_of_nonneg_lt le_rfl hδ, by norm_num [α_c], hαr_pos,
    by norm_num [α_p], by norm_num [β_r], by norm_num [β_p], by norm_num [ε], by norm_num [ε],
    one_matrix_fin1_ne_zero, one_matrix_fin1_ne_zero, fun τ_c _ t _ => ?_, fun t => ?_⟩
  · refine ⟨?_, ?_, fun i => ?_⟩
    · have h0 : coevControllerFastRHS Real.tanh α_c (x_c t) (y_c t) = 0 := by
        simp [coevControllerFastRHS_def, x_c, y_c]
      rw [h0]; exact hasDerivAt_const t 0
    · have h0 : coevControllerSlowRHS ε (x_c t) (y_c t) = 0 := by
        simp [coevControllerSlowRHS_def, x_c, y_c]
      rw [h0]; exact hasDerivAt_const t 0
    · rcases Fin.eq_zero i with rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h0 : staticFastRHS Real.tanh α_r β_r A_r (X t) (Y t) 0 = 0 := by
          have hinput : staticFastInput (N := 1) α_r β_r A_r (X t) 0 =
              Real.artanh (1 / 2 : ℝ) := by
            simp only [staticFastInput_def, A_r, X, Finset.univ_unique, Fin.default_eq_zero,
              Finset.sum_singleton, Matrix.one_apply_eq, one_mul]
            dsimp [α_r, β_r]; ring
          rw [staticFastRHS_def, hinput, Real.tanh_artanh hmem_half]; dsimp [X, Y]; norm_num
        rw [h0]; exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : staticSlowRHS ε (X t) (Y t) 0 = 0 := by simp [staticSlowRHS_def, X, Y]
        rw [h0]; exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : coevPlantFastRHS Real.tanh α_p β_p A_p (x t) (y t) (a t) (x_c t) 0 = 0 := by
          simp [coevPlantFastRHS_def, coevPlantInput_def, staticFastInput_def, x, y, x_c]
        rw [h0]; exact hasDerivAt_const t 0
      · have h0 : staticSlowRHS ε (x t) (y t) 0 = 0 := by simp [staticSlowRHS_def, x, y]
        rw [h0]; exact hasDerivAt_const t 0
      · have h0 : τ_c * coevIdealLaw (coevTargetCoupling δ (x_c t)
            (forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) 0))
            (a t 0) = 0 := by
          simp only [coevIdealLaw_def, a, a_star, F₀, x_c, x, X]; ring
        rw [h0]; exact hasDerivAt_const t a_star
  · simp only [errorCoord_apply, X, x, sub_zero]; norm_num

/-- **Sign reversal in printed `\eqref{eq:ai2}` (`main.tex:737`)**:
At $\tau = 1$, $\lambda = 1$, $k = 1$, $e_{X_i} = 1$, $a_i = 0$, $x_c = 1$, and $x_c' = 0$, the
printed right-hand side $(a_i x_c' - \tau(-\lambda a_i x_c + k e_{X_i})) / x_c$ of `\eqref{eq:ai2}`
evaluates to $-1$, whereas the true product-rule derivative
$(\tau(-\lambda a_i x_c + k e_{X_i}) - a_i x_c') / x_c$ from `coevHebbian_direct_subst_identity`
evaluates to $1 \neq -1$ (via `coevHebbian_eq_ai2_sign_mismatch`). -/
theorem eq_ai2_sign_counterexample :
    let τ : ℝ := 1
    let lam : ℝ := 1
    let k : ℝ := 1
    let e_Xi : ℝ := 1
    let a_i : ℝ := 0
    let x_c : ℝ := 1
    let xc' : ℝ := 0
    let printedRHS : ℝ := (a_i * xc' - τ * (-lam * (a_i * x_c) + k * e_Xi)) / x_c
    let trueRHS : ℝ := (τ * (-lam * (a_i * x_c) + k * e_Xi) - a_i * xc') / x_c
    printedRHS = -1 ∧ trueRHS = 1 ∧ printedRHS = -trueRHS ∧ printedRHS ≠ trueRHS := by
  intro τ lam k e_Xi a_i x_c xc' printedRHS trueRHS
  have hm := coevHebbian_eq_ai2_sign_mismatch τ lam k e_Xi a_i x_c xc'
  refine ⟨by dsimp [printedRHS, τ, lam, k, e_Xi, a_i, x_c, xc']; norm_num,
    by dsimp [trueRHS, τ, lam, k, e_Xi, a_i, x_c, xc']; norm_num,
    hm.1,
    hm.2 (by dsimp [x_c]; exact one_ne_zero)
      (by dsimp [τ, lam, k, e_Xi, a_i, x_c, xc']; norm_num)⟩

end Papers.arxiv_2410_19857
