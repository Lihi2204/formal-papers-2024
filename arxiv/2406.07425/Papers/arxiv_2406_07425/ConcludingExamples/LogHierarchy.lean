module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v2), https://arxiv.org/abs/2406.07425v2, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.Defs

import Papers.arxiv_2406_07425.RecursionOperators.GeneralIntegro
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 Logarithmic Hierarchy and Multi-Potentialisation Link

This module formalizes equations (4.2)–(4.6) from Section 4 of `arXiv:2406.07425v2` under
standard Lean axioms:

- the four-parameter logarithmic second-order evolution equation (4.2),
  `sec4LogSecondOrderRHS`;
- its integro-differential recursion operator (4.3), `sec4LogRecursionOp`, verified via
  `sec4Log_isIntegroRecursionOp` on $\{p \in \mathbb{R}^3 \mid p_1 > 0,\ p_2 \ne 0\}$;
- its eight-term third-order hierarchy flow (4.4), `sec4LogThirdOrderRHS`,
  proved both via the closed-form primitive `sec4LogPrimitive`
  (`sec4Log_hierarchyFlow_applyWithPrimitive`, `sec4Log_hierarchyFlow_applyAt`) and as a
  third-order Lie-Bäcklund symmetry (`sec4Log_isLieBacklundSymmetry`), together with the
  non-degenerate witness `sec4Log_exp_witness` on $v(x) = e^x$;
- the specialization $c_3 = c_4 = c_5 = \alpha = 0$ yielding (4.5),
  `sec4SpecialThirdOrderRHS` (`sec4_special_eq_log_zero`), and its multi-potentialisation link
  (4.6) $\frac{v_{xx}}{v_x} = \frac{3}{2}\frac{u_{xxx}}{u_{xx}}$ to $u_t = -u_{xx}^3/u_{xxx}^2$
  (`sec4OriginalEq13RHS`), both in undifferentiated gauge-constant form
  `sec4_multiPotentialisation_link` and differentiated gauge-invariant form
  `sec4_multiPotentialisation_link_deriv`.

## Main declarations

- `Papers.arxiv_2406_07425.sec4LogSecondOrderRHS`,
  `Papers.arxiv_2406_07425.sec4LogRecursionOp`,
  `Papers.arxiv_2406_07425.sec4LogThirdOrderRHS`,
  `Papers.arxiv_2406_07425.sec4LogPrimitive`
- `Papers.arxiv_2406_07425.sec4Log_isIntegroRecursionOp`,
  `Papers.arxiv_2406_07425.sec4Log_isLieBacklundSymmetry`
- `Papers.arxiv_2406_07425.sec4Log_hierarchyFlow_applyWithPrimitive`,
  `Papers.arxiv_2406_07425.sec4Log_hierarchyFlow_applyAt`,
  `Papers.arxiv_2406_07425.sec4Log_exp_witness`
- `Papers.arxiv_2406_07425.sec4SpecialThirdOrderRHS`,
  `Papers.arxiv_2406_07425.sec4_special_eq_log_zero`,
  `Papers.arxiv_2406_07425.sec4OriginalEq13RHS`,
  `Papers.arxiv_2406_07425.sec4_multiPotentialisation_link`,
  `Papers.arxiv_2406_07425.sec4_multiPotentialisation_link_deriv`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 4 (lines 1075–1111):
  - `\label{L-Ex}` (4.2), eq. (4.3), and `\label{vt-27-g}` (4.4) (lines 1075–1097):
    `sec4LogSecondOrderRHS`, `sec4LogRecursionOp`, `sec4Log_isIntegroRecursionOp`,
    `sec4LogThirdOrderRHS`, `sec4LogPrimitive`, `sec4Log_isLieBacklundSymmetry`,
    `sec4Log_hierarchyFlow_applyWithPrimitive`, `sec4Log_hierarchyFlow_applyAt`,
    `sec4Log_exp_witness`
  - `\label{vt-27}` (4.5) and eq. (4.6) (lines 1098–1111): `sec4SpecialThirdOrderRHS`,
    `sec4_special_eq_log_zero`, `sec4OriginalEq13RHS`, `sec4_multiPotentialisation_link`,
    `sec4_multiPotentialisation_link_deriv`

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Private calculus and jet-derivative helpers -/

private theorem hasDerivAt_iteratedDeriv' {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_sq'' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * f') x := by
  convert hf.fun_pow 2 using 1
  simp only [Nat.cast_ofNat]
  ring

private theorem iteratedDeriv_two_eq_of_eventually' {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) :
    iteratedDeriv 2 f x = f'' := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv f =ᶠ[𝓝 x] f' := h1.mono fun s hs ↦ hs.deriv
  rw [heq.deriv_eq]
  exact h2.deriv

private theorem iteratedDeriv_three_eq_of_eventually' {f f' f'' : ℝ → ℝ} {f''' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s)
    (h2 : ∀ᶠ s in 𝓝 x, HasDerivAt f' (f'' s) s) (h3 : HasDerivAt f'' f''' x) :
    iteratedDeriv 3 f x = f''' := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have heq : iteratedDeriv 2 f =ᶠ[𝓝 x] f'' := by
    filter_upwards [eventually_eventually_nhds.mpr h1, h2] with s hs1 hs2
    exact iteratedDeriv_two_eq_of_eventually' hs1 hs2
  rw [heq.deriv_eq]
  exact h3.deriv

private theorem hasDerivAt_of_eq' {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  exact heq ▸ hd ▸ hf

/-! ### Equations (4.2)–(4.4): Logarithmic equation, recursion operator, and hierarchy -/

/-- Right-hand side of the four-parameter logarithmic second-order evolution equation (4.2):
$v_t = -\frac{v_x^2}{v_{xx}} + c_3 v + c_4 v_x \ln(v_x) + c_4 + c_5 v_x$. -/
noncomputable def sec4LogSecondOrderRHS (c₃ c₄ c₅ : ℝ) (v₀ v₁ v₂ : ℝ) : ℝ :=
  -v₁ ^ 2 / v₂ + c₃ * v₀ + c₄ * v₁ * Real.log v₁ + c₄ + c₅ * v₁

theorem sec4LogSecondOrderRHS_def (c₃ c₄ c₅ : ℝ) :
    sec4LogSecondOrderRHS c₃ c₄ c₅ =
      fun v₀ v₁ v₂ ↦ -v₁ ^ 2 / v₂ + c₃ * v₀ + c₄ * v₁ * Real.log v₁ + c₄ + c₅ * v₁ := by
  rfl

@[simp, grind =]
theorem sec4LogSecondOrderRHS_apply (c₃ c₄ c₅ v₀ v₁ v₂ : ℝ) :
    sec4LogSecondOrderRHS c₃ c₄ c₅ v₀ v₁ v₂ =
      -v₁ ^ 2 / v₂ + c₃ * v₀ + c₄ * v₁ * Real.log v₁ + c₄ + c₅ * v₁ := by
  rfl

/-- Integro-differential recursion operator $R[v]$ in (4.3) (`main.tex` line 1082):
$R[v] = \frac{27}{4}\left(\frac{v_x}{v_{xx}}\right) D_x - \frac{27}{4} + \frac{27 c_3}{4}
+ \alpha v_x D_x^{-1} \circ \frac{v_{xx}}{v_x^2}$. -/
noncomputable def sec4LogRecursionOp (α c₃ : ℝ) : IntegroDiffOp where
  g1 _v₀ v₁ v₂ := (27 / 4) * (v₁ / v₂)
  g0 _v₀ _v₁ _v₂ := -(27 / 4) + (27 * c₃) / 4
  symmFactor _v₀ v₁ _v₂ := α * v₁
  cosymmFactor _v₀ v₁ v₂ := v₂ / v₁ ^ 2

theorem sec4LogRecursionOp_def (α c₃ : ℝ) :
    sec4LogRecursionOp α c₃ =
      { g1 := fun _v₀ v₁ v₂ ↦ (27 / 4) * (v₁ / v₂)
        g0 := fun _v₀ _v₁ _v₂ ↦ -(27 / 4) + (27 * c₃) / 4
        symmFactor := fun _v₀ v₁ _v₂ ↦ α * v₁
        cosymmFactor := fun _v₀ v₁ v₂ ↦ v₂ / v₁ ^ 2 } := by
  rfl

@[simp, grind =]
theorem sec4LogRecursionOp_g1 (α c₃ : ℝ) :
    (sec4LogRecursionOp α c₃).g1 = fun _v₀ v₁ v₂ ↦ (27 / 4) * (v₁ / v₂) := by
  rfl

@[simp, grind =]
theorem sec4LogRecursionOp_g0 (α c₃ : ℝ) :
    (sec4LogRecursionOp α c₃).g0 = fun _v₀ _v₁ _v₂ ↦ -(27 / 4) + (27 * c₃) / 4 := by
  rfl

@[simp, grind =]
theorem sec4LogRecursionOp_symmFactor (α c₃ : ℝ) :
    (sec4LogRecursionOp α c₃).symmFactor = fun _v₀ v₁ _v₂ ↦ α * v₁ := by
  rfl

@[simp, grind =]
theorem sec4LogRecursionOp_cosymmFactor (α c₃ : ℝ) :
    (sec4LogRecursionOp α c₃).cosymmFactor = fun _v₀ v₁ v₂ ↦ v₂ / v₁ ^ 2 := by
  rfl

/-- Right-hand side of the eight-term third-order hierarchy equation (4.4):
$v_{t_1} = \frac{27}{4}\frac{v_x^3 v_{xxx}}{v_{xx}^3} - \frac{27}{4}\frac{v_x^2}{v_{xx}}
+ \alpha(c_3 - 1) x v_x + c_3\left(\frac{27 c_3}{4} - \frac{27}{4} - \alpha\right) v
+ \frac{27}{4}(c_4 + c_3 c_5) v_x + \left(\frac{27 c_3 c_4}{4} + \alpha c_5\right) v_x \ln(v_x)
+ \frac{\alpha c_4}{2} v_x \ln^2(v_x) + c_4\left(\frac{27}{4}(c_3 - 1) - \alpha\right)$. -/
noncomputable def sec4LogThirdOrderRHS (α c₃ c₄ c₅ : ℝ) (x v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂) +
    α * (c₃ - 1) * x * v₁ +
    c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v₀ +
    (27 / 4) * (c₄ + c₃ * c₅) * v₁ +
    (27 * c₃ * c₄ / 4 + α * c₅) * v₁ * Real.log v₁ +
    (α * c₄ / 2) * v₁ * Real.log v₁ ^ 2 +
    c₄ * ((27 / 4) * (c₃ - 1) - α)

theorem sec4LogThirdOrderRHS_def (α c₃ c₄ c₅ : ℝ) :
    sec4LogThirdOrderRHS α c₃ c₄ c₅ = fun x v₀ v₁ v₂ v₃ ↦
      (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂) +
        α * (c₃ - 1) * x * v₁ +
        c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v₀ +
        (27 / 4) * (c₄ + c₃ * c₅) * v₁ +
        (27 * c₃ * c₄ / 4 + α * c₅) * v₁ * Real.log v₁ +
        (α * c₄ / 2) * v₁ * Real.log v₁ ^ 2 +
        c₄ * ((27 / 4) * (c₃ - 1) - α) := by
  rfl

@[simp, grind =]
theorem sec4LogThirdOrderRHS_apply (α c₃ c₄ c₅ x v₀ v₁ v₂ v₃ : ℝ) :
    sec4LogThirdOrderRHS α c₃ c₄ c₅ x v₀ v₁ v₂ v₃ =
      (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂) +
        α * (c₃ - 1) * x * v₁ +
        c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v₀ +
        (27 / 4) * (c₄ + c₃ * c₅) * v₁ +
        (27 * c₃ * c₄ / 4 + α * c₅) * v₁ * Real.log v₁ +
        (α * c₄ / 2) * v₁ * Real.log v₁ ^ 2 +
        c₄ * ((27 / 4) * (c₃ - 1) - α) := by
  rfl

/-- Closed-form primitive $\sigma(x)$ for $D_x^{-1}\left(\frac{v_{xx}}{v_x^2} v_t\right)$ in
(4.3)–(4.4):
$\sigma(x) = (c_3 - 1) x - c_3 \frac{v(x)}{v'(x)} + \frac{c_4}{2}\ln^2(v'(x))
- \frac{c_4}{v'(x)} + c_5 \ln(v'(x))$. -/
noncomputable def sec4LogPrimitive (c₃ c₄ c₅ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (c₃ - 1) * x - c₃ * (v x / deriv v x) + (c₄ / 2) * Real.log (deriv v x) ^ 2 -
    c₄ / deriv v x + c₅ * Real.log (deriv v x)

theorem sec4LogPrimitive_def (c₃ c₄ c₅ : ℝ) (v : ℝ → ℝ) :
    sec4LogPrimitive c₃ c₄ c₅ v = fun x ↦
      (c₃ - 1) * x - c₃ * (v x / deriv v x) + (c₄ / 2) * Real.log (deriv v x) ^ 2 -
        c₄ / deriv v x + c₅ * Real.log (deriv v x) := by
  rfl

@[simp, grind =]
theorem sec4LogPrimitive_apply (c₃ c₄ c₅ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    sec4LogPrimitive c₃ c₄ c₅ v x =
      (c₃ - 1) * x - c₃ * (v x / deriv v x) + (c₄ / 2) * Real.log (deriv v x) ^ 2 -
        c₄ / deriv v x + c₅ * Real.log (deriv v x) := by
  rfl

/-! ### Private derivative helpers for `sec4LogSecondOrderRHS` -/

private noncomputable def logFlowD1 (c₃ c₄ c₅ : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -2 * deriv v s + deriv v s ^ 2 * iteratedDeriv 3 v s / iteratedDeriv 2 v s ^ 2 +
    c₃ * deriv v s + c₄ * iteratedDeriv 2 v s * Real.log (deriv v s) +
    (c₄ + c₅) * iteratedDeriv 2 v s

private noncomputable def logFlowD2 (c₃ c₄ c₅ : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -2 * iteratedDeriv 2 v s +
    (2 * deriv v s * iteratedDeriv 2 v s * iteratedDeriv 3 v s +
      deriv v s ^ 2 * iteratedDeriv 4 v s) / iteratedDeriv 2 v s ^ 2 -
    2 * deriv v s ^ 2 * iteratedDeriv 3 v s ^ 2 / iteratedDeriv 2 v s ^ 3 +
    c₃ * iteratedDeriv 2 v s +
    c₄ * iteratedDeriv 3 v s * Real.log (deriv v s) +
    c₄ * iteratedDeriv 2 v s ^ 2 / deriv v s +
    (c₄ + c₅) * iteratedDeriv 3 v s

private theorem sec4LogSecondOrderRHS_partials {c₃ c₄ c₅ v₀ v₁ v₂ : ℝ}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    partialU (sec4LogSecondOrderRHS c₃ c₄ c₅) v₀ v₁ v₂ = c₃ ∧
      partialUx (sec4LogSecondOrderRHS c₃ c₄ c₅) v₀ v₁ v₂ =
        -2 * v₁ / v₂ + c₄ * Real.log v₁ + c₄ + c₅ ∧
      partialUxx (sec4LogSecondOrderRHS c₃ c₄ c₅) v₀ v₁ v₂ = v₁ ^ 2 / v₂ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [partialU_apply]
    have hd := (((hasDerivAt_id' v₀).const_mul c₃).const_add (-v₁ ^ 2 / v₂)).add_const
      (c₄ * v₁ * Real.log v₁ + c₄ + c₅ * v₁)
    exact (hasDerivAt_of_eq' hd (fun w ↦ by simp only [sec4LogSecondOrderRHS_apply]; ring)
      (by ring)).deriv
  · rw [partialUx_apply]
    have ha := (hasDerivAt_sq'' (hasDerivAt_id' v₁)).fun_neg.div_const v₂
    have hb := ((hasDerivAt_id' v₁).const_mul c₄).fun_mul ((hasDerivAt_id' v₁).log hv₁)
    have hc := (hasDerivAt_id' v₁).const_mul c₅
    exact (hasDerivAt_of_eq' ((((ha.add_const (c₃ * v₀)).fun_add hb).add_const c₄).fun_add hc)
      (fun w ↦ by simp only [sec4LogSecondOrderRHS_apply])
      (by field_simp [hv₁, hv₂]; ring)).deriv
  · rw [partialUxx_apply]
    have hd := (hasDerivAt_const v₂ (-v₁ ^ 2)).fun_div (hasDerivAt_id' v₂) hv₂
    exact (hasDerivAt_of_eq' (hd.add_const (c₃ * v₀ + c₄ * v₁ * Real.log v₁ + c₄ + c₅ * v₁))
      (fun w ↦ by simp only [sec4LogSecondOrderRHS_apply]; ring)
      (by field_simp [hv₂]; ring)).deriv

private theorem sec4Log_evalSecondOrder_hasDeriv1 {c₃ c₄ c₅ s : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hv₁ : deriv v s ≠ 0) (hv₂ : iteratedDeriv 2 v s ≠ 0) :
    HasDerivAt (evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) v)
      (logFlowD1 c₃ c₄ c₅ v s) s := by
  have hv₀ : HasDerivAt v (deriv v s) s := by
    have h := hasDerivAt_iteratedDeriv' 0 hv (by norm_num) s; simpa using h
  have hv₁d : HasDerivAt (deriv v) (iteratedDeriv 2 v s) s := by
    have h := hasDerivAt_iteratedDeriv' 1 hv (by norm_num) s; simpa using h
  have hv₂d : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v s) s :=
    hasDerivAt_iteratedDeriv' 2 hv (by norm_num) s
  have ha := (hasDerivAt_sq'' hv₁d).fun_neg.fun_div hv₂d hv₂
  have hb := hv₀.const_mul c₃
  have hc := (hv₁d.const_mul c₄).fun_mul (hv₁d.log hv₁)
  have hd := hv₁d.const_mul c₅
  exact hasDerivAt_of_eq' ((((ha.fun_add hb).fun_add hc).add_const c₄).fun_add hd)
    (fun _ ↦ by simp only [evalSecondOrder_apply, sec4LogSecondOrderRHS_apply])
    (by dsimp [logFlowD1]; field_simp [hv₁, hv₂]; ring)

private theorem sec4Log_evalSecondOrder_hasDeriv2 {c₃ c₄ c₅ s : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 4 v) (hv₁ : deriv v s ≠ 0) (hv₂ : iteratedDeriv 2 v s ≠ 0) :
    HasDerivAt (logFlowD1 c₃ c₄ c₅ v) (logFlowD2 c₃ c₄ c₅ v s) s := by
  have hv₁d : HasDerivAt (deriv v) (iteratedDeriv 2 v s) s := by
    have h := hasDerivAt_iteratedDeriv' 1 hv (by norm_num) s; simpa using h
  have hv₂d : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v s) s :=
    hasDerivAt_iteratedDeriv' 2 hv (by norm_num) s
  have hv₃d : HasDerivAt (iteratedDeriv 3 v) (iteratedDeriv 4 v s) s :=
    hasDerivAt_iteratedDeriv' 3 hv (by norm_num) s
  have h1 := hv₁d.const_mul (-2)
  have h2 := ((hasDerivAt_sq'' hv₁d).fun_mul hv₃d).fun_div (hasDerivAt_sq'' hv₂d)
    (pow_ne_zero 2 hv₂)
  have h3 := hv₁d.const_mul c₃
  have h4 := (hv₂d.const_mul c₄).fun_mul (hv₁d.log hv₁)
  have h5 := hv₂d.const_mul (c₄ + c₅)
  exact hasDerivAt_of_eq' ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5)
    (fun _ ↦ rfl) (by dsimp [logFlowD2]; field_simp [hv₁, hv₂]; ring)

/-! ### Recursion operator and Lie-Bäcklund symmetry verification -/

/-- The four-parameter logarithmic equation (4.2) admits the integro-differential operator (4.3)
as a recursion operator on the open jet domain $\{p \in \mathbb{R}^3 \mid p_1 > 0,\ p_2 \ne 0\}$
(`main.tex` lines 1075–1084). -/
theorem sec4Log_isIntegroRecursionOp (α c₃ c₄ c₅ : ℝ) :
    IsIntegroRecursionOpOn (sec4LogSecondOrderRHS c₃ c₄ c₅) (sec4LogRecursionOp α c₃)
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.2 ≠ 0} := by
  let F := sec4LogSecondOrderRHS c₃ c₄ c₅
  let R := sec4LogRecursionOp α c₃
  let U : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.2 ≠ 0}
  refine isIntegroRecursionOpOn_of_components F R U ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hlog : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ Real.log q.2.1) p :=
      contDiffAt_snd.fst.log hp.1.ne'
    have hp2 : p.2.2 ≠ 0 := hp.2
    simp only [F, sec4LogSecondOrderRHS_apply]
    fun_prop (disch := assumption)
  · intro p hp
    have hp2 : p.2.2 ≠ 0 := hp.2
    simp only [R, sec4LogRecursionOp_g1]
    fun_prop (disch := assumption)
  · intro p _
    simp only [R, sec4LogRecursionOp_g0]
    exact contDiffAt_const
  · intro p _
    simp only [R, sec4LogRecursionOp_symmFactor]
    fun_prop
  · intro p hp
    have hp1sq : p.2.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp.1.ne'
    simp only [R, sec4LogRecursionOp_cosymmFactor]
    fun_prop (disch := assumption)
  · intro u hu x hxU
    have hu1_pos : 0 < deriv u x := hxU.1
    have hu1 : deriv u x ≠ 0 := hu1_pos.ne'
    have hu2 : iteratedDeriv 2 u x ≠ 0 := hxU.2
    let u₁ := deriv u
    let u₂ := iteratedDeriv 2 u
    let u₃ := iteratedDeriv 3 u
    let u₄ := iteratedDeriv 4 u
    have hu₁d : ∀ s, HasDerivAt u₁ (u₂ s) s := fun s ↦ by
      have h := hasDerivAt_iteratedDeriv' 1 hu (by norm_num) s; simpa [u₁, u₂] using h
    have hu₂d : ∀ s, HasDerivAt u₂ (u₃ s) s := fun s ↦
      hasDerivAt_iteratedDeriv' 2 hu (by norm_num) s
    have hu₃d : ∀ s, HasDerivAt u₃ (u₄ s) s := fun s ↦
      hasDerivAt_iteratedDeriv' 3 hu (by norm_num) s
    have hu1_ev : ∀ᶠ s in 𝓝 x, u₁ s ≠ 0 := (hu₁d x).continuousAt.eventually (isOpen_ne.mem_nhds hu1)
    have hu2_ev : ∀ᶠ s in 𝓝 x, u₂ s ≠ 0 := (hu₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hu2)
    have hF1_ev : ∀ᶠ s in 𝓝 x,
        HasDerivAt (evalSecondOrder F u) (logFlowD1 c₃ c₄ c₅ u s) s := by
      filter_upwards [hu1_ev, hu2_ev] with s hs1 hs2
      exact sec4Log_evalSecondOrder_hasDeriv1 (hu.of_le (by norm_num)) hs1 hs2
    have hF2_ev : ∀ᶠ s in 𝓝 x,
        HasDerivAt (logFlowD1 c₃ c₄ c₅ u) (logFlowD2 c₃ c₄ c₅ u s) s := by
      filter_upwards [hu1_ev, hu2_ev] with s hs1 hs2
      exact sec4Log_evalSecondOrder_hasDeriv2 hu hs1 hs2
    have hdF1 : deriv (evalSecondOrder F u) x = logFlowD1 c₃ c₄ c₅ u x :=
      (hF1_ev.self_of_nhds).deriv
    have hdF2 : iteratedDeriv 2 (evalSecondOrder F u) x = logFlowD2 c₃ c₄ c₅ u x :=
      iteratedDeriv_two_eq_of_eventually' hF1_ev hF2_ev.self_of_nhds
    have hFp_ev : ∀ᶠ s in 𝓝 x,
        partialU F (u s) (u₁ s) (u₂ s) = c₃ ∧
        partialUx F (u s) (u₁ s) (u₂ s) = -2 * u₁ s / u₂ s + c₄ * Real.log (u₁ s) + c₄ + c₅ ∧
        partialUxx F (u s) (u₁ s) (u₂ s) = u₁ s ^ 2 / u₂ s ^ 2 := by
      filter_upwards [hu1_ev, hu2_ev] with s hs1 hs2
      exact sec4LogSecondOrderRHS_partials hs1 hs2
    have hFu_val : partialU F (u x) (u₁ x) (u₂ x) = c₃ := hFp_ev.self_of_nhds.1
    have hFux_val : partialUx F (u x) (u₁ x) (u₂ x) =
        -2 * u₁ x / u₂ x + c₄ * Real.log (u₁ x) + c₄ + c₅ := hFp_ev.self_of_nhds.2.1
    have hFuxx_val : partialUxx F (u x) (u₁ x) (u₂ x) = u₁ x ^ 2 / u₂ x ^ 2 :=
      hFp_ev.self_of_nhds.2.2
    have hdFu : deriv (fun s ↦ partialU F (u s) (u₁ s) (u₂ s)) x = 0 := by
      have heq : (fun s ↦ partialU F (u s) (u₁ s) (u₂ s)) =ᶠ[𝓝 x] fun _ ↦ c₃ :=
        hFp_ev.mono fun s hs ↦ hs.1
      rw [heq.deriv_eq, deriv_const]
    have hdFux : deriv (fun s ↦ partialUx F (u s) (u₁ s) (u₂ s)) x =
        -2 * (u₂ x ^ 2 - u₁ x * u₃ x) / u₂ x ^ 2 + c₄ * (u₂ x / u₁ x) := by
      have heq : (fun s ↦ partialUx F (u s) (u₁ s) (u₂ s)) =ᶠ[𝓝 x]
          fun s ↦ -2 * u₁ s / u₂ s + c₄ * Real.log (u₁ s) + c₄ + c₅ :=
        hFp_ev.mono fun s hs ↦ hs.2.1
      have hd := ((((hu₁d x).const_mul (-2)).fun_div (hu₂d x) hu2).fun_add
        (((hu₁d x).log hu1).const_mul c₄)).add_const (c₄ + c₅)
      rw [heq.deriv_eq]
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by ring) (by field_simp [hu1, hu2]; ring)).deriv
    have hdFuxx : deriv (fun s ↦ partialUxx F (u s) (u₁ s) (u₂ s)) x =
        2 * u₁ x * (u₂ x ^ 2 - u₁ x * u₃ x) / u₂ x ^ 3 := by
      have heq : (fun s ↦ partialUxx F (u s) (u₁ s) (u₂ s)) =ᶠ[𝓝 x]
          fun s ↦ u₁ s ^ 2 / u₂ s ^ 2 := hFp_ev.mono fun s hs ↦ hs.2.2
      have hd := (hasDerivAt_sq'' (hu₁d x)).fun_div (hasDerivAt_sq'' (hu₂d x))
        (pow_ne_zero 2 hu2)
      rw [heq.deriv_eq]
      exact (hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by field_simp [hu2])).deriv
    -- Derivatives and partials of R.g1
    let g1D1 : ℝ → ℝ := fun s ↦ (27 / 4) * (u₂ s ^ 2 - u₁ s * u₃ s) / u₂ s ^ 2
    have hg1_d1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalSecondOrder R.g1 u) (g1D1 s) s := by
      filter_upwards [hu2_ev] with s hs2
      have hd := ((hu₁d s).fun_div (hu₂d s) hs2).const_mul (27 / 4 : ℝ)
      exact hasDerivAt_of_eq' hd
        (fun _ ↦ by simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_g1]; rfl)
        (by dsimp [g1D1]; field_simp [hs2])
    have hg1_d2 : HasDerivAt g1D1 _ x :=
      ((((hasDerivAt_sq'' (hu₂d x)).fun_sub ((hu₁d x).fun_mul (hu₃d x))).const_mul
        (27 / 4 : ℝ)).fun_div (hasDerivAt_sq'' (hu₂d x)) (pow_ne_zero 2 hu2))
    have hdg1_1 : deriv (evalSecondOrder R.g1 u) x = g1D1 x := (hg1_d1_ev.self_of_nhds).deriv
    have hdg1_2 : iteratedDeriv 2 (evalSecondOrder R.g1 u) x = _ :=
      iteratedDeriv_two_eq_of_eventually' hg1_d1_ev hg1_d2
    have hg1p0 : partialU R.g1 (u x) (u₁ x) (u₂ x) = 0 := by
      simp [partialU_apply, R, sec4LogRecursionOp_g1]
    have hg1p1 : partialUx R.g1 (u x) (u₁ x) (u₂ x) = (27 / 4) / u₂ x := by
      rw [partialUx_apply]
      have hd := ((hasDerivAt_id' (u₁ x)).div_const (u₂ x)).const_mul (27 / 4 : ℝ)
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by simp only [R, sec4LogRecursionOp_g1])
        (by ring)).deriv
    have hg1p2 : partialUxx R.g1 (u x) (u₁ x) (u₂ x) = -(27 / 4) * (u₁ x / u₂ x ^ 2) := by
      rw [partialUxx_apply]
      have hd := ((hasDerivAt_const (u₂ x) (u₁ x)).fun_div (hasDerivAt_id' (u₂ x)) hu2).const_mul
        (27 / 4 : ℝ)
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by simp only [R, sec4LogRecursionOp_g1])
        (by field_simp [hu2]; ring)).deriv
    -- Derivatives and partials of R.g0 (constant)
    have hdg0_1 : deriv (evalSecondOrder R.g0 u) x = 0 := by
      have hfn : evalSecondOrder R.g0 u = fun _ ↦ -(27 / 4) + (27 * c₃) / 4 := funext fun _ ↦ by
        simp [evalSecondOrder_apply, R, sec4LogRecursionOp_g0]
      rw [hfn, deriv_const]
    have hdg0_2 : iteratedDeriv 2 (evalSecondOrder R.g0 u) x = 0 := by
      have hfn : evalSecondOrder R.g0 u = fun _ ↦ -(27 / 4) + (27 * c₃) / 4 := funext fun _ ↦ by
        simp [evalSecondOrder_apply, R, sec4LogRecursionOp_g0]
      simp [hfn, iteratedDeriv_const]
    have hdtg0 : dtAlongFlow2 F R.g0 u x = 0 := by
      simp [dtAlongFlow2_apply, partialU_apply, partialUx_apply, partialUxx_apply, R,
        sec4LogRecursionOp_g0]
    -- Partials and derivatives for R.symmFactor
    have hIp0 : partialU R.symmFactor (u x) (u₁ x) (u₂ x) = 0 := by
      simp [partialU_apply, R, sec4LogRecursionOp_symmFactor]
    have hIp1 : partialUx R.symmFactor (u x) (u₁ x) (u₂ x) = α := by
      rw [partialUx_apply]
      have hd := (hasDerivAt_id' (u₁ x)).const_mul α
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by simp only [R, sec4LogRecursionOp_symmFactor])
        (by ring)).deriv
    have hIp2 : partialUxx R.symmFactor (u x) (u₁ x) (u₂ x) = 0 := by
      simp [partialUxx_apply, R, sec4LogRecursionOp_symmFactor]
    have hdI1 : deriv (evalSecondOrder R.symmFactor u) x = α * u₂ x := by
      have hd := (hu₁d x).const_mul α
      exact (hasDerivAt_of_eq' hd
        (fun _ ↦ by simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_symmFactor]; rfl)
        rfl).deriv
    have hdI2 : iteratedDeriv 2 (evalSecondOrder R.symmFactor u) x = α * u₃ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hfn : deriv (evalSecondOrder R.symmFactor u) = fun s ↦ α * u₂ s := funext fun s ↦ by
        exact (hasDerivAt_of_eq' ((hu₁d s).const_mul α)
          (fun _ ↦ by simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_symmFactor]; rfl)
          rfl).deriv
      rw [hfn]
      exact ((hu₂d x).const_mul α).deriv
    -- Partials of R.cosymmFactor
    have hLp0 : partialU R.cosymmFactor (u x) (u₁ x) (u₂ x) = 0 := by
      simp [partialU_apply, R, sec4LogRecursionOp_cosymmFactor]
    have hLp1 : partialUx R.cosymmFactor (u x) (u₁ x) (u₂ x) = -2 * u₂ x / u₁ x ^ 3 := by
      rw [partialUx_apply]
      have hu1' : u₁ x ≠ 0 := hu1
      have hd := (hasDerivAt_const (u₁ x) (u₂ x)).fun_div (hasDerivAt_sq'' (hasDerivAt_id' (u₁ x)))
        (pow_ne_zero 2 hu1')
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by simp only [R, sec4LogRecursionOp_cosymmFactor])
        (by field_simp [hu1']; ring)).deriv
    have hLp2 : partialUxx R.cosymmFactor (u x) (u₁ x) (u₂ x) = 1 / u₁ x ^ 2 := by
      rw [partialUxx_apply]
      have hd := (hasDerivAt_id' (u₂ x)).div_const (u₁ x ^ 2)
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by simp only [R, sec4LogRecursionOp_cosymmFactor])
        (by ring)).deriv
    -- Composite derivatives in integroCommCoeff0 and integroCosymmResidual
    have hdIL : deriv (fun y ↦ evalSecondOrder R.symmFactor u y *
        evalSecondOrder R.cosymmFactor u y) x = α * (u₃ x * u₁ x - u₂ x ^ 2) / u₁ x ^ 2 := by
      have heq : (fun y ↦ evalSecondOrder R.symmFactor u y *
          evalSecondOrder R.cosymmFactor u y) =ᶠ[𝓝 x] fun y ↦ α * u₂ y / u₁ y := by
        filter_upwards [hu1_ev] with s hs1
        dsimp only [u₁, u₂] at hs1 ⊢
        simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_symmFactor,
          sec4LogRecursionOp_cosymmFactor]
        field_simp [hs1]
      have hd := ((hu₂d x).const_mul α).fun_div (hu₁d x) hu1
      rw [heq.deriv_eq]
      exact (hasDerivAt_of_eq' hd (fun _ ↦ by ring) (by field_simp [hu1])).deriv
    have hd2_LFuxx : iteratedDeriv 2 (fun y ↦ evalSecondOrder R.cosymmFactor u y *
        partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) x =
        (2 * u₃ x ^ 2 - u₂ x * u₄ x) / u₂ x ^ 3 := by
      have heq : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[𝓝 x] fun y ↦ 1 / u₂ y := by
        filter_upwards [hu1_ev, hu2_ev, hFp_ev] with s hs1 hs2 hfp
        dsimp only [u₁, u₂] at hs1 hs2 hfp ⊢
        simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_cosymmFactor]
        rw [hfp.2.2]
        field_simp [hs1, hs2]
      have hd1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (fun y ↦ 1 / u₂ y) (-u₃ s / u₂ s ^ 2) s := by
        filter_upwards [hu2_ev] with s hs2
        have hd := (hasDerivAt_const s (1 : ℝ)).fun_div (hu₂d s) hs2
        exact hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by field_simp [hs2]; ring)
      have hd2 : HasDerivAt (fun s ↦ -u₃ s / u₂ s ^ 2)
          ((2 * u₃ x ^ 2 - u₂ x * u₄ x) / u₂ x ^ 3) x := by
        have hd := ((hu₃d x).fun_neg).fun_div (hasDerivAt_sq'' (hu₂d x)) (pow_ne_zero 2 hu2)
        exact hasDerivAt_of_eq' hd (fun _ ↦ by ring) (by field_simp [hu2]; ring)
      rw [heq.iteratedDeriv_eq 2]
      exact iteratedDeriv_two_eq_of_eventually' hd1_ev hd2
    have hd_LFux := by
      have heq : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
          partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[𝓝 x]
          fun y ↦ -2 / u₁ y + (c₄ * Real.log (u₁ y) + (c₄ + c₅)) * (u₂ y / u₁ y ^ 2) := by
        filter_upwards [hu1_ev, hu2_ev, hFp_ev] with s hs1 hs2 hfp
        dsimp only [u₁, u₂] at hs1 hs2 hfp ⊢
        simp only [evalSecondOrder_apply, R, sec4LogRecursionOp_cosymmFactor]
        rw [hfp.2.1]
        field_simp [hs1, hs2]
        ring
      have hA := (hasDerivAt_const x (-2 : ℝ)).fun_div (hu₁d x) hu1
      have hB := (((((hu₁d x).log hu1).const_mul c₄).add_const (c₄ + c₅)).fun_mul
        ((hu₂d x).fun_div (hasDerivAt_sq'' (hu₁d x)) (pow_ne_zero 2 hu1)))
      have hd := (hA.fun_add hB).deriv
      rw [← heq.deriv_eq] at hd
      exact hd
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [diffCommCoeff2_apply, hFuxx_val, hdg1_1, hdFuxx]
      simp only [R, evalSecondOrder_apply, sec4LogRecursionOp_g1, g1D1, u₁, u₂, u₃]
      field_simp [hu2]; ring
    · rw [diffCommCoeff1_apply, dtAlongFlow2_apply, hFux_val, hFuxx_val, hdg1_1, hdg1_2, hdg0_1,
        hdFux, hg1p0, hg1p1, hg1p2, hdF1, hdF2]
      simp only [R, evalSecondOrder_apply, sec4LogRecursionOp_g1, g1D1, logFlowD1, logFlowD2,
        u₁, u₂, u₃, u₄]
      field_simp [hu1, hu2]; ring
    · rw [integroCommCoeff0_apply, diffCommCoeff0_apply, hFux_val, hFuxx_val, hdg0_1, hdg0_2,
        hdFu, hdtg0, hdIL, hdFuxx]
      simp only [R, evalSecondOrder_apply, sec4LogRecursionOp_g1, sec4LogRecursionOp_symmFactor,
        sec4LogRecursionOp_cosymmFactor, u₁, u₂, u₃]
      field_simp [hu1, hu2]; ring
    · rw [integroSymmResidual_apply, dtAlongFlow2_apply, frechetDeriv2_apply, hIp0, hIp1, hIp2,
        hFu_val, hFux_val, hFuxx_val, hdF1, hdI1, hdI2]
      simp only [R, evalSecondOrder_apply, sec4LogRecursionOp_symmFactor, logFlowD1, u₁, u₂, u₃]
      field_simp [hu2]; ring
    · rw [integroCosymmResidual_apply, dtAlongFlow2_apply, hLp0, hLp1, hLp2, hdF1, hdF2,
        hd2_LFuxx, hd_LFux, hFu_val]
      simp only [R, evalSecondOrder_apply, sec4LogRecursionOp_cosymmFactor, logFlowD1, logFlowD2,
        u₁, u₂, u₃, u₄]
      field_simp [hu1, hu2]; ring

/-- The eight-term third-order hierarchy equation (4.4) is a third-order
Lie-Bäcklund symmetry of the logarithmic second-order equation (4.2) on the
jet domain $\{p \in \mathbb{R}^4 \mid p_{2,1} > 0,\ p_{2,2} \ne 0\}$ (`main.tex` lines
1075–1097). -/
theorem sec4Log_isLieBacklundSymmetry (α c₃ c₄ c₅ : ℝ) :
    IsLieBacklundSymmetryOn (sec4LogSecondOrderRHS c₃ c₄ c₅)
      (sec4LogThirdOrderRHS α c₃ c₄ c₅)
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} := by
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x hxU
  have hv1_pos : 0 < deriv v x := hxU.1
  have hv1 : deriv v x ≠ 0 := hv1_pos.ne'
  have hv2 : iteratedDeriv 2 v x ≠ 0 := hxU.2
  let F := sec4LogSecondOrderRHS c₃ c₄ c₅
  let η := sec4LogThirdOrderRHS α c₃ c₄ c₅
  let v₁f := deriv v
  let v₂f := iteratedDeriv 2 v
  let v₃f := iteratedDeriv 3 v
  let v₄f := iteratedDeriv 4 v
  let v₅f := iteratedDeriv 5 v
  have hv₀d : ∀ s, HasDerivAt v (v₁f s) s := fun s ↦ by
    have h := hasDerivAt_iteratedDeriv' 0 hv (by norm_num) s; simpa [v₁f] using h
  have hv₁d : ∀ s, HasDerivAt v₁f (v₂f s) s := fun s ↦ by
    have h := hasDerivAt_iteratedDeriv' 1 hv (by norm_num) s; simpa [v₁f, v₂f] using h
  have hv₂d : ∀ s, HasDerivAt v₂f (v₃f s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 2 hv (by norm_num) s
  have hv₃d : ∀ s, HasDerivAt v₃f (v₄f s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 3 hv (by norm_num) s
  have hv₄d : ∀ s, HasDerivAt v₄f (v₅f s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 4 hv (by norm_num) s
  have hv1_ev : ∀ᶠ s in 𝓝 x, v₁f s ≠ 0 := (hv₁d x).continuousAt.eventually (isOpen_ne.mem_nhds hv1)
  have hv2_ev : ∀ᶠ s in 𝓝 x, v₂f s ≠ 0 := (hv₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hv2)
  have hF1_ev : ∀ᶠ s in 𝓝 x,
      HasDerivAt (evalSecondOrder F v) (logFlowD1 c₃ c₄ c₅ v s) s := by
    filter_upwards [hv1_ev, hv2_ev] with s hs1 hs2
    exact sec4Log_evalSecondOrder_hasDeriv1 (hv.of_le (by norm_num)) hs1 hs2
  have hF2_ev : ∀ᶠ s in 𝓝 x,
      HasDerivAt (logFlowD1 c₃ c₄ c₅ v) (logFlowD2 c₃ c₄ c₅ v s) s := by
    filter_upwards [hv1_ev, hv2_ev] with s hs1 hs2
    exact sec4Log_evalSecondOrder_hasDeriv2 (hv.of_le (by norm_num)) hs1 hs2
  have hF3 := by
    have hA := (hv₂d x).const_mul (-2)
    have hB := (((((hv₁d x).const_mul 2).fun_mul (hv₂d x)).fun_mul (hv₃d x)).fun_add
      ((hasDerivAt_sq'' (hv₁d x)).fun_mul (hv₄d x))).fun_div
      (hasDerivAt_sq'' (hv₂d x)) (pow_ne_zero 2 hv2)
    have hC := (((hasDerivAt_sq'' (hv₁d x)).const_mul 2).fun_mul
      (hasDerivAt_sq'' (hv₃d x))).fun_div ((hv₂d x).fun_pow 3) (pow_ne_zero 3 hv2)
    have hD := (hv₂d x).const_mul c₃
    have hE := ((hv₃d x).const_mul c₄).fun_mul ((hv₁d x).log hv1)
    have hG := ((hasDerivAt_sq'' (hv₂d x)).const_mul c₄).fun_div (hv₁d x) hv1
    have hH := (hv₃d x).const_mul (c₄ + c₅)
    exact hasDerivAt_of_eq'
      ((((((hA.fun_add hB).fun_sub hC).fun_add hD).fun_add hE).fun_add hG).fun_add hH)
      (fun s ↦ (rfl : _ = logFlowD2 c₃ c₄ c₅ v s)) rfl
  have hdF1 : deriv (evalSecondOrder F v) x = logFlowD1 c₃ c₄ c₅ v x :=
    (hF1_ev.self_of_nhds).deriv
  have hdF2 : iteratedDeriv 2 (evalSecondOrder F v) x = logFlowD2 c₃ c₄ c₅ v x :=
    iteratedDeriv_two_eq_of_eventually' hF1_ev hF2_ev.self_of_nhds
  have hdF3 : iteratedDeriv 3 (evalSecondOrder F v) x = _ :=
    iteratedDeriv_three_eq_of_eventually' hF1_ev hF2_ev hF3
  have hFp := sec4LogSecondOrderRHS_partials (c₃ := c₃) (c₄ := c₄) (c₅ := c₅)
    (v₀ := v x) hv1 hv2
  -- Split `evalThirdOrder η v` into the rational leading part and the linear/log tail
  let A₁ : ℝ → ℝ := fun s ↦ (27 / 4) * (v₁f s ^ 3 * v₂f s * v₄f s +
    4 * v₁f s ^ 2 * v₂f s ^ 2 * v₃f s - 3 * v₁f s ^ 3 * v₃f s ^ 2 -
    2 * v₁f s * v₂f s ^ 4) / v₂f s ^ 4
  let B₁ : ℝ → ℝ := fun s ↦ α * (c₃ - 1) * (v₁f s + s * v₂f s) +
    c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v₁f s +
    (27 / 4) * (c₄ + c₃ * c₅) * v₂f s +
    (27 * c₃ * c₄ / 4 + α * c₅) * (v₂f s * Real.log (v₁f s) + v₂f s) +
    (α * c₄ / 2) * (v₂f s * Real.log (v₁f s) ^ 2 + 2 * v₂f s * Real.log (v₁f s))
  have hη_d1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalThirdOrder η v) (A₁ s + B₁ s) s := by
    filter_upwards [hv1_ev, hv2_ev] with s hs1 hs2
    have hA_d : HasDerivAt (fun t ↦ (27 / 4) * (v₁f t ^ 3 * v₃f t / v₂f t ^ 3) -
        (27 / 4) * (v₁f t ^ 2 / v₂f t)) (A₁ s) s := by
      have ha := ((((hv₁d s).fun_pow 3).fun_mul (hv₃d s)).fun_div ((hv₂d s).fun_pow 3)
        (pow_ne_zero 3 hs2)).const_mul (27 / 4 : ℝ)
      have hb := ((hasDerivAt_sq'' (hv₁d s)).fun_div (hv₂d s) hs2).const_mul (27 / 4 : ℝ)
      exact hasDerivAt_of_eq' (ha.fun_sub hb) (fun _ ↦ rfl)
        (by dsimp [A₁]; field_simp [hs2]; ring)
    have hB_d : HasDerivAt (fun t ↦ α * (c₃ - 1) * t * v₁f t +
        c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v t +
        (27 / 4) * (c₄ + c₃ * c₅) * v₁f t +
        (27 * c₃ * c₄ / 4 + α * c₅) * v₁f t * Real.log (v₁f t) +
        (α * c₄ / 2) * v₁f t * Real.log (v₁f t) ^ 2 +
        c₄ * ((27 / 4) * (c₃ - 1) - α)) (B₁ s) s := by
      have h1 := (((hasDerivAt_id' s).const_mul (α * (c₃ - 1))).fun_mul (hv₁d s))
      have h2 := (hv₀d s).const_mul (c₃ * (27 * c₃ / 4 - 27 / 4 - α))
      have h3 := (hv₁d s).const_mul ((27 / 4) * (c₄ + c₃ * c₅))
      have h4 := ((hv₁d s).const_mul (27 * c₃ * c₄ / 4 + α * c₅)).fun_mul ((hv₁d s).log hs1)
      have h5 := ((hv₁d s).const_mul (α * c₄ / 2)).fun_mul (hasDerivAt_sq'' ((hv₁d s).log hs1))
      exact hasDerivAt_of_eq'
        (((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).add_const
          (c₄ * ((27 / 4) * (c₃ - 1) - α)))
        (fun _ ↦ by ring) (by dsimp [B₁]; field_simp [hs1])
    exact hasDerivAt_of_eq' (hA_d.fun_add hB_d)
      (fun _ ↦ by simp only [evalThirdOrder_apply, η, sec4LogThirdOrderRHS_apply]; ring) rfl
  have hA1_d : HasDerivAt A₁ _ x :=
    hasDerivAt_of_eq'
      ((((((((((hv₁d x).fun_pow 3).fun_mul (hv₂d x)).fun_mul (hv₄d x)).fun_add
        (((((hv₁d x).fun_pow 2).const_mul 4).fun_mul (hasDerivAt_sq'' (hv₂d x))).fun_mul
          (hv₃d x))).fun_sub
        ((((hv₁d x).fun_pow 3).const_mul 3).fun_mul (hasDerivAt_sq'' (hv₃d x)))).fun_sub
        (((hv₁d x).const_mul 2).fun_mul ((hv₂d x).fun_pow 4))).const_mul (27 / 4 : ℝ)).fun_div
        ((hv₂d x).fun_pow 4) (pow_ne_zero 4 hv2)))
      (fun _ ↦ rfl) rfl
  have hB1_d : HasDerivAt B₁ _ x :=
    let h1 := ((hv₁d x).fun_add ((hasDerivAt_id' x).fun_mul (hv₂d x))).const_mul (α * (c₃ - 1))
    let h2 := (hv₁d x).const_mul (c₃ * (27 * c₃ / 4 - 27 / 4 - α))
    let h3 := (hv₂d x).const_mul ((27 / 4) * (c₄ + c₃ * c₅))
    let h4 := (((hv₂d x).fun_mul ((hv₁d x).log hv1)).fun_add (hv₂d x)).const_mul
      (27 * c₃ * c₄ / 4 + α * c₅)
    let h5 := (((hv₂d x).fun_mul (hasDerivAt_sq'' ((hv₁d x).log hv1))).fun_add
      (((hv₂d x).const_mul 2).fun_mul ((hv₁d x).log hv1))).const_mul (α * c₄ / 2)
    hasDerivAt_of_eq' ((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5)
      (fun _ ↦ rfl) rfl
  have hdη1 : deriv (evalThirdOrder η v) x = A₁ x + B₁ x := (hη_d1_ev.self_of_nhds).deriv
  have hdη2 : iteratedDeriv 2 (evalThirdOrder η v) x = _ :=
    iteratedDeriv_two_eq_of_eventually' hη_d1_ev (hA1_d.fun_add hB1_d)
  -- Partial derivatives of η at (x, v x, v₁f x, v₂f x, v₃f x)
  have hv1' : v₁f x ≠ 0 := hv1
  have hv2' : v₂f x ≠ 0 := hv2
  let ηTail : ℝ :=
    α * (c₃ - 1) * x * v₁f x + (27 / 4) * (c₄ + c₃ * c₅) * v₁f x +
      (27 * c₃ * c₄ / 4 + α * c₅) * v₁f x * Real.log (v₁f x) +
      (α * c₄ / 2) * v₁f x * Real.log (v₁f x) ^ 2 + c₄ * ((27 / 4) * (c₃ - 1) - α)
  have hpη0 : deriv (fun w ↦ η x w (v₁f x) (v₂f x) (v₃f x)) (v x) =
      c₃ * (27 * c₃ / 4 - 27 / 4 - α) := by
    let cA := (27 / 4) * (v₁f x ^ 3 * v₃f x / v₂f x ^ 3) - (27 / 4) * (v₁f x ^ 2 / v₂f x) +
      α * (c₃ - 1) * x * v₁f x
    let cB := (27 / 4) * (c₄ + c₃ * c₅) * v₁f x +
      (27 * c₃ * c₄ / 4 + α * c₅) * v₁f x * Real.log (v₁f x) +
      (α * c₄ / 2) * v₁f x * Real.log (v₁f x) ^ 2 + c₄ * ((27 / 4) * (c₃ - 1) - α)
    have hd := (hasDerivAt_id' (v x)).const_mul (c₃ * (27 * c₃ / 4 - 27 / 4 - α))
    exact (hasDerivAt_of_eq' ((hd.const_add cA).add_const cB)
      (fun w ↦ by simp only [η, sec4LogThirdOrderRHS_apply]; ring) (by ring)).deriv
  have hpη1 : deriv (fun w ↦ η x (v x) w (v₂f x) (v₃f x)) (v₁f x) =
      (81 / 4) * (v₁f x ^ 2 * v₃f x / v₂f x ^ 3) - (27 / 2) * (v₁f x / v₂f x) +
        α * (c₃ - 1) * x + (27 / 4) * (c₄ + c₃ * c₅) +
        (27 * c₃ * c₄ / 4 + α * c₅) * (Real.log (v₁f x) + 1) +
        (α * c₄ / 2) * (Real.log (v₁f x) ^ 2 + 2 * Real.log (v₁f x)) := by
    have h1 := (((hasDerivAt_id' (v₁f x)).fun_pow 3).mul_const (v₃f x)).div_const (v₂f x ^ 3)
      |>.const_mul (27 / 4 : ℝ)
    have h2 := ((hasDerivAt_sq'' (hasDerivAt_id' (v₁f x))).div_const (v₂f x)).const_mul
      (27 / 4 : ℝ)
    have h3 := (hasDerivAt_id' (v₁f x)).const_mul (α * (c₃ - 1) * x)
    have h4 := (hasDerivAt_id' (v₁f x)).const_mul ((27 / 4) * (c₄ + c₃ * c₅))
    have h5 := ((hasDerivAt_id' (v₁f x)).const_mul (27 * c₃ * c₄ / 4 + α * c₅)).fun_mul
      ((hasDerivAt_id' (v₁f x)).log hv1')
    have h6 := ((hasDerivAt_id' (v₁f x)).const_mul (α * c₄ / 2)).fun_mul
      (hasDerivAt_sq'' ((hasDerivAt_id' (v₁f x)).log hv1'))
    exact (hasDerivAt_of_eq'
      ((((((h1.fun_sub h2).fun_add h3).add_const
          (c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v x)).fun_add h4).fun_add h5).fun_add h6
        |>.add_const (c₄ * ((27 / 4) * (c₃ - 1) - α)))
      (fun w ↦ by simp only [η, sec4LogThirdOrderRHS_apply])
      (by norm_num; field_simp [hv1', hv2']; ring)).deriv
  have hpη2 : deriv (fun w ↦ η x (v x) (v₁f x) w (v₃f x)) (v₂f x) =
      -(81 / 4) * (v₁f x ^ 3 * v₃f x / v₂f x ^ 4) + (27 / 4) * (v₁f x ^ 2 / v₂f x ^ 2) := by
    have h1 := (hasDerivAt_const (v₂f x) ((27 / 4) * v₁f x ^ 3 * v₃f x)).fun_div
      ((hasDerivAt_id' (v₂f x)).fun_pow 3) (pow_ne_zero 3 hv2')
    have h2 := (hasDerivAt_const (v₂f x) ((27 / 4) * v₁f x ^ 2)).fun_div
      (hasDerivAt_id' (v₂f x)) hv2'
    exact (hasDerivAt_of_eq'
      ((h1.fun_sub h2).add_const (c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v x + ηTail))
      (fun w ↦ by simp only [η, ηTail, sec4LogThirdOrderRHS_apply]; ring)
      (by norm_num; field_simp [hv2']; ring)).deriv
  have hpη3 : deriv (fun w ↦ η x (v x) (v₁f x) (v₂f x) w) (v₃f x) =
      (27 / 4) * (v₁f x ^ 3 / v₂f x ^ 3) := by
    have hd := ((hasDerivAt_id' (v₃f x)).const_mul ((27 / 4) * v₁f x ^ 3 / v₂f x ^ 3)).add_const
      (-(27 / 4) * (v₁f x ^ 2 / v₂f x) + c₃ * (27 * c₃ / 4 - 27 / 4 - α) * v x + ηTail)
    exact (hasDerivAt_of_eq' hd
      (fun w ↦ by simp only [η, ηTail, sec4LogThirdOrderRHS_apply]; ring) (by ring)).deriv
  rw [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply]
  dsimp only [v₁f, v₂f, v₃f] at hpη0 hpη1 hpη2 hpη3 ⊢
  rw [hpη0, hpη1, hpη2, hpη3, hFp.1, hFp.2.1, hFp.2.2,
    hdF1, hdF2, hdF3, hdη1, hdη2]
  simp only [evalSecondOrder_apply, evalThirdOrder_apply,
    sec4LogSecondOrderRHS_apply, sec4LogThirdOrderRHS_apply,
    A₁, B₁, logFlowD1, logFlowD2, v₁f, v₂f, v₃f, v₄f, v₅f, Nat.cast_ofNat]
  field_simp [hv1, hv2]; ring

/-- First hierarchy flow $v_{t_1} = R[v](v_t)$ for (4.2)–(4.3) evaluated via the closed-form
primitive `sec4LogPrimitive`, matching all eight terms of (4.4). -/
theorem sec4Log_hierarchyFlow_applyWithPrimitive {α c₃ c₄ c₅ x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v) (hv₁ : 0 < deriv v x) (hv₂ : iteratedDeriv 2 v x ≠ 0) :
    (sec4LogRecursionOp α c₃).applyWithPrimitive v
        (evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) v)
        (sec4LogPrimitive c₃ c₄ c₅ v) x =
      evalThirdOrder (sec4LogThirdOrderRHS α c₃ c₄ c₅) v x := by
  have hdF := sec4Log_evalSecondOrder_hasDeriv1 (c₃ := c₃) (c₄ := c₄) (c₅ := c₅)
    hv hv₁.ne' hv₂
  simp only [IntegroDiffOp.applyWithPrimitive_eval, evalSecondOrder_apply, evalThirdOrder_apply,
    sec4LogRecursionOp_g1, sec4LogRecursionOp_g0, sec4LogRecursionOp_symmFactor,
    sec4LogSecondOrderRHS_apply, sec4LogThirdOrderRHS_apply, sec4LogPrimitive_apply, hdF.deriv,
    logFlowD1]
  field_simp [hv₁.ne', hv₂]; ring

/-- Definite-integral hierarchy flow $v_{t_1} = R_{x_0}[v](v_t)$ from any basepoint $x_0$ where
`sec4LogPrimitive c₃ c₄ c₅ v x₀ = 0` (e.g. $x_0 = 0$ when $v'(0) = 1$ and $c_3 = c_4 = 0$). -/
theorem sec4Log_hierarchyFlow_applyAt {α c₃ c₄ c₅ x₀ x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v)
    (hdom : ∀ s ∈ uIcc x₀ x, 0 < deriv v s ∧ iteratedDeriv 2 v s ≠ 0)
    (hbdr : sec4LogPrimitive c₃ c₄ c₅ v x₀ = 0) :
    (sec4LogRecursionOp α c₃).applyAt v x₀
        (evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) v) x =
      evalThirdOrder (sec4LogThirdOrderRHS α c₃ c₄ c₅) v x := by
  have hx : x ∈ uIcc x₀ x := right_mem_uIcc
  have hprim : ∀ s ∈ uIcc x₀ x, HasDerivAt (sec4LogPrimitive c₃ c₄ c₅ v)
      (evalSecondOrder (sec4LogRecursionOp α c₃).cosymmFactor v s *
        evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) v s) s := by
    intro s hs
    obtain ⟨hv1s, hv2s⟩ := hdom s hs
    have hv₀s : HasDerivAt v (deriv v s) s := by
      have h := hasDerivAt_iteratedDeriv' 0 hv (by norm_num) s; simpa using h
    have hv₁s : HasDerivAt (deriv v) (iteratedDeriv 2 v s) s := by
      have h := hasDerivAt_iteratedDeriv' 1 hv (by norm_num) s; simpa using h
    have ha := ((hasDerivAt_id' s).const_mul (c₃ - 1)).fun_sub
      ((hv₀s.fun_div hv₁s hv1s.ne').const_mul c₃)
    have hb := (hasDerivAt_sq'' (hv₁s.log hv1s.ne')).const_mul (c₄ / 2)
    have hc := (hasDerivAt_const s c₄).fun_div hv₁s hv1s.ne'
    have hd := (hv₁s.log hv1s.ne').const_mul c₅
    exact hasDerivAt_of_eq' (((ha.fun_add hb).fun_sub hc).fun_add hd)
      (fun _ ↦ by simp only [sec4LogPrimitive_apply])
      (by
        simp only [evalSecondOrder_apply, sec4LogRecursionOp_cosymmFactor,
          sec4LogSecondOrderRHS_apply]
        field_simp [hv1s.ne', hv2s]; ring)
  have hint : IntervalIntegrable
      (fun s ↦ evalSecondOrder (sec4LogRecursionOp α c₃).cosymmFactor v s *
        evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) v s) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable ?_
    intro s hs
    obtain ⟨hv1s, hv2s⟩ := hdom s hs
    have hc0 : ContinuousAt v s := hv.continuous.continuousAt
    have hc1 : ContinuousAt (deriv v) s := by
      rw [← iteratedDeriv_one]; exact (hv.continuous_iteratedDeriv 1 (by norm_num)).continuousAt
    have hc2 : ContinuousAt (iteratedDeriv 2 v) s :=
      (hv.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
    have hlog : ContinuousAt (fun t ↦ Real.log (deriv v t)) s := hc1.log hv1s.ne'
    have hv1s_sq : deriv v s ^ 2 ≠ 0 := pow_ne_zero 2 hv1s.ne'
    simp only [evalSecondOrder_apply, sec4LogRecursionOp_cosymmFactor, sec4LogSecondOrderRHS_apply]
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  rw [(sec4LogRecursionOp α c₃).applyAt_eq_applyWithPrimitive_sub hprim hint, hbdr, zero_mul,
    sub_zero]
  exact sec4Log_hierarchyFlow_applyWithPrimitive hv (hdom x hx).1 (hdom x hx).2

/-- Concrete non-vacuity witness on $v(x) = e^x$: the jet domains of
`sec4Log_isIntegroRecursionOp` and `sec4Log_isLieBacklundSymmetry` are inhabited for all
parameters and every $x \in \mathbb{R}$, the Lie-Bäcklund invariance residual vanishes, and both
`applyWithPrimitive` and the definite-integral flow `applyAt` (at $x_0 = 0, c_3 = c_4 = 0$) hold.
-/
theorem sec4Log_exp_witness (α c₃ c₄ c₅ x : ℝ) :
    (Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
        {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.2 ≠ 0} ∧
      (x, Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
        {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} ∧
      lieBacklundResidual (sec4LogSecondOrderRHS c₃ c₄ c₅)
        (sec4LogThirdOrderRHS α c₃ c₄ c₅) Real.exp x = 0 ∧
      (sec4LogRecursionOp α c₃).applyWithPrimitive Real.exp
          (evalSecondOrder (sec4LogSecondOrderRHS c₃ c₄ c₅) Real.exp)
          (sec4LogPrimitive c₃ c₄ c₅ Real.exp) x =
        evalThirdOrder (sec4LogThirdOrderRHS α c₃ c₄ c₅) Real.exp x ∧
      (sec4LogRecursionOp α 0).applyAt Real.exp 0
          (evalSecondOrder (sec4LogSecondOrderRHS 0 0 c₅) Real.exp) x =
        evalThirdOrder (sec4LogThirdOrderRHS α 0 0 c₅) Real.exp x := by
  have hexp_d1 : ∀ s, deriv Real.exp s = Real.exp s := fun s ↦ by simp [Real.deriv_exp]
  have hexp_d2 : ∀ s, iteratedDeriv 2 Real.exp s = Real.exp s := fun s ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  have hmem3 : (Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
      {p : ℝ × ℝ × ℝ | 0 < p.2.1 ∧ p.2.2 ≠ 0} := by
    simp only [Set.mem_ofPred_eq, hexp_d1, hexp_d2]
    exact ⟨Real.exp_pos x, (Real.exp_pos x).ne'⟩
  have hmem4 : (x, Real.exp x, deriv Real.exp x, iteratedDeriv 2 Real.exp x) ∈
      {p : ℝ × ℝ × ℝ × ℝ | 0 < p.2.2.1 ∧ p.2.2.2 ≠ 0} := by
    simp only [Set.mem_ofPred_eq, hexp_d1, hexp_d2]
    exact ⟨Real.exp_pos x, (Real.exp_pos x).ne'⟩
  have hbdr : sec4LogPrimitive 0 0 c₅ Real.exp 0 = 0 := by
    simp [sec4LogPrimitive_apply, hexp_d1, Real.exp_zero, Real.log_one]
  refine ⟨hmem3, hmem4, ?_, ?_, ?_⟩
  · exact ((isLieBacklundSymmetryOn_iff _ _ _).mp
      (sec4Log_isLieBacklundSymmetry α c₃ c₄ c₅)) Real.exp Real.contDiff_exp x hmem4
  · exact sec4Log_hierarchyFlow_applyWithPrimitive Real.contDiff_exp hmem3.1 hmem3.2
  · exact sec4Log_hierarchyFlow_applyAt Real.contDiff_exp
      (fun s _ ↦ ⟨by simpa [hexp_d1] using Real.exp_pos s,
        by simp [hexp_d2]⟩) hbdr

/-! ### Equations (4.5)–(4.6): Specialization and multi-potentialisation link -/

/-- Specialized third-order evolution equation (4.5):
$v_{t_1} = \frac{27}{4}\frac{v_x^3 v_{xxx}}{v_{xx}^3} - \frac{27}{4}\frac{v_x^2}{v_{xx}}$. -/
noncomputable def sec4SpecialThirdOrderRHS (_x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂)

theorem sec4SpecialThirdOrderRHS_def :
    sec4SpecialThirdOrderRHS =
      fun _x _v₀ v₁ v₂ v₃ ↦ (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂) := by
  rfl

@[simp, grind =]
theorem sec4SpecialThirdOrderRHS_apply (x v₀ v₁ v₂ v₃ : ℝ) :
    sec4SpecialThirdOrderRHS x v₀ v₁ v₂ v₃ =
      (27 / 4) * (v₁ ^ 3 * v₃ / v₂ ^ 3) - (27 / 4) * (v₁ ^ 2 / v₂) := by
  rfl

/-- Setting $c_3 = c_4 = c_5 = \alpha = 0$ in (4.4) yields (4.5) (`main.tex` line 1098). -/
theorem sec4_special_eq_log_zero :
    sec4LogThirdOrderRHS 0 0 0 0 = sec4SpecialThirdOrderRHS := by
  ext x v₀ v₁ v₂ v₃
  simp [sec4LogThirdOrderRHS_apply, sec4SpecialThirdOrderRHS_apply]

/-- Right-hand side of (3.13) $u_t = -u_{xx}^3 / u_{xxx}^2$
revisited in (4.6) (`main.tex` line 1106). -/
noncomputable def sec4OriginalEq13RHS (_x _u₀ _u₁ u₂ u₃ : ℝ) : ℝ :=
  -u₂ ^ 3 / u₃ ^ 2

theorem sec4OriginalEq13RHS_def :
    sec4OriginalEq13RHS = fun _x _u₀ _u₁ u₂ u₃ ↦ -u₂ ^ 3 / u₃ ^ 2 := by
  rfl

@[simp, grind =]
theorem sec4OriginalEq13RHS_apply (x u₀ u₁ u₂ u₃ : ℝ) :
    sec4OriginalEq13RHS x u₀ u₁ u₂ u₃ = -u₂ ^ 3 / u₃ ^ 2 := by
  rfl

/-- Multi-potentialisation link (4.6) $\frac{v_{xx}}{v_x} = \frac{3}{2}\frac{u_{xxx}}{u_{xx}}$
between $u_t = -u_{xx}^3 / u_{xxx}^2$ and (4.5) (`main.tex` lines 1108–1111), in first-order
logarithmic-time-derivative form $(v_t)_x / v_x = \frac{3}{2} (u_{xx})_t / u_{xx} + \frac{3}{2}$.
-/
theorem sec4_multiPotentialisation_link {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, iteratedDeriv 2 v s / deriv v s =
      (3 / 2 : ℝ) * (iteratedDeriv 3 u s / iteratedDeriv 2 u s))
    (hv1 : deriv v x ≠ 0) (hu2 : iteratedDeriv 2 u x ≠ 0) (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder sec4SpecialThirdOrderRHS v) x / deriv v x =
      (3 / 2 : ℝ) *
          (iteratedDeriv 2 (evalThirdOrder sec4OriginalEq13RHS u) x / iteratedDeriv 2 u x) +
        3 / 2 := by
  let u₂ := iteratedDeriv 2 u
  let u₃ := iteratedDeriv 3 u
  let u₄ := iteratedDeriv 4 u
  let u₅ := iteratedDeriv 5 u
  have hu₂ : ∀ s, HasDerivAt u₂ (u₃ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 2 hu (by norm_num) s
  have hu₃ : ∀ s, HasDerivAt u₃ (u₄ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 3 hu (by norm_num) s
  have hu₄ : ∀ s, HasDerivAt u₄ (u₅ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 4 hu (by norm_num) s
  have hu2_ev : ∀ᶠ s in 𝓝 x, u₂ s ≠ 0 := (hu₂ x).continuousAt.eventually (isOpen_ne.mem_nhds hu2)
  have hu3_ev : ∀ᶠ s in 𝓝 x, u₃ s ≠ 0 := (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  let v₁f := deriv v
  let v₂f := iteratedDeriv 2 v
  let v₃f := iteratedDeriv 3 v
  have hv₁ : ∀ s, HasDerivAt v₁f (v₂f s) s := fun s ↦ by
    have h := hasDerivAt_iteratedDeriv' 1 hv (by norm_num) s; simpa [v₁f, v₂f] using h
  have hv1_ev : ∀ᶠ s in 𝓝 x, v₁f s ≠ 0 := (hv₁ x).continuousAt.eventually (isOpen_ne.mem_nhds hv1)
  let q : ℝ → ℝ := fun s ↦ u₃ s / u₂ s
  have hq_deriv : ∀ s, u₂ s ≠ 0 → HasDerivAt q ((u₄ s * u₂ s - u₃ s ^ 2) / u₂ s ^ 2) s :=
    fun s h2 ↦ hasDerivAt_of_eq' ((hu₃ s).fun_div (hu₂ s) h2) (fun _ ↦ rfl)
      (by field_simp [h2])
  have hr_ev : (fun s ↦ v₂f s / v₁f s) =ᶠ[𝓝 x] fun s ↦ (3 / 2 : ℝ) * q s :=
    (hU.eventually_mem hxU).mono hlink
  have hv₂_rel : ∀ᶠ s in 𝓝 x, v₂f s = (3 / 2 : ℝ) * q s * v₁f s := by
    filter_upwards [hr_ev, hv1_ev] with s hrs h1s
    exact (div_eq_iff h1s).mp hrs
  have hv₃_rel : ∀ᶠ s in 𝓝 x, v₃f s =
      (3 / 2 : ℝ) * ((u₄ s * u₂ s - u₃ s ^ 2) / u₂ s ^ 2) * v₁f s +
        ((3 / 2 : ℝ) * q s) ^ 2 * v₁f s := by
    filter_upwards [eventually_eventually_nhds.mpr hv₂_rel, hv1_ev, hu2_ev] with s hs2 h1s h2s
    dsimp only [v₃f]
    have hs2' : v₂f =ᶠ[𝓝 s] fun t ↦ (3 / 2 : ℝ) * q t * v₁f t := hs2
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hs2'.deriv_eq]
    have hd := (((hq_deriv s h2s).const_mul (3 / 2 : ℝ)).fun_mul (hv₁ s))
    have h2 : v₂f s = (3 / 2 : ℝ) * q s * v₁f s := hs2'.self_of_nhds
    exact (hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by rw [h2]; ring)).deriv
  let core : ℝ → ℝ := fun s ↦
    3 * u₂ s * (u₄ s * u₂ s - u₃ s ^ 2) / u₃ s ^ 3 * v₁f s
  have hlhs_ev : evalThirdOrder sec4SpecialThirdOrderRHS v =ᶠ[𝓝 x] core := by
    filter_upwards [hv₂_rel, hv₃_rel, hv1_ev, hu2_ev, hu3_ev] with s hV2 hV3 h1s h2s h3s
    simp only [evalThirdOrder_apply, sec4SpecialThirdOrderRHS_apply, v₁f, v₂f, v₃f, core, q]
      at h1s hV2 hV3 ⊢
    rw [hV3, hV2]
    field_simp [h1s, h2s, h3s]; ring
  let d1U : ℝ → ℝ := fun s ↦ -3 * u₂ s ^ 2 / u₃ s + 2 * u₂ s ^ 3 * u₄ s / u₃ s ^ 3
  have hd1U_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalThirdOrder sec4OriginalEq13RHS u) (d1U s) s := by
    filter_upwards [hu3_ev] with s h3s
    exact hasDerivAt_of_eq'
      (((hu₂ s).fun_pow 3).fun_neg.fun_div (hasDerivAt_sq'' (hu₃ s)) (pow_ne_zero 2 h3s))
      (fun _ ↦ by simp only [evalThirdOrder_apply, sec4OriginalEq13RHS_apply]; rfl)
      (by dsimp [d1U]; field_simp [h3s]; ring)
  have hd2U : HasDerivAt d1U _ x :=
    hasDerivAt_of_eq'
      (((((hu₂ x).fun_pow 2).const_mul (-3)).fun_div (hu₃ x) hu3).fun_add
        (((((hu₂ x).fun_pow 3).const_mul 2).fun_mul (hu₄ x)).fun_div
          ((hu₃ x).fun_pow 3) (pow_ne_zero 3 hu3)))
      (fun _ ↦ rfl) rfl
  have hdL : HasDerivAt core _ x :=
    hasDerivAt_of_eq'
      ((((((hu₂ x).const_mul 3).fun_mul
        (((hu₄ x).fun_mul (hu₂ x)).fun_sub (hasDerivAt_sq'' (hu₃ x)))).fun_div
        ((hu₃ x).fun_pow 3) (pow_ne_zero 3 hu3)).fun_mul (hv₁ x)))
      (fun _ ↦ rfl) rfl
  rw [hlhs_ev.deriv_eq, hdL.deriv, iteratedDeriv_two_eq_of_eventually' hd1U_ev hd2U]
  have hv2x : v₂f x = (3 / 2 : ℝ) * q x * v₁f x := hv₂_rel.self_of_nhds
  dsimp only [v₁f, v₂f] at hv1 hv2x ⊢
  rw [hv2x]
  dsimp only [q, u₂, u₃, u₄, u₅]
  simp only [Nat.cast_ofNat]
  field_simp [hv1, hu2, hu3]; ring

/-- Differentiated gauge-invariant multi-potentialisation link (4.6) (`main.tex` lines
1108–1111): differentiating `sec4_multiPotentialisation_link` with respect to $x$ eliminates
the additive constant $\frac{3}{2}$ and yields
$D_x\!\left(\frac{(v_t)_x}{v_x}\right) = \frac{3}{2} D_x\!\left(\frac{(u_{xx})_t}{u_{xx}}\right)$.
-/
theorem sec4_multiPotentialisation_link_deriv {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 6 u) (hv : ContDiff ℝ 5 v)
    (hlink : ∀ s ∈ U, iteratedDeriv 2 v s / deriv v s =
      (3 / 2 : ℝ) * (iteratedDeriv 3 u s / iteratedDeriv 2 u s))
    (hv1 : deriv v x ≠ 0) (hu2 : iteratedDeriv 2 u x ≠ 0) (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (fun s ↦ deriv (evalThirdOrder sec4SpecialThirdOrderRHS v) s / deriv v s) x =
      (3 / 2 : ℝ) *
        deriv (fun s ↦ iteratedDeriv 2 (evalThirdOrder sec4OriginalEq13RHS u) s /
          iteratedDeriv 2 u s) x := by
  have hu2_cont : Continuous (iteratedDeriv 2 u) := hu.continuous_iteratedDeriv 2 (by norm_num)
  have hu3_cont : Continuous (iteratedDeriv 3 u) := hu.continuous_iteratedDeriv 3 (by norm_num)
  have hv1_cont : Continuous (deriv v) := by
    rw [← iteratedDeriv_one]; exact hv.continuous_iteratedDeriv 1 (by norm_num)
  have hev : (fun s ↦ deriv (evalThirdOrder sec4SpecialThirdOrderRHS v) s / deriv v s) =ᶠ[𝓝 x]
      fun s ↦ (3 / 2 : ℝ) *
        (iteratedDeriv 2 (evalThirdOrder sec4OriginalEq13RHS u) s / iteratedDeriv 2 u s) +
        3 / 2 := by
    filter_upwards [hU.eventually_mem hxU,
      hv1_cont.continuousAt.eventually (isOpen_ne.mem_nhds hv1),
      hu2_cont.continuousAt.eventually (isOpen_ne.mem_nhds hu2),
      hu3_cont.continuousAt.eventually (isOpen_ne.mem_nhds hu3)] with s hsU hs1 hs2 hs3
    exact sec4_multiPotentialisation_link hU hsU (hu.of_le (by norm_num))
      (hv.of_le (by norm_num)) hlink hs1 hs2 hs3
  rw [hev.deriv_eq, deriv_add_const, deriv_const_mul_field]

end Papers.arxiv_2406_07425
