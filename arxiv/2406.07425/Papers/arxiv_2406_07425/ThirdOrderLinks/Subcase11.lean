module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marianna Euler, Norbert Euler, "On
   2nd-order fully-nonlinear equations with links to 3rd-order fully-nonlinear equations",
   arXiv:2406.07425 (v1), https://arxiv.org/abs/2406.07425v1, DOI:
   https://doi.org/10.46298/ocnmp.13765. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07425.ThirdOrderLinks.Common

import Papers.arxiv_2406_07425.RecursionOperators.GeneralIntegro
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Section 3, Subcase 1.1: Potentialisation Link, Symmetry, and Integro-Differential Operator

This module formalizes Subcase 1.1 ($\lambda_1 \ne 0$, $\lambda_2 \ne 0$) of Section 3 of
`arXiv:2406.07425v1` under standard Lean axioms:

- `subcase11ThirdOrderRHS` (eq. (3.2)): third-order evolution equation obtained from
  `fnThirdOrderG1RHS` (eq. (3.1)) via the zero-order potentialisation link (3.3)
  `subcase11_potentialisation_link` (on the principal-root real branch
  $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$, witnessed by
  `subcase11_potentialisation_link_witness`), together with
  `subcase11_potentialisation_link_pos_branch` (opposite algebraic branch of
  $(1 + \lambda_1^2 \lambda_2 v_x^2)^{3/2}$) and the explicit counterexample
  `subcase11_printed_pos_branch_counterexample` on $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) > 0$;
- `subcase11SecondOrderRHS` (eq. (3.4)): second-order fully-nonlinear evolution equation
  $v_t = -(1 + \lambda_1^2 \lambda_2 v_x^2) v_x^2 / v_{xx} - v$ admitting (3.2) as a
  third-order Lie-Bäcklund symmetry (`subcase11_isLieBacklundSymmetry`) on `subcase11Domain4`;
- `subcase11RecursionOp` (eqs. (3.6a)–(3.6d)): integro-differential recursion operator $R_{11}$
  verified on `subcase11Domain3` via `isIntegroRecursionOpOn_of_components`
  (`subcase11_isIntegroRecursionOp`);
- `subcase11Primitive`, `subcase11_hasDerivAt_primitive`,
  `subcase11_hierarchyFlow_applyWithPrimitive`, `subcase11_hierarchyFlow_applyAt`: closed-form
  antiderivative and first hierarchy flow $v_{t_1} = R_{11}[v](v_t)$ matching (3.2);
- `subcase11_nonvacuity_witness`: explicit non-degenerate witness $v(s) = s^3$ at $x = 1$,
  $\lambda_1 = \lambda_2 = 1$ inhabiting `subcase11Domain4 1 1` and `subcase11Domain3 1 1`.

## Main declarations

- `Papers.arxiv_2406_07425.subcase11ThirdOrderRHS`,
  `Papers.arxiv_2406_07425.subcase11SecondOrderRHS`,
  `Papers.arxiv_2406_07425.subcase11Domain4`,
  `Papers.arxiv_2406_07425.subcase11Domain3`,
  `Papers.arxiv_2406_07425.subcase11RecursionOp`,
  `Papers.arxiv_2406_07425.subcase11Primitive`
- `Papers.arxiv_2406_07425.subcase11_potentialisation_link`,
  `Papers.arxiv_2406_07425.subcase11_potentialisation_link_pos_branch`,
  `Papers.arxiv_2406_07425.subcase11_potentialisation_link_witness`,
  `Papers.arxiv_2406_07425.subcase11_printed_pos_branch_counterexample`,
  `Papers.arxiv_2406_07425.subcase11_isLieBacklundSymmetry`,
  `Papers.arxiv_2406_07425.subcase11_isIntegroRecursionOp`,
  `Papers.arxiv_2406_07425.subcase11_hasDerivAt_primitive`,
  `Papers.arxiv_2406_07425.subcase11_hierarchyFlow_applyWithPrimitive`,
  `Papers.arxiv_2406_07425.subcase11_hierarchyFlow_applyAt`,
  `Papers.arxiv_2406_07425.subcase11_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 3, lines 739–805
  (`\label{vt-3rd-case11}`, eqs. (3.2)–(3.6d)).

## Formalization Notes

None in this module; see `README.md#formalization-notes` (including the verification note on
the real square-root branch $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$ in eqs. (3.2)–(3.3)).
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology MeasureTheory intervalIntegral

/-! ### Private calculus and real-power utilities -/

private theorem hasDerivAt_of_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hfg : ∀ s, f s = g s) (hd : f' = g') : HasDerivAt g g' x := by
  have heq : f = g := funext hfg
  exact heq ▸ hd ▸ hf

private theorem hasDerivAt_iteratedDeriv {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_0 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h0 : (0 : ℕ∞) < n) (s : ℝ) : HasDerivAt f (deriv f s) s := by
  have h := hasDerivAt_iteratedDeriv 0 hf h0 s
  simpa using h

private theorem hasDerivAt_1 {f : ℝ → ℝ} {n : ℕ∞} (hf : ContDiff ℝ n f)
    (h1 : (1 : ℕ∞) < n) (s : ℝ) : HasDerivAt (deriv f) (iteratedDeriv 2 f s) s := by
  have h := hasDerivAt_iteratedDeriv 1 hf h1 s
  simpa using h

private theorem hasDerivAt_sq' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1
  simp only [Nat.cast_ofNat]
  ring

private theorem hasDerivAt_cube' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 3) (3 * f x ^ 2 * f') x := by
  convert hf.pow 3 using 1

private theorem iteratedDeriv_two_eq_of_eventually {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) :
    iteratedDeriv 2 f x = f'' := by
  have heq : deriv f =ᶠ[𝓝 x] f' := h1.mono fun _ hs ↦ hs.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  exact h2.deriv

private theorem hasDerivAt_rpow_of_pos {f : ℝ → ℝ} {f' x : ℝ} (p : ℝ)
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun s ↦ f s ^ p) (p * f x ^ (p - 1) * f') x :=
  (Real.hasDerivAt_rpow_const (Or.inl hpos.ne')).comp x hf

private theorem rpow_half_sq {w : ℝ} (hw : 0 ≤ w) : (w ^ (1 / 2 : ℝ)) ^ 2 = w := by
  rw [← Real.rpow_natCast (w ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hw]
  norm_num

private theorem rpow_three_halves_eq {w : ℝ} (hw : 0 < w) :
    w ^ (3 / 2 : ℝ) = w * w ^ (1 / 2 : ℝ) := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hw, Real.rpow_one]

private theorem rpow_neg_half_eq {w : ℝ} (hw : 0 < w) :
    w ^ (-(1 / 2 : ℝ)) = (w ^ (1 / 2 : ℝ))⁻¹ :=
  Real.rpow_neg hw.le _

private theorem rpow_neg_three_halves_eq {w : ℝ} (hw : 0 < w) :
    w ^ (-(3 / 2 : ℝ)) = (w * w ^ (1 / 2 : ℝ))⁻¹ := by
  rw [Real.rpow_neg hw.le, rpow_three_halves_eq hw]

private theorem rpow_neg_five_halves_eq {w : ℝ} (hw : 0 < w) :
    w ^ (-(5 / 2 : ℝ)) = (w ^ 2 * w ^ (1 / 2 : ℝ))⁻¹ := by
  rw [show (-(5 / 2 : ℝ)) = -((2 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hw.le,
    Real.rpow_add hw, Real.rpow_two]

/-! ### Equations, domains, and potentialisation link -/

/-- Right-hand side of the third-order potentialised evolution equation (3.2) in Subcase 1.1:
$v_t = \frac{\lambda_1^3}{4}(1 + \lambda_1^2 \lambda_2 v_x^2)^{3/2}
\left(\frac{v_x^3 v_{xxx}}{v_{xx}^3} - \frac{3 v_x^2}{v_{xx}}\right)$. -/
noncomputable def subcase11ThirdOrderRHS (lam1 lam2 : ℝ) (_x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  (lam1 ^ 3 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (3 / 2 : ℝ) *
    (v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂)

theorem subcase11ThirdOrderRHS_def (lam1 lam2 : ℝ) :
    subcase11ThirdOrderRHS lam1 lam2 = fun _x _v₀ v₁ v₂ v₃ ↦
      (lam1 ^ 3 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (3 / 2 : ℝ) *
        (v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂) := by
  rfl

@[simp, grind =]
theorem subcase11ThirdOrderRHS_apply (lam1 lam2 x v₀ v₁ v₂ v₃ : ℝ) :
    subcase11ThirdOrderRHS lam1 lam2 x v₀ v₁ v₂ v₃ =
      (lam1 ^ 3 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (3 / 2 : ℝ) *
        (v₁ ^ 3 * v₃ / v₂ ^ 3 - 3 * v₁ ^ 2 / v₂) := by
  rfl

private theorem subcase11_potentialisation_link_core {lam1 lam2 x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hlam1 : lam1 ≠ 0)
    (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s =
      -(2 / lam1 ^ 2) * Real.sqrt (iteratedDeriv 2 u s * (lam1 + lam2 * iteratedDeriv 2 u s)))
    (hQ : 0 < iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x))
    (hu3 : iteratedDeriv 3 u x ≠ 0)
    (hA : lam1 + 2 * lam2 * iteratedDeriv 2 u x ≠ 0) :
    deriv (evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v) x =
      -((SignType.sign (lam1 * (lam1 + 2 * lam2 * iteratedDeriv 2 u x)) : ℝ)) *
        (-(lam1 + 2 * lam2 * iteratedDeriv 2 u x) /
          (lam1 ^ 2 *
            Real.sqrt (iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x)))) *
        iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS lam1 lam2) u) x := by
  let u₂ : ℝ → ℝ := iteratedDeriv 2 u
  let u₃ : ℝ → ℝ := iteratedDeriv 3 u
  let u₄ : ℝ → ℝ := iteratedDeriv 4 u
  let u₅ : ℝ → ℝ := iteratedDeriv 5 u
  let Q : ℝ → ℝ := fun s ↦ u₂ s * (lam1 + lam2 * u₂ s)
  let A : ℝ → ℝ := fun s ↦ lam1 + 2 * lam2 * u₂ s
  have hu₂ : ∀ s, HasDerivAt u₂ (u₃ s) s := fun s ↦ hasDerivAt_iteratedDeriv 2 hu (by norm_num) s
  have hu₃ : ∀ s, HasDerivAt u₃ (u₄ s) s := fun s ↦ hasDerivAt_iteratedDeriv 3 hu (by norm_num) s
  have hu₄ : ∀ s, HasDerivAt u₄ (u₅ s) s := fun s ↦ hasDerivAt_iteratedDeriv 4 hu (by norm_num) s
  have hQ_deriv : ∀ s, HasDerivAt Q (A s * u₃ s) s := fun s ↦ by
    have hd := (hu₂ s).mul (((hu₂ s).const_mul lam2).const_add lam1)
    exact hasDerivAt_of_eq hd (fun _ ↦ rfl) (by dsimp [Q, A]; ring)
  have hA_deriv : ∀ s, HasDerivAt A (2 * lam2 * u₃ s) s := fun s ↦
    hasDerivAt_of_eq (((hu₂ s).const_mul (2 * lam2)).const_add lam1) (fun _ ↦ rfl) rfl
  have hQ_ev : ∀ᶠ s in 𝓝 x, 0 < Q s := (hQ_deriv x).continuousAt.eventually (Ioi_mem_nhds hQ)
  have hu3_ev : ∀ᶠ s in 𝓝 x, u₃ s ≠ 0 := (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  have hA_ev : ∀ᶠ s in 𝓝 x, A s ≠ 0 := (hA_deriv x).continuousAt.eventually (isOpen_ne.mem_nhds hA)
  have hv₁_ev : ∀ᶠ s in 𝓝 x, deriv v s = -(2 / lam1 ^ 2) * Real.sqrt (Q s) :=
    (hU.eventually_mem hxU).mono fun s hs ↦ hlink s hs
  have hv₂_formula : ∀ s, 0 < Q s →
      HasDerivAt (fun t ↦ -(2 / lam1 ^ 2) * Real.sqrt (Q t))
        (-(A s * u₃ s) / (lam1 ^ 2 * Real.sqrt (Q s))) s := by
    intro s hQs
    have hsq_ne : Real.sqrt (Q s) ≠ 0 := (Real.sqrt_pos.mpr hQs).ne'
    exact hasDerivAt_of_eq (((hQ_deriv s).sqrt hQs.ne').const_mul (-(2 / lam1 ^ 2)))
      (fun _ ↦ rfl) (by field_simp [hlam1, hsq_ne])
  have hv₂_ev : ∀ᶠ s in 𝓝 x,
      iteratedDeriv 2 v s = -(A s * u₃ s) / (lam1 ^ 2 * Real.sqrt (Q s)) := by
    filter_upwards [eventually_eventually_nhds.mpr hv₁_ev, hQ_ev] with s hs1 hQs
    have h1 : ∀ᶠ t in 𝓝 s, HasDerivAt v (-(2 / lam1 ^ 2) * Real.sqrt (Q t)) t := by
      filter_upwards [hs1] with t ht
      have hd := hasDerivAt_0 hv (by norm_num) t
      rwa [ht] at hd
    exact iteratedDeriv_two_eq_of_eventually h1 (hv₂_formula s hQs)
  let N₃ : ℝ → ℝ := fun s ↦ 2 * Q s * (2 * lam2 * u₃ s ^ 2 + A s * u₄ s) - (A s * u₃ s) ^ 2
  have hv₃_formula : ∀ s, 0 < Q s →
      HasDerivAt (fun t ↦ -(A t * u₃ t) / (lam1 ^ 2 * Real.sqrt (Q t)))
        (-N₃ s / (2 * lam1 ^ 2 * Q s * Real.sqrt (Q s))) s := by
    intro s hQs
    have hnum := ((hA_deriv s).mul (hu₃ s)).neg
    have hden := ((hQ_deriv s).sqrt hQs.ne').const_mul (lam1 ^ 2)
    have hden_ne : lam1 ^ 2 * Real.sqrt (Q s) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hlam1) (Real.sqrt_pos.mpr hQs).ne'
    have hsq_ne : Real.sqrt (Q s) ≠ 0 := (Real.sqrt_pos.mpr hQs).ne'
    have hsq2 : Real.sqrt (Q s) ^ 2 = Q s := Real.sq_sqrt hQs.le
    refine hasDerivAt_of_eq (hnum.div hden hden_ne) (fun _ ↦ rfl) ?_
    dsimp [N₃]
    field_simp [hlam1, hsq_ne, hQs.ne']
    rw [hsq2]
    ring
  have hv₃_ev : ∀ᶠ s in 𝓝 x,
      iteratedDeriv 3 v s = -N₃ s / (2 * lam1 ^ 2 * Q s * Real.sqrt (Q s)) := by
    filter_upwards [eventually_eventually_nhds.mpr hv₂_ev, hQ_ev] with s hs2 hQs
    have heq : iteratedDeriv 2 v =ᶠ[𝓝 s] fun t ↦ -(A t * u₃ t) / (lam1 ^ 2 * Real.sqrt (Q t)) :=
      hs2
    rw [iteratedDeriv_succ (n := 2), heq.deriv_eq]
    exact (hv₃_formula s hQs).deriv
  set sgn₀ : ℝ := (SignType.sign (lam1 * A x) : ℝ)
  have hsgn_ev : ∀ᶠ s in 𝓝 x, (SignType.sign (lam1 * A s) : ℝ) = sgn₀ := by
    have hprod_ne : lam1 * A x ≠ 0 := mul_ne_zero hlam1 hA
    have hcont : ContinuousAt (fun s ↦ lam1 * A s) x :=
      continuousAt_const.mul (hA_deriv x).continuousAt
    rcases lt_trichotomy (lam1 * A x) 0 with hlt | heq | hgt
    · filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with s hs
      simp [sgn₀, sign_neg hlt, sign_neg hs]
    · exact absurd heq hprod_ne
    · filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with s hs
      simp [sgn₀, sign_pos hgt, sign_pos hs]
  let lhsExpr : ℝ → ℝ := fun s ↦
    sgn₀ * (2 * Q s * Real.sqrt (Q s) / (lam1 ^ 2 * u₃ s ^ 3)) *
      (2 * (A s ^ 2 - lam2 * Q s) * u₃ s ^ 2 - A s * Q s * u₄ s)
  have hlhs_ev : evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v =ᶠ[𝓝 x] lhsExpr := by
    filter_upwards [hv₁_ev, hv₂_ev, hv₃_ev, hQ_ev, hu3_ev, hA_ev, hsgn_ev] with
      s hv1 hv2 hv3 hQs hu3s hAs hsgn
    simp only [evalThirdOrder_apply, subcase11ThirdOrderRHS_apply, hv1, hv2, hv3, lhsExpr]
    have hW : 1 + lam1 ^ 2 * lam2 * (-(2 / lam1 ^ 2) * Real.sqrt (Q s)) ^ 2 =
        (A s / lam1) ^ 2 := by
      have hsq2 : Real.sqrt (Q s) ^ 2 = Q s := Real.sq_sqrt hQs.le
      dsimp [Q, A]
      field_simp [hlam1]
      rw [hsq2]
      ring
    have hWpos : 0 < 1 + lam1 ^ 2 * lam2 * (-(2 / lam1 ^ 2) * Real.sqrt (Q s)) ^ 2 := by
      rw [hW]
      exact sq_pos_of_ne_zero (div_ne_zero hAs hlam1)
    rw [rpow_three_halves_eq hWpos, hW]
    have h12 : ((A s / lam1) ^ 2) ^ (1 / 2 : ℝ) = |A s / lam1| := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [h12, abs_div, ← hsgn]
    have habs_ratio : |A s| / |lam1| = (SignType.sign (lam1 * A s) : ℝ) * (A s / lam1) := by
      rcases lt_trichotomy lam1 0 with hl | rfl | hl <;>
        rcases lt_trichotomy (A s) 0 with ha | ha | ha
      · simp [abs_of_neg hl, abs_of_neg ha, sign_pos (mul_pos_of_neg_of_neg hl ha)]
      · exact absurd ha hAs
      · simp [abs_of_neg hl, abs_of_pos ha, sign_neg (mul_neg_of_neg_of_pos hl ha)]
        ring
      · exact absurd rfl hlam1
      · exact absurd rfl hlam1
      · exact absurd rfl hlam1
      · simp [abs_of_pos hl, abs_of_neg ha, sign_neg (mul_neg_of_pos_of_neg hl ha)]
        ring
      · exact absurd ha hAs
      · simp [abs_of_pos hl, abs_of_pos ha, sign_pos (mul_pos hl ha)]
    rw [habs_ratio]
    have hsq_ne : Real.sqrt (Q s) ≠ 0 := (Real.sqrt_pos.mpr hQs).ne'
    have hsq2 : Real.sqrt (Q s) ^ 2 = Q s := Real.sq_sqrt hQs.le
    dsimp [N₃]
    field_simp [hlam1, hsq_ne, hQs.ne', hu3s, hAs]
    rw [hsq2]
    ring
  have hQ32_deriv : HasDerivAt (fun s ↦ 2 * Q s * Real.sqrt (Q s))
      (3 * A x * u₃ x * Real.sqrt (Q x)) x := by
    have hd := ((hQ_deriv x).const_mul 2).mul ((hQ_deriv x).sqrt hQ.ne')
    refine hasDerivAt_of_eq hd (fun _ ↦ rfl) ?_
    have hsq_ne : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
    have hsq2 : Real.sqrt (Q x) ^ 2 = Q x := Real.sq_sqrt hQ.le
    field_simp [hsq_ne]
    rw [hsq2]
    ring
  have hden : HasDerivAt (fun s ↦ lam1 ^ 2 * u₃ s ^ 3) (lam1 ^ 2 * (3 * u₃ x ^ 2 * u₄ x)) x :=
    (hasDerivAt_cube' (hu₃ x)).const_mul (lam1 ^ 2)
  have hpre_deriv := hQ32_deriv.div hden (mul_ne_zero (pow_ne_zero 2 hlam1) (pow_ne_zero 3 hu3))
  have h1 : HasDerivAt (fun s ↦ A s ^ 2 - lam2 * Q s)
      (2 * A x * (2 * lam2 * u₃ x) - lam2 * (A x * u₃ x)) x :=
    (hasDerivAt_sq' (hA_deriv x)).sub ((hQ_deriv x).const_mul lam2)
  have h2 : HasDerivAt (fun s ↦ A s * Q s) (2 * lam2 * u₃ x * Q x + A x * (A x * u₃ x)) x :=
    (hA_deriv x).mul (hQ_deriv x)
  have hpol_deriv := ((h1.const_mul 2).mul (hasDerivAt_sq' (hu₃ x))).sub (h2.mul (hu₄ x))
  have hlhs_deriv := hasDerivAt_of_eq ((hpre_deriv.const_mul sgn₀).mul hpol_deriv) (g := lhsExpr)
    (fun _ ↦ rfl) rfl
  have hu_rhs_eq : evalThirdOrder (fnThirdOrderG1RHS lam1 lam2) u = fun s ↦ Q s ^ 3 / u₃ s ^ 2 := by
    ext s
    simp only [evalThirdOrder_apply, fnThirdOrderG1RHS_apply, Q, u₂, u₃]
    ring
  let d1U : ℝ → ℝ := fun s ↦ Q s ^ 2 * (3 * A s * u₃ s ^ 2 - 2 * Q s * u₄ s) / u₃ s ^ 3
  have hd1U_ev : ∀ᶠ s in 𝓝 x,
      HasDerivAt (evalThirdOrder (fnThirdOrderG1RHS lam1 lam2) u) (d1U s) s := by
    filter_upwards [hu3_ev] with s hu3s
    have hd := (hasDerivAt_cube' (hQ_deriv s)).div (hasDerivAt_sq' (hu₃ s)) (pow_ne_zero 2 hu3s)
    exact hasDerivAt_of_eq hd (fun t ↦ (congrFun hu_rhs_eq t).symm)
      (by dsimp [d1U]; field_simp [hu3s])
  have ha : HasDerivAt (fun s ↦ 3 * A s * u₃ s ^ 2)
      (3 * (2 * lam2 * u₃ x) * u₃ x ^ 2 + 3 * A x * (2 * u₃ x * u₄ x)) x :=
    ((hA_deriv x).const_mul 3).mul (hasDerivAt_sq' (hu₃ x))
  have hb : HasDerivAt (fun s ↦ 2 * Q s * u₄ s) (2 * (A x * u₃ x) * u₄ x + 2 * Q x * u₅ x) x :=
    ((hQ_deriv x).const_mul 2).mul (hu₄ x)
  have hd1U_deriv := hasDerivAt_of_eq (((hasDerivAt_sq' (hQ_deriv x)).mul (ha.sub hb)).div
    (hasDerivAt_cube' (hu₃ x)) (pow_ne_zero 3 hu3)) (g := d1U) (fun _ ↦ rfl) rfl
  rw [hlhs_ev.deriv_eq, hlhs_deriv.deriv, iteratedDeriv_two_eq_of_eventually hd1U_ev hd1U_deriv]
  have hsq_ne : Real.sqrt (Q x) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
  have hsq2 : Real.sqrt (Q x) ^ 2 = Q x := Real.sq_sqrt hQ.le
  dsimp [sgn₀, Q, A, u₂, u₃, u₄, u₅]
  field_simp [hlam1, hsq_ne, hu3]
  rw [hsq2]
  ring

/-- Potentialisation link (3.3) between (3.1) and (3.2) on the principal-root real branch
$\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$: when
$v_x = -\frac{2}{\lambda_1^2}\sqrt{u_{xx}(\lambda_1 + \lambda_2 u_{xx})}$ on $U \ni x$,
$(v_t)_x = -\frac{\lambda_1 + 2\lambda_2 u_{xx}}{\lambda_1^2 \sqrt{Q}} (u_{xx})_t$
with $Q = u_{xx}(\lambda_1+\lambda_2 u_{xx})$. -/
theorem subcase11_potentialisation_link {lam1 lam2 x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hlam1 : lam1 ≠ 0)
    (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s =
      -(2 / lam1 ^ 2) * Real.sqrt (iteratedDeriv 2 u s * (lam1 + lam2 * iteratedDeriv 2 u s)))
    (hQ : 0 < iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x))
    (hu3 : iteratedDeriv 3 u x ≠ 0)
    (hbranch : lam1 * (lam1 + 2 * lam2 * iteratedDeriv 2 u x) < 0) :
    deriv (evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v) x =
      (-(lam1 + 2 * lam2 * iteratedDeriv 2 u x) /
        (lam1 ^ 2 *
          Real.sqrt (iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x)))) *
        iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS lam1 lam2) u) x := by
  have hA : lam1 + 2 * lam2 * iteratedDeriv 2 u x ≠ 0 := right_ne_zero_of_mul hbranch.ne
  have h := subcase11_potentialisation_link_core hU hxU hlam1 hu hv hlink hQ hu3 hA
  simpa [sign_neg hbranch] using h

/-- Positive-branch variant of the Subcase 1.1 potentialisation link: when
$0 < \lambda_1(\lambda_1 + 2\lambda_2 u_{xx})$, using the positive principal real fractional
power $(1 + \lambda_1^2\lambda_2 v_x^2)^{3/2} > 0$ reverses the sign of $v_t$ relative to the
negative algebraic root branch, giving
$-(v_t)_x = -\frac{\lambda_1 + 2\lambda_2 u_{xx}}{\lambda_1^2 \sqrt{Q}} (u_{xx})_t$
with $Q = u_{xx}(\lambda_1+\lambda_2 u_{xx})$. -/
theorem subcase11_potentialisation_link_pos_branch {lam1 lam2 x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hlam1 : lam1 ≠ 0)
    (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s =
      -(2 / lam1 ^ 2) * Real.sqrt (iteratedDeriv 2 u s * (lam1 + lam2 * iteratedDeriv 2 u s)))
    (hQ : 0 < iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x))
    (hu3 : iteratedDeriv 3 u x ≠ 0)
    (hbranch : 0 < lam1 * (lam1 + 2 * lam2 * iteratedDeriv 2 u x)) :
    -deriv (evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v) x =
      (-(lam1 + 2 * lam2 * iteratedDeriv 2 u x) /
        (lam1 ^ 2 *
          Real.sqrt (iteratedDeriv 2 u x * (lam1 + lam2 * iteratedDeriv 2 u x)))) *
        iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS lam1 lam2) u) x := by
  have hA : lam1 + 2 * lam2 * iteratedDeriv 2 u x ≠ 0 := right_ne_zero_of_mul hbranch.ne'
  have h := subcase11_potentialisation_link_core hU hxU hlam1 hu hv hlink hQ hu3 hA
  simp only [sign_pos hbranch, SignType.coe_one] at h
  rw [h]
  ring

private lemma subcase11_exp_profile_setup (lam1 : ℝ) (hlam1_sq : lam1 ^ 2 = 1) :
    let u : ℝ → ℝ := fun s ↦
      (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - lam1 * s ^ 2 / 4
    let v : ℝ → ℝ := fun s ↦ -(Real.exp (2 * s) + Real.exp (-2 * s)) / 4
    ContDiff ℝ 5 u ∧ ContDiff ℝ 4 v ∧
      (∀ s, iteratedDeriv 2 u s = (Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - lam1 / 2) ∧
      (∀ s, iteratedDeriv 3 u s = (Real.exp (2 * s) - Real.exp (-2 * s)) / 2) ∧
      (∀ s ∈ Set.Ioi (0 : ℝ), deriv v s =
        -(2 / lam1 ^ 2) * Real.sqrt (iteratedDeriv 2 u s * (lam1 + 1 * iteratedDeriv 2 u s))) ∧
      0 < iteratedDeriv 2 u 1 * (lam1 + 1 * iteratedDeriv 2 u 1) ∧
      iteratedDeriv 3 u 1 ≠ 0 ∧
      lam1 + 2 * 1 * iteratedDeriv 2 u 1 = (Real.exp 2 + Real.exp (-2)) / 2 := by
  intro u v
  have hexp_p : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.exp (2 * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hexp_m : ContDiff ℝ ⊤ (fun s : ℝ ↦ Real.exp (-2 * s)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hid : ContDiff ℝ ⊤ (fun s : ℝ ↦ s) := contDiff_id
  have hu_cd : ContDiff ℝ 5 u := by
    have hpoly : ContDiff ℝ ⊤ (fun s : ℝ ↦ lam1 * s ^ 2 / 4) :=
      (contDiff_const.mul (hid.pow 2)).div_const 4
    exact (((hexp_p.add hexp_m).div_const 16).sub hpoly).of_le le_top
  have hv_cd : ContDiff ℝ 4 v :=
    (((hexp_p.add hexp_m).neg).div_const 4).of_le le_top
  have he2p : ∀ s, HasDerivAt (fun t ↦ Real.exp (2 * t)) (2 * Real.exp (2 * s)) s := fun s ↦ by
    have h := (Real.hasDerivAt_exp (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)
    exact hasDerivAt_of_eq h (fun _ ↦ rfl) (by ring)
  have he2m : ∀ s, HasDerivAt (fun t ↦ Real.exp (-2 * t)) (-2 * Real.exp (-2 * s)) s := fun s ↦ by
    have h := (Real.hasDerivAt_exp (-2 * s)).comp s ((hasDerivAt_id s).const_mul (-2))
    exact hasDerivAt_of_eq h (fun _ ↦ rfl) (by ring)
  have hdv : ∀ s, deriv v s = -(Real.exp (2 * s) - Real.exp (-2 * s)) / 2 := fun s ↦ by
    have hd := (((he2p s).add (he2m s)).neg).div_const 4
    exact (hasDerivAt_of_eq hd (fun _ ↦ rfl) (by ring)).deriv
  have hdu1 : deriv u = fun s ↦ (Real.exp (2 * s) - Real.exp (-2 * s)) / 8 - lam1 * s / 2 := by
    ext s
    have hd := (((he2p s).add (he2m s)).div_const 16).sub
      (((hasDerivAt_sq' (hasDerivAt_id s)).const_mul lam1).div_const 4)
    exact (hasDerivAt_of_eq hd (fun _ ↦ rfl) (by simp only [id_eq]; ring)).deriv
  have hdu2 : iteratedDeriv 2 u =
      fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - lam1 / 2 := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdu1]
    have hd := (((he2p s).sub (he2m s)).div_const 8).sub ((hasDerivAt_id s).const_mul (lam1 / 2))
    exact (hasDerivAt_of_eq hd (fun _ ↦ by dsimp [Pi.sub_apply]; ring) (by ring)).deriv
  have hdu3 : iteratedDeriv 3 u = fun s ↦ (Real.exp (2 * s) - Real.exp (-2 * s)) / 2 := by
    ext s
    rw [iteratedDeriv_succ (n := 2), hdu2]
    have hd := (((he2p s).add (he2m s)).div_const 4).sub_const (lam1 / 2)
    exact (hasDerivAt_of_eq hd (fun _ ↦ rfl) (by ring)).deriv
  have hQ_id : ∀ s, iteratedDeriv 2 u s * (lam1 + 1 * iteratedDeriv 2 u s) =
      ((Real.exp (2 * s) - Real.exp (-2 * s)) / 4) ^ 2 := fun s ↦ by
    rw [hdu2]
    have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
      rw [← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
    calc ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - lam1 / 2) *
          (lam1 + 1 * ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - lam1 / 2))
        = (Real.exp (2 * s) ^ 2 + Real.exp (-2 * s) ^ 2 +
            2 * (Real.exp (2 * s) * Real.exp (-2 * s)) - 4 * lam1 ^ 2) / 16 := by ring
      _ = (Real.exp (2 * s) ^ 2 + Real.exp (-2 * s) ^ 2 + 2 - 4) / 16 := by
          rw [hprod, hlam1_sq]; ring
      _ = ((Real.exp (2 * s) - Real.exp (-2 * s)) / 4) ^ 2 := by
          rw [show Real.exp (2 * s) ^ 2 + Real.exp (-2 * s) ^ 2 + 2 - 4 =
            Real.exp (2 * s) ^ 2 + Real.exp (-2 * s) ^ 2 -
              2 * (Real.exp (2 * s) * Real.exp (-2 * s)) by rw [hprod]; ring]
          ring
  have hdiff1 : 0 < Real.exp 2 - Real.exp (-2) := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))
  refine ⟨hu_cd, hv_cd, fun s ↦ congrFun hdu2 s, fun s ↦ congrFun hdu3 s, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs_pos : 0 < s := hs
    have hnonneg : 0 ≤ (Real.exp (2 * s) - Real.exp (-2 * s)) / 4 :=
      div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (by norm_num)
    rw [hdv s, hQ_id s, Real.sqrt_sq hnonneg, hlam1_sq]
    ring
  · rw [hQ_id 1]
    exact sq_pos_of_ne_zero (div_ne_zero (by simpa using hdiff1.ne') (by norm_num))
  · rw [hdu3]
    exact div_ne_zero (by simpa using hdiff1.ne') (by norm_num)
  · rw [hdu2]
    simp only [mul_one]
    ring

/-- Explicit non-vacuity witness for `subcase11_potentialisation_link` on the real branch
$\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) < 0$: with $\lambda_1 = -1$, $\lambda_2 = 1$,
$u(s) = \frac{e^{2s} + e^{-2s}}{16} + \frac{s^2}{4}$, and
$v(s) = -\frac{e^{2s} + e^{-2s}}{4}$ on $U = (0, \infty)$, every hypothesis of
`subcase11_potentialisation_link` holds simultaneously at $x = 1$. -/
theorem subcase11_potentialisation_link_witness :
    let u : ℝ → ℝ := fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 + s ^ 2 / 4
    let v : ℝ → ℝ := fun s ↦ -(Real.exp (2 * s) + Real.exp (-2 * s)) / 4
    (∀ s ∈ Set.Ioi (0 : ℝ), deriv v s = -(2 / (-1 : ℝ) ^ 2) *
      Real.sqrt (iteratedDeriv 2 u s * (-1 + 1 * iteratedDeriv 2 u s))) ∧
      0 < iteratedDeriv 2 u 1 * (-1 + 1 * iteratedDeriv 2 u 1) ∧
      iteratedDeriv 3 u 1 ≠ 0 ∧
      (-1 : ℝ) * (-1 + 2 * 1 * iteratedDeriv 2 u 1) < 0 ∧
      deriv (evalThirdOrder (subcase11ThirdOrderRHS (-1) 1) v) 1 =
        (-(-1 + 2 * 1 * iteratedDeriv 2 u 1) /
          ((-1 : ℝ) ^ 2 * Real.sqrt (iteratedDeriv 2 u 1 * (-1 + 1 * iteratedDeriv 2 u 1)))) *
          iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS (-1) 1) u) 1 := by
  obtain ⟨hu_cd, hv_cd, _, _, hlink, hQ, hu3, hA⟩ := subcase11_exp_profile_setup (-1) (by norm_num)
  have hbranch : (-1 : ℝ) * (-1 + 2 * 1 * iteratedDeriv 2
      (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - (-1) * s ^ 2 / 4) 1) < 0 := by
    rw [hA]
    have hpos : 0 < Real.exp 2 + Real.exp (-2) := add_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith
  have hu_eq : (fun s : ℝ ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 + s ^ 2 / 4) =
      fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - (-1) * s ^ 2 / 4 := by
    ext s; ring
  rw [hu_eq]
  refine ⟨hlink, hQ, hu3, hbranch, ?_⟩
  exact subcase11_potentialisation_link isOpen_Ioi (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    (by norm_num) hu_cd hv_cd hlink hQ hu3 hbranch

/-- Counterexample refuting the literal principal-root Subcase 1.1 compatibility identity
(3.1)–(3.3) on the positive branch $\lambda_1(\lambda_1 + 2\lambda_2 u_{xx}) > 0$: with
$\lambda_1 = \lambda_2 = 1$, $u(s) = \frac{e^{2s} + e^{-2s}}{16} - \frac{s^2}{4}$, and
$v(s) = -\frac{e^{2s} + e^{-2s}}{4}$, eq. (3.3) holds everywhere on $(0, \infty)$ and
$0 < \lambda_1(\lambda_1 + 2\lambda_2 u_{xx}(1))$, yet the positive-root RHS and LHS of the
potentialised compatibility relation differ in sign at $x = 1$. -/
theorem subcase11_printed_pos_branch_counterexample :
    let u : ℝ → ℝ := fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - s ^ 2 / 4
    let v : ℝ → ℝ := fun s ↦ -(Real.exp (2 * s) + Real.exp (-2 * s)) / 4
    (∀ s ∈ Set.Ioi (0 : ℝ), deriv v s = -(2 / (1 : ℝ) ^ 2) *
      Real.sqrt (iteratedDeriv 2 u s * (1 + 1 * iteratedDeriv 2 u s))) ∧
      0 < (1 : ℝ) * (1 + 2 * 1 * iteratedDeriv 2 u 1) ∧
      deriv (evalThirdOrder (subcase11ThirdOrderRHS 1 1) v) 1 ≠
        (-(1 + 2 * 1 * iteratedDeriv 2 u 1) /
          ((1 : ℝ) ^ 2 * Real.sqrt (iteratedDeriv 2 u 1 * (1 + 1 * iteratedDeriv 2 u 1)))) *
          iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS 1 1) u) 1 := by
  obtain ⟨hu_cd, hv_cd, hdu2, hdu3, hlink, hQ, hu3, hA⟩ :=
    subcase11_exp_profile_setup 1 (by norm_num)
  have hu_eq : (fun s : ℝ ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - s ^ 2 / 4) =
      fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4 := by
    ext s; ring
  rw [hu_eq]
  have hbranch : 0 < (1 : ℝ) * (1 + 2 * 1 * iteratedDeriv 2
      (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) 1) := by
    rw [hA]
    linarith [Real.exp_pos (2 : ℝ), Real.exp_pos (-2 : ℝ)]
  refine ⟨hlink, hbranch, ?_⟩
  have hneg := subcase11_potentialisation_link_pos_branch isOpen_Ioi
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num) hu_cd hv_cd hlink hQ hu3 hbranch
  have hcore_ev : evalThirdOrder (fnThirdOrderG1RHS 1 1)
      (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) =ᶠ[𝓝 1]
      fun s ↦ (Real.exp (8 * s) - 4 * Real.exp (4 * s) + 6 -
        4 * Real.exp (-4 * s) + Real.exp (-8 * s)) / 1024 := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with s hs
    have hs_pos : 0 < s := hs
    have hdiff_s : Real.exp (2 * s) - Real.exp (-2 * s) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))).ne'
    have hprod : Real.exp (2 * s) * Real.exp (-2 * s) = 1 := by
      rw [← Real.exp_add, show 2 * s + -2 * s = 0 by ring, Real.exp_zero]
    have hexp4 : Real.exp (4 * s) = Real.exp (2 * s) ^ 2 := by
      rw [show (4 * s : ℝ) = ((2 : ℕ) : ℝ) * (2 * s) by ring, Real.exp_nat_mul]
    have hexp8 : Real.exp (8 * s) = Real.exp (2 * s) ^ 4 := by
      rw [show (8 * s : ℝ) = ((4 : ℕ) : ℝ) * (2 * s) by ring, Real.exp_nat_mul]
    have hexp_m4 : Real.exp (-4 * s) = Real.exp (-2 * s) ^ 2 := by
      rw [show (-4 * s : ℝ) = ((2 : ℕ) : ℝ) * (-2 * s) by ring, Real.exp_nat_mul]
    have hexp_m8 : Real.exp (-8 * s) = Real.exp (-2 * s) ^ 4 := by
      rw [show (-8 * s : ℝ) = ((4 : ℕ) : ℝ) * (-2 * s) by ring, Real.exp_nat_mul]
    simp only [evalThirdOrder_apply, fnThirdOrderG1RHS_apply, hdu2 s, hdu3 s]
    have hQ_s : ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2) *
        (1 + 1 * ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2)) =
        ((Real.exp (2 * s) - Real.exp (-2 * s)) / 4) ^ 2 := by
      rw [show ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2) *
            (1 + 1 * ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2)) =
          ((Real.exp (2 * s) - Real.exp (-2 * s)) / 4) ^ 2 +
            (Real.exp (2 * s) * Real.exp (-2 * s) - 1) / 4 by ring, hprod]
      ring
    have hfrac : (((Real.exp (2 * s) - Real.exp (-2 * s)) / 4) ^ 2) ^ 3 /
        ((Real.exp (2 * s) - Real.exp (-2 * s)) / 2) ^ 2 =
        (Real.exp (2 * s) - Real.exp (-2 * s)) ^ 4 / 1024 := by
      field_simp [hdiff_s]; ring
    have hnum_eq : (Real.exp (2 * s) - Real.exp (-2 * s)) ^ 4 =
        Real.exp (2 * s) ^ 4 - 4 * Real.exp (2 * s) ^ 2 + 6 -
          4 * Real.exp (-2 * s) ^ 2 + Real.exp (-2 * s) ^ 4 := by
      calc (Real.exp (2 * s) - Real.exp (-2 * s)) ^ 4
          = Real.exp (2 * s) ^ 4 - 4 * (Real.exp (2 * s) ^ 2 * (Real.exp (2 * s) *
              Real.exp (-2 * s))) + 6 * (Real.exp (2 * s) * Real.exp (-2 * s)) ^ 2 -
            4 * ((Real.exp (2 * s) * Real.exp (-2 * s)) * Real.exp (-2 * s) ^ 2) +
            Real.exp (-2 * s) ^ 4 := by ring
        _ = Real.exp (2 * s) ^ 4 - 4 * Real.exp (2 * s) ^ 2 + 6 -
            4 * Real.exp (-2 * s) ^ 2 + Real.exp (-2 * s) ^ 4 := by rw [hprod]; ring
    rw [show ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2) ^ 3 /
          ((Real.exp (2 * s) - Real.exp (-2 * s)) / 2) ^ 2 *
          (1 + 1 * ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2)) ^ 3 =
        (((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2) *
          (1 + 1 * ((Real.exp (2 * s) + Real.exp (-2 * s)) / 4 - 1 / 2))) ^ 3 /
          ((Real.exp (2 * s) - Real.exp (-2 * s)) / 2) ^ 2 by ring,
      hQ_s, hfrac, hnum_eq, hexp4, hexp8, hexp_m4, hexp_m8]
  have hd_core : iteratedDeriv 2 (fun s : ℝ ↦ (Real.exp (8 * s) - 4 * Real.exp (4 * s) + 6 -
      4 * Real.exp (-4 * s) + Real.exp (-8 * s)) / 1024) 1 =
      (Real.exp 8 - Real.exp 4 - Real.exp (-4) + Real.exp (-8)) / 16 := by
    have hec : ∀ (c s : ℝ),
        HasDerivAt (fun t ↦ Real.exp (c * t)) (c * Real.exp (c * s)) s := fun c s ↦
      hasDerivAt_of_eq ((Real.hasDerivAt_exp (c * s)).comp s ((hasDerivAt_id s).const_mul c))
        (fun _ ↦ rfl) (by ring)
    have hd1 : deriv (fun s : ℝ ↦ (Real.exp (8 * s) - 4 * Real.exp (4 * s) + 6 -
        4 * Real.exp (-4 * s) + Real.exp (-8 * s)) / 1024) =
        fun s ↦ (Real.exp (8 * s) - 2 * Real.exp (4 * s) +
          2 * Real.exp (-4 * s) - Real.exp (-8 * s)) / 128 := by
      ext s
      have h := (((((hec 8 s).sub ((hec 4 s).const_mul 4)).add_const 6).sub
        ((hec (-4) s).const_mul 4)).add (hec (-8) s)).div_const 1024
      exact (hasDerivAt_of_eq h (fun _ ↦ rfl) (by ring)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have h := ((((hec 8 1).sub ((hec 4 1).const_mul 2)).add ((hec (-4) 1).const_mul 2)).sub
      (hec (-8) 1)).div_const 128
    exact (hasDerivAt_of_eq h (fun _ ↦ rfl) (by simp only [mul_one]; ring)).deriv
  have hd2_pos : 0 < iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS 1 1)
      (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4)) 1 := by
    rw [hcore_ev.iteratedDeriv_eq 2, hd_core]
    have ht1 : 1 < Real.exp 4 := Real.one_lt_exp_iff.mpr (by norm_num)
    have ht3 : 1 < Real.exp 12 := Real.one_lt_exp_iff.mpr (by norm_num)
    have he_rel : Real.exp 8 - Real.exp 4 - Real.exp (-4) + Real.exp (-8) =
        (Real.exp 4 - 1) * (Real.exp 12 - 1) * Real.exp (-8) := by
      have h1 : Real.exp 4 * Real.exp (-8) = Real.exp (-4) := by rw [← Real.exp_add]; ring_nf
      have h2 : Real.exp 12 * Real.exp (-8) = Real.exp 4 := by rw [← Real.exp_add]; ring_nf
      have h3 : Real.exp 16 * Real.exp (-8) = Real.exp 8 := by rw [← Real.exp_add]; ring_nf
      have h4 : Real.exp 4 * Real.exp 12 = Real.exp 16 := by rw [← Real.exp_add]; ring_nf
      calc Real.exp 8 - Real.exp 4 - Real.exp (-4) + Real.exp (-8)
          = Real.exp 16 * Real.exp (-8) - Real.exp 12 * Real.exp (-8) -
              Real.exp 4 * Real.exp (-8) + Real.exp (-8) := by rw [h1, h2, h3]
        _ = (Real.exp 4 - 1) * (Real.exp 12 - 1) * Real.exp (-8) := by rw [← h4]; ring
    rw [he_rel]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr ht1) (sub_pos.mpr ht3)) (Real.exp_pos _))
      (by norm_num)
  have hrhs_ne : (-(1 + 2 * 1 * iteratedDeriv 2
      (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) 1) /
        ((1 : ℝ) ^ 2 * Real.sqrt (iteratedDeriv 2
          (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) 1 *
          (1 + 1 * iteratedDeriv 2
            (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) 1)))) *
      iteratedDeriv 2 (evalThirdOrder (fnThirdOrderG1RHS 1 1)
        (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4)) 1 ≠ 0 := by
    have hA_ne : 1 + 2 * 1 * iteratedDeriv 2
        (fun s ↦ (Real.exp (2 * s) + Real.exp (-2 * s)) / 16 - 1 * s ^ 2 / 4) 1 ≠ 0 := by
      rw [hA]
      exact (div_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) (by norm_num)).ne'
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hA_ne)
      (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr hQ).ne')) hd2_pos.ne'
  intro heq
  rw [heq] at hneg
  exact hrhs_ne (by linarith)

/-- Right-hand side of the second-order fully-nonlinear evolution equation (3.4) in Subcase 1.1:
$v_t = -(1 + \lambda_1^2\lambda_2 v_x^2)\frac{v_x^2}{v_{xx}} - v$. -/
noncomputable def subcase11SecondOrderRHS (lam1 lam2 : ℝ) (v₀ v₁ v₂ : ℝ) : ℝ :=
  -(1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2 / v₂ - v₀

theorem subcase11SecondOrderRHS_def (lam1 lam2 : ℝ) :
    subcase11SecondOrderRHS lam1 lam2 =
      fun v₀ v₁ v₂ ↦ -(1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2 / v₂ - v₀ := by
  rfl

@[simp, grind =]
theorem subcase11SecondOrderRHS_apply (lam1 lam2 v₀ v₁ v₂ : ℝ) :
    subcase11SecondOrderRHS lam1 lam2 v₀ v₁ v₂ =
      -(1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2 / v₂ - v₀ := by
  rfl

/-- Regular fourth-order jet domain $\{1 + \lambda_1^2\lambda_2 v_x^2 > 0,\, v_{xx} \ne 0\}$
for Lie-Bäcklund invariance in Subcase 1.1. -/
def subcase11Domain4 (lam1 lam2 : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  {p | 0 < 1 + lam1 ^ 2 * lam2 * p.2.2.1 ^ 2 ∧ p.2.2.2 ≠ 0}

/-- Regular third-order jet domain $\{1 + \lambda_1^2\lambda_2 v_x^2 > 0,\, v_{xx} \ne 0\}$
for the recursion operator $R_{11}$ in Subcase 1.1. -/
def subcase11Domain3 (lam1 lam2 : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < 1 + lam1 ^ 2 * lam2 * p.2.1 ^ 2 ∧ p.2.2 ≠ 0}

/-! ### Private partial and flow derivatives for Subcase 1.1 -/

private theorem subcase11_partials (lam1 lam2 v₀ v₁ v₂ : ℝ) (hv₂ : v₂ ≠ 0) :
    partialU (subcase11SecondOrderRHS lam1 lam2) v₀ v₁ v₂ = -1 ∧
    partialUx (subcase11SecondOrderRHS lam1 lam2) v₀ v₁ v₂ =
      -(2 * v₁ + 4 * lam1 ^ 2 * lam2 * v₁ ^ 3) / v₂ ∧
    partialUxx (subcase11SecondOrderRHS lam1 lam2) v₀ v₁ v₂ =
      (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2 / v₂ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [partialU_apply, subcase11SecondOrderRHS_apply]
    have hd := (hasDerivAt_const v₀ (-(1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2 / v₂)).sub
      (hasDerivAt_id v₀)
    exact (hasDerivAt_of_eq hd (fun _ ↦ rfl) (by ring)).deriv
  · simp only [partialUx_apply, subcase11SecondOrderRHS_apply]
    have ha := (((hasDerivAt_sq' (hasDerivAt_id v₁)).const_mul (lam1 ^ 2 * lam2)).const_add 1).neg
    exact (hasDerivAt_of_eq (((ha.mul (hasDerivAt_sq' (hasDerivAt_id v₁))).div_const v₂).sub_const
      v₀) (fun _ ↦ rfl) (by simp only [id_eq, Pi.neg_apply]; ring)).deriv
  · simp only [partialUxx_apply, subcase11SecondOrderRHS_apply]
    have hq := ((hasDerivAt_const v₂ (-(1 + lam1 ^ 2 * lam2 * v₁ ^ 2) * v₁ ^ 2)).div
      (hasDerivAt_id v₂) hv₂).sub_const v₀
    exact (hasDerivAt_of_eq hq (fun _ ↦ rfl)
      (by simp only [id_eq]; field_simp [hv₂]; ring)).deriv

private theorem subcase11_flow_derivs (lam1 lam2 : ℝ) {x : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v)
    (hv₂ : iteratedDeriv 2 v x ≠ 0) :
    let v₁ := deriv v x; let v₂ := iteratedDeriv 2 v x
    let v₃ := iteratedDeriv 3 v x; let v₄ := iteratedDeriv 4 v x
    let W := 1 + lam1 ^ 2 * lam2 * v₁ ^ 2
    deriv (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) x =
      -(4 * lam1 ^ 2 * lam2 * v₁ ^ 2 + 3) * v₁ + W * v₁ ^ 2 * v₃ / v₂ ^ 2 ∧
    iteratedDeriv 2 (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) x =
      -(12 * lam1 ^ 2 * lam2 * v₁ ^ 2 + 3) * v₂ +
        ((2 * lam1 ^ 2 * lam2 * v₁ * v₂ * v₁ ^ 2 + W * (2 * v₁ * v₂)) * v₃ +
          W * v₁ ^ 2 * v₄) / v₂ ^ 2 -
        2 * W * v₁ ^ 2 * v₃ ^ 2 / v₂ ^ 3 := by
  let v₁f := deriv v; let v₂f := iteratedDeriv 2 v
  let v₃f := iteratedDeriv 3 v; let v₄f := iteratedDeriv 4 v
  have hv₀ := hasDerivAt_0 hv (by norm_num)
  have hv₁ := hasDerivAt_1 hv (by norm_num)
  have hv₂d := hasDerivAt_iteratedDeriv 2 hv (by norm_num)
  have hv₃d := hasDerivAt_iteratedDeriv 3 hv (by norm_num)
  have hv₂_ev : ∀ᶠ s in 𝓝 x, v₂f s ≠ 0 := (hv₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hv₂)
  let Wf : ℝ → ℝ := fun s ↦ 1 + lam1 ^ 2 * lam2 * v₁f s ^ 2
  have hWf : ∀ s, HasDerivAt Wf (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s) s := fun s ↦
    hasDerivAt_of_eq (((hasDerivAt_sq' (hv₁ s)).const_mul (lam1 ^ 2 * lam2)).const_add 1)
      (fun _ ↦ rfl) (by ring)
  let d1F : ℝ → ℝ := fun s ↦
    -(4 * lam1 ^ 2 * lam2 * v₁f s ^ 2 + 3) * v₁f s + Wf s * v₁f s ^ 2 * v₃f s / v₂f s ^ 2
  have hd1F_ev : ∀ᶠ s in 𝓝 x,
      HasDerivAt (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) (d1F s) s := by
    filter_upwards [hv₂_ev] with s hv2s
    have hq := (((hWf s).neg.mul (hasDerivAt_sq' (hv₁ s))).div (hv₂d s) hv2s).sub (hv₀ s)
    exact hasDerivAt_of_eq hq
      (fun _ ↦ by simp only [evalSecondOrder_apply, subcase11SecondOrderRHS_apply]; rfl)
      (by
        dsimp [d1F, Wf, v₁f, v₂f, v₃f] at hv2s ⊢
        field_simp [hv2s]
        ring)
  have hd2F := by
    have ha := (((hasDerivAt_sq' (hv₁ x)).const_mul (4 * lam1 ^ 2 * lam2)).const_add 3).neg
    have ht3 := (((hWf x).mul (hasDerivAt_sq' (hv₁ x))).mul (hv₃d x)).div
      (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂)
    exact hasDerivAt_of_eq ((ha.mul (hv₁ x)).add ht3) (g := d1F)
      (fun s ↦ by dsimp [d1F, Wf, v₁f, v₂f, v₃f]; ring) rfl
  refine ⟨(hd1F_ev.self_of_nhds).deriv, ?_⟩
  rw [iteratedDeriv_two_eq_of_eventually hd1F_ev hd2F]
  dsimp [Wf, v₁f, v₂f, v₃f, v₄f]
  field_simp [hv₂]
  ring

/-- Theorem (Subcase 1.1, eqs. (3.4)–(3.5)): the second-order fully-nonlinear evolution equation
$v_t = -(1 + \lambda_1^2\lambda_2 v_x^2)\frac{v_x^2}{v_{xx}} - v$ admits the third-order
Lie-Bäcklund symmetry generator (3.5) on `{1 + λ₁²λ₂ v_x² > 0, v_{xx} ≠ 0}`. -/
theorem subcase11_isLieBacklundSymmetry (lam1 lam2 : ℝ) :
    IsLieBacklundSymmetryOn (subcase11SecondOrderRHS lam1 lam2)
      (subcase11ThirdOrderRHS lam1 lam2) (subcase11Domain4 lam1 lam2) := by
  rw [isLieBacklundSymmetryOn_iff]
  intro v hv x ⟨hWpos, hv₂⟩
  have hv₄ : ContDiff ℝ 4 v := hv.of_le (by norm_num)
  obtain ⟨hd1F, hd2F⟩ := subcase11_flow_derivs lam1 lam2 hv₄ hv₂
  obtain ⟨hpU, hpUx, hpUxx⟩ :=
    subcase11_partials lam1 lam2 (v x) (deriv v x) (iteratedDeriv 2 v x) hv₂
  let v₁f := deriv v; let v₂f := iteratedDeriv 2 v
  let v₃f := iteratedDeriv 3 v; let v₄f := iteratedDeriv 4 v; let v₅f := iteratedDeriv 5 v
  have hv₁ := hasDerivAt_1 hv (by norm_num)
  have hv₂d := hasDerivAt_iteratedDeriv 2 hv (by norm_num)
  have hv₃d := hasDerivAt_iteratedDeriv 3 hv (by norm_num)
  have hv₄d := hasDerivAt_iteratedDeriv 4 hv (by norm_num)
  let Wf : ℝ → ℝ := fun s ↦ 1 + lam1 ^ 2 * lam2 * v₁f s ^ 2
  have hWf : ∀ s, HasDerivAt Wf (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s) s := fun s ↦
    hasDerivAt_of_eq (((hasDerivAt_sq' (hv₁ s)).const_mul (lam1 ^ 2 * lam2)).const_add 1)
      (fun _ ↦ rfl) (by ring)
  have hW_ev : ∀ᶠ s in 𝓝 x, 0 < Wf s := (hWf x).continuousAt.eventually (Ioi_mem_nhds hWpos)
  have hv₂_ev : ∀ᶠ s in 𝓝 x, v₂f s ≠ 0 := (hv₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hv₂)
  let d2F : ℝ → ℝ := fun s ↦
    -(12 * lam1 ^ 2 * lam2 * v₁f s ^ 2 + 3) * v₂f s +
      ((2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s * v₁f s ^ 2 + Wf s * (2 * v₁f s * v₂f s)) * v₃f s +
        Wf s * v₁f s ^ 2 * v₄f s) / v₂f s ^ 2 -
      2 * Wf s * v₁f s ^ 2 * v₃f s ^ 2 / v₂f s ^ 3
  have hd2F_ev :
      iteratedDeriv 2 (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) =ᶠ[𝓝 x] d2F :=
    hv₂_ev.mono fun s hv2s ↦ (subcase11_flow_derivs lam1 lam2 hv₄ hv2s).2
  have hd3F := by
    have ha1 := (((hasDerivAt_sq' (hv₁ x)).const_mul (12 * lam1 ^ 2 * lam2)).const_add 3).neg
    have hb1a :=
      (((hv₁ x).const_mul (2 * lam1 ^ 2 * lam2)).mul (hv₂d x)).mul (hasDerivAt_sq' (hv₁ x))
    have hb1b := (hWf x).mul (((hv₁ x).const_mul 2).mul (hv₂d x))
    have hb := ((hb1a.add hb1b).mul (hv₃d x) |>.add
      (((hWf x).mul (hasDerivAt_sq' (hv₁ x))).mul (hv₄d x))).div
      (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂)
    have hc := ((((hWf x).const_mul 2).mul (hasDerivAt_sq' (hv₁ x))).mul
      (hasDerivAt_sq' (hv₃d x))).div (hasDerivAt_cube' (hv₂d x)) (pow_ne_zero 3 hv₂)
    exact hasDerivAt_of_eq (((ha1.mul (hv₂d x)).add hb).sub hc) (g := d2F)
      (fun s ↦ by dsimp [d2F, Wf, v₁f, v₂f, v₃f, v₄f]; ring) rfl
  let Bv : ℝ → ℝ := fun s ↦ v₁f s ^ 3 * v₃f s / v₂f s ^ 3 - 3 * v₁f s ^ 2 / v₂f s
  let d1Bv : ℝ → ℝ := fun s ↦
    3 * v₁f s ^ 2 * v₃f s / v₂f s ^ 2 + v₁f s ^ 3 * v₄f s / v₂f s ^ 3 -
      3 * v₁f s ^ 3 * v₃f s ^ 2 / v₂f s ^ 4 - 6 * v₁f s + 3 * v₁f s ^ 2 * v₃f s / v₂f s ^ 2
  have hd1Bv_ev : ∀ᶠ s in 𝓝 x, HasDerivAt Bv (d1Bv s) s := by
    filter_upwards [hv₂_ev] with s hv2s
    have hq1 := ((hasDerivAt_cube' (hv₁ s)).mul (hv₃d s)).div (hasDerivAt_cube' (hv₂d s))
      (pow_ne_zero 3 hv2s)
    exact hasDerivAt_of_eq (hq1.sub (((hasDerivAt_sq' (hv₁ s)).const_mul 3).div (hv₂d s) hv2s))
      (fun _ ↦ rfl)
      (by dsimp [d1Bv, v₁f, v₂f, v₃f, v₄f] at hv2s ⊢; field_simp [hv2s]; ring)
  have hd2Bv := by
    have ht1 := (((hasDerivAt_sq' (hv₁ x)).const_mul 3).mul (hv₃d x)).div
      (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂)
    have ht2 := ((hasDerivAt_cube' (hv₁ x)).mul (hv₄d x)).div (hasDerivAt_cube' (hv₂d x))
      (pow_ne_zero 3 hv₂)
    have hnum3 := ((hasDerivAt_cube' (hv₁ x)).const_mul 3).mul (hasDerivAt_sq' (hv₃d x))
    have hden3 : HasDerivAt (fun s ↦ v₂f s ^ 4) (4 * v₂f x ^ 3 * v₃f x) x := by
      convert (hv₂d x).pow 4 using 1
    exact hasDerivAt_of_eq
      ((((ht1.add ht2).sub (hnum3.div hden3 (pow_ne_zero 4 hv₂))).sub
        ((hv₁ x).const_mul 6)).add ht1) (g := d1Bv) (fun _ ↦ rfl) rfl
  let d1Eta : ℝ → ℝ := fun s ↦
    (lam1 ^ 3 / 4) *
      ((3 / 2 : ℝ) * Wf s ^ (1 / 2 : ℝ) * (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s) * Bv s +
        Wf s ^ (3 / 2 : ℝ) * d1Bv s)
  have hd1Eta_ev : ∀ᶠ s in 𝓝 x,
      HasDerivAt (evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v) (d1Eta s) s := by
    filter_upwards [hW_ev, hd1Bv_ev] with s hWs hBvs
    have hW32 := hasDerivAt_rpow_of_pos (3 / 2 : ℝ) (hWf s) hWs
    have hnorm : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
    rw [hnorm] at hW32
    exact hasDerivAt_of_eq ((hW32.const_mul (lam1 ^ 3 / 4)).mul hBvs)
      (fun _ ↦ by simp only [evalThirdOrder_apply, subcase11ThirdOrderRHS_apply]; rfl)
      (by dsimp [d1Eta]; ring)
  have hd2Eta := by
    have hW12 := hasDerivAt_rpow_of_pos (1 / 2 : ℝ) (hWf x) hWpos
    have hW32 := hasDerivAt_rpow_of_pos (3 / 2 : ℝ) (hWf x) hWpos
    have h2 := ((hv₁ x).const_mul (2 * lam1 ^ 2 * lam2)).mul (hv₂d x)
    exact hasDerivAt_of_eq
      (((((hW12.const_mul (3 / 2 : ℝ)).mul h2).mul (hd1Bv_ev.self_of_nhds)).add
        (hW32.mul hd2Bv)).const_mul (lam1 ^ 3 / 4)) (g := d1Eta) (fun _ ↦ rfl) rfl
  have hpEta0 :
      deriv (fun w ↦ subcase11ThirdOrderRHS lam1 lam2 x w (v₁f x) (v₂f x) (v₃f x)) (v x) = 0 := by
    simp [subcase11ThirdOrderRHS_apply]
  have hpEta1 :
      deriv (fun w ↦ subcase11ThirdOrderRHS lam1 lam2 x (v x) w (v₂f x) (v₃f x)) (v₁f x) =
      (lam1 ^ 3 / 4) * ((3 / 2 : ℝ) * Wf x ^ (1 / 2 : ℝ) * (2 * lam1 ^ 2 * lam2 * v₁f x) * Bv x +
        Wf x ^ (3 / 2 : ℝ) * (3 * v₁f x ^ 2 * v₃f x / v₂f x ^ 3 - 6 * v₁f x / v₂f x)) := by
    have hW1 := (((hasDerivAt_sq' (hasDerivAt_id (v₁f x))).const_mul (lam1 ^ 2 * lam2)).const_add 1)
    have hW32 := hasDerivAt_rpow_of_pos (3 / 2 : ℝ) hW1 hWpos
    have hnorm : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
    rw [hnorm] at hW32
    have hB := ((((hasDerivAt_cube' (hasDerivAt_id (v₁f x))).mul_const (v₃f x)).div_const
      (v₂f x ^ 3)).sub (((hasDerivAt_sq' (hasDerivAt_id (v₁f x))).const_mul 3).div_const (v₂f x)))
    exact (hasDerivAt_of_eq ((hW32.const_mul (lam1 ^ 3 / 4)).mul hB)
      (fun _ ↦ by simp only [subcase11ThirdOrderRHS_apply]; rfl)
      (by simp only [id_eq]; dsimp [Wf, Bv]; ring)).deriv
  have hpEta2 :
      deriv (fun w ↦ subcase11ThirdOrderRHS lam1 lam2 x (v x) (v₁f x) w (v₃f x)) (v₂f x) =
      (lam1 ^ 3 / 4) * Wf x ^ (3 / 2 : ℝ) *
        (-3 * v₁f x ^ 3 * v₃f x / v₂f x ^ 4 + 3 * v₁f x ^ 2 / v₂f x ^ 2) := by
    have ha := (hasDerivAt_const (v₂f x) (v₁f x ^ 3 * v₃f x)).div
      (hasDerivAt_cube' (hasDerivAt_id (v₂f x))) (pow_ne_zero 3 hv₂)
    have hb := (hasDerivAt_const (v₂f x) (3 * v₁f x ^ 2)).div (hasDerivAt_id (v₂f x)) hv₂
    exact (hasDerivAt_of_eq ((ha.sub hb).const_mul ((lam1 ^ 3 / 4) * Wf x ^ (3 / 2 : ℝ)))
      (fun _ ↦ by simp only [subcase11ThirdOrderRHS_apply]; rfl)
      (by simp only [id_eq]; field_simp [hv₂]; ring)).deriv
  have hpEta3 :
      deriv (fun w ↦ subcase11ThirdOrderRHS lam1 lam2 x (v x) (v₁f x) (v₂f x) w) (v₃f x) =
      (lam1 ^ 3 / 4) * Wf x ^ (3 / 2 : ℝ) * (v₁f x ^ 3 / v₂f x ^ 3) := by
    have hB := ((((hasDerivAt_id (v₃f x)).const_mul (v₁f x ^ 3)).div_const (v₂f x ^ 3)).sub_const
      (3 * v₁f x ^ 2 / v₂f x)).const_mul ((lam1 ^ 3 / 4) * Wf x ^ (3 / 2 : ℝ))
    exact (hasDerivAt_of_eq hB (fun _ ↦ by simp only [subcase11ThirdOrderRHS_apply]; rfl)
      (by ring)).deriv
  have hd3F_eq : iteratedDeriv 3 (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) x =
      deriv d2F x := by
    rw [iteratedDeriv_succ (n := 2), hd2F_ev.deriv_eq]
  dsimp [v₁f, v₂f, v₃f, v₄f, v₅f] at *
  simp only [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply, hpU, hpUx, hpUxx,
    hpEta0, hpEta1, hpEta2, hpEta3, hd1F, hd2F, hd3F_eq, hd3F.deriv,
    (hd1Eta_ev.self_of_nhds).deriv, iteratedDeriv_two_eq_of_eventually hd1Eta_ev hd2Eta]
  simp only [evalThirdOrder_apply, subcase11ThirdOrderRHS_apply]
  dsimp [d1Eta, Bv, d1Bv, Wf, v₁f, v₂f, v₃f, v₄f, v₅f]
  have hnorm1 : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
  have hnorm2 : (3 / 2 - 1 : ℝ) = 1 / 2 := by norm_num
  rw [hnorm1, hnorm2, rpow_three_halves_eq hWpos, rpow_neg_half_eq hWpos]
  generalize hsW_eq : (1 + lam1 ^ 2 * lam2 * deriv v x ^ 2) ^ (1 / 2 : ℝ) = sW
  have hsW : sW ≠ 0 := by
    rw [← hsW_eq]
    exact (Real.rpow_pos_of_pos hWpos _).ne'
  have hsW2 : sW ^ 2 = 1 + lam1 ^ 2 * lam2 * deriv v x ^ 2 := by
    rw [← hsW_eq]
    exact rpow_half_sq hWpos.le
  field_simp [hv₂, hsW]
  ring_nf
  rw [hsW2]
  ring

/-! ### Integro-differential recursion operator $R_{11}$ and hierarchy flow -/

/-- Integro-differential recursion operator $R_{11}$ (eqs. (3.6a)–(3.6d)) for (3.4) in Subcase 1.1:
$$R_{11}[v] = \frac{\lambda_1^3}{4}(1+\lambda_1^2\lambda_2 v_x^2)^{1/2}\frac{v_x}{v_{xx}} D_x
- \frac{\lambda_1^5\lambda_2}{4}(1+\lambda_1^2\lambda_2 v_x^2)^{-1/2} v_x^2
+ v_x D_x^{-1}\circ \frac{\lambda_1^5\lambda_2}{4}(1+\lambda_1^2\lambda_2 v_x^2)^{-3/2} v_{xx}.$$ -/
noncomputable def subcase11RecursionOp (lam1 lam2 : ℝ) : IntegroDiffOp where
  g1 _v₀ v₁ v₂ := (lam1 ^ 3 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (1 / 2 : ℝ) * (v₁ / v₂)
  g0 _v₀ v₁ _v₂ :=
    -(lam1 ^ 5 * lam2 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (-(1 / 2 : ℝ)) * v₁ ^ 2
  symmFactor _v₀ v₁ _v₂ := v₁
  cosymmFactor _v₀ v₁ v₂ :=
    (lam1 ^ 5 * lam2 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (-(3 / 2 : ℝ)) * v₂

@[simp, grind =]
theorem subcase11RecursionOp_g1 (lam1 lam2 v₀ v₁ v₂ : ℝ) :
    (subcase11RecursionOp lam1 lam2).g1 v₀ v₁ v₂ =
      (lam1 ^ 3 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (1 / 2 : ℝ) * (v₁ / v₂) := by
  rfl

@[simp, grind =]
theorem subcase11RecursionOp_g0 (lam1 lam2 v₀ v₁ v₂ : ℝ) :
    (subcase11RecursionOp lam1 lam2).g0 v₀ v₁ v₂ =
      -(lam1 ^ 5 * lam2 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (-(1 / 2 : ℝ)) * v₁ ^ 2 := by
  rfl

@[simp, grind =]
theorem subcase11RecursionOp_symmFactor (lam1 lam2 v₀ v₁ v₂ : ℝ) :
    (subcase11RecursionOp lam1 lam2).symmFactor v₀ v₁ v₂ = v₁ := by
  rfl

@[simp, grind =]
theorem subcase11RecursionOp_cosymmFactor (lam1 lam2 v₀ v₁ v₂ : ℝ) :
    (subcase11RecursionOp lam1 lam2).cosymmFactor v₀ v₁ v₂ =
      (lam1 ^ 5 * lam2 / 4) * (1 + lam1 ^ 2 * lam2 * v₁ ^ 2) ^ (-(3 / 2 : ℝ)) * v₂ := by
  rfl

/-- Closed-form primitive
$\sigma(x) = -\frac{\lambda_1^5\lambda_2}{4}(1+\lambda_1^2\lambda_2 v_x^2)^{-1/2} v v_x$
for the nonlocal integral $D_x^{-1}(\Lambda[v] v_t)$ in Subcase 1.1. -/
noncomputable def subcase11Primitive (lam1 lam2 : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  -(lam1 ^ 5 * lam2 / 4) * (1 + lam1 ^ 2 * lam2 * deriv v s ^ 2) ^ (-(1 / 2 : ℝ)) *
    v s * deriv v s

/-- Derivative identity $\sigma'(s) = \Lambda[v](s) \cdot v_t(s)$ for `subcase11Primitive`. -/
theorem subcase11_hasDerivAt_primitive {lam1 lam2 s : ℝ} {v : ℝ → ℝ} (hv : ContDiff ℝ 3 v)
    (hW : 0 < 1 + lam1 ^ 2 * lam2 * deriv v s ^ 2) (hv₂ : iteratedDeriv 2 v s ≠ 0) :
    HasDerivAt (subcase11Primitive lam1 lam2 v)
      (evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v s *
        evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v s) s := by
  have hd0 := hasDerivAt_0 hv (by norm_num) s
  have hd1 := hasDerivAt_1 hv (by norm_num) s
  have hW_deriv := (((hasDerivAt_sq' hd1).const_mul (lam1 ^ 2 * lam2)).const_add 1)
  have hWrpow := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) hW_deriv hW
  have hprod := (((hWrpow.const_mul (-(lam1 ^ 5 * lam2 / 4))).mul hd0).mul hd1)
  have hnorm : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  rw [hnorm] at hprod
  refine hasDerivAt_of_eq hprod (fun _ ↦ rfl) ?_
  simp only [evalSecondOrder_apply, subcase11RecursionOp_cosymmFactor,
    subcase11SecondOrderRHS_apply, Pi.mul_apply]
  set w := 1 + lam1 ^ 2 * lam2 * deriv v s ^ 2 with hw_def
  rw [rpow_neg_half_eq hW, rpow_neg_three_halves_eq hW]
  set sW := w ^ (1 / 2 : ℝ)
  have hsW : sW ≠ 0 := (Real.rpow_pos_of_pos hW _).ne'
  have hsW2 : sW ^ 2 = w := rpow_half_sq hW.le
  field_simp [hv₂, hsW]
  dsimp only [w]
  ring

/-- First hierarchy flow $v_{t_1} = R_{11}[v](v_t)$ in Subcase 1.1 evaluated via the closed-form
primitive `subcase11Primitive`, matching the third-order evolution equation (3.2) pointwise. -/
theorem subcase11_hierarchyFlow_applyWithPrimitive {lam1 lam2 x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v)
    (hW : 0 < 1 + lam1 ^ 2 * lam2 * deriv v x ^ 2) (hv₂ : iteratedDeriv 2 v x ≠ 0) :
    (subcase11RecursionOp lam1 lam2).applyWithPrimitive v
        (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v)
        (subcase11Primitive lam1 lam2 v) x =
      evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v x := by
  let v₁f := deriv v; let v₂f := iteratedDeriv 2 v; let v₃f := iteratedDeriv 3 v
  have hv₀ := hasDerivAt_0 hv (by norm_num) x
  have hv₁ := hasDerivAt_1 hv (by norm_num) x
  have hv₂d := hasDerivAt_iteratedDeriv 2 hv (by norm_num) x
  let Wf : ℝ → ℝ := fun s ↦ 1 + lam1 ^ 2 * lam2 * v₁f s ^ 2
  have hWf : HasDerivAt Wf (2 * lam1 ^ 2 * lam2 * v₁f x * v₂f x) x :=
    hasDerivAt_of_eq (((hasDerivAt_sq' hv₁).const_mul (lam1 ^ 2 * lam2)).const_add 1)
      (fun _ ↦ rfl) (by ring)
  have hdF : HasDerivAt (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v)
      (-(4 * lam1 ^ 2 * lam2 * v₁f x ^ 2 + 3) * v₁f x + Wf x * v₁f x ^ 2 * v₃f x / v₂f x ^ 2) x :=
    hasDerivAt_of_eq (((hWf.neg.mul (hasDerivAt_sq' hv₁)).div hv₂d hv₂).sub hv₀)
      (fun _ ↦ by simp only [evalSecondOrder_apply, subcase11SecondOrderRHS_apply]; rfl)
      (by
        dsimp [Wf, v₁f, v₂f, v₃f]
        field_simp [hv₂]
        ring)
  simp only [IntegroDiffOp.applyWithPrimitive_eval, evalSecondOrder_apply, evalThirdOrder_apply,
    subcase11RecursionOp_g1, subcase11RecursionOp_g0, subcase11RecursionOp_symmFactor,
    subcase11SecondOrderRHS_apply, subcase11ThirdOrderRHS_apply, subcase11Primitive, hdF.deriv]
  rw [rpow_three_halves_eq hW, rpow_neg_half_eq hW]
  set sW : ℝ := Wf x ^ (1 / 2 : ℝ)
  have hsW : sW ≠ 0 := (Real.rpow_pos_of_pos hW _).ne'
  have hsW2 : sW ^ 2 = Wf x := rpow_half_sq hW.le
  dsimp [Wf, v₁f, v₂f, v₃f] at *
  field_simp [hv₂, hsW]
  rw [hsW2]
  ring

/-- Definite-integral hierarchy flow $v_{t_1} = R_{11, x_0}[v](v_t)$ from any basepoint $x_0$
where $v(x_0) v'(x_0) = 0$. -/
theorem subcase11_hierarchyFlow_applyAt {lam1 lam2 x₀ x : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ 3 v)
    (hdom : ∀ s ∈ uIcc x₀ x, 0 < 1 + lam1 ^ 2 * lam2 * deriv v s ^ 2 ∧ iteratedDeriv 2 v s ≠ 0)
    (hbdr : v x₀ * deriv v x₀ = 0) :
    (subcase11RecursionOp lam1 lam2).applyAt v x₀
        (evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v) x =
      evalThirdOrder (subcase11ThirdOrderRHS lam1 lam2) v x := by
  have hx : x ∈ uIcc x₀ x := right_mem_uIcc
  have hint : IntervalIntegrable
      (fun s ↦ evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v s *
        evalSecondOrder (subcase11SecondOrderRHS lam1 lam2) v s) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable fun s hs ↦ ?_
    obtain ⟨hWs, hv2s⟩ := hdom s hs
    have hc1 : ContinuousAt (deriv v) s := by
      rw [← iteratedDeriv_one]
      exact (hv.continuous_iteratedDeriv 1 (by norm_num)).continuousAt
    have hc2 : ContinuousAt (iteratedDeriv 2 v) s :=
      (hv.continuous_iteratedDeriv 2 (by norm_num)).continuousAt
    have hc0 : ContinuousAt v s := hv.continuous.continuousAt
    have hcW : ContinuousAt (fun t ↦ 1 + lam1 ^ 2 * lam2 * deriv v t ^ 2) s := by fun_prop
    simp only [evalSecondOrder_apply, subcase11RecursionOp_cosymmFactor,
      subcase11SecondOrderRHS_apply]
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun t ↦ (lam1 ^ 5 * lam2 / 4) *
        (1 + lam1 ^ 2 * lam2 * deriv v t ^ 2) ^ (-(3 / 2 : ℝ)) * iteratedDeriv 2 v t) s :=
      (continuousAt_const.mul (hcW.rpow_const (Or.inl hWs.ne'))).mul hc2
    have h2 : ContinuousAt (fun t ↦ -(1 + lam1 ^ 2 * lam2 * deriv v t ^ 2) *
        deriv v t ^ 2 / iteratedDeriv 2 v t - v t) s := by fun_prop (disch := assumption)
    exact h1.mul h2
  rw [(subcase11RecursionOp lam1 lam2).applyAt_eq_applyWithPrimitive_sub
    (fun s hs ↦ subcase11_hasDerivAt_primitive hv (hdom s hs).1 (hdom s hs).2) hint]
  have hprim0 : subcase11Primitive lam1 lam2 v x₀ = 0 := by
    simp only [subcase11Primitive]
    calc -(lam1 ^ 5 * lam2 / 4) *
            (1 + lam1 ^ 2 * lam2 * deriv v x₀ ^ 2) ^ (-(1 / 2 : ℝ)) * v x₀ * deriv v x₀
        = -(lam1 ^ 5 * lam2 / 4) *
            (1 + lam1 ^ 2 * lam2 * deriv v x₀ ^ 2) ^ (-(1 / 2 : ℝ)) * (v x₀ * deriv v x₀) := by ring
      _ = 0 := by rw [hbdr, mul_zero]
  rw [hprim0, zero_mul, sub_zero]
  exact subcase11_hierarchyFlow_applyWithPrimitive hv (hdom x hx).1 (hdom x hx).2

private theorem subcase11_local_residuals (lam1 lam2 : ℝ) {v : ℝ → ℝ} (hv : ContDiff ℝ 4 v)
    {x : ℝ} (hxU : (v x, deriv v x, iteratedDeriv 2 v x) ∈ subcase11Domain3 lam1 lam2) :
    diffCommCoeff2 (subcase11SecondOrderRHS lam1 lam2)
        ⟨(subcase11RecursionOp lam1 lam2).g1, (subcase11RecursionOp lam1 lam2).g0⟩ v x = 0 ∧
      diffCommCoeff1 (subcase11SecondOrderRHS lam1 lam2)
        ⟨(subcase11RecursionOp lam1 lam2).g1, (subcase11RecursionOp lam1 lam2).g0⟩ v x = 0 ∧
      integroCommCoeff0 (subcase11SecondOrderRHS lam1 lam2)
        (subcase11RecursionOp lam1 lam2) v x = 0 ∧
      integroSymmResidual (subcase11SecondOrderRHS lam1 lam2)
        (subcase11RecursionOp lam1 lam2) v x = 0 ∧
      integroCosymmResidual (subcase11SecondOrderRHS lam1 lam2)
        (subcase11RecursionOp lam1 lam2) v x = 0 := by
  obtain ⟨hWpos, hv₂⟩ := hxU
  dsimp only at hWpos hv₂
  obtain ⟨hpU, hpUx, hpUxx⟩ :=
    subcase11_partials lam1 lam2 (v x) (deriv v x) (iteratedDeriv 2 v x) hv₂
  obtain ⟨hd1F, hd2F⟩ := subcase11_flow_derivs lam1 lam2 hv hv₂
  let v₁f := deriv v; let v₂f := iteratedDeriv 2 v
  let v₃f := iteratedDeriv 3 v; let v₄f := iteratedDeriv 4 v
  have hv₁ := hasDerivAt_1 hv (by norm_num)
  have hv₂d := hasDerivAt_iteratedDeriv 2 hv (by norm_num)
  have hv₃d := hasDerivAt_iteratedDeriv 3 hv (by norm_num)
  let Wf : ℝ → ℝ := fun s ↦ 1 + lam1 ^ 2 * lam2 * v₁f s ^ 2
  have hWf : ∀ s, HasDerivAt Wf (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s) s := fun s ↦
    hasDerivAt_of_eq (((hasDerivAt_sq' (hv₁ s)).const_mul (lam1 ^ 2 * lam2)).const_add 1)
      (fun _ ↦ rfl) (by ring)
  have hW_ev : ∀ᶠ s in 𝓝 x, 0 < Wf s := (hWf x).continuousAt.eventually (Ioi_mem_nhds hWpos)
  have hv₂_ev : ∀ᶠ s in 𝓝 x, v₂f s ≠ 0 := (hv₂d x).continuousAt.eventually (isOpen_ne.mem_nhds hv₂)
  have hd_pU : deriv (fun y ↦ partialU (subcase11SecondOrderRHS lam1 lam2)
      (v y) (deriv v y) (iteratedDeriv 2 v y)) x = 0 := by
    have hconst : (fun y ↦ partialU (subcase11SecondOrderRHS lam1 lam2)
        (v y) (deriv v y) (iteratedDeriv 2 v y)) = fun _ ↦ -1 := by
      ext y
      simp only [partialU_apply, subcase11SecondOrderRHS_apply]
      have hd := (hasDerivAt_const (v y)
        (-(1 + lam1 ^ 2 * lam2 * deriv v y ^ 2) * deriv v y ^ 2 / iteratedDeriv 2 v y)).sub
        (hasDerivAt_id (v y))
      exact (hasDerivAt_of_eq hd (fun _ ↦ rfl) (by ring)).deriv
    rw [hconst, deriv_const]
  have hd_pUx : deriv (fun y ↦ partialUx (subcase11SecondOrderRHS lam1 lam2)
      (v y) (deriv v y) (iteratedDeriv 2 v y)) x =
      (-(2 * v₂f x + 12 * lam1 ^ 2 * lam2 * v₁f x ^ 2 * v₂f x) * v₂f x +
        (2 * v₁f x + 4 * lam1 ^ 2 * lam2 * v₁f x ^ 3) * v₃f x) / v₂f x ^ 2 := by
    have hev : (fun y ↦ partialUx (subcase11SecondOrderRHS lam1 lam2)
        (v y) (deriv v y) (iteratedDeriv 2 v y)) =ᶠ[𝓝 x]
        fun s ↦ -(2 * v₁f s + 4 * lam1 ^ 2 * lam2 * v₁f s ^ 3) / v₂f s :=
      hv₂_ev.mono fun s h2s ↦ (subcase11_partials lam1 lam2 (v s) (v₁f s) (v₂f s) h2s).2.1
    rw [hev.deriv_eq]
    have hnum := (((hv₁ x).const_mul 2).add
      ((hasDerivAt_cube' (hv₁ x)).const_mul (4 * lam1 ^ 2 * lam2))).neg
    exact (hasDerivAt_of_eq (hnum.div (hv₂d x) hv₂) (fun _ ↦ rfl)
      (by dsimp [v₁f, v₂f, v₃f]; ring)).deriv
  have hd_pUxx : deriv (fun y ↦ partialUxx (subcase11SecondOrderRHS lam1 lam2)
      (v y) (deriv v y) (iteratedDeriv 2 v y)) x =
      (((2 * lam1 ^ 2 * lam2 * v₁f x * v₂f x * v₁f x ^ 2 + Wf x * (2 * v₁f x * v₂f x)) *
          v₂f x ^ 2 - Wf x * v₁f x ^ 2 * (2 * v₂f x * v₃f x)) / (v₂f x ^ 2) ^ 2) := by
    have hev : (fun y ↦ partialUxx (subcase11SecondOrderRHS lam1 lam2)
        (v y) (deriv v y) (iteratedDeriv 2 v y)) =ᶠ[𝓝 x]
        fun s ↦ Wf s * v₁f s ^ 2 / v₂f s ^ 2 :=
      hv₂_ev.mono fun s h2s ↦ (subcase11_partials lam1 lam2 (v s) (v₁f s) (v₂f s) h2s).2.2
    rw [hev.deriv_eq]
    exact (hasDerivAt_of_eq
      (((hWf x).mul (hasDerivAt_sq' (hv₁ x))).div (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂))
      (fun _ ↦ rfl) (by dsimp [v₁f, v₂f, v₃f])).deriv
  let g1Fn := evalSecondOrder (subcase11RecursionOp lam1 lam2).g1 v
  let d1g1 : ℝ → ℝ := fun s ↦
    (lam1 ^ 3 / 4) *
      ((1 / 2 : ℝ) * Wf s ^ (-(1 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s) *
          (v₁f s / v₂f s) +
        Wf s ^ (1 / 2 : ℝ) * ((v₂f s ^ 2 - v₁f s * v₃f s) / v₂f s ^ 2))
  have hg1_ev : ∀ᶠ s in 𝓝 x, HasDerivAt g1Fn (d1g1 s) s := by
    filter_upwards [hW_ev, hv₂_ev] with s hWs h2s
    have hWr := hasDerivAt_rpow_of_pos (1 / 2 : ℝ) (hWf s) hWs
    have hnorm : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWr
    have hq := (hv₁ s).div (hv₂d s) h2s
    exact hasDerivAt_of_eq ((hWr.const_mul (lam1 ^ 3 / 4)).mul hq)
      (fun _ ↦ by simp only [g1Fn, evalSecondOrder_apply, subcase11RecursionOp_g1]; rfl)
      (by dsimp [d1g1, v₁f, v₂f, v₃f]; ring)
  have hd2g1 := by
    have hWm12 := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) (hWf x) hWpos
    have hnorm : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWm12
    have hWp12 := hasDerivAt_rpow_of_pos (1 / 2 : ℝ) (hWf x) hWpos
    have hnorm2 : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hnorm2] at hWp12
    have h2 := ((hv₁ x).const_mul (2 * lam1 ^ 2 * lam2)).mul (hv₂d x)
    have hq2 := ((hasDerivAt_sq' (hv₂d x)).sub ((hv₁ x).mul (hv₃d x))).div
      (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂)
    exact hasDerivAt_of_eq (((((hWm12.const_mul (1 / 2 : ℝ)).mul h2).mul
      ((hv₁ x).div (hv₂d x) hv₂)).add (hWp12.mul hq2)).const_mul (lam1 ^ 3 / 4)) (g := d1g1)
      (fun _ ↦ rfl) rfl
  let g0Fn := evalSecondOrder (subcase11RecursionOp lam1 lam2).g0 v
  let d1g0 : ℝ → ℝ := fun s ↦
    -(lam1 ^ 5 * lam2 / 4) *
      ((-(1 / 2 : ℝ) * Wf s ^ (-(3 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s)) *
          v₁f s ^ 2 +
        Wf s ^ (-(1 / 2 : ℝ)) * (2 * v₁f s * v₂f s))
  have hg0_ev : ∀ᶠ s in 𝓝 x, HasDerivAt g0Fn (d1g0 s) s := by
    filter_upwards [hW_ev] with s hWs
    have hWr := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) (hWf s) hWs
    have hnorm : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWr
    exact hasDerivAt_of_eq ((hWr.const_mul (-(lam1 ^ 5 * lam2 / 4))).mul (hasDerivAt_sq' (hv₁ s)))
      (fun _ ↦ by simp only [g0Fn, evalSecondOrder_apply, subcase11RecursionOp_g0]; rfl)
      (by dsimp [d1g0, v₁f, v₂f]; ring)
  have hd2g0 := by
    have hWm32 := hasDerivAt_rpow_of_pos (-(3 / 2 : ℝ)) (hWf x) hWpos
    have hnorm : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWm32
    have hWm12 := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) (hWf x) hWpos
    have hnorm2 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm2] at hWm12
    have h2 := ((hv₁ x).const_mul (2 * lam1 ^ 2 * lam2)).mul (hv₂d x)
    exact hasDerivAt_of_eq (((((hWm32.const_mul (-(1 / 2 : ℝ))).mul h2).mul
      (hasDerivAt_sq' (hv₁ x))).add (hWm12.mul (((hv₁ x).const_mul 2).mul (hv₂d x)))).const_mul
      (-(lam1 ^ 5 * lam2 / 4))) (g := d1g0) (fun _ ↦ rfl) rfl
  have hpG1_1 : partialUx (subcase11RecursionOp lam1 lam2).g1 (v x) (v₁f x) (v₂f x) =
      (lam1 ^ 3 / 4) * (((1 / 2 : ℝ) * Wf x ^ (-(1 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f x)) *
          (v₁f x / v₂f x) + Wf x ^ (1 / 2 : ℝ) * (1 / v₂f x)) := by
    simp only [partialUx_apply, subcase11RecursionOp_g1]
    have hW1 := (((hasDerivAt_sq' (hasDerivAt_id (v₁f x))).const_mul (lam1 ^ 2 * lam2)).const_add 1)
    have hWr := hasDerivAt_rpow_of_pos (1 / 2 : ℝ) hW1 hWpos
    have hnorm : (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWr
    exact (hasDerivAt_of_eq ((hWr.const_mul (lam1 ^ 3 / 4)).mul
      ((hasDerivAt_id (v₁f x)).div_const (v₂f x))) (fun _ ↦ rfl)
      (by simp only [id_eq]; ring)).deriv
  have hpG1_2 : partialUxx (subcase11RecursionOp lam1 lam2).g1 (v x) (v₁f x) (v₂f x) =
      (lam1 ^ 3 / 4) * Wf x ^ (1 / 2 : ℝ) * (-v₁f x / v₂f x ^ 2) := by
    simp only [partialUxx_apply, subcase11RecursionOp_g1]
    have hq := ((hasDerivAt_const (v₂f x) (v₁f x)).div (hasDerivAt_id (v₂f x)) hv₂).const_mul
      ((lam1 ^ 3 / 4) * Wf x ^ (1 / 2 : ℝ))
    exact (hasDerivAt_of_eq hq (fun _ ↦ rfl) (by simp only [id_eq]; field_simp [hv₂]; ring)).deriv
  have hpG0_1 : partialUx (subcase11RecursionOp lam1 lam2).g0 (v x) (v₁f x) (v₂f x) =
      -(lam1 ^ 5 * lam2 / 4) *
        ((-(1 / 2 : ℝ) * Wf x ^ (-(3 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f x)) * v₁f x ^ 2 +
          Wf x ^ (-(1 / 2 : ℝ)) * (2 * v₁f x)) := by
    simp only [partialUx_apply, subcase11RecursionOp_g0]
    have hW1 := (((hasDerivAt_sq' (hasDerivAt_id (v₁f x))).const_mul (lam1 ^ 2 * lam2)).const_add 1)
    have hWr := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) hW1 hWpos
    have hnorm : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWr
    exact (hasDerivAt_of_eq
      ((hWr.const_mul (-(lam1 ^ 5 * lam2 / 4))).mul (hasDerivAt_sq' (hasDerivAt_id (v₁f x))))
      (fun _ ↦ rfl) (by simp only [id_eq]; ring)).deriv
  have hd_IL : deriv (fun y ↦
      evalSecondOrder (subcase11RecursionOp lam1 lam2).symmFactor v y *
        evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v y) x =
      (lam1 ^ 5 * lam2 / 4) * (v₂f x * (Wf x ^ (-(3 / 2 : ℝ)) * v₂f x) +
        v₁f x * ((-(3 / 2 : ℝ) * Wf x ^ (-(5 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f x * v₂f x)) *
          v₂f x + Wf x ^ (-(3 / 2 : ℝ)) * v₃f x)) := by
    have hWm32 := hasDerivAt_rpow_of_pos (-(3 / 2 : ℝ)) (hWf x) hWpos
    have hnorm : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWm32
    have hd := (hv₁ x).mul ((hWm32.const_mul (lam1 ^ 5 * lam2 / 4)).mul (hv₂d x))
    exact (hasDerivAt_of_eq hd (fun _ ↦ by
        simp only [evalSecondOrder_apply, subcase11RecursionOp_symmFactor,
          subcase11RecursionOp_cosymmFactor, Pi.mul_apply]
        dsimp [Wf])
      (by dsimp [Wf, v₁f, v₂f, v₃f]; ring)).deriv
  have hd_LpUx : deriv (fun y ↦
      evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v y *
        partialUx (subcase11SecondOrderRHS lam1 lam2) (v y) (deriv v y) (iteratedDeriv 2 v y)) x =
      -(lam1 ^ 5 * lam2 / 4) *
        ((-(3 / 2 : ℝ) * Wf x ^ (-(5 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f x * v₂f x)) *
          (2 * v₁f x + 4 * lam1 ^ 2 * lam2 * v₁f x ^ 3) +
        Wf x ^ (-(3 / 2 : ℝ)) * (2 * v₂f x + 12 * lam1 ^ 2 * lam2 * v₁f x ^ 2 * v₂f x)) := by
    have hev : (fun y ↦ evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v y *
          partialUx (subcase11SecondOrderRHS lam1 lam2)
            (v y) (deriv v y) (iteratedDeriv 2 v y)) =ᶠ[𝓝 x]
        fun s ↦ -(lam1 ^ 5 * lam2 / 4) * Wf s ^ (-(3 / 2 : ℝ)) *
          (2 * v₁f s + 4 * lam1 ^ 2 * lam2 * v₁f s ^ 3) := by
      filter_upwards [hv₂_ev] with s h2s
      rw [(subcase11_partials lam1 lam2 (v s) (v₁f s) (v₂f s) h2s).2.1]
      simp only [evalSecondOrder_apply, subcase11RecursionOp_cosymmFactor]
      dsimp [Wf, v₁f, v₂f] at h2s ⊢
      field_simp [h2s]
    rw [hev.deriv_eq]
    have hWm32 := hasDerivAt_rpow_of_pos (-(3 / 2 : ℝ)) (hWf x) hWpos
    have hnorm : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWm32
    have hp := (hWm32.const_mul (-(lam1 ^ 5 * lam2 / 4))).mul
      (((hv₁ x).const_mul 2).add ((hasDerivAt_cube' (hv₁ x)).const_mul (4 * lam1 ^ 2 * lam2)))
    exact (hasDerivAt_of_eq hp (fun _ ↦ rfl)
      (by dsimp [Wf, v₁f, v₂f]; ring)).deriv
  let d1LpUxx : ℝ → ℝ := fun s ↦
    (lam1 ^ 5 * lam2 / 4) *
      ((-(1 / 2 : ℝ) * Wf s ^ (-(3 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f s * v₂f s)) *
          (v₁f s ^ 2 / v₂f s) +
        Wf s ^ (-(1 / 2 : ℝ)) * ((2 * v₁f s * v₂f s ^ 2 - v₁f s ^ 2 * v₃f s) / v₂f s ^ 2))
  have hd1LpUxx_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (fun y ↦
      evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v y *
        partialUxx (subcase11SecondOrderRHS lam1 lam2)
          (v y) (deriv v y) (iteratedDeriv 2 v y)) (d1LpUxx s) s := by
    have hev : (fun y ↦ evalSecondOrder (subcase11RecursionOp lam1 lam2).cosymmFactor v y *
          partialUxx (subcase11SecondOrderRHS lam1 lam2)
            (v y) (deriv v y) (iteratedDeriv 2 v y)) =ᶠ[𝓝 x]
        fun s ↦ (lam1 ^ 5 * lam2 / 4) * Wf s ^ (-(1 / 2 : ℝ)) * (v₁f s ^ 2 / v₂f s) := by
      filter_upwards [hW_ev, hv₂_ev] with s hWs h2s
      rw [(subcase11_partials lam1 lam2 (v s) (v₁f s) (v₂f s) h2s).2.2]
      simp only [evalSecondOrder_apply, subcase11RecursionOp_cosymmFactor]
      have hw : Wf s ^ (-(3 / 2 : ℝ)) * Wf s = Wf s ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (Wf s)]
        rw [← Real.rpow_add hWs]
        norm_num
      dsimp [Wf, v₁f, v₂f] at hw h2s ⊢
      calc ((lam1 ^ 5 * lam2 / 4) * Wf s ^ (-(3 / 2 : ℝ)) * v₂f s) *
              (Wf s * v₁f s ^ 2 / v₂f s ^ 2)
          = (lam1 ^ 5 * lam2 / 4) * (Wf s ^ (-(3 / 2 : ℝ)) * Wf s) * (v₁f s ^ 2 / v₂f s) := by
              field_simp [h2s]
        _ = (lam1 ^ 5 * lam2 / 4) * Wf s ^ (-(1 / 2 : ℝ)) * (v₁f s ^ 2 / v₂f s) := by rw [hw]
    filter_upwards [eventually_eventually_nhds.mpr hev, hW_ev, hv₂_ev] with s hse hWs h2s
    have hWm12 := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) (hWf s) hWs
    have hnorm : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWm12
    have hq := (hasDerivAt_sq' (hv₁ s)).div (hv₂d s) h2s
    have hd := hasDerivAt_of_eq ((hWm12.const_mul (lam1 ^ 5 * lam2 / 4)).mul hq)
      (g := fun t ↦ (lam1 ^ 5 * lam2 / 4) * Wf t ^ (-(1 / 2 : ℝ)) * (v₁f t ^ 2 / v₂f t))
      (fun _ ↦ rfl) rfl
    exact (hd.congr_of_eventuallyEq hse).congr_deriv
      (by dsimp [d1LpUxx, v₁f, v₂f, v₃f]; ring)
  have hd2LpUxx := by
    have hWm32 := hasDerivAt_rpow_of_pos (-(3 / 2 : ℝ)) (hWf x) hWpos
    have hnorm1 : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [hnorm1] at hWm32
    have hWm12 := hasDerivAt_rpow_of_pos (-(1 / 2 : ℝ)) (hWf x) hWpos
    have hnorm2 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
    rw [hnorm2] at hWm12
    have h2 := ((hv₁ x).const_mul (2 * lam1 ^ 2 * lam2)).mul (hv₂d x)
    have hq := (hasDerivAt_sq' (hv₁ x)).div (hv₂d x) hv₂
    have hnum := (((hv₁ x).const_mul 2).mul (hasDerivAt_sq' (hv₂d x))).sub
      ((hasDerivAt_sq' (hv₁ x)).mul (hv₃d x))
    have hq2 := hnum.div (hasDerivAt_sq' (hv₂d x)) (pow_ne_zero 2 hv₂)
    exact hasDerivAt_of_eq
      (((((hWm32.const_mul (-(1 / 2 : ℝ))).mul h2).mul hq).add (hWm12.mul hq2)).const_mul
        (lam1 ^ 5 * lam2 / 4)) (g := d1LpUxx) (fun _ ↦ rfl) rfl
  have hd2LpUxx_eq := iteratedDeriv_two_eq_of_eventually hd1LpUxx_ev hd2LpUxx
  have hpL1 : partialUx (subcase11RecursionOp lam1 lam2).cosymmFactor (v x) (v₁f x) (v₂f x) =
      (lam1 ^ 5 * lam2 / 4) *
        (-(3 / 2 : ℝ) * Wf x ^ (-(5 / 2 : ℝ)) * (2 * lam1 ^ 2 * lam2 * v₁f x)) * v₂f x := by
    simp only [partialUx_apply, subcase11RecursionOp_cosymmFactor]
    have hW1 := (((hasDerivAt_sq' (hasDerivAt_id (v₁f x))).const_mul (lam1 ^ 2 * lam2)).const_add 1)
    have hWr := hasDerivAt_rpow_of_pos (-(3 / 2 : ℝ)) hW1 hWpos
    have hnorm : (-(3 / 2 : ℝ) - 1) = -(5 / 2 : ℝ) := by norm_num
    rw [hnorm] at hWr
    exact (hasDerivAt_of_eq ((hWr.const_mul (lam1 ^ 5 * lam2 / 4)).mul_const (v₂f x))
      (fun _ ↦ rfl) (by simp only [id_eq]; ring)).deriv
  have hpL2 : partialUxx (subcase11RecursionOp lam1 lam2).cosymmFactor (v x) (v₁f x) (v₂f x) =
      (lam1 ^ 5 * lam2 / 4) * Wf x ^ (-(3 / 2 : ℝ)) := by
    simp only [partialUxx_apply, subcase11RecursionOp_cosymmFactor]
    exact (hasDerivAt_of_eq ((hasDerivAt_id (v₂f x)).const_mul
      ((lam1 ^ 5 * lam2 / 4) * Wf x ^ (-(3 / 2 : ℝ)))) (fun _ ↦ rfl) (by ring)).deriv
  dsimp only [g1Fn, g0Fn, v₁f, v₂f] at hg1_ev hg0_ev hpG1_1 hpG1_2 hpG0_1 hpL1 hpL2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [diffCommCoeff2_apply, evalSecondOrder_apply, subcase11RecursionOp_g1, hpUxx,
      (hg1_ev.self_of_nhds).deriv, hd_pUxx]
    dsimp [d1g1, Wf, v₁f, v₂f, v₃f, v₄f]
    rw [rpow_neg_half_eq hWpos]
    generalize hsW_eq : (1 + lam1 ^ 2 * lam2 * deriv v x ^ 2) ^ (1 / 2 : ℝ) = sW
    have hsW : sW ≠ 0 := by
      rw [← hsW_eq]
      exact (Real.rpow_pos_of_pos hWpos _).ne'
    have hsW2 : sW ^ 2 = 1 + lam1 ^ 2 * lam2 * deriv v x ^ 2 := by
      rw [← hsW_eq]
      exact rpow_half_sq hWpos.le
    field_simp [hv₂, hsW]
    ring_nf
    rw [hsW2]
    ring
  · simp only [diffCommCoeff1_apply, dtAlongFlow2_apply, hpUx, hpUxx,
      hpG1_1, hpG1_2, hd1F, hd2F, (hg1_ev.self_of_nhds).deriv,
      iteratedDeriv_two_eq_of_eventually hg1_ev hd2g1, (hg0_ev.self_of_nhds).deriv, hd_pUx]
    simp only [evalSecondOrder_apply, subcase11RecursionOp_g1, partialU_apply, deriv_const,
      zero_mul, zero_add]
    dsimp [d1g1, d1g0, Wf, v₁f, v₂f, v₃f, v₄f]
    generalize hW_eq : 1 + lam1 ^ 2 * lam2 * deriv v x ^ 2 = W
    have hW_pos : 0 < W := hW_eq ▸ hWpos
    have hW_ne : W ≠ 0 := hW_pos.ne'
    rw [rpow_neg_half_eq hW_pos, rpow_neg_three_halves_eq hW_pos]
    generalize hsW_eq : W ^ (1 / 2 : ℝ) = sW
    have hsW : sW ≠ 0 := by
      rw [← hsW_eq]
      exact (Real.rpow_pos_of_pos hW_pos _).ne'
    have hsW2 : sW ^ 2 = W := by
      rw [← hsW_eq]
      exact rpow_half_sq hW_pos.le
    field_simp [hv₂, hsW, hW_ne]
    ring_nf
    rw [hsW2, ← hW_eq]
    ring
  · simp only [integroCommCoeff0_apply, diffCommCoeff0_apply, dtAlongFlow2_apply,
      hpUx, hpUxx, hpG0_1, hd1F, hd2F, (hg0_ev.self_of_nhds).deriv,
      iteratedDeriv_two_eq_of_eventually hg0_ev hd2g0, hd_pU, hd_IL, hd_pUxx]
    simp only [evalSecondOrder_apply, subcase11RecursionOp_g1, subcase11RecursionOp_g0,
      subcase11RecursionOp_symmFactor, subcase11RecursionOp_cosymmFactor, partialU_apply,
      partialUxx_apply, deriv_const, zero_mul, zero_add, add_zero]
    dsimp [d1g0, Wf, v₁f, v₂f, v₃f, v₄f]
    generalize hW_eq : 1 + lam1 ^ 2 * lam2 * deriv v x ^ 2 = W
    have hW_pos : 0 < W := hW_eq ▸ hWpos
    have hW_ne : W ≠ 0 := hW_pos.ne'
    rw [rpow_neg_half_eq hW_pos, rpow_neg_three_halves_eq hW_pos, rpow_neg_five_halves_eq hW_pos]
    generalize hsW_eq : W ^ (1 / 2 : ℝ) = sW
    have hsW : sW ≠ 0 := by
      rw [← hsW_eq]
      exact (Real.rpow_pos_of_pos hW_pos _).ne'
    field_simp [hv₂, hsW, hW_ne]
    ring_nf
    rw [← hW_eq]
    ring
  · have hIv : evalSecondOrder (subcase11RecursionOp lam1 lam2).symmFactor v = deriv v := by
      ext y
      simp [subcase11RecursionOp_symmFactor]
    rw [integroSymmResidual_apply, dtAlongFlow2_apply, frechetDeriv2_apply, hIv]
    simp only [hpU, hpUx, hpUxx, hd1F, subcase11RecursionOp_symmFactor, partialU_apply,
      partialUx_apply, partialUxx_apply, deriv_const, deriv_id'', zero_mul, one_mul, zero_add,
      add_zero]
    rw [show deriv (deriv v) x = iteratedDeriv 2 v x by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 2 (deriv v) x = iteratedDeriv 3 v x by rw [← iteratedDeriv_succ']]
    field_simp [hv₂]
    ring
  · simp only [integroCosymmResidual_apply, dtAlongFlow2_apply, hpU,
      hpL1, hpL2, hd1F, hd2F, hd2LpUxx_eq, hd_LpUx]
    simp only [evalSecondOrder_apply, subcase11RecursionOp_cosymmFactor, partialU_apply,
      deriv_const, zero_mul, zero_add]
    dsimp [d1LpUxx, Wf, v₁f, v₂f, v₃f, v₄f]
    rw [rpow_neg_half_eq hWpos, rpow_neg_three_halves_eq hWpos, rpow_neg_five_halves_eq hWpos]
    generalize hsW_eq : (1 + lam1 ^ 2 * lam2 * deriv v x ^ 2) ^ (1 / 2 : ℝ) = sW
    have hsW : sW ≠ 0 := by
      rw [← hsW_eq]
      exact (Real.rpow_pos_of_pos hWpos _).ne'
    field_simp [hv₂, hsW, hWpos.ne']
    ring_nf

/-- Theorem (Subcase 1.1, eq. (3.6)): $R_{11}$ is an integro-differential recursion operator for
the second-order equation (3.4) over `{1 + λ₁²λ₂ v_x² > 0, v_{xx} ≠ 0}`. -/
theorem subcase11_isIntegroRecursionOp (lam1 lam2 : ℝ) :
    IsIntegroRecursionOpOn (subcase11SecondOrderRHS lam1 lam2)
      (subcase11RecursionOp lam1 lam2) (subcase11Domain3 lam1 lam2) := by
  refine isIntegroRecursionOpOn_of_components (subcase11SecondOrderRHS lam1 lam2)
    (subcase11RecursionOp lam1 lam2) (subcase11Domain3 lam1 lam2)
    ?_ ?_ ?_ ?_ ?_ (fun v hv x hxU ↦ subcase11_local_residuals lam1 lam2 hv hxU)
  · intro p ⟨_, hp2⟩
    have hq0 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.1) p := contDiffAt_fst
    have hq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
    have hq2 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
    have hWq : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ 1 + lam1 ^ 2 * lam2 * q.2.1 ^ 2) p :=
      contDiffAt_const.add (contDiffAt_const.mul (hq1.pow 2))
    exact ((hWq.neg.mul (hq1.pow 2)).div hq2 hp2).sub hq0
  · intro p ⟨hWpos, hp2⟩
    have hq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
    have hq2 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
    have hWq : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ 1 + lam1 ^ 2 * lam2 * q.2.1 ^ 2) p :=
      contDiffAt_const.add (contDiffAt_const.mul (hq1.pow 2))
    exact (contDiffAt_const.mul (hWq.rpow contDiffAt_const hWpos.ne')).mul (hq1.div hq2 hp2)
  · intro p ⟨hWpos, _⟩
    have hq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
    have hWq : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ 1 + lam1 ^ 2 * lam2 * q.2.1 ^ 2) p :=
      contDiffAt_const.add (contDiffAt_const.mul (hq1.pow 2))
    exact (contDiffAt_const.mul (hWq.rpow contDiffAt_const hWpos.ne')).mul (hq1.pow 2)
  · intro p _
    exact contDiffAt_fst.comp p contDiffAt_snd
  · intro p ⟨hWpos, _⟩
    have hq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) p := contDiffAt_fst.comp p contDiffAt_snd
    have hq2 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) p := contDiffAt_snd.comp p contDiffAt_snd
    have hWq : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ 1 + lam1 ^ 2 * lam2 * q.2.1 ^ 2) p :=
      contDiffAt_const.add (contDiffAt_const.mul (hq1.pow 2))
    exact (contDiffAt_const.mul (hWq.rpow contDiffAt_const hWpos.ne')).mul hq2

/-- Non-vacuity witness for Subcase 1.1: the cubic profile $v(s) = s^3$ at $x = 1$ with
$\lambda_1 = \lambda_2 = 1$ inhabits `subcase11Domain4 1 1` and `subcase11Domain3 1 1`, solves the
Lie-Bäcklund invariance condition, and satisfies the hierarchy flow relation. -/
theorem subcase11_nonvacuity_witness :
    let v : ℝ → ℝ := fun s ↦ s ^ 3
    (1, v 1, deriv v 1, iteratedDeriv 2 v 1) ∈ subcase11Domain4 1 1 ∧
      (v 1, deriv v 1, iteratedDeriv 2 v 1) ∈ subcase11Domain3 1 1 ∧
      lieBacklundResidual (subcase11SecondOrderRHS 1 1) (subcase11ThirdOrderRHS 1 1) v 1 = 0 ∧
      (subcase11RecursionOp 1 1).applyWithPrimitive v
          (evalSecondOrder (subcase11SecondOrderRHS 1 1) v)
          (subcase11Primitive 1 1 v) 1 =
        evalThirdOrder (subcase11ThirdOrderRHS 1 1) v 1 := by
  intro v
  have hv_cd : ContDiff ℝ 5 v := (contDiff_id.pow 3)
  have hv1 : deriv v = fun s ↦ 3 * s ^ 2 := by
    ext s
    exact (hasDerivAt_of_eq (hasDerivAt_cube' (hasDerivAt_id s)) (fun _ ↦ rfl)
      (by simp only [id_eq]; ring)).deriv
  have hv2 : iteratedDeriv 2 v = fun s ↦ 6 * s := by
    ext s
    rw [iteratedDeriv_succ, iteratedDeriv_one, hv1]
    exact (hasDerivAt_of_eq ((hasDerivAt_sq' (hasDerivAt_id s)).const_mul 3) (fun _ ↦ rfl)
      (by simp only [id_eq]; ring)).deriv
  have hmem4 : (1, v 1, deriv v 1, iteratedDeriv 2 v 1) ∈ subcase11Domain4 1 1 := by
    simp only [subcase11Domain4, Set.mem_ofPred_eq, hv1, hv2]
    norm_num
  have hmem3 : (v 1, deriv v 1, iteratedDeriv 2 v 1) ∈ subcase11Domain3 1 1 := by
    simp only [subcase11Domain3, Set.mem_ofPred_eq, hv1, hv2]
    norm_num
  have hsym :
      lieBacklundResidual (subcase11SecondOrderRHS 1 1) (subcase11ThirdOrderRHS 1 1) v 1 = 0 :=
    (isLieBacklundSymmetryOn_iff _ _ _).mp (subcase11_isLieBacklundSymmetry 1 1) v hv_cd 1 hmem4
  have hflow := subcase11_hierarchyFlow_applyWithPrimitive
    (hv_cd.of_le (by norm_num)) hmem3.1 hmem3.2
  exact ⟨hmem4, hmem3, hsym, hflow⟩

end Papers.arxiv_2406_07425
