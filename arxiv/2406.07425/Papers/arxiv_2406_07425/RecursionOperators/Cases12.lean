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

public import Papers.arxiv_2406_07425.RecursionOperators.JetIdentities

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 2, Cases 1 and 2: Classification of Integro-Differential Recursion Operators

This module formalizes Proposition 2, Cases 1 and 2, of
`arXiv:2406.07425v2` under standard Lean axioms:

- **Case 1** (`\label{Prop-R-Diff-2}`, item 1): for the $B = 0$, $A = F_1(u_x)$ family
  `case1RHS`, `case1RecursionOp` is an integro-differential recursion operator on an open jet
  domain $U$ (where $F_1(u_x) > 0$, $u_x \ne 0$, $P(u_x) \ne 0$, $u_{xx} \ne 0$) if and only if
  the coupled ODE `case1ODECond` vanishes on $U$; verified by a non-degenerate witness
  `case1_witness` (Subcase 1.1: $F_1(u_x) = u_x^2(1 + u_x^2)$, $P(u_x) = u_x/(4(1 + u_x^2))$).
- **Case 2** (`\label{Prop-R-Diff-2}`, item 2): for the $B(u_x) = (b_1 + b_2 u_x)\sqrt{F_1(u_x)}$
  family `case2RHS` with $b_2 \ne 0$, `case2RecursionOp` is unconditionally an
  integro-differential recursion operator on every jet domain where $F_1(u_x) > 0$,
  $b_1 + b_2 u_x \ne 0$, and $u_{xx} + (b_1 + b_2 u_x)\sqrt{F_1(u_x)} \ne 0$; verified by a
  non-degenerate witness `case2_witness` ($F_1(u_x) = u_x^2 + 1$, $b_1 = 0$, $b_2 = 1$).

## Main declarations

- `Papers.arxiv_2406_07425.case1RHS`, `Papers.arxiv_2406_07425.case1RecursionOp`,
  `Papers.arxiv_2406_07425.case1ODECond`,
  `Papers.arxiv_2406_07425.case1_isIntegroRecursionOpOn_iff`,
  `Papers.arxiv_2406_07425.case1_witness`
- `Papers.arxiv_2406_07425.case2RHS`, `Papers.arxiv_2406_07425.case2RecursionOp`,
  `Papers.arxiv_2406_07425.case2_isIntegroRecursionOpOn`,
  `Papers.arxiv_2406_07425.case2_witness`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 2, Proposition 2: item 1 (lines 541–592) and item 2
  (lines 594–615).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_07425

open Set

/-! ### Private one-dimensional calculus and neighborhood-congruence helpers -/

private theorem contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (deriv f) x := by
  rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (hf.fderiv_right (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

private theorem deriv_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y + b y) x = deriv a x + deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).add
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_sub_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y - b y) x = deriv a x - deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).sub
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_mul_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) :
    deriv (fun y ↦ a y * b y) x = deriv a x * b x + a x * deriv b x :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).mul
    ((hb.differentiableAt (by norm_num)).hasDerivAt)).deriv

private theorem deriv_div_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 1 a x) (hb : ContDiffAt ℝ 1 b x) (hbx : b x ≠ 0) :
    deriv (fun y ↦ a y / b y) x = (deriv a x * b x - a x * deriv b x) / b x ^ 2 :=
  (((ha.differentiableAt (by norm_num)).hasDerivAt).div
    ((hb.differentiableAt (by norm_num)).hasDerivAt) hbx).deriv

private theorem deriv_const_mul_at {a : ℝ → ℝ} {c x : ℝ} (ha : ContDiffAt ℝ 1 a x) :
    deriv (fun y ↦ c * a y) x = c * deriv a x :=
  deriv_const_mul c (ha.differentiableAt (by norm_num))

private theorem iteratedDeriv2_add_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y + b y) x = iteratedDeriv 2 a x + iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y + b y) =ᶠ[nhds x] fun y ↦ deriv a y + deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_add_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_add_at (contDiffAt_deriv_of_succ ha) (contDiffAt_deriv_of_succ hb),
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]

private theorem iteratedDeriv2_sub_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y - b y) x = iteratedDeriv 2 a x - iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y - b y) =ᶠ[nhds x] fun y ↦ deriv a y - deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_sub_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_sub_at (contDiffAt_deriv_of_succ ha) (contDiffAt_deriv_of_succ hb),
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]

private theorem iteratedDeriv2_mul_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) :
    iteratedDeriv 2 (fun y ↦ a y * b y) x =
      iteratedDeriv 2 a x * b x + 2 * deriv a x * deriv b x + a x * iteratedDeriv 2 b x := by
  have hev : deriv (fun y ↦ a y * b y) =ᶠ[nhds x] fun y ↦ deriv a y * b y + a y * deriv b y := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num)] with y hya hyb
    exact deriv_mul_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num))
  have ha' := contDiffAt_deriv_of_succ ha
  have hb' := contDiffAt_deriv_of_succ hb
  have ha0 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hb0 := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_add_at (ha'.mul hb0) (ha0.mul hb'), deriv_mul_at ha' hb0, deriv_mul_at ha0 hb',
    show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
    show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
  ring

private theorem iteratedDeriv2_div_at {a b : ℝ → ℝ} {x : ℝ}
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (hbx : b x ≠ 0) :
    iteratedDeriv 2 (fun y ↦ a y / b y) x =
      (iteratedDeriv 2 a x * b x ^ 2 - a x * b x * iteratedDeriv 2 b x -
        2 * deriv a x * b x * deriv b x + 2 * a x * deriv b x ^ 2) / b x ^ 3 := by
  have hev : deriv (fun y ↦ a y / b y) =ᶠ[nhds x]
      fun y ↦ (deriv a y * b y - a y * deriv b y) / b y ^ 2 := by
    filter_upwards [ha.eventually (by norm_num), hb.eventually (by norm_num),
      hb.continuousAt.eventually (isOpen_ne.mem_nhds hbx)] with y hya hyb hyne
    exact deriv_div_at (hya.of_le (by norm_num)) (hyb.of_le (by norm_num)) hyne
  have ha' := contDiffAt_deriv_of_succ ha
  have hb' := contDiffAt_deriv_of_succ hb
  have ha0 := ha.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hb0 := hb.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hd_num : deriv (fun y ↦ deriv a y * b y - a y * deriv b y) x =
      iteratedDeriv 2 a x * b x - a x * iteratedDeriv 2 b x := by
    rw [deriv_sub_at (ha'.mul hb0) (ha0.mul hb'), deriv_mul_at ha' hb0, deriv_mul_at ha0 hb',
      show deriv (deriv a) x = iteratedDeriv 2 a x by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv b) x = iteratedDeriv 2 b x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  have hd_den : deriv (fun y ↦ b y ^ 2) x = 2 * b x * deriv b x := by
    rw [show (fun y ↦ b y ^ 2) = fun y ↦ b y * b y from funext fun y ↦ sq (b y),
      deriv_mul_at hb0 hb0]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_div_at ((ha'.mul hb0).sub (ha0.mul hb')) (hb0.pow 2) (pow_ne_zero 2 hbx),
    hd_num, hd_den]
  field_simp
  ring

private theorem deriv_sq_at {a : ℝ → ℝ} {x : ℝ} (ha : ContDiffAt ℝ 1 a x) :
    deriv (fun y ↦ a y ^ 2) x = 2 * a x * deriv a x := by
  rw [show (fun y ↦ a y ^ 2) = fun y ↦ a y * a y from funext fun y ↦ sq _, deriv_mul_at ha ha]
  ring

private theorem iteratedDeriv2_sq_at {a : ℝ → ℝ} {x : ℝ} (ha : ContDiffAt ℝ 2 a x) :
    iteratedDeriv 2 (fun y ↦ a y ^ 2) x = 2 * a x * iteratedDeriv 2 a x + 2 * deriv a x ^ 2 := by
  rw [show (fun y ↦ a y ^ 2) = fun y ↦ a y * a y from funext fun y ↦ sq _,
    iteratedDeriv2_mul_at ha ha]
  ring

private theorem iteratedDeriv2_const_mul_at {a : ℝ → ℝ} {c x : ℝ} (ha : ContDiffAt ℝ 2 a x) :
    iteratedDeriv 2 (fun y ↦ c * a y) x = c * iteratedDeriv 2 a x := by
  rw [iteratedDeriv2_mul_at contDiffAt_const ha, deriv_const', iteratedDeriv_const]
  simp

private theorem contDiffAt_var {n : WithTop ℕ∞} {x : ℝ} :
    ContDiffAt ℝ n (fun w : ℝ ↦ w) x :=
  contDiffAt_id

private theorem iteratedDeriv2_const_at {c x : ℝ} :
    iteratedDeriv 2 (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp [deriv_const']

private theorem sqrt_jet_derivs {F₁ : ℝ → ℝ} {w : ℝ}
    (hF₁ : ContDiffAt ℝ 2 F₁ w) (hpos : 0 < F₁ w) :
    let s := fun z ↦ Real.sqrt (F₁ z)
    ContDiffAt ℝ 2 s w ∧ s w ≠ 0 ∧
      F₁ w = s w ^ 2 ∧
      deriv F₁ w = 2 * s w * deriv s w ∧
      iteratedDeriv 2 F₁ w = 2 * s w * iteratedDeriv 2 s w + 2 * deriv s w ^ 2 ∧
      ∀ᶠ z in nhds w, 0 < F₁ z ∧ F₁ z = s z ^ 2 ∧ deriv F₁ z = 2 * s z * deriv s z := by
  intro s
  have hs : ContDiffAt ℝ 2 s w := hF₁.sqrt hpos.ne'
  have hev : F₁ =ᶠ[nhds w] fun z ↦ s z ^ 2 := by
    filter_upwards [hF₁.continuousAt.eventually (Ioi_mem_nhds hpos)] with z hz
    exact (Real.sq_sqrt hz.le).symm
  have hev_all : ∀ᶠ z in nhds w, 0 < F₁ z ∧ F₁ z = s z ^ 2 ∧ deriv F₁ z = 2 * s z * deriv s z := by
    filter_upwards [hF₁.continuousAt.eventually (Ioi_mem_nhds hpos),
      hs.eventually (by norm_num),
      eventually_eventually_nhds.mpr hev] with z hzpos hsz hzeq
    refine ⟨hzpos, (Real.sq_sqrt hzpos.le).symm, ?_⟩
    have hzeq' : F₁ =ᶠ[nhds z] fun y ↦ s y ^ 2 := hzeq
    rw [hzeq'.deriv_eq, deriv_sq_at (hsz.of_le (by norm_num))]
  exact ⟨hs, (Real.sqrt_pos.mpr hpos).ne', (Real.sq_sqrt hpos.le).symm,
    by rw [hev.deriv_eq, deriv_sq_at (hs.of_le (by norm_num))],
    by rw [hev.iteratedDeriv_eq 2, iteratedDeriv2_sq_at hs], hev_all⟩

private theorem partial_congr_nhds {G G' : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (h : (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) =ᶠ[nhds p] fun q ↦ G' q.1 q.2.1 q.2.2) :
    partialU G p.1 p.2.1 p.2.2 = partialU G' p.1 p.2.1 p.2.2 ∧
      partialUx G p.1 p.2.1 p.2.2 = partialUx G' p.1 p.2.1 p.2.2 ∧
      partialUxx G p.1 p.2.1 p.2.2 = partialUxx G' p.1 p.2.1 p.2.2 := by
  have hu0 : (fun w ↦ G w p.2.1 p.2.2) =ᶠ[nhds p.1] fun w ↦ G' w p.2.1 p.2.2 :=
    (Continuous.continuousAt (by fun_prop) :
      ContinuousAt (fun w ↦ (w, p.2.1, p.2.2)) p.1).eventually h
  have hu1 : (fun w ↦ G p.1 w p.2.2) =ᶠ[nhds p.2.1] fun w ↦ G' p.1 w p.2.2 :=
    (Continuous.continuousAt (by fun_prop) :
      ContinuousAt (fun w ↦ (p.1, w, p.2.2)) p.2.1).eventually h
  have hu2 : (fun w ↦ G p.1 p.2.1 w) =ᶠ[nhds p.2.2] fun w ↦ G' p.1 p.2.1 w :=
    (Continuous.continuousAt (by fun_prop) :
      ContinuousAt (fun w ↦ (p.1, p.2.1, w)) p.2.2).eventually h
  exact ⟨by simp [partialU_apply, hu0.deriv_eq], by simp [partialUx_apply, hu1.deriv_eq],
    by simp [partialUxx_apply, hu2.deriv_eq]⟩

private theorem jet_eval_congr_nhds {G G' : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x)
    (h : (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ G' q.1 q.2.1 q.2.2) :
    evalSecondOrder G u =ᶠ[nhds x] evalSecondOrder G' u ∧
      (fun y ↦ partialU G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialU G' (u y) (deriv u y) (iteratedDeriv 2 u y)) ∧
      (fun y ↦ partialUx G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialUx G' (u y) (deriv u y) (iteratedDeriv 2 u y)) ∧
      (fun y ↦ partialUxx G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialUxx G' (u y) (deriv u y) (iteratedDeriv 2 u y)) := by
  have hγ : ContinuousAt (fun y ↦ (u y, deriv u y, iteratedDeriv 2 u y)) x := by
    have h0 : ContinuousAt u x := (hu.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 2)).continuousAt
    have h1 : ContinuousAt (deriv u) x :=
      ((contDiffAt_deriv_of_succ
        (hu.of_le (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))).of_le
          (by norm_num : (0 : WithTop ℕ∞) ≤ 1)).continuousAt
    have h2 : ContinuousAt (iteratedDeriv 2 u) x := by
      rw [show iteratedDeriv 2 u = deriv (deriv u) from
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (contDiffAt_deriv_of_succ (contDiffAt_deriv_of_succ hu)).continuousAt
    exact h0.prodMk (h1.prodMk h2)
  have hev := hγ.eventually (eventually_eventually_nhds.mpr h)
  refine ⟨hev.mono fun y hy ↦ ?_, ?_, ?_, ?_⟩
  · simp only [evalSecondOrder_apply]; exact hy.self_of_nhds
  · exact hev.mono fun y hy ↦ (partial_congr_nhds hy).1
  · exact hev.mono fun y hy ↦ (partial_congr_nhds hy).2.1
  · exact hev.mono fun y hy ↦ (partial_congr_nhds hy).2.2

private theorem integro_congr_nhds {F F' : ℝ → ℝ → ℝ → ℝ} {R R' : IntegroDiffOp}
    {u : ℝ → ℝ} {x : ℝ} (hu : ContDiffAt ℝ 2 u x)
    (hF : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ F' q.1 q.2.1 q.2.2)
    (hg1 : (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ R'.g1 q.1 q.2.1 q.2.2)
    (hg0 : (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ R'.g0 q.1 q.2.1 q.2.2)
    (hI : (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x,
      iteratedDeriv 2 u x)] fun q ↦ R'.symmFactor q.1 q.2.1 q.2.2)
    (hLam : (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x,
      iteratedDeriv 2 u x)] fun q ↦ R'.cosymmFactor q.1 q.2.1 q.2.2) :
    diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = diffCommCoeff2 F' ⟨R'.g1, R'.g0⟩ u x ∧
      diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = diffCommCoeff1 F' ⟨R'.g1, R'.g0⟩ u x ∧
      integroCommCoeff0 F R u x = integroCommCoeff0 F' R' u x ∧
      integroSymmResidual F R u x = integroSymmResidual F' R' u x ∧
      integroCosymmResidual F R u x = integroCosymmResidual F' R' u x := by
  obtain ⟨hF_ev, hFu_ev, hFux_ev, hFuxx_ev⟩ := jet_eval_congr_nhds hu hF
  obtain ⟨hg1_ev, hg1u_ev, hg1ux_ev, hg1uxx_ev⟩ := jet_eval_congr_nhds hu hg1
  obtain ⟨hg0_ev, hg0u_ev, hg0ux_ev, hg0uxx_ev⟩ := jet_eval_congr_nhds hu hg0
  obtain ⟨hI_ev, hIu_ev, hIux_ev, hIuxx_ev⟩ := jet_eval_congr_nhds hu hI
  obtain ⟨hL_ev, hLu_ev, hLux_ev, hLuxx_ev⟩ := jet_eval_congr_nhds hu hLam
  have hdt : ∀ {G G' : ℝ → ℝ → ℝ → ℝ},
      (fun y ↦ partialU G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialU G' (u y) (deriv u y) (iteratedDeriv 2 u y)) →
      (fun y ↦ partialUx G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialUx G' (u y) (deriv u y) (iteratedDeriv 2 u y)) →
      (fun y ↦ partialUxx G (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
        (fun y ↦ partialUxx G' (u y) (deriv u y) (iteratedDeriv 2 u y)) →
      dtAlongFlow2 F G u x = dtAlongFlow2 F' G' u x := fun hu_ev hux_ev huxx_ev ↦ by
    simp only [dtAlongFlow2_apply]
    rw [hu_ev.eq_of_nhds, hux_ev.eq_of_nhds, huxx_ev.eq_of_nhds,
      hF_ev.eq_of_nhds, hF_ev.deriv_eq, hF_ev.iteratedDeriv_eq 2]
  have hIL_ev : (fun y ↦ evalSecondOrder R.symmFactor u y * evalSecondOrder R.cosymmFactor u y)
      =ᶠ[nhds x] fun y ↦ evalSecondOrder R'.symmFactor u y * evalSecondOrder R'.cosymmFactor u y :=
    hI_ev.mul hL_ev
  have hLFuxx_ev : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
        partialUxx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ evalSecondOrder R'.cosymmFactor u y *
        partialUxx F' (u y) (deriv u y) (iteratedDeriv 2 u y) := hL_ev.mul hFuxx_ev
  have hLFux_ev : (fun y ↦ evalSecondOrder R.cosymmFactor u y *
        partialUx F (u y) (deriv u y) (iteratedDeriv 2 u y)) =ᶠ[nhds x]
      fun y ↦ evalSecondOrder R'.cosymmFactor u y *
        partialUx F' (u y) (deriv u y) (iteratedDeriv 2 u y) := hL_ev.mul hFux_ev
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [diffCommCoeff2_apply]
    rw [hFuxx_ev.eq_of_nhds, hg1_ev.deriv_eq, hg1_ev.eq_of_nhds, hFuxx_ev.deriv_eq]
  · simp only [diffCommCoeff1_apply]
    rw [hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds, hg1_ev.deriv_eq, hg1_ev.iteratedDeriv_eq 2,
      hg0_ev.deriv_eq, hg1_ev.eq_of_nhds, hFux_ev.deriv_eq, hdt hg1u_ev hg1ux_ev hg1uxx_ev]
  · simp only [integroCommCoeff0_apply, diffCommCoeff0_apply]
    rw [hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds, hg0_ev.deriv_eq, hg0_ev.iteratedDeriv_eq 2,
      hg1_ev.eq_of_nhds, hFu_ev.deriv_eq, hdt hg0u_ev hg0ux_ev hg0uxx_ev,
      hIL_ev.deriv_eq, hI_ev.eq_of_nhds, hL_ev.eq_of_nhds, hFuxx_ev.deriv_eq]
  · simp only [integroSymmResidual_apply, frechetDeriv2_apply]
    rw [hdt hIu_ev hIux_ev hIuxx_ev, hFu_ev.eq_of_nhds, hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds,
      hI_ev.eq_of_nhds, hI_ev.deriv_eq, hI_ev.iteratedDeriv_eq 2]
  · simp only [integroCosymmResidual_apply]
    rw [hdt hLu_ev hLux_ev hLuxx_ev, hLFuxx_ev.iteratedDeriv_eq 2,
      hLFux_ev.deriv_eq, hL_ev.eq_of_nhds, hFu_ev.eq_of_nhds]

/-! ### Proposition 2, Case 1 -/

/-- Second-order evolution right-hand side in Proposition 2, Case 1 (`main.tex` lines 544–553). -/
noncomputable def case1RHS (F₁ P H : ℝ → ℝ) (a₁ a₀ u₀ u₁ u₂ : ℝ) : ℝ :=
  -F₁ u₁ / u₂ +
    u₀ * (a₁ * Real.sqrt (F₁ u₁) / (u₁ ^ 2 * P u₁) -
      F₁ u₁ / (u₁ * P u₁) * deriv P u₁ + F₁ u₁ / u₁ ^ 2 - deriv F₁ u₁ / (2 * u₁)) +
    a₀ * Real.sqrt (F₁ u₁) / P u₁ + H u₁

theorem case1RHS_def (F₁ P H : ℝ → ℝ) (a₁ a₀ : ℝ) :
    case1RHS F₁ P H a₁ a₀ = fun u₀ u₁ u₂ ↦
      -F₁ u₁ / u₂ +
        u₀ * (a₁ * Real.sqrt (F₁ u₁) / (u₁ ^ 2 * P u₁) -
          F₁ u₁ / (u₁ * P u₁) * deriv P u₁ + F₁ u₁ / u₁ ^ 2 - deriv F₁ u₁ / (2 * u₁)) +
        a₀ * Real.sqrt (F₁ u₁) / P u₁ + H u₁ := by
  rfl

@[simp, grind =]
theorem case1RHS_apply (F₁ P H : ℝ → ℝ) (a₁ a₀ u₀ u₁ u₂ : ℝ) :
    case1RHS F₁ P H a₁ a₀ u₀ u₁ u₂ =
      -F₁ u₁ / u₂ +
        u₀ * (a₁ * Real.sqrt (F₁ u₁) / (u₁ ^ 2 * P u₁) -
          F₁ u₁ / (u₁ * P u₁) * deriv P u₁ + F₁ u₁ / u₁ ^ 2 - deriv F₁ u₁ / (2 * u₁)) +
        a₀ * Real.sqrt (F₁ u₁) / P u₁ + H u₁ := by
  rfl

/-- Integro-differential recursion operator in Proposition 2, Case 1 (`main.tex` lines 557–566). -/
noncomputable def case1RecursionOp (F₁ P : ℝ → ℝ) (a₁ k₁ k₀ α : ℝ) : IntegroDiffOp where
  g1 _ u₁ u₂ := k₁ * Real.sqrt (F₁ u₁) / u₂
  g0 _ u₁ _ := k₁ * Real.sqrt (F₁ u₁) / (2 * P u₁) * deriv P u₁ -
    k₁ * Real.sqrt (F₁ u₁) / (2 * u₁) - a₁ * k₁ / (2 * u₁ * P u₁) + k₀
  symmFactor _ u₁ _ := α * u₁
  cosymmFactor _ u₁ u₂ := P u₁ * u₂ / Real.sqrt (F₁ u₁)

@[simp, grind =]
theorem case1RecursionOp_g1 (F₁ P : ℝ → ℝ) (a₁ k₁ k₀ α : ℝ) :
    (case1RecursionOp F₁ P a₁ k₁ k₀ α).g1 = fun _ u₁ u₂ ↦ k₁ * Real.sqrt (F₁ u₁) / u₂ := by
  rfl

@[simp, grind =]
theorem case1RecursionOp_g0 (F₁ P : ℝ → ℝ) (a₁ k₁ k₀ α : ℝ) :
    (case1RecursionOp F₁ P a₁ k₁ k₀ α).g0 = fun _ u₁ _ ↦
      k₁ * Real.sqrt (F₁ u₁) / (2 * P u₁) * deriv P u₁ -
        k₁ * Real.sqrt (F₁ u₁) / (2 * u₁) - a₁ * k₁ / (2 * u₁ * P u₁) + k₀ := by
  rfl

@[simp, grind =]
theorem case1RecursionOp_symmFactor (F₁ P : ℝ → ℝ) (a₁ k₁ k₀ α : ℝ) :
    (case1RecursionOp F₁ P a₁ k₁ k₀ α).symmFactor = fun _ u₁ _ ↦ α * u₁ := by
  rfl

@[simp, grind =]
theorem case1RecursionOp_cosymmFactor (F₁ P : ℝ → ℝ) (a₁ k₁ k₀ α : ℝ) :
    (case1RecursionOp F₁ P a₁ k₁ k₀ α).cosymmFactor =
      fun _ u₁ u₂ ↦ P u₁ * u₂ / Real.sqrt (F₁ u₁) := by
  rfl

/-- Coupled ODE compatibility expression in Proposition 2, Case 1 (`main.tex` lines 570–590). -/
noncomputable def case1ODECond (F₁ P : ℝ → ℝ) (a₁ k₁ α u₁ : ℝ) : ℝ :=
  k₁ * u₁ ^ 2 * P u₁ ^ 2 * (u₁ * deriv P u₁ + P u₁) * iteratedDeriv 2 F₁ u₁ -
    k₁ * u₁ * P u₁ * (-3 * u₁ ^ 2 * P u₁ * iteratedDeriv 2 P u₁ + 2 * u₁ ^ 2 * deriv P u₁ ^ 2 -
      2 * u₁ * P u₁ * deriv P u₁ + 2 * P u₁ ^ 2) * deriv F₁ u₁ +
    2 * k₁ * (u₁ ^ 3 * P u₁ ^ 2 * iteratedDeriv 3 P u₁ -
      2 * u₁ ^ 3 * P u₁ * deriv P u₁ * iteratedDeriv 2 P u₁ +
      u₁ ^ 2 * P u₁ ^ 2 * iteratedDeriv 2 P u₁ + u₁ ^ 3 * deriv P u₁ ^ 3 -
      u₁ ^ 2 * P u₁ * deriv P u₁ ^ 2 - u₁ * P u₁ ^ 2 * deriv P u₁ + P u₁ ^ 3) * F₁ u₁ +
    2 * (4 * α * u₁ ^ 3 * P u₁ ^ 3 - k₁ * a₁ ^ 2) * (u₁ * deriv P u₁ + P u₁)

theorem case1ODECond_def (F₁ P : ℝ → ℝ) (a₁ k₁ α u₁ : ℝ) :
    case1ODECond F₁ P a₁ k₁ α u₁ =
      k₁ * u₁ ^ 2 * P u₁ ^ 2 * (u₁ * deriv P u₁ + P u₁) * iteratedDeriv 2 F₁ u₁ -
        k₁ * u₁ * P u₁ * (-3 * u₁ ^ 2 * P u₁ * iteratedDeriv 2 P u₁ +
          2 * u₁ ^ 2 * deriv P u₁ ^ 2 - 2 * u₁ * P u₁ * deriv P u₁ + 2 * P u₁ ^ 2) * deriv F₁ u₁ +
        2 * k₁ * (u₁ ^ 3 * P u₁ ^ 2 * iteratedDeriv 3 P u₁ -
          2 * u₁ ^ 3 * P u₁ * deriv P u₁ * iteratedDeriv 2 P u₁ +
          u₁ ^ 2 * P u₁ ^ 2 * iteratedDeriv 2 P u₁ + u₁ ^ 3 * deriv P u₁ ^ 3 -
          u₁ ^ 2 * P u₁ * deriv P u₁ ^ 2 - u₁ * P u₁ ^ 2 * deriv P u₁ + P u₁ ^ 3) * F₁ u₁ +
        2 * (4 * α * u₁ ^ 3 * P u₁ ^ 3 - k₁ * a₁ ^ 2) * (u₁ * deriv P u₁ + P u₁) := by
  rfl

private theorem case1_local_coeffs {F₁ P H : ℝ → ℝ} {a₁ a₀ k₁ k₀ α : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x)
    (hpos : 0 < F₁ (deriv u x)) (hu1 : deriv u x ≠ 0) (hPu : P (deriv u x) ≠ 0)
    (hu2 : iteratedDeriv 2 u x ≠ 0)
    (hF₁ : ContDiffAt ℝ 4 F₁ (deriv u x)) (hP : ContDiffAt ℝ 4 P (deriv u x))
    (hH : ContDiffAt ℝ 3 H (deriv u x)) :
    let F := case1RHS F₁ P H a₁ a₀
    let R := case1RecursionOp F₁ P a₁ k₁ k₀ α
    let p := (u x, deriv u x, iteratedDeriv 2 u x)
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p ∧
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      integroSymmResidual F R u x = 0 ∧
      integroCosymmResidual F R u x = 0 ∧
      case1ODECond F₁ P a₁ k₁ α (deriv u x) =
        (4 * deriv u x ^ 3 * P (deriv u x) ^ 3 / Real.sqrt (F₁ (deriv u x))) *
          integroCommCoeff0 F R u x := by
  intro F R p
  set u₁ := deriv u x
  set s : ℝ → ℝ := fun w ↦ Real.sqrt (F₁ w)
  obtain ⟨hs2, hs0, hF1_sq, hdF1, hddF1, hev_F1⟩ :=
    sqrt_jet_derivs (hF₁.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)) hpos
  have hs4 : ContDiffAt ℝ 4 s u₁ := hF₁.sqrt hpos.ne'
  have hs3 : ContDiffAt ℝ 3 s u₁ := hs4.of_le (by norm_num)
  have hs'3 : ContDiffAt ℝ 3 (deriv s) u₁ := contDiffAt_deriv_of_succ hs4
  have hs1 : ContDiffAt ℝ 1 s u₁ := hs4.of_le (by norm_num)
  have hs'1 : ContDiffAt ℝ 1 (deriv s) u₁ := hs'3.of_le (by norm_num)
  have hP3 : ContDiffAt ℝ 3 P u₁ := hP.of_le (by norm_num)
  have hP2 : ContDiffAt ℝ 2 P u₁ := hP.of_le (by norm_num)
  have hP1 : ContDiffAt ℝ 1 P u₁ := hP.of_le (by norm_num)
  have hP'3 : ContDiffAt ℝ 3 (deriv P) u₁ := contDiffAt_deriv_of_succ hP
  have hP'2 : ContDiffAt ℝ 2 (deriv P) u₁ := hP'3.of_le (by norm_num)
  have hP'1 : ContDiffAt ℝ 1 (deriv P) u₁ := hP'3.of_le (by norm_num)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let PF : ℝ → ℝ := fun w ↦ -s w ^ 2
  let Q0F : ℝ → ℝ := fun w ↦ a₀ * s w / P w + H w
  let q11 : ℝ → ℝ := fun w ↦ a₁ * s w / (w ^ 2 * P w)
  let q12 : ℝ → ℝ := fun w ↦ s w ^ 2 * deriv P w / (w * P w)
  let q13 : ℝ → ℝ := fun w ↦ s w ^ 2 / w ^ 2
  let q14 : ℝ → ℝ := fun w ↦ s w * deriv s w / w
  let Q1F : ℝ → ℝ := fun w ↦ q11 w - q12 w + q13 w - q14 w
  let K1 : ℝ → ℝ := fun w ↦ k₁ * s w
  let g01 : ℝ → ℝ := fun w ↦ k₁ * s w * deriv P w / (2 * P w)
  let g02 : ℝ → ℝ := fun w ↦ k₁ * s w / (2 * w)
  let g03 : ℝ → ℝ := fun w ↦ a₁ * k₁ / (2 * w * P w)
  let G00 : ℝ → ℝ := fun w ↦ g01 w - g02 w - g03 w + k₀
  let J : ℝ → ℝ := fun w ↦ α * w
  let L : ℝ → ℝ := fun w ↦ P w / s w
  let F' : ℝ → ℝ → ℝ → ℝ := ratJet PF Z Q0F Q1F
  let R' : IntegroDiffOp := ⟨ratJet K1 Z Z Z, ratJet Z Z G00 Z, fun _ u₁ _ ↦ J u₁, affJet L Z⟩
  have hw2P : u₁ ^ 2 * P u₁ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu1) hPu
  have hwP : u₁ * P u₁ ≠ 0 := mul_ne_zero hu1 hPu
  have hw2 : u₁ ^ 2 ≠ 0 := pow_ne_zero 2 hu1
  have h2P : 2 * P u₁ ≠ 0 := mul_ne_zero (by norm_num) hPu
  have h2w : 2 * u₁ ≠ 0 := mul_ne_zero (by norm_num) hu1
  have h2wP : 2 * u₁ * P u₁ ≠ 0 := mul_ne_zero h2w hPu
  have hq11_3 : ContDiffAt ℝ 3 q11 u₁ :=
    (contDiffAt_const.mul hs3).div ((contDiffAt_id.pow 2).mul hP3) hw2P
  have hq12_3 : ContDiffAt ℝ 3 q12 u₁ :=
    ((hs3.pow 2).mul hP'3).div (contDiffAt_id.mul hP3) hwP
  have hq13_3 : ContDiffAt ℝ 3 q13 u₁ := (hs3.pow 2).div (contDiffAt_id.pow 2) hw2
  have hq14_3 : ContDiffAt ℝ 3 q14 u₁ := (hs3.mul hs'3).div contDiffAt_id hu1
  have hPF3 : ContDiffAt ℝ 3 PF u₁ := (hs3.pow 2).neg
  have hQ0F3 : ContDiffAt ℝ 3 Q0F u₁ := ((contDiffAt_const.mul hs3).div hP3 hPu).add hH
  have hQ1F3 : ContDiffAt ℝ 3 Q1F u₁ := ((hq11_3.sub hq12_3).add hq13_3).sub hq14_3
  have hK1_3 : ContDiffAt ℝ 3 K1 u₁ := contDiffAt_const.mul hs3
  have hg01_3 : ContDiffAt ℝ 3 g01 u₁ :=
    ((contDiffAt_const.mul hs3).mul hP'3).div (contDiffAt_const.mul hP3) h2P
  have hg02_3 : ContDiffAt ℝ 3 g02 u₁ :=
    (contDiffAt_const.mul hs3).div (contDiffAt_const.mul contDiffAt_id) h2w
  have hg03_3 : ContDiffAt ℝ 3 g03 u₁ :=
    contDiffAt_const.div ((contDiffAt_const.mul contDiffAt_id).mul hP3) h2wP
  have hG00_3 : ContDiffAt ℝ 3 G00 u₁ := ((hg01_3.sub hg02_3).sub hg03_3).add contDiffAt_const
  have hJ3 : ContDiffAt ℝ 3 J u₁ := contDiffAt_const.mul contDiffAt_id
  have hL3 : ContDiffAt ℝ 3 L u₁ := hP3.div hs3 hs0
  have hZ3 : ContDiffAt ℝ 3 Z u₁ := contDiffAt_const
  have hne : p.2.2 + Z p.2.1 ≠ 0 := by simpa [Z] using hu2
  have hF'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hPF3 hZ3 hQ0F3 hQ1F3 hne
  have hg1'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g1 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hK1_3 hZ3 hZ3 hZ3 hne
  have hg0'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g0 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hZ3 hZ3 hG00_3 hZ3 hne
  have hI'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.symmFactor q.1 q.2.1 q.2.2) p :=
    hJ3.comp p contDiffAt_snd.fst
  have hL'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.cosymmFactor q.1 q.2.1 q.2.2) p :=
    contDiffAt_affJet hL3 hZ3
  have hev_p : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p,
      0 < F₁ q.2.1 ∧ F₁ q.2.1 = s q.2.1 ^ 2 ∧ deriv F₁ q.2.1 = 2 * s q.2.1 * deriv s q.2.1 ∧
        q.2.1 ≠ 0 :=
    (((continuous_snd.fst.continuousAt (x := p)).eventually hev_F1).and
      ((continuous_snd.fst.continuousAt (x := p)).eventually (isOpen_ne.mem_nhds hu1))).mono
      fun _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩
  have hF_ev : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ F' q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, hqd, hqu1⟩ ↦ by
      simp only [F, F', case1RHS_apply, ratJet_apply, PF, Q0F, Q1F, q11, q12, q13, q14, Z,
        add_zero, s]
      rw [← hqF1, hqd]
      field_simp [hqu1]
      ring
  have hg1_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g1 q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', ratJet_apply, K1, Z, s])
  have hg0_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g0 q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', ratJet_apply, G00, g01, g02, g03, Z, s]; ring)
  have hI_ev : (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.symmFactor q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', J])
  have hL_ev : (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.cosymmFactor q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', affJet_apply, L, Z, s]; ring)
  obtain ⟨hc2_eq, hc1_eq, hc0_eq, hsym_eq, hcos_eq⟩ :=
    integro_congr_nhds (hu.of_le (by norm_num)) hF_ev hg1_ev hg0_ev hI_ev hL_ev
  refine ⟨hF'_cd.congr_of_eventuallyEq hF_ev, hg1'_cd.congr_of_eventuallyEq hg1_ev,
    hg0'_cd.congr_of_eventuallyEq hg0_ev, hI'_cd.congr_of_eventuallyEq hI_ev,
    hL'_cd.congr_of_eventuallyEq hL_ev, ?_, ?_⟩
  · rw [hc2_eq]
    refine diffCommCoeff2_eq_zero_of_sqrt_rat (B := Z) (k₁ := k₁) hs1
      (contDiffAt_const : ContDiffAt ℝ 1 Z u₁) (hu.of_le (by norm_num)) (by simpa [Z] using hu2)
      (fun y ↦ by simp [R', evalSecondOrder_apply, ratJet_apply, K1, Z]) ?_
    have hu2_cont : ContinuousAt (iteratedDeriv 2 u) x := by
      rw [show iteratedDeriv 2 u = deriv (deriv u) from
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (contDiffAt_deriv_of_succ (n := 0)
        (contDiffAt_deriv_of_succ (n := 1) (hu.of_le (by norm_num)))).continuousAt
    filter_upwards [hu2_cont.eventually (isOpen_ne.mem_nhds hu2)] with y hy2
    rw [partialUxx_ratJet (by simpa [Z] using hy2)]
    simp [PF, Z, neg_neg]
  · obtain ⟨h_c1, h_c0, h_sym, h_cos⟩ := integro_rat0
      (hPF3.of_le (by norm_num)) (hQ0F3.of_le (by norm_num)) (hQ1F3.of_le (by norm_num))
      (hK1_3.of_le (by norm_num)) (hG00_3.of_le (by norm_num)) (hJ3.of_le (by norm_num))
      (hL3.of_le (by norm_num)) hu hu2
    dsimp only at h_c1 h_c0 h_sym h_cos
    have hPF_d1 : deriv PF u₁ = -2 * s u₁ * deriv s u₁ := by
      rw [show PF = fun w ↦ -s w ^ 2 from rfl, deriv.fun_neg, deriv_sq_at hs1]; ring
    have hPF_d2 :
        iteratedDeriv 2 PF u₁ = -2 * s u₁ * iteratedDeriv 2 s u₁ - 2 * deriv s u₁ ^ 2 := by
      rw [show PF = fun w ↦ -s w ^ 2 from rfl,
        show (fun w ↦ -s w ^ 2) = fun w ↦ (-1 : ℝ) * s w ^ 2 from funext fun w ↦ by ring,
        iteratedDeriv2_const_mul_at (hs2.pow 2), iteratedDeriv2_sq_at hs2]
      ring
    have hK1_d1 : deriv K1 u₁ = k₁ * deriv s u₁ := deriv_const_mul_at hs1
    have hK1_d2 : iteratedDeriv 2 K1 u₁ = k₁ * iteratedDeriv 2 s u₁ :=
      iteratedDeriv2_const_mul_at hs2
    have hJ_d1 : deriv J u₁ = α := by
      rw [show J = fun w ↦ α * w from rfl, deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
    have hJ_d2 : iteratedDeriv 2 J u₁ = 0 := by
      rw [show J = fun w ↦ α * w from rfl, iteratedDeriv2_const_mul_at contDiffAt_var,
        iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const', mul_zero]
    have hL_d1 : deriv L u₁ = (deriv P u₁ * s u₁ - P u₁ * deriv s u₁) / s u₁ ^ 2 :=
      deriv_div_at hP1 hs1 hs0
    have hL_d2 : iteratedDeriv 2 L u₁ =
        (iteratedDeriv 2 P u₁ * s u₁ ^ 2 - P u₁ * s u₁ * iteratedDeriv 2 s u₁ -
          2 * deriv P u₁ * s u₁ * deriv s u₁ + 2 * P u₁ * deriv s u₁ ^ 2) / s u₁ ^ 3 :=
      iteratedDeriv2_div_at hP2 hs2 hs0
    have hq11_d1 : deriv q11 u₁ =
        (a₁ * deriv s u₁ * (u₁ ^ 2 * P u₁) - a₁ * s u₁ * (2 * u₁ * P u₁ + u₁ ^ 2 * deriv P u₁)) /
          (u₁ ^ 2 * P u₁) ^ 2 := by
      rw [show q11 = fun w ↦ a₁ * s w / (w ^ 2 * P w) from rfl,
        deriv_div_at (contDiffAt_const.mul hs1) ((contDiffAt_var.pow 2).mul hP1) hw2P,
        deriv_const_mul_at hs1, deriv_mul_at (contDiffAt_var.pow 2) hP1,
        deriv_sq_at contDiffAt_var, deriv_id'', mul_one]
    have hq12_d1 : deriv q12 u₁ =
        ((2 * s u₁ * deriv s u₁ * deriv P u₁ + s u₁ ^ 2 * iteratedDeriv 2 P u₁) * (u₁ * P u₁) -
          s u₁ ^ 2 * deriv P u₁ * (P u₁ + u₁ * deriv P u₁)) / (u₁ * P u₁) ^ 2 := by
      rw [show q12 = fun w ↦ s w ^ 2 * deriv P w / (w * P w) from rfl,
        deriv_div_at ((hs1.pow 2).mul hP'1) (contDiffAt_var.mul hP1) hwP,
        deriv_mul_at (hs1.pow 2) hP'1, deriv_sq_at hs1,
        show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by
          rw [iteratedDeriv_succ, iteratedDeriv_one],
        deriv_mul_at contDiffAt_var hP1, deriv_id'', one_mul]
    have hq13_d1 : deriv q13 u₁ =
        (2 * s u₁ * deriv s u₁ * u₁ ^ 2 - s u₁ ^ 2 * (2 * u₁)) / (u₁ ^ 2) ^ 2 := by
      rw [show q13 = fun w ↦ s w ^ 2 / w ^ 2 from rfl,
        deriv_div_at (hs1.pow 2) (contDiffAt_var.pow 2) hw2,
        deriv_sq_at hs1, deriv_sq_at contDiffAt_var, deriv_id'', mul_one]
    have hq14_d1 : deriv q14 u₁ =
        ((deriv s u₁ ^ 2 + s u₁ * iteratedDeriv 2 s u₁) * u₁ - s u₁ * deriv s u₁) / u₁ ^ 2 := by
      rw [show q14 = fun w ↦ s w * deriv s w / w from rfl,
        deriv_div_at (hs1.mul hs'1) contDiffAt_var hu1, deriv_mul_at hs1 hs'1, deriv_id'', mul_one,
        show deriv (deriv s) u₁ = iteratedDeriv 2 s u₁ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
      ring
    have hQ1F_d1 : deriv Q1F u₁ = deriv q11 u₁ - deriv q12 u₁ + deriv q13 u₁ - deriv q14 u₁ := by
      rw [show Q1F = fun w ↦ ((q11 w - q12 w) + q13 w) - q14 w from rfl,
        deriv_sub_at ((hq11_3.sub hq12_3).add hq13_3 |>.of_le (by norm_num))
          (hq14_3.of_le (by norm_num)),
        deriv_add_at ((hq11_3.sub hq12_3).of_le (by norm_num)) (hq13_3.of_le (by norm_num)),
        deriv_sub_at (hq11_3.of_le (by norm_num)) (hq12_3.of_le (by norm_num))]
    have hg01_d1 : deriv g01 u₁ =
        ((k₁ * deriv s u₁ * deriv P u₁ + k₁ * s u₁ * iteratedDeriv 2 P u₁) * (2 * P u₁) -
          k₁ * s u₁ * deriv P u₁ * (2 * deriv P u₁)) / (2 * P u₁) ^ 2 := by
      rw [show g01 = fun w ↦ k₁ * s w * deriv P w / (2 * P w) from rfl,
        deriv_div_at ((contDiffAt_const.mul hs1).mul hP'1) (contDiffAt_const.mul hP1) h2P,
        deriv_mul_at (contDiffAt_const.mul hs1) hP'1, deriv_const_mul_at hs1,
        deriv_const_mul_at hP1,
        show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have hg02_d1 : deriv g02 u₁ =
        (k₁ * deriv s u₁ * (2 * u₁) - k₁ * s u₁ * 2) / (2 * u₁) ^ 2 := by
      rw [show g02 = fun w ↦ k₁ * s w / (2 * w) from rfl,
        deriv_div_at (contDiffAt_const.mul hs1) (contDiffAt_const.mul contDiffAt_var) h2w,
        deriv_const_mul_at hs1, deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
    have hg03_d1 : deriv g03 u₁ =
        (-(a₁ * k₁) * (2 * P u₁ + 2 * u₁ * deriv P u₁)) / (2 * u₁ * P u₁) ^ 2 := by
      rw [show g03 = fun w ↦ a₁ * k₁ / (2 * w * P w) from rfl,
        deriv_div_at contDiffAt_const ((contDiffAt_const.mul contDiffAt_var).mul hP1) h2wP,
        deriv_const', zero_mul, zero_sub,
        deriv_mul_at (contDiffAt_const.mul contDiffAt_var) hP1,
        deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
      ring
    have hG00_d1 : deriv G00 u₁ = deriv g01 u₁ - deriv g02 u₁ - deriv g03 u₁ := by
      rw [show G00 = fun w ↦ ((g01 w - g02 w) - g03 w) + k₀ from rfl,
        deriv_add_const,
        deriv_sub_at ((hg01_3.sub hg02_3).of_le (by norm_num)) (hg03_3.of_le (by norm_num)),
        deriv_sub_at (hg01_3.of_le (by norm_num)) (hg02_3.of_le (by norm_num))]
    have hnum_g01_cd2 : ContDiffAt ℝ 2 (fun w ↦ k₁ * s w * deriv P w) u₁ :=
      (contDiffAt_const.mul hs2).mul hP'2
    have hnum_g01_d1 : deriv (fun w ↦ k₁ * s w * deriv P w) u₁ =
        k₁ * deriv s u₁ * deriv P u₁ + k₁ * s u₁ * iteratedDeriv 2 P u₁ := by
      rw [deriv_mul_at (contDiffAt_const.mul hs1) hP'1, deriv_const_mul_at hs1,
        show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]]
    have hnum_g01_d2 : iteratedDeriv 2 (fun w ↦ k₁ * s w * deriv P w) u₁ =
        k₁ * iteratedDeriv 2 s u₁ * deriv P u₁ + 2 * k₁ * deriv s u₁ * iteratedDeriv 2 P u₁ +
          k₁ * s u₁ * iteratedDeriv 3 P u₁ := by
      rw [iteratedDeriv2_mul_at (contDiffAt_const.mul hs2) hP'2, deriv_const_mul_at hs1,
        iteratedDeriv2_const_mul_at hs2,
        show deriv (deriv P) u₁ = iteratedDeriv 2 P u₁ by
          rw [iteratedDeriv_succ, iteratedDeriv_one],
        show iteratedDeriv 2 (deriv P) u₁ = iteratedDeriv 3 P u₁ by rw [← iteratedDeriv_succ']]
      ring
    have hg01_d2 : iteratedDeriv 2 g01 u₁ =
        ((k₁ * iteratedDeriv 2 s u₁ * deriv P u₁ + 2 * k₁ * deriv s u₁ * iteratedDeriv 2 P u₁ +
            k₁ * s u₁ * iteratedDeriv 3 P u₁) * (2 * P u₁) ^ 2 -
          k₁ * s u₁ * deriv P u₁ * (2 * P u₁) * (2 * iteratedDeriv 2 P u₁) -
          2 * (k₁ * deriv s u₁ * deriv P u₁ + k₁ * s u₁ * iteratedDeriv 2 P u₁) * (2 * P u₁) *
            (2 * deriv P u₁) +
          2 * (k₁ * s u₁ * deriv P u₁) * (2 * deriv P u₁) ^ 2) / (2 * P u₁) ^ 3 := by
      rw [show g01 = fun w ↦ (k₁ * s w * deriv P w) / (2 * P w) from rfl,
        iteratedDeriv2_div_at hnum_g01_cd2 (contDiffAt_const.mul hP2) h2P,
        hnum_g01_d2, hnum_g01_d1, deriv_const_mul_at hP1, iteratedDeriv2_const_mul_at hP2]
    have hg02_d2 : iteratedDeriv 2 g02 u₁ =
        (k₁ * iteratedDeriv 2 s u₁ * (2 * u₁) ^ 2 -
          2 * (k₁ * deriv s u₁) * (2 * u₁) * 2 + 2 * (k₁ * s u₁) * 2 ^ 2) / (2 * u₁) ^ 3 := by
      rw [show g02 = fun w ↦ (k₁ * s w) / (2 * w) from rfl,
        iteratedDeriv2_div_at (contDiffAt_const.mul hs2) (contDiffAt_const.mul contDiffAt_var) h2w,
        iteratedDeriv2_const_mul_at hs2, deriv_const_mul_at hs1,
        deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one,
        iteratedDeriv2_const_mul_at contDiffAt_var,
        show iteratedDeriv 2 (fun w : ℝ ↦ w) u₁ = 0 by
          rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const']]
      ring
    have hg03_d2 : iteratedDeriv 2 g03 u₁ =
        (-(a₁ * k₁) * (2 * u₁ * P u₁) * (4 * deriv P u₁ + 2 * u₁ * iteratedDeriv 2 P u₁) +
          2 * (a₁ * k₁) * (2 * P u₁ + 2 * u₁ * deriv P u₁) ^ 2) / (2 * u₁ * P u₁) ^ 3 := by
      rw [show g03 = fun w ↦ (a₁ * k₁) / (2 * w * P w) from rfl,
        iteratedDeriv2_div_at contDiffAt_const ((contDiffAt_const.mul contDiffAt_var).mul hP2)
          h2wP,
        deriv_const', iteratedDeriv2_const_at,
        deriv_mul_at (contDiffAt_const.mul contDiffAt_var) hP1,
        iteratedDeriv2_mul_at (contDiffAt_const.mul contDiffAt_var) hP2,
        deriv_const_mul_at contDiffAt_var, iteratedDeriv2_const_mul_at contDiffAt_var,
        deriv_id'', mul_one,
        show iteratedDeriv 2 (fun w : ℝ ↦ w) u₁ = 0 by
          rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const']]
      ring
    have hG00_d2 : iteratedDeriv 2 G00 u₁ =
        iteratedDeriv 2 g01 u₁ - iteratedDeriv 2 g02 u₁ - iteratedDeriv 2 g03 u₁ := by
      rw [show G00 = fun w ↦ ((g01 w - g02 w) - g03 w) + k₀ from rfl,
        iteratedDeriv2_add_at ((hg01_3.sub hg02_3).sub hg03_3 |>.of_le (by norm_num))
          contDiffAt_const,
        iteratedDeriv2_const_at, add_zero,
        iteratedDeriv2_sub_at ((hg01_3.sub hg02_3).of_le (by norm_num))
          (hg03_3.of_le (by norm_num)),
        iteratedDeriv2_sub_at (hg01_3.of_le (by norm_num)) (hg02_3.of_le (by norm_num))]
    have hs0' : Real.sqrt (F₁ (deriv u x)) ≠ 0 := hs0
    have hu1' : deriv u x ≠ 0 := hu1
    have hPu' : P (deriv u x) ≠ 0 := hPu
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1_eq, h_c1, hPF_d1, hK1_d1, hK1_d2, hQ1F_d1, hq11_d1, hq12_d1, hq13_d1, hq14_d1,
        hG00_d1, hg01_d1, hg02_d1, hg03_d1]
      dsimp only [PF, Q1F, q11, q12, q13, q14, K1, s, u₁]
      field_simp [hs0', hu1', hPu', hu2]
      ring
    · rw [hsym_eq, h_sym, hJ_d1, hJ_d2]
      dsimp only [PF, Q1F, J, s, u₁]
      ring
    · rw [hcos_eq, h_cos, hPF_d1, hPF_d2, hL_d1, hL_d2, hQ1F_d1, hq11_d1, hq12_d1, hq13_d1, hq14_d1]
      dsimp only [PF, Q1F, q11, q12, q13, q14, L, s, u₁]
      field_simp [hs0', hu1', hPu']
      ring
    · rw [hc0_eq, h_c0, case1ODECond_def, hF1_sq, hdF1, hddF1, hPF_d1, hJ_d1, hL_d1,
        hQ1F_d1, hq11_d1, hq12_d1, hq13_d1, hq14_d1, hG00_d1, hg01_d1, hg02_d1, hg03_d1,
        hG00_d2, hg01_d2, hg02_d2, hg03_d2]
      dsimp only [PF, Q1F, q11, q12, q13, q14, K1, J, L, s, u₁]
      rw [Real.sqrt_sq (Real.sqrt_nonneg _)]
      field_simp [hs0', hu1', hPu']
      ring

/-- Characterization of `case1RecursionOp` as an integro-differential recursion operator on an open
jet domain $U$ (`main.tex` lines 541–592). -/
theorem case1_isIntegroRecursionOpOn_iff {F₁ P H : ℝ → ℝ} {a₁ a₀ k₁ k₀ α : ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hdom : ∀ p ∈ U, 0 < F₁ p.2.1 ∧ p.2.1 ≠ 0 ∧ P p.2.1 ≠ 0 ∧ p.2.2 ≠ 0)
    (hF₁ : ∀ p ∈ U, ContDiffAt ℝ 4 F₁ p.2.1) (hP : ∀ p ∈ U, ContDiffAt ℝ 4 P p.2.1)
    (hH : ∀ p ∈ U, ContDiffAt ℝ 3 H p.2.1) :
    IsIntegroRecursionOpOn (case1RHS F₁ P H a₁ a₀) (case1RecursionOp F₁ P a₁ k₁ k₀ α) U ↔
      ∀ p ∈ U, case1ODECond F₁ P a₁ k₁ α p.2.1 = 0 := by
  have hcd : ∀ p ∈ U,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ case1RHS F₁ P H a₁ a₀ q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case1RecursionOp F₁ P a₁ k₁ k₀ α).g1 q.1 q.2.1 q.2.2)
        p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case1RecursionOp F₁ P a₁ k₁ k₀ α).g0 q.1 q.2.1 q.2.2)
        p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case1RecursionOp F₁ P a₁ k₁ k₀ α).symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case1RecursionOp F₁ P a₁ k₁ k₀ α).cosymmFactor q.1 q.2.1 q.2.2)
        p := fun p hp ↦ by
    obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
    obtain ⟨hpos, h1, hPu, h2⟩ := hdom p hp
    have hl := case1_local_coeffs (a₁ := a₁) (a₀ := a₀) (k₁ := k₁) (k₀ := k₀) (α := α)
      hu.contDiffAt (hu1 ▸ hpos) (hu1 ▸ h1) (hu1 ▸ hPu) (hu2 ▸ h2)
      (hu1 ▸ hF₁ p hp) (hu1 ▸ hP p hp) (hu1 ▸ hH p hp)
    rw [hu0, hu1, hu2] at hl
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩
  refine ⟨fun hR p hp ↦ ?_, fun hode ↦ ?_⟩
  · obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
    have hxU : (u 0, deriv u 0, iteratedDeriv 2 u 0) ∈ U := by rwa [hu0, hu1, hu2]
    obtain ⟨hpos, h1, hPu, h2⟩ := hdom p hp
    have hl := case1_local_coeffs (a₁ := a₁) (a₀ := a₀) (k₁ := k₁) (k₀ := k₀) (α := α)
      hu.contDiffAt (hu1 ▸ hpos) (hu1 ▸ h1) (hu1 ▸ hPu) (hu2 ▸ h2)
      (hu1 ▸ hF₁ p hp) (hu1 ▸ hP p hp) (hu1 ▸ hH p hp)
    have hloc := isIntegroRecursionOpOn_imp_local_coeffs (case1RHS F₁ P H a₁ a₀)
      (case1RecursionOp F₁ P a₁ k₁ k₀ α) U hU (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) hR hu hxU
    have heq := hl.2.2.2.2.2.2.2.2.2
    rw [hloc.2.2.1, mul_zero, hu1] at heq
    exact heq
  · refine isIntegroRecursionOpOn_of_components (case1RHS F₁ P H a₁ a₀)
      (case1RecursionOp F₁ P a₁ k₁ k₀ α) U (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) fun u hu x hxU ↦ ?_
    obtain ⟨hpos, h1, hPu, h2⟩ := hdom _ hxU
    have hl := case1_local_coeffs (a₁ := a₁) (a₀ := a₀) (k₁ := k₁) (k₀ := k₀) (α := α)
      hu.contDiffAt hpos h1 hPu h2 (hF₁ _ hxU) (hP _ hxU) (hH _ hxU)
    have hfac : 4 * deriv u x ^ 3 * P (deriv u x) ^ 3 / Real.sqrt (F₁ (deriv u x)) ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h1)) (pow_ne_zero 3 hPu))
        (Real.sqrt_pos.mpr hpos).ne'
    have hcomm0 : integroCommCoeff0 (case1RHS F₁ P H a₁ a₀)
        (case1RecursionOp F₁ P a₁ k₁ k₀ α) u x = 0 := by
      have h0 := hode _ hxU
      rw [hl.2.2.2.2.2.2.2.2.2] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    exact ⟨hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.1, hcomm0, hl.2.2.2.2.2.2.2.1,
      hl.2.2.2.2.2.2.2.2.1⟩

/-- Non-degenerate witness for Proposition 2, Case 1 (Subcase 1.1):
$F_1(u_1) = u_1^2(1 + u_1^2)$, $P(u_1) = u_1 / (4(1 + u_1^2))$, $a_1 = a_0 = k_0 = 0$, $H = 0$,
$k_1 = 1/4$, $\alpha = 1$ on $U = \{(u, u_x, u_{xx}) \mid u_x > 0,\ u_{xx} \ne 0\}$ containing
$(1, 1, 1)$. -/
theorem case1_witness :
    let F₁ : ℝ → ℝ := fun u₁ ↦ u₁ ^ 2 * (1 + u₁ ^ 2)
    let P : ℝ → ℝ := fun u₁ ↦ u₁ / (4 * (1 + u₁ ^ 2))
    let H : ℝ → ℝ := fun _ ↦ 0
    let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ p.2.2 ≠ 0}
    IsOpen U ∧ (1, 1, 1) ∈ U ∧
      IsIntegroRecursionOpOn (case1RHS F₁ P H 0 0) (case1RecursionOp F₁ P 0 (1 / 4) 0 1) U := by
  intro F₁ P H U
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd.fst).inter
      (isOpen_ne.preimage continuous_snd.snd)
  have hmem : (1, 1, 1) ∈ U := ⟨by norm_num, by norm_num⟩
  have hP_cd : ContDiff ℝ 4 P :=
    contDiff_id.div (contDiff_const.mul (contDiff_const.add (contDiff_id.pow 2)))
      fun w ↦ by positivity
  have hF₁_cd : ContDiff ℝ 4 F₁ :=
    (contDiff_id.pow 2).mul (contDiff_const.add (contDiff_id.pow 2))
  have hdP : deriv P = fun w ↦ (1 - w ^ 2) / (4 * (1 + w ^ 2) ^ 2) := by
    ext w
    have hd := ((hasDerivAt_id w).div
      (((hasDerivAt_const w 1).add ((hasDerivAt_id w).pow 2)).const_mul 4)
      (by dsimp; positivity)).deriv
    refine hd.trans ?_
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    field_simp [show 1 + w ^ 2 ≠ 0 by positivity]
    ring
  have hddP : iteratedDeriv 2 P = fun w ↦ (w ^ 3 - 3 * w) / (2 * (1 + w ^ 2) ^ 3) := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdP]
    have hd := (((hasDerivAt_const w 1).sub ((hasDerivAt_id w).pow 2)).div
      ((((hasDerivAt_const w 1).add ((hasDerivAt_id w).pow 2)).pow 2).const_mul 4)
      (by dsimp; positivity)).deriv
    refine hd.trans ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    field_simp [show 1 + w ^ 2 ≠ 0 by positivity]
    ring
  have hdddP :
      iteratedDeriv 3 P = fun w ↦ 3 * (-w ^ 4 + 6 * w ^ 2 - 1) / (2 * (1 + w ^ 2) ^ 4) := by
    ext w
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hddP]
    have hd := ((((hasDerivAt_id w).pow 3).sub ((hasDerivAt_id w).const_mul 3)).div
      ((((hasDerivAt_const w 1).add ((hasDerivAt_id w).pow 2)).pow 3).const_mul 2)
      (by dsimp; positivity)).deriv
    refine hd.trans ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    field_simp [show 1 + w ^ 2 ≠ 0 by positivity]
    ring
  have hdF₁ : deriv F₁ = fun w ↦ 2 * w + 4 * w ^ 3 := by
    ext w
    have hd := (((hasDerivAt_id w).pow 2).mul
      ((hasDerivAt_const w 1).add ((hasDerivAt_id w).pow 2))).deriv
    refine hd.trans ?_
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    ring
  have hddF₁ : iteratedDeriv 2 F₁ = fun w ↦ 2 + 12 * w ^ 2 := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdF₁]
    have hd := (((hasDerivAt_id w).const_mul 2).add
      (((hasDerivAt_id w).pow 3).const_mul 4)).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  refine ⟨hU, hmem, (case1_isIntegroRecursionOpOn_iff hU (fun p hp ↦ ?_)
    (fun p _ ↦ hF₁_cd.contDiffAt) (fun p _ ↦ hP_cd.contDiffAt)
    (fun p _ ↦ contDiffAt_const)).mpr fun p hp ↦ ?_⟩
  · exact ⟨by dsimp only [F₁]; positivity [hp.1], hp.1.ne',
      div_ne_zero hp.1.ne' (by positivity), hp.2⟩
  · rw [case1ODECond_def, hdP, hddP, hdddP, hdF₁, hddF₁]
    dsimp only [F₁, P]
    field_simp [show 1 + p.2.1 ^ 2 ≠ 0 by positivity]
    ring

/-! ### Proposition 2, Case 2 -/

/-- Second-order evolution right-hand side in Proposition 2, Case 2 (`main.tex` lines 597–600). -/
noncomputable def case2RHS (F₁ : ℝ → ℝ) (b₁ b₂ _ u₁ u₂ : ℝ) : ℝ :=
  -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) + Real.sqrt (F₁ u₁) / (b₁ + b₂ * u₁)

theorem case2RHS_def (F₁ : ℝ → ℝ) (b₁ b₂ : ℝ) :
    case2RHS F₁ b₁ b₂ = fun _ u₁ u₂ ↦
      -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) +
        Real.sqrt (F₁ u₁) / (b₁ + b₂ * u₁) := by
  rfl

@[simp, grind =]
theorem case2RHS_apply (F₁ : ℝ → ℝ) (b₁ b₂ u₀ u₁ u₂ : ℝ) :
    case2RHS F₁ b₁ b₂ u₀ u₁ u₂ =
      -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) +
        Real.sqrt (F₁ u₁) / (b₁ + b₂ * u₁) := by
  rfl

/-- Integro-differential recursion operator in Proposition 2, Case 2 (`main.tex` lines 604–612). -/
noncomputable def case2RecursionOp (F₁ : ℝ → ℝ) (b₁ b₂ k₁ k₀ α : ℝ) : IntegroDiffOp where
  g1 _ u₁ u₂ := k₁ * Real.sqrt (F₁ u₁) / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁))
  g0 _ u₁ u₂ := k₁ * b₂ * F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) -
    k₁ * b₂ * Real.sqrt (F₁ u₁) / (b₁ + b₂ * u₁) + k₀
  symmFactor _ u₁ _ := u₁ + b₁ / b₂
  cosymmFactor _ u₁ u₂ :=
    α * b₂ * ((u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) /
      ((b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)))

@[simp, grind =]
theorem case2RecursionOp_g1 (F₁ : ℝ → ℝ) (b₁ b₂ k₁ k₀ α : ℝ) :
    (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).g1 = fun _ u₁ u₂ ↦
      k₁ * Real.sqrt (F₁ u₁) / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) := by
  rfl

@[simp, grind =]
theorem case2RecursionOp_g0 (F₁ : ℝ → ℝ) (b₁ b₂ k₁ k₀ α : ℝ) :
    (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).g0 = fun _ u₁ u₂ ↦
      k₁ * b₂ * F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) -
        k₁ * b₂ * Real.sqrt (F₁ u₁) / (b₁ + b₂ * u₁) + k₀ := by
  rfl

@[simp, grind =]
theorem case2RecursionOp_symmFactor (F₁ : ℝ → ℝ) (b₁ b₂ k₁ k₀ α : ℝ) :
    (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).symmFactor = fun _ u₁ _ ↦ u₁ + b₁ / b₂ := by
  rfl

@[simp, grind =]
theorem case2RecursionOp_cosymmFactor (F₁ : ℝ → ℝ) (b₁ b₂ k₁ k₀ α : ℝ) :
    (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).cosymmFactor = fun _ u₁ u₂ ↦
      α * b₂ * ((u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) /
        ((b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁))) := by
  rfl

private theorem case2_local_coeffs {F₁ : ℝ → ℝ} {b₁ b₂ k₁ k₀ α : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) (hb₂ : b₂ ≠ 0)
    (hpos : 0 < F₁ (deriv u x)) (hb : b₁ + b₂ * deriv u x ≠ 0)
    (hne : iteratedDeriv 2 u x + (b₁ + b₂ * deriv u x) * Real.sqrt (F₁ (deriv u x)) ≠ 0)
    (hF₁ : ContDiffAt ℝ 3 F₁ (deriv u x)) :
    let F := case2RHS F₁ b₁ b₂
    let R := case2RecursionOp F₁ b₁ b₂ k₁ k₀ α
    let p := (u x, deriv u x, iteratedDeriv 2 u x)
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p ∧
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      integroCommCoeff0 F R u x = 0 ∧
      integroSymmResidual F R u x = 0 ∧
      integroCosymmResidual F R u x = 0 := by
  intro F R p
  set u₁ := deriv u x
  set s : ℝ → ℝ := fun w ↦ Real.sqrt (F₁ w)
  obtain ⟨hs2, hs0, _, _, _, hev_F1⟩ :=
    sqrt_jet_derivs (hF₁.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) hpos
  have hs3 : ContDiffAt ℝ 3 s u₁ := hF₁.sqrt hpos.ne'
  have hs1 : ContDiffAt ℝ 1 s u₁ := hs3.of_le (by norm_num)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let linB : ℝ → ℝ := fun w ↦ b₁ + b₂ * w
  let PF : ℝ → ℝ := fun w ↦ -s w ^ 2
  let B : ℝ → ℝ := fun w ↦ linB w * s w
  let Q0F : ℝ → ℝ := fun w ↦ s w / linB w
  let K1 : ℝ → ℝ := fun w ↦ k₁ * s w
  let P1 : ℝ → ℝ := fun w ↦ k₁ * b₂ * s w ^ 2
  let G00 : ℝ → ℝ := fun w ↦ -k₁ * b₂ * s w / linB w + k₀
  let J : ℝ → ℝ := fun w ↦ w + b₁ / b₂
  let L : ℝ → ℝ := fun w ↦ α * b₂ / (linB w * s w)
  let N : ℝ → ℝ := fun w ↦ L w * B w
  let F' : ℝ → ℝ → ℝ → ℝ := ratJet PF B Q0F Z
  let R' : IntegroDiffOp := ⟨ratJet K1 B Z Z, ratJet P1 B G00 Z, fun _ u₁ _ ↦ J u₁, affJet L N⟩
  have hlinB3 : ContDiffAt ℝ 3 linB u₁ := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hlinB2 : ContDiffAt ℝ 2 linB u₁ := hlinB3.of_le (by norm_num)
  have hlinB1 : ContDiffAt ℝ 1 linB u₁ := hlinB3.of_le (by norm_num)
  have hlinB_s : linB u₁ * s u₁ ≠ 0 := mul_ne_zero hb hs0
  have hPF3 : ContDiffAt ℝ 3 PF u₁ := (hs3.pow 2).neg
  have hB3 : ContDiffAt ℝ 3 B u₁ := hlinB3.mul hs3
  have hQ0F3 : ContDiffAt ℝ 3 Q0F u₁ := hs3.div hlinB3 hb
  have hK1_3 : ContDiffAt ℝ 3 K1 u₁ := contDiffAt_const.mul hs3
  have hP1_3 : ContDiffAt ℝ 3 P1 u₁ := contDiffAt_const.mul (hs3.pow 2)
  have hG00_3 : ContDiffAt ℝ 3 G00 u₁ :=
    ((contDiffAt_const.mul hs3).div hlinB3 hb).add contDiffAt_const
  have hJ3 : ContDiffAt ℝ 3 J u₁ := contDiffAt_id.add contDiffAt_const
  have hL3 : ContDiffAt ℝ 3 L u₁ := contDiffAt_const.div (hlinB3.mul hs3) hlinB_s
  have hN3 : ContDiffAt ℝ 3 N u₁ := hL3.mul hB3
  have hZ3 : ContDiffAt ℝ 3 Z u₁ := contDiffAt_const
  have hF'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hPF3 hB3 hQ0F3 hZ3 hne
  have hg1'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g1 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hK1_3 hB3 hZ3 hZ3 hne
  have hg0'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g0 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hP1_3 hB3 hG00_3 hZ3 hne
  have hI'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.symmFactor q.1 q.2.1 q.2.2) p :=
    hJ3.comp p contDiffAt_snd.fst
  have hL'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.cosymmFactor q.1 q.2.1 q.2.2) p :=
    contDiffAt_affJet hL3 hN3
  have hev_p : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p,
      0 < F₁ q.2.1 ∧ F₁ q.2.1 = s q.2.1 ^ 2 ∧ linB q.2.1 ≠ 0 :=
    (((continuous_snd.fst.continuousAt (x := p)).eventually hev_F1).and
      ((hlinB1.continuousAt.comp_of_eq (continuous_snd.fst.continuousAt (x := p)) rfl).eventually
        (isOpen_ne.mem_nhds hb))).mono fun _ ⟨⟨h1, h2, _⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  have hF_ev : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ F' q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, _⟩ ↦ by
      simp only [F, F', case2RHS_apply, ratJet_apply, PF, B, Q0F, linB, Z, mul_zero, add_zero, s]
      rw [← hqF1]
  have hg1_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g1 q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', ratJet_apply, K1, B, linB, Z, s])
  have hg0_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g0 q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, _⟩ ↦ by
      simp only [R, R', case2RecursionOp_g0, ratJet_apply, P1, B, G00, linB, Z, mul_zero,
        add_zero, s]
      rw [← hqF1]
      ring
  have hI_ev : (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.symmFactor q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', J])
  have hL_ev : (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.cosymmFactor q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨hqpos, _, hqb⟩ ↦ by
      have hqs0 : s q.2.1 ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      simp only [R, R', case2RecursionOp_cosymmFactor, affJet_apply, L, N, B, linB, s]
      field_simp [hqb, hqs0]
  obtain ⟨hc2_eq, hc1_eq, hc0_eq, hsym_eq, hcos_eq⟩ :=
    integro_congr_nhds (hu.of_le (by norm_num)) hF_ev hg1_ev hg0_ev hI_ev hL_ev
  obtain ⟨hd1, hd0⟩ := diffComm_ratB (hPF3.of_le (by norm_num)) (hB3.of_le (by norm_num))
    (hQ0F3.of_le (by norm_num)) (hK1_3.of_le (by norm_num)) (hP1_3.of_le (by norm_num))
    (hG00_3.of_le (by norm_num)) hu hne
  obtain ⟨hi_shift, hi_sym, hi_cos⟩ := integro_ratB_affB (hPF3.of_le (by norm_num))
    (hB3.of_le (by norm_num)) (hQ0F3.of_le (by norm_num)) (hJ3.of_le (by norm_num))
    (hL3.of_le (by norm_num)) hu hne
  have hlinB_d1 : deriv linB u₁ = b₂ := by
    rw [show linB = fun w ↦ b₁ + b₂ * w from rfl, deriv_const_add,
      deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
  have hlinB_d2 : iteratedDeriv 2 linB u₁ = 0 := by
    rw [show linB = fun w ↦ b₁ + b₂ * w from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv linB = fun _ ↦ b₂ from funext fun w ↦ by
        rw [show linB = fun z ↦ b₁ + b₂ * z from rfl, deriv_const_add,
          deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one],
      deriv_const']
  have hPF_d1 : deriv PF u₁ = -2 * s u₁ * deriv s u₁ := by
    rw [show PF = fun w ↦ -s w ^ 2 from rfl, deriv.fun_neg, deriv_sq_at hs1]; ring
  have hPF_d2 : iteratedDeriv 2 PF u₁ = -2 * s u₁ * iteratedDeriv 2 s u₁ - 2 * deriv s u₁ ^ 2 := by
    rw [show PF = fun w ↦ -s w ^ 2 from rfl,
      show (fun w ↦ -s w ^ 2) = fun w ↦ (-1 : ℝ) * s w ^ 2 from funext fun w ↦ by ring,
      iteratedDeriv2_const_mul_at (hs2.pow 2), iteratedDeriv2_sq_at hs2]
    ring
  have hB_d1 : deriv B u₁ = b₂ * s u₁ + linB u₁ * deriv s u₁ := by
    rw [show B = fun w ↦ linB w * s w from rfl, deriv_mul_at hlinB1 hs1, hlinB_d1]
  have hB_d2 : iteratedDeriv 2 B u₁ = 2 * b₂ * deriv s u₁ + linB u₁ * iteratedDeriv 2 s u₁ := by
    rw [show B = fun w ↦ linB w * s w from rfl, iteratedDeriv2_mul_at hlinB2 hs2, hlinB_d1,
      hlinB_d2]
    ring
  have hQ0F_d2 : iteratedDeriv 2 Q0F u₁ =
      (iteratedDeriv 2 s u₁ * linB u₁ ^ 2 - 2 * deriv s u₁ * linB u₁ * b₂ +
        2 * s u₁ * b₂ ^ 2) / linB u₁ ^ 3 := by
    rw [show Q0F = fun w ↦ s w / linB w from rfl, iteratedDeriv2_div_at hs2 hlinB2 hb,
      hlinB_d1, hlinB_d2]
    ring
  have hK1_d1 : deriv K1 u₁ = k₁ * deriv s u₁ := deriv_const_mul_at hs1
  have hK1_d2 : iteratedDeriv 2 K1 u₁ = k₁ * iteratedDeriv 2 s u₁ :=
    iteratedDeriv2_const_mul_at hs2
  have hP1_d1 : deriv P1 u₁ = 2 * k₁ * b₂ * s u₁ * deriv s u₁ := by
    rw [show P1 = fun w ↦ k₁ * b₂ * s w ^ 2 from rfl, deriv_const_mul_at (hs1.pow 2),
      deriv_sq_at hs1]
    ring
  have hP1_d2 : iteratedDeriv 2 P1 u₁ =
      2 * k₁ * b₂ * (s u₁ * iteratedDeriv 2 s u₁ + deriv s u₁ ^ 2) := by
    rw [show P1 = fun w ↦ k₁ * b₂ * s w ^ 2 from rfl,
      iteratedDeriv2_const_mul_at (hs2.pow 2), iteratedDeriv2_sq_at hs2]
    ring
  have hG00_d1 : deriv G00 u₁ =
      ((-k₁ * b₂ * deriv s u₁) * linB u₁ - (-k₁ * b₂ * s u₁) * b₂) / linB u₁ ^ 2 := by
    rw [show G00 = fun w ↦ (-k₁ * b₂ * s w) / linB w + k₀ from funext fun w ↦ by ring,
      deriv_add_const, deriv_div_at (contDiffAt_const.mul hs1) hlinB1 hb,
      deriv_const_mul_at hs1, hlinB_d1]
  have hG00_d2 : iteratedDeriv 2 G00 u₁ =
      ((-k₁ * b₂ * iteratedDeriv 2 s u₁) * linB u₁ ^ 2 -
        2 * (-k₁ * b₂ * deriv s u₁) * linB u₁ * b₂ +
        2 * (-k₁ * b₂ * s u₁) * b₂ ^ 2) / linB u₁ ^ 3 := by
    have hG00_div_cd2 : ContDiffAt ℝ 2 (fun w ↦ (-k₁ * b₂ * s w) / linB w) u₁ :=
      (contDiffAt_const.mul hs2).div hlinB2 hb
    rw [show G00 = fun w ↦ (-k₁ * b₂ * s w) / linB w + k₀ from funext fun w ↦ by ring,
      iteratedDeriv2_add_at hG00_div_cd2 contDiffAt_const,
      iteratedDeriv2_const_at, add_zero,
      iteratedDeriv2_div_at (contDiffAt_const.mul hs2) hlinB2 hb,
      iteratedDeriv2_const_mul_at hs2, deriv_const_mul_at hs1, hlinB_d1, hlinB_d2]
    ring
  have hJ_d1 : deriv J u₁ = 1 := by
    rw [show J = fun w ↦ w + b₁ / b₂ from rfl, deriv_add_const, deriv_id'']
  have hJ_d2 : iteratedDeriv 2 J u₁ = 0 := by
    rw [show J = fun w ↦ w + b₁ / b₂ from rfl,
      iteratedDeriv2_add_at contDiffAt_var contDiffAt_const,
      iteratedDeriv2_const_at, add_zero,
      iteratedDeriv_succ, iteratedDeriv_one, deriv_id'', deriv_const']
  have hL_d1 : deriv L u₁ =
      (-(α * b₂) * (b₂ * s u₁ + linB u₁ * deriv s u₁)) / (linB u₁ * s u₁) ^ 2 := by
    rw [show L = fun w ↦ α * b₂ / (linB w * s w) from rfl,
      deriv_div_at contDiffAt_const (hlinB1.mul hs1) hlinB_s, deriv_const', zero_mul, zero_sub,
      deriv_mul_at hlinB1 hs1, hlinB_d1]
    ring
  have hL_d2 : iteratedDeriv 2 L u₁ =
      (-(α * b₂) * (linB u₁ * s u₁) * (2 * b₂ * deriv s u₁ + linB u₁ * iteratedDeriv 2 s u₁) +
        2 * (α * b₂) * (b₂ * s u₁ + linB u₁ * deriv s u₁) ^ 2) / (linB u₁ * s u₁) ^ 3 := by
    rw [show L = fun w ↦ α * b₂ / (linB w * s w) from rfl,
      iteratedDeriv2_div_at contDiffAt_const (hlinB2.mul hs2) hlinB_s,
      deriv_const', iteratedDeriv2_const_at, deriv_mul_at hlinB1 hs1,
      iteratedDeriv2_mul_at hlinB2 hs2, hlinB_d1, hlinB_d2]
    ring
  have hs0' : Real.sqrt (F₁ (deriv u x)) ≠ 0 := hs0
  have hlinB0' : b₁ + b₂ * deriv u x ≠ 0 := hb
  refine ⟨hF'_cd.congr_of_eventuallyEq hF_ev, hg1'_cd.congr_of_eventuallyEq hg1_ev,
    hg0'_cd.congr_of_eventuallyEq hg0_ev, hI'_cd.congr_of_eventuallyEq hI_ev,
    hL'_cd.congr_of_eventuallyEq hL_ev, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc2_eq]
    refine diffCommCoeff2_eq_zero_of_sqrt_rat (B := B) (k₁ := k₁) hs1 (hlinB1.mul hs1)
      (hu.of_le (by norm_num)) hne
      (fun y ↦ by simp [R', evalSecondOrder_apply, ratJet_apply, K1, B, linB, Z]) ?_
    have hu2_cont : ContinuousAt (iteratedDeriv 2 u) x := by
      rw [show iteratedDeriv 2 u = deriv (deriv u) from
        funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact (contDiffAt_deriv_of_succ (n := 0)
        (contDiffAt_deriv_of_succ (n := 1) (hu.of_le (by norm_num)))).continuousAt
    have hBu_cont : ContinuousAt (fun y ↦ B (deriv u y)) x :=
      (hlinB1.mul hs1).continuousAt.comp_of_eq
        (contDiffAt_deriv_of_succ (n := 1) (hu.of_le (by norm_num))).continuousAt rfl
    filter_upwards [(hu2_cont.add hBu_cont).eventually (isOpen_ne.mem_nhds hne)] with y hy
    rw [partialUxx_ratJet hy]
    simp [PF, B, linB, neg_neg]
  · rw [hc1_eq, hd1, hPF_d1, hPF_d2, hB_d1, hB_d2, hQ0F_d2, hK1_d1, hK1_d2, hP1_d1, hG00_d1]
    dsimp only [PF, B, K1, P1, linB, s, u₁]
    field_simp [hlinB0', hs0', hne]
    ring
  · rw [hc0_eq, integroCommCoeff0_apply]
    dsimp only [F', R', N, Z]
    rw [hd0, add_assoc, hi_shift, hPF_d1, hPF_d2, hB_d1, hQ0F_d2, hP1_d1, hP1_d2, hG00_d2, hL_d1,
      hJ_d1]
    dsimp only [PF, B, P1, J, L, linB, s, u₁]
    field_simp [hlinB0', hs0', hne, hb₂]
    ring
  · rw [hsym_eq, integroSymmResidual_apply]
    dsimp only [F', R', Z]
    rw [hi_sym, hJ_d2]
    ring
  · rw [hcos_eq, integroCosymmResidual_apply]
    dsimp only [F', R', N, Z]
    rw [hi_cos, hPF_d1, hPF_d2, hB_d1, hB_d2, hQ0F_d2, hL_d1, hL_d2]
    dsimp only [PF, B, L, linB, s, u₁]
    field_simp [hlinB0', hs0', hne]
    ring

/-- Unconditional verification of `case2RecursionOp` as an integro-differential recursion operator
in Proposition 2, Case 2 (`main.tex` lines 594–615). -/
theorem case2_isIntegroRecursionOpOn {F₁ : ℝ → ℝ} {b₁ b₂ k₁ k₀ α : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hb₂ : b₂ ≠ 0)
    (hdom : ∀ p ∈ U,
      0 < F₁ p.2.1 ∧ b₁ + b₂ * p.2.1 ≠ 0 ∧ p.2.2 + (b₁ + b₂ * p.2.1) * Real.sqrt (F₁ p.2.1) ≠ 0)
    (hF₁ : ∀ p ∈ U, ContDiffAt ℝ 3 F₁ p.2.1) :
    IsIntegroRecursionOpOn (case2RHS F₁ b₁ b₂) (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α) U := by
  have hcd : ∀ p ∈ U,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ case2RHS F₁ b₁ b₂ q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).g1 q.1 q.2.1 q.2.2)
        p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).g0 q.1 q.2.1 q.2.2)
        p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α).cosymmFactor q.1 q.2.1 q.2.2)
        p := fun p hp ↦ by
    obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
    obtain ⟨hpos, hb, hne⟩ := hdom p hp
    have hl := case2_local_coeffs (k₁ := k₁) (k₀ := k₀) (α := α) hu.contDiffAt hb₂
      (hu1 ▸ hpos) (hu1 ▸ hb) (hu1 ▸ hu2 ▸ hne) (hu1 ▸ hF₁ p hp)
    rw [hu0, hu1, hu2] at hl
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1⟩
  refine isIntegroRecursionOpOn_of_components (case2RHS F₁ b₁ b₂)
    (case2RecursionOp F₁ b₁ b₂ k₁ k₀ α) U (fun q hq ↦ (hcd q hq).1)
    (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
    (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) fun u hu x hxU ↦ ?_
  obtain ⟨hpos, hb, hne⟩ := hdom _ hxU
  have hl := case2_local_coeffs (k₁ := k₁) (k₀ := k₀) (α := α) hu.contDiffAt hb₂
    hpos hb hne (hF₁ _ hxU)
  exact hl.2.2.2.2.2

/-- Non-degenerate witness for Proposition 2, Case 2: $F_1(u_1) = u_1^2 + 1$, $b_1 = 0$,
$b_2 = 1$, $k_1 = 1$, $k_0 = 0$, $\alpha = 1$ on
$U = \{(u, u_x, u_{xx}) \mid u_x \ne 0,\ u_{xx} + u_x\sqrt{u_x^2 + 1} \ne 0\}$ containing
$(0, 1, 1)$. -/
theorem case2_witness :
    let F₁ : ℝ → ℝ := fun u₁ ↦ u₁ ^ 2 + 1
    let U : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ≠ 0 ∧ p.2.2 + p.2.1 * Real.sqrt (p.2.1 ^ 2 + 1) ≠ 0}
    IsOpen U ∧ (0, 1, 1) ∈ U ∧
      IsIntegroRecursionOpOn (case2RHS F₁ 0 1) (case2RecursionOp F₁ 0 1 1 0 1) U := by
  intro F₁ U
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + p.2.1 * Real.sqrt (p.2.1 ^ 2 + 1)) :=
    continuous_snd.snd.add (continuous_snd.fst.mul
      ((continuous_snd.fst.pow 2 |>.add continuous_const).sqrt))
  have hU : IsOpen U :=
    (isOpen_ne.preimage continuous_snd.fst).inter (isOpen_ne.preimage hcont)
  have hmem : (0, 1, 1) ∈ U := ⟨by norm_num, by positivity⟩
  have hF₁_cd : ContDiff ℝ 3 F₁ := (contDiff_id.pow 2).add contDiff_const
  refine ⟨hU, hmem, case2_isIntegroRecursionOpOn (by norm_num) (fun p hp ↦ ?_)
    (fun p _ ↦ hF₁_cd.contDiffAt)⟩
  refine ⟨by dsimp only [F₁]; positivity, by simpa using hp.1, by simpa [F₁] using hp.2⟩

end Papers.arxiv_2406_07425
