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

public import Papers.arxiv_2406_07425.RecursionOperators.JetIdentities

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition 2, Cases 3.1, 3.2, and 4: Integro-Differential and Differential Classification

This module formalizes Proposition 2, Cases 3.1, 3.2, and 4, of
`arXiv:2406.07425v1` under standard Lean axioms:

- **Case 3.1 & Case 3.2** (`\label{EQ-F1-C}`, `main.tex` lines 617–672): for
  $u_t = -F_1(u_x)/u_{xx} + C(u_x)$ (`case3RHS`), `case31RecursionOp` ($I = \alpha$,
  $\Lambda = u_{xx}/F_1(u_x)$) and `case32RecursionOp` ($I = \alpha u_x$,
  $\Lambda = u_x u_{xx}/F_1(u_x)$) are integro-differential recursion operators on an open jet
  domain $U$ (where $F_1(u_x) > 0$, $u_{xx} \ne 0$) if and only if `case31ODECond` respectively
  `case32ODECond` vanishes on $U$; verified by non-constant witnesses `case31_witness`
  ($F_1(u_x) = u_x^{4/3}$, $C = \mathrm{id}$, $k_1 = 9$, $\alpha = -1$) and `case32_witness`
  ($F_1(u_x) = u_x^4$, $C = 0$).
- **Case 4** (`\label{Eq-F1-F2}`, `main.tex` lines 673–713): for
  $u_t = -F_1(u_x)/(u_{xx} + (b_1 + b_2 u_x)\sqrt{F_1(u_x)}) + F_2(u_x)$ (`case4RHS`) with
  $k_1 \ne 0$, `case4RecursionOp` is a first-order differential recursion operator on an open jet
  domain $U$ (where $F_1(u_x) > 0$, $u_{xx} + (b_1 + b_2 u_x)\sqrt{F_1(u_x)} \ne 0$) if and
  only if the coupled third-order ODE `case4ODECond` vanishes on $U$; verified by the
  non-degenerate witness `case4_witness` ($F_1(u_x) = u_x^6$, $F_2(u_x) = u_x^3/(1 + u_x)$,
  $b_1 = b_2 = k_1 = 1$).

## Main declarations

- `Papers.arxiv_2406_07425.case3RHS`, `Papers.arxiv_2406_07425.case31RecursionOp`,
  `Papers.arxiv_2406_07425.case31ODECond`,
  `Papers.arxiv_2406_07425.case31_isIntegroRecursionOpOn_iff`,
  `Papers.arxiv_2406_07425.case31_witness`
- `Papers.arxiv_2406_07425.case32RecursionOp`, `Papers.arxiv_2406_07425.case32ODECond`,
  `Papers.arxiv_2406_07425.case32_isIntegroRecursionOpOn_iff`,
  `Papers.arxiv_2406_07425.case32_witness`
- `Papers.arxiv_2406_07425.case4RHS`, `Papers.arxiv_2406_07425.case4RecursionOp`,
  `Papers.arxiv_2406_07425.case4ODECond`,
  `Papers.arxiv_2406_07425.case4_isDiffRecursionOpOn_iff`,
  `Papers.arxiv_2406_07425.case4_witness`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v1`), Section 2, Proposition 2: item 3 (lines 617–672) and item 4
  (lines
  673–713).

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

private theorem sqrt_jet_derivs3 {F₁ : ℝ → ℝ} {w : ℝ}
    (hF₁ : ContDiffAt ℝ 3 F₁ w) (hpos : 0 < F₁ w) :
    let s := fun z ↦ Real.sqrt (F₁ z)
    ContDiffAt ℝ 3 s w ∧ s w ≠ 0 ∧
      F₁ w = s w ^ 2 ∧
      F₁ w ^ (5 / 2 : ℝ) = s w ^ 5 ∧
      deriv F₁ w = 2 * s w * deriv s w ∧
      iteratedDeriv 2 F₁ w = 2 * s w * iteratedDeriv 2 s w + 2 * deriv s w ^ 2 ∧
      iteratedDeriv 3 F₁ w =
        2 * s w * iteratedDeriv 3 s w + 6 * deriv s w * iteratedDeriv 2 s w ∧
      ∀ᶠ z in nhds w, 0 < F₁ z ∧ F₁ z = s z ^ 2 ∧ deriv F₁ z = 2 * s z * deriv s z := by
  intro s
  have hs : ContDiffAt ℝ 3 s w := hF₁.sqrt hpos.ne'
  have hs2 : ContDiffAt ℝ 2 s w := hs.of_le (by norm_num)
  have hs1 : ContDiffAt ℝ 1 s w := hs.of_le (by norm_num)
  have hs'2 : ContDiffAt ℝ 2 (deriv s) w := contDiffAt_deriv_of_succ hs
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
  have hd_ev : deriv F₁ =ᶠ[nhds w] fun z ↦ 2 * (s z * deriv s z) :=
    hev_all.mono fun z hz ↦ by rw [hz.2.2]; ring
  have hrpow : F₁ w ^ (5 / 2 : ℝ) = s w ^ 5 := by
    rw [show s w = Real.sqrt (F₁ w) from rfl, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (F₁ w ^ (1 / 2 : ℝ)) 5, ← Real.rpow_mul hpos.le]
    norm_num
  have hd3 : iteratedDeriv 3 F₁ w =
      2 * s w * iteratedDeriv 3 s w + 6 * deriv s w * iteratedDeriv 2 s w := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', hd_ev.iteratedDeriv_eq 2,
      iteratedDeriv2_const_mul_at (hs2.mul hs'2), iteratedDeriv2_mul_at hs2 hs'2,
      show deriv (deriv s) w = iteratedDeriv 2 s w by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 2 (deriv s) w = iteratedDeriv 3 s w by rw [← iteratedDeriv_succ']]
    ring
  exact ⟨hs, (Real.sqrt_pos.mpr hpos).ne', (Real.sq_sqrt hpos.le).symm, hrpow,
    by rw [hev.deriv_eq, deriv_sq_at hs1],
    by rw [hev.iteratedDeriv_eq 2, iteratedDeriv2_sq_at hs2], hd3, hev_all⟩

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

private theorem diff_congr_nhds {F F' g1 g1' g0 g0' : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 2 u x)
    (hF : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ F' q.1 q.2.1 q.2.2)
    (hg1 : (fun q : ℝ × ℝ × ℝ ↦ g1 q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ g1' q.1 q.2.1 q.2.2)
    (hg0 : (fun q : ℝ × ℝ × ℝ ↦ g0 q.1 q.2.1 q.2.2) =ᶠ[nhds (u x, deriv u x, iteratedDeriv 2 u x)]
      fun q ↦ g0' q.1 q.2.1 q.2.2) :
    diffCommCoeff2 F ⟨g1, g0⟩ u x = diffCommCoeff2 F' ⟨g1', g0'⟩ u x ∧
      diffCommCoeff1 F ⟨g1, g0⟩ u x = diffCommCoeff1 F' ⟨g1', g0'⟩ u x ∧
      diffCommCoeff0 F ⟨g1, g0⟩ u x = diffCommCoeff0 F' ⟨g1', g0'⟩ u x := by
  obtain ⟨hF_ev, hFu_ev, hFux_ev, hFuxx_ev⟩ := jet_eval_congr_nhds hu hF
  obtain ⟨hg1_ev, hg1u_ev, hg1ux_ev, hg1uxx_ev⟩ := jet_eval_congr_nhds hu hg1
  obtain ⟨hg0_ev, hg0u_ev, hg0ux_ev, hg0uxx_ev⟩ := jet_eval_congr_nhds hu hg0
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
  refine ⟨?_, ?_, ?_⟩
  · simp only [diffCommCoeff2_apply]
    rw [hFuxx_ev.eq_of_nhds, hg1_ev.deriv_eq, hg1_ev.eq_of_nhds, hFuxx_ev.deriv_eq]
  · simp only [diffCommCoeff1_apply]
    rw [hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds, hg1_ev.deriv_eq, hg1_ev.iteratedDeriv_eq 2,
      hg0_ev.deriv_eq, hg1_ev.eq_of_nhds, hFux_ev.deriv_eq, hdt hg1u_ev hg1ux_ev hg1uxx_ev]
  · simp only [diffCommCoeff0_apply]
    rw [hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds, hg0_ev.deriv_eq, hg0_ev.iteratedDeriv_eq 2,
      hg1_ev.eq_of_nhds, hFu_ev.deriv_eq, hdt hg0u_ev hg0ux_ev hg0uxx_ev]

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
  obtain ⟨hc2, hc1, hc0⟩ := diff_congr_nhds hu hF hg1 hg0
  obtain ⟨hF_ev, hFu_ev, hFux_ev, hFuxx_ev⟩ := jet_eval_congr_nhds hu hF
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
  refine ⟨hc2, hc1, ?_, ?_, ?_⟩
  · simp only [integroCommCoeff0_apply]
    rw [hc0, hFuxx_ev.eq_of_nhds, hIL_ev.deriv_eq, hI_ev.eq_of_nhds, hL_ev.eq_of_nhds,
      hFuxx_ev.deriv_eq]
  · simp only [integroSymmResidual_apply, frechetDeriv2_apply]
    rw [hdt hIu_ev hIux_ev hIuxx_ev, hFu_ev.eq_of_nhds, hFux_ev.eq_of_nhds, hFuxx_ev.eq_of_nhds,
      hI_ev.eq_of_nhds, hI_ev.deriv_eq, hI_ev.iteratedDeriv_eq 2]
  · simp only [integroCosymmResidual_apply]
    rw [hdt hLu_ev hLux_ev hLuxx_ev, hLFuxx_ev.iteratedDeriv_eq 2,
      hLFux_ev.deriv_eq, hL_ev.eq_of_nhds, hFu_ev.eq_of_nhds]

/-! ### Proposition 2, Case 3 (Subcases 3.1 and 3.2) -/

/-- Second-order evolution right-hand side in Proposition 2, Case 3 (`\label{EQ-F1-C}`,
`main.tex` line 621): $u_t = -F_1(u_x)/u_{xx} + C(u_x)$. -/
noncomputable def case3RHS (F₁ C : ℝ → ℝ) (_ u₁ u₂ : ℝ) : ℝ :=
  -F₁ u₁ / u₂ + C u₁

theorem case3RHS_def (F₁ C : ℝ → ℝ) :
    case3RHS F₁ C = fun _ u₁ u₂ ↦ -F₁ u₁ / u₂ + C u₁ := by
  rfl

@[simp, grind =]
theorem case3RHS_apply (F₁ C : ℝ → ℝ) (u₀ u₁ u₂ : ℝ) :
    case3RHS F₁ C u₀ u₁ u₂ = -F₁ u₁ / u₂ + C u₁ := by
  rfl

/-- Integro-differential recursion operator in Proposition 2, Case 3.1 (`main.tex` lines
631–638). -/
noncomputable def case31RecursionOp (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) : IntegroDiffOp where
  g1 _ u₁ u₂ := k₁ * Real.sqrt (F₁ u₁) / u₂
  g0 _ u₁ _ := -k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ + k₀
  symmFactor _ _ _ := α
  cosymmFactor _ u₁ u₂ := u₂ / F₁ u₁

@[simp, grind =]
theorem case31RecursionOp_g1 (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case31RecursionOp F₁ k₁ k₀ α).g1 = fun _ u₁ u₂ ↦ k₁ * Real.sqrt (F₁ u₁) / u₂ := by
  rfl

@[simp, grind =]
theorem case31RecursionOp_g0 (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case31RecursionOp F₁ k₁ k₀ α).g0 =
      fun _ u₁ _ ↦ -k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ + k₀ := by
  rfl

@[simp, grind =]
theorem case31RecursionOp_symmFactor (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case31RecursionOp F₁ k₁ k₀ α).symmFactor = fun _ _ _ ↦ α := by
  rfl

@[simp, grind =]
theorem case31RecursionOp_cosymmFactor (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case31RecursionOp F₁ k₁ k₀ α).cosymmFactor = fun _ u₁ u₂ ↦ u₂ / F₁ u₁ := by
  rfl

/-- ODE compatibility expression in Proposition 2, Case 3.1 (`main.tex` lines 644–647). -/
noncomputable def case31ODECond (F₁ : ℝ → ℝ) (k₁ α u₁ : ℝ) : ℝ :=
  k₁ * (4 * F₁ u₁ ^ 4 * iteratedDeriv 3 F₁ u₁ -
      6 * F₁ u₁ ^ 3 * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ + 3 * F₁ u₁ ^ 2 * deriv F₁ u₁ ^ 3) +
    16 * α * F₁ u₁ ^ (5 / 2 : ℝ) * deriv F₁ u₁

theorem case31ODECond_def (F₁ : ℝ → ℝ) (k₁ α u₁ : ℝ) :
    case31ODECond F₁ k₁ α u₁ =
      k₁ * (4 * F₁ u₁ ^ 4 * iteratedDeriv 3 F₁ u₁ -
          6 * F₁ u₁ ^ 3 * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ +
          3 * F₁ u₁ ^ 2 * deriv F₁ u₁ ^ 3) +
        16 * α * F₁ u₁ ^ (5 / 2 : ℝ) * deriv F₁ u₁ := by
  rfl

/-- Integro-differential recursion operator in Proposition 2, Case 3.2 (`main.tex` lines
654–661). -/
noncomputable def case32RecursionOp (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) : IntegroDiffOp where
  g1 _ u₁ u₂ := k₁ * Real.sqrt (F₁ u₁) / u₂
  g0 _ u₁ _ := -k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ + k₀
  symmFactor _ u₁ _ := α * u₁
  cosymmFactor _ u₁ u₂ := u₁ * u₂ / F₁ u₁

@[simp, grind =]
theorem case32RecursionOp_g1 (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case32RecursionOp F₁ k₁ k₀ α).g1 = fun _ u₁ u₂ ↦ k₁ * Real.sqrt (F₁ u₁) / u₂ := by
  rfl

@[simp, grind =]
theorem case32RecursionOp_g0 (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case32RecursionOp F₁ k₁ k₀ α).g0 =
      fun _ u₁ _ ↦ -k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ + k₀ := by
  rfl

@[simp, grind =]
theorem case32RecursionOp_symmFactor (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case32RecursionOp F₁ k₁ k₀ α).symmFactor = fun _ u₁ _ ↦ α * u₁ := by
  rfl

@[simp, grind =]
theorem case32RecursionOp_cosymmFactor (F₁ : ℝ → ℝ) (k₁ k₀ α : ℝ) :
    (case32RecursionOp F₁ k₁ k₀ α).cosymmFactor = fun _ u₁ u₂ ↦ u₁ * u₂ / F₁ u₁ := by
  rfl

/-- ODE compatibility expression in Proposition 2, Case 3.2 (`main.tex` lines 667–670). -/
noncomputable def case32ODECond (F₁ : ℝ → ℝ) (k₁ α u₁ : ℝ) : ℝ :=
  k₁ * (4 * F₁ u₁ ^ 4 * iteratedDeriv 3 F₁ u₁ -
      6 * F₁ u₁ ^ 3 * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ + 3 * F₁ u₁ ^ 2 * deriv F₁ u₁ ^ 3) +
    16 * α * F₁ u₁ ^ (5 / 2 : ℝ) * u₁ * (u₁ * deriv F₁ u₁ - 4 * F₁ u₁)

theorem case32ODECond_def (F₁ : ℝ → ℝ) (k₁ α u₁ : ℝ) :
    case32ODECond F₁ k₁ α u₁ =
      k₁ * (4 * F₁ u₁ ^ 4 * iteratedDeriv 3 F₁ u₁ -
          6 * F₁ u₁ ^ 3 * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ +
          3 * F₁ u₁ ^ 2 * deriv F₁ u₁ ^ 3) +
        16 * α * F₁ u₁ ^ (5 / 2 : ℝ) * u₁ * (u₁ * deriv F₁ u₁ - 4 * F₁ u₁) := by
  rfl

private theorem case3_core {F₁ C : ℝ → ℝ} {k₁ k₀ c0 c1 d0 d1 : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x) (hpos : 0 < F₁ (deriv u x)) (hu2 : iteratedDeriv 2 u x ≠ 0)
    (hF₁ : ContDiffAt ℝ 4 F₁ (deriv u x)) (hC : ContDiffAt ℝ 3 C (deriv u x)) :
    let F := case3RHS F₁ C
    let R : IntegroDiffOp :=
      { g1 := fun _ u₁ u₂ ↦ k₁ * Real.sqrt (F₁ u₁) / u₂
        g0 := fun _ u₁ _ ↦ -k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ + k₀
        symmFactor := fun _ u₁ _ ↦ c0 + c1 * u₁
        cosymmFactor := fun _ u₁ u₂ ↦ (d0 + d1 * u₁) * u₂ / F₁ u₁ }
    let p := (u x, deriv u x, iteratedDeriv 2 u x)
    let s1 := Real.sqrt (F₁ (deriv u x))
    ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) p ∧
      diffCommCoeff2 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      diffCommCoeff1 F ⟨R.g1, R.g0⟩ u x = 0 ∧
      integroSymmResidual F R u x = 0 ∧
      integroCosymmResidual F R u x = 0 ∧
      k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
          6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
          3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) -
        32 * ((c0 + c1 * deriv u x) * d1 + c1 * (d0 + d1 * deriv u x)) * s1 ^ 7 +
        32 * (c0 + c1 * deriv u x) * (d0 + d1 * deriv u x) * s1 ^ 6 *
          deriv (fun w ↦ Real.sqrt (F₁ w)) (deriv u x) =
        -16 * s1 ^ 7 * integroCommCoeff0 F R u x := by
  intro F R p s1
  set u₁ := deriv u x
  set s : ℝ → ℝ := fun w ↦ Real.sqrt (F₁ w)
  obtain ⟨hs3, hs0, hF1_sq, _, hdF1, hddF1, hdddF1, hev_F1⟩ :=
    sqrt_jet_derivs3 (hF₁.of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hpos
  have hs4 : ContDiffAt ℝ 4 s u₁ := hF₁.sqrt hpos.ne'
  have hs2 : ContDiffAt ℝ 2 s u₁ := hs3.of_le (by norm_num)
  have hs1 : ContDiffAt ℝ 1 s u₁ := hs3.of_le (by norm_num)
  have hs'3 : ContDiffAt ℝ 3 (deriv s) u₁ := contDiffAt_deriv_of_succ hs4
  have hs'2 : ContDiffAt ℝ 2 (deriv s) u₁ := hs'3.of_le (by norm_num)
  have hs'1 : ContDiffAt ℝ 1 (deriv s) u₁ := hs'3.of_le (by norm_num)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let PF : ℝ → ℝ := fun w ↦ -s w ^ 2
  let K1 : ℝ → ℝ := fun w ↦ k₁ * s w
  let G00 : ℝ → ℝ := fun w ↦ -(k₁ / 2) * deriv s w + k₀
  let J : ℝ → ℝ := fun w ↦ c0 + c1 * w
  let L : ℝ → ℝ := fun w ↦ (d0 + d1 * w) / s w ^ 2
  let F' : ℝ → ℝ → ℝ → ℝ := ratJet PF Z C Z
  let R' : IntegroDiffOp := ⟨ratJet K1 Z Z Z, ratJet Z Z G00 Z, fun _ u₁ _ ↦ J u₁, affJet L Z⟩
  have hPF3 : ContDiffAt ℝ 3 PF u₁ := (hs3.pow 2).neg
  have hK1_3 : ContDiffAt ℝ 3 K1 u₁ := contDiffAt_const.mul hs3
  have hG00_3 : ContDiffAt ℝ 3 G00 u₁ := (contDiffAt_const.mul hs'3).add contDiffAt_const
  have hJ3 : ContDiffAt ℝ 3 J u₁ := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hL3 : ContDiffAt ℝ 3 L u₁ :=
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).div (hs3.pow 2) (pow_ne_zero 2 hs0)
  have hZ3 : ContDiffAt ℝ 3 Z u₁ := contDiffAt_const
  have hne : p.2.2 + Z p.2.1 ≠ 0 := by simpa [Z] using hu2
  have hF'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hPF3 hZ3 hC hZ3 hne
  have hg1'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g1 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hK1_3 hZ3 hZ3 hZ3 hne
  have hg0'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.g0 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hZ3 hZ3 hG00_3 hZ3 hne
  have hI'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.symmFactor q.1 q.2.1 q.2.2) p :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd.fst)
  have hL'_cd : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ R'.cosymmFactor q.1 q.2.1 q.2.2) p :=
    contDiffAt_affJet hL3 hZ3
  have hev_p : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p,
      0 < F₁ q.2.1 ∧ F₁ q.2.1 = s q.2.1 ^ 2 ∧ deriv F₁ q.2.1 = 2 * s q.2.1 * deriv s q.2.1 :=
    (continuous_snd.fst.continuousAt (x := p)).eventually hev_F1
  have hF_ev : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ F' q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, _⟩ ↦ by
      simp only [F, F', case3RHS_apply, ratJet_apply, PF, Z, mul_zero, add_zero, s]
      rw [← hqF1]
  have hg1_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g1 q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', ratJet_apply, K1, Z, s])
  have hg0_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g0 q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨hqpos, _, hqd⟩ ↦ by
      have hqs0 : s q.2.1 ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      simp only [R, R', ratJet_apply, G00, Z, mul_zero, add_zero, zero_add, zero_div, s]
      rw [hqd]
      field_simp [hqs0]
      ring
  have hI_ev : (fun q : ℝ × ℝ × ℝ ↦ R.symmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.symmFactor q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', J])
  have hL_ev : (fun q : ℝ × ℝ × ℝ ↦ R.cosymmFactor q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.cosymmFactor q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, _⟩ ↦ by
      simp only [R, R', affJet_apply, L, Z, add_zero, s]
      rw [← hqF1]
      ring
  obtain ⟨hc2_eq, hc1_eq, hc0_eq, hsym_eq, hcos_eq⟩ :=
    integro_congr_nhds (hu.of_le (by norm_num)) hF_ev hg1_ev hg0_ev hI_ev hL_ev
  obtain ⟨h_c1, h_c0, h_sym, h_cos⟩ := integro_rat0
    (hPF3.of_le (by norm_num)) (hC.of_le (by norm_num)) (hZ3.of_le (by norm_num))
    (hK1_3.of_le (by norm_num)) (hG00_3.of_le (by norm_num)) (hJ3.of_le (by norm_num))
    (hL3.of_le (by norm_num)) hu hu2
  dsimp only at h_c1 h_c0 h_sym h_cos
  have hPF_d1 : deriv PF u₁ = -2 * s u₁ * deriv s u₁ := by
    rw [show PF = fun w ↦ -s w ^ 2 from rfl, deriv.fun_neg, deriv_sq_at hs1]; ring
  have hPF_d2 : iteratedDeriv 2 PF u₁ = -2 * s u₁ * iteratedDeriv 2 s u₁ - 2 * deriv s u₁ ^ 2 := by
    rw [show PF = fun w ↦ -s w ^ 2 from rfl,
      show (fun w ↦ -s w ^ 2) = fun w ↦ (-1 : ℝ) * s w ^ 2 from funext fun w ↦ by ring,
      iteratedDeriv2_const_mul_at (hs2.pow 2), iteratedDeriv2_sq_at hs2]
    ring
  have hK1_d1 : deriv K1 u₁ = k₁ * deriv s u₁ := deriv_const_mul_at hs1
  have hK1_d2 : iteratedDeriv 2 K1 u₁ = k₁ * iteratedDeriv 2 s u₁ :=
    iteratedDeriv2_const_mul_at hs2
  have hG00_d1 : deriv G00 u₁ = -(k₁ / 2) * iteratedDeriv 2 s u₁ := by
    rw [show G00 = fun w ↦ -(k₁ / 2) * deriv s w + k₀ from rfl, deriv_add_const,
      deriv_const_mul_at hs'1, iteratedDeriv_succ, iteratedDeriv_one]
  have hG00_d2 : iteratedDeriv 2 G00 u₁ = -(k₁ / 2) * iteratedDeriv 3 s u₁ := by
    rw [show G00 = fun w ↦ -(k₁ / 2) * deriv s w + k₀ from rfl,
      iteratedDeriv2_add_at (contDiffAt_const.mul hs'2) contDiffAt_const,
      iteratedDeriv2_const_at, add_zero,
      iteratedDeriv2_const_mul_at hs'2, ← iteratedDeriv_succ']
  have hJ_d1 : deriv J u₁ = c1 := by
    rw [show J = fun w ↦ c0 + c1 * w from rfl, deriv_const_add,
      deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
  have hJ_d2 : iteratedDeriv 2 J u₁ = 0 := by
    rw [show J = fun w ↦ c0 + c1 * w from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun w ↦ c0 + c1 * w) = fun _ ↦ c1 from funext fun w ↦ by
        rw [deriv_const_add, deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one],
      deriv_const']
  have hd_linD : ContDiffAt ℝ 2 (fun w ↦ d0 + d1 * w) u₁ :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hlinD_d1 : deriv (fun w ↦ d0 + d1 * w) u₁ = d1 := by
    rw [deriv_const_add, deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one]
  have hlinD_d2 : iteratedDeriv 2 (fun w ↦ d0 + d1 * w) u₁ = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun w ↦ d0 + d1 * w) = fun _ ↦ d1 from funext fun w ↦ by
        rw [deriv_const_add, deriv_const_mul_at contDiffAt_var, deriv_id'', mul_one],
      deriv_const']
  have hL_d1 : deriv L u₁ =
      (d1 * s u₁ ^ 2 - (d0 + d1 * u₁) * (2 * s u₁ * deriv s u₁)) / (s u₁ ^ 2) ^ 2 := by
    rw [show L = fun w ↦ (d0 + d1 * w) / s w ^ 2 from rfl,
      deriv_div_at (hd_linD.of_le (by norm_num)) (hs1.pow 2) (pow_ne_zero 2 hs0),
      hlinD_d1, deriv_sq_at hs1]
  have hL_d2 : iteratedDeriv 2 L u₁ =
      (-(d0 + d1 * u₁) * s u₁ ^ 2 * (2 * s u₁ * iteratedDeriv 2 s u₁ + 2 * deriv s u₁ ^ 2) -
        2 * d1 * s u₁ ^ 2 * (2 * s u₁ * deriv s u₁) +
        2 * (d0 + d1 * u₁) * (2 * s u₁ * deriv s u₁) ^ 2) / (s u₁ ^ 2) ^ 3 := by
    rw [show L = fun w ↦ (d0 + d1 * w) / s w ^ 2 from rfl,
      iteratedDeriv2_div_at hd_linD (hs2.pow 2) (pow_ne_zero 2 hs0),
      hlinD_d2, hlinD_d1, deriv_sq_at hs1, iteratedDeriv2_sq_at hs2]
    ring
  refine ⟨hF'_cd.congr_of_eventuallyEq hF_ev, hg1'_cd.congr_of_eventuallyEq hg1_ev,
    hg0'_cd.congr_of_eventuallyEq hg0_ev, hI'_cd.congr_of_eventuallyEq hI_ev,
    hL'_cd.congr_of_eventuallyEq hL_ev, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [hc1_eq, h_c1, hPF_d1, hK1_d1, hK1_d2, hG00_d1]
    dsimp only [PF, K1, Z, s, u₁]
    simp only [deriv_const', mul_zero, zero_mul, add_zero, sub_zero]
    field_simp [hu2]
    ring
  · rw [hsym_eq, h_sym, hJ_d2]
    simp [PF, Z]
  · have hs0' : Real.sqrt (F₁ (deriv u x)) ≠ 0 := hs0
    rw [hcos_eq, h_cos, hPF_d1, hPF_d2, hL_d1, hL_d2]
    dsimp only [PF, L, Z, s, u₁]
    simp only [deriv_const', mul_zero, zero_mul, add_zero]
    field_simp [hs0']
    ring
  · have hs0' : Real.sqrt (F₁ (deriv u x)) ≠ 0 := hs0
    rw [hc0_eq, h_c0, hF1_sq, hdF1, hddF1, hdddF1, hPF_d1, hJ_d1, hL_d1, hG00_d2]
    dsimp only [PF, K1, J, L, Z, s1, s, u₁]
    simp only [deriv_const', mul_zero, zero_mul, sub_zero]
    field_simp [hs0']
    ring

/-- Characterization of `case31RecursionOp` as an integro-differential recursion operator on an
open jet domain $U$ (`main.tex` lines 617–648). -/
theorem case31_isIntegroRecursionOpOn_iff {F₁ C : ℝ → ℝ} {k₁ k₀ α : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hdom : ∀ p ∈ U, 0 < F₁ p.2.1 ∧ p.2.2 ≠ 0)
    (hF₁ : ∀ p ∈ U, ContDiffAt ℝ 4 F₁ p.2.1) (hC : ∀ p ∈ U, ContDiffAt ℝ 3 C p.2.1) :
    IsIntegroRecursionOpOn (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) U ↔
      ∀ p ∈ U, case31ODECond F₁ k₁ α p.2.1 = 0 := by
  have hcd : ∀ p ∈ U,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ case3RHS F₁ C q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case31RecursionOp F₁ k₁ k₀ α).g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case31RecursionOp F₁ k₁ k₀ α).g0 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case31RecursionOp F₁ k₁ k₀ α).symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case31RecursionOp F₁ k₁ k₀ α).cosymmFactor q.1 q.2.1 q.2.2) p :=
    fun p hp ↦ by
      obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
      obtain ⟨hpos, h2⟩ := hdom p hp
      have hl := case3_core (C := C) (k₁ := k₁) (k₀ := k₀) (c0 := α) (c1 := 0) (d0 := 1)
        (d1 := 0) hu.contDiffAt (hu1 ▸ hpos) (hu2 ▸ h2) (hu1 ▸ hF₁ p hp) (hu1 ▸ hC p hp)
      rw [hu0, hu1, hu2] at hl
      have h1 : (fun q : ℝ × ℝ × ℝ ↦ case31RecursionOp F₁ k₁ k₀ α |>.cosymmFactor q.1 q.2.1 q.2.2) =
          fun q ↦ (1 + 0 * q.2.1) * q.2.2 / F₁ q.2.1 := funext fun q ↦ by simp
      have h2 : (fun q : ℝ × ℝ × ℝ ↦ case31RecursionOp F₁ k₁ k₀ α |>.symmFactor q.1 q.2.1 q.2.2) =
          fun q ↦ α + 0 * q.2.1 := funext fun q ↦ by simp
      refine ⟨hl.1, hl.2.1, hl.2.2.1, h2 ▸ hl.2.2.2.1, h1 ▸ hl.2.2.2.2.1⟩
  have hbridge : ∀ (u : ℝ → ℝ) (x : ℝ), (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
      ContDiffAt ℝ 4 u x →
      diffCommCoeff2 (case3RHS F₁ C)
          ⟨(case31RecursionOp F₁ k₁ k₀ α).g1, (case31RecursionOp F₁ k₁ k₀ α).g0⟩ u x = 0 ∧
        diffCommCoeff1 (case3RHS F₁ C)
          ⟨(case31RecursionOp F₁ k₁ k₀ α).g1, (case31RecursionOp F₁ k₁ k₀ α).g0⟩ u x = 0 ∧
        integroSymmResidual (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x = 0 ∧
        integroCosymmResidual (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x = 0 ∧
        case31ODECond F₁ k₁ α (deriv u x) =
          -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
            integroCommCoeff0 (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x :=
    fun u x hxU hu ↦ by
      obtain ⟨hpos, h2⟩ := hdom _ hxU
      have hl := case3_core (C := C) (k₁ := k₁) (k₀ := k₀) (c0 := α) (c1 := 0) (d0 := 1)
        (d1 := 0) hu hpos h2 (hF₁ _ hxU) (hC _ hxU)
      obtain ⟨_, _, _, _, hdF1, _, _, _⟩ :=
        sqrt_jet_derivs3 ((hF₁ _ hxU).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hpos
      have hrpow : F₁ (deriv u x) ^ (5 / 2 : ℝ) = Real.sqrt (F₁ (deriv u x)) ^ 5 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (F₁ (deriv u x) ^ (1 / 2 : ℝ)) 5,
          ← Real.rpow_mul hpos.le]
        norm_num
      have hc0_eq := hl.2.2.2.2.2.2.2.2.2
      simp only [zero_mul, add_zero, mul_one, mul_zero, sub_zero] at hc0_eq
      rw [case31ODECond_def, hrpow]
      have hgoal : k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
            6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
            3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) +
          16 * α * Real.sqrt (F₁ (deriv u x)) ^ 5 * deriv F₁ (deriv u x) =
          -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
            integroCommCoeff0 (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x := by
        calc k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
              6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
              3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) +
            16 * α * Real.sqrt (F₁ (deriv u x)) ^ 5 * deriv F₁ (deriv u x)
            = k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
                6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
                3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) +
              32 * α * Real.sqrt (F₁ (deriv u x)) ^ 6 *
                deriv (fun w ↦ Real.sqrt (F₁ w)) (deriv u x) := by
              rw [hdF1]; ring
          _ = -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
              integroCommCoeff0 (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x := by
            convert hc0_eq using 2; simp [case31RecursionOp]
      exact ⟨by convert hl.2.2.2.2.2.1 using 2; simp [case31RecursionOp],
        by convert hl.2.2.2.2.2.2.1 using 2; simp [case31RecursionOp],
        by convert hl.2.2.2.2.2.2.2.1 using 2; simp [case31RecursionOp],
        by convert hl.2.2.2.2.2.2.2.2.1 using 2; simp [case31RecursionOp], hgoal⟩
  refine ⟨fun hR p hp ↦ ?_, fun hode ↦ ?_⟩
  · obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
    have hxU : (u 0, deriv u 0, iteratedDeriv 2 u 0) ∈ U := by rwa [hu0, hu1, hu2]
    have hb := hbridge u 0 hxU hu.contDiffAt
    have hloc := isIntegroRecursionOpOn_imp_local_coeffs (case3RHS F₁ C)
      (case31RecursionOp F₁ k₁ k₀ α) U hU (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) hR hu hxU
    have heq := hb.2.2.2.2
    rw [hloc.2.2.1, mul_zero, hu1] at heq
    exact heq
  · refine isIntegroRecursionOpOn_of_components (case3RHS F₁ C)
      (case31RecursionOp F₁ k₁ k₀ α) U (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) fun u hu x hxU ↦ ?_
    obtain ⟨hpos, _⟩ := hdom _ hxU
    have hb := hbridge u x hxU hu.contDiffAt
    have hfac : -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 7 (Real.sqrt_pos.mpr hpos).ne')
    have hcomm0 : integroCommCoeff0 (case3RHS F₁ C) (case31RecursionOp F₁ k₁ k₀ α) u x = 0 := by
      have h0 := hode _ hxU
      rw [hb.2.2.2.2] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    exact ⟨hb.1, hb.2.1, hcomm0, hb.2.2.1, hb.2.2.2.1⟩

/-- Non-degenerate witness for Proposition 2, Case 3.1: $F_1(u_1) = u_1^{4/3}$, $C = \mathrm{id}$,
$k_1 = 9$, $k_0 = 0$, $\alpha = -1$ on $U = \{(u, u_x, u_{xx}) \mid u_x > 0,\ u_{xx} \ne 0\}$
containing $(0, 1, 1)$. -/
theorem case31_witness :
    let F₁ : ℝ → ℝ := fun u₁ ↦ u₁ ^ (4 / 3 : ℝ)
    let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ p.2.2 ≠ 0}
    IsOpen U ∧ (0, 1, 1) ∈ U ∧
      IsIntegroRecursionOpOn (case3RHS F₁ id) (case31RecursionOp F₁ 9 0 (-1)) U := by
  intro F₁ U
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd.fst).inter
      (isOpen_ne.preimage continuous_snd.snd)
  have hmem : (0, 1, 1) ∈ U := ⟨by norm_num, by norm_num⟩
  have hrpow_eqOn : ∀ {p : ℝ} {w : ℝ}, 0 < w →
      deriv (fun z : ℝ ↦ z ^ p) w = p * w ^ (p - 1) := fun hw ↦
    (Real.hasDerivAt_rpow_const (Or.inl hw.ne')).deriv
  refine ⟨hU, hmem, (case31_isIntegroRecursionOpOn_iff hU (fun p hp ↦ ?_)
    (fun p hp ↦ Real.contDiffAt_rpow_const (Or.inl hp.1.ne'))
    (fun p _ ↦ contDiffAt_id)).mpr fun p hp ↦ ?_⟩
  · exact ⟨Real.rpow_pos_of_pos hp.1 _, hp.2⟩
  · have hw : 0 < p.2.1 := hp.1
    have hd1_ev : deriv F₁ =ᶠ[nhds p.2.1] fun z ↦ (4 / 3 : ℝ) * z ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hw] with z hz
      rw [show F₁ = fun w ↦ w ^ (4 / 3 : ℝ) from rfl, hrpow_eqOn hz]
      norm_num
    have hd2_ev : iteratedDeriv 2 F₁ =ᶠ[nhds p.2.1] fun z ↦ (4 / 9 : ℝ) * z ^ (-(2 / 3 : ℝ)) := by
      have hev2 := eventually_eventually_nhds.mpr hd1_ev
      filter_upwards [Ioi_mem_nhds hw, hev2] with z hz hz1
      have hz1' : deriv F₁ =ᶠ[nhds z] fun w ↦ (4 / 3 : ℝ) * w ^ (1 / 3 : ℝ) := hz1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hz1'.deriv_eq,
        deriv_const_mul _ ((Real.hasDerivAt_rpow_const (Or.inl hz.ne')).differentiableAt),
        hrpow_eqOn hz]
      norm_num; ring
    have hd3_val : iteratedDeriv 3 F₁ p.2.1 = -(8 / 27 : ℝ) * p.2.1 ^ (-(5 / 3 : ℝ)) := by
      rw [iteratedDeriv_succ (n := 2), hd2_ev.deriv_eq,
        deriv_const_mul _ ((Real.hasDerivAt_rpow_const (Or.inl hw.ne')).differentiableAt),
        hrpow_eqOn hw]
      norm_num; ring
    have hd1_val : deriv F₁ p.2.1 = (4 / 3 : ℝ) * p.2.1 ^ (1 / 3 : ℝ) := hd1_ev.self_of_nhds
    have hd2_val : iteratedDeriv 2 F₁ p.2.1 = (4 / 9 : ℝ) * p.2.1 ^ (-(2 / 3 : ℝ)) :=
      hd2_ev.self_of_nhds
    set r : ℝ := p.2.1 ^ (1 / 3 : ℝ)
    have hr0 : r ≠ 0 := (Real.rpow_pos_of_pos hw _).ne'
    have h43 : p.2.1 ^ (4 / 3 : ℝ) = r ^ 4 := by
      rw [show r = p.2.1 ^ (1 / 3 : ℝ) from rfl,
        ← Real.rpow_natCast (p.2.1 ^ (1 / 3 : ℝ)) 4, ← Real.rpow_mul hw.le]
      norm_num
    have hm23 : p.2.1 ^ (-(2 / 3 : ℝ)) = r ^ (-2 : ℤ) := by
      rw [← Real.rpow_intCast r (-2), show r = p.2.1 ^ (1 / 3 : ℝ) from rfl,
        ← Real.rpow_mul hw.le]
      norm_num
    have hm53 : p.2.1 ^ (-(5 / 3 : ℝ)) = r ^ (-5 : ℤ) := by
      rw [← Real.rpow_intCast r (-5), show r = p.2.1 ^ (1 / 3 : ℝ) from rfl,
        ← Real.rpow_mul hw.le]
      norm_num
    have h52 : (p.2.1 ^ (4 / 3 : ℝ)) ^ (5 / 2 : ℝ) = r ^ 10 := by
      rw [h43, ← Real.rpow_natCast r 4, ← Real.rpow_mul (Real.rpow_pos_of_pos hw _).le]
      norm_num
      rfl
    rw [case31ODECond_def, hd1_val, hd2_val, hd3_val, h52, h43, hm23, hm53]
    change 9 * (4 * (r ^ 4) ^ 4 * (-(8 / 27) * r ^ (-5 : ℤ)) -
        6 * (r ^ 4) ^ 3 * (4 / 3 * r) * (4 / 9 * r ^ (-2 : ℤ)) +
        3 * (r ^ 4) ^ 2 * (4 / 3 * r) ^ 3) +
      16 * (-1) * r ^ 10 * (4 / 3 * r) = 0
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
    field_simp [hr0]
    ring

/-- Characterization of `case32RecursionOp` as an integro-differential recursion operator on an
open jet domain $U$ (`main.tex` lines 650–671). -/
theorem case32_isIntegroRecursionOpOn_iff {F₁ C : ℝ → ℝ} {k₁ k₀ α : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hdom : ∀ p ∈ U, 0 < F₁ p.2.1 ∧ p.2.2 ≠ 0)
    (hF₁ : ∀ p ∈ U, ContDiffAt ℝ 4 F₁ p.2.1) (hC : ∀ p ∈ U, ContDiffAt ℝ 3 C p.2.1) :
    IsIntegroRecursionOpOn (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) U ↔
      ∀ p ∈ U, case32ODECond F₁ k₁ α p.2.1 = 0 := by
  have hcd : ∀ p ∈ U,
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ case3RHS F₁ C q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).g0 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).symmFactor q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 3
        (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).cosymmFactor q.1 q.2.1 q.2.2) p :=
    fun p hp ↦ by
      obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
      obtain ⟨hpos, h2⟩ := hdom p hp
      have hl := case3_core (C := C) (k₁ := k₁) (k₀ := k₀) (c0 := 0) (c1 := α) (d0 := 0)
        (d1 := 1) hu.contDiffAt (hu1 ▸ hpos) (hu2 ▸ h2) (hu1 ▸ hF₁ p hp) (hu1 ▸ hC p hp)
      rw [hu0, hu1, hu2] at hl
      have h1 : (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).cosymmFactor q.1 q.2.1 q.2.2) =
          fun q ↦ (0 + 1 * q.2.1) * q.2.2 / F₁ q.2.1 := funext fun q ↦ by simp
      have h2 : (fun q : ℝ × ℝ × ℝ ↦ (case32RecursionOp F₁ k₁ k₀ α).symmFactor q.1 q.2.1 q.2.2) =
          fun q ↦ 0 + α * q.2.1 := funext fun q ↦ by simp
      refine ⟨hl.1, hl.2.1, hl.2.2.1, h2 ▸ hl.2.2.2.1, h1 ▸ hl.2.2.2.2.1⟩
  have hbridge : ∀ (u : ℝ → ℝ) (x : ℝ), (u x, deriv u x, iteratedDeriv 2 u x) ∈ U →
      ContDiffAt ℝ 4 u x →
      diffCommCoeff2 (case3RHS F₁ C)
          ⟨(case32RecursionOp F₁ k₁ k₀ α).g1, (case32RecursionOp F₁ k₁ k₀ α).g0⟩ u x = 0 ∧
        diffCommCoeff1 (case3RHS F₁ C)
          ⟨(case32RecursionOp F₁ k₁ k₀ α).g1, (case32RecursionOp F₁ k₁ k₀ α).g0⟩ u x = 0 ∧
        integroSymmResidual (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x = 0 ∧
        integroCosymmResidual (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x = 0 ∧
        case32ODECond F₁ k₁ α (deriv u x) =
          -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
            integroCommCoeff0 (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x :=
    fun u x hxU hu ↦ by
      obtain ⟨hpos, h2⟩ := hdom _ hxU
      have hl := case3_core (C := C) (k₁ := k₁) (k₀ := k₀) (c0 := 0) (c1 := α) (d0 := 0)
        (d1 := 1) hu hpos h2 (hF₁ _ hxU) (hC _ hxU)
      obtain ⟨_, _, hF1_sq, hrpow, hdF1, _, _, _⟩ :=
        sqrt_jet_derivs3 ((hF₁ _ hxU).of_le (by norm_num : (3 : WithTop ℕ∞) ≤ 4)) hpos
      have hc0_eq := hl.2.2.2.2.2.2.2.2.2
      rw [case32ODECond_def, hrpow]
      have hgoal : k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
            6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
            3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) +
          16 * α * Real.sqrt (F₁ (deriv u x)) ^ 5 * deriv u x *
            (deriv u x * deriv F₁ (deriv u x) - 4 * F₁ (deriv u x)) =
          -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
            integroCommCoeff0 (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x := by
        calc k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
              6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
              3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) +
            16 * α * Real.sqrt (F₁ (deriv u x)) ^ 5 * deriv u x *
              (deriv u x * deriv F₁ (deriv u x) - 4 * F₁ (deriv u x))
            = k₁ * (4 * F₁ (deriv u x) ^ 4 * iteratedDeriv 3 F₁ (deriv u x) -
                6 * F₁ (deriv u x) ^ 3 * deriv F₁ (deriv u x) * iteratedDeriv 2 F₁ (deriv u x) +
                3 * F₁ (deriv u x) ^ 2 * deriv F₁ (deriv u x) ^ 3) -
              32 * ((0 + α * deriv u x) * 1 + α * (0 + 1 * deriv u x)) *
                Real.sqrt (F₁ (deriv u x)) ^ 7 +
              32 * (0 + α * deriv u x) * (0 + 1 * deriv u x) *
                Real.sqrt (F₁ (deriv u x)) ^ 6 * deriv (fun w ↦ Real.sqrt (F₁ w)) (deriv u x) := by
              rw [hF1_sq, hdF1, Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
          _ = -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 *
              integroCommCoeff0 (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x := by
            convert hc0_eq using 2; simp [case32RecursionOp]
      exact ⟨by convert hl.2.2.2.2.2.1 using 2; simp [case32RecursionOp],
        by convert hl.2.2.2.2.2.2.1 using 2; simp [case32RecursionOp],
        by convert hl.2.2.2.2.2.2.2.1 using 2; simp [case32RecursionOp],
        by convert hl.2.2.2.2.2.2.2.2.1 using 2; simp [case32RecursionOp], hgoal⟩
  refine ⟨fun hR p hp ↦ ?_, fun hode ↦ ?_⟩
  · obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
    have hxU : (u 0, deriv u 0, iteratedDeriv 2 u 0) ∈ U := by rwa [hu0, hu1, hu2]
    have hb := hbridge u 0 hxU hu.contDiffAt
    have hloc := isIntegroRecursionOpOn_imp_local_coeffs (case3RHS F₁ C)
      (case32RecursionOp F₁ k₁ k₀ α) U hU (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) hR hu hxU
    have heq := hb.2.2.2.2
    rw [hloc.2.2.1, mul_zero, hu1] at heq
    exact heq
  · refine isIntegroRecursionOpOn_of_components (case3RHS F₁ C)
      (case32RecursionOp F₁ k₁ k₀ α) U (fun q hq ↦ (hcd q hq).1)
      (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2.1)
      (fun q hq ↦ (hcd q hq).2.2.2.1) (fun q hq ↦ (hcd q hq).2.2.2.2) fun u hu x hxU ↦ ?_
    obtain ⟨hpos, _⟩ := hdom _ hxU
    have hb := hbridge u x hxU hu.contDiffAt
    have hfac : -16 * Real.sqrt (F₁ (deriv u x)) ^ 7 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 7 (Real.sqrt_pos.mpr hpos).ne')
    have hcomm0 : integroCommCoeff0 (case3RHS F₁ C) (case32RecursionOp F₁ k₁ k₀ α) u x = 0 := by
      have h0 := hode _ hxU
      rw [hb.2.2.2.2] at h0
      exact (mul_eq_zero.mp h0).resolve_left hfac
    exact ⟨hb.1, hb.2.1, hcomm0, hb.2.2.1, hb.2.2.2.1⟩

/-- Non-degenerate witness for Proposition 2, Case 3.2: $F_1(u_1) = u_1^4$, $C = 0$, $k_1 = 1$,
$k_0 = 0$, $\alpha = 1$ on $U = \{(u, u_x, u_{xx}) \mid u_x > 0,\ u_{xx} \ne 0\}$ containing
$(0, 1, 1)$. -/
theorem case32_witness :
    let F₁ : ℝ → ℝ := fun u₁ ↦ u₁ ^ 4
    let C : ℝ → ℝ := fun _ ↦ 0
    let U : Set (ℝ × ℝ × ℝ) := {p | 0 < p.2.1 ∧ p.2.2 ≠ 0}
    IsOpen U ∧ (0, 1, 1) ∈ U ∧
      IsIntegroRecursionOpOn (case3RHS F₁ C) (case32RecursionOp F₁ 1 0 1) U := by
  intro F₁ C U
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd.fst).inter
      (isOpen_ne.preimage continuous_snd.snd)
  have hmem : (0, 1, 1) ∈ U := ⟨by norm_num, by norm_num⟩
  have hF₁_cd : ContDiff ℝ 4 F₁ := contDiff_id.pow 4
  have hd1 : deriv F₁ = fun w ↦ 4 * w ^ 3 := by
    ext w
    have hd := ((hasDerivAt_id w).pow 4).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  have hd2 : iteratedDeriv 2 F₁ = fun w ↦ 12 * w ^ 2 := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1]
    have hd := (((hasDerivAt_id w).pow 3).const_mul 4).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  have hd3 : iteratedDeriv 3 F₁ = fun w ↦ 24 * w := by
    ext w
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hd2]
    have hd := (((hasDerivAt_id w).pow 2).const_mul 12).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  refine ⟨hU, hmem, (case32_isIntegroRecursionOpOn_iff hU (fun p hp ↦ ?_)
    (fun p _ ↦ hF₁_cd.contDiffAt) (fun p _ ↦ contDiffAt_const)).mpr fun p hp ↦ ?_⟩
  · exact ⟨pow_pos hp.1 4, hp.2⟩
  · rw [case32ODECond_def, hd1, hd2, hd3]
    dsimp only [F₁]
    ring

/-! ### Proposition 2, Case 4 -/

/-- Second-order evolution right-hand side in Proposition 2, Case 4 (`\label{Eq-F1-F2}`,
`main.tex` line 677): $u_t = -F_1(u_x)/(u_{xx} + (b_1 + b_2 u_x)\sqrt{F_1(u_x)}) + F_2(u_x)$. -/
noncomputable def case4RHS (F₁ F₂ : ℝ → ℝ) (b₁ b₂ _ u₁ u₂ : ℝ) : ℝ :=
  -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) + F₂ u₁

theorem case4RHS_def (F₁ F₂ : ℝ → ℝ) (b₁ b₂ : ℝ) :
    case4RHS F₁ F₂ b₁ b₂ = fun _ u₁ u₂ ↦
      -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) + F₂ u₁ := by
  rfl

@[simp, grind =]
theorem case4RHS_apply (F₁ F₂ : ℝ → ℝ) (b₁ b₂ u₀ u₁ u₂ : ℝ) :
    case4RHS F₁ F₂ b₁ b₂ u₀ u₁ u₂ =
      -F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) + F₂ u₁ := by
  rfl

/-- First-order differential recursion operator in Proposition 2, Case 4 (`main.tex` lines
682–689). -/
noncomputable def case4RecursionOp (F₁ F₂ : ℝ → ℝ) (b₁ b₂ k₁ k₀ : ℝ) : FirstOrderDiffOp where
  g1 _ u₁ u₂ := k₁ * Real.sqrt (F₁ u₁) / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁))
  g0 _ u₁ u₂ := k₁ * b₂ * F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) -
    k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ +
    k₁ / 2 * (b₁ + b₂ * u₁) * deriv F₂ u₁ - k₁ * b₂ / 2 * F₂ u₁ + k₀

@[simp, grind =]
theorem case4RecursionOp_g1 (F₁ F₂ : ℝ → ℝ) (b₁ b₂ k₁ k₀ : ℝ) :
    (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀).g1 = fun _ u₁ u₂ ↦
      k₁ * Real.sqrt (F₁ u₁) / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) := by
  rfl

@[simp, grind =]
theorem case4RecursionOp_g0 (F₁ F₂ : ℝ → ℝ) (b₁ b₂ k₁ k₀ : ℝ) :
    (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀).g0 = fun _ u₁ u₂ ↦
      k₁ * b₂ * F₁ u₁ / (u₂ + (b₁ + b₂ * u₁) * Real.sqrt (F₁ u₁)) -
        k₁ / (4 * Real.sqrt (F₁ u₁)) * deriv F₁ u₁ +
        k₁ / 2 * (b₁ + b₂ * u₁) * deriv F₂ u₁ - k₁ * b₂ / 2 * F₂ u₁ + k₀ := by
  rfl

/-- Coupled third-order ODE compatibility expression in Proposition 2, Case 4 (`main.tex` lines
702–711). -/
noncomputable def case4ODECond (F₁ F₂ : ℝ → ℝ) (b₁ b₂ u₁ : ℝ) : ℝ :=
  4 * F₁ u₁ ^ 2 * iteratedDeriv 3 F₁ u₁ - 6 * F₁ u₁ * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ +
    3 * deriv F₁ u₁ ^ 3 -
    8 * F₁ u₁ ^ (5 / 2 : ℝ) * ((b₁ + b₂ * u₁) * iteratedDeriv 3 F₂ u₁ +
      3 * b₂ * iteratedDeriv 2 F₂ u₁)

theorem case4ODECond_def (F₁ F₂ : ℝ → ℝ) (b₁ b₂ u₁ : ℝ) :
    case4ODECond F₁ F₂ b₁ b₂ u₁ =
      4 * F₁ u₁ ^ 2 * iteratedDeriv 3 F₁ u₁ - 6 * F₁ u₁ * deriv F₁ u₁ * iteratedDeriv 2 F₁ u₁ +
        3 * deriv F₁ u₁ ^ 3 -
        8 * F₁ u₁ ^ (5 / 2 : ℝ) * ((b₁ + b₂ * u₁) * iteratedDeriv 3 F₂ u₁ +
          3 * b₂ * iteratedDeriv 2 F₂ u₁) := by
  rfl

private theorem case4_local_coeffs {F₁ F₂ : ℝ → ℝ} {b₁ b₂ k₁ k₀ : ℝ} {u : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ 4 u x)
    (hpos : 0 < F₁ (deriv u x))
    (hne : iteratedDeriv 2 u x + (b₁ + b₂ * deriv u x) * Real.sqrt (F₁ (deriv u x)) ≠ 0)
    (hF₁ : ContDiffAt ℝ 3 F₁ (deriv u x)) (hF₂ : ContDiffAt ℝ 3 F₂ (deriv u x)) :
    let F := case4RHS F₁ F₂ b₁ b₂
    let R := case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀
    let p := (u x, deriv u x, iteratedDeriv 2 u x)
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) p ∧
      diffCommCoeff2 F R u x = 0 ∧
      diffCommCoeff1 F R u x = 0 ∧
      diffCommCoeff0 F R u x =
        -(k₁ / (16 * Real.sqrt (F₁ (deriv u x)) ^ 3)) *
          (iteratedDeriv 2 u x ^ 2 /
            (iteratedDeriv 2 u x + (b₁ + b₂ * deriv u x) * Real.sqrt (F₁ (deriv u x))) ^ 2) *
          case4ODECond F₁ F₂ b₁ b₂ (deriv u x) := by
  intro F R p
  set u₁ := deriv u x
  set s : ℝ → ℝ := fun w ↦ Real.sqrt (F₁ w)
  obtain ⟨hs3, hs0, hF1_sq, hrpow, hdF1, hddF1, hdddF1, hev_F1⟩ := sqrt_jet_derivs3 hF₁ hpos
  have hs2 : ContDiffAt ℝ 2 s u₁ := hs3.of_le (by norm_num)
  have hs1 : ContDiffAt ℝ 1 s u₁ := hs3.of_le (by norm_num)
  have hs'2 : ContDiffAt ℝ 2 (deriv s) u₁ := contDiffAt_deriv_of_succ hs3
  have hs'1 : ContDiffAt ℝ 1 (deriv s) u₁ := hs'2.of_le (by norm_num)
  have hF2_2 : ContDiffAt ℝ 2 F₂ u₁ := hF₂.of_le (by norm_num)
  have hF2_1 : ContDiffAt ℝ 1 F₂ u₁ := hF₂.of_le (by norm_num)
  have hF2'2 : ContDiffAt ℝ 2 (deriv F₂) u₁ := contDiffAt_deriv_of_succ hF₂
  have hF2'1 : ContDiffAt ℝ 1 (deriv F₂) u₁ := hF2'2.of_le (by norm_num)
  let Z : ℝ → ℝ := fun _ ↦ 0
  let linB : ℝ → ℝ := fun w ↦ b₁ + b₂ * w
  let PF : ℝ → ℝ := fun w ↦ -s w ^ 2
  let B : ℝ → ℝ := fun w ↦ linB w * s w
  let K1 : ℝ → ℝ := fun w ↦ k₁ * s w
  let P1 : ℝ → ℝ := fun w ↦ k₁ * b₂ * s w ^ 2
  let G00 : ℝ → ℝ := fun w ↦
    -(k₁ / 2) * deriv s w + (k₁ / 2) * linB w * deriv F₂ w - (k₁ * b₂ / 2) * F₂ w + k₀
  let F' : ℝ → ℝ → ℝ → ℝ := ratJet PF B F₂ Z
  let R' : FirstOrderDiffOp := ⟨ratJet K1 B Z Z, ratJet P1 B G00 Z⟩
  have hlinB2 : ContDiffAt ℝ 2 linB u₁ := contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
  have hlinB1 : ContDiffAt ℝ 1 linB u₁ := hlinB2.of_le (by norm_num)
  have hPF2 : ContDiffAt ℝ 2 PF u₁ := (hs2.pow 2).neg
  have hB2 : ContDiffAt ℝ 2 B u₁ := hlinB2.mul hs2
  have hK1_2 : ContDiffAt ℝ 2 K1 u₁ := contDiffAt_const.mul hs2
  have hP1_2 : ContDiffAt ℝ 2 P1 u₁ := contDiffAt_const.mul (hs2.pow 2)
  have hG00_2 : ContDiffAt ℝ 2 G00 u₁ :=
    (((contDiffAt_const.mul hs'2).add ((contDiffAt_const.mul hlinB2).mul hF2'2)).sub
      (contDiffAt_const.mul hF2_2)).add contDiffAt_const
  have hZ2 : ContDiffAt ℝ 2 Z u₁ := contDiffAt_const
  have hF'_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ F' q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hPF2 hB2 hF2_2 hZ2 hne
  have hg1'_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R'.g1 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hK1_2 hB2 hZ2 hZ2 hne
  have hg0'_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ R'.g0 q.1 q.2.1 q.2.2) p :=
    contDiffAt_ratJet hP1_2 hB2 hG00_2 hZ2 hne
  have hev_p : ∀ᶠ q : ℝ × ℝ × ℝ in nhds p,
      0 < F₁ q.2.1 ∧ F₁ q.2.1 = s q.2.1 ^ 2 ∧ deriv F₁ q.2.1 = 2 * s q.2.1 * deriv s q.2.1 :=
    (continuous_snd.fst.continuousAt (x := p)).eventually hev_F1
  have hF_ev : (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ F' q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨_, hqF1, _⟩ ↦ by
      simp only [F, F', case4RHS_apply, ratJet_apply, PF, B, linB, Z, mul_zero, add_zero, s]
      rw [← hqF1]
  have hg1_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g1 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g1 q.1 q.2.1 q.2.2 := Filter.EventuallyEq.of_eq (funext fun q ↦ by
    simp [R, R', ratJet_apply, K1, B, linB, Z, s])
  have hg0_ev : (fun q : ℝ × ℝ × ℝ ↦ R.g0 q.1 q.2.1 q.2.2) =ᶠ[nhds p]
      fun q ↦ R'.g0 q.1 q.2.1 q.2.2 :=
    hev_p.mono fun q ⟨hqpos, hqF1, hqd⟩ ↦ by
      have hqs0 : s q.2.1 ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      simp only [R, R', case4RecursionOp_g0, ratJet_apply, P1, B, G00, linB, Z, mul_zero,
        add_zero, s]
      rw [← hqF1, hqd]
      field_simp [hqs0]
      ring
  obtain ⟨hc2_eq, hc1_eq, hc0_eq⟩ := diff_congr_nhds (hu.of_le (by norm_num)) hF_ev hg1_ev hg0_ev
  obtain ⟨hd1, hd0⟩ := diffComm_ratB hPF2 hB2 hF2_2 hK1_2 hP1_2 hG00_2 hu hne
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
  have hgF2_cd2 : ContDiffAt ℝ 2 (fun w ↦ (k₁ / 2) * linB w * deriv F₂ w) u₁ :=
    (contDiffAt_const.mul hlinB2).mul hF2'2
  have hgF2_d1 : deriv (fun w ↦ (k₁ / 2) * linB w * deriv F₂ w) u₁ =
      (k₁ / 2) * b₂ * deriv F₂ u₁ + (k₁ / 2) * linB u₁ * iteratedDeriv 2 F₂ u₁ := by
    rw [deriv_mul_at (contDiffAt_const.mul hlinB1) hF2'1, deriv_const_mul_at hlinB1, hlinB_d1,
      show deriv (deriv F₂) u₁ = iteratedDeriv 2 F₂ u₁ by
        rw [iteratedDeriv_succ, iteratedDeriv_one]]
  have hgF2_d2 : iteratedDeriv 2 (fun w ↦ (k₁ / 2) * linB w * deriv F₂ w) u₁ =
      k₁ * b₂ * iteratedDeriv 2 F₂ u₁ + (k₁ / 2) * linB u₁ * iteratedDeriv 3 F₂ u₁ := by
    rw [iteratedDeriv2_mul_at (contDiffAt_const.mul hlinB2) hF2'2, deriv_const_mul_at hlinB1,
      iteratedDeriv2_const_mul_at hlinB2, hlinB_d1, hlinB_d2,
      show deriv (deriv F₂) u₁ = iteratedDeriv 2 F₂ u₁ by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show iteratedDeriv 2 (deriv F₂) u₁ = iteratedDeriv 3 F₂ u₁ by rw [← iteratedDeriv_succ']]
    ring
  have hG00_d1 : deriv G00 u₁ =
      -(k₁ / 2) * iteratedDeriv 2 s u₁ + (k₁ / 2) * linB u₁ * iteratedDeriv 2 F₂ u₁ := by
    rw [show G00 = fun w ↦ (-(k₁ / 2) * deriv s w + (k₁ / 2) * linB w * deriv F₂ w -
          (k₁ * b₂ / 2) * F₂ w) + k₀ from rfl,
      deriv_add_const,
      deriv_sub_at ((contDiffAt_const.mul hs'1).add (hgF2_cd2.of_le (by norm_num)))
        (contDiffAt_const.mul hF2_1),
      deriv_add_at (contDiffAt_const.mul hs'1) (hgF2_cd2.of_le (by norm_num)),
      deriv_const_mul_at hs'1, deriv_const_mul_at hF2_1, hgF2_d1,
      show deriv (deriv s) u₁ = iteratedDeriv 2 s u₁ by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    ring
  have hG00_d2 : iteratedDeriv 2 G00 u₁ =
      -(k₁ / 2) * iteratedDeriv 3 s u₁ + (k₁ * b₂ / 2) * iteratedDeriv 2 F₂ u₁ +
        (k₁ / 2) * linB u₁ * iteratedDeriv 3 F₂ u₁ := by
    have hG00_main_cd2 : ContDiffAt ℝ 2 (fun w ↦
        -(k₁ / 2) * deriv s w + (k₁ / 2) * linB w * deriv F₂ w - (k₁ * b₂ / 2) * F₂ w) u₁ :=
      ((contDiffAt_const.mul hs'2).add hgF2_cd2).sub (contDiffAt_const.mul hF2_2)
    have hG00_a_cd2 : ContDiffAt ℝ 2
        (fun w ↦ -(k₁ / 2) * deriv s w + (k₁ / 2) * linB w * deriv F₂ w) u₁ :=
      (contDiffAt_const.mul hs'2).add hgF2_cd2
    rw [show G00 = fun w ↦ (-(k₁ / 2) * deriv s w + (k₁ / 2) * linB w * deriv F₂ w -
          (k₁ * b₂ / 2) * F₂ w) + k₀ from rfl,
      iteratedDeriv2_add_at hG00_main_cd2 contDiffAt_const,
      iteratedDeriv2_const_at, add_zero,
      iteratedDeriv2_sub_at hG00_a_cd2 (contDiffAt_const.mul hF2_2),
      iteratedDeriv2_add_at (contDiffAt_const.mul hs'2) hgF2_cd2,
      iteratedDeriv2_const_mul_at hs'2, iteratedDeriv2_const_mul_at hF2_2, hgF2_d2,
      show iteratedDeriv 2 (deriv s) u₁ = iteratedDeriv 3 s u₁ by rw [← iteratedDeriv_succ']]
    ring
  refine ⟨hF'_cd.congr_of_eventuallyEq hF_ev, hg1'_cd.congr_of_eventuallyEq hg1_ev,
    hg0'_cd.congr_of_eventuallyEq hg0_ev, ?_, ?_, ?_⟩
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
  · rw [hc1_eq, hd1, hPF_d1, hPF_d2, hB_d1, hB_d2, hK1_d1, hK1_d2, hP1_d1, hG00_d1]
    dsimp only [PF, B, K1, P1, linB, s, u₁]
    field_simp [hne]
    ring
  · have hs0' : Real.sqrt (F₁ (deriv u x)) ≠ 0 := hs0
    have hne' :
        iteratedDeriv 2 u x + (b₁ + b₂ * deriv u x) * Real.sqrt (F₁ (deriv u x)) ≠ 0 := hne
    have hP_P1_1 : PF u₁ * deriv P1 u₁ - P1 u₁ * deriv PF u₁ = 0 := by
      rw [hPF_d1, hP1_d1]; dsimp only [PF, P1]; ring
    have hP_P1_2 : P1 u₁ * iteratedDeriv 2 PF u₁ - PF u₁ * iteratedDeriv 2 P1 u₁ = 0 := by
      rw [hPF_d2, hP1_d2]; dsimp only [PF, P1]; ring
    have hnum : -PF u₁ * iteratedDeriv 2 G00 u₁ + P1 u₁ * iteratedDeriv 2 F₂ u₁ =
        (k₁ / 2) * s u₁ ^ 2 * (-iteratedDeriv 3 s u₁ + (b₁ + b₂ * u₁) * iteratedDeriv 3 F₂ u₁ +
          3 * b₂ * iteratedDeriv 2 F₂ u₁) := by
      rw [hG00_d2]; dsimp only [PF, P1, linB]; ring
    have hode_s : case4ODECond F₁ F₂ b₁ b₂ u₁ = 8 * s u₁ ^ 5 *
        (iteratedDeriv 3 s u₁ - (b₁ + b₂ * u₁) * iteratedDeriv 3 F₂ u₁ -
          3 * b₂ * iteratedDeriv 2 F₂ u₁) := by
      rw [case4ODECond_def, hrpow, hF1_sq, hdF1, hddF1, hdddF1]
      dsimp only [s, u₁]
      ring
    have hD_eq :
        iteratedDeriv 2 u x + B u₁ = iteratedDeriv 2 u x + (b₁ + b₂ * u₁) * s u₁ := rfl
    rw [hc0_eq, hd0, hP_P1_1, hP_P1_2, hnum, hode_s, hD_eq]
    dsimp only [u₁, s]
    generalize iteratedDeriv 2 u x + (b₁ + b₂ * deriv u x) * Real.sqrt (F₁ (deriv u x)) = D
      at hne' ⊢
    generalize Real.sqrt (F₁ (deriv u x)) = s0 at hs0' ⊢
    field_simp [hs0', hne']
    ring

/-- Characterization of `case4RecursionOp` as a first-order differential recursion operator on an
open jet domain $U$ (`main.tex` lines 673–713). -/
theorem case4_isDiffRecursionOpOn_iff {F₁ F₂ : ℝ → ℝ} {b₁ b₂ k₁ k₀ : ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hk₁ : k₁ ≠ 0)
    (hdom : ∀ p ∈ U, 0 < F₁ p.2.1 ∧ p.2.2 + (b₁ + b₂ * p.2.1) * Real.sqrt (F₁ p.2.1) ≠ 0)
    (hF₁ : ∀ p ∈ U, ContDiffAt ℝ 3 F₁ p.2.1) (hF₂ : ∀ p ∈ U, ContDiffAt ℝ 3 F₂ p.2.1) :
    IsDiffRecursionOpOn (case4RHS F₁ F₂ b₁ b₂) (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀) U ↔
      ∀ p ∈ U, case4ODECond F₁ F₂ b₁ b₂ p.2.1 = 0 := by
  have hcd : ∀ p ∈ U,
      ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ case4RHS F₁ F₂ b₁ b₂ q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 2
        (fun q : ℝ × ℝ × ℝ ↦ (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀).g1 q.1 q.2.1 q.2.2) p ∧
      ContDiffAt ℝ 2
        (fun q : ℝ × ℝ × ℝ ↦ (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀).g0 q.1 q.2.1 q.2.2) p :=
    fun p hp ↦ by
      obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p.1 p.2.1 p.2.2 0 0
      obtain ⟨hpos, hne⟩ := hdom p hp
      have hl := case4_local_coeffs (b₁ := b₁) (b₂ := b₂) (k₁ := k₁) (k₀ := k₀) hu.contDiffAt
        (hu1 ▸ hpos) (hu1 ▸ hu2 ▸ hne) (hu1 ▸ hF₁ p hp) (hu1 ▸ hF₂ p hp)
      rw [hu0, hu1, hu2] at hl
      exact ⟨hl.1, hl.2.1, hl.2.2.1⟩
  rw [isDiffRecursionOpOn_iff_coeffs (case4RHS F₁ F₂ b₁ b₂) (case4RecursionOp F₁ F₂ b₁ b₂ k₁ k₀)
    U (fun q hq ↦ (hcd q hq).1) (fun q hq ↦ (hcd q hq).2.1) (fun q hq ↦ (hcd q hq).2.2)]
  refine ⟨fun hcoeffs p hp ↦ ?_, fun hode u hu x hxU ↦ ?_⟩
  · have hγ : Continuous (fun z : ℝ ↦ (p.1, p.2.1, z)) := by fun_prop
    obtain ⟨δ, hδ0, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ) p.2.2 hp
    let u₂' : ℝ := if p.2.2 = 0 then δ / 2 else p.2.2
    have hu2_ne : u₂' ≠ 0 := by
      by_cases h0 : p.2.2 = 0 <;> simp [u₂', h0, hδ0.ne']
    have hu2_mem : u₂' ∈ Metric.ball p.2.2 δ := by
      by_cases h0 : p.2.2 = 0
      · simp [u₂', h0, Metric.mem_ball, abs_of_pos hδ0]; linarith
      · simp [u₂', h0, hδ0]
    let p' : ℝ × ℝ × ℝ := (p.1, p.2.1, u₂')
    have hp'U : p' ∈ U := hball hu2_mem
    obtain ⟨hpos, hne⟩ := hdom p' hp'U
    obtain ⟨u, hu, hu0, hu1, hu2, _, _⟩ := exists_jet_profile 0 p'.1 p'.2.1 p'.2.2 0 0
    have hxU : (u 0, deriv u 0, iteratedDeriv 2 u 0) ∈ U := by rwa [hu0, hu1, hu2]
    have hl := case4_local_coeffs (b₁ := b₁) (b₂ := b₂) (k₁ := k₁) (k₀ := k₀) hu.contDiffAt
      (hu1 ▸ hpos) (hu1 ▸ hu2 ▸ hne) (hu1 ▸ hF₁ p' hp'U) (hu1 ▸ hF₂ p' hp'U)
    have hc0 := (hcoeffs u hu 0 hxU).2.2
    have hfac : -(k₁ / (16 * Real.sqrt (F₁ (deriv u 0)) ^ 3)) *
        (iteratedDeriv 2 u 0 ^ 2 /
          (iteratedDeriv 2 u 0 + (b₁ + b₂ * deriv u 0) * Real.sqrt (F₁ (deriv u 0))) ^ 2) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hk₁
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 (Real.sqrt_pos.mpr (hu1 ▸ hpos)).ne'))))
        (div_ne_zero (pow_ne_zero 2 (by rwa [hu2])) (pow_ne_zero 2 (by rwa [hu1, hu2])))
    have h0 := hl.2.2.2.2.2
    rw [hc0, hu1] at h0
    rw [hu1] at hfac
    exact (mul_eq_zero.mp h0.symm).resolve_left hfac
  · obtain ⟨hpos, hne⟩ := hdom _ hxU
    have hl := case4_local_coeffs (b₁ := b₁) (b₂ := b₂) (k₁ := k₁) (k₀ := k₀) hu.contDiffAt
      hpos hne (hF₁ _ hxU) (hF₂ _ hxU)
    have h0 : case4ODECond F₁ F₂ b₁ b₂ (deriv u x) = 0 := hode _ hxU
    exact ⟨hl.2.2.2.1, hl.2.2.2.2.1, by rw [hl.2.2.2.2.2, h0, mul_zero]⟩

/-- Non-degenerate witness for Proposition 2, Case 4: $F_1(u_1) = u_1^6$,
$F_2(u_1) = u_1^3/(1 + u_1)$, $b_1 = b_2 = k_1 = 1$, $k_0 = 0$ on
$U = \{(u, u_x, u_{xx}) \mid u_x > 0,\ u_{xx} + (1 + u_x)\sqrt{u_x^6} \ne 0\}$ containing
$(0, 1, 1)$. -/
theorem case4_witness :
    let F₁ : ℝ → ℝ := fun u₁ ↦ u₁ ^ 6
    let F₂ : ℝ → ℝ := fun u₁ ↦ u₁ ^ 3 / (1 + u₁)
    let U : Set (ℝ × ℝ × ℝ) :=
      {p | 0 < p.2.1 ∧ p.2.2 + (1 + p.2.1) * Real.sqrt (p.2.1 ^ 6) ≠ 0}
    IsOpen U ∧ (0, 1, 1) ∈ U ∧
      IsDiffRecursionOpOn (case4RHS F₁ F₂ 1 1) (case4RecursionOp F₁ F₂ 1 1 1 0) U := by
  intro F₁ F₂ U
  have hcont : Continuous
      (fun p : ℝ × ℝ × ℝ ↦ p.2.2 + (1 + p.2.1) * Real.sqrt (p.2.1 ^ 6)) :=
    continuous_snd.snd.add ((continuous_const.add continuous_snd.fst).mul
      ((continuous_snd.fst.pow 6).sqrt))
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_snd.fst).inter (isOpen_ne.preimage hcont)
  have hmem : (0, 1, 1) ∈ U := ⟨by norm_num, by positivity⟩
  have hF₁_cd : ContDiff ℝ 3 F₁ := contDiff_id.pow 6
  have hd1_F1 : deriv F₁ = fun w ↦ 6 * w ^ 5 := by
    ext w
    have hd := ((hasDerivAt_id w).pow 6).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  have hd2_F1 : iteratedDeriv 2 F₁ = fun w ↦ 30 * w ^ 4 := by
    ext w
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_F1]
    have hd := (((hasDerivAt_id w).pow 5).const_mul 6).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  have hd3_F1 : iteratedDeriv 3 F₁ = fun w ↦ 120 * w ^ 3 := by
    ext w
    rw [iteratedDeriv_succ (n := 2), hd2_F1]
    have hd := (((hasDerivAt_id w).pow 4).const_mul 30).deriv
    refine hd.trans ?_
    dsimp only [id_eq]
    ring
  refine ⟨hU, hmem, (case4_isDiffRecursionOpOn_iff hU (by norm_num) (fun p hp ↦ ?_)
    (fun p _ ↦ hF₁_cd.contDiffAt) fun p hp ↦ ?_).mpr fun p hp ↦ ?_⟩
  · exact ⟨pow_pos hp.1 6, by simpa [F₁] using hp.2⟩
  · exact (contDiffAt_id.pow 3).div (contDiffAt_const.add contDiffAt_id) (by linarith [hp.1])
  · set w := p.2.1
    have hw : 0 < w := hp.1
    have hw1 : 1 + w ≠ 0 := by linarith
    let g : ℝ → ℝ := fun z ↦ z ^ 2 - z + 1 - (1 + z)⁻¹
    let g1 : ℝ → ℝ := fun z ↦ 2 * z - 1 + (1 + z) ^ (-2 : ℤ)
    let g2 : ℝ → ℝ := fun z ↦ 2 - 2 * (1 + z) ^ (-3 : ℤ)
    have hF2_ev : F₂ =ᶠ[nhds w] g := by
      filter_upwards [Ioi_mem_nhds hw] with z hz
      have hz1 : 1 + z ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
      dsimp only [F₂, g]
      field_simp [hz1]
      ring
    have hg_d1 : ∀ z, 0 < z → deriv g z = g1 z := fun z hz ↦ by
      have hz1 : 1 + z ≠ 0 := by linarith
      have hd_inv : HasDerivAt (fun t ↦ (1 + t)⁻¹) (-(1 + z) ^ (-2 : ℤ)) z :=
        (((hasDerivAt_id z).const_add 1).inv hz1).congr_deriv
          (by dsimp only [id_eq]; rw [zpow_neg, zpow_ofNat]; ring)
      have hd := ((((hasDerivAt_id z).pow 2).sub (hasDerivAt_id z)).add_const 1).sub hd_inv
      refine hd.deriv.trans ?_
      dsimp only [g1, id_eq]
      ring
    have hg1_d1 : ∀ z, 0 < z → deriv g1 z = g2 z := fun z hz ↦ by
      have hz1 : 1 + z ≠ 0 := by linarith
      have hd_zpow : HasDerivAt (fun t ↦ (1 + t) ^ (-2 : ℤ)) (-2 * (1 + z) ^ (-3 : ℤ)) z :=
        ((hasDerivAt_zpow (-2) (1 + z) (Or.inl hz1)).comp z
          ((hasDerivAt_id z).const_add 1)).congr_deriv (by norm_num)
      have hd := (((hasDerivAt_id z).const_mul 2).sub_const 1).add hd_zpow
      refine hd.deriv.trans ?_
      dsimp only [g2, id_eq]
      ring
    have hg2_d1 : deriv g2 w = 6 * (1 + w) ^ (-4 : ℤ) := by
      have hd_zpow : HasDerivAt (fun t ↦ (1 + t) ^ (-3 : ℤ)) (-3 * (1 + w) ^ (-4 : ℤ)) w :=
        ((hasDerivAt_zpow (-3) (1 + w) (Or.inl hw1)).comp w
          ((hasDerivAt_id w).const_add 1)).congr_deriv (by norm_num)
      have hd := (hasDerivAt_const w 2).sub (hd_zpow.const_mul 2)
      refine hd.deriv.trans ?_
      ring
    have hg_d1_ev : deriv g =ᶠ[nhds w] g1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hw) fun z hz ↦ hg_d1 z hz
    have hg_d2_ev : iteratedDeriv 2 g =ᶠ[nhds w] g2 := by
      filter_upwards [Ioi_mem_nhds hw, eventually_eventually_nhds.mpr hg_d1_ev] with z hz hz1
      have hz1' : deriv g =ᶠ[nhds z] g1 := hz1
      rw [iteratedDeriv_succ, iteratedDeriv_one, hz1'.deriv_eq, hg1_d1 z hz]
    have hF2_d2 : iteratedDeriv 2 F₂ w = g2 w := by
      rw [hF2_ev.iteratedDeriv_eq 2, hg_d2_ev.self_of_nhds]
    have hF2_d3 : iteratedDeriv 3 F₂ w = 6 * (1 + w) ^ (-4 : ℤ) := by
      rw [hF2_ev.iteratedDeriv_eq 3, iteratedDeriv_succ (n := 2), hg_d2_ev.deriv_eq, hg2_d1]
    have h52 : F₁ w ^ (5 / 2 : ℝ) = w ^ 15 := by
      rw [show F₁ w = w ^ 6 from rfl, ← Real.rpow_natCast w 6, ← Real.rpow_mul hw.le]
      norm_num
    rw [case4ODECond_def, hd1_F1, hd2_F1, hd3_F1, h52, hF2_d2, hF2_d3]
    dsimp only [F₁, g2]
    rw [zpow_neg, zpow_neg]
    norm_cast
    field_simp [hw1]
    ring

end Papers.arxiv_2406_07425
