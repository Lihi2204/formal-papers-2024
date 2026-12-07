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

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Section 4 Counterexample and Non-Linkable Equations

This module formalizes the first part of Section 4 of `arXiv:2406.07425v2` under standard Lean
axioms:

- the zero-order potentialisation $v_x = 2^{-1/3} / u_{xx}$ linking $u_t = u_{xx}^6 / u_{xxx}^2$
  to $v_t = v_{xxx} / v_{xx}^3 + 3 / (v_x v_{xx})$ (eq. (4.1));
- a formal non-existence proof showing that no locally-$C^3$ second-order evolution equation
  $v_t = F(v, v_x, v_{xx})$ with $\partial_{v_{xx}} F \ne 0$ admits (4.1) as a third-order
  Lie-Bäcklund symmetry generator, witnessed on $F(v, v_x, v_{xx}) = -v_x^2 / v_{xx}$;
- the non-linkable third-order fully-nonlinear evolution equation
  $u_t = 4 u_x^5 / (2 b u_x^2 - 2 u_x u_{xxx} + 3 u_{xx}^2)^2$.

## Main declarations

- `Papers.arxiv_2406_07425.sec4OriginalEq12RHS`
- `Papers.arxiv_2406_07425.sec4CounterExRHS`
- `Papers.arxiv_2406_07425.sec4_counterEx_potentialisation_link`
- `Papers.arxiv_2406_07425.sec4_no_second_order_equation_for_counterEx`
- `Papers.arxiv_2406_07425.sec4_no_nondegenerate_second_order_equation_for_counterEx`
- `Papers.arxiv_2406_07425.sec4_no_second_order_equation_rational_witness`
- `Papers.arxiv_2406_07425.sec4NonLinkableThirdOrderRHS`

## Source correspondence

- `main.tex` (`arXiv:2406.07425v2`), Section 4 (lines 1043–1073):
  - Eq. (4.1) (`\label{counter-ex}`, lines 1057–1068): `sec4OriginalEq12RHS`,
    `sec4CounterExRHS`, `sec4_counterEx_potentialisation_link`,
    `sec4_no_second_order_equation_for_counterEx`,
    `sec4_no_nondegenerate_second_order_equation_for_counterEx`,
    `sec4_no_second_order_equation_rational_witness`
  - Non-linkable equation (lines 1069–1073): `sec4NonLinkableThirdOrderRHS`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_07425

open Set Filter Topology

/-! ### Private calculus, partial-derivative, and jet helpers -/

private theorem hasDerivAt_iteratedDeriv' {f : ℝ → ℝ} (k : ℕ) {n : ℕ∞}
    (hf : ContDiff ℝ n f) (hk : (k : ℕ∞) < n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr hk) x).hasDerivAt

private theorem hasDerivAt_sq'' {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ f s ^ 2) (2 * f x * f') x := by
  convert hf.pow 2 using 1
  simp only [Nat.cast_ofNat]
  ring

private theorem iteratedDeriv_two_eq_of_eventually' {f f' : ℝ → ℝ} {f'' x : ℝ}
    (h1 : ∀ᶠ s in 𝓝 x, HasDerivAt f (f' s) s) (h2 : HasDerivAt f' f'' x) :
    iteratedDeriv 2 f x = f'' := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : deriv f =ᶠ[𝓝 x] f' := h1.mono fun s hs ↦ hs.deriv
  rw [heq.deriv_eq]
  exact h2.deriv

private theorem iteratedDeriv_three_eq_of_eventually {f f' f'' : ℝ → ℝ} {f''' x : ℝ}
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

private theorem const_on_abs_lt_of_hasDerivAt_zero {f : ℝ → ℝ} {v r : ℝ} (hr : 0 < r)
    (hf : ∀ w : ℝ, |w - v| < r → HasDerivAt f 0 w) :
    ∀ w : ℝ, |w - v| < r → f w = f v := by
  have hmem : ∀ w ∈ Set.Ioo (v - r) (v + r), |w - v| < r := fun w hw ↦
    abs_sub_lt_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun w hw ↦ (hf w (hmem w hw)).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hf w (hmem w hw)).deriv)
  intro w hw
  have hvw : v ∈ Set.Ioo (v - r) (v + r) := ⟨by linarith, by linarith⟩
  have hww : w ∈ Set.Ioo (v - r) (v + r) := by
    obtain ⟨h1, h2⟩ := abs_sub_lt_iff.mp hw
    exact ⟨by linarith, by linarith⟩
  rw [hc w hww, hc v hvw]

private theorem cubic_coeff2_eq_zero {A₀ A₁ A₂ A₃ v h : ℝ} (hh : h ≠ 0)
    (h0 : A₀ + A₁ * v + A₂ * v ^ 2 + A₃ * v ^ 3 = 0)
    (h1 : A₀ + A₁ * (v + h) + A₂ * (v + h) ^ 2 + A₃ * (v + h) ^ 3 = 0)
    (h2 : A₀ + A₁ * (v + 2 * h) + A₂ * (v + 2 * h) ^ 2 + A₃ * (v + 2 * h) ^ 3 = 0)
    (h3 : A₀ + A₁ * (v + 3 * h) + A₂ * (v + 3 * h) ^ 2 + A₃ * (v + 3 * h) ^ 3 = 0) :
    A₂ = 0 := by
  have hd3 : 6 * A₃ * h ^ 3 = 0 := by
    calc 6 * A₃ * h ^ 3
        = (A₀ + A₁ * (v + 3 * h) + A₂ * (v + 3 * h) ^ 2 + A₃ * (v + 3 * h) ^ 3) -
            3 * (A₀ + A₁ * (v + 2 * h) + A₂ * (v + 2 * h) ^ 2 + A₃ * (v + 2 * h) ^ 3) +
            3 * (A₀ + A₁ * (v + h) + A₂ * (v + h) ^ 2 + A₃ * (v + h) ^ 3) -
            (A₀ + A₁ * v + A₂ * v ^ 2 + A₃ * v ^ 3) := by ring
      _ = 0 := by rw [h3, h2, h1, h0]; ring
  have hA3 : A₃ = 0 := (mul_eq_zero.mp hd3).resolve_right (pow_ne_zero 3 hh) |>
    fun h6 ↦ by linarith
  have hd2 : 2 * A₂ * h ^ 2 = 0 := by
    calc 2 * A₂ * h ^ 2
        = (A₀ + A₁ * (v + 2 * h) + A₂ * (v + 2 * h) ^ 2 + A₃ * (v + 2 * h) ^ 3) -
            2 * (A₀ + A₁ * (v + h) + A₂ * (v + h) ^ 2 + A₃ * (v + h) ^ 3) +
            (A₀ + A₁ * v + A₂ * v ^ 2 + A₃ * v ^ 3) := by rw [hA3]; ring
      _ = 0 := by rw [h2, h1, h0]; ring
  exact (mul_eq_zero.mp hd2).resolve_right (pow_ne_zero 2 hh) |> fun h2A ↦ by linarith

private theorem fderiv_apply_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {p : E} (hg : ContDiffAt ℝ 2 g p) (v w : E) :
    fderiv ℝ (fun q ↦ fderiv ℝ g q v) p w = fderiv ℝ (fun q ↦ fderiv ℝ g q w) p v := by
  have hs := hg.isSymmSndFDerivAt (by simp)
  have hf : ∀ u : E, fderiv ℝ (fun q ↦ fderiv ℝ g q u) p =
      (ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ g) p) := fun u ↦ by
    have h1 := ((hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
    exact (((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt).comp p h1).fderiv
  rw [hf v, hf w]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  exact hs w v

private theorem partial2U_eq_fderiv {G : ℝ → ℝ → ℝ} {m : ℕ} {a b : ℝ}
    (hG : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b)) :
    partial2U G a b = fderiv ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b) (1, 0) := by
  rw [partial2U_apply]
  exact ((hG.differentiableAt (by norm_cast)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv

private theorem partial2Ux_eq_fderiv {G : ℝ → ℝ → ℝ} {m : ℕ} {a b : ℝ}
    (hG : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b)) :
    partial2Ux G a b = fderiv ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b) (0, 1) := by
  rw [partial2Ux_apply]
  exact ((hG.differentiableAt (by norm_cast)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).deriv

private theorem contDiffAt_partial2U {G : ℝ → ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ}
    (hG : ContDiffAt ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ ↦ G q.1 q.2) p) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ partial2U G q.1 q.2) p := by
  have hev : (fun q : ℝ × ℝ ↦ partial2U G q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ G r.1 r.2) q (1, 0) := by
    filter_upwards [hG.eventually (by simp)] with q hq
    exact partial2U_eq_fderiv hq
  exact ((hG.fderiv_right (m := m) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private theorem contDiffAt_partial2Ux {G : ℝ → ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ}
    (hG : ContDiffAt ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ ↦ G q.1 q.2) p) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ ↦ partial2Ux G q.1 q.2) p := by
  have hev : (fun q : ℝ × ℝ ↦ partial2Ux G q.1 q.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ ↦ G r.1 r.2) q (0, 1) := by
    filter_upwards [hG.eventually (by simp)] with q hq
    exact partial2Ux_eq_fderiv hq
  exact ((hG.fderiv_right (m := m) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private theorem partial2U_partial2Ux_comm {G : ℝ → ℝ → ℝ} {m : ℕ} {a b : ℝ}
    (hG : ContDiffAt ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b)) :
    partial2U (partial2Ux G) a b = partial2Ux (partial2U G) a b := by
  have hG2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ G p.1 p.2) (a, b) :=
    hG.of_le (by norm_cast; omega)
  have h1 : (fun p : ℝ × ℝ ↦ partial2Ux G p.1 p.2) =ᶠ[𝓝 (a, b)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) p (0, 1) := by
    filter_upwards [hG2.eventually (by simp)] with q hq
    exact partial2Ux_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have h2 : (fun p : ℝ × ℝ ↦ partial2U G p.1 p.2) =ᶠ[𝓝 (a, b)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) p (1, 0) := by
    filter_upwards [hG2.eventually (by simp)] with q hq
    exact partial2U_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have hd1 := ((hG2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ))))).differentiableAt one_ne_zero
  have hd2 := ((hG2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ))))).differentiableAt one_ne_zero
  have h1_line : (fun w ↦ partial2Ux G w b) =ᶠ[𝓝 a]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (w, b) (0, 1) :=
    ((continuousAt_id.prodMk continuousAt_const).eventually h1)
  have h2_line : (fun w ↦ partial2U G a w) =ᶠ[𝓝 b]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ G q.1 q.2) (a, w) (1, 0) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually h2)
  have hlhs : partial2U (partial2Ux G) a b =
      fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (fun p ↦ G p.1 p.2) q (0, 1)) (a, b) (1, 0) := by
    have h := (hd1.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv
    rw [partial2U_apply, h1_line.deriv_eq]
    exact h
  have hrhs : partial2Ux (partial2U G) a b =
      fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (fun p ↦ G p.1 p.2) q (1, 0)) (a, b) (0, 1) := by
    have h := (hd2.hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).deriv
    rw [partial2Ux_apply, h2_line.deriv_eq]
    exact h
  rw [hlhs, hrhs]
  exact fderiv_apply_comm hG2 (0, 1) (1, 0)

private theorem partialU_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {a b c : ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c)) :
    partialU F a b c = fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c) (1, 0, 0) := by
  rw [partialU_apply]
  exact ((hF.differentiableAt (by norm_cast)).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c)))).deriv

private theorem partialUx_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {a b c : ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c)) :
    partialUx F a b c = fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c) (0, 1, 0) := by
  rw [partialUx_apply]
  exact ((hF.differentiableAt (by norm_cast)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c)))).deriv

private theorem partialUxx_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {a b c : ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c)) :
    partialUxx F a b c =
      fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c) (0, 0, 1) := by
  rw [partialUxx_apply]
  exact ((hF.differentiableAt (by norm_cast)).hasFDerivAt.comp_hasDerivAt c
    ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))).deriv

private theorem contDiffAt_partialU {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ × ℝ ↦ partialU F q.1 q.2.1 q.2.2) p := by
  have hev : (fun q : ℝ × ℝ × ℝ ↦ partialU F q.1 q.2.1 q.2.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) q (1, 0, 0) := by
    filter_upwards [hF.eventually (by simp)] with q hq
    exact partialU_eq_fderiv hq
  exact ((hF.fderiv_right (m := m) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private theorem contDiffAt_partialUx {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ × ℝ ↦ partialUx F q.1 q.2.1 q.2.2) p := by
  have hev : (fun q : ℝ × ℝ × ℝ ↦ partialUx F q.1 q.2.1 q.2.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) q (0, 1, 0) := by
    filter_upwards [hF.eventually (by simp)] with q hq
    exact partialUx_eq_fderiv hq
  exact ((hF.fderiv_right (m := m) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private theorem contDiffAt_partialUxx {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ (m + 1 : ℕ) (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p) :
    ContDiffAt ℝ m (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) p := by
  have hev : (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ (fun r : ℝ × ℝ × ℝ ↦ F r.1 r.2.1 r.2.2) q (0, 0, 1) := by
    filter_upwards [hF.eventually (by simp)] with q hq
    exact partialUxx_eq_fderiv hq
  exact ((hF.fderiv_right (m := m) (by norm_cast)).clm_apply
    contDiffAt_const).congr_of_eventuallyEq hev

private theorem partialU_partialUxx_comm {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {a b c : ℝ}
    (hF : ContDiffAt ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c)) :
    partialU (partialUxx F) a b c = partialUxx (partialU F) a b c := by
  have hF2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c) :=
    hF.of_le (by norm_cast; omega)
  have h1 : (fun p : ℝ × ℝ × ℝ ↦ partialUxx F p.1 p.2.1 p.2.2) =ᶠ[𝓝 (a, b, c)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 0, 1) := by
    filter_upwards [hF2.eventually (by simp)] with q hq
    exact partialUxx_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have h2 : (fun p : ℝ × ℝ × ℝ ↦ partialU F p.1 p.2.1 p.2.2) =ᶠ[𝓝 (a, b, c)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (1, 0, 0) := by
    filter_upwards [hF2.eventually (by simp)] with q hq
    exact partialU_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have hd1 := ((hF2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).differentiableAt one_ne_zero
  have hd2 := ((hF2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))).differentiableAt one_ne_zero
  have h1_line : (fun w ↦ partialUxx F w b c) =ᶠ[𝓝 a]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (w, b, c) (0, 0, 1) :=
    ((continuousAt_id.prodMk (continuousAt_const.prodMk continuousAt_const)).eventually h1)
  have h2_line : (fun w ↦ partialU F a b w) =ᶠ[𝓝 c]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (a, b, w) (1, 0, 0) :=
    ((continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually h2)
  have hlhs : partialU (partialUxx F) a b c =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun p ↦ F p.1 p.2.1 p.2.2) q (0, 0, 1))
        (a, b, c) (1, 0, 0) := by
    have h := (hd1.hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id a).prodMk ((hasDerivAt_const a b).prodMk (hasDerivAt_const a c)))).deriv
    rw [partialU_apply, h1_line.deriv_eq]
    exact h
  have hrhs : partialUxx (partialU F) a b c =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun p ↦ F p.1 p.2.1 p.2.2) q (1, 0, 0))
        (a, b, c) (0, 0, 1) := by
    have h := (hd2.hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))).deriv
    rw [partialUxx_apply, h2_line.deriv_eq]
    exact h
  rw [hlhs, hrhs]
  exact fderiv_apply_comm hF2 (0, 0, 1) (1, 0, 0)

private theorem partialUx_partialUxx_comm {F : ℝ → ℝ → ℝ → ℝ} {m : ℕ} {a b c : ℝ}
    (hF : ContDiffAt ℝ (m + 2 : ℕ) (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c)) :
    partialUx (partialUxx F) a b c = partialUxx (partialUx F) a b c := by
  have hF2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (a, b, c) :=
    hF.of_le (by norm_cast; omega)
  have h1 : (fun p : ℝ × ℝ × ℝ ↦ partialUxx F p.1 p.2.1 p.2.2) =ᶠ[𝓝 (a, b, c)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 0, 1) := by
    filter_upwards [hF2.eventually (by simp)] with q hq
    exact partialUxx_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have h2 : (fun p : ℝ × ℝ × ℝ ↦ partialUx F p.1 p.2.1 p.2.2) =ᶠ[𝓝 (a, b, c)]
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) p (0, 1, 0) := by
    filter_upwards [hF2.eventually (by simp)] with q hq
    exact partialUx_eq_fderiv (m := 0) (hq.of_le (by norm_num))
  have hd1 := ((hF2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (0 : ℝ), (1 : ℝ))))).differentiableAt one_ne_zero
  have hd2 := ((hF2.fderiv_right (m := 1) le_rfl).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), (1 : ℝ), (0 : ℝ))))).differentiableAt one_ne_zero
  have h1_line : (fun w ↦ partialUxx F a w c) =ᶠ[𝓝 b]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (a, w, c) (0, 0, 1) :=
    ((continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually h1)
  have h2_line : (fun w ↦ partialUx F a b w) =ᶠ[𝓝 c]
      fun w ↦ fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (a, b, w) (0, 1, 0) :=
    ((continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)).eventually h2)
  have hlhs : partialUx (partialUxx F) a b c =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun p ↦ F p.1 p.2.1 p.2.2) q (0, 0, 1))
        (a, b, c) (0, 1, 0) := by
    have h := (hd1.hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b a).prodMk ((hasDerivAt_id b).prodMk (hasDerivAt_const b c)))).deriv
    rw [partialUx_apply, h1_line.deriv_eq]
    exact h
  have hrhs : partialUxx (partialUx F) a b c =
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun p ↦ F p.1 p.2.1 p.2.2) q (0, 1, 0))
        (a, b, c) (0, 0, 1) := by
    have h := (hd2.hasFDerivAt.comp_hasDerivAt c
      ((hasDerivAt_const c a).prodMk ((hasDerivAt_const c b).prodMk (hasDerivAt_id c)))).deriv
    rw [partialUxx_apply, h2_line.deriv_eq]
    exact h
  rw [hlhs, hrhs]
  exact fderiv_apply_comm hF2 (0, 0, 1) (0, 1, 0)

private theorem deriv_jetPoly5' (x₀ u₀ u₁ u₂ u₃ u₄ u₅ : ℝ) :
    deriv (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅) = jetPoly5 x₀ u₁ u₂ u₃ u₄ u₅ 0 := by
  ext x
  have h : HasDerivAt (jetPoly5 x₀ u₀ u₁ u₂ u₃ u₄ u₅)
      (jetPoly5 x₀ u₁ u₂ u₃ u₄ u₅ 0 x) x := by
    rw [jetPoly5_def, jetPoly5_def]
    have hx : HasDerivAt (fun s : ℝ ↦ s - x₀) 1 x := (hasDerivAt_id x).sub_const x₀
    convert (((((hasDerivAt_const x u₀).add (hx.const_mul u₁)).add
      ((hx.pow 2).const_mul (u₂ / 2))).add ((hx.pow 3).const_mul (u₃ / 6))).add
      ((hx.pow 4).const_mul (u₄ / 24))).add ((hx.pow 5).const_mul (u₅ / 120)) using 1
    ring
  exact h.deriv

private theorem iteratedDeriv_two_jetPoly5_eq (x₀ y₀ y₁ y₂ v₃ : ℝ) (s : ℝ) :
    iteratedDeriv 2 (jetPoly5 x₀ y₀ y₁ y₂ v₃ 0 0) s = y₂ + v₃ * (s - x₀) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_jetPoly5', deriv_jetPoly5', jetPoly5_def]
  ring

/-! ### Equation (4.1): Potentialisation without a second-order counterpart -/

/-- Right-hand side of the third-order equation $u_t = u_{xx}^6 / u_{xxx}^2$ revisited in
Section 4 (`main.tex` line 1045). -/
noncomputable def sec4OriginalEq12RHS (_x _u₀ _u₁ u₂ u₃ : ℝ) : ℝ :=
  u₂ ^ 6 / u₃ ^ 2

theorem sec4OriginalEq12RHS_def :
    sec4OriginalEq12RHS = fun _x _u₀ _u₁ u₂ u₃ ↦ u₂ ^ 6 / u₃ ^ 2 := by
  rfl

@[simp, grind =]
theorem sec4OriginalEq12RHS_apply (x u₀ u₁ u₂ u₃ : ℝ) :
    sec4OriginalEq12RHS x u₀ u₁ u₂ u₃ = u₂ ^ 6 / u₃ ^ 2 := by
  rfl

/-- Right-hand side of the third-order potentialised equation (4.1):
$v_t = \frac{v_{xxx}}{v_{xx}^3} + \frac{3}{v_x v_{xx}}$. -/
noncomputable def sec4CounterExRHS (_x _v₀ v₁ v₂ v₃ : ℝ) : ℝ :=
  v₃ / v₂ ^ 3 + 3 / (v₁ * v₂)

theorem sec4CounterExRHS_def :
    sec4CounterExRHS = fun _x _v₀ v₁ v₂ v₃ ↦ v₃ / v₂ ^ 3 + 3 / (v₁ * v₂) := by
  rfl

@[simp, grind =]
theorem sec4CounterExRHS_apply (x v₀ v₁ v₂ v₃ : ℝ) :
    sec4CounterExRHS x v₀ v₁ v₂ v₃ = v₃ / v₂ ^ 3 + 3 / (v₁ * v₂) := by
  rfl

/-- Zero-order potentialisation link $v_x = \frac{1}{2^{1/3} u_{xx}}$ between
$u_t = u_{xx}^6 / u_{xxx}^2$ and (4.1) (`main.tex` lines 1057–1064). -/
theorem sec4_counterEx_potentialisation_link {x : ℝ} {U : Set ℝ} {u v : ℝ → ℝ}
    (hU : IsOpen U) (hxU : x ∈ U) (hu : ContDiff ℝ 5 u) (hv : ContDiff ℝ 4 v)
    (hlink : ∀ s ∈ U, deriv v s = (2 : ℝ) ^ (-(1 / 3 : ℝ)) / iteratedDeriv 2 u s)
    (hu2 : iteratedDeriv 2 u x ≠ 0) (hu3 : iteratedDeriv 3 u x ≠ 0) :
    deriv (evalThirdOrder sec4CounterExRHS v) x =
      -(2 : ℝ) ^ (-(1 / 3 : ℝ)) *
        (iteratedDeriv 2 (evalThirdOrder sec4OriginalEq12RHS u) x / iteratedDeriv 2 u x ^ 2) := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hc_ne : c ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hc3 : c ^ 3 = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  let u₂ := iteratedDeriv 2 u
  let u₃ := iteratedDeriv 3 u
  let u₄ := iteratedDeriv 4 u
  let u₅ := iteratedDeriv 5 u
  have hu₂ : ∀ s, HasDerivAt u₂ (u₃ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 2 hu (by norm_num) s
  have hu₃ : ∀ s, HasDerivAt u₃ (u₄ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 3 hu (by norm_num) s
  have hu₄ : ∀ s, HasDerivAt u₄ (u₅ s) s := fun s ↦ hasDerivAt_iteratedDeriv' 4 hu (by norm_num) s
  have hu2_ev : ∀ᶠ s in 𝓝 x, u₂ s ≠ 0 := (hu₂ x).continuousAt.eventually (isOpen_ne.mem_nhds hu2)
  have hu3_ev : ∀ᶠ s in 𝓝 x, u₃ s ≠ 0 := (hu₃ x).continuousAt.eventually (isOpen_ne.mem_nhds hu3)
  have hv₁_ev : ∀ᶠ s in 𝓝 x, deriv v s = c / u₂ s := (hU.eventually_mem hxU).mono hlink
  have hv₂_ev : (fun s ↦ iteratedDeriv 2 v s) =ᶠ[𝓝 x] fun s ↦ -c * u₃ s / u₂ s ^ 2 := by
    filter_upwards [eventually_eventually_nhds.mpr hv₁_ev, hu2_ev] with s hs1 h2
    have h1 : ∀ᶠ t in 𝓝 s, HasDerivAt v (c / u₂ t) t := hs1.mono fun t ht ↦ by
      have hd := hasDerivAt_iteratedDeriv' 0 hv (by norm_num) t
      rwa [iteratedDeriv_zero, iteratedDeriv_one, ht] at hd
    have hd := (hasDerivAt_const s c).div (hu₂ s) h2
    exact iteratedDeriv_two_eq_of_eventually' h1
      (hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by field_simp [h2]; ring))
  have hv₃_ev : ∀ᶠ s in 𝓝 x, iteratedDeriv 3 v s =
      c * (2 * u₃ s ^ 2 - u₂ s * u₄ s) / u₂ s ^ 3 := by
    filter_upwards [eventually_eventually_nhds.mpr hv₂_ev, hu2_ev] with s hs2 h2
    have hs2' : (fun t ↦ iteratedDeriv 2 v t) =ᶠ[𝓝 s] fun t ↦ -c * u₃ t / u₂ t ^ 2 := hs2
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hs2'.deriv_eq]
    have hd := ((hu₃ s).const_mul (-c)).div (hasDerivAt_sq'' (hu₂ s)) (pow_ne_zero 2 h2)
    exact (hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by field_simp [h2]; ring)).deriv
  let lhsExpr : ℝ → ℝ := fun s ↦ 2 * c * (u₂ s ^ 4 * u₄ s / u₃ s ^ 3 - 5 * u₂ s ^ 3 / u₃ s)
  have hlhs_ev : evalThirdOrder sec4CounterExRHS v =ᶠ[𝓝 x] lhsExpr := by
    filter_upwards [hv₁_ev, hv₂_ev, hv₃_ev, hu2_ev, hu3_ev] with s hv1 hv2 hv3 h2 h3
    simp only [evalThirdOrder_apply, sec4CounterExRHS_apply, hv1, hv2, hv3, lhsExpr]
    field_simp [hc_ne, h2, h3]
    rw [hc3]; ring
  let d1U : ℝ → ℝ := fun s ↦ 6 * u₂ s ^ 5 / u₃ s - 2 * u₂ s ^ 6 * u₄ s / u₃ s ^ 3
  have hd1U_ev : ∀ᶠ s in 𝓝 x, HasDerivAt (evalThirdOrder sec4OriginalEq12RHS u) (d1U s) s := by
    filter_upwards [hu3_ev] with s h3
    exact hasDerivAt_of_eq' (((hu₂ s).pow 6).div (hasDerivAt_sq'' (hu₃ s)) (pow_ne_zero 2 h3))
      (fun _ ↦ by simp only [evalThirdOrder_apply, sec4OriginalEq12RHS_apply]; rfl)
      (by dsimp [d1U]; field_simp [h3])
  have hd2U : HasDerivAt d1U _ x :=
    ((((hu₂ x).pow 5).const_mul 6).div (hu₃ x) hu3).sub
      ((((((hu₂ x).pow 6).const_mul 2).mul (hu₄ x))).div ((hu₃ x).pow 3) (pow_ne_zero 3 hu3))
  have hdL : HasDerivAt lhsExpr _ x :=
    ((((((hu₂ x).pow 4).mul (hu₄ x)).div ((hu₃ x).pow 3) (pow_ne_zero 3 hu3)).sub
      ((((hu₂ x).pow 3).const_mul 5).div (hu₃ x) hu3)).const_mul (2 * c))
  rw [hlhs_ev.deriv_eq, hdL.deriv, iteratedDeriv_two_eq_of_eventually' hd1U_ev hd2U]
  dsimp [u₂, u₃, u₄, u₅]
  field_simp [hu2, hu3]; ring

/-! ### Non-existence of a second-order counterpart for (4.1) -/

private theorem sec4CounterExRHS_partials {x₀ y₀ y₁ y₂ v₃ : ℝ} (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    deriv (fun w ↦ sec4CounterExRHS x₀ w y₁ y₂ v₃) y₀ = 0 ∧
    deriv (fun w ↦ sec4CounterExRHS x₀ y₀ w y₂ v₃) y₁ = -3 / (y₁ ^ 2 * y₂) ∧
    deriv (fun w ↦ sec4CounterExRHS x₀ y₀ y₁ w v₃) y₂ = -3 * v₃ / y₂ ^ 4 - 3 / (y₁ * y₂ ^ 2) ∧
    deriv (fun w ↦ sec4CounterExRHS x₀ y₀ y₁ y₂ w) v₃ = 1 / y₂ ^ 3 := by
  refine ⟨by simp [sec4CounterExRHS_apply], ?_, ?_, ?_⟩
  · have hd := (hasDerivAt_const y₁ (3 : ℝ)).div ((hasDerivAt_id y₁).mul_const y₂)
      (mul_ne_zero hy₁ hy₂)
    refine (hasDerivAt_of_eq' ((hasDerivAt_const y₁ (v₃ / y₂ ^ 3)).add hd)
      (fun _ ↦ by simp only [sec4CounterExRHS_apply]; rfl) ?_).deriv
    simp only [id_eq]; field_simp [hy₁, hy₂]; ring
  · have ha := (hasDerivAt_const y₂ v₃).div ((hasDerivAt_id y₂).pow 3) (pow_ne_zero 3 hy₂)
    have hb := (hasDerivAt_const y₂ (3 : ℝ)).div ((hasDerivAt_id y₂).const_mul y₁)
      (mul_ne_zero hy₁ hy₂)
    refine (hasDerivAt_of_eq' (ha.add hb)
      (fun _ ↦ by simp only [sec4CounterExRHS_apply]; rfl) ?_).deriv
    dsimp only [Pi.add_apply, Pi.pow_apply]; simp only [id_eq]; field_simp [hy₁, hy₂]; ring
  · exact (hasDerivAt_of_eq' (((hasDerivAt_id v₃).div_const (y₂ ^ 3)).add_const (3 / (y₁ * y₂)))
      (fun _ ↦ by simp only [sec4CounterExRHS_apply]; rfl) (by ring)).deriv

private theorem counterEx_evalThirdOrder_jetPoly5_derivs {x₀ y₀ y₁ y₂ v₃ v₄ : ℝ}
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    let u := jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0
    evalThirdOrder sec4CounterExRHS u x₀ = v₃ / y₂ ^ 3 + 3 / (y₁ * y₂) ∧
    deriv (evalThirdOrder sec4CounterExRHS u) x₀ =
      v₄ / y₂ ^ 3 - 3 * v₃ ^ 2 / y₂ ^ 4 - 3 * v₃ / (y₁ * y₂ ^ 2) - 3 / y₁ ^ 2 ∧
    iteratedDeriv 2 (evalThirdOrder sec4CounterExRHS u) x₀ =
      v₄ * (-9 * v₃ / y₂ ^ 4 - 3 / (y₁ * y₂ ^ 2)) +
        12 * v₃ ^ 3 / y₂ ^ 5 + 6 * v₃ ^ 2 / (y₁ * y₂ ^ 3) +
        3 * v₃ / (y₁ ^ 2 * y₂) + 6 * y₂ / y₁ ^ 3 := by
  intro u
  have hu_cont : ContDiff ℝ 5 u := contDiff_jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0
  have hd1 : ∀ s, HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := fun s ↦ by
    simpa using hasDerivAt_iteratedDeriv' 1 hu_cont (by norm_num) s
  have hd2 : ∀ s, HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 2 hu_cont (by norm_num) s
  have hd3 : ∀ s, HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 3 hu_cont (by norm_num) s
  have hd4 : ∀ s, HasDerivAt (iteratedDeriv 4 u) (iteratedDeriv 5 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 4 hu_cont (by norm_num) s
  have hu1 : deriv u x₀ = y₁ := deriv_jetPoly5_self _ _ _ _ _ _ _
  have hu2 : iteratedDeriv 2 u x₀ = y₂ := iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _
  have hu3 : iteratedDeriv 3 u x₀ = v₃ := iteratedDeriv_three_jetPoly5_self _ _ _ _ _ _ _
  have hu4 : iteratedDeriv 4 u x₀ = v₄ := iteratedDeriv_four_jetPoly5_self _ _ _ _ _ _ _
  have hu5 : iteratedDeriv 5 u x₀ = 0 := iteratedDeriv_five_jetPoly5_self _ _ _ _ _ _ _
  have hy1_ev : ∀ᶠ s in 𝓝 x₀, deriv u s ≠ 0 :=
    (hd1 x₀).continuousAt.eventually (isOpen_ne.mem_nhds (hu1 ▸ hy₁))
  have hy2_ev : ∀ᶠ s in 𝓝 x₀, iteratedDeriv 2 u s ≠ 0 :=
    (hd2 x₀).continuousAt.eventually (isOpen_ne.mem_nhds (hu2 ▸ hy₂))
  let q₁ : ℝ → ℝ := fun s ↦ iteratedDeriv 4 u s / iteratedDeriv 2 u s ^ 3
  let q₂ : ℝ → ℝ := fun s ↦ -3 * iteratedDeriv 3 u s ^ 2 / iteratedDeriv 2 u s ^ 4
  let q₃ : ℝ → ℝ := fun s ↦
    -3 * (iteratedDeriv 2 u s ^ 2 + deriv u s * iteratedDeriv 3 u s) /
      (deriv u s * iteratedDeriv 2 u s) ^ 2
  have hd1η_ev : ∀ᶠ s in 𝓝 x₀,
      HasDerivAt (evalThirdOrder sec4CounterExRHS u) (q₁ s + q₂ s + q₃ s) s := by
    filter_upwards [hy1_ev, hy2_ev] with s h1s h2s
    have ha := (hd3 s).div ((hd2 s).pow 3) (pow_ne_zero 3 h2s)
    have hb := (hasDerivAt_const s (3 : ℝ)).div ((hd1 s).mul (hd2 s)) (mul_ne_zero h1s h2s)
    refine hasDerivAt_of_eq' (ha.add hb)
      (fun _ ↦ by simp only [evalThirdOrder_apply, sec4CounterExRHS_apply]; rfl) ?_
    dsimp [q₁, q₂, q₃, Pi.add_apply]
    field_simp [h1s, h2s]; ring
  have hq₁ : HasDerivAt q₁ _ x₀ :=
    (hd4 x₀).div ((hd2 x₀).pow 3) (pow_ne_zero 3 (hu2 ▸ hy₂))
  have hq₂ : HasDerivAt q₂ _ x₀ :=
    ((hasDerivAt_sq'' (hd3 x₀)).const_mul (-3 : ℝ)).div ((hd2 x₀).pow 4)
      (pow_ne_zero 4 (hu2 ▸ hy₂))
  have hq₃ : HasDerivAt q₃ _ x₀ :=
    ((((hasDerivAt_sq'' (hd2 x₀)).add ((hd1 x₀).mul (hd3 x₀))).const_mul (-3 : ℝ)).div
      (hasDerivAt_sq'' ((hd1 x₀).mul (hd2 x₀)))
      (pow_ne_zero 2 (mul_ne_zero (hu1 ▸ hy₁) (hu2 ▸ hy₂))))
  refine ⟨by simp only [evalThirdOrder_apply, sec4CounterExRHS_apply, hu1, hu2, hu3], ?_, ?_⟩
  · rw [(hd1η_ev.self_of_nhds).deriv]
    dsimp [q₁, q₂, q₃]
    rw [hu1, hu2, hu3, hu4]
    field_simp [hy₁, hy₂]; ring
  · rw [iteratedDeriv_two_eq_of_eventually' hd1η_ev ((hq₁.add hq₂).add hq₃)]
    dsimp [Pi.add_apply]
    rw [hu1, hu2, hu3, hu4, hu5]
    field_simp [hy₁, hy₂]; ring

private noncomputable def d2FMain (F : ℝ → ℝ → ℝ → ℝ) (y₀ y₁ y₂ v₃ : ℝ) : ℝ :=
  let f₀ := partialU F; let f₁ := partialUx F; let f₂ := partialUxx F
  (partialU f₀ y₀ y₁ y₂ * y₁ + partialUx f₀ y₀ y₁ y₂ * y₂ + partialUxx f₀ y₀ y₁ y₂ * v₃) * y₁ +
  f₀ y₀ y₁ y₂ * y₂ +
  (partialU f₁ y₀ y₁ y₂ * y₁ + partialUx f₁ y₀ y₁ y₂ * y₂ + partialUxx f₁ y₀ y₁ y₂ * v₃) * y₂ +
  f₁ y₀ y₁ y₂ * v₃ +
  (partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂ + partialUxx f₂ y₀ y₁ y₂ * v₃) * v₃

private theorem contDiffAt_d2FMain {F : ℝ → ℝ → ℝ → ℝ} {p : ℝ × ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (p.1, p.2.1, p.2.2.1)) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ d2FMain F q.1 q.2.1 q.2.2.1 q.2.2.2) p := by
  have hf0 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ partialU F q.1 q.2.1 q.2.2)
      (p.1, p.2.1, p.2.2.1) := contDiffAt_partialU (m := 2) hF
  have hf1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ partialUx F q.1 q.2.1 q.2.2)
      (p.1, p.2.1, p.2.2.1) := contDiffAt_partialUx (m := 2) hF
  have hf2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2)
      (p.1, p.2.1, p.2.2.1) := contDiffAt_partialUxx (m := 2) hF
  let proj3 : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (q.1, q.2.1, q.2.2.1)
  have hp3 : ContDiffAt ℝ 1 proj3 p :=
    (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffAt
  have hy1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hy2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) p :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hv3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) p :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have h_comp : ∀ G : ℝ → ℝ → ℝ → ℝ,
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2) (proj3 p) →
      ContDiffAt ℝ 1 (fun q : ℝ × ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2.1) p :=
    fun _ hG ↦ hG.comp p hp3
  have hf00 := h_comp _ (contDiffAt_partialU (m := 1) hf0)
  have hf01 := h_comp _ (contDiffAt_partialUx (m := 1) hf0)
  have hf02 := h_comp _ (contDiffAt_partialUxx (m := 1) hf0)
  have hf10 := h_comp _ (contDiffAt_partialU (m := 1) hf1)
  have hf11 := h_comp _ (contDiffAt_partialUx (m := 1) hf1)
  have hf12 := h_comp _ (contDiffAt_partialUxx (m := 1) hf1)
  have hf20 := h_comp _ (contDiffAt_partialU (m := 1) hf2)
  have hf21 := h_comp _ (contDiffAt_partialUx (m := 1) hf2)
  have hf22 := h_comp _ (contDiffAt_partialUxx (m := 1) hf2)
  have hf0_c1 := h_comp _ (hf0.of_le (by norm_num))
  have hf1_c1 := h_comp _ (hf1.of_le (by norm_num))
  dsimp only [d2FMain]
  exact (((((((hf00.mul hy1).add (hf01.mul hy2)).add (hf02.mul hv3)).mul hy1).add
    (hf0_c1.mul hy2)).add
    ((((hf10.mul hy1).add (hf11.mul hy2)).add (hf12.mul hv3)).mul hy2)).add
    (hf1_c1.mul hv3)).add
    ((((hf20.mul hy1).add (hf21.mul hy2)).add (hf22.mul hv3)).mul hv3)

private theorem evalSecondOrder_jetPoly5_derivs {F : ℝ → ℝ → ℝ → ℝ} {x₀ y₀ y₁ y₂ v₃ v₄ : ℝ}
    (hF : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (y₀, y₁, y₂)) :
    let u := jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0
    let f₀ := partialU F; let f₁ := partialUx F; let f₂ := partialUxx F
    let φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ d2FMain F p.1 p.2.1 p.2.2.1 p.2.2.2
    deriv (evalSecondOrder F u) x₀ =
      f₀ y₀ y₁ y₂ * y₁ + f₁ y₀ y₁ y₂ * y₂ + f₂ y₀ y₁ y₂ * v₃ ∧
    iteratedDeriv 2 (evalSecondOrder F u) x₀ =
      d2FMain F y₀ y₁ y₂ v₃ + f₂ y₀ y₁ y₂ * v₄ ∧
    iteratedDeriv 3 (evalSecondOrder F u) x₀ =
      fderiv ℝ φ (y₀, y₁, y₂, v₃) (y₁, y₂, v₃, 0) +
        (3 * (partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂ +
          partialUxx f₂ y₀ y₁ y₂ * v₃) + f₁ y₀ y₁ y₂) * v₄ := by
  intro u f₀ f₁ f₂ φ
  have hu_cont : ContDiff ℝ 5 u := contDiff_jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0
  have hd0 : ∀ s, HasDerivAt u (deriv u s) s := fun s ↦ by
    simpa using hasDerivAt_iteratedDeriv' 0 hu_cont (by norm_num) s
  have hd1 : ∀ s, HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := fun s ↦ by
    simpa using hasDerivAt_iteratedDeriv' 1 hu_cont (by norm_num) s
  have hd2 : ∀ s, HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 2 hu_cont (by norm_num) s
  have hd3 : ∀ s, HasDerivAt (iteratedDeriv 3 u) (iteratedDeriv 4 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 3 hu_cont (by norm_num) s
  have hd4 : ∀ s, HasDerivAt (iteratedDeriv 4 u) (iteratedDeriv 5 u s) s := fun s ↦
    hasDerivAt_iteratedDeriv' 4 hu_cont (by norm_num) s
  have hu0 : u x₀ = y₀ := jetPoly5_eval_self _ _ _ _ _ _ _
  have hu1 : deriv u x₀ = y₁ := deriv_jetPoly5_self _ _ _ _ _ _ _
  have hu2 : iteratedDeriv 2 u x₀ = y₂ := iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _
  have hu3 : iteratedDeriv 3 u x₀ = v₃ := iteratedDeriv_three_jetPoly5_self _ _ _ _ _ _ _
  have hu4 : iteratedDeriv 4 u x₀ = v₄ := iteratedDeriv_four_jetPoly5_self _ _ _ _ _ _ _
  have hu5 : iteratedDeriv 5 u x₀ = 0 := iteratedDeriv_five_jetPoly5_self _ _ _ _ _ _ _
  have hγ_t : Tendsto (fun s ↦ (u s, deriv u s, iteratedDeriv 2 u s)) (𝓝 x₀) (𝓝 (y₀, y₁, y₂)) := by
    have h : ContinuousAt (fun s ↦ (u s, deriv u s, iteratedDeriv 2 u s)) x₀ :=
      (hu_cont.continuous.continuousAt).prodMk
        (((hu_cont.continuous_deriv (by norm_num)).continuousAt).prodMk
          ((hu_cont.continuous_iteratedDeriv 2 (by norm_num)).continuousAt))
    have ht := h.tendsto
    rw [hu0, hu1, hu2] at ht
    exact ht
  have hF_ev : ∀ᶠ s in 𝓝 x₀,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)
        (u s, deriv u s, iteratedDeriv 2 u s) :=
    hγ_t.eventually (hF.eventually (by simp))
  let d1F_fn : ℝ → ℝ := fun s ↦
    f₀ (u s) (deriv u s) (iteratedDeriv 2 u s) * deriv u s +
      f₁ (u s) (deriv u s) (iteratedDeriv 2 u s) * iteratedDeriv 2 u s +
      f₂ (u s) (deriv u s) (iteratedDeriv 2 u s) * iteratedDeriv 3 u s
  let d2F_fn : ℝ → ℝ := fun s ↦
    d2FMain F (u s) (deriv u s) (iteratedDeriv 2 u s) (iteratedDeriv 3 u s) +
      f₂ (u s) (deriv u s) (iteratedDeriv 2 u s) * iteratedDeriv 4 u s
  have hd1F_ev : ∀ᶠ s in 𝓝 x₀, HasDerivAt (evalSecondOrder F u) (d1F_fn s) s := by
    filter_upwards [hF_ev] with s hFs
    refine hasDerivAt_of_eq' (hasDerivAt_comp3 (hFs.differentiableAt (by norm_num))
      (hd0 s) (hd1 s) (hd2 s))
      (fun _ ↦ by simp only [evalSecondOrder_apply]) ?_
    dsimp [d1F_fn, f₀, f₁, f₂]
    simp only [partialU_apply, partialUx_apply, partialUxx_apply]
  have hd2F_ev : ∀ᶠ s in 𝓝 x₀, HasDerivAt d1F_fn (d2F_fn s) s := by
    filter_upwards [hF_ev] with s hFs
    have ha := (hasDerivAt_comp3 ((contDiffAt_partialU (m := 2) hFs).differentiableAt
      (by norm_num)) (hd0 s) (hd1 s) (hd2 s)).mul (hd1 s)
    have hb := (hasDerivAt_comp3 ((contDiffAt_partialUx (m := 2) hFs).differentiableAt
      (by norm_num)) (hd0 s) (hd1 s) (hd2 s)).mul (hd2 s)
    have hc := (hasDerivAt_comp3 ((contDiffAt_partialUxx (m := 2) hFs).differentiableAt
      (by norm_num)) (hd0 s) (hd1 s) (hd2 s)).mul (hd3 s)
    refine hasDerivAt_of_eq' ((ha.add hb).add hc) (fun _ ↦ rfl) ?_
    dsimp [d2F_fn, d2FMain, Pi.add_apply]
    simp only [partialU_apply, partialUx_apply, partialUxx_apply, f₂]
    ring
  have hf2_c : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ f₂ p.1 p.2.1 p.2.2) (y₀, y₁, y₂) :=
    contDiffAt_partialUxx (m := 2) hF
  have hφ_c1 : ContDiffAt ℝ 1 φ (y₀, y₁, y₂, v₃) := contDiffAt_d2FMain hF
  have hL_diff : HasFDerivAt φ (fderiv ℝ φ (y₀, y₁, y₂, v₃)) (y₀, y₁, y₂, v₃) :=
    (hφ_c1.differentiableAt one_ne_zero).hasFDerivAt
  have hφ_line : HasDerivAt (fun w ↦ d2FMain F y₀ y₁ y₂ w)
      (partialUxx f₀ y₀ y₁ y₂ * y₁ + partialUxx f₁ y₀ y₁ y₂ * y₂ + f₁ y₀ y₁ y₂ +
        (partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂) +
        2 * partialUxx f₂ y₀ y₁ y₂ * v₃) v₃ := by
    let c₀ := partialU f₀ y₀ y₁ y₂ * y₁ + partialUx f₀ y₀ y₁ y₂ * y₂
    let c₁ := partialU f₁ y₀ y₁ y₂ * y₁ + partialUx f₁ y₀ y₁ y₂ * y₂
    let c₂ := partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂
    have h1 := ((hasDerivAt_const v₃ c₀).add
      ((hasDerivAt_id v₃).const_mul (partialUxx f₀ y₀ y₁ y₂))).mul_const y₁
    have h1b := h1.add (hasDerivAt_const v₃ (f₀ y₀ y₁ y₂ * y₂))
    have h2 := ((hasDerivAt_const v₃ c₁).add
      ((hasDerivAt_id v₃).const_mul (partialUxx f₁ y₀ y₁ y₂))).mul_const y₂
    have h3 := (hasDerivAt_id v₃).const_mul (f₁ y₀ y₁ y₂)
    have h4 := (((hasDerivAt_id v₃).const_mul c₂).add
      ((hasDerivAt_sq'' (hasDerivAt_id v₃)).const_mul (partialUxx f₂ y₀ y₁ y₂)))
    refine hasDerivAt_of_eq' (((h1b.add h2).add h3).add h4) (fun s ↦ ?_) ?_
    · dsimp [d2FMain, c₀, c₁, c₂, f₀, f₁, f₂]; ring
    · dsimp [Pi.add_apply]; ring
  have hL_e4 : fderiv ℝ φ (y₀, y₁, y₂, v₃) (0, 0, 0, 1) =
      partialUxx f₀ y₀ y₁ y₂ * y₁ + partialUxx f₁ y₀ y₁ y₂ * y₂ + f₁ y₀ y₁ y₂ +
        (partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂) +
        2 * partialUxx f₂ y₀ y₁ y₂ * v₃ := by
    have hc := hL_diff.comp_hasDerivAt v₃
      ((hasDerivAt_const v₃ y₀).prodMk
        ((hasDerivAt_const v₃ y₁).prodMk
          ((hasDerivAt_const v₃ y₂).prodMk (hasDerivAt_id v₃))))
    have hc' : HasDerivAt (fun w ↦ d2FMain F y₀ y₁ y₂ w)
        (fderiv ℝ φ (y₀, y₁, y₂, v₃) (0, 0, 0, 1)) v₃ :=
      hasDerivAt_of_eq' hc (fun _ ↦ rfl) rfl
    exact hc'.unique hφ_line
  have hφ_comp : HasDerivAt (fun s ↦ φ (u s, deriv u s, iteratedDeriv 2 u s, iteratedDeriv 3 u s))
      (fderiv ℝ φ (y₀, y₁, y₂, v₃) (y₁, y₂, v₃, 0) +
        fderiv ℝ φ (y₀, y₁, y₂, v₃) (0, 0, 0, 1) * v₄) x₀ := by
    have hu_vec : HasDerivAt (fun s ↦ (u s, deriv u s, iteratedDeriv 2 u s, iteratedDeriv 3 u s))
        (y₁, y₂, v₃, v₄) x₀ := by
      have hv := (hd0 x₀).prodMk ((hd1 x₀).prodMk ((hd2 x₀).prodMk (hd3 x₀)))
      simpa only [hu1, hu2, hu3, hu4] using hv
    have hL_diff' : HasFDerivAt φ (fderiv ℝ φ (y₀, y₁, y₂, v₃))
        (u x₀, deriv u x₀, iteratedDeriv 2 u x₀, iteratedDeriv 3 u x₀) := by
      rw [hu0, hu1, hu2, hu3]; exact hL_diff
    have hcomp := hL_diff'.comp_hasDerivAt x₀ hu_vec
    have hdecomp : (y₁, y₂, v₃, v₄) =
        (y₁, y₂, v₃, 0) + v₄ • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    refine hcomp.congr_deriv ?_
    rw [hdecomp, map_add, map_smul, smul_eq_mul, mul_comm v₄]
  have hf2_mul : HasDerivAt (fun s ↦ f₂ (u s) (deriv u s) (iteratedDeriv 2 u s) *
      iteratedDeriv 4 u s)
      ((partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂ +
        partialUxx f₂ y₀ y₁ y₂ * v₃) * v₄) x₀ := by
    have hf2_d : DifferentiableAt ℝ (fun p : ℝ × ℝ × ℝ ↦ f₂ p.1 p.2.1 p.2.2)
        (u x₀, deriv u x₀, iteratedDeriv 2 u x₀) := by
      rw [hu0, hu1, hu2]
      exact hf2_c.differentiableAt (by norm_num)
    have hc := (hasDerivAt_comp3 hf2_d (hd0 x₀) (hd1 x₀) (hd2 x₀)).mul (hd4 x₀)
    refine hc.congr_deriv ?_
    rw [hu0, hu1, hu2, hu3, hu4, hu5]
    simp only [partialU_apply, partialUx_apply, partialUxx_apply, f₂]
    ring
  have hcomm02 : partialUxx f₀ y₀ y₁ y₂ = partialU f₂ y₀ y₁ y₂ :=
    (partialU_partialUxx_comm (m := 1) hF).symm
  have hcomm12 : partialUxx f₁ y₀ y₁ y₂ = partialUx f₂ y₀ y₁ y₂ :=
    (partialUx_partialUxx_comm (m := 1) hF).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [(hd1F_ev.self_of_nhds).deriv]; dsimp [d1F_fn]; rw [hu0, hu1, hu2, hu3]
  · rw [iteratedDeriv_two_eq_of_eventually' hd1F_ev (hd2F_ev.self_of_nhds)]
    dsimp [d2F_fn]; rw [hu0, hu1, hu2, hu3, hu4]
  · rw [iteratedDeriv_three_eq_of_eventually hd1F_ev hd2F_ev (hφ_comp.add hf2_mul)]
    rw [hL_e4, hcomm02, hcomm12]; ring

private theorem counterEx_jetPoly5_v4_diff {F : ℝ → ℝ → ℝ → ℝ}
    {x₀ y₀ y₁ y₂ v₃ : ℝ}
    (hF : ContDiffAt ℝ 3 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (y₀, y₁, y₂))
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) :
    lieBacklundResidual F sec4CounterExRHS (jetPoly5 x₀ y₀ y₁ y₂ v₃ 1 0) x₀ -
      lieBacklundResidual F sec4CounterExRHS (jetPoly5 x₀ y₀ y₁ y₂ v₃ 0 0) x₀ =
      (3 / y₂ ^ 4) * ((2 * partialUxx F y₀ y₁ y₂ +
          y₂ * partialUxx (partialUxx F) y₀ y₁ y₂) * v₃ +
        y₂ * (partialU (partialUxx F) y₀ y₁ y₂ * y₁ +
          partialUx (partialUxx F) y₀ y₁ y₂ * y₂)) := by
  have hres : ∀ v₄ : ℝ,
      let u := jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0
      let f₀ := partialU F; let f₁ := partialUx F; let f₂ := partialUxx F
      let φ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦ d2FMain F p.1 p.2.1 p.2.2.1 p.2.2.2
      lieBacklundResidual F sec4CounterExRHS u x₀ =
        (-3 / (y₁ ^ 2 * y₂)) * (f₀ y₀ y₁ y₂ * y₁ + f₁ y₀ y₁ y₂ * y₂ + f₂ y₀ y₁ y₂ * v₃) +
          (-3 * v₃ / y₂ ^ 4 - 3 / (y₁ * y₂ ^ 2)) * (d2FMain F y₀ y₁ y₂ v₃ + f₂ y₀ y₁ y₂ * v₄) +
          (1 / y₂ ^ 3) * (fderiv ℝ φ (y₀, y₁, y₂, v₃) (y₁, y₂, v₃, 0) +
            (3 * (partialU f₂ y₀ y₁ y₂ * y₁ + partialUx f₂ y₀ y₁ y₂ * y₂ +
              partialUxx f₂ y₀ y₁ y₂ * v₃) + f₁ y₀ y₁ y₂) * v₄) -
          (f₀ y₀ y₁ y₂ * (v₃ / y₂ ^ 3 + 3 / (y₁ * y₂)) +
            f₁ y₀ y₁ y₂ * (v₄ / y₂ ^ 3 - 3 * v₃ ^ 2 / y₂ ^ 4 - 3 * v₃ / (y₁ * y₂ ^ 2) -
              3 / y₁ ^ 2) +
            f₂ y₀ y₁ y₂ * (v₄ * (-9 * v₃ / y₂ ^ 4 - 3 / (y₁ * y₂ ^ 2)) +
              12 * v₃ ^ 3 / y₂ ^ 5 + 6 * v₃ ^ 2 / (y₁ * y₂ ^ 3) +
              3 * v₃ / (y₁ ^ 2 * y₂) + 6 * y₂ / y₁ ^ 3)) := by
    intro v₄
    obtain ⟨hp0, hp1, hp2, hp3⟩ := sec4CounterExRHS_partials (x₀ := x₀) (y₀ := y₀)
      (v₃ := v₃) hy₁ hy₂
    obtain ⟨he0, he1, he2⟩ := counterEx_evalThirdOrder_jetPoly5_derivs
      (x₀ := x₀) (y₀ := y₀) (v₃ := v₃) (v₄ := v₄) hy₁ hy₂
    obtain ⟨hf1, hf2, hf3⟩ := evalSecondOrder_jetPoly5_derivs (x₀ := x₀) (v₃ := v₃) (v₄ := v₄) hF
    simp only [lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply,
      jetPoly5_eval_self, deriv_jetPoly5_self, iteratedDeriv_two_jetPoly5_self,
      iteratedDeriv_three_jetPoly5_self]
    rw [hp0, hp1, hp2, hp3, he0, he1, he2, hf1, hf2, hf3]
    ring
  rw [hres 1, hres 0]
  field_simp [hy₁, hy₂]; ring

private theorem counterEx_box_decomp {U : Set (ℝ × ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (p.2.1, p.2.2.1, p.2.2.2))
    (hsym : IsLieBacklundSymmetryOn F sec4CounterExRHS U)
    {x₀ v₀ v₁ v₂ : ℝ} (hmem : (x₀, v₀, v₁, v₂) ∈ U) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ (r a : ℝ) (C : ℝ → ℝ → ℝ),
      0 < r ∧
      (∀ y₀ y₁ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r →
        ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ C p.1 p.2) (y₀, y₁)) ∧
      ∀ y₀ y₁ y₂ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → |y₂ - v₂| < r →
        (x₀, y₀, y₁, y₂) ∈ U ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧ F y₀ y₁ y₂ = a / y₂ + C y₀ y₁ := by
  have hopen : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p ∈ U ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0} :=
    hU.inter ((isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
      (isOpen_ne.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds ⟨hmem, hv₁, hv₂⟩)
  let r : ℝ := ε / 4
  have hr : 0 < r := by positivity
  have hbox : ∀ y₀ y₁ y₂ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → |y₂ - v₂| < r →
      (x₀, y₀, y₁, y₂) ∈ U ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 := by
    intro y₀ y₁ y₂ h0 h1 h2
    dsimp only [r] at h0 h1 h2
    have hdist : dist (x₀, y₀, y₁, y₂) (x₀, v₀, v₁, v₂) < ε := by
      simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero]
      exact max_lt hε (max_lt (by linarith) (max_lt (by linarith) (by linarith)))
    exact hball hdist
  have hrel : ∀ y₀ y₁ y₂ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → |y₂ - v₂| < r →
      2 * partialUxx F y₀ y₁ y₂ + y₂ * partialUxx (partialUxx F) y₀ y₁ y₂ = 0 ∧
      partialU (partialUxx F) y₀ y₁ y₂ * y₁ + partialUx (partialUxx F) y₀ y₁ y₂ * y₂ = 0 := by
    intro y₀ y₁ y₂ h0 h1 h2
    obtain ⟨hU', hy1, hy2⟩ := hbox y₀ y₁ y₂ h0 h1 h2
    have hvan : ∀ v₃ v₄ : ℝ,
        lieBacklundResidual F sec4CounterExRHS (jetPoly5 x₀ y₀ y₁ y₂ v₃ v₄ 0) x₀ = 0 :=
      fun v₃ v₄ ↦ (isLieBacklundSymmetryOn_iff _ _ _).mp hsym _ (contDiff_jetPoly5 _ _ _ _ _ _ _)
        x₀ (by simpa using hU')
    have hlin : ∀ v₃ : ℝ,
        (2 * partialUxx F y₀ y₁ y₂ + y₂ * partialUxx (partialUxx F) y₀ y₁ y₂) * v₃ +
          y₂ * (partialU (partialUxx F) y₀ y₁ y₂ * y₁ +
            partialUx (partialUxx F) y₀ y₁ y₂ * y₂) = 0 := by
      intro v₃
      have hdiff := counterEx_jetPoly5_v4_diff (hF _ hU') (x₀ := x₀) (v₃ := v₃) hy1 hy2
      rw [hvan v₃ 1, hvan v₃ 0, sub_zero] at hdiff
      exact (mul_eq_zero.mp hdiff.symm).resolve_left (div_ne_zero (by norm_num) (pow_ne_zero 4 hy2))
    have h0' := hlin 0; have h1' := hlin 1
    exact ⟨by linarith, (mul_eq_zero.mp (by linarith : y₂ * _ = 0)).resolve_left hy2⟩
  have hf2_at : ∀ y₀ y₁ y₂ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → |y₂ - v₂| < r →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ partialUxx F p.1 p.2.1 p.2.2) (y₀, y₁, y₂) :=
    fun y₀ y₁ y₂ h0 h1 h2 ↦ contDiffAt_partialUxx (m := 2) (hF _ (hbox y₀ y₁ y₂ h0 h1 h2).1)
  have hf2_prod : ∀ y₀ y₁ y₂ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → |y₂ - v₂| < r →
      y₂ ^ 2 * partialUxx F y₀ y₁ y₂ = v₂ ^ 2 * partialUxx F y₀ y₁ v₂ := by
    intro y₀ y₁ y₂ h0 h1 h2
    refine const_on_abs_lt_of_hasDerivAt_zero (f := fun z ↦ z ^ 2 * partialUxx F y₀ y₁ z)
      hr (fun w hw ↦ ?_) y₂ h2
    have hline :
        HasDerivAt (fun z ↦ partialUxx F y₀ y₁ z) (partialUxx (partialUxx F) y₀ y₁ w) w := by
      have hd := ((hf2_at y₀ y₁ w h0 h1 hw).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hd.comp_hasDerivAt w
        ((hasDerivAt_const w y₀).prodMk ((hasDerivAt_const w y₁).prodMk (hasDerivAt_id w)))
      have heq : partialUxx (partialUxx F) y₀ y₁ w =
          fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ partialUxx F p.1 p.2.1 p.2.2) (y₀, y₁, w) (0, 0, 1) := by
        rw [partialUxx_apply, ← hcomp.deriv]; rfl
      rw [heq]; exact hcomp
    refine ((hasDerivAt_sq'' (hasDerivAt_id w)).mul hline).congr_deriv ?_
    have heq := (hrel y₀ y₁ w h0 h1 hw).1
    simp only [id_eq]
    calc 2 * w * 1 * partialUxx F y₀ y₁ w + w ^ 2 * partialUxx (partialUxx F) y₀ y₁ w
        = w * (2 * partialUxx F y₀ y₁ w + w * partialUxx (partialUxx F) y₀ y₁ w) := by ring
      _ = 0 := by rw [heq, mul_zero]
  let cFn : ℝ → ℝ → ℝ := fun y₀ y₁ ↦ v₂ ^ 2 * partialUxx F y₀ y₁ v₂
  have hcFn_c2 : ∀ y₀ y₁ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r →
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ cFn p.1 p.2) (y₀, y₁) := fun y₀ y₁ h0 h1 ↦ by
    have hproj : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (p.1, p.2, v₂)) (y₀, y₁) :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    have hcomp : ContDiffAt ℝ 2
        ((fun q : ℝ × ℝ × ℝ ↦ partialUxx F q.1 q.2.1 q.2.2) ∘ fun p : ℝ × ℝ ↦ (p.1, p.2, v₂))
        (y₀, y₁) :=
      (hf2_at y₀ y₁ v₂ h0 h1 (by simpa using hr)).comp (y₀, y₁) hproj
    exact contDiffAt_const.mul (by simpa only [Function.comp_def] using hcomp)
  have hcFn_derivs : ∀ y₀ y₁ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r →
      partial2U cFn y₀ y₁ = 0 ∧ partial2Ux cFn y₀ y₁ = 0 := by
    intro y₀ y₁ h0 h1
    have h_rel_w : ∀ w : ℝ, |w - v₂| < r →
        partial2U cFn y₀ y₁ * y₁ + partial2Ux cFn y₀ y₁ * w = 0 := by
      intro w hw
      obtain ⟨_, _, hw_ne⟩ := hbox y₀ y₁ w h0 h1 hw
      have hev0 : (fun z ↦ partialUxx F z y₁ w) =ᶠ[𝓝 y₀] fun z ↦ cFn z y₁ / w ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds h0] with z hz
        have hp := hf2_prod z y₁ w (by simpa [Real.dist_eq] using hz) h1 hw
        dsimp [cFn]; rw [← hp]; field_simp [hw_ne]
      have hev1 : (fun z ↦ partialUxx F y₀ z w) =ᶠ[𝓝 y₁] fun z ↦ cFn y₀ z / w ^ 2 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds h1] with z hz
        have hp := hf2_prod y₀ z w h0 (by simpa [Real.dist_eq] using hz) hw
        dsimp [cFn]; rw [← hp]; field_simp [hw_ne]
      have hU2 : partialU (partialUxx F) y₀ y₁ w = partial2U cFn y₀ y₁ / w ^ 2 := by
        rw [partialU_apply, hev0.deriv_eq, partial2U_apply, deriv_div_const]
      have hUx2 : partialUx (partialUxx F) y₀ y₁ w = partial2Ux cFn y₀ y₁ / w ^ 2 := by
        rw [partialUx_apply, hev1.deriv_eq, partial2Ux_apply, deriv_div_const]
      have heq2 := (hrel y₀ y₁ w h0 h1 hw).2
      rw [hU2, hUx2] at heq2
      have hmul := congrArg (fun t ↦ t * w ^ 2) heq2
      simp only [zero_mul] at hmul
      calc partial2U cFn y₀ y₁ * y₁ + partial2Ux cFn y₀ y₁ * w
          = (partial2U cFn y₀ y₁ / w ^ 2 * y₁ + partial2Ux cFn y₀ y₁ / w ^ 2 * w) * w ^ 2 := by
            field_simp [hw_ne]
        _ = 0 := hmul
    have h_v2 := h_rel_w v₂ (by simpa using hr)
    have h_v2h := h_rel_w (v₂ + r / 2)
      (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have hc1 : partial2Ux cFn y₀ y₁ = 0 :=
      (mul_eq_zero.mp (by linarith : partial2Ux cFn y₀ y₁ * (r / 2) = 0)).resolve_right
        (by linarith)
    obtain ⟨_, hy1, _⟩ := hbox y₀ y₁ v₂ h0 h1 (by simpa using hr)
    rw [hc1, zero_mul, add_zero] at h_v2
    exact ⟨(mul_eq_zero.mp h_v2).resolve_right hy1, hc1⟩
  have hcFn_const : ∀ y₀ y₁ : ℝ, |y₀ - v₀| < r → |y₁ - v₁| < r → cFn y₀ y₁ = cFn v₀ v₁ := by
    intro y₀ y₁ h0 h1
    have hstep1 : cFn y₀ y₁ = cFn v₀ y₁ := by
      refine const_on_abs_lt_of_hasDerivAt_zero (f := fun z ↦ cFn z y₁) hr (fun w hw ↦ ?_) y₀ h0
      have hd := ((hcFn_c2 w y₁ hw h1).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hd.comp_hasDerivAt w ((hasDerivAt_id w).prodMk (hasDerivAt_const w y₁))
      have hzero : partial2U cFn w y₁ = 0 := (hcFn_derivs w y₁ hw h1).1
      rw [partial2U_apply] at hzero
      have hderiv : deriv (fun z ↦ cFn z y₁) w =
          fderiv ℝ (fun p : ℝ × ℝ ↦ cFn p.1 p.2) (w, y₁) (1, 0) := by
        rw [← hcomp.deriv]; rfl
      rw [← hzero, hderiv]; exact hcomp
    have hstep2 : cFn v₀ y₁ = cFn v₀ v₁ := by
      refine const_on_abs_lt_of_hasDerivAt_zero (f := fun z ↦ cFn v₀ z) hr (fun w hw ↦ ?_) y₁ h1
      have hd := ((hcFn_c2 v₀ w (by simpa using hr) hw).differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hd.comp_hasDerivAt w ((hasDerivAt_const w v₀).prodMk (hasDerivAt_id w))
      have hzero : partial2Ux cFn v₀ w = 0 := (hcFn_derivs v₀ w (by simpa using hr) hw).2
      rw [partial2Ux_apply] at hzero
      have hderiv : deriv (fun z ↦ cFn v₀ z) w =
          fderiv ℝ (fun p : ℝ × ℝ ↦ cFn p.1 p.2) (v₀, w) (0, 1) := by
        rw [← hcomp.deriv]; rfl
      rw [← hzero, hderiv]; exact hcomp
    rw [hstep1, hstep2]
  let a : ℝ := -cFn v₀ v₁
  let C : ℝ → ℝ → ℝ := fun y₀ y₁ ↦ F y₀ y₁ v₂ - a / v₂
  refine ⟨r, a, C, hr, fun y₀ y₁ h0 h1 ↦ ?_, fun y₀ y₁ y₂ h0 h1 h2 ↦ ?_⟩
  · have hproj : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ (p.1, p.2, v₂)) (y₀, y₁) :=
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
    have hF0 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (y₀, y₁, v₂) :=
      hF _ (hbox y₀ y₁ v₂ h0 h1 (by simpa using hr)).1
    exact (hF0.comp (y₀, y₁) hproj).sub contDiffAt_const
  · obtain ⟨hU', hy1, hy2⟩ := hbox y₀ y₁ y₂ h0 h1 h2
    refine ⟨hU', hy1, hy2, ?_⟩
    have hdiff : F y₀ y₁ y₂ - a / y₂ = F y₀ y₁ v₂ - a / v₂ := by
      refine const_on_abs_lt_of_hasDerivAt_zero (f := fun w ↦ F y₀ y₁ w - a / w)
        hr (fun w hw ↦ ?_) y₂ h2
      obtain ⟨hUw, _, hw_ne⟩ := hbox y₀ y₁ w h0 h1 hw
      have hdF : HasDerivAt (fun z ↦ F y₀ y₁ z) (partialUxx F y₀ y₁ w) w := by
        have hd := ((hF _ hUw).differentiableAt (by norm_num)).hasFDerivAt
        have hcomp := hd.comp_hasDerivAt w
          ((hasDerivAt_const w y₀).prodMk ((hasDerivAt_const w y₁).prodMk (hasDerivAt_id w)))
        have heq : partialUxx F y₀ y₁ w =
            fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (y₀, y₁, w) (0, 0, 1) := by
          rw [partialUxx_apply, ← hcomp.deriv]; rfl
        rw [heq]; exact hcomp
      have hda : HasDerivAt (fun z ↦ a / z) (-a / w ^ 2) w :=
        ((hasDerivAt_const w a).div (hasDerivAt_id w) hw_ne).congr_deriv (by simp)
      refine (hdF.sub hda).congr_deriv ?_
      have hf2w : partialUxx F y₀ y₁ w = -a / w ^ 2 := by
        have hp := hf2_prod y₀ y₁ w h0 h1 hw
        have hc := hcFn_const y₀ y₁ h0 h1
        have hwa : w ^ 2 * partialUxx F y₀ y₁ w = -a := by
          dsimp [a, cFn] at hc ⊢
          rw [hp, hc]; ring
        rw [← hwa]; field_simp [hw_ne]
      rw [hf2w, sub_self]
    dsimp [C]; linarith

private theorem evalSecondOrder_split_jetPoly5_derivs {C : ℝ → ℝ → ℝ}
    {x₀ a y₀ y₁ y₂ v₃ : ℝ}
    (hC : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ C p.1 p.2) (y₀, y₁)) (hy₂ : y₂ ≠ 0) :
    let u := jetPoly5 x₀ y₀ y₁ y₂ v₃ 0 0
    let c₀ := partial2U C; let c₁ := partial2Ux C
    let c₀₀ := partial2U c₀; let c₀₁ := partial2Ux c₀; let c₁₁ := partial2Ux c₁
    let c₀₀₀ := partial2U c₀₀; let c₀₀₁ := partial2Ux c₀₀
    let c₀₁₁ := partial2Ux c₀₁; let c₁₁₁ := partial2Ux c₁₁
    let Fsplit : ℝ → ℝ := fun s ↦ a / iteratedDeriv 2 u s + C (u s) (deriv u s)
    deriv Fsplit x₀ = -a * v₃ / y₂ ^ 2 + (c₀ y₀ y₁ * y₁ + c₁ y₀ y₁ * y₂) ∧
    iteratedDeriv 2 Fsplit x₀ =
      2 * a * v₃ ^ 2 / y₂ ^ 3 +
        (c₀ y₀ y₁ * y₂ + c₀₀ y₀ y₁ * y₁ ^ 2 + 2 * c₀₁ y₀ y₁ * y₁ * y₂ +
          c₁ y₀ y₁ * v₃ + c₁₁ y₀ y₁ * y₂ ^ 2) ∧
    iteratedDeriv 3 Fsplit x₀ =
      -6 * a * v₃ ^ 3 / y₂ ^ 4 +
        (c₀ y₀ y₁ * v₃ + 3 * c₀₀ y₀ y₁ * y₁ * y₂ + c₀₀₀ y₀ y₁ * y₁ ^ 3 +
          3 * c₀₀₁ y₀ y₁ * y₁ ^ 2 * y₂ + 3 * c₀₁ y₀ y₁ * v₃ * y₁ + 3 * c₀₁ y₀ y₁ * y₂ ^ 2 +
          3 * c₀₁₁ y₀ y₁ * y₁ * y₂ ^ 2 + 3 * c₁₁ y₀ y₁ * v₃ * y₂ + c₁₁₁ y₀ y₁ * y₂ ^ 3) := by
  intro u c₀ c₁ c₀₀ c₀₁ c₁₁ c₀₀₀ c₀₀₁ c₀₁₁ c₁₁₁ Fsplit
  have hu_cont : ContDiff ℝ 5 u := contDiff_jetPoly5 x₀ y₀ y₁ y₂ v₃ 0 0
  have hd0 : ∀ s, HasDerivAt u (deriv u s) s := fun s ↦ by
    simpa using hasDerivAt_iteratedDeriv' 0 hu_cont (by norm_num) s
  have hd1 : ∀ s, HasDerivAt (deriv u) (iteratedDeriv 2 u s) s := fun s ↦ by
    simpa using hasDerivAt_iteratedDeriv' 1 hu_cont (by norm_num) s
  have hd2 : ∀ s, HasDerivAt (iteratedDeriv 2 u) v₃ s := fun s ↦ by
    have h : (fun t ↦ y₂ + v₃ * (t - x₀)) = iteratedDeriv 2 u :=
      funext fun t ↦ (iteratedDeriv_two_jetPoly5_eq x₀ y₀ y₁ y₂ v₃ t).symm
    rw [← h]
    have hlin := ((hasDerivAt_id s).sub_const x₀).const_mul v₃
    exact hasDerivAt_of_eq' ((hasDerivAt_const s y₂).add hlin) (fun _ ↦ rfl) (by ring)
  have hu0 : u x₀ = y₀ := jetPoly5_eval_self _ _ _ _ _ _ _
  have hu1 : deriv u x₀ = y₁ := deriv_jetPoly5_self _ _ _ _ _ _ _
  have hu2 : iteratedDeriv 2 u x₀ = y₂ := iteratedDeriv_two_jetPoly5_self _ _ _ _ _ _ _
  have hy2_ev : ∀ᶠ s in 𝓝 x₀, iteratedDeriv 2 u s ≠ 0 :=
    (hd2 x₀).continuousAt.eventually (isOpen_ne.mem_nhds (hu2 ▸ hy₂))
  have hγ_t : Tendsto (fun s ↦ (u s, deriv u s)) (𝓝 x₀) (𝓝 (y₀, y₁)) := by
    have h : ContinuousAt (fun s ↦ (u s, deriv u s)) x₀ :=
      (hu_cont.continuous.continuousAt).prodMk
        ((hu_cont.continuous_deriv (by norm_num)).continuousAt)
    have ht := h.tendsto
    rw [hu0, hu1] at ht
    exact ht
  have hC_ev : ∀ᶠ s in 𝓝 x₀,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ C p.1 p.2) (u s, deriv u s) :=
    hγ_t.eventually (hC.eventually (by simp))
  have hc0_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ c₀ p.1 p.2) (y₀, y₁) :=
    contDiffAt_partial2U (m := 2) hC
  have hc1_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ c₁ p.1 p.2) (y₀, y₁) :=
    contDiffAt_partial2Ux (m := 2) hC
  have hc00_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ c₀₀ p.1 p.2) (y₀, y₁) :=
    contDiffAt_partial2U (m := 1) hc0_c2
  have hc01_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ c₀₁ p.1 p.2) (y₀, y₁) :=
    contDiffAt_partial2Ux (m := 1) hc0_c2
  have hc11_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ c₁₁ p.1 p.2) (y₀, y₁) :=
    contDiffAt_partial2Ux (m := 1) hc1_c2
  have hc10_ev : (fun p : ℝ × ℝ ↦ partial2U c₁ p.1 p.2) =ᶠ[𝓝 (y₀, y₁)]
      fun p ↦ c₀₁ p.1 p.2 := by
    filter_upwards [hC.eventually (by simp)] with p hp
    exact partial2U_partial2Ux_comm (m := 1) hp
  have hc010_eq : partial2U c₀₁ y₀ y₁ = c₀₀₁ y₀ y₁ :=
    partial2U_partial2Ux_comm (m := 0) hc0_c2
  have hc110_eq : partial2U c₁₁ y₀ y₁ = c₀₁₁ y₀ y₁ := by
    rw [partial2U_partial2Ux_comm (m := 0) hc1_c2]
    have hline : (fun w ↦ partial2U c₁ y₀ w) =ᶠ[𝓝 y₁] fun w ↦ c₀₁ y₀ w :=
      (continuousAt_const.prodMk continuousAt_id).eventually hc10_ev
    rw [partial2Ux_apply, hline.deriv_eq, ← partial2Ux_apply]
  let d1_fn : ℝ → ℝ := fun s ↦
    -a * v₃ / iteratedDeriv 2 u s ^ 2 +
      (c₀ (u s) (deriv u s) * deriv u s + c₁ (u s) (deriv u s) * iteratedDeriv 2 u s)
  let d2_fn : ℝ → ℝ := fun s ↦
    2 * a * v₃ ^ 2 / iteratedDeriv 2 u s ^ 3 +
      (c₀ (u s) (deriv u s) * iteratedDeriv 2 u s +
        c₀₀ (u s) (deriv u s) * deriv u s ^ 2 +
        2 * c₀₁ (u s) (deriv u s) * deriv u s * iteratedDeriv 2 u s +
        c₁ (u s) (deriv u s) * v₃ +
        c₁₁ (u s) (deriv u s) * iteratedDeriv 2 u s ^ 2)
  have hd1_ev : ∀ᶠ s in 𝓝 x₀, HasDerivAt Fsplit (d1_fn s) s := by
    filter_upwards [hy2_ev, hC_ev] with s h2s hCs
    have ha := (hasDerivAt_const s a).div (hd2 s) h2s
    have hc := hasDerivAt_comp2 (hCs.differentiableAt (by norm_num)) (hd0 s) (hd1 s)
    refine hasDerivAt_of_eq' (ha.add hc) (fun _ ↦ rfl) ?_
    dsimp [d1_fn, c₀, c₁, Pi.add_apply]
    simp only [partial2U_apply, partial2Ux_apply]
    ring
  have hd2_ev : ∀ᶠ s in 𝓝 x₀, HasDerivAt d1_fn (d2_fn s) s := by
    filter_upwards [hy2_ev, hC_ev] with s h2s hCs
    have ha := (hasDerivAt_const s (-a * v₃)).div (hasDerivAt_sq'' (hd2 s)) (pow_ne_zero 2 h2s)
    have hmc0 := (hasDerivAt_comp2 ((contDiffAt_partial2U (m := 2) hCs).differentiableAt
      (by norm_num)) (hd0 s) (hd1 s)).mul (hd1 s)
    have hmc1 := (hasDerivAt_comp2 ((contDiffAt_partial2Ux (m := 2) hCs).differentiableAt
      (by norm_num)) (hd0 s) (hd1 s)).mul (hd2 s)
    refine hasDerivAt_of_eq' (ha.add (hmc0.add hmc1)) (fun _ ↦ rfl) ?_
    dsimp [d2_fn, Pi.add_apply]
    simp only [← partial2U_apply, ← partial2Ux_apply]
    rw [partial2U_partial2Ux_comm (m := 1) hCs]
    field_simp [h2s]; ring
  have hd_diff_x0 : ∀ G : ℝ → ℝ → ℝ,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ G p.1 p.2) (y₀, y₁) →
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ G p.1 p.2) (u x₀, deriv u x₀) := fun _ hG ↦ by
    rw [hu0, hu1]
    exact hG.differentiableAt one_ne_zero
  have ht0 := (hasDerivAt_const x₀ (2 * a * v₃ ^ 2)).div ((hd2 x₀).pow 3)
    (pow_ne_zero 3 (hu2 ▸ hy₂))
  have ht1 := (hasDerivAt_comp2 (hd_diff_x0 c₀ (hc0_c2.of_le (by norm_num)))
    (hd0 x₀) (hd1 x₀)).mul (hd2 x₀)
  have ht2 := (hasDerivAt_comp2 (hd_diff_x0 c₀₀ hc00_c1) (hd0 x₀) (hd1 x₀)).mul
    (hasDerivAt_sq'' (hd1 x₀))
  have ht3 := (((hasDerivAt_comp2 (hd_diff_x0 c₀₁ hc01_c1)
    (hd0 x₀) (hd1 x₀)).const_mul 2).mul (hd1 x₀)).mul (hd2 x₀)
  have ht4 := (hasDerivAt_comp2 (hd_diff_x0 c₁ (hc1_c2.of_le (by norm_num)))
    (hd0 x₀) (hd1 x₀)).mul_const v₃
  have ht5 := (hasDerivAt_comp2 (hd_diff_x0 c₁₁ hc11_c1) (hd0 x₀) (hd1 x₀)).mul
    (hasDerivAt_sq'' (hd2 x₀))
  have hd3_at' : HasDerivAt d2_fn _ x₀ :=
    hasDerivAt_of_eq' (ht0.add ((((ht1.add ht2).add ht3).add ht4).add ht5))
      (fun _ ↦ rfl) rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [(hd1_ev.self_of_nhds).deriv]; dsimp [d1_fn]; rw [hu0, hu1, hu2]
  · rw [iteratedDeriv_two_eq_of_eventually' hd1_ev (hd2_ev.self_of_nhds)]
    dsimp [d2_fn]; rw [hu0, hu1, hu2]
  · have hc10_eq : partial2U c₁ y₀ y₁ = c₀₁ y₀ y₁ := hc10_ev.self_of_nhds
    rw [iteratedDeriv_three_eq_of_eventually hd1_ev hd2_ev hd3_at']
    dsimp [Pi.add_apply]; rw [hu0, hu1, hu2]
    simp only [← partial2U_apply, ← partial2Ux_apply]
    rw [hc10_eq, hc010_eq, hc110_eq]
    field_simp [hy₂]; ring

/-- Non-existence of a second-order evolution equation admitting (4.1) as a Lie-Bäcklund symmetry
(`main.tex` lines 1065–1068): any function $F(v, v_x, v_{xx})$ that is locally $C^3$ on an open
jet domain $U$ and satisfies `IsLieBacklundSymmetryOn F sec4CounterExRHS U` must have
$\partial_{v_{xx}} F = 0$ at every regular point $(x_0, v_0, v_1, v_2) \in U$ ($v_1 \ne 0$,
$v_2 \ne 0$). -/
theorem sec4_no_second_order_equation_for_counterEx
    {U : Set (ℝ × ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (p.2.1, p.2.2.1, p.2.2.2))
    (hsym : IsLieBacklundSymmetryOn F sec4CounterExRHS U)
    {x₀ v₀ v₁ v₂ : ℝ} (hmem : (x₀, v₀, v₁, v₂) ∈ U) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    partialUxx F v₀ v₁ v₂ = 0 := by
  obtain ⟨r, a, C, hr, hC, hbox⟩ := counterEx_box_decomp hU hF hsym hmem hv₁ hv₂
  let c₀ := partial2U C; let c₁ := partial2Ux C
  let c₀₀ := partial2U c₀; let c₀₁ := partial2Ux c₀; let c₁₁ := partial2Ux c₁
  let c₀₀₀ := partial2U c₀₀; let c₀₀₁ := partial2Ux c₀₀
  let c₀₁₁ := partial2Ux c₀₁; let c₁₁₁ := partial2Ux c₁₁
  let splitRes (y₁ y₂ v₃ : ℝ) : ℝ :=
    6 * a * v₃ / (y₁ ^ 2 * y₂ ^ 3) + 6 * a / (y₁ ^ 3 * y₂) - 3 * c₀ v₀ y₁ * v₃ / y₂ ^ 3 -
      9 * c₀ v₀ y₁ / (y₁ * y₂) - 3 * c₀₀ v₀ y₁ * v₃ * y₁ ^ 2 / y₂ ^ 4 +
      c₀₀₀ v₀ y₁ * y₁ ^ 3 / y₂ ^ 3 + 3 * c₀₀₁ v₀ y₁ * y₁ ^ 2 / y₂ ^ 2 -
      3 * c₀₁ v₀ y₁ * v₃ * y₁ / y₂ ^ 3 - 3 * c₀₁ v₀ y₁ / y₂ +
      3 * c₀₁₁ v₀ y₁ * y₁ / y₂ - 3 * c₁₁ v₀ y₁ / y₁ + c₁₁₁ v₀ y₁
  have hres_split : ∀ y₁ y₂ v₃ : ℝ, |y₁ - v₁| < r → |y₂ - v₂| < r → splitRes y₁ y₂ v₃ = 0 := by
    intro y₁ y₂ v₃ h1 h2
    obtain ⟨hU', hy1, hy2, _⟩ := hbox v₀ y₁ y₂ (by simpa using hr) h1 h2
    let u := jetPoly5 x₀ v₀ y₁ y₂ v₃ 0 0
    have hvan : lieBacklundResidual F sec4CounterExRHS u x₀ = 0 :=
      (isLieBacklundSymmetryOn_iff _ _ _).mp hsym u (contDiff_jetPoly5 _ _ _ _ _ _ _) x₀
        (by simpa [u] using hU')
    have hu_cont : ContDiff ℝ 5 u := contDiff_jetPoly5 x₀ v₀ y₁ y₂ v₃ 0 0
    have hF_ev : evalSecondOrder F u =ᶠ[𝓝 x₀]
        fun s ↦ a / iteratedDeriv 2 u s + C (u s) (deriv u s) := by
      have hb0 : ∀ᶠ s in 𝓝 x₀, |u s - v₀| < r := by
        have h : u x₀ ∈ Metric.ball v₀ r := by
          dsimp [u]; rw [jetPoly5_eval_self]; exact Metric.mem_ball_self hr
        filter_upwards [(hu_cont.continuous.continuousAt).eventually
          (Metric.isOpen_ball.mem_nhds h)] with s hs
        simpa [Real.dist_eq] using hs
      have hb1 : ∀ᶠ s in 𝓝 x₀, |deriv u s - v₁| < r := by
        have h : deriv u x₀ ∈ Metric.ball v₁ r := by simpa [u, Real.dist_eq] using h1
        filter_upwards [((hu_cont.continuous_deriv (by norm_num)).continuousAt).eventually
          (Metric.isOpen_ball.mem_nhds h)] with s hs
        simpa [Real.dist_eq] using hs
      have hb2 : ∀ᶠ s in 𝓝 x₀, |iteratedDeriv 2 u s - v₂| < r := by
        have h : iteratedDeriv 2 u x₀ ∈ Metric.ball v₂ r := by simpa [u, Real.dist_eq] using h2
        filter_upwards [((hu_cont.continuous_iteratedDeriv 2 (by norm_num)).continuousAt).eventually
          (Metric.isOpen_ball.mem_nhds h)] with s hs
        simpa [Real.dist_eq] using hs
      filter_upwards [hb0, hb1, hb2] with s hs0 hs1 hs2
      rw [evalSecondOrder_apply]
      exact (hbox (u s) (deriv u s) (iteratedDeriv 2 u s) hs0 hs1 hs2).2.2.2
    have hF_parts : partialU F v₀ y₁ y₂ = c₀ v₀ y₁ ∧ partialUx F v₀ y₁ y₂ = c₁ v₀ y₁ ∧
        partialUxx F v₀ y₁ y₂ = -a / y₂ ^ 2 := by
      have he0 : (fun w ↦ F w y₁ y₂) =ᶠ[𝓝 v₀] fun w ↦ a / y₂ + C w y₁ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
        exact (hbox w y₁ y₂ (by simpa [Real.dist_eq] using hw) h1 h2).2.2.2
      have he1 : (fun w ↦ F v₀ w y₂) =ᶠ[𝓝 y₁] fun w ↦ a / y₂ + C v₀ w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using h1)] with w hw
        exact (hbox v₀ w y₂ (by simpa using hr) (by simpa [Real.dist_eq] using hw) h2).2.2.2
      have he2 : (fun w ↦ F v₀ y₁ w) =ᶠ[𝓝 y₂] fun w ↦ a / w + C v₀ y₁ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using h2)] with w hw
        exact (hbox v₀ y₁ w (by simpa using hr) h1 (by simpa [Real.dist_eq] using hw)).2.2.2
      refine ⟨by
          rw [partialU_apply, he0.deriv_eq, deriv_const_add]; dsimp [c₀]; rw [partial2U_apply],
        by
          rw [partialUx_apply, he1.deriv_eq, deriv_const_add]; dsimp [c₁]; rw [partial2Ux_apply],
        ?_⟩
      rw [partialUxx_apply, he2.deriv_eq]
      have hd := ((hasDerivAt_const y₂ a).div (hasDerivAt_id y₂) hy2).add_const (C v₀ y₁)
      exact (hasDerivAt_of_eq' hd (fun _ ↦ rfl) (by simp)).deriv
    obtain ⟨hp0, hp1, hp2, hp3⟩ := sec4CounterExRHS_partials (x₀ := x₀) (y₀ := v₀)
      (v₃ := v₃) hy1 hy2
    obtain ⟨he0, he1, he2⟩ := counterEx_evalThirdOrder_jetPoly5_derivs
      (x₀ := x₀) (y₀ := v₀) (v₃ := v₃) (v₄ := 0) hy1 hy2
    obtain ⟨hs1, hs2, hs3⟩ := evalSecondOrder_split_jetPoly5_derivs
      (x₀ := x₀) (a := a) (y₂ := y₂) (v₃ := v₃) (hC v₀ y₁ (by simpa using hr) h1) hy2
    simp only [u, lieBacklundResidual_apply, dtAlongFlow3_def, frechetDeriv2_apply,
      jetPoly5_eval_self, deriv_jetPoly5_self, iteratedDeriv_two_jetPoly5_self,
      iteratedDeriv_three_jetPoly5_self] at hvan
    rw [hp0, hp1, hp2, hp3, he0, he1, he2, hF_ev.deriv_eq, hs1, hF_ev.iteratedDeriv_eq 2, hs2,
      hF_ev.iteratedDeriv_eq 3, hs3, hF_parts.1, hF_parts.2.1, hF_parts.2.2] at hvan
    dsimp only [splitRes]; rw [← hvan]; field_simp [hy1, hy2]; ring
  have heqA_box : ∀ y₁ : ℝ, |y₁ - v₁| < r → y₁ ^ 3 * c₀₁ v₀ y₁ + y₁ ^ 2 * c₀ v₀ y₁ = 2 * a := by
    intro y₁ h1
    have h_line : ∀ y₂ : ℝ, |y₂ - v₂| < r →
        (c₀ v₀ y₁ * y₁ ^ 2 + c₀₁ v₀ y₁ * y₁ ^ 3 - 2 * a) * y₂ + c₀₀ v₀ y₁ * y₁ ^ 4 = 0 := by
      intro y₂ h2
      obtain ⟨_, hy1, hy2, _⟩ := hbox v₀ y₁ y₂ (by simpa using hr) h1 h2
      have hsub : splitRes y₁ y₂ 1 - splitRes y₁ y₂ 0 = 0 := by
        rw [hres_split y₁ y₂ 1 h1 h2, hres_split y₁ y₂ 0 h1 h2, sub_self]
      have hmul := congrArg (fun t ↦ t * (y₁ ^ 2 * y₂ ^ 4) / (-3)) hsub
      simp only [zero_mul, zero_div] at hmul
      calc (c₀ v₀ y₁ * y₁ ^ 2 + c₀₁ v₀ y₁ * y₁ ^ 3 - 2 * a) * y₂ + c₀₀ v₀ y₁ * y₁ ^ 4
          = (splitRes y₁ y₂ 1 - splitRes y₁ y₂ 0) * (y₁ ^ 2 * y₂ ^ 4) / (-3) := by
            dsimp only [splitRes]; field_simp [hy1, hy2]; ring
        _ = 0 := hmul
    have h_v2 := h_line v₂ (by simpa using hr)
    have h_v2h := h_line (v₂ + r / 2)
      (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)
    have hcoef := (mul_eq_zero.mp (by linarith :
      (c₀ v₀ y₁ * y₁ ^ 2 + c₀₁ v₀ y₁ * y₁ ^ 3 - 2 * a) * (r / 2) = 0)).resolve_right (by linarith)
    linarith
  have heqB : 6 * a - 9 * c₀ v₀ v₁ * v₁ ^ 2 - 3 * c₀₁ v₀ v₁ * v₁ ^ 3 +
      3 * c₀₁₁ v₀ v₁ * v₁ ^ 4 = 0 := by
    have hpoly : ∀ y₂ : ℝ, |y₂ - v₂| < r →
        c₀₀₀ v₀ v₁ * v₁ ^ 6 + (3 * c₀₀₁ v₀ v₁ * v₁ ^ 5) * y₂ +
          (6 * a - 9 * c₀ v₀ v₁ * v₁ ^ 2 - 3 * c₀₁ v₀ v₁ * v₁ ^ 3 +
            3 * c₀₁₁ v₀ v₁ * v₁ ^ 4) * y₂ ^ 2 +
          (-3 * c₁₁ v₀ v₁ * v₁ ^ 2 + c₁₁₁ v₀ v₁ * v₁ ^ 3) * y₂ ^ 3 = 0 := by
      intro y₂ h2
      obtain ⟨_, _, hy2, _⟩ := hbox v₀ v₁ y₂ (by simpa using hr) (by simpa using hr) h2
      have hmul := congrArg (fun t ↦ t * (v₁ ^ 3 * y₂ ^ 3))
        (hres_split v₁ y₂ 0 (by simpa using hr) h2)
      simp only [zero_mul] at hmul
      calc c₀₀₀ v₀ v₁ * v₁ ^ 6 + (3 * c₀₀₁ v₀ v₁ * v₁ ^ 5) * y₂ +
            (6 * a - 9 * c₀ v₀ v₁ * v₁ ^ 2 - 3 * c₀₁ v₀ v₁ * v₁ ^ 3 +
              3 * c₀₁₁ v₀ v₁ * v₁ ^ 4) * y₂ ^ 2 +
            (-3 * c₁₁ v₀ v₁ * v₁ ^ 2 + c₁₁₁ v₀ v₁ * v₁ ^ 3) * y₂ ^ 3
          = splitRes v₁ y₂ 0 * (v₁ ^ 3 * y₂ ^ 3) := by
            dsimp only [splitRes]; field_simp [hv₁, hy2]; ring
        _ = 0 := hmul
    let h := r / 4
    refine cubic_coeff2_eq_zero (by dsimp [h]; linarith) (hpoly v₂ (by simpa using hr))
      (hpoly (v₂ + h) (by dsimp [h]; rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))
      (hpoly (v₂ + 2 * h)
        (by dsimp [h]; rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))
      (hpoly (v₂ + 3 * h)
        (by dsimp [h]; rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith))
  have heqC : v₁ ^ 3 * c₀₁₁ v₀ v₁ + 4 * v₁ ^ 2 * c₀₁ v₀ v₁ + 2 * v₁ * c₀ v₀ v₁ = 0 := by
    have hCv : ContDiffAt ℝ 3 (fun p : ℝ × ℝ ↦ C p.1 p.2) (v₀, v₁) :=
      hC v₀ v₁ (by simpa using hr) (by simpa using hr)
    have hc0_c2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ c₀ p.1 p.2) (v₀, v₁) :=
      contDiffAt_partial2U (m := 2) hCv
    have hc01_c1 : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ c₀₁ p.1 p.2) (v₀, v₁) :=
      contDiffAt_partial2Ux (m := 1) hc0_c2
    have hd_c0 : HasDerivAt (fun y₁ ↦ c₀ v₀ y₁) (c₀₁ v₀ v₁) v₁ := by
      have hd := (hc0_c2.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hd.comp_hasDerivAt v₁ ((hasDerivAt_const v₁ v₀).prodMk (hasDerivAt_id v₁))
      have heq : c₀₁ v₀ v₁ = fderiv ℝ (fun p : ℝ × ℝ ↦ c₀ p.1 p.2) (v₀, v₁) (0, 1) := by
        dsimp [c₀₁]; rw [partial2Ux_apply, ← hcomp.deriv]; rfl
      rw [heq]; exact hcomp
    have hd_c01 : HasDerivAt (fun y₁ ↦ c₀₁ v₀ y₁) (c₀₁₁ v₀ v₁) v₁ := by
      have hd := (hc01_c1.differentiableAt one_ne_zero).hasFDerivAt
      have hcomp := hd.comp_hasDerivAt v₁ ((hasDerivAt_const v₁ v₀).prodMk (hasDerivAt_id v₁))
      have heq : c₀₁₁ v₀ v₁ = fderiv ℝ (fun p : ℝ × ℝ ↦ c₀₁ p.1 p.2) (v₀, v₁) (0, 1) := by
        dsimp [c₀₁₁]; rw [partial2Ux_apply, ← hcomp.deriv]; rfl
      rw [heq]; exact hcomp
    have hd_tot : HasDerivAt (fun y₁ ↦ y₁ ^ 3 * c₀₁ v₀ y₁ + y₁ ^ 2 * c₀ v₀ y₁)
        (v₁ ^ 3 * c₀₁₁ v₀ v₁ + 4 * v₁ ^ 2 * c₀₁ v₀ v₁ + 2 * v₁ * c₀ v₀ v₁) v₁ := by
      have h1 := ((hasDerivAt_id v₁).pow 3).mul hd_c01
      have h2 := (hasDerivAt_sq'' (hasDerivAt_id v₁)).mul hd_c0
      refine hasDerivAt_of_eq' (h1.add h2) (fun _ ↦ rfl) ?_
      dsimp [Pi.add_apply]; ring
    have hev : (fun y₁ ↦ y₁ ^ 3 * c₀₁ v₀ y₁ + y₁ ^ 2 * c₀ v₀ y₁) =ᶠ[𝓝 v₁] fun _ ↦ 2 * a := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with y₁ hy₁
      exact heqA_box y₁ (by simpa [Real.dist_eq] using hy₁)
    rw [← hd_tot.deriv, hev.deriv_eq, deriv_const]
  have heqA := heqA_box v₁ (by simpa using hr)
  have ha0 : a = 0 := by
    have h6a : 6 * a = 15 * (v₁ ^ 3 * c₀₁ v₀ v₁ + v₁ ^ 2 * c₀ v₀ v₁) +
        (6 * a - 9 * c₀ v₀ v₁ * v₁ ^ 2 - 3 * c₀₁ v₀ v₁ * v₁ ^ 3 + 3 * c₀₁₁ v₀ v₁ * v₁ ^ 4) -
        3 * v₁ * (v₁ ^ 3 * c₀₁₁ v₀ v₁ + 4 * v₁ ^ 2 * c₀₁ v₀ v₁ + 2 * v₁ * c₀ v₀ v₁) := by ring
    rw [heqA, heqB, heqC] at h6a
    linarith
  have hev_F : (fun w ↦ F v₀ v₁ w) =ᶠ[𝓝 v₂] fun _ ↦ C v₀ v₁ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
    have h := (hbox v₀ v₁ w (by simpa using hr) (by simpa using hr)
      (by simpa [Real.dist_eq] using hw)).2.2.2
    rw [ha0, zero_div, zero_add] at h
    exact h
  rw [partialUxx_apply, hev_F.deriv_eq, deriv_const]

/-- No locally-$C^3$ non-degenerate second-order evolution equation $v_t = F(v, v_x, v_{xx})$
(with $\partial_{v_{xx}} F \ne 0$ at some regular point $(x, v, v_x, v_{xx}) \in U$, $v_x \ne 0$,
$v_{xx} \ne 0$) admits (4.1) as a third-order Lie-Bäcklund symmetry generator (`main.tex` lines
1065–1068). -/
theorem sec4_no_nondegenerate_second_order_equation_for_counterEx
    {U : Set (ℝ × ℝ × ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2) (p.2.1, p.2.2.1, p.2.2.2))
    (hnondeg : ∃ p ∈ U, p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 ∧ partialUxx F p.2.1 p.2.2.1 p.2.2.2 ≠ 0) :
    ¬ IsLieBacklundSymmetryOn F sec4CounterExRHS U := by
  rintro hsym
  obtain ⟨⟨x₀, v₀, v₁, v₂⟩, hmem, hv₁, hv₂, hne⟩ := hnondeg
  exact hne (sec4_no_second_order_equation_for_counterEx hU hF hsym hmem hv₁ hv₂)

/-- Non-vacuity witness on a genuine Proposition 1 Möbius-rational equation:
$F(v, v_x, v_{xx}) = -v_x^2 / v_{xx}$ has a pole along $v_{xx} = 0$, is locally $C^3$ on the open
regular jet domain $U = \{p \mid p.2.2.1 \ne 0 \land p.2.2.2 \ne 0\}$, satisfies
$\partial_{v_{xx}} F(1, 1, 1) = 1 \ne 0$, and therefore cannot admit (4.1) as a Lie-Bäcklund
symmetry on $U$. -/
theorem sec4_no_second_order_equation_rational_witness :
    let U : Set (ℝ × ℝ × ℝ × ℝ) := {p | p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0}
    let F : ℝ → ℝ → ℝ → ℝ := fun _ v₁ v₂ ↦ -v₁ ^ 2 / v₂
    IsOpen U ∧ (1, 1, 1, 1) ∈ U ∧
      (∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
        (p.2.1, p.2.2.1, p.2.2.2)) ∧
      partialUxx F 1 1 1 ≠ 0 ∧
      ¬ IsLieBacklundSymmetryOn F sec4CounterExRHS U := by
  intro U F
  have hU : IsOpen U :=
    (isOpen_ne.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter
      (isOpen_ne.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hmem : (1, 1, 1, 1) ∈ U := ⟨one_ne_zero, one_ne_zero⟩
  have hF : ∀ p ∈ U, ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ F q.1 q.2.1 q.2.2)
      (p.2.1, p.2.2.1, p.2.2.2) := by
    intro p hp
    have hq1 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.1) (p.2.1, p.2.2.1, p.2.2.2) :=
      contDiffAt_fst.comp _ contDiffAt_snd
    have hq2 : ContDiffAt ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ q.2.2) (p.2.1, p.2.2.1, p.2.2.2) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    exact (hq1.pow 2).neg.div hq2 hp.2
  have hderiv : partialUxx F 1 1 1 = 1 := by
    rw [partialUxx_apply]
    have hd := (hasDerivAt_const (1 : ℝ) (-1 : ℝ)).div (hasDerivAt_id (1 : ℝ)) one_ne_zero
    exact (hasDerivAt_of_eq' hd (fun s ↦ by dsimp [F]; ring) (by norm_num)).deriv
  have hne : partialUxx F 1 1 1 ≠ 0 := by rw [hderiv]; exact one_ne_zero
  exact ⟨hU, hmem, hF, hne, sec4_no_nondegenerate_second_order_equation_for_counterEx hU hF
    ⟨(1, 1, 1, 1), hmem, one_ne_zero, one_ne_zero, hne⟩⟩

/-! ### Non-linkable third-order equation (`main.tex` lines 1069–1073) -/

/-- Right-hand side of the non-linkable third-order fully-nonlinear symmetry-integrable equation
$u_t = \frac{4 u_x^5}{(2 b u_x^2 - 2 u_x u_{xxx} + 3 u_{xx}^2)^2}$ (`main.tex` line 1071). -/
noncomputable def sec4NonLinkableThirdOrderRHS (b : ℝ) (_x _u₀ u₁ u₂ u₃ : ℝ) : ℝ :=
  4 * u₁ ^ 5 / (2 * b * u₁ ^ 2 - 2 * u₁ * u₃ + 3 * u₂ ^ 2) ^ 2

theorem sec4NonLinkableThirdOrderRHS_def (b : ℝ) :
    sec4NonLinkableThirdOrderRHS b =
      fun _x _u₀ u₁ u₂ u₃ ↦ 4 * u₁ ^ 5 / (2 * b * u₁ ^ 2 - 2 * u₁ * u₃ + 3 * u₂ ^ 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem sec4NonLinkableThirdOrderRHS_apply (b x u₀ u₁ u₂ u₃ : ℝ) :
    sec4NonLinkableThirdOrderRHS b x u₀ u₁ u₂ u₃ =
      4 * u₁ ^ 5 / (2 * b * u₁ ^ 2 - 2 * u₁ * u₃ + 3 * u₂ ^ 2) ^ 2 := by
  rfl

end Papers.arxiv_2406_07425
