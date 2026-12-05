module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.ExactEntropySolutions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Half N-Wave and N-Wave Exact Entropy Solutions for Inviscid Burgers (Examples 4–5)

This module formalizes the Half N-Wave and N-Wave analytical benchmark test cases for the
one-dimensional inviscid Burgers equation $\partial_t u + \partial_x(u^2 / 2) = 0$ and its
Hamilton–Jacobi primitive $\partial_t Y + (\partial_x Y)^2 / 2 = 0$ studied in Kouskiya and
Acharya (`arXiv:2401.08814`, under standard Lean axioms); Examples 1–3 are formalized in
`Papers.arxiv_2401_08814.ExactEntropySolutions`:

4. **Half N-Wave**: triangular initial pulse $(x_0, l_0, h_0)$ with ODE $dl/dt = h(t)/2$,
   triangular area conservation, spatial integral conservation $\int_{x_l}^{x_r} u = h_0 l_0 / 2$,
   Rankine–Hugoniot and strict Lax shock admissibility, and $(1/4, 1/4, 2)$ specialization.
5. **N-Wave**: linear ramp on $(1/4, 3/4)$, exact characteristic focusing at $(1/2, 1/(4 h_0))$,
   three-region exact solution for $h_0 = 2$ with standing Lax shock at $x = 1/2$ ($t > 1/8$),
   globally continuous potential $Y(x, t)$ across $(1/2, 1/8)$, zero spatial mean, and $1/(4 t)$
   amplitude decay.

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v1`).
- `\label{sec:Burgers_halfwave}`, `\label{eq:halfwave_ex_Y}`: `halfNWaveL`, `halfNWaveX`,
  `halfNWaveH`, `halfNWaveU0`, `halfNWaveU`, `halfNWaveY`, `halfNWave_ode_area_and_shock`,
  `halfNWave_integral_conserved`, `halfNWave_pde_and_potential`,
  `halfNWave_benchmark_specialization`.
- `\label{sec:burgers_N-wave}`,
  `\label{eq:Nwave_ex_Y}`: `nWaveU0`, `nWaveCharRay`, `nWaveCharacteristic_collision`,
  `nWaveRegionI`, `nWaveRegionII`, `nWaveRegionIII`, `nWaveU`, `nWaveY0`, `nWaveY`,
  `nWaveU_initial_symm_and_zero_mean`, `nWaveU_standing_shock_and_decay`,
  `continuousOn_nWaveY_and_boundary`, `nWave_pde_and_potential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology Interval

private lemma continuousOn_of_cover_closed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s A B : Set X} {f : X → Y} (hsub : s ⊆ A ∪ B)
    (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f (s ∩ A)) (hfB : ContinuousOn f (s ∩ B)) :
    ContinuousOn f s := by
  have hpiece : ∀ {C : Set X}, IsClosed C → ContinuousOn f (s ∩ C) →
      ∀ x ∈ s, ContinuousWithinAt f (s ∩ C) x := fun {C} hC hfC x hx ↦ by
    by_cases hxC : x ∈ C
    · exact hfC x ⟨hx, hxC⟩
    · have hmem : (∅ : Set X) ∈ 𝓝[s ∩ C] x := by
        rw [show (∅ : Set X) = (s ∩ C) ∩ Cᶜ by ext y; simp]
        exact Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (hC.isOpen_compl.mem_nhds hxC))
      rw [ContinuousWithinAt, Filter.empty_mem_iff_bot.mp hmem]; exact tendsto_bot
  intro x hx
  exact ((hpiece hA hfA x hx).union (hpiece hB hfB x hx)).mono fun y hy ↦
    (hsub hy).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)

private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_const_div_affine {a b c t : ℝ} (hne : a * t + b ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ c / (a * s + b)) (-(c * a) / (a * t + b) ^ 2) t :=
  ((hasDerivAt_const t c).div (hasDerivAt_affine a b t) hne).congr_deriv (by ring)

private lemma hasDerivAt_sq_sub_div (c d x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2 / d) (2 * (x - c) / d) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) ^ 2) (2 * (x - c)) x := by
    have h0 := ((hasDerivAt_id' x).sub_const c).pow 2
    exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
      (by norm_num)
  exact h1.div_const d

private lemma burgers_of_eqOn_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {u v : ℝ × ℝ → ℝ} (huv : ∀ p ∈ D, u p = v p)
    (hv : ∀ x t, (x, t) ∈ D →
      ∃ ut ux : ℝ, HasDerivAt (fun s ↦ v (x, s)) ut t ∧
        HasDerivAt (fun y ↦ v (y, t)) ux x ∧ ut + v (x, t) * ux = 0) :
    IsClassicalInviscidBurgersRegion D u :=
  isClassicalInviscidBurgersRegion_iff.mpr fun x t hxt ↦ by
  obtain ⟨ut, ux, hvt, hvx, hpde⟩ := hv x t hxt
  have hnhd : D ∈ 𝓝 (x, t) := hD.mem_nhds hxt
  have hut := hvt.congr_of_eventuallyEq <| eventually_of_mem
    ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnhd)
    fun s hs ↦ huv (x, s) hs
  have hux := hvx.congr_of_eventuallyEq <| eventually_of_mem
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnhd)
    fun y hy ↦ huv (y, t) hy
  have hf : HasDerivAt TauCeti.PDE.burgersFlux (u (x, t)) (u (x, t)) := by
    have hfd := (TauCeti.PDE.differentiable_burgersFlux (u (x, t))).hasDerivAt
    rwa [TauCeti.PDE.deriv_burgersFlux] at hfd
  have hfx : HasDerivAt (fun y ↦ TauCeti.PDE.burgersFlux (u (y, t))) (u (x, t) * ux) x :=
    hf.comp x hux
  refine ⟨hut.differentiableAt, hfx.differentiableAt, ?_⟩
  rw [partialT_apply, partialX_apply, hut.deriv, hfx.deriv, huv (x, t) hxt]
  exact hpde

private lemma burgers_of_const_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {u : ℝ × ℝ → ℝ} (c : ℝ) (hc : ∀ p ∈ D, u p = c) :
    IsClassicalInviscidBurgersRegion D u :=
  burgers_of_eqOn_open hD (v := fun _ ↦ c) hc fun x t _ ↦
    ⟨0, 0, hasDerivAt_const t c, hasDerivAt_const x c, by ring⟩

private lemma hj_of_eqOn_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {Y W u : ℝ × ℝ → ℝ} (hYW : ∀ p ∈ D, Y p = W p)
    (hW : ∀ x t, (x, t) ∈ D →
      ∃ Wt : ℝ, HasDerivAt (fun s ↦ W (x, s)) Wt t ∧
        HasDerivAt (fun y ↦ W (y, t)) (u (x, t)) x ∧
        Wt + TauCeti.PDE.burgersFlux (u (x, t)) = 0) :
    (∀ x t, (x, t) ∈ D → partialX Y x t = u (x, t)) ∧ IsClassicalInviscidBurgersHJRegion D Y := by
  have hderiv : ∀ x t, (x, t) ∈ D →
      ∃ Wt : ℝ, HasDerivAt (fun s ↦ Y (x, s)) Wt t ∧
        HasDerivAt (fun y ↦ Y (y, t)) (u (x, t)) x ∧
        Wt + TauCeti.PDE.burgersFlux (u (x, t)) = 0 := fun x t hxt ↦ by
    obtain ⟨Wt, hWt, hWx, hpde⟩ := hW x t hxt
    have hnhd : D ∈ 𝓝 (x, t) := hD.mem_nhds hxt
    exact ⟨Wt, hWt.congr_of_eventuallyEq <| eventually_of_mem
        ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hnhd)
        fun s hs ↦ hYW (x, s) hs,
      hWx.congr_of_eventuallyEq <| eventually_of_mem
        ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hnhd)
        fun y hy ↦ hYW (y, t) hy, hpde⟩
  exact ⟨fun x t hxt ↦ by obtain ⟨_, _, hYx, _⟩ := hderiv x t hxt; rw [partialX_apply, hYx.deriv],
    isClassicalInviscidBurgersHJRegion_iff.mpr fun x t hxt ↦ by
      obtain ⟨_, hYt, hYx, hpde⟩ := hderiv x t hxt
      refine ⟨hYt.differentiableAt, hYx.differentiableAt, ?_⟩
      rw [partialT_apply, partialX_apply, hYt.deriv, hYx.deriv]; exact hpde⟩

private lemma hj_of_affine_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {Y u : ℝ × ℝ → ℝ} (a c : ℝ) (hY : ∀ p ∈ D, Y p = a * p.1 - (a ^ 2 / 2) * p.2 + c)
    (hu : ∀ p ∈ D, u p = a) :
    (∀ x t, (x, t) ∈ D → partialX Y x t = u (x, t)) ∧ IsClassicalInviscidBurgersHJRegion D Y :=
  hj_of_eqOn_open hD (W := fun p ↦ a * p.1 - (a ^ 2 / 2) * p.2 + c) hY fun x t hxt ↦
    ⟨-(a ^ 2 / 2), (hasDerivAt_affine (-(a ^ 2 / 2)) (a * x + c) t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by ring),
      by rw [hu (x, t) hxt]; exact (hasDerivAt_affine a (-(a ^ 2 / 2) * t + c)
          x).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring),
      by rw [hu (x, t) hxt, TauCeti.PDE.burgersFlux_apply]; ring⟩

private lemma burgers_and_hj_of_ramp_open {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    {u Y : ℝ × ℝ → ℝ} (a b c d : ℝ) (hden : ∀ p ∈ D, a * p.2 + b ≠ 0)
    (hu : ∀ p ∈ D, u p = a * (p.1 - c) / (a * p.2 + b))
    (hY : ∀ p ∈ D, Y p = a * (p.1 - c) ^ 2 / (2 * (a * p.2 + b)) + d) :
    IsClassicalInviscidBurgersRegion D u ∧
    (∀ x t, (x, t) ∈ D → partialX Y x t = u (x, t)) ∧
    IsClassicalInviscidBurgersHJRegion D Y := by
  have hB : IsClassicalInviscidBurgersRegion D u :=
    burgers_of_eqOn_open hD (v := fun p ↦ a * (p.1 - c) / (a * p.2 + b)) hu fun x t hxt ↦ by
      have hd := hden (x, t) hxt
      refine ⟨-(a * (x - c) * a) / (a * t + b) ^ 2, a / (a * t + b),
        hasDerivAt_const_div_affine (a := a) (b := b) (c := a * (x - c)) hd,
        (hasDerivAt_affine (a / (a * t + b)) (-(a * c) / (a * t + b)) x).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ by ring),
        by field_simp [hd]; ring⟩
  have hHJ := hj_of_eqOn_open hD (W := fun p ↦ a * (p.1 - c) ^ 2 / (2 * (a * p.2 + b)) + d)
    (u := u) hY fun x t hxt ↦ by
      have hd := hden (x, t) hxt
      have hd2 : (2 * a) * t + 2 * b ≠ 0 := by intro h0; apply hd; linarith
      rw [hu (x, t) hxt]
      refine ⟨-(a ^ 2 * (x - c) ^ 2) / (2 * (a * t + b) ^ 2), ?_, ?_, ?_⟩
      · have hdt := (hasDerivAt_const_div_affine (a := 2 * a) (b := 2 * b)
          (c := a * (x - c) ^ 2) (t := t) hd2).add_const d
        exact (hdt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv
          (by field_simp [hd])
      · have hdx := ((hasDerivAt_sq_sub_div c (2 * (a * t + b)) x).const_mul a).add_const d
        exact (hdx.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv
          (by field_simp [hd])
      · rw [TauCeti.PDE.burgersFlux_apply]; field_simp [hd]; ring
  exact ⟨hB, hHJ.1, hHJ.2⟩

/-! ### Example 4: Half N-Wave -/

section HalfNWaveExample

/-- Time-dependent base length $l(t) = \sqrt{h_0 l_0 t + l_0^2}$ of the Half N-Wave triangle. -/
def halfNWaveL (l0 h0 t : ℝ) : ℝ := Real.sqrt (h0 * l0 * t + l0 ^ 2)
/-- Definitional expansion of `halfNWaveL`. -/
theorem halfNWaveL_def (l0 h0 : ℝ) :
    halfNWaveL l0 h0 = fun t ↦ Real.sqrt (h0 * l0 * t + l0 ^ 2) := (rfl)
/-- Pointwise evaluation of `halfNWaveL`. -/
@[simp, grind =] theorem halfNWaveL_apply (l0 h0 t : ℝ) :
    halfNWaveL l0 h0 t = Real.sqrt (h0 * l0 * t + l0 ^ 2) := (rfl)

/-- Shock front position $X(t) = x_0 + l(t)$ for the Half N-Wave benchmark. -/
def halfNWaveX (x0 l0 h0 t : ℝ) : ℝ := x0 + halfNWaveL l0 h0 t
/-- Definitional expansion of `halfNWaveX`. -/
theorem halfNWaveX_def (x0 l0 h0 : ℝ) :
    halfNWaveX x0 l0 h0 = fun t ↦ x0 + halfNWaveL l0 h0 t := (rfl)
/-- Pointwise evaluation of `halfNWaveX`. -/
@[simp, grind =] theorem halfNWaveX_apply (x0 l0 h0 t : ℝ) :
    halfNWaveX x0 l0 h0 t = x0 + halfNWaveL l0 h0 t := (rfl)

/-- Shock height $h(t) = h_0 l_0 / l(t)$ for the Half N-Wave benchmark. -/
def halfNWaveH (l0 h0 t : ℝ) : ℝ := h0 * l0 / halfNWaveL l0 h0 t
/-- Definitional expansion of `halfNWaveH`. -/
theorem halfNWaveH_def (l0 h0 : ℝ) :
    halfNWaveH l0 h0 = fun t ↦ h0 * l0 / halfNWaveL l0 h0 t := (rfl)
/-- Pointwise evaluation of `halfNWaveH`. -/
@[simp, grind =] theorem halfNWaveH_apply (l0 h0 t : ℝ) :
    halfNWaveH l0 h0 t = h0 * l0 / halfNWaveL l0 h0 t := (rfl)

/-- Triangular initial velocity profile $u_0(x)$ for the Half N-Wave benchmark. -/
def halfNWaveU0 (x0 l0 h0 x : ℝ) : ℝ :=
  if x < x0 then 0 else if x < x0 + l0 then (h0 / l0) * (x - x0) else 0
/-- Definitional expansion of `halfNWaveU0`. -/
theorem halfNWaveU0_def (x0 l0 h0 : ℝ) : halfNWaveU0 x0 l0 h0 =
    fun x ↦ if x < x0 then 0 else if x < x0 + l0 then (h0 / l0) * (x - x0) else 0 := (rfl)
/-- Pointwise evaluation of `halfNWaveU0`. -/
@[simp, grind =] theorem halfNWaveU0_apply (x0 l0 h0 x : ℝ) : halfNWaveU0 x0 l0 h0 x =
    if x < x0 then 0 else if x < x0 + l0 then (h0 / l0) * (x - x0) else 0 := (rfl)

/-- Exact entropy velocity solution $u(x, t)$ for the Half N-Wave benchmark. -/
def halfNWaveU (x0 l0 h0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < x0 then 0
  else if p.1 < halfNWaveX x0 l0 h0 p.2 then
    (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * (p.1 - x0) else 0
/-- Definitional expansion of `halfNWaveU`. -/
theorem halfNWaveU_def (x0 l0 h0 : ℝ) : halfNWaveU x0 l0 h0 = fun p ↦
    if p.1 < x0 then 0
    else if p.1 < halfNWaveX x0 l0 h0 p.2 then
      (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * (p.1 - x0) else 0 := (rfl)
/-- Pointwise evaluation of `halfNWaveU`. -/
@[simp, grind =] theorem halfNWaveU_apply (x0 l0 h0 : ℝ) (p : ℝ × ℝ) : halfNWaveU x0 l0 h0 p =
    if p.1 < x0 then 0
    else if p.1 < halfNWaveX x0 l0 h0 p.2 then
      (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * (p.1 - x0) else 0 := (rfl)

/-- Exact continuous potential $Y(x, t)$ for the Half N-Wave benchmark. -/
def halfNWaveY (x0 l0 h0 : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 < x0 then 0
  else if p.1 < halfNWaveX x0 l0 h0 p.2 then
    (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * ((p.1 ^ 2 + x0 ^ 2) / 2 - x0 * p.1)
  else h0 * l0 / 2
/-- Definitional expansion of `halfNWaveY`. -/
theorem halfNWaveY_def (x0 l0 h0 : ℝ) : halfNWaveY x0 l0 h0 = fun p ↦
    if p.1 < x0 then 0
    else if p.1 < halfNWaveX x0 l0 h0 p.2 then
      (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * ((p.1 ^ 2 + x0 ^ 2) / 2 - x0 * p.1)
    else h0 * l0 / 2 := (rfl)
/-- Pointwise evaluation of `halfNWaveY`. -/
@[simp, grind =] theorem halfNWaveY_apply (x0 l0 h0 : ℝ) (p : ℝ × ℝ) : halfNWaveY x0 l0 h0 p =
    if p.1 < x0 then 0
    else if p.1 < halfNWaveX x0 l0 h0 p.2 then
      (halfNWaveH l0 h0 p.2 / halfNWaveL l0 h0 p.2) * ((p.1 ^ 2 + x0 ^ 2) / 2 - x0 * p.1)
    else h0 * l0 / 2 := (rfl)

/-- Positivity, square identity, slope reduction $h(t)/l(t) = h_0 / (h_0 t + l_0)$, initial values,
triangular area conservation, ODE $dl/dt = dX/dt = h(t)/2$, and Rankine–Hugoniot plus strict Lax
shock admissibility along $x = x_0 + l(t)$. -/
theorem halfNWave_ode_area_and_shock {x0 l0 h0 t : ℝ} (hl0 : 0 < l0) (hh0 : 0 < h0) (ht : 0 ≤ t) :
    0 < halfNWaveL l0 h0 t ∧
    (halfNWaveL l0 h0 t) ^ 2 = h0 * l0 * t + l0 ^ 2 ∧
    halfNWaveH l0 h0 t / halfNWaveL l0 h0 t = h0 / (h0 * t + l0) ∧
    halfNWaveL l0 h0 0 = l0 ∧ halfNWaveX x0 l0 h0 0 = x0 + l0 ∧ halfNWaveH l0 h0 0 = h0 ∧
    (1 / 2 : ℝ) * halfNWaveH l0 h0 t * halfNWaveL l0 h0 t = (1 / 2 : ℝ) * h0 * l0 ∧
    HasDerivAt (halfNWaveL l0 h0) (halfNWaveH l0 h0 t / 2) t ∧
    HasDerivAt (halfNWaveX x0 l0 h0) (halfNWaveH l0 h0 t / 2) t ∧
    MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux
      (halfNWaveH l0 h0 t / 2) (halfNWaveH l0 h0 t) 0 ∧
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux (halfNWaveH l0 h0 t) 0 := by
  have hrad : 0 < h0 * l0 * t + l0 ^ 2 := by positivity
  have hLpos : 0 < halfNWaveL l0 h0 t := Real.sqrt_pos.mpr hrad
  have hLsq : (halfNWaveL l0 h0 t) ^ 2 = h0 * l0 * t + l0 ^ 2 := Real.sq_sqrt hrad.le
  have hHpos : 0 < halfNWaveH l0 h0 t := div_pos (mul_pos hh0 hl0) hLpos
  have hdL : HasDerivAt (halfNWaveL l0 h0) (halfNWaveH l0 h0 t / 2) t :=
    ((hasDerivAt_affine (h0 * l0) (l0 ^ 2) t).sqrt hrad.ne').congr_deriv
      (by rw [halfNWaveH_apply, halfNWaveL_apply]; ring)
  have hshock := (burgers_rankineHugoniot_and_strictLaxShock_iff
    (halfNWaveH l0 h0 t / 2) (halfNWaveH l0 h0 t) 0).mpr ⟨by ring, hHpos⟩
  refine ⟨hLpos, hLsq, ?_,
    by rw [halfNWaveL_apply, mul_zero, zero_add, Real.sqrt_sq hl0.le],
    by rw [halfNWaveX_apply, halfNWaveL_apply, mul_zero, zero_add, Real.sqrt_sq hl0.le],
    by rw [halfNWaveH_apply, halfNWaveL_apply, mul_zero, zero_add, Real.sqrt_sq hl0.le,
      mul_div_cancel_right₀ _ hl0.ne'],
    by rw [halfNWaveH_apply]; field_simp [hLpos.ne'],
    hdL, by simpa only [halfNWaveX_def] using hdL.const_add x0, hshock.1, hshock.2⟩
  rw [halfNWaveH_apply, div_div, ← sq, hLsq]
  have hden : h0 * t + l0 ≠ 0 := by positivity
  field_simp [hl0.ne', hden]

/-- Exact spatial integral conservation: for any $x_l \le x_0$ and $x_0 + l(t) \le x_r$,
$\int_{x_l}^{x_r} u(x, t) \, dx = \frac{1}{2} h_0 l_0$. -/
theorem halfNWave_integral_conserved {x0 l0 h0 t xl xr : ℝ}
    (hl0 : 0 < l0) (hh0 : 0 < h0) (ht : 0 ≤ t)
    (hxl : xl ≤ x0) (hxr : halfNWaveX x0 l0 h0 t ≤ xr) :
    (∫ x in xl..xr, halfNWaveU x0 l0 h0 (x, t)) = (1 / 2 : ℝ) * h0 * l0 := by
  have hprop := halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 ht
  have hLpos : 0 < halfNWaveL l0 h0 t := hprop.1
  set X : ℝ := halfNWaveX x0 l0 h0 t
  set m : ℝ := halfNWaveH l0 h0 t / halfNWaveL l0 h0 t
  have hle1 : x0 ≤ X := by simp only [X, halfNWaveX_apply]; linarith
  have hae1 : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc xl x0 → halfNWaveU x0 l0 h0 (x, t) = 0 := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ x0 by rw [ae_iff]; simp] with x hx hmem
    rw [uIoc_of_le hxl] at hmem
    rw [halfNWaveU_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_le_of_ne hmem.2 hx) h
  have hae2 : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc x0 X → halfNWaveU x0 l0 h0 (x, t) = m * (x - x0) := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ X by rw [ae_iff]; simp] with x hx hmem
    rw [uIoc_of_le hle1] at hmem; rw [halfNWaveU_apply]
    have hltX : x < halfNWaveX x0 l0 h0 t := lt_of_le_of_ne hmem.2 hx
    simp only [not_lt.mpr hmem.1.le, hltX, ↓reduceIte, m]
  have hae3 : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc X xr → halfNWaveU x0 l0 h0 (x, t) = 0 := by
    refine Eventually.of_forall fun x hmem ↦ ?_
    rw [uIoc_of_le hxr] at hmem; rw [halfNWaveU_apply]
    have hnX : ¬ (x < halfNWaveX x0 l0 h0 t) := not_lt.mpr hmem.1.le
    simp only [show ¬ (x < x0) by linarith [hmem.1], hnX, ↓reduceIte]
  have hcongrInt : ∀ {a b : ℝ} {f g : ℝ → ℝ}, IntervalIntegrable g volume a b →
      (∀ᵐ x : ℝ ∂volume, x ∈ uIoc a b → f x = g x) → IntervalIntegrable f volume a b := by
    intro a b f g hg hfg
    refine hg.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    exact hfg.mono fun _ h hx ↦ (h hx).symm
  have hlinInt : IntervalIntegrable (fun x : ℝ ↦ m * (x - x0)) volume x0 X :=
    (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.intervalIntegrable
  have hint1 : IntervalIntegrable (fun x ↦ halfNWaveU x0 l0 h0 (x, t)) volume xl x0 :=
    hcongrInt (intervalIntegrable_const (c := (0 : ℝ))) hae1
  have hint2 : IntervalIntegrable (fun x ↦ halfNWaveU x0 l0 h0 (x, t)) volume x0 X :=
    hcongrInt hlinInt hae2
  have hint3 : IntervalIntegrable (fun x ↦ halfNWaveU x0 l0 h0 (x, t)) volume X xr :=
    hcongrInt (intervalIntegrable_const (c := (0 : ℝ))) hae3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3,
    ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_congr_ae hae2,
    intervalIntegral.integral_congr_ae hae3, intervalIntegral.integral_zero,
    intervalIntegral.integral_zero, zero_add, add_zero]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ m * ((x - x0) ^ 2 / 2)) (f' := fun x ↦ m * (x - x0)) (a := x0) (b := X)
    (fun x _ ↦ ((hasDerivAt_sq_sub_div x0 2 x).const_mul m).congr_deriv (by ring)) hlinInt
  rw [hftc, show X - x0 = halfNWaveL l0 h0 t by simp only [X, halfNWaveX_apply]; ring, sub_self]
  have harea := hprop.2.2.2.2.2.2.1
  have hlne : halfNWaveL l0 h0 t ≠ 0 := hLpos.ne'
  calc
    m * (halfNWaveL l0 h0 t ^ 2 / 2) - m * (0 ^ 2 / 2)
        = (1 / 2 : ℝ) * halfNWaveH l0 h0 t * halfNWaveL l0 h0 t := by
          dsimp only [m]; field_simp [hlne]; ring
    _ = (1 / 2 : ℝ) * h0 * l0 := harea

/-- Continuity of `halfNWaveY` on $\mathbb{R} \times [0, \infty)$, initial recovery,
$\partial_x Y = u$ off the shock front, and Burgers / Burgers–HJ PDEs on the three smooth
regions. -/
theorem halfNWave_pde_and_potential {x0 l0 h0 : ℝ} (hl0 : 0 < l0) (hh0 : 0 < h0) :
    (∀ x : ℝ, halfNWaveU x0 l0 h0 (x, 0) = halfNWaveU0 x0 l0 h0 x) ∧
    ContinuousOn (halfNWaveY x0 l0 h0) (Set.univ ×ˢ Set.Ici (0 : ℝ)) ∧
    IsClassicalInviscidBurgersRegion
      {p : ℝ × ℝ | 0 < p.2 ∧ p.1 ≠ x0 ∧ p.1 ≠ halfNWaveX x0 l0 h0 p.2} (halfNWaveU x0 l0 h0) ∧
    (∀ x t : ℝ, 0 < t → x ≠ x0 → x ≠ halfNWaveX x0 l0 h0 t →
      partialX (halfNWaveY x0 l0 h0) x t = halfNWaveU x0 l0 h0 (x, t)) ∧
    IsClassicalInviscidBurgersHJRegion
      {p : ℝ × ℝ | 0 < p.2 ∧ p.1 ≠ x0 ∧ p.1 ≠ halfNWaveX x0 l0 h0 p.2} (halfNWaveY x0 l0 h0) := by
  have hLcont : Continuous (fun p : ℝ × ℝ ↦ halfNWaveL l0 h0 p.2) :=
    Real.continuous_sqrt.comp ((continuous_const.mul continuous_snd).add continuous_const)
  have hYcont : ContinuousOn (halfNWaveY x0 l0 h0) (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
    have hclamp : ∀ p : ℝ × ℝ, 0 ≤ p.2 → halfNWaveY x0 l0 h0 p =
        (h0 / (2 * (h0 * p.2 + l0))) * (min (max (p.1 - x0) 0) (halfNWaveL l0 h0 p.2)) ^ 2 := by
      intro ⟨x, t⟩ ht
      have hprop := halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 ht
      have hden : h0 * t + l0 ≠ 0 := by positivity
      rw [halfNWaveY_apply, halfNWaveX_apply]
      split_ifs with h1 h2
      · rw [max_eq_right (by linarith : x - x0 ≤ 0), min_eq_left hprop.1.le]; ring
      · rw [max_eq_left (by linarith : 0 ≤ x - x0), min_eq_left (by linarith : x - x0 ≤ _),
          hprop.2.2.1]
        field_simp [hden]; ring
      · rw [max_eq_left (by linarith : 0 ≤ x - x0), min_eq_right (by linarith : _ ≤ x - x0),
          hprop.2.1]
        field_simp [hden]
    have hcl_cont : Continuous (fun p : ℝ × ℝ ↦
        (min (max (p.1 - x0) 0) (halfNWaveL l0 h0 p.2)) ^ 2) :=
      (((continuous_fst.sub continuous_const).max continuous_const).min hLcont).pow 2
    have hcoeff : ContinuousOn (fun p : ℝ × ℝ ↦ h0 / (2 * (h0 * p.2 + l0)))
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
      continuousOn_const.div
        (continuousOn_const.mul ((continuousOn_const.mul continuousOn_snd).add continuousOn_const))
        fun p hp ↦ by have ht0 : 0 ≤ p.2 := hp.2; positivity
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦
        (h0 / (2 * (h0 * p.2 + l0))) * (min (max (p.1 - x0) 0) (halfNWaveL l0 h0 p.2)) ^ 2)
        (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
      hcoeff.mul hcl_cont.continuousOn
    exact hc.congr fun p hp ↦ hclamp p hp.2
  have hcontX : Continuous (fun p : ℝ × ℝ ↦ halfNWaveX x0 l0 h0 p.2) := continuous_const.add hLcont
  have hO1 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < x0} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
  have hO2 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ x0 < p.1 ∧ p.1 < halfNWaveX x0 l0 h0 p.2} :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst hcontX))
  have hO3 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ halfNWaveX x0 l0 h0 p.2 < p.1} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt hcontX continuous_fst)
  have hR1 : IsClassicalInviscidBurgersRegion _ (halfNWaveU x0 l0 h0) ∧
      (∀ x t, (x, t) ∈ _ → partialX (halfNWaveY x0 l0 h0) x t = halfNWaveU x0 l0 h0 (x, t)) ∧
      IsClassicalInviscidBurgersHJRegion _ (halfNWaveY x0 l0 h0) :=
    let hHJ := hj_of_affine_open hO1 (Y := halfNWaveY x0 l0 h0) (u := halfNWaveU x0 l0 h0) 0 0
      (fun p hp ↦ by rw [halfNWaveY_apply]; simp only [hp.2, ↓reduceIte]; ring)
      (fun p hp ↦ by rw [halfNWaveU_apply]; simp only [hp.2, ↓reduceIte])
    ⟨burgers_of_const_open hO1 0 fun p hp ↦ by rw [halfNWaveU_apply]; simp only [hp.2, ↓reduceIte],
      hHJ.1, hHJ.2⟩
  have hR2 := burgers_and_hj_of_ramp_open hO2 (u := halfNWaveU x0 l0 h0) (Y := halfNWaveY x0 l0 h0)
    h0 l0 x0 0 (fun p hp ↦ by have ht0 : 0 < p.2 := hp.1; positivity)
    (fun p hp ↦ by
      rw [halfNWaveU_apply]
      simp only [show ¬ (p.1 < x0) by linarith [hp.2.1], hp.2.2, ↓reduceIte,
        (halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 hp.1.le).2.2.1]; ring)
    (fun p hp ↦ by
      have hden : h0 * p.2 + l0 ≠ 0 := by have ht0 : 0 < p.2 := hp.1; positivity
      rw [halfNWaveY_apply]
      simp only [show ¬ (p.1 < x0) by linarith [hp.2.1], hp.2.2, ↓reduceIte,
        (halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 hp.1.le).2.2.1]
      field_simp [hden]; ring)
  have hR3_u : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2 ∧ halfNWaveX x0 l0 h0 p.2 < p.1},
      halfNWaveU x0 l0 h0 p = 0 := fun p hp ↦ by
    have hLpos := (halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 hp.1.le).1
    have hXlt : x0 + halfNWaveL l0 h0 p.2 < p.1 := hp.2
    rw [halfNWaveU_apply]; simp only [show ¬ (p.1 < x0) by linarith, not_lt.mpr hp.2.le, ↓reduceIte]
  have hHJ3 := hj_of_affine_open hO3 (Y := halfNWaveY x0 l0 h0) (u := halfNWaveU x0 l0 h0)
    0 (h0 * l0 / 2)
    (fun p hp ↦ by
      have hLpos := (halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 hp.1.le).1
      have hXlt : x0 + halfNWaveL l0 h0 p.2 < p.1 := hp.2
      rw [halfNWaveY_apply]
      simp only [show ¬ (p.1 < x0) by linarith, not_lt.mpr hp.2.le, ↓reduceIte]; ring) hR3_u
  have hB3 := burgers_of_const_open hO3 0 hR3_u
  refine ⟨fun x ↦ ?_, hYcont, isClassicalInviscidBurgersRegion_iff.mpr fun x t h ↦ ?_,
    fun x t ht hx1 hx2 ↦ ?_, isClassicalInviscidBurgersHJRegion_iff.mpr fun x t h ↦ ?_⟩
  · have hp := halfNWave_ode_area_and_shock (x0 := x0) hl0 hh0 le_rfl
    rw [halfNWaveU_apply, halfNWaveU0_apply, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1]
  · rcases lt_or_gt_of_ne h.2.1 with h1 | h1
    · exact isClassicalInviscidBurgersRegion_iff.mp hR1.1 x t ⟨h.1, h1⟩
    · exact (lt_or_gt_of_ne h.2.2).elim
        (fun h2 ↦ isClassicalInviscidBurgersRegion_iff.mp hR2.1 x t ⟨h.1, h1, h2⟩)
        (fun h2 ↦ isClassicalInviscidBurgersRegion_iff.mp hB3 x t ⟨h.1, h2⟩)
  · rcases lt_or_gt_of_ne hx1 with h1 | h1
    · exact hR1.2.1 x t ⟨ht, h1⟩
    · exact (lt_or_gt_of_ne hx2).elim (fun h2 ↦ hR2.2.1 x t ⟨ht, h1, h2⟩)
        (fun h2 ↦ hHJ3.1 x t ⟨ht, h2⟩)
  · rcases lt_or_gt_of_ne h.2.1 with h1 | h1
    · exact isClassicalInviscidBurgersHJRegion_iff.mp hR1.2.2 x t ⟨h.1, h1⟩
    · exact (lt_or_gt_of_ne h.2.2).elim
        (fun h2 ↦ isClassicalInviscidBurgersHJRegion_iff.mp hR2.2.2 x t ⟨h.1, h1, h2⟩)
        (fun h2 ↦ isClassicalInviscidBurgersHJRegion_iff.mp hHJ3.2 x t ⟨h.1, h2⟩)

/-- Benchmark specialization $x_0 = 1/4$, $l_0 = 1/4$, $h_0 = 2$:
$l(t) = \sqrt{t/2 + 1/16}$ and conserved triangular area $1/4$. -/
theorem halfNWave_benchmark_specialization (t : ℝ) (ht : 0 ≤ t) :
    halfNWaveL (1 / 4) 2 t = Real.sqrt (t / 2 + 1 / 16) ∧
    (1 / 2 : ℝ) * halfNWaveH (1 / 4) 2 t * halfNWaveL (1 / 4) 2 t = 1 / 4 := by
  have hl0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hh0 : (0 : ℝ) < 2 := by norm_num
  have h := (halfNWave_ode_area_and_shock (x0 := 1 / 4) hl0 hh0 ht).2.2.2.2.2.2.1
  exact ⟨by rw [halfNWaveL_apply]; congr 1; ring, by linarith⟩

end HalfNWaveExample

/-! ### Example 5: N-Wave -/

section NWaveExample

/-- Initial velocity profile $u_0(x)$ for the N-Wave benchmark with height parameter $h_0$. -/
def nWaveU0 (h0 x : ℝ) : ℝ :=
  if x < 1 / 4 then 0 else if x < 3 / 4 then -4 * h0 * (x - 1 / 2) else 0
/-- Definitional expansion of `nWaveU0`. -/
theorem nWaveU0_def (h0 : ℝ) : nWaveU0 h0 =
    fun x ↦ if x < 1 / 4 then 0 else if x < 3 / 4 then -4 * h0 * (x - 1 / 2) else 0 := (rfl)
/-- Pointwise evaluation of `nWaveU0`. -/
@[simp, grind =] theorem nWaveU0_apply (h0 x : ℝ) : nWaveU0 h0 x =
    if x < 1 / 4 then 0 else if x < 3 / 4 then -4 * h0 * (x - 1 / 2) else 0 := (rfl)

/-- Characteristic ray $x = x_* + u_0(x_*) t$ emanating from $x_*$ at $t = 0$. -/
def nWaveCharRay (h0 xStar t : ℝ) : ℝ := xStar + nWaveU0 h0 xStar * t
/-- Definitional expansion of `nWaveCharRay`. -/
theorem nWaveCharRay_def (h0 xStar : ℝ) :
    nWaveCharRay h0 xStar = fun t ↦ xStar + nWaveU0 h0 xStar * t := (rfl)
/-- Pointwise evaluation of `nWaveCharRay`. -/
@[simp, grind =] theorem nWaveCharRay_apply (h0 xStar t : ℝ) :
    nWaveCharRay h0 xStar t = xStar + nWaveU0 h0 xStar * t := (rfl)

/-- Simultaneous characteristic focusing: for $h_0 > 0$ and distinct $x_1, x_2 \in (1/4, 3/4)$, the
characteristic rays meet at $(x_m, t_m)$ iff $(x_m, t_m) = (1/2, 1/(4 h_0))$. -/
theorem nWaveCharacteristic_collision {h0 x1 x2 xm tm : ℝ} (hh0 : 0 < h0)
    (hx1 : 1 / 4 < x1 ∧ x1 < 3 / 4) (hx2 : 1 / 4 < x2 ∧ x2 < 3 / 4) (hne : x1 ≠ x2) :
    (nWaveCharRay h0 x1 tm = xm ∧ nWaveCharRay h0 x2 tm = xm) ↔
      xm = 1 / 2 ∧ tm = 1 / (4 * h0) := by
  have hu1 : nWaveU0 h0 x1 = -4 * h0 * (x1 - 1 / 2) := by
    rw [nWaveU0_apply]; simp only [not_lt.mpr hx1.1.le, hx1.2, ↓reduceIte]
  have hu2 : nWaveU0 h0 x2 = -4 * h0 * (x2 - 1 / 2) := by
    rw [nWaveU0_apply]; simp only [not_lt.mpr hx2.1.le, hx2.2, ↓reduceIte]
  rw [nWaveCharRay_apply, nWaveCharRay_apply, hu1, hu2]
  have h4 : 4 * h0 ≠ 0 := by positivity
  constructor
  · rintro ⟨h1, h2⟩
    have hmul : (x1 - x2) * (1 - 4 * h0 * tm) = 0 := by linarith
    have htm_eq := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    have htm : tm = 1 / (4 * h0) := by field_simp [h4]; linarith
    refine ⟨?_, htm⟩
    rw [htm] at h1; field_simp [h4] at h1; linarith
  · rintro ⟨rfl, rfl⟩; constructor <;> field_simp [h4] <;> ring

/-- Region I of the $h_0 = 2$ N-Wave solution ($1/4 + 2 t \le x \le 3/4 - 2 t$). -/
def nWaveRegionI : Set (ℝ × ℝ) :=
  {p | 0 ≤ -2 * p.2 + p.1 - 1 / 4 ∧ 2 * p.2 + p.1 - 3 / 4 ≤ 0}
/-- Membership characterization for `nWaveRegionI`. -/
@[simp, grind =] theorem mem_nWaveRegionI {p : ℝ × ℝ} :
    p ∈ nWaveRegionI ↔ 0 ≤ -2 * p.2 + p.1 - 1 / 4 ∧ 2 * p.2 + p.1 - 3 / 4 ≤ 0 := (Iff.rfl)

/-- Region II of the $h_0 = 2$ N-Wave solution ($1/4 \le x < 1/2$, $x \le 1/4 + 2 t$). -/
def nWaveRegionII : Set (ℝ × ℝ) :=
  {p | (1 / 4 ≤ p.1 ∧ p.1 < 1 / 2) ∧ -2 * p.2 + p.1 - 1 / 4 ≤ 0}
/-- Membership characterization for `nWaveRegionII`. -/
@[simp, grind =] theorem mem_nWaveRegionII {p : ℝ × ℝ} :
    p ∈ nWaveRegionII ↔ (1 / 4 ≤ p.1 ∧ p.1 < 1 / 2) ∧ -2 * p.2 + p.1 - 1 / 4 ≤ 0 := (Iff.rfl)

/-- Region III of the $h_0 = 2$ N-Wave solution ($1/2 < x \le 3/4$, $3/4 - 2 t \le x$). -/
def nWaveRegionIII : Set (ℝ × ℝ) :=
  {p | (1 / 2 < p.1 ∧ p.1 ≤ 3 / 4) ∧ 0 ≤ 2 * p.2 + p.1 - 3 / 4}
/-- Membership characterization for `nWaveRegionIII`. -/
@[simp, grind =] theorem mem_nWaveRegionIII {p : ℝ × ℝ} :
    p ∈ nWaveRegionIII ↔ (1 / 2 < p.1 ∧ p.1 ≤ 3 / 4) ∧ 0 ≤ 2 * p.2 + p.1 - 3 / 4 := (Iff.rfl)

/-- Exact entropy velocity solution $u(x, t)$ for the $h_0 = 2$ N-Wave benchmark. -/
def nWaveU (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 / 8 then
    if p.1 < 1 / 4 then 0
    else if p.1 < 1 / 4 + 2 * p.2 then (p.1 - 1 / 4) / p.2
    else if p.1 < 3 / 4 - 2 * p.2 then 8 * (p.1 - 1 / 2) / (8 * p.2 - 1)
    else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0
  else
    if p.1 < 1 / 4 then 0 else if p.1 < 1 / 2 then (p.1 - 1 / 4) / p.2
    else if p.1 = 1 / 2 then 0 else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0
/-- Definitional expansion of `nWaveU`. -/
theorem nWaveU_def : nWaveU = fun p ↦
    if p.2 < 1 / 8 then
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 4 + 2 * p.2 then (p.1 - 1 / 4) / p.2
      else if p.1 < 3 / 4 - 2 * p.2 then 8 * (p.1 - 1 / 2) / (8 * p.2 - 1)
      else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0
    else
      if p.1 < 1 / 4 then 0 else if p.1 < 1 / 2 then (p.1 - 1 / 4) / p.2
      else if p.1 = 1 / 2 then 0 else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0 := (rfl)
/-- Pointwise evaluation of `nWaveU`. -/
@[simp, grind =] theorem nWaveU_apply (p : ℝ × ℝ) : nWaveU p =
    if p.2 < 1 / 8 then
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 4 + 2 * p.2 then (p.1 - 1 / 4) / p.2
      else if p.1 < 3 / 4 - 2 * p.2 then 8 * (p.1 - 1 / 2) / (8 * p.2 - 1)
      else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0
    else
      if p.1 < 1 / 4 then 0 else if p.1 < 1 / 2 then (p.1 - 1 / 4) / p.2
      else if p.1 = 1 / 2 then 0 else if p.1 < 3 / 4 then (p.1 - 3 / 4) / p.2 else 0 := (rfl)

/-- Initial Burgers–Hamilton–Jacobi potential $Y_0(x)$ for the N-Wave benchmark. -/
def nWaveY0 (h0 x : ℝ) : ℝ :=
  if x < 1 / 4 then 0 else if x < 3 / 4 then -2 * h0 * (x ^ 2 - x) - 3 * h0 / 8 else 0
/-- Definitional expansion of `nWaveY0`. -/
theorem nWaveY0_def (h0 : ℝ) : nWaveY0 h0 = fun x ↦
    if x < 1 / 4 then 0 else if x < 3 / 4 then -2 * h0 * (x ^ 2 - x) - 3 * h0 / 8 else 0 := (rfl)
/-- Pointwise evaluation of `nWaveY0`. -/
@[simp, grind =] theorem nWaveY0_apply (h0 x : ℝ) : nWaveY0 h0 x =
    if x < 1 / 4 then 0 else if x < 3 / 4 then -2 * h0 * (x ^ 2 - x) - 3 * h0 / 8 else 0 := (rfl)

/-- Exact continuous potential $Y(x, t)$ for the $h_0 = 2$ N-Wave benchmark on $t > 0$. -/
def nWaveY (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 / 8 then
    if p.1 < 1 / 4 then 0
    else if p.1 < 1 / 4 + 2 * p.2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
    else if p.1 < 3 / 4 - 2 * p.2 then
      4 * (p.1 ^ 2 - p.1) / (8 * p.2 - 1) + (8 * p.2 + 3) / (4 * (8 * p.2 - 1))
    else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0
  else
    if p.1 < 1 / 4 then 0
    else if p.1 < 1 / 2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
    else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0
/-- Definitional expansion of `nWaveY`. -/
theorem nWaveY_def : nWaveY = fun p ↦
    if p.2 < 1 / 8 then
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 4 + 2 * p.2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
      else if p.1 < 3 / 4 - 2 * p.2 then
        4 * (p.1 ^ 2 - p.1) / (8 * p.2 - 1) + (8 * p.2 + 3) / (4 * (8 * p.2 - 1))
      else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0
    else
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
      else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0 :=
  (rfl)
/-- Pointwise evaluation of `nWaveY`. -/
@[simp, grind =] theorem nWaveY_apply (p : ℝ × ℝ) : nWaveY p =
    if p.2 < 1 / 8 then
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 4 + 2 * p.2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
      else if p.1 < 3 / 4 - 2 * p.2 then
        4 * (p.1 ^ 2 - p.1) / (8 * p.2 - 1) + (8 * p.2 + 3) / (4 * (8 * p.2 - 1))
      else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0
    else
      if p.1 < 1 / 4 then 0
      else if p.1 < 1 / 2 then (2 * p.1 ^ 2 - p.1) / (4 * p.2) + 1 / (32 * p.2)
      else if p.1 < 3 / 4 then (2 * p.1 ^ 2 - 3 * p.1) / (4 * p.2) + 9 / (32 * p.2) else 0 :=
  (rfl)

/-- Initial value, odd symmetry $u(1 - x, t) = -u(x, t)$ away from interfaces, and zero spatial
mean $\int_0^1 u(x, t) \, dx = 0$ for every $t > 0$. -/
theorem nWaveU_initial_symm_and_zero_mean :
    (∀ x : ℝ, nWaveU (x, 0) = nWaveU0 2 x) ∧
    (∀ x t : ℝ, 0 < t → x ≠ 1 / 4 → x ≠ 3 / 4 → x ≠ 1 / 4 + 2 * t → x ≠ 3 / 4 - 2 * t →
      nWaveU (1 - x, t) = -nWaveU (x, t)) ∧
    (∀ t : ℝ, 0 < t → (∫ x in (0 : ℝ)..1, nWaveU (x, t)) = 0) := by
  have hsymm : ∀ x t : ℝ, 0 < t → x ≠ 1 / 4 → x ≠ 3 / 4 →
      x ≠ 1 / 4 + 2 * t → x ≠ 3 / 4 - 2 * t → nWaveU (1 - x, t) = -nWaveU (x, t) := by
    intro x t ht hx1 hx2 hx3 hx4
    rw [nWaveU_apply, nWaveU_apply]
    by_cases htm : t < 1 / 8
    · simp only [htm, ↓reduceIte]
      rcases lt_or_gt_of_ne hx1 with h1 | h1
      · simp only [show ¬ (1 - x < 1 / 4) by linarith, show ¬ (1 - x < 1 / 4 + 2 * t) by linarith,
          show ¬ (1 - x < 3 / 4 - 2 * t) by linarith, show ¬ (1 - x < 3 / 4) by linarith,
          h1, ↓reduceIte]; ring
      · rcases lt_or_gt_of_ne hx3 with h2 | h2
        · simp only [show ¬ (1 - x < 1 / 4) by linarith, show ¬ (1 - x < 1 / 4 + 2 * t) by linarith,
            show ¬ (1 - x < 3 / 4 - 2 * t) by linarith, show 1 - x < 3 / 4 by linarith,
            not_lt.mpr h1.le, h2, ↓reduceIte]; ring
        · rcases lt_or_gt_of_ne hx4 with h3 | h3
          · simp only [show ¬ (1 - x < 1 / 4) by linarith,
              show ¬ (1 - x < 1 / 4 + 2 * t) by linarith, show 1 - x < 3 / 4 - 2 * t by linarith,
              not_lt.mpr h1.le, not_lt.mpr h2.le, h3, ↓reduceIte]; ring
          · rcases lt_or_gt_of_ne hx2 with h4 | h4
            · simp only [show ¬ (1 - x < 1 / 4) by linarith,
                show 1 - x < 1 / 4 + 2 * t by linarith, not_lt.mpr h1.le, not_lt.mpr h2.le,
                not_lt.mpr h3.le, h4, ↓reduceIte]; ring
            · simp only [show 1 - x < 1 / 4 by linarith, not_lt.mpr h1.le, not_lt.mpr h2.le,
                not_lt.mpr h3.le, not_lt.mpr h4.le, ↓reduceIte]; ring
    · simp only [htm, ↓reduceIte]
      rcases lt_or_gt_of_ne hx1 with h1 | h1
      · simp only [show ¬ (1 - x < 1 / 4) by linarith, show ¬ (1 - x < 1 / 2) by linarith,
          show 1 - x ≠ 1 / 2 by linarith, show ¬ (1 - x < 3 / 4) by linarith, h1, ↓reduceIte]; ring
      · rcases lt_trichotomy x (1 / 2) with h2 | rfl | h2
        · simp only [show ¬ (1 - x < 1 / 4) by linarith, show ¬ (1 - x < 1 / 2) by linarith,
            show 1 - x ≠ 1 / 2 by linarith, show 1 - x < 3 / 4 by linarith, not_lt.mpr h1.le,
            h2, ↓reduceIte]; ring
        · norm_num
        · rcases lt_or_gt_of_ne hx2 with h3 | h3
          · simp only [show ¬ (1 - x < 1 / 4) by linarith, show 1 - x < 1 / 2 by linarith,
              not_lt.mpr h1.le, not_lt.mpr h2.le, h2.ne', h3, ↓reduceIte]; ring
          · simp only [show 1 - x < 1 / 4 by linarith, not_lt.mpr h1.le, not_lt.mpr h2.le,
              h2.ne', not_lt.mpr h3.le, ↓reduceIte]; ring
  refine ⟨fun x ↦ ?_, hsymm, fun t ht ↦ ?_⟩
  · rw [nWaveU_apply, nWaveU0_apply]
    simp only [show (0 : ℝ) < 1 / 8 by norm_num, ↓reduceIte, mul_zero, add_zero, sub_zero]
    split_ifs <;> first | rfl | ring
  · have hcomp : (∫ x in (0 : ℝ)..1, nWaveU (1 - x, t)) = ∫ x in (0 : ℝ)..1, nWaveU (x, t) := by
      simpa using intervalIntegral.integral_comp_sub_left (f := fun x ↦ nWaveU (x, t)) (1 : ℝ)
        (a := 0) (b := 1)
    have hae : ∀ᵐ x : ℝ ∂volume, x ∈ uIoc (0 : ℝ) 1 → nWaveU (1 - x, t) = -nWaveU (x, t) := by
      have havoid : ∀ᵐ x : ℝ ∂volume,
          x ∉ ({1 / 4, 3 / 4, 1 / 4 + 2 * t, 3 / 4 - 2 * t} : Set ℝ) :=
        compl_mem_ae_iff.mpr ((Set.to_countable _).measure_zero volume)
      filter_upwards [havoid] with x hx _
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
      exact hsymm x t ht hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    have hneg : (∫ x in (0 : ℝ)..1, nWaveU (1 - x, t)) = -(∫ x in (0 : ℝ)..1, nWaveU (x, t)) := by
      rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_neg]
    linarith

/-- Standing shock at $x = 1/2$ for $t > 1/8$: left limit $1/(4 t)$ and right limit $-1/(4 t)$
satisfy Rankine–Hugoniot (speed $0$) and strict Lax shock admissibility, and
$|u(x, t)| \le 1/(4 t)$ for all $x \in \mathbb{R}$. -/
theorem nWaveU_standing_shock_and_decay {t : ℝ} (ht : 1 / 8 < t) :
    Tendsto (fun x ↦ nWaveU (x, t)) (𝓝[<] (1 / 2)) (𝓝 (1 / (4 * t))) ∧
    Tendsto (fun x ↦ nWaveU (x, t)) (𝓝[>] (1 / 2)) (𝓝 (-(1 / (4 * t)))) ∧
    MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux
      0 (1 / (4 * t)) (-(1 / (4 * t))) ∧
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux (1 / (4 * t)) (-(1 / (4 * t))) ∧
    ∀ x : ℝ, |nWaveU (x, t)| ≤ 1 / (4 * t) := by
  have htpos : 0 < t := by linarith
  have hnt : ¬ (t < 1 / 8) := not_lt.mpr ht.le
  have hpos14 : 0 < 1 / (4 * t) := by positivity
  have hadm := (burgers_rankineHugoniot_and_strictLaxShock_iff 0 (1 / (4 * t)) (-(1 / (4 * t)))).mpr
    ⟨by ring, by linarith⟩
  refine ⟨?_, ?_, hadm.1, hadm.2, fun x ↦ ?_⟩
  · have hlim : Tendsto (fun x : ℝ ↦ (x - 1 / 4) / t) (𝓝[<] (1 / 2)) (𝓝 (1 / (4 * t))) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ (x - 1 / 4) / t) (1 / 2) :=
        (continuousAt_id.sub continuousAt_const).div_const t
      have h1 := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2)))
      rwa [show ((1 / 2 : ℝ) - 1 / 4) / t = 1 / (4 * t) by ring] at h1
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 4 : ℝ) < 1 / 2 by norm_num)] with x hx
    rw [nWaveU_apply]; simp only [hnt, not_lt.mpr hx.1.le, hx.2, ↓reduceIte]
  · have hlim : Tendsto (fun x : ℝ ↦ (x - 3 / 4) / t) (𝓝[>] (1 / 2)) (𝓝 (-(1 / (4 * t)))) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ (x - 3 / 4) / t) (1 / 2) :=
        (continuousAt_id.sub continuousAt_const).div_const t
      have h1 := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 2)))
      rwa [show ((1 / 2 : ℝ) - 3 / 4) / t = -(1 / (4 * t)) by ring] at h1
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (1 / 2 : ℝ) < 3 / 4 by norm_num)] with x hx
    rw [nWaveU_apply]
    simp only [hnt, show ¬ (x < 1 / 4) by linarith [hx.1], show ¬ (x < 1 / 2) by linarith [hx.1],
      hx.1.ne', hx.2, ↓reduceIte]
  · rw [nWaveU_apply]; simp only [hnt, ↓reduceIte]
    split_ifs with h1 h2 h3 h4
    · simpa using hpos14.le
    · rw [abs_div, abs_of_pos htpos, abs_of_nonneg (by linarith), div_le_iff₀ htpos]
      have : 1 / (4 * t) * t = 1 / 4 := by field_simp [htpos.ne']
      linarith
    · simpa using hpos14.le
    · rw [abs_div, abs_of_pos htpos, abs_of_nonpos (by linarith), div_le_iff₀ htpos]
      have : 1 / (4 * t) * t = 1 / 4 := by field_simp [htpos.ne']
      linarith
    · simpa using hpos14.le

/-- Algebraic simplification for the left expansion fan branch of `nWaveY`. -/
theorem nWaveY_left_eq {x t : ℝ} (ht : t ≠ 0) :
    (2 * x ^ 2 - x) / (4 * t) + 1 / (32 * t) = (x - 1 / 4) ^ 2 / (2 * t) := by
  field_simp [ht]; ring

/-- Algebraic simplification for the right expansion fan branch of `nWaveY`. -/
theorem nWaveY_right_eq {x t : ℝ} (ht : t ≠ 0) :
    (2 * x ^ 2 - 3 * x) / (4 * t) + 9 / (32 * t) = (3 / 4 - x) ^ 2 / (2 * t) := by
  field_simp [ht]; ring

/-- Algebraic simplification for the central focusing-triangle branch of `nWaveY`. -/
theorem nWaveY_mid_eq {x t : ℝ} (ht8 : 8 * t - 1 ≠ 0) :
    4 * (x ^ 2 - x) / (8 * t - 1) + (8 * t + 3) / (4 * (8 * t - 1)) =
      4 * (x - 1 / 2) ^ 2 / (8 * t - 1) + 1 / 4 := by
  field_simp [ht8]; ring

private def nWaveTent (x : ℝ) : ℝ := max 0 (1 / 4 - |x - 1 / 2|)

/-- Global continuity of `nWaveY` on $\mathbb{R} \times (0, \infty)$ (including all region
interfaces and $(1/2, 1/8)$), boundary value $Y(0, t) = 0$, and $t \to 0^+$ recovery of
$Y_0(x)$. -/
theorem continuousOn_nWaveY_and_boundary :
    ContinuousOn nWaveY (Set.univ ×ˢ Set.Ioi (0 : ℝ)) ∧
    (∀ t : ℝ, nWaveY (0, t) = 0) ∧
    (∀ x : ℝ, Tendsto (fun t ↦ nWaveY (x, t)) (𝓝[>] 0) (𝓝 (nWaveY0 2 x))) := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  let A : Set (ℝ × ℝ) := {p | nWaveTent p.1 ≤ 2 * p.2}
  let B : Set (ℝ × ℝ) := {p | p.2 ≤ 1 / 8 ∧ 2 * p.2 ≤ nWaveTent p.1}
  have htent : Continuous nWaveTent :=
    continuous_const.max
      (continuous_const.sub (continuous_abs.comp (continuous_id.sub continuous_const)))
  have hA : IsClosed A :=
    isClosed_le (htent.comp continuous_fst) (continuous_const.mul continuous_snd)
  have hB : IsClosed B := (isClosed_le continuous_snd continuous_const).inter
    (isClosed_le (continuous_const.mul continuous_snd) (htent.comp continuous_fst))
  have hsub : U ⊆ A ∪ B := fun p _ ↦ (le_or_gt (nWaveTent p.1) (2 * p.2)).elim Or.inl fun h ↦
    Or.inr ⟨by
      have hle : nWaveTent p.1 ≤ 1 / 4 :=
        max_le (by norm_num) (by linarith [abs_nonneg (p.1 - 1 / 2)])
      linarith, h.le⟩
  have htent_eq : ∀ y : ℝ, (y < 1 / 4 → nWaveTent y = 0) ∧
      (1 / 4 ≤ y → y ≤ 1 / 2 → nWaveTent y = y - 1 / 4) ∧
      (1 / 2 ≤ y → y ≤ 3 / 4 → nWaveTent y = 3 / 4 - y) ∧ (3 / 4 ≤ y → nWaveTent y = 0) := by
    intro y
    refine ⟨fun hy ↦ ?_, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun hy ↦ ?_⟩
    · simp only [nWaveTent, abs_of_neg (show y - 1 / 2 < 0 by linarith)]
      exact max_eq_left (by linarith)
    · simp only [nWaveTent, abs_of_nonpos (show y - 1 / 2 ≤ 0 by linarith)]
      rw [max_eq_right (by linarith)]; ring
    · simp only [nWaveTent, abs_of_nonneg (show 0 ≤ y - 1 / 2 by linarith)]
      rw [max_eq_right (by linarith)]; ring
    · simp only [nWaveTent, abs_of_pos (show 0 < y - 1 / 2 by linarith)]
      exact max_eq_left (by linarith)
  have hOuterEq : ∀ p : ℝ × ℝ, 0 < p.2 → nWaveTent p.1 ≤ 2 * p.2 →
      nWaveY p = (nWaveTent p.1) ^ 2 / (2 * p.2) := by
    intro ⟨x, t⟩ ht hle
    have htne : t ≠ 0 := ht.ne'
    rw [nWaveY_apply]
    by_cases htm : t < 1 / 8
    · simp only [htm, ↓reduceIte]
      have ht8 : 8 * t - 1 ≠ 0 := by linarith
      rcases lt_or_ge x (1 / 4) with h1 | h1
      · simp only [h1, ↓reduceIte, (htent_eq x).1 h1]; ring
      · rcases le_or_gt x (1 / 2) with hmid | hmid
        · have htx : nWaveTent x = x - 1 / 4 := (htent_eq x).2.1 h1 hmid
          have hxle : x ≤ 1 / 4 + 2 * t := by linarith
          rcases lt_or_eq_of_le hxle with hxlt | hxeq
          · simp only [not_lt.mpr h1, hxlt, ↓reduceIte, nWaveY_left_eq htne, htx]
          · simp only [not_lt.mpr h1, not_lt.mpr hxeq.ge, show x < 3 / 4 - 2 * t by linarith,
              ↓reduceIte, nWaveY_mid_eq ht8]
            rw [htx, hxeq]
            have h1' : 4 * (1 / 4 + 2 * t - 1 / 2) ^ 2 / (8 * t - 1) + 1 / 4 = 2 * t := by
              apply mul_right_cancel₀ ht8
              rw [add_mul, div_mul_cancel₀ _ ht8]; ring
            have h2' : (1 / 4 + 2 * t - 1 / 4) ^ 2 / (2 * t) = 2 * t := by
              rw [div_eq_iff (by positivity : 2 * t ≠ 0)]; ring
            exact h1'.trans h2'.symm
        · rcases lt_or_ge x (3 / 4) with h3 | h3
          · have htx : nWaveTent x = 3 / 4 - x := (htent_eq x).2.2.1 hmid.le h3.le
            simp only [show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
              show ¬ (x < 3 / 4 - 2 * t) by linarith, h3, ↓reduceIte, nWaveY_right_eq htne, htx]
          · simp only [show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
              show ¬ (x < 3 / 4 - 2 * t) by linarith, not_lt.mpr h3, ↓reduceIte,
              (htent_eq x).2.2.2 h3]; ring
    · simp only [htm, ↓reduceIte]
      rcases lt_or_ge x (1 / 4) with h1 | h1
      · simp only [h1, ↓reduceIte, (htent_eq x).1 h1]; ring
      · rcases lt_or_ge x (1 / 2) with h2 | h2
        · simp only [not_lt.mpr h1, h2, ↓reduceIte, nWaveY_left_eq htne,
            (htent_eq x).2.1 h1 h2.le]
        · rcases lt_or_ge x (3 / 4) with h3 | h3
          · simp only [not_lt.mpr h1, not_lt.mpr h2, h3, ↓reduceIte, nWaveY_right_eq htne,
              (htent_eq x).2.2.1 h2 h3.le]
          · simp only [not_lt.mpr h1, not_lt.mpr h2, not_lt.mpr h3, ↓reduceIte,
              (htent_eq x).2.2.2 h3]; ring
  have hContA : ContinuousOn nWaveY (U ∩ A) := by
    have hContA_aux : ContinuousOn (fun p : ℝ × ℝ ↦ (nWaveTent p.1) ^ 2 / (2 * p.2)) (U ∩ A) :=
      ((htent.comp continuous_fst).pow 2).continuousOn.div
        (continuousOn_const.mul continuousOn_snd) fun p hp ↦ by
          have : 0 < p.2 := hp.1.2; positivity
    exact hContA_aux.congr fun p hp ↦ hOuterEq p hp.1.2 hp.2
  have hContB : ContinuousOn nWaveY (U ∩ B) := by
    have hB_bounds : ∀ q : ℝ × ℝ, q ∈ U ∩ B →
        |q.1 - 1 / 2| ≤ 1 / 4 - 2 * q.2 ∧
        (q.2 < 1 / 8 → nWaveY q = 4 * (q.1 - 1 / 2) ^ 2 / (8 * q.2 - 1) + 1 / 4) ∧
        (q.2 = 1 / 8 → q.1 = 1 / 2 ∧ nWaveY q = 1 / 4) := by
      intro ⟨y, s⟩ ⟨hsU, hsB⟩
      have hspos : 0 < s := hsU.2
      have hty : 2 * s ≤ 1 / 4 - |y - 1 / 2| := by
        have hle : 2 * s ≤ nWaveTent y := hsB.2
        simp only [nWaveTent] at hle
        rcases le_or_gt (1 / 4 - |y - 1 / 2|) 0 with hneg | hpos2
        · rw [max_eq_left hneg] at hle; linarith
        · rwa [max_eq_right hpos2.le] at hle
      have habs : |y - 1 / 2| ≤ 1 / 4 - 2 * s := by linarith
      refine ⟨habs, fun hs8 ↦ ?_, fun hs8 ↦ ?_⟩
      · have hy1 : 1 / 4 + 2 * s ≤ y := by linarith [(abs_le.mp habs).1]
        have hy2 : y ≤ 3 / 4 - 2 * s := by linarith [(abs_le.mp habs).2]
        have hs8ne : 8 * s - 1 ≠ 0 := by linarith
        rw [nWaveY_apply]
        simp only [hs8, show ¬ (y < 1 / 4) by linarith, show ¬ (y < 1 / 4 + 2 * s) by linarith,
          ↓reduceIte]
        rcases lt_or_eq_of_le hy2 with hlt | heq
        · simp only [hlt, ↓reduceIte, nWaveY_mid_eq hs8ne]
        · simp only [not_lt.mpr heq.ge, show y < 3 / 4 by linarith, ↓reduceIte,
            nWaveY_right_eq hspos.ne']
          rw [heq]
          have h1' : (3 / 4 - (3 / 4 - 2 * s)) ^ 2 / (2 * s) = 2 * s := by
            rw [div_eq_iff (by positivity : 2 * s ≠ 0)]; ring
          have h2' : 4 * (3 / 4 - 2 * s - 1 / 2) ^ 2 / (8 * s - 1) + 1 / 4 = 2 * s := by
            apply mul_right_cancel₀ hs8ne
            rw [add_mul, div_mul_cancel₀ _ hs8ne]; ring
          exact h1'.trans h2'.symm
      · subst hs8
        have hy : y = 1 / 2 := by linarith [abs_nonpos_iff.mp (show |y - 1 / 2| ≤ 0 by linarith)]
        subst hy; exact ⟨rfl, by rw [nWaveY_apply]; norm_num⟩
    intro ⟨x, t⟩ ⟨hpU, hpB⟩
    rcases lt_or_eq_of_le hpB.1 with ht8 | ht8
    · have hsmooth : ContinuousWithinAt
          (fun q : ℝ × ℝ ↦ 4 * (q.1 - 1 / 2) ^ 2 / (8 * q.2 - 1) + 1 / 4) (U ∩ B) (x, t) :=
        ((((continuous_const.mul ((continuous_fst.sub continuous_const).pow 2)).continuousAt).div
            ((continuous_const.mul continuous_snd).sub continuous_const).continuousAt
            (by change 8 * t - 1 ≠ 0; linarith)).add continuousAt_const).continuousWithinAt
      refine hsmooth.congr_of_eventuallyEq ?_ ((hB_bounds (x, t) ⟨hpU, hpB⟩).2.1 ht8)
      filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds ht8),
        self_mem_nhdsWithin] with q hq8 hqUB
      exact (hB_bounds q hqUB).2.1 hq8
    · have hpt := (hB_bounds (x, t) ⟨hpU, hpB⟩).2.2 ht8
      rw [ContinuousWithinAt, hpt.2]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun q : ℝ × ℝ ↦ 2 * q.2) (h := fun _ ↦ (1 / 4 : ℝ))
        (by
          have h0 : ContinuousAt (fun q : ℝ × ℝ ↦ 2 * q.2) (x, t) :=
            continuousAt_const.mul continuousAt_snd
          have h1 := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := U ∩ B))
          rwa [show 2 * t = 1 / 4 by linarith] at h1)
        tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with q hqUB
        obtain ⟨habs, hlt, heq⟩ := hB_bounds q hqUB
        rcases lt_or_eq_of_le hqUB.2.1 with hq8 | hq8
        · rw [hlt hq8]
          have hsq : (q.1 - 1 / 2) ^ 2 ≤ (1 / 4 - 2 * q.2) ^ 2 := by
            nlinarith [sq_abs (q.1 - 1 / 2), abs_nonneg (q.1 - 1 / 2)]
          have hneg : 8 * q.2 - 1 < 0 := by linarith
          have hdiv : 4 * (1 / 4 - 2 * q.2) ^ 2 / (8 * q.2 - 1) ≤
              4 * (q.1 - 1 / 2) ^ 2 / (8 * q.2 - 1) :=
            div_le_div_of_nonpos_of_le hneg.le (by linarith)
          have halg : 4 * (1 / 4 - 2 * q.2) ^ 2 / (8 * q.2 - 1) + 1 / 4 = 2 * q.2 := by
            apply mul_right_cancel₀ hneg.ne
            rw [add_mul, div_mul_cancel₀ _ hneg.ne]; ring
          linarith
        · rw [(heq hq8).2, hq8]; norm_num
      · filter_upwards [self_mem_nhdsWithin] with q hqUB
        obtain ⟨_, hlt, heq⟩ := hB_bounds q hqUB
        rcases lt_or_eq_of_le hqUB.2.1 with hq8 | hq8
        · rw [hlt hq8]
          have hneg : 8 * q.2 - 1 < 0 := by linarith
          have hdiv : 4 * (q.1 - 1 / 2) ^ 2 / (8 * q.2 - 1) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
          linarith
        · rw [(heq hq8).2]
  refine ⟨continuousOn_of_cover_closed hsub hA hB hContA hContB,
    fun t ↦ by
      rw [nWaveY_apply]
      by_cases htm : t < 1 / 8 <;> simp only [htm, show (0 : ℝ) < 1 / 4 by norm_num, ↓reduceIte],
    fun x ↦ ?_⟩
  · rw [nWaveY0_apply]
    rcases lt_or_ge x (1 / 4) with h1 | h1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [nWaveY_apply]; by_cases htm : t < 1 / 8 <;> simp only [htm, h1, ↓reduceIte]
    · rcases lt_or_ge x (3 / 4) with h3 | h3
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h1),
          ite_eq_left_iff.mpr fun h ↦ absurd h3 h]
        rcases eq_or_lt_of_le h1 with rfl | h1gt
        · rw [show -2 * 2 * ((1 / 4 : ℝ) ^ 2 - 1 / 4) - 3 * 2 / 8 = 0 by ring]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
          rw [nWaveY_apply]
          have hlt2 : (1 / 4 : ℝ) < 1 / 4 + 2 * t := by linarith [ht.1]
          simp only [ht.2, lt_irrefl, hlt2, ↓reduceIte]; field_simp [ht.1.ne']; ring
        · have hlim : Tendsto (fun t : ℝ ↦
              4 * (x ^ 2 - x) / (8 * t - 1) + (8 * t + 3) / (4 * (8 * t - 1)))
              (𝓝[>] 0) (𝓝 (-2 * 2 * (x ^ 2 - x) - 3 * 2 / 8)) := by
            have hc : ContinuousAt (fun t : ℝ ↦
                4 * (x ^ 2 - x) / (8 * t - 1) + (8 * t + 3) / (4 * (8 * t - 1))) 0 :=
              (continuousAt_const.div
                ((continuousAt_const.mul continuousAt_id).sub continuousAt_const)
                (by norm_num)).add
                (((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
                  (continuousAt_const.mul
                    ((continuousAt_const.mul continuousAt_id).sub continuousAt_const))
                  (by norm_num))
            have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
            rwa [show 4 * (x ^ 2 - x) / (8 * (0 : ℝ) - 1) +
              (8 * (0 : ℝ) + 3) / (4 * (8 * (0 : ℝ) - 1)) =
              -2 * 2 * (x ^ 2 - x) - 3 * 2 / 8 by ring] at h0
          refine hlim.congr' ?_
          have hδ : 0 < min (1 / 8) (min ((x - 1 / 4) / 2) ((3 / 4 - x) / 2)) :=
            lt_min (by norm_num) (lt_min (by linarith) (by linarith))
          filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
          have ht1 : t < 1 / 8 := lt_of_lt_of_le ht.2 (min_le_left _ _)
          have ht2 : t < (x - 1 / 4) / 2 :=
            lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))
          have ht3 : t < (3 / 4 - x) / 2 :=
            lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))
          rw [nWaveY_apply]
          simp only [ht1, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
            show x < 3 / 4 - 2 * t by linarith, ↓reduceIte]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h1),
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr h3)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [nWaveY_apply]
        by_cases htm : t < 1 / 8
        · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
            show ¬ (x < 3 / 4 - 2 * t) by linarith, not_lt.mpr h3, ↓reduceIte]
        · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 2) by linarith,
            not_lt.mpr h3, ↓reduceIte]

/-- Classical inviscid Burgers PDE, $\partial_x Y = u$, and classical Burgers–HJ PDE on the open
interiors of Regions I, II, III and outside $[1/4, 3/4]$. -/
theorem nWave_pde_and_potential :
    let D_out : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ (p.1 < 1 / 4 ∨ 3 / 4 < p.1)}
    let D_I : Set (ℝ × ℝ) :=
      {p | 0 < p.2 ∧ p.2 < 1 / 8 ∧ 1 / 4 + 2 * p.2 < p.1 ∧ p.1 < 3 / 4 - 2 * p.2}
    let D_II : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 / 4 < p.1 ∧ p.1 < 1 / 2 ∧ p.1 < 1 / 4 + 2 * p.2}
    let D_III : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ 1 / 2 < p.1 ∧ p.1 < 3 / 4 ∧ 3 / 4 - 2 * p.2 < p.1}
    (IsClassicalInviscidBurgersRegion D_out nWaveU ∧
      IsClassicalInviscidBurgersRegion D_I nWaveU ∧
      IsClassicalInviscidBurgersRegion D_II nWaveU ∧
      IsClassicalInviscidBurgersRegion D_III nWaveU) ∧
    ((∀ x t, (x, t) ∈ D_out ∪ D_I ∪ D_II ∪ D_III → partialX nWaveY x t = nWaveU (x, t)) ∧
      IsClassicalInviscidBurgersHJRegion D_out nWaveY ∧
      IsClassicalInviscidBurgersHJRegion D_I nWaveY ∧
      IsClassicalInviscidBurgersHJRegion D_II nWaveY ∧
      IsClassicalInviscidBurgersHJRegion D_III nWaveY) := by
  intro D_out D_I D_II D_III
  have hO_out : IsOpen D_out := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_fst continuous_const).union (isOpen_lt continuous_const continuous_fst))
  have hO_I : IsOpen D_I := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst).inter
        (isOpen_lt continuous_fst (continuous_const.sub (continuous_const.mul continuous_snd)))))
  have hO_II : IsOpen D_II := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_fst (continuous_const.add (continuous_const.mul continuous_snd)))))
  have hO_III : IsOpen D_III := (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt (continuous_const.sub (continuous_const.mul continuous_snd)) continuous_fst)))
  have hU_out : ∀ p ∈ D_out, nWaveU p = 0 := fun ⟨x, t⟩ ⟨ht, hx⟩ ↦ by
    rw [nWaveU_apply]
    rcases hx with h1 | h3
    · by_cases htm : t < 1 / 8 <;> simp only [htm, h1, ↓reduceIte]
    · by_cases htm : t < 1 / 8
      · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
          show ¬ (x < 3 / 4 - 2 * t) by linarith, show ¬ (x < 3 / 4) by linarith, ↓reduceIte]
      · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 2) by linarith,
          show x ≠ 1 / 2 by linarith, show ¬ (x < 3 / 4) by linarith, ↓reduceIte]
  have hY_out : ∀ p ∈ D_out, nWaveY p = 0 := fun ⟨x, t⟩ ⟨ht, hx⟩ ↦ by
    rw [nWaveY_apply]
    rcases hx with h1 | h3
    · by_cases htm : t < 1 / 8 <;> simp only [htm, h1, ↓reduceIte]
    · by_cases htm : t < 1 / 8
      · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 4 + 2 * t) by linarith,
          show ¬ (x < 3 / 4 - 2 * t) by linarith, show ¬ (x < 3 / 4) by linarith, ↓reduceIte]
      · simp only [htm, show ¬ (x < 1 / 4) by linarith, show ¬ (x < 1 / 2) by linarith,
          show ¬ (x < 3 / 4) by linarith, ↓reduceIte]
  have hR_out : IsClassicalInviscidBurgersRegion D_out nWaveU ∧
      (∀ x t, (x, t) ∈ D_out → partialX nWaveY x t = nWaveU (x, t)) ∧
      IsClassicalInviscidBurgersHJRegion D_out nWaveY :=
    let hHJ := hj_of_affine_open hO_out (Y := nWaveY) (u := nWaveU) 0 0
      (fun p hp ↦ by rw [hY_out p hp]; ring) hU_out
    ⟨burgers_of_const_open hO_out 0 hU_out, hHJ.1, hHJ.2⟩
  have hR_I := burgers_and_hj_of_ramp_open hO_I (u := nWaveU) (Y := nWaveY) 8 (-1) (1 / 2) (1 / 4)
    (fun _ hp ↦ by linarith [hp.2.1])
    (fun ⟨x, t⟩ hp ↦ by
      rw [nWaveU_apply]
      simp only [hp.2.1, show ¬ (x < 1 / 4) by linarith [hp.1, hp.2.2.1],
        show ¬ (x < 1 / 4 + 2 * t) by linarith [hp.2.2.1], hp.2.2.2, ↓reduceIte]; ring)
    (fun ⟨x, t⟩ hp ↦ by
      have ht8 : 8 * t - 1 ≠ 0 := by linarith [hp.2.1]
      rw [nWaveY_apply]
      simp only [hp.2.1, show ¬ (x < 1 / 4) by linarith [hp.1, hp.2.2.1],
        show ¬ (x < 1 / 4 + 2 * t) by linarith [hp.2.2.1], hp.2.2.2, ↓reduceIte,
        nWaveY_mid_eq ht8]
      congr 1
      rw [div_eq_div_iff ht8 (by linarith [hp.2.1])]; ring)
  have hR_II := burgers_and_hj_of_ramp_open hO_II (u := nWaveU) (Y := nWaveY) 1 0 (1 / 4) 0
    (fun _ hp ↦ by linarith [hp.1])
    (fun ⟨x, t⟩ hp ↦ by
      rw [nWaveU_apply]; have hn1 : ¬ (x < 1 / 4) := by linarith [hp.2.1]
      by_cases htm : t < 1 / 8
      · simp only [htm, hn1, hp.2.2.2, ↓reduceIte]; ring
      · simp only [htm, hn1, hp.2.2.1, ↓reduceIte]; ring)
    (fun ⟨x, t⟩ hp ↦ by
      rw [nWaveY_apply]; have hn1 : ¬ (x < 1 / 4) := by linarith [hp.2.1]
      by_cases htm : t < 1 / 8
      · simp only [htm, hn1, hp.2.2.2, ↓reduceIte, nWaveY_left_eq hp.1.ne']; ring
      · simp only [htm, hn1, hp.2.2.1, ↓reduceIte, nWaveY_left_eq hp.1.ne']; ring)
  have hR_III := burgers_and_hj_of_ramp_open hO_III (u := nWaveU) (Y := nWaveY) 1 0 (3 / 4) 0
    (fun _ hp ↦ by linarith [hp.1])
    (fun ⟨x, t⟩ hp ↦ by
      rw [nWaveU_apply]; have hn1 : ¬ (x < 1 / 4) := by linarith [hp.2.1]
      by_cases htm : t < 1 / 8
      · simp only [htm, hn1, show ¬ (x < 1 / 4 + 2 * t) by linarith [hp.2.1],
          show ¬ (x < 3 / 4 - 2 * t) by linarith [hp.2.2.2], hp.2.2.1, ↓reduceIte]; ring
      · simp only [htm, hn1, show ¬ (x < 1 / 2) by linarith [hp.2.1],
          show x ≠ 1 / 2 by linarith [hp.2.1], hp.2.2.1, ↓reduceIte]; ring)
    (fun ⟨x, t⟩ hp ↦ by
      rw [nWaveY_apply]; have hn1 : ¬ (x < 1 / 4) := by linarith [hp.2.1]
      by_cases htm : t < 1 / 8
      · simp only [htm, hn1, show ¬ (x < 1 / 4 + 2 * t) by linarith [hp.2.1],
          show ¬ (x < 3 / 4 - 2 * t) by linarith [hp.2.2.2], hp.2.2.1, ↓reduceIte,
          nWaveY_right_eq hp.1.ne']; ring
      · simp only [htm, hn1, show ¬ (x < 1 / 2) by linarith [hp.2.1], hp.2.2.1, ↓reduceIte,
          nWaveY_right_eq hp.1.ne']; ring)
  refine ⟨⟨hR_out.1, hR_I.1, hR_II.1, hR_III.1⟩, fun x t hmem ↦ ?_,
    hR_out.2.2, hR_I.2.2, hR_II.2.2, hR_III.2.2⟩
  rcases hmem with ((h | h) | h) | h
  · exact hR_out.2.1 x t h
  · exact hR_I.2.1 x t h
  · exact hR_II.2.1 x t h
  · exact hR_III.2.1 x t h

end NWaveExample

end Papers.arxiv_2401_08814
