module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uditnarayan Kouskiya and Amit Acharya,
   "Inviscid Burgers as a degenerate elliptic problem", arXiv:2401.08814 (2024-01-16),
   https://arxiv.org/abs/2401.08814v6. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08814.Basic
public import PaperLib.Analysis.NonlinearKineticDecoupling.KruzkovConservation
public import PaperLib.Analysis.PDE.RarefactionWave.Burgers

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Benchmark Exact Entropy Solutions for Inviscid Burgers (Examples 1–3)

This module formalizes the first three analytical benchmark test cases for the one-dimensional
inviscid Burgers equation $\partial_t u + \partial_x(u^2 / 2) = 0$ and its Hamilton–Jacobi
primitive $\partial_t Y + (\partial_x Y)^2 / 2 = 0$ studied in Kouskiya and Acharya
(`arXiv:2401.08814`, under standard Lean axioms); Examples 4–5 (Half N-Wave and N-Wave) are
formalized in `Papers.arxiv_2401_08814.ExactEntropyWaves`:

1. **Expansion Fan**: initial datum $u_0 = \mathbf{1}_{x > 1/2}$, exact rarefaction fan $u(x, t)$
   bridged to `MeasureTheory.centeredBurgersRarefaction 0 1`, exact $C^1$ potential $Y(x, t)$,
   non-entropy weak shock witnesses, and the printed initial-datum shift note at $x = 1/2$.
2. **Shock**: initial datum $u_0 = \mathbf{1}_{x < 1/2}$, traveling Lax shock at speed $s = 1/2$
   along $x = 1/2 + t/2$, and continuous potential $Y(x, t) = \min(x - t/2, 1/2)$.
3. **Double Shock**: three-state datum $(1, 1/2, 0)$, pre-merge speeds $3/4$ and $1/4$, collision
   at $(5/8, 1/2)$, post-merge speed $1/2$, global continuity of the repaired potential $Y(x, t)$,
   and refutation of the printed post-merge locus $5/8 + (t - 1/2)$ (Erratum 3).

## Source correspondence

- Source paper: `main.tex` (`arXiv:2401.08814v6`).
- `\label{sec:Burgers_fan}`, `\label{eq:fan_ex_Y}`: `fanU0`, `fanU`, `fanY`,
  `fanU_eq_centeredBurgersRarefaction`, `fanNonEntropyShockU`, `fanHJY0Printed`,
  `fan_weak_nonuniqueness_witnesses`.
- `\label{sec:Burgers_shock}`,
  `\label{eq:Shock_ex_Y}`: `shockPos`, `shockU0`, `shockU`, `shockY0`, `shockY`.
- `\label{sec:Burgers_dshock}`,
  `\label{eq:DShock_ex_Y}`: `doubleShockPos1`, `doubleShockPos2`, `doubleShockMergedPos`,
  `doubleShockU0`, `doubleShockU`, `doubleShockY0`, `doubleShockY`, `doubleShockYPrinted`.

## Formalization Notes

- **Erratum 3** (`main.tex` lines 1636–1637, post-merge locus in `eq:DShock_ex_Y`):
  the printed post-merge branch writes `x < 0.625 + (t - t_m)` and `x > 0.625 + (t - t_m)`
  (speed `1`), whereas the merged shock moves at speed `1/2` along `0.625 + 0.5 * (t - 0.5)`.
  Formalized in `doubleShockYPrinted`, `doubleShockYPrinted_erratum_refutation`, and
  `doubleShock_properties`.
- **Minor initial-datum shift note** (`main.tex` line 890, `sec:HJ_fan`):
  the text writes $Y_0(x) = x$ for $x > 0.5$ (discontinuous at $x = 0.5$), whereas the
  $t \to 0^+$ limit of `fanY` is $\max(0, x - 0.5)$. Formalized in `fanHJY0Printed` and
  `fanY_boundary_initial_and_printed_note`.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_08814

open Set Filter MeasureTheory
open scoped Topology Interval

/-! ### Classical PDE predicates on smooth space-time regions and shock admissibility -/

section SmoothRegionPredicates

/-- Classical inviscid Burgers conservation law $\partial_t u + \partial_x(\frac{1}{2} u^2) = 0$
on an open space-time region $D \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsClassicalInviscidBurgersRegion (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
      DifferentiableAt ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u (y, t))) x ∧
      partialT u x t + partialX (fun p ↦ TauCeti.PDE.burgersFlux (u p)) x t = 0

/-- Expansion of `IsClassicalInviscidBurgersRegion`. -/
@[simp, grind =]
theorem isClassicalInviscidBurgersRegion_iff {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsClassicalInviscidBurgersRegion D u ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ u (x, s)) t ∧
          DifferentiableAt ℝ (fun y ↦ TauCeti.PDE.burgersFlux (u (y, t))) x ∧
          partialT u x t + partialX (fun p ↦ TauCeti.PDE.burgersFlux (u p)) x t = 0 := (Iff.rfl)

/-- On `spaceTimeRect xl xr T`, `IsClassicalInviscidBurgersRegion` is equivalent to
`TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux` under `swapXT`. -/
theorem isClassicalInviscidBurgersRegion_rect_iff {xl xr T : ℝ} {u : ℝ × ℝ → ℝ} :
    IsClassicalInviscidBurgersRegion (spaceTimeRect xl xr T) u ↔
      TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
        (Set.Ioo 0 T) (Set.Ioo xl xr) (swapXT u) :=
  isClassicalConservationSolution_swapXT_iff.symm

/-- Non-vacuity positive witness: any constant field satisfies
`IsClassicalInviscidBurgersRegion`. -/
theorem isClassicalInviscidBurgersRegion_const (D : Set (ℝ × ℝ)) (c : ℝ) :
    IsClassicalInviscidBurgersRegion D (fun _ ↦ c) := fun _ _ _ ↦
  ⟨differentiableAt_const c, differentiableAt_const _, by rw [partialT_const, partialX_const]; ring⟩

/-- Non-vacuity negative witness: `Prod.fst` fails `IsClassicalInviscidBurgersRegion` on
`spaceTimeRect 0 1 T` whenever `0 < T`. -/
theorem not_isClassicalInviscidBurgersRegion_fst {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalInviscidBurgersRegion (spaceTimeRect 0 1 T) Prod.fst := by
  rw [isClassicalInviscidBurgersRegion_rect_iff]
  exact not_isClassicalConservationSolution_swapXT_fst hT

/-- Classical inviscid Burgers–Hamilton–Jacobi equation
$\partial_t Y + \frac{1}{2}(\partial_x Y)^2 = 0$ on $D \subseteq \mathbb{R} \times \mathbb{R}$. -/
def IsClassicalInviscidBurgersHJRegion (D : Set (ℝ × ℝ)) (Y : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ D →
    DifferentiableAt ℝ (fun s ↦ Y (x, s)) t ∧
      DifferentiableAt ℝ (fun y ↦ Y (y, t)) x ∧
      partialT Y x t + TauCeti.PDE.burgersFlux (partialX Y x t) = 0

/-- Expansion of `IsClassicalInviscidBurgersHJRegion`. -/
@[simp, grind =]
theorem isClassicalInviscidBurgersHJRegion_iff {D : Set (ℝ × ℝ)} {Y : ℝ × ℝ → ℝ} :
    IsClassicalInviscidBurgersHJRegion D Y ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ Y (x, s)) t ∧
          DifferentiableAt ℝ (fun y ↦ Y (y, t)) x ∧
          partialT Y x t + TauCeti.PDE.burgersFlux (partialX Y x t) = 0 := (Iff.rfl)

/-- First-order system characterization of `IsClassicalInviscidBurgersHJRegion` when
$\partial_x Y = u$ on $D$. -/
theorem isClassicalInviscidBurgersHJRegion_iff_firstOrder {D : Set (ℝ × ℝ)}
    {Y u : ℝ × ℝ → ℝ} (hux : ∀ x t, (x, t) ∈ D → partialX Y x t = u (x, t)) :
    IsClassicalInviscidBurgersHJRegion D Y ↔
      ∀ x t, (x, t) ∈ D →
        DifferentiableAt ℝ (fun s ↦ Y (x, s)) t ∧
          DifferentiableAt ℝ (fun y ↦ Y (y, t)) x ∧
          partialT Y x t = -((u (x, t)) ^ 2 / 2) := by
  rw [isClassicalInviscidBurgersHJRegion_iff]
  refine forall₃_congr fun x t hxt ↦ and_congr_right' (and_congr_right' ?_)
  rw [hux x t hxt, TauCeti.PDE.burgersFlux_apply]
  constructor <;> intro h <;> linarith

/-- Non-vacuity positive witness: any constant potential satisfies
`IsClassicalInviscidBurgersHJRegion`. -/
theorem isClassicalInviscidBurgersHJRegion_const (D : Set (ℝ × ℝ)) (c : ℝ) :
    IsClassicalInviscidBurgersHJRegion D (fun _ ↦ c) := fun _ _ _ ↦
  ⟨differentiableAt_const c, differentiableAt_const c, by
    rw [partialT_const, partialX_const, TauCeti.PDE.burgersFlux_apply]; ring⟩

/-- Non-vacuity negative witness: `Prod.fst` fails `IsClassicalInviscidBurgersHJRegion` on
`spaceTimeRect 0 1 T` whenever `0 < T`. -/
theorem not_isClassicalInviscidBurgersHJRegion_fst {T : ℝ} (hT : 0 < T) :
    ¬ IsClassicalInviscidBurgersHJRegion (spaceTimeRect 0 1 T) Prod.fst := fun h ↦ by
  have hmem : ((1 / 2 : ℝ), T / 2) ∈ spaceTimeRect 0 1 T := by
    rw [mem_spaceTimeRect]; exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨_, _, heq⟩ := h (1 / 2) (T / 2) hmem
  have ht : partialT Prod.fst (1 / 2) (T / 2) = 0 := by
    rw [partialT_apply]; exact deriv_const (T / 2) (1 / 2 : ℝ)
  have hx : partialX Prod.fst (1 / 2) (T / 2) = 1 := by
    rw [partialX_apply]; exact deriv_id (1 / 2 : ℝ)
  rw [ht, hx, TauCeti.PDE.burgersFlux_apply] at heq
  norm_num at heq

/-- Unified Rankine–Hugoniot and strict Lax shock admissibility criterion for Burgers jumps. -/
theorem burgers_rankineHugoniot_and_strictLaxShock_iff (s uMinus uPlus : ℝ) :
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux s uMinus uPlus ∧
        TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux uMinus uPlus) ↔
      s = (uMinus + uPlus) / 2 ∧ uPlus < uMinus := by
  rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.isStrictLaxShock_burgersFlux_iff,
    TauCeti.PDE.burgersFlux_apply, TauCeti.PDE.burgersFlux_apply, smul_eq_mul]
  constructor
  · rintro ⟨hrh, hlt⟩
    have hmul : (uPlus - uMinus) * (s - (uMinus + uPlus) / 2) = 0 := by linarith
    exact ⟨by linarith [(mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlt.ne)], hlt⟩
  · rintro ⟨rfl, hlt⟩; exact ⟨by ring, hlt⟩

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
    IsClassicalInviscidBurgersRegion D u := fun x t hxt ↦ by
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
    fun x t hxt ↦ by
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

end SmoothRegionPredicates

/-! ### Example 1: Expansion Fan -/

section ExpansionFanExample

/-- Initial Riemann datum $u_0(x) = \mathbf{1}_{x > 1/2}$ for the Expansion Fan benchmark. -/
def fanU0 (x : ℝ) : ℝ := if x < 1 / 2 then 0 else 1
/-- Definitional expansion of `fanU0`. -/
theorem fanU0_def : fanU0 = fun x ↦ if x < 1 / 2 then 0 else 1 := (rfl)
/-- Pointwise evaluation of `fanU0`. -/
@[simp, grind =] theorem fanU0_apply (x : ℝ) : fanU0 x = if x < 1 / 2 then 0 else 1 := (rfl)

/-- Exact entropy rarefaction fan solution $u(x, t)$ for the Expansion Fan benchmark on $t > 0$. -/
def fanU (p : ℝ × ℝ) : ℝ :=
  if p.1 < 1 / 2 then 0 else if p.1 < 1 / 2 + p.2 then (p.1 - 1 / 2) / p.2 else 1
/-- Definitional expansion of `fanU`. -/
theorem fanU_def : fanU = fun p ↦
    if p.1 < 1 / 2 then 0 else if p.1 < 1 / 2 + p.2 then (p.1 - 1 / 2) / p.2 else 1 := (rfl)
/-- Pointwise evaluation of `fanU`. -/
@[simp, grind =] theorem fanU_apply (p : ℝ × ℝ) : fanU p =
    if p.1 < 1 / 2 then 0 else if p.1 < 1 / 2 + p.2 then (p.1 - 1 / 2) / p.2 else 1 := (rfl)

/-- Exact Burgers–Hamilton–Jacobi potential $Y(x, t)$ with $Y_0(0) = 0$ for the Expansion Fan. -/
def fanY (p : ℝ × ℝ) : ℝ :=
  if p.1 < 1 / 2 then 0
  else if p.1 < 1 / 2 + p.2 then p.1 ^ 2 / (2 * p.2) - (1 / 2) * p.1 / p.2 + 1 / (8 * p.2)
  else p.1 - 1 / 2 - p.2 / 2
/-- Definitional expansion of `fanY`. -/
theorem fanY_def : fanY = fun p ↦
    if p.1 < 1 / 2 then 0
    else if p.1 < 1 / 2 + p.2 then p.1 ^ 2 / (2 * p.2) - (1 / 2) * p.1 / p.2 + 1 / (8 * p.2)
    else p.1 - 1 / 2 - p.2 / 2 := (rfl)
/-- Pointwise evaluation of `fanY`. -/
@[simp, grind =] theorem fanY_apply (p : ℝ × ℝ) : fanY p =
    if p.1 < 1 / 2 then 0
    else if p.1 < 1 / 2 + p.2 then p.1 ^ 2 / (2 * p.2) - (1 / 2) * p.1 / p.2 + 1 / (8 * p.2)
    else p.1 - 1 / 2 - p.2 / 2 := (rfl)

/-- Non-entropy weak shock $u_{\mathrm{sh}}(x, t) = \mathbf{1}_{x \ge 1/2 + t/2}$ for `fanU0`. -/
def fanNonEntropyShockU (p : ℝ × ℝ) : ℝ := if p.1 < 1 / 2 + p.2 / 2 then 0 else 1
/-- Definitional expansion of `fanNonEntropyShockU`. -/
theorem fanNonEntropyShockU_def :
    fanNonEntropyShockU = fun p ↦ if p.1 < 1 / 2 + p.2 / 2 then 0 else 1 := (rfl)
/-- Pointwise evaluation of `fanNonEntropyShockU`. -/
@[simp, grind =] theorem fanNonEntropyShockU_apply (p : ℝ × ℝ) :
    fanNonEntropyShockU p = if p.1 < 1 / 2 + p.2 / 2 then 0 else 1 := (rfl)

/-- Literal printed initial datum in the Hamilton–Jacobi expansion fan statement ($0$ for
$x < 1/2$, $x$ for $x > 1/2$), discontinuous at $x = 1/2$. -/
def fanHJY0Printed (x : ℝ) : ℝ := if x < 1 / 2 then 0 else x
/-- Definitional expansion of `fanHJY0Printed`. -/
theorem fanHJY0Printed_def : fanHJY0Printed = fun x ↦ if x < 1 / 2 then 0 else x := (rfl)
/-- Pointwise evaluation of `fanHJY0Printed`. -/
@[simp, grind =] theorem fanHJY0Printed_apply (x : ℝ) :
    fanHJY0Printed x = if x < 1 / 2 then 0 else x := (rfl)

/-- Carrier bridge: `fanU (x, t)` equals `PaperLib.PDE.centeredBurgersRarefaction 0 1 t (x - 1/2)`
for every $t > 0$. -/
theorem fanU_eq_centeredBurgersRarefaction {x t : ℝ} (ht : 0 < t) :
    fanU (x, t) = PaperLib.PDE.centeredBurgersRarefaction 0 1 t (x - 1 / 2) := by
  rw [fanU_apply, PaperLib.PDE.centeredBurgersRarefaction_def]
  simp only [zero_mul, one_mul]
  split_ifs with h1 h2 h3 h4 h5 h6
  · rfl
  · linarith
  · linarith
  · have hxeq : x = 1 / 2 := by linarith
    subst hxeq; ring
  · rfl
  · linarith
  · linarith
  · have hxeq : x = 1 / 2 + t := by linarith
    subst hxeq; field_simp [ht.ne']; ring
  · rfl

/-- Closed-form min/max formula `fanU (x, t) = max 0 (min 1 ((x - 1/2) / t))` for $t > 0$. -/
theorem fanU_eq_clamp {x t : ℝ} (ht : 0 < t) :
    fanU (x, t) = max 0 (min 1 ((x - 1 / 2) / t)) := by
  rw [fanU_apply]
  split_ifs with h1 h2
  · have hd : (x - 1 / 2) / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ht.le
    rw [min_eq_right (hd.trans zero_le_one), max_eq_left hd]
  · rw [min_eq_right ((div_le_one ht).mpr (by linarith)),
      max_eq_right (div_nonneg (by linarith) ht.le)]
  · rw [min_eq_left ((one_le_div ht).mpr (by linarith)), max_eq_right zero_le_one]

/-- Continuity of `fanU` on $\mathbb{R} \times (0, \infty)$. -/
theorem continuousOn_fanU : ContinuousOn fanU (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  have hq : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) / p.2) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    (continuousOn_fst.sub continuousOn_const).div continuousOn_snd fun _ hp ↦ hp.2.ne'
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ max 0 (min 1 ((p.1 - 1 / 2) / p.2)))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
    continuous_max.comp_continuousOn
      (continuousOn_const.prodMk (continuous_min.comp_continuousOn (continuousOn_const.prodMk hq)))
  exact hc.congr fun _ hp ↦ fanU_eq_clamp hp.2

/-- Left boundary value $u(0, t) = 0$ and right-limit initial recovery
$\lim_{t \to 0^+} u(x, t) = u_0(x)$ for $x \ne 1/2$. -/
theorem fanU_boundary_and_initial :
    (∀ t : ℝ, fanU (0, t) = 0) ∧
    (∀ x : ℝ, x ≠ 1 / 2 → Tendsto (fun t ↦ fanU (x, t)) (𝓝[>] 0) (𝓝 (fanU0 x))) := by
  refine ⟨fun t ↦ by rw [fanU_apply]; norm_num, fun x hx ↦ ?_⟩
  rw [fanU0_apply]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    exact tendsto_const_nhds.congr' <| Eventually.of_forall fun _ ↦
      by dsimp only; rw [fanU_apply]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x - 1 / 2 by linarith)] with t ht
    rw [fanU_apply]
    simp only [show ¬ (x < 1 / 2) by linarith, show ¬ (x < 1 / 2 + t) by linarith [ht.2],
      ↓reduceIte]

/-- Algebraic identity rewriting the Expansion Fan middle potential as $(x - 1/2)^2 / (2 t)$. -/
theorem fanY_mid_eq {x t : ℝ} (ht : t ≠ 0) :
    x ^ 2 / (2 * t) - (1 / 2) * x / t + 1 / (8 * t) = (x - 1 / 2) ^ 2 / (2 * t) := by
  field_simp [ht]; ring

/-- Continuity of `fanY` on $\mathbb{R} \times (0, \infty)$. -/
theorem continuousOn_fanY : ContinuousOn fanY (Set.univ ×ˢ Set.Ioi (0 : ℝ)) := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ 1 / 2}
  let B : Set (ℝ × ℝ) := {p | 1 / 2 ≤ p.1 ∧ p.1 ≤ 1 / 2 + p.2}
  let C : Set (ℝ × ℝ) := {p | 1 / 2 + p.2 ≤ p.1}
  have hA : IsClosed A := isClosed_le continuous_fst continuous_const
  have hB : IsClosed B := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst (continuous_const.add continuous_snd))
  have hC : IsClosed C := isClosed_le (continuous_const.add continuous_snd) continuous_fst
  have hsub : U ⊆ A ∪ (B ∪ C) := fun p _ ↦ (le_or_gt p.1 (1 / 2)).elim Or.inl fun h ↦
    (le_or_gt p.1 (1 / 2 + p.2)).elim
      (fun h2 ↦ Or.inr (Or.inl ⟨h.le, h2⟩)) (fun h2 ↦ Or.inr (Or.inr h2.le))
  refine continuousOn_of_cover_closed hsub hA (hB.union hC) ?_ ?_
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun p ⟨hp, hpA⟩ ↦ ?_
    have ht : 0 < p.2 := hp.2; have hle : p.1 ≤ 1 / 2 := hpA
    rw [fanY_apply]
    rcases lt_or_eq_of_le hle with hlt | heq
    · simp only [hlt, ↓reduceIte]
    · simp only [show ¬ (p.1 < 1 / 2) by linarith, show p.1 < 1 / 2 + p.2 by linarith, ↓reduceIte]
      rw [fanY_mid_eq ht.ne', heq]; ring
  · refine continuousOn_of_cover_closed (s := U ∩ (B ∪ C)) (A := B) (B := C)
      (fun _ h ↦ h.2) hB hC ?_ ?_
    · have hB_cont : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 - 1 / 2) ^ 2 / (2 * p.2))
          (U ∩ (B ∪ C) ∩ B) :=
        ((continuousOn_fst.sub continuousOn_const).pow 2).div
          (continuousOn_const.mul continuousOn_snd) fun p hp ↦ by
            have : 0 < p.2 := hp.1.1.2; positivity
      refine hB_cont.congr fun p ⟨⟨hpU, _⟩, hpB⟩ ↦ ?_
      have ht : 0 < p.2 := hpU.2; have hb1 : 1 / 2 ≤ p.1 := hpB.1
      have hb2 : p.1 ≤ 1 / 2 + p.2 := hpB.2
      rw [fanY_apply]
      rcases lt_or_eq_of_le hb2 with hlt | heq
      · simp only [show ¬ (p.1 < 1 / 2) by linarith, hlt, ↓reduceIte, fanY_mid_eq ht.ne']
      · simp only [show ¬ (p.1 < 1 / 2) by linarith, show ¬ (p.1 < 1 / 2 + p.2) by linarith,
          ↓reduceIte]
        rw [heq]; field_simp [ht.ne']; ring
    · have hC_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 - 1 / 2 - p.2 / 2)
          (U ∩ (B ∪ C) ∩ C) :=
        (continuousOn_fst.sub continuousOn_const).sub (continuousOn_snd.div_const 2)
      refine hC_cont.congr fun p ⟨⟨hpU, _⟩, hpC⟩ ↦ ?_
      have ht : 0 < p.2 := hpU.2; have hge : 1 / 2 + p.2 ≤ p.1 := hpC
      rw [fanY_apply]
      simp only [show ¬ (p.1 < 1 / 2) by linarith, show ¬ (p.1 < 1 / 2 + p.2) by linarith,
        ↓reduceIte]

/-- Left boundary value $Y(0, t) = 0$, $t \to 0^+$ limit $\max(0, x - 1/2)$ of `fanY`, and
discontinuity of the printed datum `fanHJY0Printed` at $x = 1/2$. -/
theorem fanY_boundary_initial_and_printed_note :
    (∀ t : ℝ, fanY (0, t) = 0) ∧
    (∀ x : ℝ, Tendsto (fun t ↦ fanY (x, t)) (𝓝[>] 0) (𝓝 (max 0 (x - 1 / 2)))) ∧
    ¬ ContinuousAt fanHJY0Printed (1 / 2) := by
  refine ⟨fun t ↦ by rw [fanY_apply]; norm_num, fun x ↦ ?_, fun hcont ↦ ?_⟩
  · rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · rw [max_eq_left (by linarith)]
      exact tendsto_const_nhds.congr' <| Eventually.of_forall fun _ ↦
        by dsimp only; rw [fanY_apply]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hlt h).symm
    · rw [sub_self, max_self]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [fanY_apply]
      simp only [lt_irrefl, show (1 / 2 : ℝ) < 1 / 2 + t by linarith, ↓reduceIte]
      rw [fanY_mid_eq ht.ne']; ring
    · rw [max_eq_right (by linarith)]
      have ht_lim : Tendsto (fun t : ℝ ↦ x - 1 / 2 - t / 2) (𝓝[>] 0) (𝓝 (x - 1 / 2)) := by
        have h : Continuous (fun t : ℝ ↦ x - 1 / 2 - t / 2) :=
          continuous_const.sub (continuous_id.div_const 2)
        simpa using (h.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      refine ht_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < x - 1 / 2 by linarith)] with t ht
      rw [fanY_apply]
      simp only [show ¬ (x < 1 / 2) by linarith, show ¬ (x < 1 / 2 + t) by linarith [ht.2],
        ↓reduceIte]
  · have hleft : Tendsto fanHJY0Printed (𝓝[<] (1 / 2)) (𝓝 0) :=
      tendsto_const_nhds.congr' <| eventually_of_mem self_mem_nhdsWithin fun x (hx : x < 1 / 2) ↦
        by rw [fanHJY0Printed_apply]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hx h).symm
    have hval : fanHJY0Printed (1 / 2) = 1 / 2 := by rw [fanHJY0Printed_apply]; norm_num
    have h1 : Tendsto fanHJY0Printed (𝓝[<] (1 / 2)) (𝓝 (1 / 2)) := by
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2 : ℝ)))
      rwa [hval] at h0
    have h0eq : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique hleft h1
    norm_num at h0eq

/-- Global spatial differentiability `HasDerivAt (y ↦ fanY (y, t)) (fanU (x, t)) x` for every
$t > 0$ and $x \in \mathbb{R}$, together with classical inviscid Burgers and Burgers–HJ PDE
satisfaction on all three open wedges. -/
theorem fan_pde_and_potential :
    (∀ x t : ℝ, 0 < t → HasDerivAt (fun y ↦ fanY (y, t)) (fanU (x, t)) x) ∧
    IsClassicalInviscidBurgersRegion {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < 1 / 2} fanU ∧
    IsClassicalInviscidBurgersRegion
      {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 < p.1 ∧ p.1 < 1 / 2 + p.2} fanU ∧
    IsClassicalInviscidBurgersRegion {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 + p.2 < p.1} fanU ∧
    IsClassicalInviscidBurgersHJRegion {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < 1 / 2} fanY ∧
    IsClassicalInviscidBurgersHJRegion
      {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 < p.1 ∧ p.1 < 1 / 2 + p.2} fanY ∧
    IsClassicalInviscidBurgersHJRegion {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 + p.2 < p.1} fanY := by
  have hderiv : ∀ x t : ℝ, 0 < t → HasDerivAt (fun y ↦ fanY (y, t)) (fanU (x, t)) x := by
    intro x t ht
    have hI_l : ∀ y ≤ 1 / 2, fanY (y, t) = 0 := fun y hy ↦ by
      rw [fanY_apply]
      rcases lt_or_eq_of_le hy with hlt | rfl
      · simp only [hlt, ↓reduceIte]
      · simp only [lt_irrefl, show (1 / 2 : ℝ) < 1 / 2 + t by linarith, ↓reduceIte]
        rw [fanY_mid_eq ht.ne']; ring
    have hI_m : ∀ y, 1 / 2 ≤ y → y ≤ 1 / 2 + t → fanY (y, t) = (y - 1 / 2) ^ 2 / (2 * t) := by
      intro y h1 h2; rw [fanY_apply]
      rcases lt_or_eq_of_le h2 with hlt | rfl
      · simp only [not_lt.mpr h1, hlt, ↓reduceIte, fanY_mid_eq ht.ne']
      · simp only [not_lt.mpr h1, lt_irrefl, ↓reduceIte]; field_simp [ht.ne']; ring
    have hI_r : ∀ y, 1 / 2 + t ≤ y → fanY (y, t) = y - 1 / 2 - t / 2 := fun y h2 ↦ by
      rw [fanY_apply]; simp only [show ¬ (y < 1 / 2) by linarith, not_lt.mpr h2, ↓reduceIte]
    rcases lt_trichotomy x (1 / 2) with hlt | rfl | hgt
    · rw [fanU_apply]; simp only [hlt, ↓reduceIte]
      exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦ hI_l y hy.le)
    · have hfu : fanU (1 / 2, t) = 0 := by
        rw [fanU_apply]
        simp only [lt_irrefl, show (1 / 2 : ℝ) < 1 / 2 + t by linarith, ↓reduceIte]; ring
      rw [hfu]
      have hL : HasDerivWithinAt (fun y ↦ fanY (y, t)) 0 (Set.Iic (1 / 2)) (1 / 2) :=
        (hasDerivAt_const (1 / 2) (0 : ℝ)).hasDerivWithinAt.congr hI_l (hI_l _ le_rfl)
      have hR : HasDerivWithinAt (fun y ↦ fanY (y, t)) 0 (Set.Icc (1 / 2) (1 / 2 + t)) (1 / 2) :=
        ((hasDerivAt_sq_sub_div (1 / 2) (2 * t) (1 / 2)).congr_deriv
          (by ring)).hasDerivWithinAt.congr
          (fun y hy ↦ hI_m y hy.1 hy.2) (hI_m _ le_rfl (by linarith))
      exact (hL.union hR).hasDerivAt <|
        mem_of_superset (Iio_mem_nhds (show (1 / 2 : ℝ) < 1 / 2 + t by linarith)) fun y hy ↦
          (le_or_gt y (1 / 2)).elim Or.inl fun h ↦ Or.inr ⟨h.le, hy.le⟩
    · rcases lt_trichotomy x (1 / 2 + t) with hmid | rfl | hgt2
      · rw [fanU_apply]; simp only [not_lt.mpr hgt.le, hmid, ↓reduceIte]
        have hd : HasDerivAt (fun y ↦ (y - 1 / 2) ^ 2 / (2 * t)) ((x - 1 / 2) / t) x :=
          (hasDerivAt_sq_sub_div (1 / 2) (2 * t) x).congr_deriv (by field_simp [ht.ne'])
        exact hd.congr_of_eventuallyEq
          (eventually_of_mem (Filter.inter_mem (Ioi_mem_nhds hgt) (Iio_mem_nhds hmid))
            fun y hy ↦ hI_m y hy.1.le hy.2.le)
      · have hfu : fanU (1 / 2 + t, t) = 1 := by
          rw [fanU_apply]; simp only [show ¬ (1 / 2 + t < 1 / 2) by linarith, lt_irrefl, ↓reduceIte]
        rw [hfu]
        have hL : HasDerivWithinAt (fun y ↦ fanY (y, t)) 1
            (Set.Icc (1 / 2) (1 / 2 + t)) (1 / 2 + t) :=
          ((hasDerivAt_sq_sub_div (1 / 2) (2 * t) (1 / 2 + t)).congr_deriv
            (by field_simp [ht.ne']; ring)).hasDerivWithinAt.congr
            (fun y hy ↦ hI_m y hy.1 hy.2) (hI_m _ (by linarith) le_rfl)
        have hR : HasDerivWithinAt (fun y ↦ fanY (y, t)) 1 (Set.Ici (1 / 2 + t)) (1 / 2 + t) :=
          ((hasDerivAt_affine 1 (-(1 / 2) - t / 2) (1 / 2 + t)).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by ring)).hasDerivWithinAt.congr hI_r (hI_r _ le_rfl)
        exact (hL.union hR).hasDerivAt <|
          mem_of_superset (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 / 2 + t by linarith)) fun y hy ↦
            (le_or_gt y (1 / 2 + t)).elim (fun h ↦ Or.inl ⟨hy.le, h⟩) fun h ↦ Or.inr h.le
      · rw [fanU_apply]
        simp only [show ¬ (x < 1 / 2) by linarith, show ¬ (x < 1 / 2 + t) by linarith, ↓reduceIte]
        have hd : HasDerivAt (fun y : ℝ ↦ y - 1 / 2 - t / 2) 1 x :=
          (hasDerivAt_affine 1 (-(1 / 2) - t / 2) x).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ by ring)
        exact hd.congr_of_eventuallyEq
          (eventually_of_mem (Ioi_mem_nhds hgt2) fun y hy ↦ hI_r y hy.le)
  have hO1 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ p.1 < 1 / 2} :=
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_fst continuous_const)
  have hO2 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 < p.1 ∧ p.1 < 1 / 2 + p.2} :=
    (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst (continuous_const.add continuous_snd)))
  have hO3 : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ 1 / 2 + p.2 < p.1} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_const.add continuous_snd) continuous_fst)
  have hMid := burgers_and_hj_of_ramp_open hO2 (u := fanU) (Y := fanY) 1 0 (1 / 2) 0
    (fun _ hp ↦ by linarith [hp.1])
    (fun p hp ↦ by rw [fanU_apply]; simp only [show ¬ (p.1 < 1 / 2) by linarith [hp.2.1],
      hp.2.2, ↓reduceIte]; ring)
    (fun p hp ↦ by rw [fanY_apply]; simp only [show ¬ (p.1 < 1 / 2) by linarith [hp.2.1],
      hp.2.2, ↓reduceIte, fanY_mid_eq hp.1.ne']; ring)
  refine ⟨hderiv,
    burgers_of_const_open hO1 0 fun p hp ↦ by rw [fanU_apply]; simp only [hp.2, ↓reduceIte],
    hMid.1,
    burgers_of_const_open hO3 1 fun p hp ↦ by
      rw [fanU_apply]
      simp only [show ¬ (p.1 < 1 / 2) by linarith [hp.1, hp.2],
        show ¬ (p.1 < 1 / 2 + p.2) by linarith [hp.2], ↓reduceIte],
    (hj_of_affine_open hO1 (Y := fanY) (u := fun _ ↦ 0) 0 0
      (fun p hp ↦ by rw [fanY_apply]; simp only [hp.2, ↓reduceIte]; ring) fun _ _ ↦ rfl).2,
    hMid.2.2,
    (hj_of_affine_open hO3 (Y := fanY) (u := fun _ ↦ 1) 1 (-(1 / 2))
      (fun p hp ↦ by
        rw [fanY_apply]
        simp only [show ¬ (p.1 < 1 / 2) by linarith [hp.1, hp.2],
          show ¬ (p.1 < 1 / 2 + p.2) by linarith [hp.2], ↓reduceIte]; ring) fun _ _ ↦ rfl).2⟩

/-- Non-uniqueness witnesses for the Expansion Fan Riemann problem: both the expansive shock
$(0, 1)$ at speed $1/2$ and the standing shock $(-1, 1)$ at speed $0$ satisfy Rankine–Hugoniot
yet fail strict Lax shock admissibility and quadratic shock entropy dissipation. -/
theorem fan_weak_nonuniqueness_witnesses :
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (1 / 2) 0 1 ∧
      ¬ TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 0 1 ∧
      ¬ MeasureTheory.SatisfiesShockEntropyDissipation
        TauCeti.PDE.burgersFlux (fun v ↦ (1 / 3 : ℝ) * v ^ 3) (1 / 2) 0 1 ∧
      IsClassicalInviscidBurgersRegion {p : ℝ × ℝ | p.1 ≠ 1 / 2 + p.2 / 2}
        fanNonEntropyShockU) ∧
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux 0 (-1) 1 ∧
      ¬ TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux (-1) 1 ∧
      ¬ MeasureTheory.SatisfiesShockEntropyDissipation
        TauCeti.PDE.burgersFlux (fun v ↦ (1 / 3 : ℝ) * v ^ 3) 0 (-1) 1) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.burgersFlux_apply,
      TauCeti.PDE.burgersFlux_apply, smul_eq_mul]; norm_num
  · rw [TauCeti.PDE.isStrictLaxShock_burgersFlux_iff]; norm_num
  · rw [MeasureTheory.satisfiesShockEntropyDissipation_iff, TauCeti.PDE.burgersFlux_apply,
      TauCeti.PDE.burgersFlux_apply]; norm_num
  · intro x t hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact burgers_of_const_open
        (isOpen_lt continuous_fst (continuous_const.add (continuous_snd.div_const 2))) 0
        (fun p hp ↦ by
          rw [fanNonEntropyShockU_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hp h) x t hlt
    · exact burgers_of_const_open
        (isOpen_lt (continuous_const.add (continuous_snd.div_const 2)) continuous_fst) 1
        (fun p hp ↦ by
          rw [fanNonEntropyShockU_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hp.le)) x t hgt
  · rw [MeasureTheory.satisfiesRankineHugoniot_iff, TauCeti.PDE.burgersFlux_apply,
      TauCeti.PDE.burgersFlux_apply, smul_eq_mul]; norm_num
  · exact TauCeti.PDE.not_isStrictLaxShock_burgersFlux_neg_one_one
  · rw [MeasureTheory.satisfiesShockEntropyDissipation_iff, TauCeti.PDE.burgersFlux_apply,
      TauCeti.PDE.burgersFlux_apply]; norm_num

end ExpansionFanExample

/-! ### Example 2: Shock -/

section ShockExample

/-- Shock trajectory $x_s(t) = 1/2 + t/2$. -/
def shockPos (t : ℝ) : ℝ := 1 / 2 + t / 2
/-- Definitional expansion of `shockPos`. -/
theorem shockPos_def : shockPos = fun t ↦ 1 / 2 + t / 2 := (rfl)
/-- Pointwise evaluation of `shockPos`. -/
@[simp, grind =] theorem shockPos_apply (t : ℝ) : shockPos t = 1 / 2 + t / 2 := (rfl)

/-- Initial Riemann datum $u_0(x) = \mathbf{1}_{x < 1/2}$ for the Shock benchmark. -/
def shockU0 (x : ℝ) : ℝ := if x < 1 / 2 then 1 else 0
/-- Definitional expansion of `shockU0`. -/
theorem shockU0_def : shockU0 = fun x ↦ if x < 1 / 2 then 1 else 0 := (rfl)
/-- Pointwise evaluation of `shockU0`. -/
@[simp, grind =] theorem shockU0_apply (x : ℝ) : shockU0 x = if x < 1 / 2 then 1 else 0 := (rfl)

/-- Exact traveling shock entropy solution $u(x, t) = \mathbf{1}_{x < 1/2 + t/2}$. -/
def shockU (p : ℝ × ℝ) : ℝ := if p.1 < shockPos p.2 then 1 else 0
/-- Definitional expansion of `shockU`. -/
theorem shockU_def : shockU = fun p ↦ if p.1 < shockPos p.2 then 1 else 0 := (rfl)
/-- Pointwise evaluation of `shockU`. -/
@[simp, grind =] theorem shockU_apply (p : ℝ × ℝ) :
    shockU p = if p.1 < shockPos p.2 then 1 else 0 := (rfl)

/-- Initial Burgers–Hamilton–Jacobi potential $Y_0(x) = \min(x, 1/2)$ for the Shock benchmark. -/
def shockY0 (x : ℝ) : ℝ := if x < 1 / 2 then x else 1 / 2
/-- Definitional expansion of `shockY0`. -/
theorem shockY0_def : shockY0 = fun x ↦ if x < 1 / 2 then x else 1 / 2 := (rfl)
/-- Pointwise evaluation of `shockY0`. -/
@[simp, grind =] theorem shockY0_apply (x : ℝ) :
    shockY0 x = if x < 1 / 2 then x else 1 / 2 := (rfl)

/-- Exact continuous potential $Y(x, t) = \min(x - t/2, 1/2)$ for the Shock benchmark. -/
def shockY (p : ℝ × ℝ) : ℝ := if p.1 < shockPos p.2 then p.1 - p.2 / 2 else 1 / 2
/-- Definitional expansion of `shockY`. -/
theorem shockY_def : shockY = fun p ↦ if p.1 < shockPos p.2 then p.1 - p.2 / 2 else 1 / 2 := (rfl)
/-- Pointwise evaluation of `shockY`. -/
@[simp, grind =] theorem shockY_apply (p : ℝ × ℝ) :
    shockY p = if p.1 < shockPos p.2 then p.1 - p.2 / 2 else 1 / 2 := (rfl)

/-- Shock speed $x_s'(t) = 1/2$, Rankine–Hugoniot, strict Lax shock, and quadratic entropy
dissipation for the single traveling shock $(1, 0)$ at speed $1/2$. -/
theorem shock_rankineHugoniot_and_lax (t : ℝ) :
    HasDerivAt shockPos (1 / 2) t ∧
    TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux 1 0 = 1 / 2 ∧
    MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (1 / 2) 1 0 ∧
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 1 0 ∧
    MeasureTheory.SatisfiesShockEntropyDissipation
      TauCeti.PDE.burgersFlux (fun v ↦ (1 / 3 : ℝ) * v ^ 3) (1 / 2) 1 0 := by
  have hadm := (burgers_rankineHugoniot_and_strictLaxShock_iff (1 / 2) 1 0).mpr
    ⟨by norm_num, by norm_num⟩
  exact ⟨(hasDerivAt_affine (1 / 2) (1 / 2) t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [shockPos_apply]; ring),
    by rw [TauCeti.PDE.rankineHugoniotSpeed_burgersFlux one_ne_zero]; norm_num,
    hadm.1, hadm.2, by
      rw [MeasureTheory.satisfiesShockEntropyDissipation_iff, TauCeti.PDE.burgersFlux_apply,
        TauCeti.PDE.burgersFlux_apply]; norm_num⟩

/-- Exact properties of the Shock benchmark: minimum identity and global continuity of `shockY`,
initial/boundary values ($u(0, t) = 1$ and $Y(0, t) = -t/2$ for $t \ge 0$), and Burgers plus
Burgers–HJ PDEs off $x = 1/2 + t/2$. -/
theorem shock_properties :
    (∀ p : ℝ × ℝ, shockY p = min (p.1 - p.2 / 2) (1 / 2)) ∧
    Continuous shockY ∧
    (∀ x : ℝ, shockU (x, 0) = shockU0 x ∧ shockY (x, 0) = shockY0 x) ∧
    (∀ t : ℝ, 0 ≤ t → shockU (0, t) = 1 ∧ shockY (0, t) = -(t / 2)) ∧
    IsClassicalInviscidBurgersRegion {p : ℝ × ℝ | p.1 ≠ shockPos p.2} shockU ∧
    (∀ x t : ℝ, x ≠ shockPos t → partialX shockY x t = shockU (x, t)) ∧
    IsClassicalInviscidBurgersHJRegion {p : ℝ × ℝ | p.1 ≠ shockPos p.2} shockY := by
  have hmin : ∀ p : ℝ × ℝ, shockY p = min (p.1 - p.2 / 2) (1 / 2) := fun p ↦ by
    rw [shockY_apply, shockPos_apply]
    split_ifs <;> [exact (min_eq_left (by linarith)).symm; exact (min_eq_right (by linarith)).symm]
  have hcont : Continuous shockY := by
    rw [show shockY = fun p : ℝ × ℝ ↦ min (p.1 - p.2 / 2) (1 / 2) from funext hmin]
    exact (continuous_fst.sub (continuous_snd.div_const 2)).min continuous_const
  have hO1 : IsOpen {p : ℝ × ℝ | p.1 < shockPos p.2} :=
    isOpen_lt continuous_fst (continuous_const.add (continuous_snd.div_const 2))
  have hO2 : IsOpen {p : ℝ × ℝ | shockPos p.2 < p.1} :=
    isOpen_lt (continuous_const.add (continuous_snd.div_const 2)) continuous_fst
  have hL := hj_of_affine_open hO1 (Y := shockY) (u := shockU) 1 0
    (fun p (hp : p.1 < shockPos p.2) ↦ by rw [shockY_apply]; simp only [hp, ↓reduceIte]; ring)
    (fun p (hp : p.1 < shockPos p.2) ↦ by rw [shockU_apply]; simp only [hp, ↓reduceIte])
  have hR := hj_of_affine_open hO2 (Y := shockY) (u := shockU) 0 (1 / 2)
    (fun p (hp : shockPos p.2 < p.1) ↦ by
      rw [shockY_apply]; simp only [not_lt.mpr hp.le, ↓reduceIte]; ring)
    (fun p (hp : shockPos p.2 < p.1) ↦ by
      rw [shockU_apply]; simp only [not_lt.mpr hp.le, ↓reduceIte])
  refine ⟨hmin, hcont,
    fun x ↦ ⟨by rw [shockU_apply, shockU0_apply, shockPos_apply]; ring_nf,
      by rw [shockY_apply, shockY0_apply, shockPos_apply]; ring_nf⟩,
    fun t ht ↦ by
      have h0 : (0 : ℝ) < shockPos t := by rw [shockPos_apply]; linarith
      exact ⟨by rw [shockU_apply]; simp only [h0, ↓reduceIte],
        by rw [shockY_apply]; simp only [h0, ↓reduceIte]; ring⟩,
    fun x t hne ↦ (lt_or_gt_of_ne hne).elim
      (burgers_of_const_open hO1 1
        (fun p (hp : p.1 < shockPos p.2) ↦ by rw [shockU_apply]; simp only [hp, ↓reduceIte]) x t)
      (burgers_of_const_open hO2 0
        (fun p (hp : shockPos p.2 < p.1) ↦ by
          rw [shockU_apply]; simp only [not_lt.mpr hp.le, ↓reduceIte]) x t),
    fun x t hne ↦ (lt_or_gt_of_ne hne).elim (hL.1 x t) (hR.1 x t),
    fun x t hne ↦ (lt_or_gt_of_ne hne).elim (hL.2 x t) (hR.2 x t)⟩

end ShockExample

/-! ### Example 3: Double Shock and Erratum 3 -/

section DoubleShockExample

/-- First pre-merge shock trajectory $x_1(t) = 1/4 + (3/4) t$. -/
def doubleShockPos1 (t : ℝ) : ℝ := 1 / 4 + 3 / 4 * t
/-- Definitional expansion of `doubleShockPos1`. -/
theorem doubleShockPos1_def : doubleShockPos1 = fun t ↦ 1 / 4 + 3 / 4 * t := (rfl)
/-- Pointwise evaluation of `doubleShockPos1`. -/
@[simp, grind =] theorem doubleShockPos1_apply (t : ℝ) :
    doubleShockPos1 t = 1 / 4 + 3 / 4 * t := (rfl)

/-- Second pre-merge shock trajectory $x_2(t) = 1/2 + (1/4) t$. -/
def doubleShockPos2 (t : ℝ) : ℝ := 1 / 2 + 1 / 4 * t
/-- Definitional expansion of `doubleShockPos2`. -/
theorem doubleShockPos2_def : doubleShockPos2 = fun t ↦ 1 / 2 + 1 / 4 * t := (rfl)
/-- Pointwise evaluation of `doubleShockPos2`. -/
@[simp, grind =] theorem doubleShockPos2_apply (t : ℝ) :
    doubleShockPos2 t = 1 / 2 + 1 / 4 * t := (rfl)

/-- Post-merge shock trajectory $x_m(t) = 5/8 + (1/2)(t - 1/2)$. -/
def doubleShockMergedPos (t : ℝ) : ℝ := 5 / 8 + 1 / 2 * (t - 1 / 2)
/-- Definitional expansion of `doubleShockMergedPos`. -/
theorem doubleShockMergedPos_def :
    doubleShockMergedPos = fun t ↦ 5 / 8 + 1 / 2 * (t - 1 / 2) := (rfl)
/-- Pointwise evaluation of `doubleShockMergedPos`. -/
@[simp, grind =] theorem doubleShockMergedPos_apply (t : ℝ) :
    doubleShockMergedPos t = 5 / 8 + 1 / 2 * (t - 1 / 2) := (rfl)

/-- Three-state initial datum $(1, 1/2, 0)$ for the Double Shock benchmark. -/
def doubleShockU0 (x : ℝ) : ℝ := if x < 1 / 4 then 1 else if x < 1 / 2 then 1 / 2 else 0
/-- Definitional expansion of `doubleShockU0`. -/
theorem doubleShockU0_def :
    doubleShockU0 = fun x ↦ if x < 1 / 4 then 1 else if x < 1 / 2 then 1 / 2 else 0 := (rfl)
/-- Pointwise evaluation of `doubleShockU0`. -/
@[simp, grind =] theorem doubleShockU0_apply (x : ℝ) :
    doubleShockU0 x = if x < 1 / 4 then 1 else if x < 1 / 2 then 1 / 2 else 0 := (rfl)

/-- Exact entropy velocity solution $u(x, t)$ for the Double Shock benchmark. -/
def doubleShockU (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 / 2 then
    if p.1 < doubleShockPos1 p.2 then 1 else if p.1 < doubleShockPos2 p.2 then 1 / 2 else 0
  else if p.1 < doubleShockMergedPos p.2 then 1 else 0
/-- Definitional expansion of `doubleShockU`. -/
theorem doubleShockU_def : doubleShockU = fun p ↦
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then 1 else if p.1 < doubleShockPos2 p.2 then 1 / 2 else 0
    else if p.1 < doubleShockMergedPos p.2 then 1 else 0 := (rfl)
/-- Pointwise evaluation of `doubleShockU`. -/
@[simp, grind =] theorem doubleShockU_apply (p : ℝ × ℝ) : doubleShockU p =
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then 1 else if p.1 < doubleShockPos2 p.2 then 1 / 2 else 0
    else if p.1 < doubleShockMergedPos p.2 then 1 else 0 := (rfl)

/-- Initial Burgers–Hamilton–Jacobi potential $Y_0(x)$ for the Double Shock benchmark. -/
def doubleShockY0 (x : ℝ) : ℝ :=
  if x < 1 / 4 then x else if x < 1 / 2 then x / 2 + 1 / 8 else 3 / 8
/-- Definitional expansion of `doubleShockY0`. -/
theorem doubleShockY0_def : doubleShockY0 = fun x ↦
    if x < 1 / 4 then x else if x < 1 / 2 then x / 2 + 1 / 8 else 3 / 8 := (rfl)
/-- Pointwise evaluation of `doubleShockY0`. -/
@[simp, grind =] theorem doubleShockY0_apply (x : ℝ) : doubleShockY0 x =
    if x < 1 / 4 then x else if x < 1 / 2 then x / 2 + 1 / 8 else 3 / 8 := (rfl)

/-- Exact globally continuous potential $Y(x, t)$ for the Double Shock benchmark, using the true
merged shock locus `doubleShockMergedPos t = 5/8 + (1/2)(t - 1/2)` for $t \ge 1/2$. -/
def doubleShockY (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 / 2 then
    if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
    else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
  else if p.1 < doubleShockMergedPos p.2 then p.1 - p.2 / 2 else 3 / 8
/-- Definitional expansion of `doubleShockY`. -/
theorem doubleShockY_def : doubleShockY = fun p ↦
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
      else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
    else if p.1 < doubleShockMergedPos p.2 then p.1 - p.2 / 2 else 3 / 8 := (rfl)
/-- Pointwise evaluation of `doubleShockY`. -/
@[simp, grind =] theorem doubleShockY_apply (p : ℝ × ℝ) : doubleShockY p =
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
      else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
    else if p.1 < doubleShockMergedPos p.2 then p.1 - p.2 / 2 else 3 / 8 := (rfl)

/-- Literal printed Double Shock potential with the erratum locus $5/8 + (t - 1/2)$ (speed $1$)
for $t > 1/2$. -/
def doubleShockYPrinted (p : ℝ × ℝ) : ℝ :=
  if p.2 < 1 / 2 then
    if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
    else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
  else if p.1 < 5 / 8 + (p.2 - 1 / 2) then p.1 - p.2 / 2 else 3 / 8
/-- Definitional expansion of `doubleShockYPrinted`. -/
theorem doubleShockYPrinted_def : doubleShockYPrinted = fun p ↦
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
      else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
    else if p.1 < 5 / 8 + (p.2 - 1 / 2) then p.1 - p.2 / 2 else 3 / 8 := (rfl)
/-- Pointwise evaluation of `doubleShockYPrinted`. -/
@[simp, grind =] theorem doubleShockYPrinted_apply (p : ℝ × ℝ) : doubleShockYPrinted p =
    if p.2 < 1 / 2 then
      if p.1 < doubleShockPos1 p.2 then p.1 - p.2 / 2
      else if p.1 < doubleShockPos2 p.2 then p.1 / 2 + 1 / 8 - p.2 / 8 else 3 / 8
    else if p.1 < 5 / 8 + (p.2 - 1 / 2) then p.1 - p.2 / 2 else 3 / 8 := (rfl)

/-- Exact shock collision $(x_m, t_m) = (5/8, 1/2)$ and Rankine–Hugoniot plus strict Lax shock
admissibility for all three shock segments ($s_1 = 3/4$, $s_2 = 1/4$, $s = 1/2$). -/
theorem doubleShock_merge_and_admissibility (t : ℝ) :
    (doubleShockPos1 t = doubleShockPos2 t ↔ t = 1 / 2) ∧
    doubleShockPos1 (1 / 2) = 5 / 8 ∧ doubleShockPos2 (1 / 2) = 5 / 8 ∧
    doubleShockMergedPos (1 / 2) = 5 / 8 ∧
    HasDerivAt doubleShockPos1 (3 / 4) t ∧ HasDerivAt doubleShockPos2 (1 / 4) t ∧
    HasDerivAt doubleShockMergedPos (1 / 2) t ∧
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (3 / 4) 1 (1 / 2) ∧
      TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 1 (1 / 2)) ∧
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (1 / 4) (1 / 2) 0 ∧
      TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux (1 / 2) 0) ∧
    (MeasureTheory.SatisfiesRankineHugoniot TauCeti.PDE.burgersFlux (1 / 2) 1 0 ∧
      TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux 1 0) :=
  ⟨⟨fun h ↦ by rw [doubleShockPos1_apply, doubleShockPos2_apply] at h; linarith,
      fun h ↦ by subst h; rw [doubleShockPos1_apply, doubleShockPos2_apply]; ring⟩,
    by rw [doubleShockPos1_apply]; ring, by rw [doubleShockPos2_apply]; ring,
    by rw [doubleShockMergedPos_apply]; ring,
    (hasDerivAt_affine (3 / 4) (1 / 4) t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [doubleShockPos1_apply]; ring),
    (hasDerivAt_affine (1 / 4) (1 / 2) t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [doubleShockPos2_apply]; ring),
    (hasDerivAt_affine (1 / 2) (3 / 8) t).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by rw [doubleShockMergedPos_apply]; ring),
    (burgers_rankineHugoniot_and_strictLaxShock_iff (3 / 4) 1 (1 / 2)).mpr
      ⟨by norm_num, by norm_num⟩,
    (burgers_rankineHugoniot_and_strictLaxShock_iff (1 / 4) (1 / 2) 0).mpr
      ⟨by norm_num, by norm_num⟩,
    (burgers_rankineHugoniot_and_strictLaxShock_iff (1 / 2) 1 0).mpr
      ⟨by norm_num, by norm_num⟩⟩

/-- Closed-form minimum representation of `doubleShockY`, global continuity across every shock and
across $t = 1/2$, initial/boundary recovery, and Burgers / Burgers–HJ PDE satisfaction on all five
open space-time regions. -/
theorem doubleShock_properties :
    (∀ p : ℝ × ℝ, doubleShockY p = min (p.1 - p.2 / 2) (min (p.1 / 2 + 1 / 8 - p.2 / 8) (3 / 8))) ∧
    Continuous doubleShockY ∧
    (∀ x : ℝ, doubleShockU (x, 0) = doubleShockU0 x ∧ doubleShockY (x, 0) = doubleShockY0 x) ∧
    (∀ t : ℝ, 0 ≤ t → doubleShockU (0, t) = 1 ∧ doubleShockY (0, t) = -(t / 2)) ∧
    IsClassicalInviscidBurgersRegion
      {p : ℝ × ℝ | (p.2 < 1 / 2 ∧ p.1 ≠ doubleShockPos1 p.2 ∧ p.1 ≠ doubleShockPos2 p.2) ∨
        (1 / 2 < p.2 ∧ p.1 ≠ doubleShockMergedPos p.2)} doubleShockU ∧
    (∀ x t : ℝ, ((t < 1 / 2 ∧ x ≠ doubleShockPos1 t ∧ x ≠ doubleShockPos2 t) ∨
        (1 / 2 < t ∧ x ≠ doubleShockMergedPos t)) →
      partialX doubleShockY x t = doubleShockU (x, t)) ∧
    IsClassicalInviscidBurgersHJRegion
      {p : ℝ × ℝ | (p.2 < 1 / 2 ∧ p.1 ≠ doubleShockPos1 p.2 ∧ p.1 ≠ doubleShockPos2 p.2) ∨
        (1 / 2 < p.2 ∧ p.1 ≠ doubleShockMergedPos p.2)} doubleShockY := by
  have hmin : ∀ p : ℝ × ℝ,
      doubleShockY p = min (p.1 - p.2 / 2) (min (p.1 / 2 + 1 / 8 - p.2 / 8) (3 / 8)) := by
    intro ⟨x, t⟩
    rw [doubleShockY_apply, doubleShockPos1_apply, doubleShockPos2_apply,
      doubleShockMergedPos_apply]
    split_ifs with ht h1 h2 h3
    · rw [min_eq_left (le_min (by linarith) (by linarith))]
    · rw [min_eq_left (show x / 2 + 1 / 8 - t / 8 ≤ 3 / 8 by linarith),
        min_eq_right (show x / 2 + 1 / 8 - t / 8 ≤ x - t / 2 by linarith)]
    · rw [min_eq_right (show (3 / 8 : ℝ) ≤ x / 2 + 1 / 8 - t / 8 by linarith),
        min_eq_right (show (3 / 8 : ℝ) ≤ x - t / 2 by linarith)]
    · rw [min_eq_left (le_min (by linarith) (by linarith))]
    · rw [min_eq_right (show (3 / 8 : ℝ) ≤ x / 2 + 1 / 8 - t / 8 by linarith),
        min_eq_right (show (3 / 8 : ℝ) ≤ x - t / 2 by linarith)]
  have hcont : Continuous doubleShockY := by
    rw [show doubleShockY = fun p : ℝ × ℝ ↦
      min (p.1 - p.2 / 2) (min (p.1 / 2 + 1 / 8 - p.2 / 8) (3 / 8)) from funext hmin]
    exact (continuous_fst.sub (continuous_snd.div_const 2)).min
      (((continuous_fst.div_const 2).add continuous_const).sub
        (continuous_snd.div_const 8) |>.min continuous_const)
  have hreg : ∀ (D : Set (ℝ × ℝ)) (a c : ℝ), IsOpen D →
      (∀ p ∈ D, doubleShockU p = a) →
      (∀ p ∈ D, doubleShockY p = a * p.1 - (a ^ 2 / 2) * p.2 + c) →
      IsClassicalInviscidBurgersRegion D doubleShockU ∧
      (∀ x t, (x, t) ∈ D → partialX doubleShockY x t = doubleShockU (x, t)) ∧
      IsClassicalInviscidBurgersHJRegion D doubleShockY := fun D a c hD hU hY ↦
    let hHJ := hj_of_affine_open hD a c hY hU
    ⟨burgers_of_const_open hD a hU, hHJ.1, hHJ.2⟩
  have h1 := hreg {p | p.2 < 1 / 2 ∧ p.1 < doubleShockPos1 p.2} 1 0
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt continuous_fst (continuous_const.add (continuous_const.mul continuous_snd))))
    (fun p hp ↦ by rw [doubleShockU_apply]; simp only [hp.1, hp.2, ↓reduceIte])
    (fun p hp ↦ by rw [doubleShockY_apply]; simp only [hp.1, hp.2, ↓reduceIte]; ring)
  have h2 := hreg {p | p.2 < 1 / 2 ∧ doubleShockPos1 p.2 < p.1 ∧ p.1 < doubleShockPos2 p.2}
    (1 / 2) (1 / 8)
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst).inter
        (isOpen_lt continuous_fst (continuous_const.add (continuous_const.mul continuous_snd)))))
    (fun p hp ↦ by
      rw [doubleShockU_apply]; simp only [hp.1, not_lt.mpr hp.2.1.le, hp.2.2, ↓reduceIte])
    (fun p hp ↦ by
      rw [doubleShockY_apply]; simp only [hp.1, not_lt.mpr hp.2.1.le, hp.2.2, ↓reduceIte]; ring)
  have h3 := hreg {p | p.2 < 1 / 2 ∧ doubleShockPos2 p.2 < p.1} 0 (3 / 8)
    ((isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (continuous_const.add (continuous_const.mul continuous_snd)) continuous_fst))
    (fun p hp ↦ by
      rw [doubleShockU_apply]
      have h1' : ¬ (p.1 < doubleShockPos1 p.2) := by
        rw [doubleShockPos1_apply]; have h2' : 1 / 2 + 1 / 4 * p.2 < p.1 := hp.2
        have ht' : p.2 < 1 / 2 := hp.1; linarith
      simp only [hp.1, h1', not_lt.mpr hp.2.le, ↓reduceIte])
    (fun p hp ↦ by
      rw [doubleShockY_apply]
      have h1' : ¬ (p.1 < doubleShockPos1 p.2) := by
        rw [doubleShockPos1_apply]; have h2' : 1 / 2 + 1 / 4 * p.2 < p.1 := hp.2
        have ht' : p.2 < 1 / 2 := hp.1; linarith
      simp only [hp.1, h1', not_lt.mpr hp.2.le, ↓reduceIte]; ring)
  have h4 := hreg {p | 1 / 2 < p.2 ∧ p.1 < doubleShockMergedPos p.2} 1 0
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst
        (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const)))))
    (fun p hp ↦ by rw [doubleShockU_apply]; simp only [not_lt.mpr hp.1.le, hp.2, ↓reduceIte])
    (fun p hp ↦ by rw [doubleShockY_apply]; simp only [not_lt.mpr hp.1.le, hp.2, ↓reduceIte]; ring)
  have h5 := hreg {p | 1 / 2 < p.2 ∧ doubleShockMergedPos p.2 < p.1} 0 (3 / 8)
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt
        (continuous_const.add (continuous_const.mul (continuous_snd.sub continuous_const)))
        continuous_fst))
    (fun p hp ↦ by
      rw [doubleShockU_apply]; simp only [not_lt.mpr hp.1.le, not_lt.mpr hp.2.le, ↓reduceIte])
    (fun p hp ↦ by
      rw [doubleShockY_apply]; simp only [not_lt.mpr hp.1.le, not_lt.mpr hp.2.le, ↓reduceIte]; ring)
  have hcases : ∀ {P : ℝ × ℝ → Prop},
      (∀ p, p.2 < 1 / 2 ∧ p.1 < doubleShockPos1 p.2 → P p) →
      (∀ p, p.2 < 1 / 2 ∧ doubleShockPos1 p.2 < p.1 ∧ p.1 < doubleShockPos2 p.2 → P p) →
      (∀ p, p.2 < 1 / 2 ∧ doubleShockPos2 p.2 < p.1 → P p) →
      (∀ p, 1 / 2 < p.2 ∧ p.1 < doubleShockMergedPos p.2 → P p) →
      (∀ p, 1 / 2 < p.2 ∧ doubleShockMergedPos p.2 < p.1 → P p) →
      ∀ p, ((p.2 < 1 / 2 ∧ p.1 ≠ doubleShockPos1 p.2 ∧ p.1 ≠ doubleShockPos2 p.2) ∨
        (1 / 2 < p.2 ∧ p.1 ≠ doubleShockMergedPos p.2)) → P p := fun hp1 hp2 hp3 hp4 hp5 p hp ↦ by
    rcases hp with ⟨ht, hne1, hne2⟩ | ⟨ht, hne⟩
    · rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · exact hp1 p ⟨ht, hlt1⟩
      · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
        · exact hp2 p ⟨ht, hgt1, hlt2⟩
        · exact hp3 p ⟨ht, hgt2⟩
    · exact (lt_or_gt_of_ne hne).elim (fun h ↦ hp4 p ⟨ht, h⟩) (fun h ↦ hp5 p ⟨ht, h⟩)
  refine ⟨hmin, hcont,
    fun x ↦ ⟨by
        rw [doubleShockU_apply, doubleShockU0_apply, doubleShockPos1_apply, doubleShockPos2_apply]
        norm_num,
      by
        rw [doubleShockY_apply, doubleShockY0_apply, doubleShockPos1_apply, doubleShockPos2_apply]
        norm_num⟩,
    fun t ht ↦ ?_,
    fun x t h ↦ hcases (fun p ↦ h1.1 p.1 p.2) (fun p ↦ h2.1 p.1 p.2) (fun p ↦ h3.1 p.1 p.2)
      (fun p ↦ h4.1 p.1 p.2) (fun p ↦ h5.1 p.1 p.2) (x, t) h,
    fun x t h ↦ hcases (fun p ↦ h1.2.1 p.1 p.2) (fun p ↦ h2.2.1 p.1 p.2) (fun p ↦ h3.2.1 p.1 p.2)
      (fun p ↦ h4.2.1 p.1 p.2) (fun p ↦ h5.2.1 p.1 p.2) (x, t) h,
    fun x t h ↦ hcases (fun p ↦ h1.2.2 p.1 p.2) (fun p ↦ h2.2.2 p.1 p.2) (fun p ↦ h3.2.2 p.1 p.2)
      (fun p ↦ h4.2.2 p.1 p.2) (fun p ↦ h5.2.2 p.1 p.2) (x, t) h⟩
  · by_cases ht2 : t < 1 / 2
    · have hp1 : (0 : ℝ) < doubleShockPos1 t := by rw [doubleShockPos1_apply]; linarith
      exact ⟨by rw [doubleShockU_apply]; simp only [ht2, hp1, ↓reduceIte],
        by rw [doubleShockY_apply]; simp only [ht2, hp1, ↓reduceIte]; ring⟩
    · have hpm : (0 : ℝ) < doubleShockMergedPos t := by rw [doubleShockMergedPos_apply]; linarith
      exact ⟨by rw [doubleShockU_apply]; simp only [ht2, hpm, ↓reduceIte],
        by rw [doubleShockY_apply]; simp only [ht2, hpm, ↓reduceIte]; ring⟩

/-- **Erratum 3 refutation**: for every $t > 1/2$, along the printed post-merge locus
$x_p(t) = 5/8 + (t - 1/2)$, `doubleShockYPrinted` is discontinuous (left limit $1/8 + t/2 \ne 3/8$)
and has spatial derivative $1 \ne 0 = u(x, t)$ on the intermediate wedge. -/
theorem doubleShockYPrinted_erratum_refutation {t : ℝ} (ht : 1 / 2 < t) :
    let xp : ℝ := 5 / 8 + (t - 1 / 2)
    Tendsto (fun x ↦ doubleShockYPrinted (x, t)) (𝓝[<] xp) (𝓝 (1 / 8 + t / 2)) ∧
    Tendsto (fun x ↦ doubleShockYPrinted (x, t)) (𝓝[>] xp) (𝓝 (3 / 8)) ∧
    (1 / 8 + t / 2 ≠ (3 / 8 : ℝ)) ∧
    ¬ ContinuousAt doubleShockYPrinted (xp, t) ∧
    ∀ x : ℝ, doubleShockMergedPos t < x → x < xp →
      partialX doubleShockYPrinted x t = 1 ∧ doubleShockU (x, t) = 0 := by
  intro xp
  have hnt : ¬ (t < 1 / 2) := not_lt.mpr ht.le
  have hleft : Tendsto (fun x ↦ doubleShockYPrinted (x, t)) (𝓝[<] xp) (𝓝 (1 / 8 + t / 2)) := by
    have hlin : Tendsto (fun x : ℝ ↦ x - t / 2) (𝓝[<] xp) (𝓝 (1 / 8 + t / 2)) := by
      have h0 : ContinuousAt (fun x : ℝ ↦ x - t / 2) xp := continuousAt_id.sub continuousAt_const
      have h1 := h0.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio xp))
      rwa [show xp - t / 2 = 1 / 8 + t / 2 by simp only [xp]; ring] at h1
    refine hlin.congr' <| eventually_of_mem self_mem_nhdsWithin fun x (hx : x < xp) ↦ ?_
    dsimp only; rw [doubleShockYPrinted_apply]
    simp only [hnt, show x < 5 / 8 + (t - 1 / 2) from hx, ↓reduceIte]
  have hright : Tendsto (fun x ↦ doubleShockYPrinted (x, t)) (𝓝[>] xp) (𝓝 (3 / 8)) := by
    refine tendsto_const_nhds.congr' <|
      eventually_of_mem self_mem_nhdsWithin fun x (hx : xp < x) ↦ ?_
    dsimp only; rw [doubleShockYPrinted_apply]
    simp only [hnt, show ¬ (x < 5 / 8 + (t - 1 / 2)) from not_lt.mpr hx.le, ↓reduceIte]
  have hne : 1 / 8 + t / 2 ≠ (3 / 8 : ℝ) := by linarith
  refine ⟨hleft, hright, hne, fun hcont ↦ ?_, fun x hx1 hx2 ↦ ?_⟩
  · have hslice : ContinuousAt (fun x : ℝ ↦ doubleShockYPrinted (x, t)) xp :=
      ContinuousAt.comp (g := doubleShockYPrinted) (f := fun x : ℝ ↦ (x, t)) hcont
        (continuousAt_id.prodMk continuousAt_const)
    have h1 := hslice.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio xp))
    have h2 := hslice.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi xp))
    exact hne ((tendsto_nhds_unique hleft h1).trans (tendsto_nhds_unique h2 hright))
  · refine ⟨?_, by rw [doubleShockU_apply]; simp only [hnt, not_lt.mpr hx1.le, ↓reduceIte]⟩
    have hev : (fun y ↦ doubleShockYPrinted (y, t)) =ᶠ[𝓝 x] fun y ↦ y - t / 2 :=
      eventually_of_mem (Iio_mem_nhds hx2) fun y hy ↦ by
        dsimp only; rw [doubleShockYPrinted_apply]
        simp only [hnt, show y < 5 / 8 + (t - 1 / 2) from hy, ↓reduceIte]
    rw [partialX_apply, hev.deriv_eq]
    exact ((hasDerivAt_affine 1 (-(t / 2)) x).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by ring)).deriv

end DoubleShockExample

end Papers.arxiv_2401_08814
