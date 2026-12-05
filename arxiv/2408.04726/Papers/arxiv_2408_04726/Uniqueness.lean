module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Menon, Celia Anteneodo, "Random search
   with resetting in heterogeneous environments", arXiv:2408.04726 (v1),
   https://arxiv.org/abs/2408.04726v1, DOI: https://doi.org/10.1103/PhysRevE.110.054111. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_04726.Defs
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Maximum-Principle Uniqueness for Resetting MFPT Boundary Value Problems

Uniqueness theorems for twice-differentiable solutions to the backward Fokker-Planck mean
first-passage time (MFPT) boundary value problems on `[0, L]` with resetting rate `r > 0`
under both absorbing-reflecting (`IsReflectingMFPT`) and two-absorbing (`IsTwoAbsorbingMFPT`)
boundary conditions.

## Main declarations

- `Papers.arxiv_2408_04726.eq_of_isTwoAbsorbingMFPT`: uniqueness of solutions to
  `IsTwoAbsorbingMFPT D A r L x_r` on `[0, L]`.
- `Papers.arxiv_2408_04726.eq_of_isReflectingMFPT`: uniqueness of solutions to
  `IsReflectingMFPT D A r L x_r` on `[0, L]`.

## Source correspondence

- `MAIN.tex` (`arXiv:2408.04726v1`):
  - Eq. (`eq:mfpt-general`), lines 136-140: well-posedness of the backward MFPT ODE with
    reflecting boundary at `x = L` (`eq_of_isReflectingMFPT`) and two absorbing boundaries at
    `x = 0` and `x = L` (`eq_of_isTwoAbsorbingMFPT`, Section `sec:absorbing`, line 475).

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2408_04726

open Real Set

public section

private lemma eq_zero_of_sturm_ivp {D u u' : ℝ → ℝ} {A r L x_r : ℝ}
    (hx_r : x_r ∈ Icc 0 L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (hu_cont : ContinuousOn u (Icc 0 L))
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_diff : DifferentiableOn ℝ u' (Icc 0 L))
    (hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x)
    (huxr : u x_r = 0) (hu'xr : u' x_r = 0) :
    ∀ x ∈ Icc 0 L, u x = 0 := by
  let p : ℝ → ℝ := fun x ↦ D x ^ (1 - A / 2)
  let q : ℝ → ℝ := fun x ↦ r * D x ^ (-(A / 2))
  let F : ℝ → ℝ := fun x ↦ p x * u' x
  let E : ℝ → ℝ := fun x ↦ u x ^ 2 + F x ^ 2
  have hD_cont : ContinuousOn D (Icc 0 L) := hD_diff.continuousOn
  have hp_cont : ContinuousOn p (Icc 0 L) :=
    fun x hx ↦ (hD_cont x hx).rpow_const (Or.inl (hD_pos x hx).ne')
  have hq_cont : ContinuousOn q (Icc 0 L) :=
    ContinuousOn.mul continuousOn_const
      (fun x hx ↦ (hD_cont x hx).rpow_const (Or.inl (hD_pos x hx).ne'))
  have hp_inv_cont : ContinuousOn (fun x ↦ (p x)⁻¹ + q x) (Icc 0 L) :=
    (hp_cont.inv₀ fun x hx ↦ (rpow_pos_of_pos (hD_pos x hx) _).ne').add hq_cont
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_inv_cont
  set M : ℝ := max M₀ 1
  have hE_cont : ContinuousOn E (Icc 0 L) :=
    (hu_cont.pow 2).add ((hp_cont.mul hu'_diff.continuousOn).pow 2)
  have hE_nonneg : ∀ x, 0 ≤ E x := fun x ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hE_xr : E x_r = 0 := by simp [E, F, huxr, hu'xr]
  have hE_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt E (2 * ((p x)⁻¹ + q x) * u x * F x) x := by
    intro x hx
    have hx_nhds : Icc 0 L ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have hDx : DifferentiableAt ℝ D x := hD_diff.differentiableAt hx_nhds
    have hu'x : DifferentiableAt ℝ u' x := hu'_diff.differentiableAt hx_nhds
    have hFx : HasDerivAt F (q x * u x) x := by
      have hp_d : DifferentiableAt ℝ p x :=
        hDx.rpow_const (Or.inl (hD_pos x (Ioo_subset_Icc_self hx)).ne')
      have hF_d : DifferentiableAt ℝ F x := hp_d.mul hu'x
      have h2 : deriv F x = q x * u x := by
        have h1 := hode x hx
        calc
          deriv F x = D x ^ (-(A / 2)) * (D x ^ (A / 2) * deriv F x) := by
            rw [← mul_assoc, ← rpow_add (hD_pos x (Ioo_subset_Icc_self hx))]
            simp
          _ = D x ^ (-(A / 2)) * (r * u x) := by rw [h1]
          _ = q x * u x := by simp only [q]; ring
      rw [← h2]
      exact hF_d.hasDerivAt
    have hu_d : HasDerivAt u ((p x)⁻¹ * F x) x := by
      have hp_pos : 0 < p x := rpow_pos_of_pos (hD_pos x (Ioo_subset_Icc_self hx)) _
      have hcancel : (p x)⁻¹ * F x = u' x := by
        simp only [F]
        rw [← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hcancel]
      exact hu_deriv x hx
    convert (hu_d.pow 2).add (hFx.pow 2) using 1
    ring
  have hE_bound : ∀ x ∈ Ioo 0 L, |2 * ((p x)⁻¹ + q x) * u x * F x| ≤ M * E x := by
    intro x hx
    have hcoeff : |(p x)⁻¹ + q x| ≤ M := by
      have hb := hM₀ x (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at hb
      exact le_trans hb (le_max_left _ _)
    have hM_nonneg : 0 ≤ M := le_trans zero_le_one (le_max_right _ _)
    have h2ab : 2 * |u x * F x| ≤ E x := by
      have hsq : 0 ≤ (|u x| - |F x|) ^ 2 := sq_nonneg _
      simp only [E, abs_mul]
      nlinarith [sq_abs (u x), sq_abs (F x)]
    calc
      |2 * ((p x)⁻¹ + q x) * u x * F x|
        = |(p x)⁻¹ + q x| * (2 * |u x * F x|) := by
          rw [show 2 * ((p x)⁻¹ + q x) * u x * F x =
            ((p x)⁻¹ + q x) * (2 * (u x * F x)) by ring, abs_mul, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ M * E x := mul_le_mul hcoeff h2ab (mul_nonneg (by norm_num) (abs_nonneg _)) hM_nonneg
  have hE_zero : ∀ x ∈ Icc 0 L, E x = 0 := by
    intro x hx
    rcases le_total x_r x with hle | hge
    · let G : ℝ → ℝ := fun t ↦ Real.exp (-M * (t - x_r)) * E t
      have hG_anti : AntitoneOn G (Icc x_r L) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc x_r L)
        · exact (Continuous.continuousOn (by fun_prop)).mul
            (hE_cont.mono (Icc_subset_Icc_left hx_r.1))
        · intro t ht
          rw [interior_Icc] at ht
          have ht0L : t ∈ Ioo 0 L := ⟨lt_of_le_of_lt hx_r.1 ht.1, ht.2⟩
          exact ((hasDerivAt_id t).sub_const x_r |>.const_mul (-M) |>.exp |>.mul
            (hE_deriv t ht0L)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0L : t ∈ Ioo 0 L := ⟨lt_of_le_of_lt hx_r.1 ht.1, ht.2⟩
          have hd := ((hasDerivAt_id t).sub_const x_r |>.const_mul (-M) |>.exp |>.mul
            (hE_deriv t ht0L)).deriv
          change deriv ((fun s ↦ Real.exp (-M * (id s - x_r))) * E) t ≤ 0
          rw [hd]
          dsimp only [id]
          have hb := (abs_le.mp (hE_bound t ht0L)).2
          have hexp : 0 < Real.exp (-M * (t - x_r)) := Real.exp_pos _
          nlinarith
      have hGx : G x ≤ G x_r := hG_anti ⟨le_rfl, hx_r.2⟩ ⟨hle, hx.2⟩ hle
      have hGxr : G x_r = 0 := by simp [G, hE_xr]
      have hG_nonneg : 0 ≤ G x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      exact (mul_eq_zero.mp (le_antisymm (hGxr ▸ hGx) hG_nonneg)).resolve_left (Real.exp_pos _).ne'
    · let G : ℝ → ℝ := fun t ↦ Real.exp (M * (t - x_r)) * E t
      have hG_mono : MonotoneOn G (Icc 0 x_r) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x_r)
        · exact (Continuous.continuousOn (by fun_prop)).mul
            (hE_cont.mono (Icc_subset_Icc_right hx_r.2))
        · intro t ht
          rw [interior_Icc] at ht
          have ht0L : t ∈ Ioo 0 L := ⟨ht.1, lt_of_lt_of_le ht.2 hx_r.2⟩
          exact ((hasDerivAt_id t).sub_const x_r |>.const_mul M |>.exp |>.mul
            (hE_deriv t ht0L)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0L : t ∈ Ioo 0 L := ⟨ht.1, lt_of_lt_of_le ht.2 hx_r.2⟩
          have hd := ((hasDerivAt_id t).sub_const x_r |>.const_mul M |>.exp |>.mul
            (hE_deriv t ht0L)).deriv
          change 0 ≤ deriv ((fun s ↦ Real.exp (M * (id s - x_r))) * E) t
          rw [hd]
          dsimp only [id]
          have hb := (abs_le.mp (hE_bound t ht0L)).1
          have hexp : 0 < Real.exp (M * (t - x_r)) := Real.exp_pos _
          nlinarith
      have hGx : G x ≤ G x_r := hG_mono ⟨hx.1, hge⟩ ⟨hx_r.1, le_rfl⟩ hge
      have hGxr : G x_r = 0 := by simp [G, hE_xr]
      have hG_nonneg : 0 ≤ G x := mul_nonneg (Real.exp_pos _).le (hE_nonneg x)
      exact (mul_eq_zero.mp (le_antisymm (hGxr ▸ hGx) hG_nonneg)).resolve_left (Real.exp_pos _).ne'
  intro x hx
  have hEx := hE_zero x hx
  have hsq : u x ^ 2 ≤ 0 := by linarith [hEx, sq_nonneg (F x)]
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

private lemma no_interior_pos_max_of_sturm {D u u' : ℝ → ℝ} {A r L a b x₀ : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_diff : DifferentiableOn ℝ u' (Icc 0 L))
    (hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x)
    (hx₀ : x₀ ∈ Ioo a b) (hmax : IsMaxOn u (Icc a b) x₀) :
    u x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hx₀0L : x₀ ∈ Ioo 0 L := ⟨lt_of_le_of_lt ha hx₀.1, lt_of_lt_of_le hx₀.2 hb⟩
  have hloc : IsLocalMax u x₀ := hmax.isLocalMax (Icc_mem_nhds hx₀.1 hx₀.2)
  have hu'0 : u' x₀ = 0 := hloc.hasDerivAt_eq_zero (hu_deriv x₀ hx₀0L)
  have h_eq : deriv u =ᶠ[nhds x₀] u' := by
    filter_upwards [Ioo_mem_nhds hx₀0L.1 hx₀0L.2] with x hx
    exact (hu_deriv x hx).deriv
  have hu''0 : deriv u' x₀ ≤ 0 := by
    rw [← h_eq.deriv_eq]
    exact TauCeti.deriv_deriv_nonpos_of_isLocalMax (hu_deriv x₀ hx₀0L).continuousAt hloc
  have hx₀_nhds : Icc 0 L ∈ nhds x₀ := Icc_mem_nhds hx₀0L.1 hx₀0L.2
  have hDx₀ : DifferentiableAt ℝ D x₀ := hD_diff.differentiableAt hx₀_nhds
  have hu'x₀ : DifferentiableAt ℝ u' x₀ := hu'_diff.differentiableAt hx₀_nhds
  have hp : DifferentiableAt ℝ (fun v ↦ D v ^ (1 - A / 2)) x₀ :=
    hDx₀.rpow_const (Or.inl (hD_pos x₀ (Ioo_subset_Icc_self hx₀0L)).ne')
  have hprod_deriv : deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x₀ =
      D x₀ ^ (1 - A / 2) * deriv u' x₀ := by
    change deriv ((fun v ↦ D v ^ (1 - A / 2)) * u') x₀ = D x₀ ^ (1 - A / 2) * deriv u' x₀
    rw [deriv_mul hp hu'x₀, hu'0, mul_zero, zero_add]
  have hop_nonpos :
      D x₀ ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x₀ ≤ 0 := by
    rw [hprod_deriv]
    exact mul_nonpos_of_nonneg_of_nonpos
      (rpow_pos_of_pos (hD_pos x₀ (Ioo_subset_Icc_self hx₀0L)) _).le
      (mul_nonpos_of_nonneg_of_nonpos
        (rpow_pos_of_pos (hD_pos x₀ (Ioo_subset_Icc_self hx₀0L)) _).le hu''0)
  have hrpos : 0 < r * u x₀ := mul_pos hr hpos
  linarith [hode x₀ hx₀0L]

private lemma no_interior_neg_min_of_sturm {D u u' : ℝ → ℝ} {A r L a b x₀ : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hb : b ≤ L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_diff : DifferentiableOn ℝ u' (Icc 0 L))
    (hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x)
    (hx₀ : x₀ ∈ Ioo a b) (hmin : IsMinOn u (Icc a b) x₀) :
    0 ≤ u x₀ := by
  have hmax : IsMaxOn (fun x ↦ -u x) (Icc a b) x₀ := fun x hx ↦ neg_le_neg (hmin hx)
  have hode_neg : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * (-u' v)) x = r * (-u x) := by
    intro x hx
    have h_eq : (fun v ↦ D v ^ (1 - A / 2) * (-u' v)) =
        -(fun v ↦ D v ^ (1 - A / 2) * u' v) := by
      ext v; simp
    rw [h_eq]
    simp only [deriv.neg, mul_neg, hode x hx]
  have hle := no_interior_pos_max_of_sturm hr ha hb hD_diff hD_pos
    (fun x hx ↦ (hu_deriv x hx).neg) hu'_diff.neg hode_neg hx₀ hmax
  simp only [Pi.neg_apply] at hle
  linarith

/-- Uniqueness of solutions to the two-absorbing-boundary MFPT problem on `[0, L]`
for `L > 0`, `r > 0`, and positive differentiable diffusivity `D`. -/
theorem eq_of_isTwoAbsorbingMFPT {D T₁ T₂ : ℝ → ℝ} {A r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hx_r : x_r ∈ Icc 0 L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (h1 : IsTwoAbsorbingMFPT D A r L x_r T₁) (h2 : IsTwoAbsorbingMFPT D A r L x_r T₂) :
    ∀ x ∈ Icc 0 L, T₁ x = T₂ x := by
  let w : ℝ → ℝ := fun x ↦ T₁ x - T₂ x
  let u : ℝ → ℝ := fun x ↦ w x - w x_r
  let u' : ℝ → ℝ := fun x ↦ deriv T₁ x - deriv T₂ x
  have hu_cont : ContinuousOn u (Icc 0 L) :=
    (h1.1.continuousOn.sub h2.1.continuousOn).sub continuousOn_const
  have hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x := by
    intro x hx
    have hx_nhds : Icc 0 L ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    exact ((h1.1.differentiableAt hx_nhds).hasDerivAt.sub
      (h2.1.differentiableAt hx_nhds).hasDerivAt).sub_const _
  have hu'_diff : DifferentiableOn ℝ u' (Icc 0 L) := h1.2.1.sub h2.2.1
  have hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x := by
    intro x hx
    have hx_nhds : Icc 0 L ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have h_ev1 :
        ((fun v ↦ D v ^ (1 - A / 2) * deriv T₁ v) - (fun v ↦ D v ^ (1 - A / 2) * deriv T₂ v)) =
        fun v ↦ D v ^ (1 - A / 2) * u' v := by
      ext v; simp only [Pi.sub_apply, u']; ring
    have hd1 : DifferentiableAt ℝ (fun v ↦ D v ^ (1 - A / 2) * deriv T₁ v) x :=
      ((hD_diff.differentiableAt hx_nhds).rpow_const
        (Or.inl (hD_pos x (Ioo_subset_Icc_self hx)).ne')).mul (h1.2.1.differentiableAt hx_nhds)
    have hd2 : DifferentiableAt ℝ (fun v ↦ D v ^ (1 - A / 2) * deriv T₂ v) x :=
      ((hD_diff.differentiableAt hx_nhds).rpow_const
        (Or.inl (hD_pos x (Ioo_subset_Icc_self hx)).ne')).mul (h2.2.1.differentiableAt hx_nhds)
    rw [← h_ev1, deriv_sub hd1 hd2, mul_sub]
    have heq1 := h1.2.2.1 x (Ioo_subset_Icc_self hx)
    have heq2 := h2.2.2.1 x (Ioo_subset_Icc_self hx)
    simp only [mfptSpatialOp_def] at heq1 heq2
    simp only [u, w]
    linarith
  have hu0 : u 0 = -w x_r := by simp [u, w, h1.2.2.2.1, h2.2.2.2.1]
  have huL : u L = -w x_r := by simp [u, w, h1.2.2.2.2, h2.2.2.2.2]
  have huxr : u x_r = 0 := by simp [u]
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hu_cont
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hu_cont
  have hu_zero : ∀ x ∈ Icc 0 L, u x = 0 := by
    by_cases hwxr : w x_r = 0
    · have hu_nonpos : ∀ x ∈ Icc 0 L, u x ≤ 0 := by
        intro x hx
        refine le_trans (hxmax hx) ?_
        rcases eq_or_lt_of_le hxmax_mem.1 with h0 | h0
        · rw [← h0, hu0, hwxr, neg_zero]
        · rcases eq_or_lt_of_le hxmax_mem.2 with hL' | hL'
          · rw [hL', huL, hwxr, neg_zero]
          · exact no_interior_pos_max_of_sturm hr le_rfl le_rfl hD_diff hD_pos hu_deriv hu'_diff
              hode ⟨h0, hL'⟩ hxmax
      have hu_nonneg : ∀ x ∈ Icc 0 L, 0 ≤ u x := by
        intro x hx
        refine le_trans ?_ (hxmin hx)
        rcases eq_or_lt_of_le hxmin_mem.1 with h0 | h0
        · rw [← h0, hu0, hwxr, neg_zero]
        · rcases eq_or_lt_of_le hxmin_mem.2 with hL' | hL'
          · rw [hL', huL, hwxr, neg_zero]
          · exact no_interior_neg_min_of_sturm hr le_rfl le_rfl hD_diff hD_pos hu_deriv hu'_diff
              hode ⟨h0, hL'⟩ hxmin
      exact fun x hx ↦ le_antisymm (hu_nonpos x hx) (hu_nonneg x hx)
    · have hxr_ne0 : x_r ≠ 0 := by
        intro h0; subst h0; simp [w, h1.2.2.2.1, h2.2.2.2.1] at hwxr
      have hxr_neL : x_r ≠ L := by
        intro hL'; subst hL'; simp [w, h1.2.2.2.2, h2.2.2.2.2] at hwxr
      have hxr_Ioo : x_r ∈ Ioo 0 L :=
        ⟨lt_of_le_of_ne hx_r.1 hxr_ne0.symm, lt_of_le_of_ne hx_r.2 hxr_neL⟩
      have hu'xr : u' x_r = 0 := by
        rcases lt_or_gt_of_ne hwxr with hneg | hpos
        · have hmin_ge : 0 ≤ u xmin := by
            rcases eq_or_lt_of_le hxmin_mem.1 with h0 | h0
            · rw [← h0, hu0]; linarith
            · rcases eq_or_lt_of_le hxmin_mem.2 with hL' | hL'
              · rw [hL', huL]; linarith
              · exact no_interior_neg_min_of_sturm hr le_rfl le_rfl hD_diff hD_pos hu_deriv
                  hu'_diff hode ⟨h0, hL'⟩ hxmin
          have hmin_xr : IsMinOn u (Icc 0 L) x_r := fun x hx ↦ by
            rw [huxr]; exact le_trans hmin_ge (hxmin hx)
          exact (hmin_xr.isLocalMin (Icc_mem_nhds hxr_Ioo.1 hxr_Ioo.2)).hasDerivAt_eq_zero
            (hu_deriv x_r hxr_Ioo)
        · have hmax_le : u xmax ≤ 0 := by
            rcases eq_or_lt_of_le hxmax_mem.1 with h0 | h0
            · rw [← h0, hu0]; linarith
            · rcases eq_or_lt_of_le hxmax_mem.2 with hL' | hL'
              · rw [hL', huL]; linarith
              · exact no_interior_pos_max_of_sturm hr le_rfl le_rfl hD_diff hD_pos hu_deriv
                  hu'_diff hode ⟨h0, hL'⟩ hxmax
          have hmax_xr : IsMaxOn u (Icc 0 L) x_r := fun x hx ↦ by
            rw [huxr]; exact le_trans (hxmax hx) hmax_le
          exact (hmax_xr.isLocalMax (Icc_mem_nhds hxr_Ioo.1 hxr_Ioo.2)).hasDerivAt_eq_zero
            (hu_deriv x_r hxr_Ioo)
      exact eq_zero_of_sturm_ivp hx_r hD_diff hD_pos hu_cont hu_deriv hu'_diff hode huxr hu'xr
  have hwxr0 : w x_r = 0 := by
    have h0 := hu_zero 0 (left_mem_Icc.mpr hL.le)
    linarith [hu0]
  intro x hx
  have hux := hu_zero x hx
  simp only [u, w, hwxr0, sub_zero] at hux
  exact sub_eq_zero.mp hux

private lemma no_right_pos_max_of_reflecting {D u u' : ℝ → ℝ} {A r L a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (haL : a < L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (hu_cont : ContinuousOn u (Icc 0 L))
    (hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x)
    (hu'_diff : DifferentiableOn ℝ u' (Icc 0 L))
    (hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x)
    (hu'L : u' L = 0) (hmax : IsMaxOn u (Icc a L) L) :
    u L ≤ 0 := by
  by_contra hpos
  push Not at hpos
  let F : ℝ → ℝ := fun x ↦ D x ^ (1 - A / 2) * u' x
  have hFL : F L = 0 := by simp [F, hu'L]
  have hD_cont : ContinuousOn D (Icc 0 L) := hD_diff.continuousOn
  have hF_cont : ContinuousOn F (Icc 0 L) :=
    ContinuousOn.mul (fun x hx ↦ (hD_cont x hx).rpow_const (Or.inl (hD_pos x hx).ne'))
      hu'_diff.continuousOn
  have hu_ev : ∀ᶠ x in nhdsWithin L (Icc a L), 0 < u x :=
    (hu_cont.mono (Icc_subset_Icc_left ha) L (right_mem_Icc.mpr haL.le)) (lt_mem_nhds hpos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hu_ev
  set x₁ : ℝ := max a (L - δ / 2)
  have hx₁_gt : a ≤ x₁ := le_max_left _ _
  have hx₁_lt : x₁ < L := max_lt haL (by linarith)
  have hx₁_pos : ∀ t ∈ Icc x₁ L, 0 < u t := by
    intro t ht
    refine hδ ⟨?_, ⟨le_trans hx₁_gt ht.1, ht.2⟩⟩
    simp only [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
    have h1 : L - δ / 2 ≤ x₁ := le_max_right _ _
    linarith [ht.1]
  have hF_deriv : ∀ t ∈ Ioo x₁ L,
      HasDerivAt F (r * D t ^ (-(A / 2)) * u t) t := by
    intro t ht
    have ht0L : t ∈ Ioo 0 L := ⟨lt_of_le_of_lt (le_trans ha hx₁_gt) ht.1, ht.2⟩
    have ht_nhds : Icc 0 L ∈ nhds t := Icc_mem_nhds ht0L.1 ht0L.2
    have hFt : DifferentiableAt ℝ F t :=
      ((hD_diff.differentiableAt ht_nhds).rpow_const
        (Or.inl (hD_pos t (Ioo_subset_Icc_self ht0L)).ne')).mul (hu'_diff.differentiableAt ht_nhds)
    have h2 : deriv F t = r * D t ^ (-(A / 2)) * u t := by
      have h1 := hode t ht0L
      calc
        deriv F t = D t ^ (-(A / 2)) * (D t ^ (A / 2) * deriv F t) := by
          rw [← mul_assoc, ← rpow_add (hD_pos t (Ioo_subset_Icc_self ht0L))]
          simp
        _ = D t ^ (-(A / 2)) * (r * u t) := by rw [h1]
        _ = r * D t ^ (-(A / 2)) * u t := by ring
    rw [← h2]
    exact hFt.hasDerivAt
  have hF_neg : ∀ t ∈ Ioo x₁ L, F t < 0 := by
    intro t ht
    obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope F (fun s ↦ r * D s ^ (-(A / 2)) * u s)
      ht.2 (hF_cont.mono (Icc_subset_Icc (le_trans ha (le_trans hx₁_gt ht.1.le)) le_rfl))
      (fun s hs ↦ hF_deriv s ⟨lt_trans ht.1 hs.1, hs.2⟩)
    rw [hFL, zero_sub] at hmc
    have hc_mem : c ∈ Icc x₁ L := ⟨le_trans ht.1.le hc.1.le, hc.2.le⟩
    have hc0L : c ∈ Icc 0 L := ⟨le_trans ha (le_trans hx₁_gt hc_mem.1), hc_mem.2⟩
    have hrhs : 0 < r * D c ^ (-(A / 2)) * u c :=
      mul_pos (mul_pos hr (rpow_pos_of_pos (hD_pos c hc0L) _)) (hx₁_pos c hc_mem)
    have hdiv : -F t / (L - t) > 0 := hmc ▸ hrhs
    have hlt : 0 < -F t := (div_pos_iff_of_pos_right (sub_pos.mpr ht.2)).mp hdiv
    linarith
  set x₂ : ℝ := (x₁ + L) / 2
  have hx₂_Ioo : x₂ ∈ Ioo x₁ L := by
    dsimp only [x₂]
    constructor <;> linarith
  obtain ⟨c, hc, hmc⟩ := exists_hasDerivAt_eq_slope u u' hx₂_Ioo.2
    (hu_cont.mono (Icc_subset_Icc (le_trans ha (le_trans hx₁_gt hx₂_Ioo.1.le)) le_rfl))
    (fun s hs ↦ hu_deriv s ⟨lt_of_le_of_lt (le_trans ha (le_trans hx₁_gt hx₂_Ioo.1.le)) hs.1, hs.2⟩)
  have hc_Ioo : c ∈ Ioo x₁ L := ⟨lt_trans hx₂_Ioo.1 hc.1, hc.2⟩
  have hFc : F c < 0 := hF_neg c hc_Ioo
  have hDc_pos : 0 < D c ^ (1 - A / 2) :=
    rpow_pos_of_pos (hD_pos c ⟨le_trans ha (le_trans hx₁_gt hc_Ioo.1.le), hc_Ioo.2.le⟩) _
  have hu'c : u' c < 0 := by
    by_contra hge
    push Not at hge
    linarith [mul_nonneg hDc_pos.le hge]
  have hlt_u : u L < u x₂ := by
    have hdiv : (u L - u x₂) / (L - x₂) < 0 := hmc ▸ hu'c
    linarith [(div_neg_iff.mp hdiv).resolve_left
      (fun h ↦ by linarith [sub_pos.mpr hx₂_Ioo.2, h.1])]
  have hle_u : u x₂ ≤ u L := hmax ⟨le_trans hx₁_gt hx₂_Ioo.1.le, hx₂_Ioo.2.le⟩
  linarith

/-- Uniqueness of solutions to the reflecting-boundary MFPT problem on `[0, L]`
for `L > 0`, `r > 0`, and positive differentiable diffusivity `D`. -/
theorem eq_of_isReflectingMFPT {D T₁ T₂ : ℝ → ℝ} {A r L x_r : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hx_r : x_r ∈ Icc 0 L)
    (hD_diff : DifferentiableOn ℝ D (Icc 0 L)) (hD_pos : ∀ x ∈ Icc 0 L, 0 < D x)
    (h1 : IsReflectingMFPT D A r L x_r T₁) (h2 : IsReflectingMFPT D A r L x_r T₂) :
    ∀ x ∈ Icc 0 L, T₁ x = T₂ x := by
  let w : ℝ → ℝ := fun x ↦ T₁ x - T₂ x
  let u : ℝ → ℝ := fun x ↦ w x - w x_r
  let u' : ℝ → ℝ := fun x ↦ deriv T₁ x - deriv T₂ x
  have hu_cont : ContinuousOn u (Icc 0 L) :=
    (h1.1.continuousOn.sub h2.1.continuousOn).sub continuousOn_const
  have hu_deriv : ∀ x ∈ Ioo 0 L, HasDerivAt u (u' x) x := by
    intro x hx
    have hx_nhds : Icc 0 L ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    exact ((h1.1.differentiableAt hx_nhds).hasDerivAt.sub
      (h2.1.differentiableAt hx_nhds).hasDerivAt).sub_const _
  have hu'_diff : DifferentiableOn ℝ u' (Icc 0 L) := h1.2.1.sub h2.2.1
  have hode : ∀ x ∈ Ioo 0 L,
      D x ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * u' v) x = r * u x := by
    intro x hx
    have hx_nhds : Icc 0 L ∈ nhds x := Icc_mem_nhds hx.1 hx.2
    have h_ev1 :
        ((fun v ↦ D v ^ (1 - A / 2) * deriv T₁ v) - (fun v ↦ D v ^ (1 - A / 2) * deriv T₂ v)) =
        fun v ↦ D v ^ (1 - A / 2) * u' v := by
      ext v; simp only [Pi.sub_apply, u']; ring
    have hd1 : DifferentiableAt ℝ (fun v ↦ D v ^ (1 - A / 2) * deriv T₁ v) x :=
      ((hD_diff.differentiableAt hx_nhds).rpow_const
        (Or.inl (hD_pos x (Ioo_subset_Icc_self hx)).ne')).mul (h1.2.1.differentiableAt hx_nhds)
    have hd2 : DifferentiableAt ℝ (fun v ↦ D v ^ (1 - A / 2) * deriv T₂ v) x :=
      ((hD_diff.differentiableAt hx_nhds).rpow_const
        (Or.inl (hD_pos x (Ioo_subset_Icc_self hx)).ne')).mul (h2.2.1.differentiableAt hx_nhds)
    rw [← h_ev1, deriv_sub hd1 hd2, mul_sub]
    have heq1 := h1.2.2.1 x (Ioo_subset_Icc_self hx)
    have heq2 := h2.2.2.1 x (Ioo_subset_Icc_self hx)
    simp only [mfptSpatialOp_def] at heq1 heq2
    simp only [u, w]
    linarith
  have hu0 : u 0 = -w x_r := by simp [u, w, h1.2.2.2.1, h2.2.2.2.1]
  have hu'L : u' L = 0 := by simp [u', h1.2.2.2.2, h2.2.2.2.2]
  have huxr : u x_r = 0 := by simp [u]
  have hu_zero : ∀ x ∈ Icc 0 L, u x = 0 := by
    rcases eq_or_lt_of_le hx_r.2 with rfl | hxrL
    · exact eq_zero_of_sturm_ivp hx_r hD_diff hD_pos hu_cont hu_deriv hu'_diff hode huxr hu'L
    · obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxrL.le)
        (hu_cont.mono (Icc_subset_Icc_left hx_r.1))
      obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hxrL.le)
        (hu_cont.mono (Icc_subset_Icc_left hx_r.1))
      have hu_right_nonpos : ∀ x ∈ Icc x_r L, u x ≤ 0 := by
        intro x hx
        refine le_trans (hxmax hx) ?_
        rcases eq_or_lt_of_le hxmax_mem.1 with h1' | h1'
        · rw [← h1', huxr]
        · rcases eq_or_lt_of_le hxmax_mem.2 with h2' | h2'
          · rw [h2']
            exact no_right_pos_max_of_reflecting hr hx_r.1 hxrL hD_diff hD_pos hu_cont hu_deriv
              hu'_diff hode hu'L (h2' ▸ hxmax)
          · exact no_interior_pos_max_of_sturm hr hx_r.1 le_rfl hD_diff hD_pos hu_deriv hu'_diff
              hode ⟨h1', h2'⟩ hxmax
      have hu_right_nonneg : ∀ x ∈ Icc x_r L, 0 ≤ u x := by
        intro x hx
        refine le_trans ?_ (hxmin hx)
        rcases eq_or_lt_of_le hxmin_mem.1 with h1' | h1'
        · rw [← h1', huxr]
        · rcases eq_or_lt_of_le hxmin_mem.2 with h2' | h2'
          · rw [h2']
            have hmax_neg : IsMaxOn (fun t ↦ -u t) (Icc x_r L) L :=
              fun t ht ↦ neg_le_neg (h2' ▸ hxmin ht)
            have hode_neg : ∀ t ∈ Ioo 0 L,
                D t ^ (A / 2) * deriv (fun v ↦ D v ^ (1 - A / 2) * (-u' v)) t = r * (-u t) := by
              intro t ht
              have h_eq : (fun v ↦ D v ^ (1 - A / 2) * (-u' v)) =
                  -(fun v ↦ D v ^ (1 - A / 2) * u' v) := by ext v; simp
              rw [h_eq]
              simp only [deriv.neg, mul_neg, hode t ht]
            have hle := no_right_pos_max_of_reflecting hr hx_r.1 hxrL hD_diff hD_pos hu_cont.neg
              (fun t ht ↦ (hu_deriv t ht).neg) hu'_diff.neg hode_neg (by simp [hu'L]) hmax_neg
            simp only [Pi.neg_apply] at hle
            linarith
          · exact no_interior_neg_min_of_sturm hr hx_r.1 le_rfl hD_diff hD_pos hu_deriv hu'_diff
              hode ⟨h1', h2'⟩ hxmin
      have hu_right_zero : ∀ x ∈ Icc x_r L, u x = 0 :=
        fun x hx ↦ le_antisymm (hu_right_nonpos x hx) (hu_right_nonneg x hx)
      rcases eq_or_lt_of_le hx_r.1 with h0 | h0
      · subst h0
        exact hu_right_zero
      · have hu'xr : u' x_r = 0 := by
          have hd := (hu_deriv x_r ⟨h0, hxrL⟩).tendsto_slope_zero
          let seq : ℕ → ℝ := fun n ↦ (L - x_r) / ((n : ℝ) + 2)
          have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ div_pos (sub_pos.mpr hxrL) (by positivity)
          have hseq_lt : ∀ n : ℕ, seq n < L - x_r := by
            intro n
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [sub_pos.mpr hxrL]
          have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) := by
            simpa [seq] using tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
          have hseq_ne : ∀ᶠ n in Filter.atTop, seq n ≠ 0 :=
            Filter.Eventually.of_forall fun n ↦ (hseq_pos n).ne'
          have hlim1 := hd.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            hseq_lim hseq_ne)
          have hlim2 : Filter.Tendsto
              (fun n : ℕ ↦ (seq n)⁻¹ • (u (x_r + seq n) - u x_r)) Filter.atTop (nhds 0) := by
            refine tendsto_const_nhds.congr fun n ↦ ?_
            have hmem : x_r + seq n ∈ Icc x_r L :=
              ⟨by linarith [hseq_pos n], by linarith [hseq_lt n]⟩
            simp [hu_right_zero _ hmem, huxr]
          exact tendsto_nhds_unique hlim1 hlim2
        exact eq_zero_of_sturm_ivp hx_r hD_diff hD_pos hu_cont hu_deriv hu'_diff hode huxr hu'xr
  have hwxr0 : w x_r = 0 := by
    have h0 := hu_zero 0 (left_mem_Icc.mpr hL.le)
    linarith [hu0]
  intro x hx
  have hux := hu_zero x hx
  simp only [u, w, hwxr0, sub_zero] at hux
  exact sub_eq_zero.mp hux

end

end Papers.arxiv_2408_04726
