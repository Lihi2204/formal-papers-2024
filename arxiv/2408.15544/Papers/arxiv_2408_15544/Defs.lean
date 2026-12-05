module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Dieudonne

import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Boundary Concavity Operators, Classes, and Sharp Radius Criteria

This module formalizes the boundary concavity operator $T_f$, the guarded concavity predicate on
$B(0, r)$, the normalized boundary concave classes $\mathrm{Co}(A)$ and
$\mathrm{Co}(A) \cap \mathcal{S}$, the half-plane schlicht witness $z \mapsto z / (1 - z)$, the
supremal radius-of-concavity functional `radiusOfConcavity`, master sharp-radius criteria, and
benchmark evaluations for *Sharp radius of concavity for certain classes of analytic functions*
(M. B. Ahamed and R. Hossain, `arXiv:2408.15544v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2408_15544.concavityFun`: the boundary concavity operator $T_f(z)$ associated with
  angle parameter $A$, together with congruence, holomorphicity, origin/identity evaluations,
  real-part lower bounds, and negative-real radial evaluations.
- `Papers.arxiv_2408_15544.IsConcaveAtRadius`,
  `Papers.arxiv_2408_15544.IsConcaveBoundary`,
  `Papers.arxiv_2408_15544.IsConcaveSchlicht`: critical-point-guarded concavity predicate on
  $B(0, r)$ and the normalized boundary concave classes $\mathrm{Co}(A)$, inhabited on the
  half-plane schlicht map $z \mapsto z / (1 - z)$ (`isConcaveAtRadius_one_div_one_sub`,
  `convex_compl_image_div_one_sub`).
- `Papers.arxiv_2408_15544.radiusOfConcavity`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_eq_of_sharp`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_eq_of_neg_radial_upper`,
  `Papers.arxiv_2408_15544.radiusOfConcavity_singleton_id`: supremal radius of concavity on
  $(0, 1]$, attainment of the maximum admissible radius, master sharp-radius criteria, and exact
  benchmark evaluation $(A - 1) / (A + 3)$ for $\{\mathrm{id}\}$.

## Source correspondence

In `main.tex` (Section 1, lines 149–174):

- `\label{Eq-1.3}` (boundary concavity operator $T_f$ and class $\mathrm{Co}(A)$): `concavityFun`,
  `IsConcaveAtRadius`, `IsConcaveBoundary`, `IsConcaveSchlicht`, `concavityFun_div_one_sub`,
  `isConcaveAtRadius_one_div_one_sub`, `convex_compl_image_div_one_sub`.
- `\label{Def-1.2}` and `\label{Def-1.3}` (radius of concavity $R_{\mathrm{Co}(A)}$ and
  $R_{\mathcal{F}}$): `radiusOfConcavity`, `radiusOfConcavity_eq_of_sharp`,
  `radiusOfConcavity_eq_of_neg_radial_upper`, `radiusOfConcavity_singleton_id`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2408_15544

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma deriv_and_deriv_deriv_of_hasDerivAt {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (f f' f'' : ℂ → ℂ) (hf' : ∀ w ∈ Ω, HasDerivAt f (f' w) w)
    (hf'' : ∀ w ∈ Ω, HasDerivAt f' (f'' w) w) {z : ℂ} (hz : z ∈ Ω) :
    deriv f z = f' z ∧ deriv (deriv f) z = f'' z := by
  have heq : Set.EqOn (deriv f) f' Ω := fun w hw ↦ (hf' w hw).deriv
  exact ⟨heq hz, ((heq.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq).trans (hf'' z hz).deriv⟩

/-! ### Boundary concavity operator $T_f$ -/

/-- The boundary concavity operator
$$T_f(z) = \frac{2}{A - 1}\left(\frac{A + 1}{2}\frac{1 + z}{1 - z} - 1 -
z \frac{f''(z)}{f'(z)}\right)$$
associated with parameter $A \in \mathbb{R}$ and $f : \mathbb{C} \to \mathbb{C}$. -/
noncomputable def concavityFun (A : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 / ((A : ℂ) - 1)) *
    ((((A : ℂ) + 1) / 2) * ((1 + z) / (1 - z)) - 1 - z * (deriv (deriv f) z / deriv f z))

/-- Function-level unfolding of `concavityFun`. -/
theorem concavityFun_def (A : ℝ) (f : ℂ → ℂ) :
    concavityFun A f = fun z ↦
      (2 / ((A : ℂ) - 1)) *
        ((((A : ℂ) + 1) / 2) * ((1 + z) / (1 - z)) - 1 - z * (deriv (deriv f) z / deriv f z)) := by
  rfl

/-- Pointwise evaluation formula for `concavityFun`. -/
@[simp, grind =]
theorem concavityFun_apply (A : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    concavityFun A f z =
      (2 / ((A : ℂ) - 1)) *
        ((((A : ℂ) + 1) / 2) * ((1 + z) / (1 - z)) - 1 - z * (deriv (deriv f) z / deriv f z)) := by
  rfl

/-- Agreement of two functions on an open set `Ω` implies agreement of `concavityFun` on `Ω`. -/
theorem concavityFun_congr_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ Ω) (A : ℝ) :
    Set.EqOn (concavityFun A f₁) (concavityFun A f₂) Ω := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) Ω :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq
  intro z hz
  rw [concavityFun_apply, concavityFun_apply, hd hz,
    (hd.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq]

/-- Congruence of `concavityFun` on `Metric.ball (0 : ℂ) r`. -/
theorem concavityFun_congr_ball_radius {r : ℝ} {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 r)) (A : ℝ) :
    Set.EqOn (concavityFun A f₁) (concavityFun A f₂) (Metric.ball 0 r) :=
  concavityFun_congr_of_isOpen isOpen_ball heq A

/-- Congruence of `concavityFun` on the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem concavityFun_congr_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) (A : ℝ) :
    Set.EqOn (concavityFun A f₁) (concavityFun A f₂) (Metric.ball 0 1) :=
  concavityFun_congr_of_isOpen isOpen_ball heq A

/-- Complex differentiability of `concavityFun A f` on `Metric.ball (0 : ℂ) r` when `r ≤ 1` and
`f` is holomorphic with nonvanishing derivative on `Metric.ball (0 : ℂ) r`. -/
theorem differentiableOn_concavityFun {A r : ℝ} {f : ℂ → ℂ} (hr : r ≤ 1)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 r))
    (hdf : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0) :
    DifferentiableOn ℂ (concavityFun A f) (Metric.ball 0 r) := by
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 - z ≠ 0 :=
    fun _ hz ↦ one_sub_ne_zero_of_norm_lt_one ((mem_ball_zero_iff.mp hz).trans_le hr)
  have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 r) := hf.deriv isOpen_ball
  have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 r) := hd1.deriv isOpen_ball
  have hmoeb : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + z) / (1 - z)) (Metric.ball 0 r) :=
    ((differentiableOn_const 1).add differentiableOn_id).div
      ((differentiableOn_const 1).sub differentiableOn_id) h1z
  exact (differentiableOn_const _).mul
    ((((differentiableOn_const _).mul hmoeb).sub (differentiableOn_const 1)).sub
      (differentiableOn_id.mul (hd2.div hd1 hdf)))

/-- At the origin, `concavityFun A f 0 = 1` whenever `A ≠ 1`. -/
theorem concavityFun_zero_of_ne_one {A : ℝ} (hA : A ≠ 1) (f : ℂ → ℂ) :
    concavityFun A f 0 = 1 := by
  have hA' : (A : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hA)
  rw [concavityFun_apply]
  simp only [add_zero, sub_zero, div_one, mul_one, zero_mul]
  field_simp [hA']
  ring

/-- At the origin, `concavityFun A f 0 = 1` for `1 < A`. -/
theorem concavityFun_zero {A : ℝ} (hA : 1 < A) (f : ℂ → ℂ) :
    concavityFun A f 0 = 1 :=
  concavityFun_zero_of_ne_one hA.ne' f

/-- Evaluation of `concavityFun` on the identity function `id`. -/
theorem concavityFun_id (A : ℝ) (z : ℂ) :
    concavityFun A id z =
      (2 / ((A : ℂ) - 1)) * ((((A : ℂ) + 1) / 2) * ((1 + z) / (1 - z)) - 1) := by
  simp [concavityFun_apply]

/-- Rational form of `concavityFun A id z` away from `z = 1` when `A ≠ 1`. -/
theorem concavityFun_id_eq_div {A : ℝ} (hA : A ≠ 1) {z : ℂ} (hz : z ≠ 1) :
    concavityFun A id z = (((A : ℂ) - 1) + ((A : ℂ) + 3) * z) / (((A : ℂ) - 1) * (1 - z)) := by
  have hA' : (A : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hA)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [concavityFun_id]
  field_simp [hA', h1z]
  ring

/-- Exact real-part decomposition of `concavityFun A f z`. -/
theorem re_concavityFun_eq (A : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    (concavityFun A f z).re =
      (2 / (A - 1)) *
        (((A + 1) / 2) * ((1 + z) / (1 - z)).re -
          (1 + z * (deriv (deriv f) z / deriv f z)).re) := by
  have hcast1 : (2 : ℂ) / ((A : ℂ) - 1) = ((2 / (A - 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hcast2 : (((A : ℂ) + 1) / 2) = (((A + 1) / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [concavityFun_apply, hcast1, hcast2,
    show (((A + 1) / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z)) - 1 -
        z * (deriv (deriv f) z / deriv f z) =
      (((A + 1) / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z)) -
        (1 + z * (deriv (deriv f) z / deriv f z)) by ring,
    Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul]

/-- General real-part lower bound for `concavityFun A f z` on `Metric.ball (0 : ℂ) 1` from an
upper bound `U` on `(1 + z * (deriv (deriv f) z / deriv f z)).re` when `1 < A`. -/
theorem re_concavityFun_ge_of_re_le {A U : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hA : 1 < A) (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hU : (1 + z * (deriv (deriv f) z / deriv f z)).re ≤ U) :
    (2 / (A - 1)) * (((A + 1) / 2) * ((1 - ‖z‖) / (1 + ‖z‖)) - U) ≤
      (concavityFun A f z).re := by
  rw [re_concavityFun_eq]
  have hmoeb := Complex.re_one_add_div_one_sub_ge hz
  have hA1 : 0 < 2 / (A - 1) := div_pos two_pos (sub_pos.mpr hA)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hmoeb (by linarith)) hU) hA1.le

/-- Radial form of `re_concavityFun_ge_of_re_le` at modulus `‖z‖ = r < 1`. -/
theorem re_concavityFun_ge_of_norm_eq {A r U : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hA : 1 < A) (hr : r < 1) (hz : ‖z‖ = r)
    (hU : (1 + z * (deriv (deriv f) z / deriv f z)).re ≤ U) :
    (2 / (A - 1)) * (((A + 1) / 2) * ((1 - r) / (1 + r)) - U) ≤
      (concavityFun A f z).re := by
  rw [← hz]
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hz]
    exact hr
  exact re_concavityFun_ge_of_re_le hA hz_ball hU

/-- Evaluation of `concavityFun A f` along the negative real ray `z = -(r : ℂ)`. -/
theorem concavityFun_neg_ofReal (A r : ℝ) (f : ℂ → ℂ) :
    concavityFun A f (-(r : ℂ)) =
      (2 / ((A : ℂ) - 1)) *
        ((((A : ℂ) + 1) / 2) * ((1 - (r : ℂ)) / (1 + (r : ℂ))) - 1 +
          (r : ℂ) * (deriv (deriv f) (-(r : ℂ)) / deriv f (-(r : ℂ)))) := by
  rw [concavityFun_apply]
  congr 2
  ring_nf

/-- Exact real-part evaluation of `concavityFun A f (-(r : ℂ))` for `0 ≤ r < 1`. -/
theorem re_concavityFun_neg_ofReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (A : ℝ) (f : ℂ → ℂ) :
    (concavityFun A f (-(r : ℂ))).re =
      (2 / (A - 1)) *
        (((A + 1) / 2) * ((1 - r) / (1 + r)) -
          (1 + (-(r : ℂ)) * (deriv (deriv f) (-(r : ℂ)) / deriv f (-(r : ℂ)))).re) := by
  rw [re_concavityFun_eq, Complex.re_one_add_div_one_sub_neg_ofReal hr0 hr1]

/-! ### Guarded concavity predicate and boundary concave class $\mathrm{Co}(A)$ -/

/-- Critical-point-guarded concavity predicate on `Metric.ball (0 : ℂ) r` (`\label{Def-1.2}`,
`main.tex:L164-L169`): `f` has nonvanishing derivative and strictly positive real part of
`concavityFun A f` throughout $B(0, r)$. -/
def IsConcaveAtRadius (A : ℝ) (f : ℂ → ℂ) (r : ℝ) : Prop :=
  ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧ 0 < (concavityFun A f z).re

/-- Definitional unfolding of `IsConcaveAtRadius`. -/
theorem isConcaveAtRadius_def (A : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    IsConcaveAtRadius A f r ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧ 0 < (concavityFun A f z).re := by rfl

/-- Simp characterization of `IsConcaveAtRadius`. -/
@[simp, grind =]
theorem isConcaveAtRadius_iff {A : ℝ} {f : ℂ → ℂ} {r : ℝ} :
    IsConcaveAtRadius A f r ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧ 0 < (concavityFun A f z).re := by rfl

/-- Nonvanishing of `deriv f` on `Metric.ball (0 : ℂ) r` from `IsConcaveAtRadius`. -/
theorem IsConcaveAtRadius.deriv_ne_zero {A : ℝ} {f : ℂ → ℂ} {r : ℝ}
    (hf : IsConcaveAtRadius A f r) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) : deriv f z ≠ 0 :=
  (hf z hz).1

/-- Positivity of `(concavityFun A f z).re` on `Metric.ball (0 : ℂ) r` from `IsConcaveAtRadius`. -/
theorem IsConcaveAtRadius.re_concavityFun_pos {A : ℝ} {f : ℂ → ℂ} {r : ℝ}
    (hf : IsConcaveAtRadius A f r) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    0 < (concavityFun A f z).re := (hf z hz).2

/-- Monotonicity of `IsConcaveAtRadius` with respect to decreasing radius. -/
theorem IsConcaveAtRadius.mono {A : ℝ} {f : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hf : IsConcaveAtRadius A f r₂) (hr : r₁ ≤ r₂) : IsConcaveAtRadius A f r₁ :=
  fun z hz ↦ hf z (Metric.ball_subset_ball hr hz)

/-- Vacuous satisfaction of `IsConcaveAtRadius` for nonpositive radii `r ≤ 0`. -/
theorem isConcaveAtRadius_of_nonpos {A : ℝ} {f : ℂ → ℂ} {r : ℝ} (hr : r ≤ 0) :
    IsConcaveAtRadius A f r := fun z hz ↦ by
  rw [Metric.ball_eq_empty.mpr hr] at hz
  exact False.elim hz

/-- Congruence of `IsConcaveAtRadius` under agreement on `Metric.ball (0 : ℂ) r`. -/
theorem IsConcaveAtRadius.congr {A : ℝ} {f₁ f₂ : ℂ → ℂ} {r : ℝ}
    (hf : IsConcaveAtRadius A f₁ r) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 r)) :
    IsConcaveAtRadius A f₂ r := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 r) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hT := concavityFun_congr_ball_radius heq A
  exact fun z hz ↦ ⟨hd hz ▸ hf.deriv_ne_zero hz, hT hz ▸ hf.re_concavityFun_pos hz⟩

/-- When `deriv f` is nonvanishing on `Metric.ball (0 : ℂ) r`, `IsConcaveAtRadius A f r` reduces
to `∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (concavityFun A f z).re`. -/
theorem isConcaveAtRadius_iff_of_deriv_ne_zero {A : ℝ} {f : ℂ → ℂ} {r : ℝ}
    (hdf : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0) :
    IsConcaveAtRadius A f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (concavityFun A f z).re :=
  ⟨fun h z hz ↦ (h z hz).2, fun h z hz ↦ ⟨hdf z hz, h z hz⟩⟩

/-- For normalized schlicht `f` and `r ≤ 1`, `IsConcaveAtRadius A f r` reduces to positivity of
`(concavityFun A f z).re` on `Metric.ball (0 : ℂ) r`. -/
theorem isConcaveAtRadius_iff_of_isSchlicht {A : ℝ} {f : ℂ → ℂ} {r : ℝ}
    (hf : Complex.IsSchlicht f) (hr : r ≤ 1) :
    IsConcaveAtRadius A f r ↔ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (concavityFun A f z).re :=
  isConcaveAtRadius_iff_of_deriv_ne_zero fun _ hz ↦
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn
      (Metric.ball_subset_ball hr hz)

/-- Sufficient radial upper-bound criterion for `IsConcaveAtRadius A f r` when `1 < A` and
`r ≤ 1`. -/
theorem isConcaveAtRadius_of_upper_bound {A r : ℝ} {f : ℂ → ℂ} {U : ℝ → ℝ}
    (hA : 1 < A) (hr : r ≤ 1)
    (hdf : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0)
    (hU : ∀ z ∈ Metric.ball (0 : ℂ) r,
      (1 + z * (deriv (deriv f) z / deriv f z)).re ≤ U ‖z‖)
    (hlt : ∀ s ∈ Set.Ico 0 r, U s < ((A + 1) / 2) * ((1 - s) / (1 + s))) :
    IsConcaveAtRadius A f r := by
  intro z hz
  refine ⟨hdf z hz, ?_⟩
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hr hz
  have hs : ‖z‖ ∈ Set.Ico 0 r := ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hpos : 0 < (2 / (A - 1)) * (((A + 1) / 2) * ((1 - ‖z‖) / (1 + ‖z‖)) - U ‖z‖) :=
    mul_pos (div_pos two_pos (sub_pos.mpr hA)) (sub_pos.mpr (hlt ‖z‖ hs))
  exact hpos.trans_le (re_concavityFun_ge_of_re_le hA hz1 (hU z hz))

/-- Analytic boundary concavity class $\mathrm{Co}(A)$ on the unit disc (`\label{Eq-1.3}`,
`main.tex:L150-L163`): normalized analytic functions in $\mathcal{A}$ satisfying
`IsConcaveAtRadius A f 1`. -/
def IsConcaveBoundary (A : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsNormalizedAnalytic f ∧ IsConcaveAtRadius A f 1

/-- Definitional unfolding of `IsConcaveBoundary`. -/
theorem isConcaveBoundary_def (A : ℝ) (f : ℂ → ℂ) :
    IsConcaveBoundary A f ↔ Complex.IsNormalizedAnalytic f ∧ IsConcaveAtRadius A f 1 := by rfl

/-- Simp characterization of `IsConcaveBoundary`. -/
@[simp, grind =]
theorem isConcaveBoundary_iff {A : ℝ} {f : ℂ → ℂ} :
    IsConcaveBoundary A f ↔ Complex.IsNormalizedAnalytic f ∧ IsConcaveAtRadius A f 1 := by rfl

/-- Schlicht boundary concavity class $\mathrm{Co}(A) \cap \mathcal{S}$ (`\label{Eq-1.3}`,
`main.tex:L150-L163`): normalized schlicht functions on the unit disc satisfying
`IsConcaveAtRadius A f 1`. -/
def IsConcaveSchlicht (A : ℝ) (f : ℂ → ℂ) : Prop :=
  Complex.IsSchlicht f ∧ IsConcaveAtRadius A f 1

/-- Definitional unfolding of `IsConcaveSchlicht`. -/
theorem isConcaveSchlicht_def (A : ℝ) (f : ℂ → ℂ) :
    IsConcaveSchlicht A f ↔ Complex.IsSchlicht f ∧ IsConcaveAtRadius A f 1 := by rfl

/-- Simp characterization of `IsConcaveSchlicht`. -/
@[simp, grind =]
theorem isConcaveSchlicht_iff {A : ℝ} {f : ℂ → ℂ} :
    IsConcaveSchlicht A f ↔ Complex.IsSchlicht f ∧ IsConcaveAtRadius A f 1 := by rfl

/-- Every function in `IsConcaveSchlicht A` belongs to `IsConcaveBoundary A`. -/
theorem IsConcaveSchlicht.isConcaveBoundary {A : ℝ} {f : ℂ → ℂ} (hf : IsConcaveSchlicht A f) :
    IsConcaveBoundary A f := ⟨hf.1.isNormalizedAnalytic, hf.2⟩

/-- Any function in `IsConcaveBoundary A` that is injective on `Metric.ball 0 1` belongs to
`IsConcaveSchlicht A`. -/
theorem IsConcaveBoundary.isConcaveSchlicht {A : ℝ} {f : ℂ → ℂ}
    (hf : IsConcaveBoundary A f) (hinj : Set.InjOn f (Metric.ball 0 1)) :
    IsConcaveSchlicht A f :=
  ⟨Complex.isSchlicht_iff.mpr ⟨hf.1.differentiableOn, hinj, hf.1.map_zero, hf.1.deriv_zero⟩, hf.2⟩

/-! ### Half-plane schlicht witness $z \mapsto z / (1 - z)$ for $\mathrm{Co}(A)$ -/

private lemma deriv_div_one_sub_and_second {z : ℂ} (hz : z ≠ 1) :
    deriv (fun w : ℂ ↦ w / (1 - w)) z = 1 / (1 - z) ^ 2 ∧
      deriv (deriv (fun w : ℂ ↦ w / (1 - w))) z = 2 / (1 - z) ^ 3 := by
  refine deriv_and_deriv_deriv_of_hasDerivAt (Ω := {w : ℂ | w ≠ 1}) isOpen_ne
    (fun w ↦ w / (1 - w)) (fun w ↦ 1 / (1 - w) ^ 2) (fun w ↦ 2 / (1 - w) ^ 3) ?_ ?_ hz
  · intro w hw
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    refine ((hasDerivAt_id w).fun_div ((hasDerivAt_id w).const_sub 1) h1w).congr_deriv ?_
    congr 1
    ring
  · intro w hw
    have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have hsq : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 2) (-2 * (1 - w)) w :=
      (((hasDerivAt_id' w).const_sub 1).pow 2).congr_deriv (by ring)
    refine ((hasDerivAt_const w (1 : ℂ)).fun_div hsq (pow_ne_zero 2 h1w)).congr_deriv ?_
    field_simp [h1w]
    ring

/-- The half-plane Möbius map `z ↦ z / (1 - z)` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_div_one_sub : Complex.IsSchlicht (fun z : ℂ ↦ z / (1 - z)) := by
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun _ hz ↦ one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  rw [Complex.isSchlicht_iff]
  refine ⟨differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id) h1z,
    fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, by simp, ?_⟩
  · have hcross : z₁ * (1 - z₂) = z₂ * (1 - z₁) :=
      (div_eq_div_iff (h1z z₁ hz₁) (h1z z₂ hz₂)).mp heq
    linear_combination hcross
  · rw [(deriv_div_one_sub_and_second zero_ne_one).1]
    norm_num

/-- Exact identity `concavityFun A (fun w ↦ w / (1 - w)) z = (1 + z) / (1 - z)` for all `A ≠ 1`
and `z ≠ 1`. -/
theorem concavityFun_div_one_sub {A : ℝ} (hA : A ≠ 1) {z : ℂ} (hz : z ≠ 1) :
    concavityFun A (fun w : ℂ ↦ w / (1 - w)) z = (1 + z) / (1 - z) := by
  obtain ⟨hd1, hd2⟩ := deriv_div_one_sub_and_second hz
  have hA' : (A : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hA)
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [concavityFun_apply, hd1, hd2]
  field_simp [hA', h1z]
  ring

/-- The half-plane schlicht map `z ↦ z / (1 - z)` satisfies `IsConcaveAtRadius A _ 1` for every
`A ≠ 1`. -/
theorem isConcaveAtRadius_one_div_one_sub {A : ℝ} (hA : A ≠ 1) :
    IsConcaveAtRadius A (fun w : ℂ ↦ w / (1 - w)) 1 := by
  rw [isConcaveAtRadius_iff_of_isSchlicht isSchlicht_div_one_sub le_rfl]
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : z ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hz1
    exact lt_irrefl 1 hz1
  rw [concavityFun_div_one_sub hA hne]
  exact (div_pos (sub_pos.mpr hz1) (by linarith [norm_nonneg z])).trans_le
    (Complex.re_one_add_div_one_sub_ge hz)

/-- The half-plane schlicht map `z ↦ z / (1 - z)` belongs to `IsConcaveSchlicht A` for every
`A ≠ 1` (in particular for all `1 < A`). -/
theorem isConcaveSchlicht_div_one_sub {A : ℝ} (hA : A ≠ 1) :
    IsConcaveSchlicht A (fun w : ℂ ↦ w / (1 - w)) :=
  ⟨isSchlicht_div_one_sub, isConcaveAtRadius_one_div_one_sub hA⟩

/-- The half-plane schlicht map `z ↦ z / (1 - z)` belongs to `IsConcaveBoundary A` for every
`A ≠ 1`. -/
theorem isConcaveBoundary_div_one_sub {A : ℝ} (hA : A ≠ 1) :
    IsConcaveBoundary A (fun w : ℂ ↦ w / (1 - w)) :=
  (isConcaveSchlicht_div_one_sub hA).isConcaveBoundary

/-- Image of the open unit disc under `z ↦ z / (1 - z)`: the open half-plane
`{w : ℂ | -1 / 2 < w.re}`. -/
theorem image_div_one_sub_ball :
    (fun z : ℂ ↦ z / (1 - z)) '' Metric.ball 0 1 = {w : ℂ | -1 / 2 < w.re} := by
  ext w
  simp only [mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h1z : 1 - z ≠ 0 := one_sub_ne_zero_of_norm_lt_one hz1
    have hid : z / (1 - z) + (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) * ((1 + z) / (1 - z)) := by
      push_cast
      field_simp [h1z]
      ring
    have hre := congrArg Complex.re hid
    rw [Complex.add_re, Complex.re_ofReal_mul] at hre
    have hdiv_re : ((1 : ℂ) / 2).re = 1 / 2 := by norm_num
    rw [hdiv_re] at hre
    have hpos : 0 < ((1 + z) / (1 - z)).re :=
      (div_pos (sub_pos.mpr hz1) (by linarith [norm_nonneg z])).trans_le
        (Complex.re_one_add_div_one_sub_ge hz)
    linarith
  · have hw1_re : 0 < (1 + w).re := by
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hw1 : 1 + w ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_re] at hw1_re
      exact lt_irrefl 0 hw1_re
    refine ⟨w / (1 + w), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div]
      have hpos : 0 < ‖1 + w‖ := norm_pos_iff.mpr hw1
      rw [div_lt_one hpos, ← sq_lt_sq₀ (norm_nonneg w) hpos.le,
        ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add]
      linarith
    · field_simp [hw1]
      ring

/-- Geometric concavity check: the complement `ℂ \ ((fun z ↦ z / (1 - z)) '' Metric.ball 0 1)` is
the closed half-plane `{w : ℂ | w.re ≤ -1 / 2}`, which is convex over `ℝ`. -/
theorem convex_compl_image_div_one_sub :
    Convex ℝ (((fun z : ℂ ↦ z / (1 - z)) '' Metric.ball 0 1)ᶜ) := by
  rw [image_div_one_sub_ball]
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  simp only [mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hw₁ hw₂ ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
  nlinarith

/-- The Avkhadiev–Wirths wedge map `z ↦ z * (2 - z) / (2 * (1 - z) ^ 2)` belongs to
`IsConcaveSchlicht 2`. -/
theorem isConcaveSchlicht_mul_two_sub_div_sq :
    IsConcaveSchlicht 2 (fun z : ℂ ↦ z * (2 - z) / (2 * (1 - z) ^ 2)) := by
  let g : ℂ → ℂ := fun z ↦ z * (2 - z) / (2 * (1 - z) ^ 2)
  have h1z : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ≠ 0 :=
    fun _ hz ↦ one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, 2 * (1 - z) ^ 2 ≠ 0 :=
    fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (h1z z hz))
  have hderivs : ∀ z : ℂ, z ≠ 1 →
      deriv g z = 1 / (1 - z) ^ 3 ∧ deriv (deriv g) z = 3 / (1 - z) ^ 4 := by
    intro z hz
    refine deriv_and_deriv_deriv_of_hasDerivAt (Ω := {w : ℂ | w ≠ 1}) isOpen_ne
      g (fun w ↦ 1 / (1 - w) ^ 3) (fun w ↦ 3 / (1 - w) ^ 4) ?_ ?_ hz
    · intro w hw
      have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      have h2w : 2 * (1 - w) ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 h1w)
      have hnum : HasDerivAt (fun u : ℂ ↦ u * (2 - u)) (2 - 2 * w) w :=
        ((hasDerivAt_id' w).fun_mul ((hasDerivAt_id' w).const_sub 2)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun u : ℂ ↦ 2 * (1 - u) ^ 2) (-4 * (1 - w)) w :=
        ((((hasDerivAt_id' w).const_sub 1).pow 2).const_mul 2).congr_deriv (by ring)
      refine (hnum.fun_div hsq h2w).congr_deriv ?_
      field_simp [h1w]
      ring
    · intro w hw
      have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      have hcb : HasDerivAt (fun u : ℂ ↦ (1 - u) ^ 3) (-3 * (1 - w) ^ 2) w :=
        (((hasDerivAt_id' w).const_sub 1).pow 3).congr_deriv (by ring)
      refine ((hasDerivAt_const w (1 : ℂ)).fun_div hcb (pow_ne_zero 3 h1w)).congr_deriv ?_
      field_simp [h1w]
      ring
  have hsch : Complex.IsSchlicht g := by
    rw [Complex.isSchlicht_iff]
    refine ⟨(differentiableOn_id.mul ((differentiableOn_const 2).sub differentiableOn_id)).div
      ((differentiableOn_const 2).mul (((differentiableOn_const 1).sub differentiableOn_id).pow 2))
      hden, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, by simp [g], ?_⟩
    · have hcross : z₁ * (2 - z₁) * (2 * (1 - z₂) ^ 2) = z₂ * (2 - z₂) * (2 * (1 - z₁) ^ 2) :=
        (div_eq_div_iff (hden z₁ hz₁) (hden z₂ hz₂)).mp heq
      have hfac : 2 * (z₁ - z₂) * (2 - (z₁ + z₂)) = 0 := by linear_combination hcross
      have hsum_lt : ‖z₁ + z₂‖ < 2 := by
        refine (norm_add_le z₁ z₂).trans_lt ?_
        linarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂]
      have h2ne : 2 - (z₁ + z₂) ≠ 0 := fun h0 ↦ by
        have heq2 : z₁ + z₂ = 2 := (sub_eq_zero.mp h0).symm
        rw [heq2] at hsum_lt
        norm_num at hsum_lt
      rcases mul_eq_zero.mp hfac with h12 | h3
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left two_ne_zero)
      · exact absurd h3 h2ne
    · rw [(hderivs 0 zero_ne_one).1]
      norm_num
  refine ⟨hsch, (isConcaveAtRadius_iff_of_isSchlicht hsch le_rfl).mpr fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hne : z ≠ 1 := fun h ↦ by
    rw [h, norm_one] at hz1
    exact lt_irrefl 1 hz1
  obtain ⟨hd1, hd2⟩ := hderivs z hne
  have h1z_ne : 1 - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hT : concavityFun 2 g z = 1 := by
    rw [concavityFun_apply, hd1, hd2]
    push_cast
    field_simp [h1z_ne]
    ring
  rw [hT, Complex.one_re]
  exact zero_lt_one

/-- Negative guard check: `z ↦ z ^ 2` fails `IsConcaveAtRadius A _ r` for every `0 < r` because
its derivative vanishes at `0`. -/
theorem not_isConcaveAtRadius_sq (A : ℝ) {r : ℝ} (hr : 0 < r) :
    ¬ IsConcaveAtRadius A (fun z : ℂ ↦ z ^ 2) r := fun hf ↦ by
  have h0 := hf.deriv_ne_zero (mem_ball_self hr)
  simp at h0

/-! ### Radius of concavity and master sharp-radius characterization -/

/-- The radius of concavity $R_{\mathrm{Co}(A)}(\mathcal{F})$ of a family `F : Set (ℂ → ℂ)` on
`(0, 1]` (`\label{Def-1.2}` and `Definition 1.3`, `main.tex:L164-L174`), defined as the supremum
of admissible radii `r ∈ (0, 1]` on which every `f ∈ F` satisfies `IsConcaveAtRadius A f r`. -/
noncomputable def radiusOfConcavity (A : ℝ) (F : Set (ℂ → ℂ)) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConcaveAtRadius A f r}

/-- Definitional formula for `radiusOfConcavity`. -/
theorem radiusOfConcavity_def (A : ℝ) (F : Set (ℂ → ℂ)) :
    radiusOfConcavity A F = sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConcaveAtRadius A f r} := by
  rfl

/-- The set of admissible concavity radii in `Set.Ioc 0 1` is bounded above by `1`. -/
theorem bddAbove_concavityRadii (A : ℝ) (F : Set (ℂ → ℂ)) :
    BddAbove {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConcaveAtRadius A f r} :=
  ⟨1, fun _ hr ↦ hr.1.2⟩

/-- `radiusOfConcavity A F` is always nonnegative. -/
theorem radiusOfConcavity_nonneg (A : ℝ) (F : Set (ℂ → ℂ)) : 0 ≤ radiusOfConcavity A F :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.1.le

/-- `radiusOfConcavity A F` never exceeds `1`. -/
theorem radiusOfConcavity_le_one (A : ℝ) (F : Set (ℂ → ℂ)) : radiusOfConcavity A F ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ hr.1.2) zero_le_one

/-- Every admissible radius `r ∈ Set.Ioc 0 1` bounds `radiusOfConcavity A F` from below. -/
theorem le_radiusOfConcavity {A r : ℝ} {F : Set (ℂ → ℂ)}
    (hr : r ∈ Set.Ioc 0 1) (hF : ∀ f ∈ F, IsConcaveAtRadius A f r) :
    r ≤ radiusOfConcavity A F :=
  le_csSup (bddAbove_concavityRadii A F) ⟨hr, hF⟩

/-- Upper bound on `radiusOfConcavity A F` when concavity fails for every `r ∈ Set.Ioc R 1`. -/
theorem radiusOfConcavity_le_of_not_forall {A R : ℝ} {F : Set (ℂ → ℂ)}
    (hR0 : 0 ≤ R) (hnot : ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r) :
    radiusOfConcavity A F ≤ R := by
  refine Real.sSup_le (fun r hr ↦ ?_) hR0
  by_contra hlt
  push Not at hlt
  exact hnot r ⟨hlt, hr.1.2⟩ hr.2

/-- Antitonicity of `radiusOfConcavity` with respect to set inclusion `F₁ ⊆ F₂`. -/
theorem radiusOfConcavity_anti {A : ℝ} {F₁ F₂ : Set (ℂ → ℂ)} (hsub : F₁ ⊆ F₂) :
    radiusOfConcavity A F₂ ≤ radiusOfConcavity A F₁ := by
  let S₁ := {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F₁, IsConcaveAtRadius A f r}
  let S₂ := {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F₂, IsConcaveAtRadius A f r}
  rcases S₂.eq_empty_or_nonempty with hemp | hne
  · change sSup S₂ ≤ radiusOfConcavity A F₁
    rw [hemp, Real.sSup_empty]
    exact radiusOfConcavity_nonneg A F₁
  · exact csSup_le_csSup (bddAbove_concavityRadii A F₁) hne
      fun _ hr ↦ ⟨hr.1, fun f hf ↦ hr.2 f (hsub hf)⟩

/-- Every `f ∈ F` satisfies `IsConcaveAtRadius A f (radiusOfConcavity A F)` at the supremal radius
itself. -/
theorem isConcaveAtRadius_radiusOfConcavity {A : ℝ} {F : Set (ℂ → ℂ)} {f : ℂ → ℂ} (hf : f ∈ F) :
    IsConcaveAtRadius A f (radiusOfConcavity A F) := by
  intro z hz
  have hnorm : ‖z‖ < radiusOfConcavity A F := mem_ball_zero_iff.mp hz
  have hne : {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ g ∈ F, IsConcaveAtRadius A g r}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [radiusOfConcavity_def, hemp, Real.sSup_empty] at hnorm
    linarith [norm_nonneg z]
  obtain ⟨r, hr, hzr⟩ := exists_lt_of_lt_csSup hne hnorm
  exact hr.2 f hf z (mem_ball_zero_iff.mpr hzr)

/-- Whenever `0 < radiusOfConcavity A F`, `radiusOfConcavity A F` is the greatest element of the
admissible radius set `{r ∈ Set.Ioc 0 1 | ∀ f ∈ F, IsConcaveAtRadius A f r}`. -/
theorem isGreatest_concavityRadii_of_pos {A : ℝ} {F : Set (ℂ → ℂ)}
    (hpos : 0 < radiusOfConcavity A F) :
    IsGreatest {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsConcaveAtRadius A f r}
      (radiusOfConcavity A F) :=
  ⟨⟨⟨hpos, radiusOfConcavity_le_one A F⟩, fun _ hf ↦ isConcaveAtRadius_radiusOfConcavity hf⟩,
    fun _ hr ↦ le_csSup (bddAbove_concavityRadii A F) hr⟩

/-- **Master sharp-radius characterization.** If `R ∈ Set.Ioo 0 1`, every `f ∈ F` is concave on
`Metric.ball 0 R`, and every `r ∈ Set.Ioo R 1` admits a witness `f ∈ F` and a point
`z ∈ Metric.ball 0 r` violating `deriv f z ≠ 0 ∧ 0 < (concavityFun A f z).re`, then
`radiusOfConcavity A F = R`, `R` is itself admissible, and no `r ∈ Set.Ioc R 1` is admissible. -/
theorem radiusOfConcavity_eq_of_sharp {A R : ℝ} {F : Set (ℂ → ℂ)}
    (hR : R ∈ Set.Ioo 0 1)
    (hconc : ∀ f ∈ F, IsConcaveAtRadius A f R)
    (hsharp : ∀ r ∈ Set.Ioo R 1, ∃ f ∈ F, ∃ z ∈ Metric.ball (0 : ℂ) r,
      ¬ (deriv f z ≠ 0 ∧ 0 < (concavityFun A f z).re)) :
    radiusOfConcavity A F = R ∧
      (∀ f ∈ F, IsConcaveAtRadius A f R) ∧
      ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r := by
  have hnot : ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r := by
    intro r hr hall
    rcases lt_or_eq_of_le hr.2 with hr1 | rfl
    · obtain ⟨f, hf, z, hz, hbad⟩ := hsharp r ⟨hr.1, hr1⟩
      exact hbad (hall f hf z hz)
    · have hmid : (R + 1) / 2 ∈ Set.Ioo R 1 := ⟨by linarith [hR.2], by linarith [hR.2]⟩
      obtain ⟨f, hf, z, hz, hbad⟩ := hsharp ((R + 1) / 2) hmid
      exact hbad ((hall f hf).mono hmid.2.le z hz)
  refine ⟨le_antisymm (radiusOfConcavity_le_of_not_forall hR.1.le hnot)
    (le_radiusOfConcavity ⟨hR.1, hR.2.le⟩ hconc), hconc, hnot⟩

/-- Sharp-radius criterion via negative-real radial witnesses on a subinterval `Set.Ioo R b`
(`R ∈ Set.Ioo 0 b`, `b ≤ 1`): if `(concavityFun A f (-(s : ℂ))).re ≤ 0` for some `f ∈ F` at each
`s ∈ Set.Ioo R b`, then `radiusOfConcavity A F = R`. -/
theorem radiusOfConcavity_eq_of_neg_radial_upper {A R b : ℝ} {F : Set (ℂ → ℂ)}
    (hR : R ∈ Set.Ioo 0 b) (hb : b ≤ 1)
    (hconc : ∀ f ∈ F, IsConcaveAtRadius A f R)
    (hsharp : ∀ s ∈ Set.Ioo R b, ∃ f ∈ F, (concavityFun A f (-(s : ℂ))).re ≤ 0) :
    radiusOfConcavity A F = R ∧
      (∀ f ∈ F, IsConcaveAtRadius A f R) ∧
      ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r := by
  refine radiusOfConcavity_eq_of_sharp ⟨hR.1, hR.2.trans_le hb⟩ hconc fun r hr ↦ ?_
  let s : ℝ := (R + min r b) / 2
  have hmin : R < min r b := lt_min hr.1 hR.2
  have hs_mem : s ∈ Set.Ioo R b := by
    refine ⟨?_, ?_⟩
    · dsimp [s]
      linarith
    · dsimp [s]
      linarith [min_le_right r b]
  have hs_pos : 0 < s := hR.1.trans hs_mem.1
  have hs_lt_r : s < r := by
    dsimp [s]
    linarith [min_le_left r b]
  obtain ⟨f, hf, hle⟩ := hsharp s hs_mem
  refine ⟨f, hf, -(s : ℂ), ?_, fun h ↦ not_lt_of_ge hle h.2⟩
  rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  exact hs_lt_r

/-- Sharp-radius criterion via negative-real radial witnesses on `Set.Ioo R 1` with strict
negativity `(concavityFun A f (-(s : ℂ))).re < 0`. -/
theorem radiusOfConcavity_eq_of_neg_radial_lt_zero {A R : ℝ} {F : Set (ℂ → ℂ)}
    (hR : R ∈ Set.Ioo 0 1)
    (hconc : ∀ f ∈ F, IsConcaveAtRadius A f R)
    (hsharp : ∀ s ∈ Set.Ioo R 1, ∃ f ∈ F, (concavityFun A f (-(s : ℂ))).re < 0) :
    radiusOfConcavity A F = R ∧
      (∀ f ∈ F, IsConcaveAtRadius A f R) ∧
      ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r :=
  radiusOfConcavity_eq_of_neg_radial_upper hR le_rfl hconc fun s hs ↦
    let ⟨f, hf, hlt⟩ := hsharp s hs
    ⟨f, hf, hlt.le⟩

/-- Sharp-radius criterion for a single extremal function `f₀ ∈ F` satisfying
`(concavityFun A f₀ (-(s : ℂ))).re < 0` on `Set.Ioo R b` (`R ∈ Set.Ioo 0 b`, `b ≤ 1`). -/
theorem radiusOfConcavity_eq_of_extremal_neg_radial {A R b : ℝ} {F : Set (ℂ → ℂ)} {f₀ : ℂ → ℂ}
    (hR : R ∈ Set.Ioo 0 b) (hb : b ≤ 1)
    (hconc : ∀ f ∈ F, IsConcaveAtRadius A f R) (hf₀ : f₀ ∈ F)
    (hsharp : ∀ s ∈ Set.Ioo R b, (concavityFun A f₀ (-(s : ℂ))).re < 0) :
    radiusOfConcavity A F = R ∧
      (∀ f ∈ F, IsConcaveAtRadius A f R) ∧
      ∀ r ∈ Set.Ioc R 1, ¬ ∀ f ∈ F, IsConcaveAtRadius A f r :=
  radiusOfConcavity_eq_of_neg_radial_upper hR hb hconc fun s hs ↦ ⟨f₀, hf₀, (hsharp s hs).le⟩

/-- Benchmark evaluation: the singleton family `{fun z ↦ z / (1 - z)}` has radius of concavity `1`
for every `A ≠ 1`. -/
theorem radiusOfConcavity_div_one_sub {A : ℝ} (hA : A ≠ 1) :
    radiusOfConcavity A {fun z : ℂ ↦ z / (1 - z)} = 1 := by
  refine le_antisymm (radiusOfConcavity_le_one A _)
    (le_radiusOfConcavity ⟨zero_lt_one, le_rfl⟩ fun f hf ↦ ?_)
  rw [mem_singleton_iff.mp hf]
  exact isConcaveAtRadius_one_div_one_sub hA

/-- Exact benchmark evaluation: for every `1 < A`, the singleton family `{id}` has sharp radius of
concavity `(A - 1) / (A + 3)`. -/
theorem radiusOfConcavity_singleton_id {A : ℝ} (hA : 1 < A) :
    radiusOfConcavity A {id} = (A - 1) / (A + 3) := by
  have hA3 : 0 < A + 3 := by linarith
  have hR : (A - 1) / (A + 3) ∈ Set.Ioo 0 1 :=
    ⟨div_pos (sub_pos.mpr hA) hA3, (div_lt_one hA3).mpr (by linarith)⟩
  refine (radiusOfConcavity_eq_of_extremal_neg_radial hR le_rfl ?_ (mem_singleton id) ?_).1
  · intro f hf
    rw [mem_singleton_iff.mp hf]
    refine isConcaveAtRadius_of_upper_bound (U := fun _ ↦ 1) hA hR.2.le
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun s hs ↦ ?_
    have hs1 : 0 < 1 + s := by linarith [hs.1]
    have hlt : s * (A + 3) < A - 1 := (lt_div_iff₀ hA3).mp hs.2
    rw [div_mul_div_comm, one_lt_div (by positivity)]
    linarith
  · intro s hs
    have hd_id : deriv (id : ℂ → ℂ) = fun _ ↦ 1 := funext deriv_id
    rw [re_concavityFun_neg_ofReal (hR.1.trans hs.1).le hs.2, hd_id, deriv_const, zero_div,
      mul_zero, add_zero, Complex.one_re]
    have hs1 : 0 < 1 + s := by linarith [hR.1, hs.1]
    have hgt : A - 1 < s * (A + 3) := (div_lt_iff₀ hA3).mp hs.1
    have h1 : ((A + 1) / 2) * ((1 - s) / (1 + s)) < 1 := by
      rw [div_mul_div_comm, div_lt_one (by positivity)]
      linarith
    exact mul_neg_of_pos_of_neg (div_pos two_pos (sub_pos.mpr hA)) (by linarith)

end Papers.arxiv_2408_15544
