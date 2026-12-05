module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petar Melentijević, "Best constants in
   reverse Riesz-type inequalities for analytic and co-analytic projections", arXiv:2408.02453,
   https://arxiv.org/abs/2408.02453, DOI: https://doi.org/10.1016/j.jmaa.2025.129336. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02453.PlurisubharmonicMinorants

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Polar Reductions and Stationary-Point Analysis for Reverse Riesz Minorants

Formalizes Section 4 of Melentijević's paper under standard Lean axioms, reducing the two-variable
complex inequalities on $(z, w)$ to boundary profiles via polar coordinates $z = 1$, $w = r e^{it}$
with $r \in [0, 1]$ and $t \in [0, \pi]$:

1. **Small-exponent polar functional** (`rieszPolarSmall`, $1 < p \le 2$): continuity on
   $[0, 1] \times [0, \pi]$, power-mean reduction from $s \ge p$ to $s = p$, vanishing at
   $p = s = 2$, angular monotonicity on $[0, \pi - \pi / p]$, nonpositivity at interior
   coordinatewise local maxima in $(0, 1) \times (\pi - \pi / p, \pi)$, and nonpositivity along the
   unit-circle edge $r = 1$.
2. **Large-exponent polar functional** (`rieszPolarLarge`, $p \ge 2$ / $p \ge 4$): continuity on
   $[0, 1] \times [0, \pi]$, power-mean reduction from $s \ge p / (p - 1)$ to $s = p / (p - 1)$,
   outer-angle reduction $[2\pi / p, \pi] \to 2\pi / p$, middle-angle antitonicity
   $[\pi / p, 2\pi / p] \to \pi / p$ for $p \ge 4$, nonpositivity at interior coordinatewise local
   maxima in $(0, 1) \times (0, \pi / p)$ for $p \ge 4$, and nonpositivity along $r = 1$ on
   $[0, \pi / p]$ for $p > 2$.

## Main declarations

* `rieszPolarSmall`, `rieszPolarSmall_def`, `continuousOn_rieszPolarSmall`,
  `rieszPolarSmall_le_self_exp`, `rieszPolarSmall_two`, `rieszPolarSmall_le_at_pi_sub_pi_div`,
  `rieszPolarSmall_le_zero_of_isLocalMax`, `rieszPolarSmall_one_le_zero`.
* `rieszPolarLarge`, `rieszPolarLarge_def`, `continuousOn_rieszPolarLarge`,
  `rieszPolarLarge_le_dual_exp`, `rieszPolarLarge_le_at_two_pi_div`, `rieszPolarLarge_le_at_pi_div`,
  `rieszPolarLarge_le_zero_of_isLocalMax`, `rieszPolarLarge_one_le_zero`.

## Source correspondence

In `main.tex` (`arXiv:2408.02453v1`, Section 4, lines 285–406):
* Power-mean reduction for $s \ge p$ and `\label{svod1}` (lines 290–298):
  `rieszPolarSmall`, `rieszPolarSmall_le_self_exp`, `rieszPolarSmall_two`.
* Angular monotonicity, stationary-point analysis, and $r = 1$ edge for $1 < p \le 2$
  (lines 300–351): `rieszPolarSmall_le_at_pi_sub_pi_div`,
  `rieszPolarSmall_le_zero_of_isLocalMax`, `rieszPolarSmall_one_le_zero`.
* `\label{svod2}`, power-mean reduction, angular reductions, stationary-point analysis, and $r = 1$
  edge for $p > 2$ (lines 356–405): `rieszPolarLarge`, `rieszPolarLarge_le_dual_exp`,
  `rieszPolarLarge_le_at_two_pi_div`, `rieszPolarLarge_le_at_pi_div`,
  `rieszPolarLarge_le_zero_of_isLocalMax`, `rieszPolarLarge_one_le_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02453

open Filter Set
open scoped Real Topology

/-! ### 1. Shared Calculus, Power-Mean, Radial-Ratio, Concavity, and Stationary Helpers -/

private lemma monotoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x) : MonotoneOn f (Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hfc
    (by rw [interior_Icc]; exact fun x hx ↦ (hfd x hx).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hf')

private lemma antitoneOn_Icc_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hfc : ContinuousOn f (Icc a b)) (hfd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, f' x ≤ 0) : AntitoneOn f (Icc a b) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hfc
    (by rw [interior_Icc]; exact fun x hx ↦ (hfd x hx).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hf')

private lemma nonpos_Icc_of_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hopen : ∀ x ∈ Ico a b, f x ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · have hmem : x ∈ closure (Ico a x) := by rw [closure_Ico hab.ne]; exact right_mem_Icc.mpr hab.le
    have : (𝓝[Ico a x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact le_of_tendsto ((hfc x (right_mem_Icc.mpr hab.le)).mono Ico_subset_Icc_self)
      (eventually_nhdsWithin_of_forall hopen)
  · exact hopen x ⟨hx.1, hlt⟩

private lemma nonpos_Icc_of_Ioc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hopen : ∀ x ∈ Ioc a b, f x ≤ 0) :
    ∀ x ∈ Icc a b, f x ≤ 0 := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with hax | hlt
  · rw [← hax]
    have hmem : a ∈ closure (Ioc a b) := by rw [closure_Ioc hab.ne]; exact left_mem_Icc.mpr hab.le
    have : (𝓝[Ioc a b] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
    exact le_of_tendsto ((hfc a (left_mem_Icc.mpr hab.le)).mono Ioc_subset_Icc_self)
      (eventually_nhdsWithin_of_forall hopen)
  · exact hopen x ⟨hlt, hx.2⟩

private lemma hasDerivAt_sin_const_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin (c * y)) (c * Real.cos (c * x)) x := by
  convert ((hasDerivAt_id' x).const_mul c).sin using 1; ring

private lemma hasDerivAt_cos_const_mul (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (c * y)) (-c * Real.sin (c * x)) x := by
  convert ((hasDerivAt_id' x).const_mul c).cos using 1; ring

private lemma hasDerivAt_cos_affine (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.cos (a - b * y)) (b * Real.sin (a - b * x)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a - b * y) (-b) x := by
    convert ((hasDerivAt_id' x).const_mul b).const_sub a using 1; ring
  convert hlin.cos using 1; ring

private lemma rpow_eq_self_mul_rpow_sub_one {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    x ^ y = x * x ^ (y - 1) := by
  calc x ^ y = x ^ ((y - 1) + 1) := by congr 1; ring
    _ = x * x ^ (y - 1) := by rw [Real.rpow_add_one hx (y - 1), mul_comm]

private lemma sq_one_sub_le_polarQuad {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (1 - r) ^ 2 ≤ 1 + r ^ 2 + 2 * r * Real.cos t := by
  nlinarith [Real.neg_one_le_cos t]

private lemma polarQuad_nonneg {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    0 ≤ 1 + r ^ 2 + 2 * r * Real.cos t :=
  (sq_nonneg (1 - r)).trans (sq_one_sub_le_polarQuad hr t)

private lemma polarQuad_pos_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos t :=
  lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hr1)) (sq_one_sub_le_polarQuad hr0 t)

private lemma polarQuad_pos_of_cos_gt_neg_one {r t : ℝ} (hr : 0 < r) (ht : -1 < Real.cos t) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos t := by nlinarith [sq_nonneg (1 - r)]

private lemma two_add_two_cos_le_polarQuad_div {r : ℝ} (hr : 0 < r) (t : ℝ) :
    2 + 2 * Real.cos t ≤ (1 + r ^ 2 + 2 * r * Real.cos t) / r := by
  rw [le_div_iff₀ hr]; nlinarith [sq_nonneg (1 - r)]

private lemma rpow_mean_one_add_rpow_le {p q s r : ℝ} (hp : 0 < p) (hq : 0 < q) (hqs : q ≤ s)
    (hr : 0 ≤ r) : ((1 + r ^ q) / 2) ^ (p / q) ≤ ((1 + r ^ s) / 2) ^ (p / s) := by
  have hs : 0 < s := hq.trans_le hqs
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z : Fin 2 → ℝ := ![1, r ^ q]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w i := fun i _ ↦ by
    fin_cases i <;> norm_num [w]
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i = 1 := by
    simp [Fin.sum_univ_two, w]; norm_num
  have hz0 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z i := fun i _ ↦ by
    fin_cases i
    · norm_num [z]
    · exact Real.rpow_nonneg hr q
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w z hw0 hw1 hz0
    ((one_le_div hq).2 hqs)
  have hpow : (r ^ q) ^ (s / q) = r ^ s := by
    rw [← Real.rpow_mul hr]; congr 1; field_simp [hq.ne']
  simp only [Fin.sum_univ_two, w, z, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, Real.one_rpow, hpow] at hmean
  rw [show 1 / 2 + 1 / 2 * r ^ q = (1 + r ^ q) / 2 by ring,
    show 1 / 2 + 1 / 2 * r ^ s = (1 + r ^ s) / 2 by ring] at hmean
  have hbase_nn : 0 ≤ (1 + r ^ q) / 2 := by positivity [Real.rpow_nonneg hr q]
  calc ((1 + r ^ q) / 2) ^ (p / q)
      = (((1 + r ^ q) / 2) ^ (s / q)) ^ (p / s) := by
        rw [← Real.rpow_mul hbase_nn]; congr 1; field_simp [hs.ne']
    _ ≤ ((1 + r ^ s) / 2) ^ (p / s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hmean (div_pos hp hs).le

private lemma radialDenom_neg {s r : ℝ} (hs : 0 < s) (hr : r ∈ Ioo (0 : ℝ) 1) :
    r - r ^ (1 - s) < 0 := by
  have hrs_lt : r ^ s < 1 := by simpa using Real.rpow_lt_rpow hr.1.le hr.2 hs
  have hprod : r ^ (1 - s) * r ^ s = r := by
    rw [← Real.rpow_add hr.1, sub_add_cancel, Real.rpow_one]
  nlinarith [Real.rpow_pos_of_pos hr.1 (1 - s)]

private lemma one_sub_two_div_le_radialRatio {s r : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2)
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 - 2 / s ≤ (1 - r ^ (2 - s)) / (r - r ^ (1 - s)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  have hr_pos : 0 < r := hr.1
  let ψ : ℝ → ℝ := fun x ↦ (2 - s) * (1 - x ^ s) - s * x ^ (s - 1) + s * x
  let ψ' : ℝ → ℝ := fun x ↦ -s * (2 - s) * x ^ (s - 1) - s * (s - 1) * x ^ (s - 2) + s
  let ψ'' : ℝ → ℝ :=
    fun x ↦ -s * (2 - s) * ((s - 1) * x ^ (s - 2)) - s * (s - 1) * ((s - 2) * x ^ (s - 3))
  have hd1 : ∀ x ∈ Icc r 1, HasDerivAt ψ (ψ' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hr_pos.trans_le hx.1
    have h1 := ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hx_pos.ne')).const_sub 1).const_mul
      (2 - s)
    have h2 := (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hx_pos.ne')).const_mul s
    have h3 := (hasDerivAt_id' x).const_mul s
    exact ((h1.sub h2).add h3).congr_deriv
      (by dsimp [ψ']; rw [show s - 1 - 1 = s - 2 by ring]; ring)
  have hd2 : ∀ x ∈ Icc r 1, HasDerivAt ψ' (ψ'' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hr_pos.trans_le hx.1
    have h1 :=
      (Real.hasDerivAt_rpow_const (p := s - 1) (Or.inl hx_pos.ne')).const_mul (-s * (2 - s))
    have h2 :=
      (Real.hasDerivAt_rpow_const (p := s - 2) (Or.inl hx_pos.ne')).const_mul (s * (s - 1))
    exact ((h1.sub h2).add (hasDerivAt_const x s)).congr_deriv
      (by dsimp [ψ'']; rw [show s - 1 - 1 = s - 2 by ring, show s - 2 - 1 = s - 3 by ring]; ring)
  have hψ'_mono : MonotoneOn ψ' (Icc r 1) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd2 x ⟨hx.1.le, hx.2.le⟩) fun x hx ↦ ?_
    have hx_pos : 0 < x := hr_pos.trans hx.1
    have hpow : x ^ (s - 2) = x ^ (s - 3) * x := by
      rw [rpow_eq_self_mul_rpow_sub_one hx_pos.ne' (s - 2), show s - 2 - 1 = s - 3 by ring,
        mul_comm]
    rw [show ψ'' x = s * (s - 1) * (2 - s) * x ^ (s - 3) * (1 - x) by dsimp [ψ'']; rw [hpow]; ring]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hs_pos.le (sub_nonneg.mpr hs1))
      (sub_nonneg.mpr hs2)) (Real.rpow_nonneg hx_pos.le (s - 3))) (sub_nonneg.mpr hx.2.le)
  have hψ'1 : ψ' 1 = 0 := by dsimp [ψ']; simp; ring
  have hψ_anti : AntitoneOn ψ (Icc r 1) :=
    antitoneOn_Icc_of_hasDerivAt (fun x hx ↦ (hd1 x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hd1 x ⟨hx.1.le, hx.2.le⟩) fun x hx ↦
        hψ'1 ▸ hψ'_mono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr hr.2.le) hx.2.le
  have hψ1 : ψ 1 = 0 := by dsimp [ψ]; simp
  have hψr : 0 ≤ ψ r :=
    hψ1 ▸ hψ_anti (left_mem_Icc.mpr hr.2.le) (right_mem_Icc.mpr hr.2.le) hr.2.le
  have h1_sub_pos : 0 < 1 - r ^ s :=
    sub_pos.mpr (by simpa using Real.rpow_lt_rpow hr_pos.le hr.2 hs_pos)
  have hratio_eq : (1 - r ^ (2 - s)) / (r - r ^ (1 - s)) = (r - r ^ (s - 1)) / (1 - r ^ s) := by
    have hrs1_ne : r ^ (s - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos (s - 1)).ne'
    have hn : (1 - r ^ (2 - s)) * r ^ (s - 1) = r ^ (s - 1) - r := by
      rw [sub_mul, one_mul, ← Real.rpow_add hr_pos, show 2 - s + (s - 1) = 1 by ring, Real.rpow_one]
    have hd : (r - r ^ (1 - s)) * r ^ (s - 1) = r ^ s - 1 := by
      rw [sub_mul, ← rpow_eq_self_mul_rpow_sub_one hr_pos.ne' s,
        ← Real.rpow_add hr_pos (1 - s) (s - 1), show 1 - s + (s - 1) = 0 by ring, Real.rpow_zero]
    rw [← mul_div_mul_right _ _ hrs1_ne, hn, hd, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [hratio_eq, show 1 - 2 / s = (s - 2) / s by field_simp [hs_pos.ne'],
    div_le_div_iff₀ hs_pos h1_sub_pos]
  dsimp [ψ] at hψr; nlinarith

private lemma mul_sin_le_sin_mul {c α : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hα : α ∈ Icc (0 : ℝ) π) :
    c * Real.sin α ≤ Real.sin (c * α) := by
  simpa using strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, Real.pi_nonneg⟩ hα
    (sub_nonneg.mpr hc.2) hc.1 (sub_add_cancel 1 c)

/-- Unified polar template $\Psi(ρ, θ) = Q(ρ, θ)^{p / 2} / C - ((1 + ρ^s) / 2)^{p / s}
+ ρ^{p / 2} M \cos(\varphi_0 - p θ / 2)$ covering both `rieszPolarSmall` ($\varphi_0 = p \pi / 2$)
and `rieszPolarLarge` on $(-2\pi / p, 2\pi / p)$ ($\varphi_0 = \pi$). -/
private noncomputable def polarTemplate (p s C M φ₀ ρ θ : ℝ) : ℝ :=
  (1 + ρ ^ 2 + 2 * ρ * Real.cos θ) ^ (p / 2) / C - ((1 + ρ ^ s) / 2) ^ (p / s) +
    ρ ^ (p / 2) * M * Real.cos (φ₀ - p / 2 * θ)

private lemma hasDerivAt_polarTemplate_angle (p s C M φ₀ : ℝ) {r t : ℝ}
    (hQ_pos : 0 < 1 + r ^ 2 + 2 * r * Real.cos t) :
    HasDerivAt (polarTemplate p s C M φ₀ r)
      ((-2 * r * Real.sin t) * (p / 2) * (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2 - 1) / C +
        r ^ (p / 2) * M * (p / 2 * Real.sin (φ₀ - p / 2 * t))) t := by
  have hdQ : HasDerivAt (fun θ : ℝ ↦ 1 + r ^ 2 + 2 * r * Real.cos θ) (-2 * r * Real.sin t) t := by
    convert ((Real.hasDerivAt_cos t).const_mul (2 * r)).const_add (1 + r ^ 2) using 1; ring
  have hd1 := (hdQ.rpow_const (p := p / 2) (Or.inl hQ_pos.ne')).div_const C
  have hd3 := (hasDerivAt_cos_affine φ₀ (p / 2) t).const_mul (r ^ (p / 2) * M)
  exact ((hd1.sub (hasDerivAt_const t (((1 + r ^ s) / 2) ^ (p / s)))).add hd3).congr_deriv (by ring)

private lemma mul_polarQuad_rpow_eq (p : ℝ) {r τ : ℝ} (hr_pos : 0 < r)
    (hQ_pos : 0 < 1 + r ^ 2 + 2 * r * Real.cos τ) :
    r * (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1) =
      r ^ (p / 2) * ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) := by
  have hrp_ne : r ^ (p / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
  rw [Real.div_rpow hQ_pos.le hr_pos.le, rpow_eq_self_mul_rpow_sub_one hr_pos.ne' (p / 2)]
  field_simp [hrp_ne]

private lemma two_mul_trig_rpow_div {p A B S : ℝ} (hA : 0 < A) :
    2 * (2 * A * B) * ((2 * A) ^ 2) ^ (p / 2 - 1) / ((2 : ℝ) ^ p * S ^ p) =
      B * A ^ (p - 1) / S ^ p := by
  have h2A_ne : 2 * A ≠ 0 := by positivity
  rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (p / 2 - 1) = p - 2 by ring,
    show 2 * (2 * A * B) * (2 * A) ^ (p - 2) = 2 * B * ((2 * A) ^ (p - 2) * (2 * A)) by ring,
    ← Real.rpow_add_one h2A_ne (p - 2), show p - 2 + 1 = p - 1 by ring,
    Real.mul_rpow two_pos.le hA.le,
    show 2 * B * ((2 : ℝ) ^ (p - 1) * A ^ (p - 1)) =
      (2 * (2 : ℝ) ^ (p - 1)) * (B * A ^ (p - 1)) by ring,
    ← rpow_eq_self_mul_rpow_sub_one two_ne_zero p,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos two_pos p).ne']

private lemma polarTemplate_eq_at_stationary {p s C M φ₀ r t : ℝ}
    (hp_pos : 0 < p) (hs_pos : 0 < s) (hr : r ∈ Ioo (0 : ℝ) 1) (hsin_t : Real.sin t ≠ 0)
    (hmax_r : IsLocalMax (fun ρ ↦ polarTemplate p s C M φ₀ ρ t) r)
    (hmax_t : IsLocalMax (polarTemplate p s C M φ₀ r) t) :
    polarTemplate p s C M φ₀ r t =
      r ^ (p / 2 - 1) * M / (2 * Real.sin t) *
        ((1 - r ^ (2 - s)) * Real.sin (φ₀ - p / 2 * t) +
          (r - r ^ (1 - s)) * Real.sin (t + (φ₀ - p / 2 * t))) := by
  have hr_pos : 0 < r := hr.1
  set Q : ℝ := 1 + r ^ 2 + 2 * r * Real.cos t
  have hQ_pos : 0 < Q := polarQuad_pos_of_lt_one hr_pos.le hr.2 t
  set β : ℝ := φ₀ - p / 2 * t
  have hdt0 := hmax_t.hasDerivAt_eq_zero (hasDerivAt_polarTemplate_angle p s C M φ₀ hQ_pos)
  have h1rs_pos : 0 < (1 + r ^ s) / 2 := by positivity [Real.rpow_pos_of_pos hr_pos s]
  have hdr : HasDerivAt (fun ρ ↦ polarTemplate p s C M φ₀ ρ t)
      ((2 * r + 2 * Real.cos t) * (p / 2) * Q ^ (p / 2 - 1) / C -
        (s * r ^ (s - 1) / 2) * (p / s) * ((1 + r ^ s) / 2) ^ (p / s - 1) +
        (p / 2) * r ^ (p / 2 - 1) * (M * Real.cos β)) r := by
    have hdQ : HasDerivAt (fun ρ : ℝ ↦ 1 + ρ ^ 2 + 2 * ρ * Real.cos t)
        (2 * r + 2 * Real.cos t) r := by
      have hsq : HasDerivAt (fun ρ : ℝ ↦ 1 + ρ ^ 2) (2 * r) r := by
        convert (hasDerivAt_pow 2 r).const_add 1 using 1; ring
      have hlin : HasDerivAt (fun ρ : ℝ ↦ 2 * ρ * Real.cos t) (2 * Real.cos t) r := by
        convert ((hasDerivAt_id' r).const_mul 2).mul_const (Real.cos t) using 1; ring
      exact hsq.add hlin
    have hd1 := (hdQ.rpow_const (p := p / 2) (Or.inl hQ_pos.ne')).div_const C
    have hd2 := (((Real.hasDerivAt_rpow_const (p := s) (Or.inl hr_pos.ne')).const_add 1).div_const
      2).rpow_const (p := p / s) (Or.inl h1rs_pos.ne')
    have hd3 : HasDerivAt (fun ρ : ℝ ↦ ρ ^ (p / 2) * M * Real.cos β)
        ((p / 2) * r ^ (p / 2 - 1) * (M * Real.cos β)) r := by
      convert (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hr_pos.ne')).mul_const
        (M * Real.cos β) using 1
      ext ρ; ring
    exact (hd1.sub hd2).add hd3
  have hdr0 := hmax_r.hasDerivAt_eq_zero hdr
  have hr_pow_split := rpow_eq_self_mul_rpow_sub_one hr_pos.ne' (p / 2)
  have hp2_ne : p / 2 ≠ 0 := (half_pos hp_pos).ne'
  have heq1 : Q ^ (p / 2 - 1) / C = r ^ (p / 2 - 1) * M * Real.sin β / (2 * Real.sin t) := by
    rw [hr_pow_split] at hdt0
    have h0 : (p / 2) * r * ((Q ^ (p / 2 - 1) / C) * (2 * Real.sin t) -
        r ^ (p / 2 - 1) * M * Real.sin β) = 0 := by linear_combination -hdt0
    have hsub := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hp2_ne hr_pos.ne')
    exact (eq_div_iff (mul_ne_zero two_ne_zero hsin_t)).2 (sub_eq_zero.mp hsub)
  have heq2 : ((1 + r ^ s) / 2) ^ (p / s - 1) * r ^ (s - 1) =
      r ^ (p / 2 - 1) * M / Real.sin t *
        ((r + Real.cos t) * Real.sin β + Real.sin t * Real.cos β) := by
    have hps_simp : (s * r ^ (s - 1) / 2) * (p / s) * ((1 + r ^ s) / 2) ^ (p / s - 1) =
        (p / 2) * (((1 + r ^ s) / 2) ^ (p / s - 1) * r ^ (s - 1)) := by field_simp [hs_pos.ne']
    rw [hps_simp] at hdr0
    have h0 : (p / 2) * (2 * (Q ^ (p / 2 - 1) / C) * (r + Real.cos t) -
        ((1 + r ^ s) / 2) ^ (p / s - 1) * r ^ (s - 1) +
        r ^ (p / 2 - 1) * M * Real.cos β) = 0 := by linear_combination hdr0
    have hinner := (mul_eq_zero.mp h0).resolve_left hp2_ne
    rw [heq1] at hinner
    calc ((1 + r ^ s) / 2) ^ (p / s - 1) * r ^ (s - 1)
        = 2 * (r ^ (p / 2 - 1) * M * Real.sin β / (2 * Real.sin t)) * (r + Real.cos t) +
            r ^ (p / 2 - 1) * M * Real.cos β := by linarith
      _ = r ^ (p / 2 - 1) * M / Real.sin t *
            ((r + Real.cos t) * Real.sin β + Real.sin t * Real.cos β) := by field_simp [hsin_t]
  have hQ_pow : Q ^ (p / 2) / C = Q * r ^ (p / 2 - 1) * M * Real.sin β / (2 * Real.sin t) := by
    rw [rpow_eq_self_mul_rpow_sub_one hQ_pos.ne' (p / 2), mul_div_assoc, heq1]; ring
  set v : ℝ := r ^ (-s)
  have hrs_v : r ^ s * v = 1 := by
    dsimp [v]; rw [← Real.rpow_add hr_pos, add_neg_cancel, Real.rpow_zero]
  have hr2s : r ^ (2 - s) = r ^ 2 * v := by
    dsimp [v]; rw [← Real.rpow_two, ← Real.rpow_add hr_pos]; ring_nf
  have hr1s : r ^ (1 - s) = r * v := by
    dsimp [v]; rw [show 1 - s = -s + 1 by ring, Real.rpow_add_one hr_pos.ne' (-s), mul_comm]
  have h1rs_pow : ((1 + r ^ s) / 2) ^ (p / s) =
      r * (1 + v) * r ^ (p / 2 - 1) * M / (2 * Real.sin t) *
        ((r + Real.cos t) * Real.sin β + Real.sin t * Real.cos β) := by
    have hrs1_inv : r ^ (s - 1) * (r * v) = 1 := by
      rw [← mul_assoc, mul_comm (r ^ (s - 1)) r, ← rpow_eq_self_mul_rpow_sub_one hr_pos.ne' s,
        hrs_v]
    have h1v : (1 + r ^ s) * (r * v) = r * (1 + v) := by linear_combination r * hrs_v
    calc ((1 + r ^ s) / 2) ^ (p / s)
        = ((1 + r ^ s) / 2) * ((((1 + r ^ s) / 2) ^ (p / s - 1) * r ^ (s - 1)) * (r * v)) := by
          rw [rpow_eq_self_mul_rpow_sub_one h1rs_pos.ne' (p / s),
            mul_assoc (((1 + r ^ s) / 2) ^ (p / s - 1)), hrs1_inv, mul_one]
      _ = ((1 + r ^ s) * (r * v)) / 2 * (r ^ (p / 2 - 1) * M / Real.sin t *
            ((r + Real.cos t) * Real.sin β + Real.sin t * Real.cos β)) := by rw [heq2]; ring
      _ = r * (1 + v) * r ^ (p / 2 - 1) * M / (2 * Real.sin t) *
            ((r + Real.cos t) * Real.sin β + Real.sin t * Real.cos β) := by rw [h1v]; ring
  change Q ^ (p / 2) / C - ((1 + r ^ s) / 2) ^ (p / s) + r ^ (p / 2) * M * Real.cos β = _
  rw [hQ_pow, h1rs_pow, hr_pow_split, hr2s, hr1s, Real.sin_add]
  dsimp [Q]; field_simp [hsin_t]; ring

/-! ### 2. Small-Exponent Polar Functional `rieszPolarSmall` (`1 < p ≤ 2`) -/

/-- Polar-coordinate functional $\Phi_{\mathrm{small}}(p, s, r, t)$ corresponding to the
small-exponent reverse Riesz minorant inequality at $z = 1$, $w = r e^{it}$. -/
noncomputable def rieszPolarSmall (p s r t : ℝ) : ℝ :=
  (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) -
    ((1 + r ^ s) / 2) ^ (p / s) +
    r ^ (p / 2) * Real.cot (Real.pi / (2 * p)) * Real.cos (p * (Real.pi - t) / 2)

/-- Explicit unfolding of `rieszPolarSmall`. -/
theorem rieszPolarSmall_def (p s r t : ℝ) :
    rieszPolarSmall p s r t =
      (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
          ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) -
        ((1 + r ^ s) / 2) ^ (p / s) +
        r ^ (p / 2) * Real.cot (Real.pi / (2 * p)) * Real.cos (p * (Real.pi - t) / 2) :=
  by rfl

/-- For `1 < p` and `0 < s`, `rieszPolarSmall p s` is jointly continuous on `[0, 1] × [0, π]`. -/
theorem continuousOn_rieszPolarSmall {p s : ℝ} (hp : 1 < p) (hs : 0 < s) :
    ContinuousOn (fun rt : ℝ × ℝ ↦ rieszPolarSmall p s rt.1 rt.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hp2 : 0 ≤ p / 2 := div_nonneg hp0 zero_le_two
  have hps : 0 ≤ p / s := div_nonneg hp0 hs.le
  have hq : Continuous fun rt : ℝ × ℝ ↦ 1 + rt.1 ^ 2 + 2 * rt.1 * Real.cos rt.2 := by fun_prop
  have ht1 : Continuous fun rt : ℝ × ℝ ↦
      (1 + rt.1 ^ 2 + 2 * rt.1 * Real.cos rt.2) ^ (p / 2) /
        ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) :=
    ((Real.continuous_rpow_const hp2).comp hq).div_const _
  have ht2 : Continuous fun rt : ℝ × ℝ ↦ ((1 + rt.1 ^ s) / 2) ^ (p / s) :=
    (Real.continuous_rpow_const hps).comp
      ((continuous_const.add ((Real.continuous_rpow_const hs.le).comp continuous_fst)).div_const 2)
  have ht3 : Continuous fun rt : ℝ × ℝ ↦
      rt.1 ^ (p / 2) * Real.cot (Real.pi / (2 * p)) * Real.cos (p * (Real.pi - rt.2) / 2) :=
    (((Real.continuous_rpow_const hp2).comp continuous_fst).mul continuous_const).mul (by fun_prop)
  exact ((ht1.sub ht2).add ht3).continuousOn

private lemma continuousOn_rieszPolarSmall_slice {p s r a b : ℝ} (hp : 1 < p) (hs : 0 < s)
    (hr : r ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    ContinuousOn (rieszPolarSmall p s r) (Icc a b) :=
  ContinuousOn.comp (g := fun rt : ℝ × ℝ ↦ rieszPolarSmall p s rt.1 rt.2)
    (f := fun τ : ℝ ↦ (r, τ)) (continuousOn_rieszPolarSmall hp hs)
    (continuous_const.prodMk continuous_id').continuousOn
    fun _ hτ ↦ ⟨hr, ha.trans hτ.1, hτ.2.trans hb⟩

/-- Power-mean monotonicity in `s`: for `1 < p`, `p ≤ s`, and `0 ≤ r`, `rieszPolarSmall p s r t`
is bounded above by its value at `s = p`. -/
theorem rieszPolarSmall_le_self_exp {p s r : ℝ} (hp : 1 < p) (hps : p ≤ s) (hr : 0 ≤ r)
    (t : ℝ) :
    rieszPolarSmall p s r t ≤ rieszPolarSmall p p r t := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hmean := rpow_mean_one_add_rpow_le hp_pos hp_pos hps hr
  dsimp only [rieszPolarSmall]
  linarith

/-- Exact algebraic vanishing of `rieszPolarSmall` at the Hilbert-space exponent `p = s = 2`. -/
theorem rieszPolarSmall_two {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    rieszPolarSmall 2 2 r t = 0 := by
  dsimp only [rieszPolarSmall]
  have hangle : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
  have hsin : Real.sin (Real.pi / 4) ^ (2 : ℝ) = 1 / 2 := by
    rw [Real.rpow_two, Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hcot : Real.cot (Real.pi / 4) = 1 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity)]
  have hr1 : r ^ ((2 : ℝ) / 2) = r := by
    rw [show (2 : ℝ) / 2 = 2 * (1 / 2) by norm_num, Real.rpow_mul hr, Real.rpow_two,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
  rw [hangle, hr1, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one,
    Real.rpow_two r, Real.rpow_two 2, hsin, hcot,
    show 2 * (Real.pi - t) / 2 = Real.pi - t by ring, Real.cos_pi_sub]
  ring

private lemma sin_pi_div_two_mul_pos {p : ℝ} (hp : 1 ≤ p) :
    0 < Real.sin (Real.pi / (2 * p)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc Real.pi / (2 * p) ≤ Real.pi / (2 * 1) := by gcongr
    _ < Real.pi := by linarith [Real.pi_pos]

private lemma cot_pi_div_two_mul_pos {p : ℝ} (hp : 1 < p) :
    0 < Real.cot (Real.pi / (2 * p)) := by
  have hang_pos : 0 < Real.pi / (2 * p) := div_pos Real.pi_pos (by linarith)
  have hang_lt : Real.pi / (2 * p) < Real.pi / 2 := by
    calc Real.pi / (2 * p) < Real.pi / (2 * 1) := by gcongr
      _ = Real.pi / 2 := by ring
  rw [Real.cot_eq_cos_div_sin]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hang_lt⟩)
    (sin_pi_div_two_mul_pos hp.le)

private lemma mul_cos_sq_pi_div_two_mul_le_one {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    p * Real.cos (Real.pi / (2 * p)) ^ 2 ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let h : ℝ → ℝ := fun x ↦ Real.cos (Real.pi / 2 * x) ^ 2 - x
  let h' : ℝ → ℝ :=
    fun x ↦ -(Real.pi * Real.sin (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x)) - 1
  have hd : ∀ x : ℝ, HasDerivAt h (h' x) x := by
    intro x
    have hcos := hasDerivAt_cos_const_mul (Real.pi / 2) x
    exact ((hcos.pow 2).sub (hasDerivAt_id' x)).congr_deriv (by dsimp [h']; ring)
  have hanti : AntitoneOn h (Icc (1 / 2 : ℝ) 1) := by
    refine antitoneOn_Icc_of_hasDerivAt
      (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hd x) fun x hx ↦ ?_
    have hsin : 0 ≤ Real.sin (Real.pi / 2 * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, hx.1])
        (by nlinarith [Real.pi_pos, hx.2])
    have hcos : 0 ≤ Real.cos (Real.pi / 2 * x) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hx.1],
        by nlinarith [Real.pi_pos, hx.2]⟩
    have hprod : 0 ≤ Real.pi * Real.sin (Real.pi / 2 * x) * Real.cos (Real.pi / 2 * x) :=
      mul_nonneg (mul_nonneg Real.pi_pos.le hsin) hcos
    dsimp [h']; linarith
  have hx_mem : 1 / p ∈ Icc (1 / 2 : ℝ) 1 :=
    ⟨one_div_le_one_div_of_le hp_pos hp2, (div_le_one hp_pos).2 hp1.le⟩
  have h12 : h (1 / 2) = 0 := by
    dsimp [h]
    rw [show Real.pi / 2 * (1 / 2 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four,
      div_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hval : h (1 / p) ≤ 0 := h12 ▸ hanti (left_mem_Icc.mpr (by norm_num)) hx_mem hx_mem.1
  dsimp [h] at hval
  rw [show Real.pi / 2 * (1 / p) = Real.pi / (2 * p) by ring] at hval
  exact (le_div_iff₀' hp_pos).mp (by linarith)

private lemma smallAngQuotient_ge_at_pi_div_two_mul {p u : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hu : u ∈ Ioo (Real.pi / (2 * p)) (Real.pi / 2)) :
    1 / (Real.cot (Real.pi / (2 * p)) * Real.sin (Real.pi / (2 * p)) ^ p) ≤
      Real.sin (p * u) / (Real.cos u * Real.sin u ^ (p - 1)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set u₀ : ℝ := Real.pi / (2 * p)
  have hu₀_pos : 0 < u₀ := by positivity
  let g : ℝ → ℝ := fun x ↦ Real.sin (p * x) - p * Real.cos x * Real.sin ((p - 1) * x)
  let g' : ℝ → ℝ := fun x ↦ p * (2 - p) * Real.cos x * Real.cos ((p - 1) * x)
  have hgd : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    refine ((hasDerivAt_sin_const_mul p x).sub
      (((Real.hasDerivAt_cos x).const_mul p).mul (hasDerivAt_sin_const_mul (p - 1) x))).congr_deriv
      ?_
    rw [show p * x = (p - 1) * x + x by ring, Real.cos_add]; dsimp [g']; ring
  have hg_mono : MonotoneOn g (Icc u₀ u) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun x _ ↦ (hgd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hgd x) fun x hx ↦ ?_
    have hx0 : 0 < x := hu₀_pos.trans hx.1
    have hx_lt : x < Real.pi / 2 := hx.2.trans hu.2
    have hcos1 : 0 ≤ Real.cos x := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt⟩).le
    have hcos2 : 0 ≤ Real.cos ((p - 1) * x) :=
      (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hp1, hx0],
        by nlinarith [hp1, hp2, hx0, hx_lt]⟩).le
    exact mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le (sub_nonneg.mpr hp2)) hcos1) hcos2
  have hgu₀ : 0 ≤ g u₀ := by
    dsimp [g]
    have hpu₀ : p * u₀ = Real.pi / 2 := by dsimp [u₀]; field_simp [hp_pos.ne']
    have hp1u₀ : (p - 1) * u₀ = Real.pi / 2 - u₀ := by dsimp [u₀]; field_simp [hp_pos.ne']
    rw [hpu₀, Real.sin_pi_div_two, hp1u₀, Real.sin_pi_div_two_sub]
    linarith [mul_cos_sq_pi_div_two_mul_le_one hp1 hp2]
  let f : ℝ → ℝ := fun x ↦ Real.sin (p * x) / (Real.cos x * Real.sin x ^ (p - 1))
  let f' : ℝ → ℝ := fun x ↦
    Real.sin x ^ (p - 2) * g x / (Real.cos x * Real.sin x ^ (p - 1)) ^ 2
  have hfd : ∀ x ∈ Icc u₀ u, HasDerivAt f (f' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hu₀_pos.trans_le hx.1
    have hx_lt : x < Real.pi / 2 := hx.2.trans_lt hu.2
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩
    have hd_den := (Real.hasDerivAt_cos x).mul
      ((Real.hasDerivAt_sin x).rpow_const (p := p - 1) (Or.inl hsin_pos.ne'))
    have hden_ne : Real.cos x * Real.sin x ^ (p - 1) ≠ 0 :=
      mul_ne_zero hcos_pos.ne' (Real.rpow_pos_of_pos hsin_pos _).ne'
    refine ((hasDerivAt_sin_const_mul p x).div hd_den hden_ne).congr_deriv ?_
    dsimp [f', g]
    have hpow1 : Real.sin x ^ (p - 1) = Real.sin x ^ (p - 2) * Real.sin x := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hsin_pos.ne' (p - 2)]
    rw [show p - 1 - 1 = p - 2 by ring, hpow1,
      show (p - 1) * x = p * x - x by ring, Real.sin_sub]
    congr 1; ring_nf; rw [Real.sin_sq x]; ring
  have hf_mono : MonotoneOn f (Icc u₀ u) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun x hx ↦ (hfd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hfd x ⟨hx.1.le, hx.2.le⟩) fun x hx ↦ ?_
    have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi (hu₀_pos.trans hx.1) (by linarith [hx.2, hu.2, Real.pi_pos])
    have hgx : 0 ≤ g x := hgu₀.trans (hg_mono (left_mem_Icc.mpr hu.1.le) ⟨hx.1.le, hx.2.le⟩ hx.1.le)
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg hsin_pos.le _) hgx) (sq_nonneg _)
  have hfu₀ : f u₀ = 1 / (Real.cot u₀ * Real.sin u₀ ^ p) := by
    dsimp [f]
    have hpu₀ : p * u₀ = Real.pi / 2 := by dsimp [u₀]; field_simp [hp_pos.ne']
    have hsin_pos : 0 < Real.sin u₀ := sin_pi_div_two_mul_pos hp1.le
    rw [hpu₀, Real.sin_pi_div_two, Real.cot_eq_cos_div_sin,
      rpow_eq_self_mul_rpow_sub_one hsin_pos.ne' p]
    field_simp [hsin_pos.ne']
  exact hfu₀ ▸ hf_mono (left_mem_Icc.mpr hu.1.le) (right_mem_Icc.mpr hu.1.le) hu.1.le

/-- Angular monotonicity on `[0, π - π / p]`: for `1 < p ≤ 2`, `0 < s`, `r ∈ [0, 1]`, and
`t ∈ [0, π - π / p]`, `rieszPolarSmall p s r t ≤ rieszPolarSmall p s r (π - π / p)`. -/
theorem rieszPolarSmall_le_at_pi_sub_pi_div {p s r t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hs : 0 < s) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi - Real.pi / p)) :
    rieszPolarSmall p s r t ≤ rieszPolarSmall p s r (Real.pi - Real.pi / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set b : ℝ := Real.pi - Real.pi / p
  have hb_lt_pi : b < Real.pi := sub_lt_self Real.pi (div_pos Real.pi_pos hp_pos)
  have hb_nonneg : 0 ≤ b := sub_nonneg.mpr ((div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos]))
  have hcont_slice := continuousOn_rieszPolarSmall_slice hp1 hs hr le_rfl hb_lt_pi.le
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · have hzero : ∀ τ : ℝ, rieszPolarSmall p s 0 τ =
        1 / ((2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p) -
          ((1 + (0 : ℝ) ^ s) / 2) ^ (p / s) := fun τ ↦ by
      simp [rieszPolarSmall, Real.zero_rpow (half_pos hp_pos).ne']
    rw [hzero t, hzero b]
  · set C : ℝ := (2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p
    have hsin0 : 0 < Real.sin (Real.pi / (2 * p)) := sin_pi_div_two_mul_pos hp1.le
    have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos p) (Real.rpow_pos_of_pos hsin0 p)
    set K : ℝ := Real.cot (Real.pi / (2 * p))
    have hK_pos : 0 < K := cot_pi_div_two_mul_pos hp1
    let d : ℝ → ℝ := fun τ ↦
      (-2 * r * Real.sin τ) * (p / 2) * (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1) / C +
        r ^ (p / 2) * K * (p / 2 * Real.sin (p * Real.pi / 2 - p / 2 * τ))
    have htmpl : rieszPolarSmall p s r = polarTemplate p s C K (p * Real.pi / 2) r := by
      ext θ; dsimp [rieszPolarSmall, polarTemplate, C, K]; congr 3; ring
    have hmono : MonotoneOn (rieszPolarSmall p s r) (Icc 0 b) := by
      refine monotoneOn_Icc_of_hasDerivAt (f' := d) hcont_slice (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      · have hτ_lt_pi : τ < Real.pi := hτ.2.trans hb_lt_pi
        have hcos_gt : -1 < Real.cos τ := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨hτ.1.le, hτ_lt_pi.le⟩ ⟨Real.pi_nonneg, le_rfl⟩ hτ_lt_pi
        rw [htmpl]
        exact hasDerivAt_polarTemplate_angle p s C K (p * Real.pi / 2)
          (polarQuad_pos_of_cos_gt_neg_one hr_pos hcos_gt)
      · set u : ℝ := (Real.pi - τ) / 2
        have hu_mem : u ∈ Ioo (Real.pi / (2 * p)) (Real.pi / 2) := by
          refine ⟨?_, ?_⟩ <;> dsimp [u, b] at *
          · rw [show Real.pi / (2 * p) = (Real.pi / p) / 2 by ring]; linarith [hτ.2]
          · linarith [hτ.1]
        have hu_pos : 0 < u := (div_pos Real.pi_pos (by positivity)).trans hu_mem.1
        have hsin_u : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [hu_mem.2, Real.pi_pos])
        have hcos_u : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_pos, Real.pi_pos], hu_mem.2⟩
        have hsin_τ : Real.sin τ = 2 * Real.sin u * Real.cos u := by
          rw [show τ = Real.pi - 2 * u by dsimp [u]; ring, Real.sin_pi_sub, Real.sin_two_mul]
        have h2cos_τ : 2 + 2 * Real.cos τ = (2 * Real.sin u) ^ 2 := by
          rw [show τ = Real.pi - 2 * u by dsimp [u]; ring, Real.cos_pi_sub,
            Real.cos_two_mul, Real.cos_sq']; ring
        have h2cos_pos : 0 < 2 + 2 * Real.cos τ := by rw [h2cos_τ]; positivity
        have hQ_div_ge := two_add_two_cos_le_polarQuad_div hr_pos τ
        have hQ_pos : 0 < 1 + r ^ 2 + 2 * r * Real.cos τ :=
          (div_pos_iff_of_pos_right hr_pos).mp (lt_of_lt_of_le h2cos_pos hQ_div_ge)
        have hrpow_le :
            ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) ≤
              (2 + 2 * Real.cos τ) ^ (p / 2 - 1) := by
          rw [show p / 2 - 1 = -(1 - p / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg h2cos_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos h2cos_pos _)
            (Real.rpow_le_rpow h2cos_pos.le hQ_div_ge (by linarith))
        have hr_split := mul_polarQuad_rpow_eq p hr_pos hQ_pos
        have hquot := smallAngQuotient_ge_at_pi_div_two_mul hp1 hp2 hu_mem
        have hsin_τ_pos : 0 < Real.sin τ := by rw [hsin_τ]; positivity
        have hterm_eq :
            2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C =
              Real.cos u * Real.sin u ^ (p - 1) / Real.sin (Real.pi / (2 * p)) ^ p := by
          rw [hsin_τ, h2cos_τ]; exact two_mul_trig_rpow_div hsin_u
        have hmain_ge :
            2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C ≤ K * Real.sin (p * u) := by
          rw [hterm_eq]
          have hden_pos : 0 < Real.cos u * Real.sin u ^ (p - 1) :=
            mul_pos hcos_u (Real.rpow_pos_of_pos hsin_u _)
          have hsin0_pow : 0 < Real.sin (Real.pi / (2 * p)) ^ p := Real.rpow_pos_of_pos hsin0 p
          rw [div_le_iff₀ hsin0_pow]
          have hq' := (div_le_div_iff₀ (mul_pos hK_pos hsin0_pow) hden_pos).mp hquot
          nlinarith
        have hstep1 :
            2 * Real.sin τ * ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) / C ≤
              2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C := by gcongr
        have hd_eq : d τ = (p / 2) * r ^ (p / 2) *
            (K * Real.sin (p * u) -
              2 * Real.sin τ * ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) / C) := by
          dsimp [d]
          rw [show p * Real.pi / 2 - p / 2 * τ = p * u by dsimp [u]; ring,
            show (-2 * r * Real.sin τ) * (p / 2) *
              (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1) = -(p / 2) * (2 * Real.sin τ *
              (r * (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1))) by ring, hr_split]
          ring
        rw [hd_eq]
        exact mul_nonneg (mul_nonneg (half_pos hp_pos).le (Real.rpow_nonneg hr_pos.le _))
          (sub_nonneg.mpr (hstep1.trans hmain_ge))
    exact hmono ht (right_mem_Icc.mpr hb_nonneg) ht.2

/-- At any interior coordinatewise local maximum `(r, t) ∈ (0, 1) × (π - π / p, π)` with
`1 < p < 2` and `p ≤ s ≤ 2`, `rieszPolarSmall p s r t ≤ 0`. -/
theorem rieszPolarSmall_le_zero_of_isLocalMax {p s r t : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hps : p ≤ s) (hs2 : s ≤ 2) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (Real.pi - Real.pi / p) Real.pi)
    (hmax_r : IsLocalMax (fun ρ ↦ rieszPolarSmall p s ρ t) r)
    (hmax_t : IsLocalMax (rieszPolarSmall p s r) t) :
    rieszPolarSmall p s r t ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hs_pos : 0 < s := hp_pos.trans_le hps
  set C : ℝ := (2 : ℝ) ^ p * Real.sin (Real.pi / (2 * p)) ^ p
  set K : ℝ := Real.cot (Real.pi / (2 * p))
  have hK_pos : 0 < K := cot_pi_div_two_mul_pos hp1
  have htmpl : ∀ ρ θ : ℝ, rieszPolarSmall p s ρ θ =
      polarTemplate p s C K (p * Real.pi / 2) ρ θ := fun ρ θ ↦ by
    dsimp [rieszPolarSmall, polarTemplate, C, K]; congr 3; ring
  have hmax_r' : IsLocalMax (fun ρ ↦ polarTemplate p s C K (p * Real.pi / 2) ρ t) r := by
    simpa only [← htmpl] using hmax_r
  have hmax_t' : IsLocalMax (polarTemplate p s C K (p * Real.pi / 2) r) t := by
    have hfn : rieszPolarSmall p s r = polarTemplate p s C K (p * Real.pi / 2) r := funext (htmpl r)
    rwa [← hfn]
  have ht_pos : 0 < t := by
    have hdiv_lt : Real.pi / p < Real.pi := (div_lt_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
    linarith [ht.1]
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht_pos ht.2
  have hstat := polarTemplate_eq_at_stationary hp_pos hs_pos hr hsin_t.ne' hmax_r' hmax_t'
  set α : ℝ := p * Real.pi / 2 - p / 2 * t
  have hα_eq : α = p * (Real.pi - t) / 2 := by dsimp [α]; ring
  have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos (mul_pos hp_pos (sub_pos.mpr ht.2)) two_pos
  have hα_lt : α < Real.pi / 2 := by
    have hsub : Real.pi - t < Real.pi / p := by linarith [ht.1]
    rw [hα_eq]
    calc p * (Real.pi - t) / 2 < p * (Real.pi / p) / 2 := by gcongr
      _ = Real.pi / 2 := by field_simp [hp_pos.ne']
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hsin_conc : (2 / p - 1) * Real.sin α ≤ Real.sin (t + α) := by
    have hpi_sub : Real.sin (t + α) = Real.sin ((2 / p - 1) * α) := by
      rw [← Real.sin_pi_sub]; congr 1; rw [hα_eq]; field_simp [hp_pos.ne']; ring
    rw [hpi_sub]
    refine mul_sin_le_sin_mul ⟨?_, ?_⟩ ⟨hα_pos.le, hα_lt.le.trans (by linarith [Real.pi_pos])⟩
    · linarith [(one_lt_div hp_pos).2 hp2]
    · linarith [(div_lt_iff₀ hp_pos).2 (by linarith : (2 : ℝ) < 2 * p)]
  have hsum_nonneg :
      0 ≤ (1 - r ^ (2 - s)) / (r - r ^ (1 - s)) * Real.sin α + Real.sin (t + α) := by
    have h1 := mul_le_mul_of_nonneg_right
      (one_sub_two_div_le_radialRatio (by linarith) hs2 hr) hsin_α.le
    have h2 : 0 ≤ ((1 - 2 / s) + (2 / p - 1)) * Real.sin α := by
      rw [show (1 - 2 / s) + (2 / p - 1) = 2 * (1 / p - 1 / s) by ring]
      exact mul_nonneg (by linarith [one_div_le_one_div_of_le hp_pos hps]) hsin_α.le
    linarith
  have hden_neg : r - r ^ (1 - s) < 0 := radialDenom_neg hs_pos hr
  have hnum_nonpos :
      (1 - r ^ (2 - s)) * Real.sin α + (r - r ^ (1 - s)) * Real.sin (t + α) ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hden_neg.le hsum_nonneg
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden_neg.ne] at hmul
  rw [htmpl r t, hstat]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity [Real.rpow_pos_of_pos hr.1 (p / 2 - 1)])
    hnum_nonpos

private lemma cot_pi_div_two_mul_le_one {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    Real.cot (Real.pi / (2 * p)) ≤ 1 := by
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * p)) := sin_pi_div_two_mul_pos hp1.le
  rw [Real.cot_eq_cos_div_sin, div_le_one hsin_pos]
  have hge : Real.pi / 4 ≤ Real.pi / (2 * p) := by
    rw [show (Real.pi / 4 : ℝ) = Real.pi / (2 * 2) by ring]; gcongr
  have hlt : Real.pi / (2 * p) < Real.pi / 2 := by
    calc Real.pi / (2 * p) < Real.pi / (2 * 1) := by gcongr
      _ = Real.pi / 2 := by ring
  calc Real.cos (Real.pi / (2 * p))
      ≤ Real.cos (Real.pi / 4) :=
        Real.antitoneOn_cos ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩ hge
    _ = Real.sin (Real.pi / 4) := by rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
    _ ≤ Real.sin (Real.pi / (2 * p)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hlt.le hge

private lemma smallUnitEdge_ge_at_pi_div_two_mul {p u : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hu : u ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    1 / Real.sin (Real.pi / (2 * p)) ^ p ≤
      (1 - Real.cot (Real.pi / (2 * p)) * Real.cos (p * u)) / Real.sin u ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set u₀ : ℝ := Real.pi / (2 * p)
  have hu₀_pos : 0 < u₀ := by positivity
  have hu₀_lt : u₀ < Real.pi / 2 := by
    dsimp [u₀]
    calc Real.pi / (2 * p) < Real.pi / (2 * 1) := by gcongr
      _ = Real.pi / 2 := by ring
  set K : ℝ := Real.cot u₀
  have hK_pos : 0 < K := cot_pi_div_two_mul_pos hp1
  have hK_le : K ≤ 1 := cot_pi_div_two_mul_le_one hp1 hp2
  let h : ℝ → ℝ := fun x ↦ K * Real.cos ((p - 1) * x) - Real.cos x
  let h' : ℝ → ℝ := fun x ↦ Real.sin x - (p - 1) * K * Real.sin ((p - 1) * x)
  have hhd : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦
    (((hasDerivAt_cos_const_mul (p - 1) x).const_mul K).sub (Real.hasDerivAt_cos x)).congr_deriv
      (by dsimp [h']; ring)
  have hh_mono : MonotoneOn h (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_Icc_of_hasDerivAt (fun x _ ↦ (hhd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hhd x) fun x hx ↦ ?_
    have hp1x_nn : 0 ≤ (p - 1) * x := mul_nonneg (sub_nonneg.mpr hp1.le) hx.1.le
    have hp1_le : (p - 1) * x ≤ x := by nlinarith [hp2, hx.1]
    have hsin_nn : 0 ≤ Real.sin ((p - 1) * x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hp1x_nn (by linarith [hp1_le, hx.2, Real.pi_pos])
    have hsin_le : Real.sin ((p - 1) * x) ≤ Real.sin x :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hx.2.le hp1_le
    have hcoef_le : (p - 1) * K ≤ 1 :=
      calc (p - 1) * K ≤ 1 * K := mul_le_mul_of_nonneg_right (by linarith) hK_pos.le
        _ ≤ 1 := by linarith
    have hmul_le : (p - 1) * K * Real.sin ((p - 1) * x) ≤ Real.sin x :=
      (mul_le_of_le_one_left hsin_nn hcoef_le).trans hsin_le
    dsimp [h']; linarith
  have hhu₀ : h u₀ = 0 := by
    dsimp [h, K]
    have hp1u₀ : (p - 1) * u₀ = Real.pi / 2 - u₀ := by dsimp [u₀]; field_simp [hp_pos.ne']
    rw [hp1u₀, Real.cos_pi_div_two_sub, Real.cot_eq_cos_div_sin,
      div_mul_cancel₀ _ (sin_pi_div_two_mul_pos hp1.le).ne', sub_self]
  let φ : ℝ → ℝ := fun x ↦ (1 - K * Real.cos (p * x)) / Real.sin x ^ p
  let φ' : ℝ → ℝ := fun x ↦ p * Real.sin x ^ (p - 1) * h x / (Real.sin x ^ p) ^ 2
  have hφd : ∀ x ∈ Ioc (0 : ℝ) (Real.pi / 2), HasDerivAt φ (φ' x) x := fun x hx ↦ by
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2])
    have hd_num := ((hasDerivAt_cos_const_mul p x).const_mul K).const_sub 1
    have hd_den := (Real.hasDerivAt_sin x).rpow_const (p := p) (Or.inl hsin_pos.ne')
    refine (hd_num.div hd_den (Real.rpow_pos_of_pos hsin_pos p).ne').congr_deriv ?_
    dsimp [φ', h]
    have hpow : Real.sin x ^ p = Real.sin x ^ (p - 1) * Real.sin x := by
      rw [rpow_eq_self_mul_rpow_sub_one hsin_pos.ne' p, mul_comm]
    rw [hpow, show (p - 1) * x = p * x - x by ring, Real.cos_sub]; ring
  have hφu₀ : φ u₀ = 1 / Real.sin u₀ ^ p := by
    dsimp [φ]
    rw [show p * u₀ = Real.pi / 2 by dsimp [u₀]; field_simp [hp_pos.ne'],
      Real.cos_pi_div_two, mul_zero, sub_zero]
  rw [← hφu₀]
  rcases le_or_gt u u₀ with hle | hgt
  · have hanti : AntitoneOn φ (Icc u u₀) := by
      refine antitoneOn_Icc_of_hasDerivAt
        (fun x hx ↦ (hφd x ⟨hu.1.trans_le hx.1, hx.2.trans hu₀_lt.le⟩
          ).continuousAt.continuousWithinAt)
        (fun x hx ↦ hφd x ⟨hu.1.trans hx.1, (hx.2.trans hu₀_lt).le⟩) fun x hx ↦ ?_
      have hx_pos : 0 < x := hu.1.trans hx.1
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, hu₀_lt])
      have hhx : h x ≤ 0 := hhu₀ ▸ hh_mono ⟨hx_pos.le, hx.2.le.trans hu₀_lt.le⟩
        ⟨hu₀_pos.le, hu₀_lt.le⟩ hx.2.le
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hp_pos.le (Real.rpow_nonneg hsin_pos.le _)) hhx) (sq_nonneg _)
    exact hanti (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
  · have hmono : MonotoneOn φ (Icc u₀ u) := by
      refine monotoneOn_Icc_of_hasDerivAt
        (fun x hx ↦ (hφd x ⟨hu₀_pos.trans_le hx.1, hx.2.trans hu.2⟩
          ).continuousAt.continuousWithinAt)
        (fun x hx ↦ hφd x ⟨hu₀_pos.trans hx.1, (hx.2.trans_le hu.2).le⟩) fun x hx ↦ ?_
      have hx_pos : 0 < x := hu₀_pos.trans hx.1
      have hsin_pos : 0 < Real.sin x :=
        Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, hu.2])
      have hhx : 0 ≤ h x := hhu₀ ▸ hh_mono ⟨hu₀_pos.le, hu₀_lt.le⟩
        ⟨hx_pos.le, hx.2.le.trans hu.2⟩ hx.1.le
      exact div_nonneg (mul_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hsin_pos.le _)) hhx)
        (sq_nonneg _)
    exact hmono (left_mem_Icc.mpr hgt.le) (right_mem_Icc.mpr hgt.le) hgt.le

/-- Along the unit-circle edge `r = 1`, for `1 < p ≤ 2`, `0 < s`, and `t ∈ [0, π]`,
`rieszPolarSmall p s 1 t ≤ 0`. -/
theorem rieszPolarSmall_one_le_zero {p s t : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) (hs : 0 < s)
    (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    rieszPolarSmall p s 1 t ≤ 0 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hcont_slice := continuousOn_rieszPolarSmall_slice hp1 hs ⟨zero_le_one, le_rfl⟩ le_rfl le_rfl
  refine nonpos_Icc_of_Ico Real.pi_pos hcont_slice (fun τ hτ ↦ ?_) t ht
  set u : ℝ := (Real.pi - τ) / 2
  have hu : u ∈ Ioc (0 : ℝ) (Real.pi / 2) := ⟨by dsimp [u]; linarith [hτ.2],
    by dsimp [u]; linarith [hτ.1]⟩
  have hsin_u : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hquad : 1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos τ = (2 * Real.sin u) ^ 2 := by
    rw [show τ = Real.pi - 2 * u by dsimp [u]; ring, Real.cos_pi_sub, Real.cos_two_mul,
      Real.cos_sq']; ring
  have hrpow : ((2 * Real.sin u) ^ 2) ^ (p / 2) = (2 : ℝ) ^ p * Real.sin u ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (p / 2) = p by ring, Real.mul_rpow two_pos.le hsin_u.le]
  have hsin0_pow : 0 < Real.sin (Real.pi / (2 * p)) ^ p :=
    Real.rpow_pos_of_pos (sin_pi_div_two_mul_pos hp1.le) p
  have hval : rieszPolarSmall p s 1 τ =
      Real.sin u ^ p / Real.sin (Real.pi / (2 * p)) ^ p -
        (1 - Real.cot (Real.pi / (2 * p)) * Real.cos (p * u)) := by
    dsimp only [rieszPolarSmall]
    rw [hquad, hrpow, mul_div_mul_left _ _ (Real.rpow_pos_of_pos two_pos p).ne',
      Real.one_rpow, show ((1 + 1) / 2 : ℝ) = 1 by norm_num, Real.one_rpow, Real.one_rpow,
      one_mul, show p * (Real.pi - τ) / 2 = p * u by dsimp [u]; ring]; ring
  rw [hval]
  have hmul := (div_le_div_iff₀ hsin0_pow (Real.rpow_pos_of_pos hsin_u p)).mp
    (smallUnitEdge_ge_at_pi_div_two_mul hp1 hp2 hu)
  linarith [(div_le_iff₀ hsin0_pow).2 (by linarith :
    Real.sin u ^ p ≤ (1 - Real.cot (Real.pi / (2 * p)) * Real.cos (p * u)) *
      Real.sin (Real.pi / (2 * p)) ^ p)]

/-! ### 3. Large-Exponent Polar Functional `rieszPolarLarge` (`p ≥ 2` / `p ≥ 4`) -/

/-- Polar-coordinate functional $\Phi_{\mathrm{large}}(p, s, r, t)$ corresponding to the
large-exponent reverse Riesz minorant inequality at $z = 1$, $w = r e^{it}$. -/
noncomputable def rieszPolarLarge (p s r t : ℝ) : ℝ :=
  (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
      ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
    ((1 + r ^ s) / 2) ^ (p / s) +
    r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * kalajAngularProfile p t

/-- Explicit unfolding of `rieszPolarLarge`. -/
theorem rieszPolarLarge_def (p s r t : ℝ) :
    rieszPolarLarge p s r t =
      (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
          ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
        ((1 + r ^ s) / 2) ^ (p / s) +
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * kalajAngularProfile p t :=
  by rfl

private lemma kalajAngularProfile_of_abs_le {p t : ℝ} (ht : |t| ≤ 2 * Real.pi / p) :
    kalajAngularProfile p t = -Real.cos (p * t / 2) := by
  rw [kalajAngularProfile_def, ite_eq_left ht]

private lemma kalajAngularProfile_two_pi_div {p : ℝ} (hp : 0 < p) :
    kalajAngularProfile p (2 * Real.pi / p) = 1 := by
  have hpos : 0 ≤ 2 * Real.pi / p := by positivity
  have harg : p * (2 * Real.pi / p) / 2 = Real.pi := by field_simp [hp.ne']
  rw [kalajAngularProfile_of_abs_le (by rw [abs_of_nonneg hpos]), harg, Real.cos_pi, neg_neg]

private lemma continuousOn_kalajAngularProfile_Icc {p : ℝ} (hp : 2 ≤ p) :
    ContinuousOn (kalajAngularProfile p) (Icc (0 : ℝ) Real.pi) := by
  have hp_pos : 0 < p := by linarith
  let g : ℝ → ℝ := fun t ↦
    if t ≤ 2 * Real.pi / p then -Real.cos (p * t / 2)
    else max |Real.cos (p * t / 2)| |Real.cos (p * (2 * Real.pi - t) / 2)|
  have hg_cont : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      fun t ht ↦ ?_
    have harg : p * t / 2 = Real.pi := by rw [ht]; field_simp [hp_pos.ne']
    rw [harg, Real.cos_pi, neg_neg, abs_neg, abs_one]
    exact (max_eq_left (Real.abs_cos_le_one _)).symm
  refine hg_cont.continuousOn.congr fun t ht ↦ ?_
  rw [kalajAngularProfile_def, abs_of_nonneg ht.1]
  dsimp [g]
  by_cases h1 : t ≤ 2 * Real.pi / p
  · rw [ite_eq_left h1, ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (by linarith [ht.2])]

/-- For `2 ≤ p` and `0 < s`, `rieszPolarLarge p s` is jointly continuous on `[0, 1] × [0, π]`. -/
theorem continuousOn_rieszPolarLarge {p s : ℝ} (hp : 2 ≤ p) (hs : 0 < s) :
    ContinuousOn (fun rt : ℝ × ℝ ↦ rieszPolarLarge p s rt.1 rt.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) := by
  have hp0 : 0 ≤ p := zero_le_two.trans hp
  have hp2 : 0 ≤ p / 2 := div_nonneg hp0 zero_le_two
  have hps : 0 ≤ p / s := div_nonneg hp0 hs.le
  have hq : Continuous fun rt : ℝ × ℝ ↦ 1 + rt.1 ^ 2 + 2 * rt.1 * Real.cos rt.2 := by fun_prop
  have ht1 : ContinuousOn (fun rt : ℝ × ℝ ↦
      (1 + rt.1 ^ 2 + 2 * rt.1 * Real.cos rt.2) ^ (p / 2) /
        ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
    (((Real.continuous_rpow_const hp2).comp hq).div_const _).continuousOn
  have ht2 : ContinuousOn (fun rt : ℝ × ℝ ↦ ((1 + rt.1 ^ s) / 2) ^ (p / s))
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
    ((Real.continuous_rpow_const hps).comp
      ((continuous_const.add ((Real.continuous_rpow_const hs.le).comp continuous_fst)).div_const
        2)).continuousOn
  have ht3 : ContinuousOn (fun rt : ℝ × ℝ ↦
      rt.1 ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * kalajAngularProfile p rt.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) Real.pi) :=
    ((((Real.continuous_rpow_const hp2).comp continuous_fst).mul continuous_const
      ).continuousOn).mul ((continuousOn_kalajAngularProfile_Icc hp).comp
        continuous_snd.continuousOn fun _ hrt ↦ hrt.2)
  exact (ht1.sub ht2).add ht3

private lemma continuousOn_rieszPolarLarge_slice {p s r a b : ℝ} (hp : 2 ≤ p) (hs : 0 < s)
    (hr : r ∈ Icc (0 : ℝ) 1) (ha : 0 ≤ a) (hb : b ≤ Real.pi) :
    ContinuousOn (rieszPolarLarge p s r) (Icc a b) :=
  ContinuousOn.comp (g := fun rt : ℝ × ℝ ↦ rieszPolarLarge p s rt.1 rt.2)
    (f := fun τ : ℝ ↦ (r, τ)) (continuousOn_rieszPolarLarge hp hs)
    (continuous_const.prodMk continuous_id').continuousOn
    fun _ hτ ↦ ⟨hr, ha.trans hτ.1, hτ.2.trans hb⟩

/-- Power-mean monotonicity in `s`: for `2 < p`, `p / (p - 1) ≤ s`, and `0 ≤ r`,
`rieszPolarLarge p s r t` is bounded above by its value at the dual exponent `s = p / (p - 1)`. -/
theorem rieszPolarLarge_le_dual_exp {p s r : ℝ} (hp : 2 < p) (hps : p / (p - 1) ≤ s)
    (hr : 0 ≤ r) (t : ℝ) :
    rieszPolarLarge p s r t ≤ rieszPolarLarge p (p / (p - 1)) r t := by
  have hp_pos : 0 < p := by linarith
  have hq_pos : 0 < p / (p - 1) := div_pos hp_pos (by linarith)
  have hmean := rpow_mean_one_add_rpow_le hp_pos hq_pos hps hr
  dsimp only [rieszPolarLarge]
  linarith

private lemma cos_pi_div_two_mul_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < Real.cos (Real.pi / (2 * p)) := by
  have hang_pos : 0 < Real.pi / (2 * p) := div_pos Real.pi_pos (by linarith)
  have hang_lt : Real.pi / (2 * p) < Real.pi / 2 := by
    calc Real.pi / (2 * p) ≤ Real.pi / (2 * 2) := by gcongr
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hang_lt⟩

private lemma tan_pi_div_two_mul_pos {p : ℝ} (hp : 2 ≤ p) :
    0 < Real.tan (Real.pi / (2 * p)) := by
  rw [Real.tan_eq_sin_div_cos]
  exact div_pos (sin_pi_div_two_mul_pos (by linarith)) (cos_pi_div_two_mul_pos hp)

/-- Outer-angle reduction on `[2π / p, π]`: for `2 ≤ p`, `r ∈ [0, 1]`, and `t ∈ [2π / p, π]`,
`rieszPolarLarge p s r t ≤ rieszPolarLarge p s r (2 * π / p)`. -/
theorem rieszPolarLarge_le_at_two_pi_div {p s r t : ℝ} (hp : 2 ≤ p)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (2 * Real.pi / p) Real.pi) :
    rieszPolarLarge p s r t ≤ rieszPolarLarge p s r (2 * Real.pi / p) := by
  have hp_pos : 0 < p := by linarith
  have ht0_nonneg : 0 ≤ 2 * Real.pi / p := by positivity
  have ht0_le_pi : 2 * Real.pi / p ≤ Real.pi :=
    (div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  have hcos_le : Real.cos t ≤ Real.cos (2 * Real.pi / p) :=
    Real.antitoneOn_cos ⟨ht0_nonneg, ht0_le_pi⟩ ⟨ht0_nonneg.trans ht.1, ht.2⟩ ht.1
  have hquad_le : 1 + r ^ 2 + 2 * r * Real.cos t ≤
      1 + r ^ 2 + 2 * r * Real.cos (2 * Real.pi / p) := by
    nlinarith [hr.1]
  have hden_pos : 0 < (2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p :=
    mul_pos (Real.rpow_pos_of_pos two_pos p)
      (Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp) p)
  have ht1 :
      (1 + r ^ 2 + 2 * r * Real.cos t) ^ (p / 2) /
          ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) ≤
        (1 + r ^ 2 + 2 * r * Real.cos (2 * Real.pi / p)) ^ (p / 2) /
          ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) :=
    div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (polarQuad_nonneg hr.1 t) hquad_le (half_pos hp_pos).le) hden_pos.le
  have ht3 :
      r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * kalajAngularProfile p t ≤
        r ^ (p / 2) * Real.tan (Real.pi / (2 * p)) * kalajAngularProfile p (2 * Real.pi / p) := by
    rw [kalajAngularProfile_two_pi_div hp_pos]
    exact mul_le_mul_of_nonneg_left (kalajAngularProfile_le_one p t)
      (mul_nonneg (Real.rpow_nonneg hr.1 _) (tan_pi_div_two_mul_pos hp).le)
  dsimp only [rieszPolarLarge]
  linarith

private lemma largeAngQuotient_le_at_pi_div_two_mul {p u : ℝ} (hp : 4 ≤ p)
    (hu : u ∈ Icc (Real.pi / (2 * p)) (Real.pi / p)) :
    Real.sin (p * u) / (Real.sin u * Real.cos u ^ (p - 1)) ≤
      1 / (Real.tan (Real.pi / (2 * p)) * Real.cos (Real.pi / (2 * p)) ^ p) := by
  have hp_pos : 0 < p := by linarith
  set u₀ : ℝ := Real.pi / (2 * p)
  have hu₀_pos : 0 < u₀ := by positivity
  have hb_lt : Real.pi / p < Real.pi / 2 := by
    calc Real.pi / p ≤ Real.pi / 4 := by gcongr
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  let h : ℝ → ℝ := fun x ↦ p * Real.sin x * Real.cos ((p - 1) * x) - Real.sin (p * x)
  let h' : ℝ → ℝ := fun x ↦ -p * (p - 2) * Real.sin x * Real.sin ((p - 1) * x)
  have hhd : ∀ x : ℝ, HasDerivAt h (h' x) x := fun x ↦ by
    refine ((((Real.hasDerivAt_sin x).const_mul p).mul
      (hasDerivAt_cos_const_mul (p - 1) x)).sub (hasDerivAt_sin_const_mul p x)).congr_deriv ?_
    rw [show p * x = (p - 1) * x + x by ring, Real.cos_add]; dsimp [h']; ring
  have hh_anti : AntitoneOn h (Icc u₀ (Real.pi / p)) := by
    refine antitoneOn_Icc_of_hasDerivAt (fun x _ ↦ (hhd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hhd x) fun x hx ↦ ?_
    have hx_pos : 0 < x := hu₀_pos.trans hx.1
    have hsin1 : 0 ≤ Real.sin x :=
      (Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith [hx.2, hb_lt])).le
    have hp1x_lt : (p - 1) * x < Real.pi := by
      calc (p - 1) * x < (p - 1) * (Real.pi / p) := mul_lt_mul_of_pos_left hx.2 (by linarith)
        _ = Real.pi - Real.pi / p := by field_simp [hp_pos.ne']
        _ < Real.pi := sub_lt_self Real.pi (by positivity)
    have hsin2 : 0 ≤ Real.sin ((p - 1) * x) :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hx_pos) hp1x_lt).le
    have hprod : 0 ≤ p * (p - 2) * Real.sin x * Real.sin ((p - 1) * x) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp_pos.le (by linarith)) hsin1) hsin2
    dsimp [h']; linarith
  have hhu₀ : h u₀ ≤ 0 := by
    dsimp [h]
    have hpu₀ : p * u₀ = Real.pi / 2 := by dsimp [u₀]; field_simp [hp_pos.ne']
    have hp1u₀ : (p - 1) * u₀ = Real.pi / 2 - u₀ := by dsimp [u₀]; field_simp [hp_pos.ne']
    rw [hpu₀, Real.sin_pi_div_two, hp1u₀, Real.cos_pi_div_two_sub]
    have hsin_lt : Real.sin u₀ < u₀ := Real.sin_lt hu₀_pos
    have hsin_nn : 0 ≤ Real.sin u₀ := (sin_pi_div_two_mul_pos (by linarith)).le
    have hmul_le : p * Real.sin u₀ ^ 2 ≤ Real.pi ^ 2 / (4 * p) := by
      calc p * Real.sin u₀ ^ 2 ≤ p * u₀ ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hp_pos.le
        _ = Real.pi ^ 2 / (4 * p) := by dsimp [u₀]; field_simp [hp_pos.ne']; ring
    have hpi_sq : Real.pi ^ 2 < 4 * p := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    linarith [(div_lt_one (by positivity : 0 < 4 * p)).2 hpi_sq]
  let F : ℝ → ℝ := fun x ↦ Real.sin (p * x) / (Real.sin x * Real.cos x ^ (p - 1))
  let F' : ℝ → ℝ := fun x ↦
    Real.cos x ^ (p - 2) * h x / (Real.sin x * Real.cos x ^ (p - 1)) ^ 2
  have hFd : ∀ x ∈ Icc u₀ (Real.pi / p), HasDerivAt F (F' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := hu₀_pos.trans_le hx.1
    have hx_lt : x < Real.pi / 2 := hx.2.trans_lt hb_lt
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos (by linarith)
    have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx_lt⟩
    have hd_den := (Real.hasDerivAt_sin x).mul
      ((Real.hasDerivAt_cos x).rpow_const (p := p - 1) (Or.inl hcos_pos.ne'))
    have hden_ne : Real.sin x * Real.cos x ^ (p - 1) ≠ 0 :=
      mul_ne_zero hsin_pos.ne' (Real.rpow_pos_of_pos hcos_pos _).ne'
    refine ((hasDerivAt_sin_const_mul p x).div hd_den hden_ne).congr_deriv ?_
    dsimp [F', h]
    have hpow1 : Real.cos x ^ (p - 1) = Real.cos x ^ (p - 2) * Real.cos x := by
      rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one hcos_pos.ne' (p - 2)]
    rw [show p - 1 - 1 = p - 2 by ring, hpow1,
      show (p - 1) * x = p * x - x by ring, Real.cos_sub]
    congr 1; ring_nf; rw [Real.cos_sq' x]; ring
  have hle_b : u₀ ≤ Real.pi / p :=
    div_le_div_of_nonneg_left Real.pi_pos.le hp_pos (by linarith)
  have hF_anti : AntitoneOn F (Icc u₀ (Real.pi / p)) := by
    refine antitoneOn_Icc_of_hasDerivAt (fun x hx ↦ (hFd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hFd x ⟨hx.1.le, hx.2.le⟩) fun x hx ↦ ?_
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu₀_pos, hx.1, Real.pi_pos], hx.2.trans hb_lt⟩
    have hhx : h x ≤ 0 := (hh_anti (left_mem_Icc.mpr hle_b) ⟨hx.1.le, hx.2.le⟩ hx.1.le).trans hhu₀
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hcos_pos.le _) hhx) (sq_nonneg _)
  have hFu₀ : F u₀ = 1 / (Real.tan u₀ * Real.cos u₀ ^ p) := by
    dsimp [F]
    have hpu₀ : p * u₀ = Real.pi / 2 := by dsimp [u₀]; field_simp [hp_pos.ne']
    have hcos_pos : 0 < Real.cos u₀ := cos_pi_div_two_mul_pos (by linarith)
    rw [hpu₀, Real.sin_pi_div_two, Real.tan_eq_sin_div_cos,
      rpow_eq_self_mul_rpow_sub_one hcos_pos.ne' p]
    field_simp [hcos_pos.ne']
  exact hFu₀ ▸ hF_anti (left_mem_Icc.mpr hle_b) hu hu.1

/-- Middle-angle antitonicity on `[π / p, 2π / p]`: for `4 ≤ p`, `0 < s`, `r ∈ [0, 1]`, and
`t ∈ [π / p, 2π / p]`, `rieszPolarLarge p s r t ≤ rieszPolarLarge p s r (π / p)`. -/
theorem rieszPolarLarge_le_at_pi_div {p s r t : ℝ} (hp : 4 ≤ p) (hs : 0 < s)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (Real.pi / p) (2 * Real.pi / p)) :
    rieszPolarLarge p s r t ≤ rieszPolarLarge p s r (Real.pi / p) := by
  have hp_pos : 0 < p := by linarith
  have hp2 : 2 ≤ p := by linarith
  have ha_pos : 0 < Real.pi / p := by positivity
  have hb_le_pi : 2 * Real.pi / p ≤ Real.pi :=
    (div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  have hab : Real.pi / p ≤ 2 * Real.pi / p :=
    div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hp_pos.le
  have hcont_slice := continuousOn_rieszPolarLarge_slice hp2 hs hr ha_pos.le hb_le_pi
  rcases hr.1.eq_or_lt with rfl | hr_pos
  · have hzero : ∀ τ : ℝ, rieszPolarLarge p s 0 τ =
        1 / ((2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p) -
          ((1 + (0 : ℝ) ^ s) / 2) ^ (p / s) := fun τ ↦ by
      simp [rieszPolarLarge, Real.zero_rpow (half_pos hp_pos).ne']
    rw [hzero t, hzero (Real.pi / p)]
  · set C : ℝ := (2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p
    have hcos0 : 0 < Real.cos (Real.pi / (2 * p)) := cos_pi_div_two_mul_pos hp2
    have hC_pos : 0 < C := mul_pos (Real.rpow_pos_of_pos two_pos p) (Real.rpow_pos_of_pos hcos0 p)
    set T : ℝ := Real.tan (Real.pi / (2 * p))
    have hT_pos : 0 < T := tan_pi_div_two_mul_pos hp2
    let φ : ℝ → ℝ := polarTemplate p s C T Real.pi r
    have heq_on : EqOn φ (rieszPolarLarge p s r) (Icc (Real.pi / p) (2 * Real.pi / p)) := by
      intro τ hτ
      dsimp [φ, polarTemplate, rieszPolarLarge]
      rw [kalajAngularProfile_of_abs_le (by rw [abs_of_nonneg (ha_pos.le.trans hτ.1)]; exact hτ.2),
        ← Real.cos_pi_sub, show Real.pi - p * τ / 2 = Real.pi - p / 2 * τ by ring]
    let d : ℝ → ℝ := fun τ ↦
      (-2 * r * Real.sin τ) * (p / 2) * (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1) / C +
        r ^ (p / 2) * T * (p / 2 * Real.sin (Real.pi - p / 2 * τ))
    have hanti : AntitoneOn φ (Icc (Real.pi / p) (2 * Real.pi / p)) := by
      refine antitoneOn_Icc_of_hasDerivAt (f' := d) (hcont_slice.congr heq_on)
        (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
      · have hτ_lt_pi : τ < Real.pi := hτ.2.trans_le hb_le_pi
        have hcos_gt : -1 < Real.cos τ := by
          rw [← Real.cos_pi]
          exact Real.strictAntiOn_cos ⟨(ha_pos.trans hτ.1).le, hτ_lt_pi.le⟩
            ⟨Real.pi_nonneg, le_rfl⟩ hτ_lt_pi
        exact hasDerivAt_polarTemplate_angle p s C T Real.pi
          (polarQuad_pos_of_cos_gt_neg_one hr_pos hcos_gt)
      · set u : ℝ := τ / 2
        have hu_mem : u ∈ Icc (Real.pi / (2 * p)) (Real.pi / p) := by
          refine ⟨?_, ?_⟩ <;> dsimp [u]
          · rw [show Real.pi / (2 * p) = (Real.pi / p) / 2 by ring]; linarith [hτ.1]
          · rw [show Real.pi / p = (2 * Real.pi / p) / 2 by ring]; linarith [hτ.2]
        have hu_lt_pi2 : u < Real.pi / 2 := by
          calc u ≤ Real.pi / p := hu_mem.2
            _ ≤ Real.pi / 4 := by gcongr
            _ < Real.pi / 2 := by linarith [Real.pi_pos]
        have hu_pos : 0 < u := half_pos (ha_pos.trans hτ.1)
        have hsin_u : 0 < Real.sin u :=
          Real.sin_pos_of_pos_of_lt_pi hu_pos (by linarith [Real.pi_pos])
        have hcos_u : 0 < Real.cos u :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_pos, Real.pi_pos], hu_lt_pi2⟩
        have hsin_τ : Real.sin τ = 2 * Real.cos u * Real.sin u := by
          rw [show τ = 2 * u by dsimp [u]; ring, Real.sin_two_mul]; ring
        have h2cos_τ : 2 + 2 * Real.cos τ = (2 * Real.cos u) ^ 2 := by
          rw [show τ = 2 * u by dsimp [u]; ring, Real.cos_two_mul]; ring
        have h2cos_pos : 0 < 2 + 2 * Real.cos τ := by rw [h2cos_τ]; positivity
        have hQ_div_ge := two_add_two_cos_le_polarQuad_div hr_pos τ
        have hQ_pos : 0 < 1 + r ^ 2 + 2 * r * Real.cos τ :=
          (div_pos_iff_of_pos_right hr_pos).mp (lt_of_lt_of_le h2cos_pos hQ_div_ge)
        have hrpow_ge :
            (2 + 2 * Real.cos τ) ^ (p / 2 - 1) ≤
              ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) :=
          Real.rpow_le_rpow h2cos_pos.le hQ_div_ge (by linarith)
        have hr_split := mul_polarQuad_rpow_eq p hr_pos hQ_pos
        have hsin_τ_pos : 0 < Real.sin τ := by rw [hsin_τ]; positivity
        have hterm_eq :
            2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C =
              Real.sin u * Real.cos u ^ (p - 1) / Real.cos (Real.pi / (2 * p)) ^ p := by
          rw [hsin_τ, h2cos_τ]; exact two_mul_trig_rpow_div hcos_u
        have hquot := largeAngQuotient_le_at_pi_div_two_mul hp hu_mem
        have hmain_le :
            T * Real.sin (p * u) ≤
              2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C := by
          rw [hterm_eq]
          have hden_pos : 0 < Real.sin u * Real.cos u ^ (p - 1) :=
            mul_pos hsin_u (Real.rpow_pos_of_pos hcos_u _)
          have hcos0_pow : 0 < Real.cos (Real.pi / (2 * p)) ^ p := Real.rpow_pos_of_pos hcos0 p
          rw [le_div_iff₀ hcos0_pow]
          have hq' := (div_le_div_iff₀ hden_pos (mul_pos hT_pos hcos0_pow)).mp hquot
          nlinarith
        have hstep2 :
            2 * Real.sin τ * (2 + 2 * Real.cos τ) ^ (p / 2 - 1) / C ≤
              2 * Real.sin τ * ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) / C := by
          gcongr
        have hd_eq : d τ = (p / 2) * r ^ (p / 2) *
            (T * Real.sin (p * u) -
              2 * Real.sin τ * ((1 + r ^ 2 + 2 * r * Real.cos τ) / r) ^ (p / 2 - 1) / C) := by
          dsimp [d]
          rw [Real.sin_pi_sub, show p / 2 * τ = p * u by dsimp [u]; ring,
            show (-2 * r * Real.sin τ) * (p / 2) *
              (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1) = -(p / 2) * (2 * Real.sin τ *
              (r * (1 + r ^ 2 + 2 * r * Real.cos τ) ^ (p / 2 - 1))) by ring, hr_split]
          ring
        rw [hd_eq]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (half_pos hp_pos).le (Real.rpow_nonneg hr_pos.le _))
          (sub_nonpos.mpr (hmain_le.trans hstep2))
    rw [← heq_on ht, ← heq_on (left_mem_Icc.mpr hab)]
    exact hanti (left_mem_Icc.mpr hab) ht ht.1

/-- At any interior coordinatewise local maximum `(r, t) ∈ (0, 1) × (0, π / p)` with
`4 ≤ p` and `p / (p - 1) ≤ s ≤ 2`, `rieszPolarLarge p s r t ≤ 0`. -/
theorem rieszPolarLarge_le_zero_of_isLocalMax {p s r t : ℝ} (hp : 4 ≤ p)
    (hps : p / (p - 1) ≤ s) (hs2 : s ≤ 2) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (0 : ℝ) (Real.pi / p))
    (hmax_r : IsLocalMax (fun ρ ↦ rieszPolarLarge p s ρ t) r)
    (hmax_t : IsLocalMax (rieszPolarLarge p s r) t) :
    rieszPolarLarge p s r t ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  have hs1 : 1 ≤ s := ((one_le_div (by linarith)).2 (by linarith)).trans hps
  have hs_pos : 0 < s := zero_lt_one.trans_le hs1
  set C : ℝ := (2 : ℝ) ^ p * Real.cos (Real.pi / (2 * p)) ^ p
  set T : ℝ := Real.tan (Real.pi / (2 * p))
  have hT_pos : 0 < T := tan_pi_div_two_mul_pos (by linarith)
  have htmpl_abs : ∀ ρ θ : ℝ, |θ| ≤ 2 * Real.pi / p →
      rieszPolarLarge p s ρ θ = polarTemplate p s C T Real.pi ρ θ := fun ρ θ hθ ↦ by
    dsimp [rieszPolarLarge, polarTemplate, C, T]
    rw [kalajAngularProfile_of_abs_le hθ, ← Real.cos_pi_sub,
      show Real.pi - p * θ / 2 = Real.pi - p / 2 * θ by ring]
  have ht_lt_2 : t < 2 * Real.pi / p :=
    ht.2.trans_le (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hp_pos.le)
  have ht_abs : |t| ≤ 2 * Real.pi / p := by rw [abs_of_pos ht.1]; exact ht_lt_2.le
  have hmax_r' : IsLocalMax (fun ρ ↦ polarTemplate p s C T Real.pi ρ t) r := by
    simpa only [← htmpl_abs _ t ht_abs] using hmax_r
  have hev : polarTemplate p s C T Real.pi r =ᶠ[𝓝 t] rieszPolarLarge p s r := by
    have hneg : -(2 * Real.pi / p) < t := by linarith [ht.1, div_pos Real.pi_pos hp_pos]
    filter_upwards [Ioo_mem_nhds hneg ht_lt_2] with θ hθ
      using (htmpl_abs r θ (abs_lt.2 hθ).le).symm
  have hmax_t' : IsLocalMax (polarTemplate p s C T Real.pi r) t := by
    filter_upwards [hmax_t, hev] with θ hle hθ
    rwa [hθ, ← htmpl_abs r t ht_abs]
  have ht_lt_pi : t < Real.pi :=
    ht.2.trans ((div_lt_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos]))
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht_lt_pi
  have hstat := polarTemplate_eq_at_stationary hp_pos hs_pos hr hsin_t.ne' hmax_r' hmax_t'
  set α : ℝ := p / 2 * t
  have hα_pos : 0 < α := by dsimp [α]; positivity [ht.1]
  have hα_lt : α < Real.pi / 2 := by
    dsimp [α]
    calc p / 2 * t < p / 2 * (Real.pi / p) := by gcongr; exact ht.2
      _ = Real.pi / 2 := by field_simp [hp_pos.ne']
  have hsin_α : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith)
  have hsin1 : Real.sin (Real.pi - p / 2 * t) = Real.sin α := Real.sin_pi_sub α
  have hsin2 : Real.sin (t + (Real.pi - p / 2 * t)) = Real.sin (α - t) := by
    rw [← Real.sin_pi_sub]; congr 1; dsimp [α]; ring
  have hsin_conc : (1 - 2 / p) * Real.sin α ≤ Real.sin (α - t) := by
    rw [show α - t = (1 - 2 / p) * α by dsimp [α]; field_simp [hp_pos.ne']]
    refine mul_sin_le_sin_mul ⟨?_, ?_⟩ ⟨hα_pos.le, hα_lt.le.trans (by linarith [Real.pi_pos])⟩
    · linarith [(div_le_one hp_pos).2 (by linarith : (2 : ℝ) ≤ p)]
    · linarith [div_pos two_pos hp_pos]
  have hsum_nonneg :
      0 ≤ (1 - r ^ (2 - s)) / (r - r ^ (1 - s)) * Real.sin α + Real.sin (α - t) := by
    have h1 := mul_le_mul_of_nonneg_right (one_sub_two_div_le_radialRatio hs1 hs2 hr) hsin_α.le
    have hps_inv : 1 / s ≤ 1 - 1 / p := by
      have hinv := one_div_le_one_div_of_le (div_pos hp_pos (by linarith)) hps
      have heq : 1 / (p / (p - 1)) = 1 - 1 / p := by field_simp [hp_pos.ne']
      linarith
    have h2 : 0 ≤ ((1 - 2 / s) + (1 - 2 / p)) * Real.sin α := by
      rw [show (1 - 2 / s) + (1 - 2 / p) = 2 * (1 - 1 / p - 1 / s) by ring]
      exact mul_nonneg (by linarith) hsin_α.le
    linarith
  have hden_neg : r - r ^ (1 - s) < 0 := radialDenom_neg hs_pos hr
  have hnum_nonpos :
      (1 - r ^ (2 - s)) * Real.sin α + (r - r ^ (1 - s)) * Real.sin (α - t) ≤ 0 := by
    have hmul := mul_nonpos_of_nonpos_of_nonneg hden_neg.le hsum_nonneg
    rwa [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden_neg.ne] at hmul
  rw [htmpl_abs r t ht_abs, hstat, hsin1, hsin2]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity [Real.rpow_pos_of_pos hr.1 (p / 2 - 1)])
    hnum_nonpos

private lemma monotoneOn_tan_div_id {a b : ℝ} (ha : 0 < a) (hb : b < Real.pi / 2) :
    MonotoneOn (fun θ : ℝ ↦ Real.tan θ / θ) (Icc a b) := by
  let f : ℝ → ℝ := fun θ ↦ Real.tan θ / θ
  let f' : ℝ → ℝ := fun θ ↦ (1 / Real.cos θ ^ 2 * θ - Real.tan θ * 1) / θ ^ 2
  have hfd : ∀ θ ∈ Icc a b, HasDerivAt f (f' θ) θ := fun θ hθ ↦
    (Real.hasDerivAt_tan (Real.cos_pos_of_mem_Ioo ⟨by linarith [ha, hθ.1, Real.pi_pos],
      hθ.2.trans_lt hb⟩).ne').div (hasDerivAt_id' θ) (ha.trans_le hθ.1).ne'
  refine monotoneOn_Icc_of_hasDerivAt (fun θ hθ ↦ (hfd θ hθ).continuousAt.continuousWithinAt)
    (fun θ hθ ↦ hfd θ ⟨hθ.1.le, hθ.2.le⟩) fun θ hθ ↦ ?_
  have hθ_pos : 0 < θ := ha.trans hθ.1
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ.2.trans hb⟩
  have hnum : 1 / Real.cos θ ^ 2 * θ - Real.tan θ * 1 =
      (2 * θ - Real.sin (2 * θ)) / (2 * Real.cos θ ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp [hcos_pos.ne']
  dsimp [f']; rw [hnum]
  exact div_nonneg (div_nonneg (by linarith [Real.sin_lt (by positivity : 0 < 2 * θ)])
    (by positivity)) (sq_nonneg θ)

private lemma sin_le_tan_mul_sin_mul {p u : ℝ} (hp : 2 < p)
    (hu : u ∈ Ioc (0 : ℝ) (Real.pi / (2 * p))) :
    Real.sin u ≤ Real.tan (Real.pi / (2 * p)) * Real.sin ((p - 1) * u) := by
  have hp_pos : 0 < p := by linarith
  set u₀ : ℝ := Real.pi / (2 * p)
  have hu₀_lt : u₀ < Real.pi / 2 := by
    dsimp [u₀]
    calc Real.pi / (2 * p) < Real.pi / (2 * 2) := by gcongr
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun y ↦ Real.sin ((p - 1) * y) / Real.sin y
  let g' : ℝ → ℝ := fun y ↦
    ((p - 1) * Real.cos ((p - 1) * y) * Real.sin y - Real.sin ((p - 1) * y) * Real.cos y) /
      Real.sin y ^ 2
  have hgd : ∀ y ∈ Icc u u₀, HasDerivAt g (g' y) y := fun y hy ↦
    (hasDerivAt_sin_const_mul (p - 1) y).div (Real.hasDerivAt_sin y)
      (Real.sin_pos_of_pos_of_lt_pi (hu.1.trans_le hy.1)
        (by linarith [hy.2, hu₀_lt, Real.pi_pos])).ne'
  have hg_anti : AntitoneOn g (Icc u u₀) := by
    refine antitoneOn_Icc_of_hasDerivAt (fun y hy ↦ (hgd y hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ hgd y ⟨hy.1.le, hy.2.le⟩) fun y hy ↦ ?_
    have hy_pos : 0 < y := hu.1.trans hy.1
    have hp1y_lt : (p - 1) * y < Real.pi / 2 := by
      calc (p - 1) * y < (p - 1) * u₀ := mul_lt_mul_of_pos_left hy.2 (by linarith)
        _ = Real.pi / 2 - u₀ := by dsimp [u₀]; field_simp [hp_pos.ne']
        _ < Real.pi / 2 := sub_lt_self _ (by positivity)
    have hle_y : y ≤ (p - 1) * y := by nlinarith
    have htan_mono := monotoneOn_tan_div_id hy_pos hp1y_lt
      (left_mem_Icc.mpr hle_y) (right_mem_Icc.mpr hle_y) hle_y
    dsimp only at htan_mono
    have hcos_y : 0 < Real.cos y :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy.2.trans hu₀_lt⟩
    have hcos_p1y : 0 < Real.cos ((p - 1) * y) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hp1y_lt⟩
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_div, div_div,
      div_le_div_iff₀ (mul_pos hcos_y hy_pos)
        (mul_pos hcos_p1y (mul_pos (by linarith) hy_pos))] at htan_mono
    have h0 : 0 ≤ y * (Real.sin ((p - 1) * y) * Real.cos y -
        (p - 1) * Real.cos ((p - 1) * y) * Real.sin y) := by nlinarith
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sub_nonneg.mp (nonneg_of_mul_nonneg_right h0 hy_pos))) (sq_nonneg _)
  have hgu₀ : g u₀ = 1 / Real.tan u₀ := by
    dsimp [g]
    have hp1u₀ : (p - 1) * u₀ = Real.pi / 2 - u₀ := by dsimp [u₀]; field_simp [hp_pos.ne']
    rw [hp1u₀, Real.sin_pi_div_two_sub, Real.tan_eq_sin_div_cos, one_div_div]
  have hge : 1 / Real.tan u₀ ≤ g u :=
    hgu₀ ▸ hg_anti (left_mem_Icc.mpr hu.2) (right_mem_Icc.mpr hu.2) hu.2
  have hsin_u : 0 < Real.sin u :=
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, hu₀_lt, Real.pi_pos])
  linarith [(div_le_div_iff₀ (tan_pi_div_two_mul_pos hp.le) hsin_u).mp hge]

/-- Along the unit-circle edge `r = 1`, for `2 < p`, `0 < s`, and `t ∈ [0, π / p]`,
`rieszPolarLarge p s 1 t ≤ 0`. -/
theorem rieszPolarLarge_one_le_zero {p s t : ℝ} (hp : 2 < p) (hs : 0 < s)
    (ht : t ∈ Set.Icc (0 : ℝ) (Real.pi / p)) :
    rieszPolarLarge p s 1 t ≤ 0 := by
  have hp_pos : 0 < p := by linarith
  have hb_pos : 0 < Real.pi / p := by positivity
  have hb_le_pi : Real.pi / p ≤ Real.pi := (div_le_iff₀ hp_pos).2 (by nlinarith [Real.pi_pos])
  have hcont_slice :=
    continuousOn_rieszPolarLarge_slice hp.le hs ⟨zero_le_one, le_rfl⟩ le_rfl hb_le_pi
  refine nonpos_Icc_of_Ioc hb_pos hcont_slice (fun τ hτ ↦ ?_) t ht
  set u₀ : ℝ := Real.pi / (2 * p)
  have hu₀_lt : u₀ < Real.pi / 2 := by
    dsimp [u₀]
    calc Real.pi / (2 * p) < Real.pi / (2 * 2) := by gcongr
      _ < Real.pi / 2 := by linarith [Real.pi_pos]
  set T : ℝ := Real.tan u₀
  let ψ : ℝ → ℝ := fun x ↦ (1 + T * Real.cos (p * x)) / Real.cos x ^ p
  let ψ' : ℝ → ℝ := fun x ↦
    p * Real.cos x ^ (p - 1) * (Real.sin x - T * Real.sin ((p - 1) * x)) /
      (Real.cos x ^ p) ^ 2
  have hψd : ∀ x ∈ Icc (0 : ℝ) u₀, HasDerivAt ψ (ψ' x) x := fun x hx ↦ by
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hu₀_lt⟩
    have hd_num := ((hasDerivAt_cos_const_mul p x).const_mul T).const_add 1
    have hd_den := (Real.hasDerivAt_cos x).rpow_const (p := p) (Or.inl hcos_pos.ne')
    refine (hd_num.div hd_den (Real.rpow_pos_of_pos hcos_pos p).ne').congr_deriv ?_
    dsimp [ψ']
    have hpow : Real.cos x ^ p = Real.cos x ^ (p - 1) * Real.cos x := by
      rw [rpow_eq_self_mul_rpow_sub_one hcos_pos.ne' p, mul_comm]
    rw [hpow, show (p - 1) * x = p * x - x by ring, Real.sin_sub]; ring
  have hψ_anti : AntitoneOn ψ (Icc 0 u₀) := by
    refine antitoneOn_Icc_of_hasDerivAt (fun x hx ↦ (hψd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hψd x ⟨hx.1.le, hx.2.le⟩) fun x hx ↦ ?_
    have hcos_pos : 0 < Real.cos x :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans hu₀_lt⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp_pos.le (Real.rpow_nonneg hcos_pos.le _))
        (sub_nonpos.mpr (sin_le_tan_mul_sin_mul hp ⟨hx.1, hx.2.le⟩))) (sq_nonneg _)
  set u : ℝ := τ / 2
  have hu_mem : u ∈ Icc (0 : ℝ) u₀ := by
    refine ⟨by dsimp [u]; positivity [hτ.1], ?_⟩
    dsimp [u, u₀]; rw [show Real.pi / (2 * p) = (Real.pi / p) / 2 by ring]; linarith [hτ.2]
  have hcos_u : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu_mem.1, Real.pi_pos], hu_mem.2.trans_lt hu₀_lt⟩
  have hcos0_pow : 0 < Real.cos u₀ ^ p := Real.rpow_pos_of_pos (cos_pi_div_two_mul_pos hp.le) p
  have hψu₀ : ψ u₀ = 1 / Real.cos u₀ ^ p := by
    dsimp [ψ]
    rw [show p * u₀ = Real.pi / 2 by dsimp [u₀]; field_simp [hp_pos.ne'],
      Real.cos_pi_div_two, mul_zero, add_zero]
  have hψ_ge : 1 / Real.cos u₀ ^ p ≤ ψ u :=
    hψu₀ ▸ hψ_anti hu_mem (right_mem_Icc.mpr (by positivity)) hu_mem.2
  have hquad : 1 + (1 : ℝ) ^ 2 + 2 * 1 * Real.cos τ = (2 * Real.cos u) ^ 2 := by
    rw [show τ = 2 * u by dsimp [u]; ring, Real.cos_two_mul]; ring
  have hrpow : ((2 * Real.cos u) ^ 2) ^ (p / 2) = (2 : ℝ) ^ p * Real.cos u ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show (2 : ℝ) * (p / 2) = p by ring, Real.mul_rpow two_pos.le hcos_u.le]
  have hprof : kalajAngularProfile p τ = -Real.cos (p * u) := by
    have hτ_le : |τ| ≤ 2 * Real.pi / p := by
      rw [abs_of_pos hτ.1]
      exact hτ.2.trans (div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hp_pos.le)
    rw [kalajAngularProfile_of_abs_le hτ_le, show p * τ / 2 = p * u by dsimp [u]; ring]
  have hval : rieszPolarLarge p s 1 τ =
      Real.cos u ^ p / Real.cos u₀ ^ p - (1 + T * Real.cos (p * u)) := by
    dsimp only [rieszPolarLarge]
    rw [hquad, hrpow, mul_div_mul_left _ _ (Real.rpow_pos_of_pos two_pos p).ne',
      Real.one_rpow, show ((1 + 1) / 2 : ℝ) = 1 by norm_num, Real.one_rpow, Real.one_rpow,
      one_mul, hprof]
    dsimp [T, u₀]; ring
  rw [hval]
  have hmul := (div_le_div_iff₀ hcos0_pow (Real.rpow_pos_of_pos hcos_u p)).mp hψ_ge
  linarith [(div_le_iff₀ hcos0_pow).2
    (by linarith : Real.cos u ^ p ≤ (1 + T * Real.cos (p * u)) * Real.cos u₀ ^ p)]

end Papers.arxiv_2408_02453
