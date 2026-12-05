module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Garejelo, Farzollah Mirzapour, Ali
   Morassaei, "Some extensions from famous theorems for $h$-mid-convex function",
   arXiv:2409.02450, https://arxiv.org/abs/2409.02450. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02450/README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Baire.BaireMeasurable
public import Papers.arxiv_2409_02450.Defs

import PaperLib.Analysis.Real.CauchyFunctional
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Automatic Continuity Theorems for $h$-Mid-Convex Functions

This module formalizes the automatic continuity and regularity theorems for $h$-mid-convex
functions from Section 3 of `arXiv:2409.02450` under standard Lean axioms.

The central structural fact is a rigidity lemma on $(0, \infty)$: any function
$h : \mathbb{R} \to \mathbb{R}$ that is super-multiplicative on $(0, \infty)$ and satisfies
$h(t) \ge t$ for all $t > 0$ must satisfy $h(t) = t$ for all $t > 0$ (and in particular
$h(1/2) = 1/2$ and $h(1) = 1$). Consequently, every $h$-mid-convex function on a convex subset
$I \subseteq \mathbb{R}$ is classically mid-convex on $I$, enabling direct formalizations of the
Jensen, Bernstein–Doetsch, Ostrowski, Blumberg–Sierpiński, and Mehdi regularity theorems together
with exact boundary, boundedness, measurability, and non-negativity counterexamples.

## Main declarations

* `Papers.«arxiv-2409.02450».jensen_continuousOn_Ioo`,
  `Papers.«arxiv-2409.02450».jensen_theorem_Ioo`,
  `Papers.«arxiv-2409.02450».exists_jensen_counterexample_Icc`: Jensen's theorem on open intervals
  `(a, b)` and an endpoint discontinuity counterexample on `[0, 1]`.
* `Papers.«arxiv-2409.02450».bernstein_doetsch_continuousOn_Ioo`,
  `Papers.«arxiv-2409.02450».bernstein_doetsch_continuousOn_Ioo_of_subset`,
  `Papers.«arxiv-2409.02450».bernstein_doetsch_theorem`,
  `Papers.«arxiv-2409.02450».not_exists_superMultiplicative_ge_id_and_bddAbove`,
  `Papers.«arxiv-2409.02450».not_exists_superMultiplicative_ge_id_and_bddAbove_univ`: the
  Bernstein–Doetsch theorem and the inconsistency of combining a global upper bound on `h` with
  `t ≤ h t`.
* `Papers.«arxiv-2409.02450».ostrowski_continuousOn_Ioo`,
  `Papers.«arxiv-2409.02450».ostrowski_theorem`,
  `Papers.«arxiv-2409.02450».exists_not_continuousOn_of_outer_volume_pos`: Ostrowski's theorem via
  Steinhaus's sumset theorem and a Hamel-basis non-measurable positive-outer-measure witness.
* `Papers.«arxiv-2409.02450».blumberg_sierpinski_continuousOn_Ioo`,
  `Papers.«arxiv-2409.02450».blumberg_sierpinski_theorem`,
  `Papers.«arxiv-2409.02450».blumberg_sierpinski_of_measurable`: the Blumberg–Sierpiński
  automatic continuity theorem for measurable and almost-everywhere measurable $h$-mid-convex
  functions.
* `Papers.«arxiv-2409.02450».mehdi_continuousOn_interior`,
  `Papers.«arxiv-2409.02450».mehdi_isHConvexOn_interior`,
  `Papers.«arxiv-2409.02450».exists_mehdi_counterexample_not_nonneg`,
  `Papers.«arxiv-2409.02450».exists_mehdi_counterexample_unconstrained_h`: Mehdi's theorem for
  non-meager Baire-measurable sets via Piccard's theorem, together with counterexamples when
  non-negativity of `f` or the hypotheses on `h` are dropped.
* `Papers.«arxiv-2409.02450».section3_intended_domain_witness`: simultaneous verification of all
  Section 3 hypotheses and conclusions on `h = abs`, `f x = x ^ 2 + 1`, and `[-1, 2]`.

## Source correspondence

* Section 3 (Jensen's theorem, Bernstein–Doetsch theorem, Blumberg–Sierpiński theorem, Ostrowski
  theorem, and Mehdi theorem) of `arXiv:2409.02450`.

## Formalization notes

* Jensen's theorem states continuity on `[a, b]`, whereas boundary jumps can occur at `a` and `b`
  (`exists_jensen_counterexample_Icc`); continuity holds on `(a, b)` (`jensen_theorem_Ioo`).
* The Bernstein–Doetsch theorem assumes `h` is globally bounded above by `M'` while also assuming
  `h(t) ≥ t`, which are jointly unsatisfiable (`not_exists_superMultiplicative_ge_id_and_bddAbove`);
  restricting the upper bound on `h` to `[0, 1]` or omitting it recovers the theorem
  (`bernstein_doetsch_theorem`, `bernstein_doetsch_continuousOn_Ioo`).
* Mehdi's theorem concludes that `f` is `h`-convex on `I^\circ` without explicitly assuming
  `0 ≤ f` on `I^\circ` (`exists_mehdi_counterexample_not_nonneg`), and relies on the standing
  assumptions on `h` (`exists_mehdi_counterexample_unconstrained_h`).
-/

@[expose] public section

namespace Papers.arxiv_2409_02450

/-! ### Rigidity of Super-Multiplicative Functions Dominating the Identity on `(0, ∞)` -/

private lemma eq_id_on_Ioi_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    {t : ℝ} (ht : t ∈ Set.Ioi 0) : h t = t := by
  have h1_mem : (1 : ℝ) ∈ Set.Ioi 0 := zero_lt_one
  have h1_ge : 1 ≤ h 1 := hge 1 h1_mem
  have h1_mul : h 1 * h 1 ≤ h (1 * 1) := hsup.2 h1_mem h1_mem
  rw [mul_one] at h1_mul
  have h1_eq : h 1 = 1 := by nlinarith
  have hinv_mem : t⁻¹ ∈ Set.Ioi 0 := inv_pos.mpr ht
  have ht_ge : t ≤ h t := hge t ht
  have hinv_ge : t⁻¹ ≤ h t⁻¹ := hge t⁻¹ hinv_mem
  have hmul_le : h t * h t⁻¹ ≤ h (t * t⁻¹) := hsup.2 ht hinv_mem
  have ht_pos : 0 < t := ht
  rw [mul_inv_cancel₀ ht_pos.ne', h1_eq] at hmul_le
  have hinv_pos : 0 < t⁻¹ := hinv_mem
  have hprod1 : t * t⁻¹ ≤ h t * t⁻¹ := mul_le_mul_of_nonneg_right ht_ge hinv_pos.le
  have hprod2 : h t * t⁻¹ ≤ h t * h t⁻¹ :=
    mul_le_mul_of_nonneg_left hinv_ge (ht_pos.le.trans ht_ge)
  rw [mul_inv_cancel₀ ht_pos.ne'] at hprod1
  have hht_inv : h t * t⁻¹ = 1 := le_antisymm (hprod2.trans hmul_le) hprod1
  calc
    h t = (h t * t⁻¹) * t := by field_simp [ht_pos.ne']
    _ = t := by rw [hht_inv, one_mul]

private lemma isMidConvexOn_of_isHMidConvexOn {h f : ℝ → ℝ} {I : Set ℝ}
    (hI : Convex ℝ I) (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f) :
    IsMidConvexOn I f := by
  refine isMidConvexOn_iff.mpr ⟨hI, fun x hx y hy ↦ ?_⟩
  have hhalf : h (1 / 2) = 1 / 2 :=
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hsup hge (by norm_num)
  have hxy := (isHMidConvexOn_iff.mp hf) hx hy
  rw [hhalf] at hxy
  linarith

/-! ### Core Bernstein–Doetsch Continuity Engine for Mid-Convex Functions -/

private lemma rat_jensen_two {I : Set ℝ} {f : ℝ → ℝ} (hf : IsMidConvexOn I f)
    {w₁ w₂ : ℚ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw : w₁ + w₂ = 1)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) :
    f ((w₁ : ℝ) * x₁ + (w₂ : ℝ) * x₂) ≤ (w₁ : ℝ) * f x₁ + (w₂ : ℝ) * f x₂ := by
  let w : Fin 2 → ℚ := fun i ↦ if i = 0 then w₁ else w₂
  let pts : Fin 2 → ℝ := fun i ↦ if i = 0 then x₁ else x₂
  have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ by dsimp [w]; split_ifs <;> assumption
  have hw_sum : ∑ i, w i = 1 := by simpa [Fin.sum_univ_two, w] using hw
  have hpts : ∀ i, pts i ∈ I := fun i ↦ by dsimp [pts]; split_ifs <;> assumption
  simpa [Fin.sum_univ_two, w, pts] using hf.rat_jensen_le w pts hw_nonneg hw_sum hpts

private lemma continuousAt_of_isMidConvexOn_of_bddAbove_Ioo {f : ℝ → ℝ} {I : Set ℝ}
    (hf : IsMidConvexOn I f) {x₀ r M : ℝ} (hr : 0 < r)
    (hsub : Set.Ioo (x₀ - r) (x₀ + r) ⊆ I)
    (hbdd : ∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), f x ≤ M) :
    ContinuousAt f x₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (|M - f x₀| / ε)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hN_ge_one : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hN_gt : |M - f x₀| / ε < (N : ℝ) := by
    have : (n : ℝ) < N := by exact_mod_cast Nat.lt_succ_self n
    linarith
  have hbound : |M - f x₀| / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at hN_gt
    linarith
  refine ⟨r / (N : ℝ), div_pos hr hN_pos, fun {x} hx_dist ↦ ?_⟩
  rw [Real.dist_eq] at hx_dist ⊢
  let u : ℝ := x₀ + (N : ℝ) * (x - x₀)
  let v : ℝ := x₀ - (N : ℝ) * (x - x₀)
  have hNx_abs : |(N : ℝ) * (x - x₀)| < r := by
    rw [abs_mul, abs_of_pos hN_pos]
    exact (lt_div_iff₀' hN_pos).mp hx_dist
  have hNx_bnd := abs_lt.mp hNx_abs
  have hu_ball : u ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hv_ball : v ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hx₀_ball : x₀ ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hx_bnd := abs_lt.mp (hx_dist.trans_le (div_le_self hr.le hN_ge_one))
  have hx_ball : x ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hN_qpos : (0 : ℚ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hN_qge : (1 : ℚ) ≤ N := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  -- Step 1: Upper bound `f x - f x₀ < ε` from `x = (1 / N) * u + (1 - 1 / N) * x₀`.
  have hw₁_ge : 0 ≤ 1 - (1 : ℚ) / (N : ℚ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hN_qge hN_qpos.le)
  have hj₁ := rat_jensen_two hf (by positivity : (0 : ℚ) ≤ 1 / N) hw₁_ge (by ring)
    (hsub hu_ball) (hsub hx₀_ball)
  push_cast at hj₁
  have hcomb₁ : (1 : ℝ) / (N : ℝ) * u + (1 - 1 / (N : ℝ)) * x₀ = x := by
    dsimp [u]; field_simp [hN_pos.ne']; ring
  rw [hcomb₁] at hj₁
  have hupper : f x - f x₀ < ε := by
    have hmul_u : (1 : ℝ) / (N : ℝ) * f u ≤ (1 : ℝ) / (N : ℝ) * M :=
      mul_le_mul_of_nonneg_left (hbdd u hu_ball) (by positivity)
    have h1 : f x - f x₀ ≤ (M - f x₀) / (N : ℝ) := by
      linarith [show (1 : ℝ) / (N : ℝ) * M + (1 - 1 / (N : ℝ)) * f x₀ - f x₀ =
        (M - f x₀) / (N : ℝ) by ring]
    exact (h1.trans (div_le_div_of_nonneg_right (le_abs_self _) hN_pos.le)).trans_lt hbound
  -- Step 2: Lower bound `f x₀ - f x < ε` from `x₀ = (1 / (N + 1)) * v + (N / (N + 1)) * x`.
  have hw₂_sum : (1 : ℚ) / ((N : ℚ) + 1) + (N : ℚ) / ((N : ℚ) + 1) = 1 := by
    have hq_ne : (N : ℚ) + 1 ≠ 0 := by positivity
    field_simp [hq_ne]; ring
  have hj₂ := rat_jensen_two hf (by positivity) (by positivity) hw₂_sum
    (hsub hv_ball) (hsub hx_ball)
  push_cast at hj₂
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcomb₂ : 1 / ((N : ℝ) + 1) * v + (N : ℝ) / ((N : ℝ) + 1) * x = x₀ := by
    dsimp [v]; field_simp [hNp1_pos.ne']; ring
  rw [hcomb₂] at hj₂
  have hlower : f x₀ - f x < ε := by
    have hmul' := mul_le_mul_of_nonneg_left hj₂ hNp1_pos.le
    have hrhs : ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * f v + (N : ℝ) / ((N : ℝ) + 1) * f x) =
        f v + (N : ℝ) * f x := by field_simp [hNp1_pos.ne']
    have hfv_le : f v ≤ M := hbdd v hv_ball
    have hNdiff : (N : ℝ) * (f x₀ - f x) ≤ M - f x₀ := by linarith
    have h1 : f x₀ - f x ≤ (M - f x₀) / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hNdiff
    exact (h1.trans (div_le_div_of_nonneg_right (le_abs_self _) hN_pos.le)).trans_lt hbound
  exact abs_lt.mpr ⟨by linarith, hupper⟩

private lemma continuousOn_Ioo_of_isMidConvexOn_of_nhds_bddAbove {f : ℝ → ℝ} {a b x₀ M : ℝ}
    {U : Set ℝ} (hf : IsMidConvexOn (Set.Ioo a b) f) (hx₀ : x₀ ∈ Set.Ioo a b)
    (hU : U ∈ nhds x₀) (hbdd : ∀ x ∈ U ∩ Set.Ioo a b, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) := by
  have hUI : U ∩ Set.Ioo a b ∈ nhds x₀ := Filter.inter_mem hU (isOpen_Ioo.mem_nhds hx₀)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hUI
  rw [Real.ball_eq_Ioo] at hr_sub
  have hsub_Ioo : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo a b := hr_sub.trans Set.inter_subset_right
  have hbdd_ball : ∀ x ∈ Set.Ioo (x₀ - r) (x₀ + r), f x ≤ M := fun x hx ↦ hbdd x (hr_sub hx)
  refine (isOpen_Ioo.continuousOn_iff).mpr fun y hy ↦ ?_
  by_cases hyx : y = x₀
  · subst hyx
    exact continuousAt_of_isMidConvexOn_of_bddAbove_Ioo hf hr hsub_Ioo hbdd_ball
  · have hy_pos : 0 < min (y - a) (b - y) := lt_min (sub_pos.mpr hy.1) (sub_pos.mpr hy.2)
    have hdiff_pos : 0 < |y - x₀| := abs_pos.mpr (sub_ne_zero.mpr hyx)
    obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn
      (lt_add_of_pos_right (1 : ℝ) (div_pos hy_pos hdiff_pos))
    let z : ℝ := x₀ + (s : ℝ) * (y - x₀)
    have hzy_abs : |z - y| < min (y - a) (b - y) := by
      have hzy_eq : z - y = ((s : ℝ) - 1) * (y - x₀) := by dsimp [z]; ring
      rw [hzy_eq, abs_mul, abs_of_pos (sub_pos.mpr hs1)]
      exact (lt_div_iff₀ hdiff_pos).mp (by linarith)
    have hzy_bnd := abs_lt.mp hzy_abs
    have hz_mem : z ∈ Set.Ioo a b :=
      ⟨by linarith [min_le_left (y - a) (b - y)], by linarith [min_le_right (y - a) (b - y)]⟩
    let q : ℚ := 1 / s
    have hs_qpos : (0 : ℚ) < s := by exact_mod_cast (by linarith : (0 : ℝ) < s)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast div_pos one_pos hs_qpos
    have hq_lt : (q : ℝ) < 1 := by
      exact_mod_cast (div_lt_one hs_qpos).mpr (by exact_mod_cast hs1 : (1 : ℚ) < s)
    have h1mq_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq_lt
    let r' : ℝ := (1 - (q : ℝ)) * r
    have hr' : 0 < r' := mul_pos h1mq_pos hr
    have hw_ball : ∀ v ∈ Set.Ioo (y - r') (y + r'),
        (v - (q : ℝ) * z) / (1 - (q : ℝ)) ∈ Set.Ioo (x₀ - r) (x₀ + r) := by
      intro v hv
      let w : ℝ := (v - (q : ℝ) * z) / (1 - (q : ℝ))
      have hy_eq : (1 - (q : ℝ)) * x₀ + (q : ℝ) * z = y := by
        dsimp [q, z]; push_cast
        have hs_ne : (s : ℝ) ≠ 0 := by linarith
        field_simp [hs_ne]; ring
      have hwy : v - y = (1 - (q : ℝ)) * (w - x₀) := by
        dsimp [w]; field_simp [h1mq_pos.ne']; linarith
      have hvy_abs : |v - y| < r' := abs_sub_lt_iff.mpr ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hwx_abs : |w - x₀| < r := by
        rw [hwy, abs_mul, abs_of_pos h1mq_pos] at hvy_abs
        exact (mul_lt_mul_iff_right₀ h1mq_pos).mp hvy_abs
      have hwx_bnd := abs_lt.mp hwx_abs
      exact ⟨by linarith, by linarith⟩
    have hv_decomp : ∀ v : ℝ,
        v = (1 - (q : ℝ)) * ((v - (q : ℝ) * z) / (1 - (q : ℝ))) + (q : ℝ) * z := by
      intro v; field_simp [h1mq_pos.ne']; ring
    have hsub_y : Set.Ioo (y - r') (y + r') ⊆ Set.Ioo a b := by
      intro v hv
      rw [hv_decomp v]
      simpa [smul_eq_mul] using
        (convex_Ioo a b) (hsub_Ioo (hw_ball v hv)) hz_mem h1mq_pos.le hq_pos.le (by ring)
    have hbdd_y : ∀ v ∈ Set.Ioo (y - r') (y + r'), f v ≤ (1 - (q : ℝ)) * M + (q : ℝ) * f z := by
      intro v hv
      have hj := rat_jensen_two hf (by exact_mod_cast h1mq_pos.le) (by exact_mod_cast hq_pos.le)
        (by ring) (hsub_Ioo (hw_ball v hv)) hz_mem
      push_cast at hj
      rw [← hv_decomp v] at hj
      have hmul_fw : (1 - (q : ℝ)) * f ((v - (q : ℝ) * z) / (1 - (q : ℝ))) ≤
          (1 - (q : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (hbdd_ball _ (hw_ball v hv)) h1mq_pos.le
      linarith
    exact continuousAt_of_isMidConvexOn_of_bddAbove_Ioo hf hr' hsub_y hbdd_y

/-! ### Jensen's Theorem and Boundary Counterexample -/

/-- **Jensen's theorem on open intervals.** Every `h`-mid-convex function on `(a, b)` that is
bounded above on `(a, b)` is continuous on `(a, b)`, assuming `h` is super-multiplicative on
`(0, ∞)` and dominates the identity on `(0, ∞)`. -/
theorem jensen_continuousOn_Ioo {h f : ℝ → ℝ} {a b M : ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hbdd : ∀ x ∈ Set.Ioo a b, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) := by
  by_cases hab : a < b
  · have hmid := isMidConvexOn_of_isHMidConvexOn (convex_Ioo a b) hsup hge hf
    have hx₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    exact continuousOn_Ioo_of_isMidConvexOn_of_nhds_bddAbove hmid hx₀
      (isOpen_Ioo.mem_nhds hx₀) fun x hx ↦ hbdd x hx.2
  · rw [Set.Ioo_eq_empty hab]
    exact continuousOn_empty f

/-- **Jensen's theorem (repaired on the open interior).** If `h` is multiplicative on `ℝ` with
`h(t) ≥ t`, and `f` is `h`-mid-convex and bounded above by `M` on `[a, b]`, then `f` is continuous
on `(a, b)` (note that `h(1) = 1` and `h(t) = t > 0` for `t > 0` hold automatically). -/
theorem jensen_theorem_Ioo {h f : ℝ → ℝ} {a b M : ℝ}
    (hmul : IsMultiplicativeOn Set.univ h)
    (hge : ∀ t : ℝ, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f)
    (hbdd : ∀ x ∈ Set.Icc a b, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) := by
  have hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h :=
    ⟨fun _ hx _ hy ↦ mul_pos hx hy,
      fun _ _ _ _ ↦ (hmul.2 (Set.mem_univ _) (Set.mem_univ _)).symm.le⟩
  have hf_Ioo : IsHMidConvexOn h (Set.Ioo a b) f :=
    fun _ hx _ hy ↦ hf (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
  exact jensen_continuousOn_Ioo hsup (fun t _ ↦ hge t) hf_Ioo
    fun x hx ↦ hbdd x (Set.Ioo_subset_Icc_self hx)

/-- **Endpoint counterexample to Jensen's theorem on closed intervals.** Taking `h = abs`,
`[a, b] = [0, 1]`, and the indicator of `{0, 1}` satisfies every hypothesis of Jensen's theorem
on `[0, 1]` (`0 < 1`, bounded above by `1`), yet `f` fails to be continuous on `[0, 1]`. -/
theorem exists_jensen_counterexample_Icc :
    ∃ (h f : ℝ → ℝ) (a b M : ℝ),
      a < b ∧ (∀ t : ℝ, 0 ≤ h t) ∧ IsMultiplicativeOn Set.univ h ∧ Continuous h ∧
        (∀ t : ℝ, t ≤ h t) ∧ h 0 = 0 ∧ h 1 = 1 ∧
        IsHMidConvexOn h (Set.Icc a b) f ∧ (∀ x ∈ Set.Icc a b, f x ≤ M) ∧
        ¬ ContinuousOn f (Set.Icc a b) := by
  let f : ℝ → ℝ := fun x ↦ if x = 0 ∨ x = 1 then 1 else 0
  refine ⟨abs, f, 0, 1, 1, zero_lt_one, abs_nonneg, ?_, continuous_abs, le_abs_self, abs_zero,
    abs_one, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ ↦ abs_mul x y⟩
  · intro x hx y hy
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [hhalf]
    by_cases h0 : (x + y) / 2 = 0
    · have hx0 : x = 0 := by linarith [hx.1, hy.1]
      have hy0 : y = 0 := by linarith [hx.1, hy.1]
      subst hx0 hy0
      simp [f]
      norm_num
    · by_cases h1 : (x + y) / 2 = 1
      · have hx1 : x = 1 := by linarith [hx.2, hy.2]
        have hy1 : y = 1 := by linarith [hx.2, hy.2]
        subst hx1 hy1
        simp [f]
        norm_num
      · have hlhs : f ((x + y) / 2) = 0 := by simp [f, h0, h1]
        have hfx_nonneg : 0 ≤ f x := by dsimp [f]; split_ifs <;> norm_num
        have hfy_nonneg : 0 ≤ f y := by dsimp [f]; split_ifs <;> norm_num
        rw [hlhs]
        positivity
  · intro x _
    dsimp [f]
    split_ifs <;> norm_num
  · intro hcont
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have hu_mem : ∀ n : ℕ, u n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      refine ⟨by positivity, ?_⟩
      have hge2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact inv_le_one_of_one_le₀ hge2
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (Set.Icc (0 : ℝ) 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hu_mem)
      exact tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hflim : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f 0)) :=
      (hcont 0 h0_mem).tendsto.comp hu_tendsto
    have hfu_zero : f ∘ u = fun _ : ℕ ↦ (0 : ℝ) := by
      ext n
      have hpos : 0 < u n := by dsimp [u]; positivity
      have hlt1 : u n < 1 := by
        dsimp [u]
        exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      dsimp [f]
      simp [hpos.ne', hlt1.ne]
    rw [hfu_zero] at hflim
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0] at hflim
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hflim
    norm_num at h01

/-! ### Bernstein–Doetsch Theorem and Vacuity of Global Upper Bounds on `h` -/

/-- **Bernstein–Doetsch theorem.** If `h` is super-multiplicative on `(0, ∞)` with `t ≤ h t` on
`(0, ∞)` and `f` is `h`-mid-convex on `(a, b)` and bounded above on some neighborhood of a point
`x₀ ∈ (a, b)`, then `f` is continuous on `(a, b)`. -/
theorem bernstein_doetsch_continuousOn_Ioo {h f : ℝ → ℝ} {a b x₀ : ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (hbdd : ∃ U ∈ nhds x₀, ∃ M : ℝ, ∀ x ∈ U ∩ Set.Ioo a b, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) := by
  obtain ⟨U, hU, M, hM⟩ := hbdd
  have hmid := isMidConvexOn_of_isHMidConvexOn (convex_Ioo a b) hsup hge hf
  exact continuousOn_Ioo_of_isMidConvexOn_of_nhds_bddAbove hmid hx₀ hU hM

/-- Convenience form of the Bernstein–Doetsch theorem when the bounding neighborhood `U` of `x₀`
is contained in `(a, b)`. -/
theorem bernstein_doetsch_continuousOn_Ioo_of_subset {h f : ℝ → ℝ} {a b x₀ M : ℝ}
    {U : Set ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hU : U ∈ nhds x₀) (hUsub : U ⊆ Set.Ioo a b) (hbdd : ∀ x ∈ U, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) :=
  bernstein_doetsch_continuousOn_Ioo hsup hge hf (hUsub (mem_of_mem_nhds hU))
    ⟨U, hU, M, fun x hx ↦ hbdd x hx.1⟩

/-- **Bernstein–Doetsch theorem (repaired `[0, 1]`-boundedness hypothesis on `h`).** Replacing the
unsatisfiable global upper bound `∀ t, h t ≤ M'` with boundedness on `[0, 1]` recovers continuity
of `f` on `(a, b)` (and in fact already holds from `IsSuperMultiplicativeOn (Set.Ioi 0) h` and
`∀ t ∈ Set.Ioi 0, t ≤ h t` via `bernstein_doetsch_continuousOn_Ioo`). -/
theorem bernstein_doetsch_theorem {h f : ℝ → ℝ} {a b x₀ M M' : ℝ} {U : Set ℝ}
    (hsup : IsSuperMultiplicativeOn Set.univ h)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ M')
    (hge : ∀ t : ℝ, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (hU : U ∈ nhds x₀)
    (hbdd : ∀ x ∈ U ∩ Set.Ioo a b, f x ≤ M) :
    ContinuousOn f (Set.Ioo a b) ∧ 1 ≤ M' := by
  have hsup_pos : IsSuperMultiplicativeOn (Set.Ioi 0) h :=
    ⟨fun _ hx _ hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ hsup.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  have h1_le_M' : 1 ≤ M' := (hge 1).trans (hbd 1 ⟨zero_le_one, le_rfl⟩)
  exact ⟨bernstein_doetsch_continuousOn_Ioo hsup_pos (fun t _ ↦ hge t) hf hx₀ ⟨U, hU, M, hbdd⟩,
    h1_le_M'⟩

/-- **Unsatisfiability of combining `t ≤ h t` with a global upper bound on `(0, ∞)`.** No function
`h : ℝ → ℝ` can satisfy both `t ≤ h t` and `h t ≤ M'` for all `t > 0`. -/
theorem not_exists_superMultiplicative_ge_id_and_bddAbove :
    ¬ ∃ (h : ℝ → ℝ) (M' : ℝ), (∀ t ∈ Set.Ioi 0, t ≤ h t) ∧ (∀ t ∈ Set.Ioi 0, h t ≤ M') := by
  rintro ⟨h, M', hge, hle⟩
  let t : ℝ := max 1 (M' + 1)
  have ht_pos : t ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (M' + 1))
  have h1 : M' + 1 ≤ t := le_max_right 1 (M' + 1)
  have h2 : t ≤ h t := hge t ht_pos
  have h3 : h t ≤ M' := hle t ht_pos
  linarith

/-- No function `h : ℝ → ℝ` can satisfy the literal global boundedness and lower-bound hypotheses
of the Bernstein–Doetsch theorem simultaneously on `ℝ`. -/
theorem not_exists_superMultiplicative_ge_id_and_bddAbove_univ :
    ¬ ∃ (h : ℝ → ℝ) (M' : ℝ),
      (∀ t : ℝ, 0 ≤ h t) ∧ IsSuperMultiplicativeOn Set.univ h ∧ Continuous h ∧
        (∀ t : ℝ, h t ≤ M') ∧ (∀ t : ℝ, t ≤ h t) ∧ h 0 = 0 := by
  rintro ⟨h, M', _, _, _, hle, hge, _⟩
  exact not_exists_superMultiplicative_ge_id_and_bddAbove
    ⟨h, M', fun t _ ↦ hge t, fun t _ ↦ hle t⟩

/-! ### Ostrowski's Theorem and Sharpness of Measurability -/

/-- **Ostrowski's theorem via Steinhaus's sumset theorem.** Any `h`-mid-convex function on
`(a, b)` that is bounded above on a Lebesgue-measurable subset `M ⊆ (a, b)` of positive Lebesgue
measure is continuous on `(a, b)`. -/
theorem ostrowski_continuousOn_Ioo {h f : ℝ → ℝ} {a b K : ℝ} {M : Set ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hMsub : M ⊆ Set.Ioo a b)
    (hMmeas : MeasureTheory.NullMeasurableSet M MeasureTheory.volume)
    (hMpos : 0 < MeasureTheory.volume M)
    (hbdd : ∀ x ∈ M, f x ≤ K) :
    ContinuousOn f (Set.Ioo a b) := by
  have hmid := isMidConvexOn_of_isHMidConvexOn (convex_Ioo a b) hsup hge hf
  obtain ⟨u, v, huv, hadd⟩ := Real.exists_Ioo_subset_add_of_volume_pos hMmeas hMmeas hMpos hMpos
  let x₀ : ℝ := (u + v) / 4
  let r : ℝ := (v - u) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hx₀_ball : x₀ ∈ Set.Ioo (x₀ - r) (x₀ + r) := ⟨by linarith, by linarith⟩
  have hinterval : ∀ z ∈ Set.Ioo (x₀ - r) (x₀ + r), 2 * z ∈ Set.Ioo u v := by
    intro z hz
    have h1 : u / 2 = x₀ - r := by dsimp [x₀, r]; ring
    have h2 : v / 2 = x₀ + r := by dsimp [x₀, r]; ring
    rw [← h1, ← h2] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hsub_Ioo : Set.Ioo (x₀ - r) (x₀ + r) ⊆ Set.Ioo a b := by
    intro z hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hadd (hinterval z hz)
    have hz_eq : z = (x + y) / 2 := by linarith
    have hx_Ioo := hMsub hx
    have hy_Ioo := hMsub hy
    rw [hz_eq]
    exact ⟨by linarith [hx_Ioo.1, hy_Ioo.1], by linarith [hx_Ioo.2, hy_Ioo.2]⟩
  have hbdd_ball : ∀ z ∈ Set.Ioo (x₀ - r) (x₀ + r), f z ≤ K := by
    intro z hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hadd (hinterval z hz)
    have hz_eq : z = (x + y) / 2 := by linarith
    have hle : f ((x + y) / 2) ≤ (f x + f y) / 2 := hmid.2 (hMsub hx) (hMsub hy)
    rw [hz_eq]
    linarith [hbdd x hx, hbdd y hy]
  exact bernstein_doetsch_continuousOn_Ioo_of_subset hsup hge hf
    (isOpen_Ioo.mem_nhds hx₀_ball) hsub_Ioo hbdd_ball

/-- **Ostrowski's theorem (super-multiplicative on `ℝ` form).** If `h : ℝ → ℝ` is
super-multiplicative on `ℝ` with `h(t) ≥ t` and `f` is `h`-mid-convex on `(a, b)` and bounded above
on a Lebesgue-measurable subset `M ⊆ (a, b)` of positive Lebesgue measure, then `f` is continuous
on `(a, b)` (note that `h(1) = 1` and `h(t) > 0` for `t > 0` hold automatically). -/
theorem ostrowski_theorem {h f : ℝ → ℝ} {a b K : ℝ} {M : Set ℝ}
    (hsup : IsSuperMultiplicativeOn Set.univ h)
    (hge : ∀ t : ℝ, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hMsub : M ⊆ Set.Ioo a b)
    (hMmeas : MeasureTheory.NullMeasurableSet M MeasureTheory.volume)
    (hMpos : 0 < MeasureTheory.volume M)
    (hbdd : ∀ x ∈ M, f x ≤ K) :
    ContinuousOn f (Set.Ioo a b) := by
  have hsup_pos : IsSuperMultiplicativeOn (Set.Ioi 0) h :=
    ⟨fun _ hx _ hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ hsup.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  exact ostrowski_continuousOn_Ioo hsup_pos (fun t _ ↦ hge t) hf hMsub hMmeas hMpos hbdd

/-- **Sharpness of Lebesgue measurability in Ostrowski's theorem.** A pathological Hamel additive
endomorphism `f : ℝ →+ ℝ` is `abs`-mid-convex on `(-1, 1)` and bounded above on a subset
`M ⊆ (-1, 1)` of strictly positive outer Lebesgue measure `0 < volume M`, yet `M` is not
Lebesgue-measurable and `f` is discontinuous at every point of `(-1, 1)`. -/
theorem exists_not_continuousOn_of_outer_volume_pos :
    ∃ (f : ℝ → ℝ) (M : Set ℝ) (K : ℝ),
      IsHMidConvexOn abs (Set.Ioo (-1 : ℝ) 1) f ∧
      M ⊆ Set.Ioo (-1 : ℝ) 1 ∧
      0 < MeasureTheory.volume M ∧
      ¬ MeasureTheory.NullMeasurableSet M MeasureTheory.volume ∧
      (∀ x ∈ M, f x ≤ K) ∧
      (∀ x ∈ Set.Ioo (-1 : ℝ) 1, ¬ ContinuousAt f x) ∧
      ¬ ContinuousOn f (Set.Ioo (-1 : ℝ) 1) := by
  obtain ⟨φ, _, _, _, hnotcont, _⟩ := Real.exists_addMonoidHom_dense_graph_and_not_aemeasurable
  have hmid : IsHMidConvexOn abs (Set.Ioo (-1 : ℝ) 1) φ := by
    intro x _ y _
    have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    rw [hhalf]
    have hadd : φ ((x + y) / 2) + φ ((x + y) / 2) = φ (x + y) := by
      rw [← map_add, add_halves]
    rw [map_add] at hadd
    linarith
  let S : ℕ → Set ℝ := fun n ↦ {x ∈ Set.Ioo (-1 : ℝ) 1 | φ x ≤ (n : ℝ)}
  have hcov : Set.Ioo (-1 : ℝ) 1 = ⋃ n : ℕ, S n := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, S]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (φ x)
    exact ⟨n, hx, hn⟩
  have hpos_ex : ∃ n : ℕ, 0 < MeasureTheory.volume (S n) := by
    by_contra! hall
    have hzero : ∀ n : ℕ, MeasureTheory.volume (S n) = 0 :=
      fun n ↦ nonpos_iff_eq_zero.mp (hall n)
    have hvol0 : MeasureTheory.volume (Set.Ioo (-1 : ℝ) 1) = 0 := by
      rw [hcov]
      exact MeasureTheory.measure_iUnion_null hzero
    have hvol_pos : 0 < MeasureTheory.volume (Set.Ioo (-1 : ℝ) 1) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact hvol_pos.ne' hvol0
  obtain ⟨n, hn_pos⟩ := hpos_ex
  have hnot_contOn : ¬ ContinuousOn φ (Set.Ioo (-1 : ℝ) 1) := by
    intro hc
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact hnotcont 0 (hc.continuousAt (isOpen_Ioo.mem_nhds h0_mem))
  have hnot_meas : ¬ MeasureTheory.NullMeasurableSet (S n) MeasureTheory.volume := by
    intro hm
    have hsup_abs : IsSuperMultiplicativeOn (Set.Ioi 0) abs :=
      ⟨fun _ hx _ hy ↦ mul_pos hx hy, fun x _ y _ ↦ (abs_mul x y).symm.le⟩
    exact hnot_contOn (ostrowski_continuousOn_Ioo (M := S n) hsup_abs (fun t _ ↦ le_abs_self t)
      hmid (fun _ hx ↦ hx.1) hm hn_pos fun _ hx ↦ hx.2)
  exact ⟨φ, S n, n, hmid, fun _ (hx : _ ∈ S n) ↦ hx.1, hn_pos, hnot_meas,
    fun _ (hx : _ ∈ S n) ↦ hx.2, fun x _ ↦ hnotcont x, hnot_contOn⟩

/-! ### Blumberg–Sierpiński Theorem -/

/-- **Blumberg–Sierpiński theorem (almost-everywhere measurable form).** If `h` is
super-multiplicative on `(0, ∞)` with `t ≤ h t` on `(0, ∞)` and `f` is `h`-mid-convex on
`(a, b)` and Lebesgue almost-everywhere measurable on `(a, b)`, then `f` is continuous on
`(a, b)`. -/
theorem blumberg_sierpinski_continuousOn_Ioo {h f : ℝ → ℝ} {a b : ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hf_meas : AEMeasurable f (MeasureTheory.volume.restrict (Set.Ioo a b))) :
    ContinuousOn f (Set.Ioo a b) := by
  by_cases hab : a < b
  · let μ := MeasureTheory.volume.restrict (Set.Ioo a b)
    let g := hf_meas.mk f
    have hg_meas : Measurable g := hf_meas.measurable_mk
    have hfg : f =ᵐ[μ] g := hf_meas.ae_eq_mk
    let N : Set ℝ := MeasureTheory.toMeasurable μ {x : ℝ | f x ≠ g x}
    have hN_meas : MeasurableSet N := MeasureTheory.measurableSet_toMeasurable μ _
    have hN_sub : {x : ℝ | f x ≠ g x} ⊆ N := MeasureTheory.subset_toMeasurable μ _
    have hN_zero : μ N = 0 := (MeasureTheory.measure_toMeasurable _).trans hfg
    let S : ℕ → Set ℝ := fun n ↦ (Set.Ioo a b ∩ {x : ℝ | g x ≤ (n : ℝ)}) \ N
    have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
      (measurableSet_Ioo.inter (measurableSet_le hg_meas measurable_const)).diff hN_meas
    have hcov : Set.Ioo a b ⊆ (N ∩ Set.Ioo a b) ∪ ⋃ n : ℕ, S n := by
      intro x hx
      by_cases hxN : x ∈ N
      · exact Or.inl ⟨hxN, hx⟩
      · obtain ⟨n, hn⟩ := exists_nat_ge (g x)
        exact Or.inr (Set.mem_iUnion.mpr ⟨n, ⟨hx, hn⟩, hxN⟩)
    have hpos_ex : ∃ n : ℕ, 0 < MeasureTheory.volume (S n) := by
      by_contra! hall
      have hzero : ∀ n : ℕ, MeasureTheory.volume (S n) = 0 :=
        fun n ↦ nonpos_iff_eq_zero.mp (hall n)
      have hvol_N : MeasureTheory.volume (N ∩ Set.Ioo a b) = 0 := by
        simpa [μ, MeasureTheory.Measure.restrict_apply hN_meas] using hN_zero
      have hvol_Ioo : MeasureTheory.volume (Set.Ioo a b) = 0 := by
        refine MeasureTheory.measure_mono_null hcov ?_
        exact MeasureTheory.measure_union_null hvol_N (MeasureTheory.measure_iUnion_null hzero)
      have hvol_pos : 0 < MeasureTheory.volume (Set.Ioo a b) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact hvol_pos.ne' hvol_Ioo
    obtain ⟨n, hn_pos⟩ := hpos_ex
    refine ostrowski_continuousOn_Ioo (K := (n : ℝ)) (M := S n) hsup hge hf
      (fun _ hx ↦ hx.1.1) (hS_meas n).nullMeasurableSet hn_pos fun x hx ↦ ?_
    have hfx : f x = g x := by
      by_contra hne
      exact hx.2 (hN_sub hne)
    exact hfx ▸ hx.1.2
  · rw [Set.Ioo_eq_empty hab]
    exact continuousOn_empty f

/-- **Blumberg–Sierpiński theorem (subtype Borel-measurable form).** If `h : ℝ → ℝ` is
super-multiplicative on `ℝ` with `h(t) ≥ t`, and `f` is Borel measurable on `(a, b)` and
`h`-mid-convex on `(a, b)`, then `f` is continuous on `(a, b)`. -/
theorem blumberg_sierpinski_theorem {h f : ℝ → ℝ} {a b : ℝ}
    (hsup : IsSuperMultiplicativeOn Set.univ h)
    (hge : ∀ t : ℝ, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hf_meas : Measurable ((Set.Ioo a b).domRestrict f)) :
    ContinuousOn f (Set.Ioo a b) := by
  have hsup_pos : IsSuperMultiplicativeOn (Set.Ioi 0) h :=
    ⟨fun _ hx _ hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ hsup.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  have hae : AEMeasurable f (MeasureTheory.volume.restrict (Set.Ioo a b)) :=
    aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hf_meas
  exact blumberg_sierpinski_continuousOn_Ioo hsup_pos (fun t _ ↦ hge t) hf hae

/-- Variant of the Blumberg–Sierpiński theorem when `f : ℝ → ℝ` is globally Borel measurable. -/
theorem blumberg_sierpinski_of_measurable {h f : ℝ → ℝ} {a b : ℝ}
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Ioo a b) f)
    (hf_meas : Measurable f) :
    ContinuousOn f (Set.Ioo a b) :=
  blumberg_sierpinski_continuousOn_Ioo hsup hge hf hf_meas.aemeasurable

/-! ### Mehdi's Theorem via Piccard's Sumset Theorem and Counterexamples -/

private lemma isNowhereDense_singleton_real (x : ℝ) : IsNowhereDense ({x} : Set ℝ) := by
  rw [isClosed_singleton.isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have hy_eq : y = x := hr_sub (Metric.mem_ball_self hr)
  have hyr_mem : y + r / 2 ∈ Metric.ball y r := by
    rw [Metric.mem_ball, Real.dist_eq, show y + r / 2 - y = r / 2 by ring,
      abs_of_pos (half_pos hr)]
    linarith
  have hyr_eq : y + r / 2 = x := hr_sub hyr_mem
  linarith

private lemma isMeagre_of_countable_real {S : Set ℝ} (hS : S.Countable) : IsMeagre S := by
  have hS_eq : S = ⋃ x ∈ S, ({x} : Set ℝ) := by
    ext y
    simp
  rw [hS_eq]
  exact isMeagre_biUnion hS fun x _ ↦ (isNowhereDense_singleton_real x).isMeagre

private lemma mem_interior_of_convex_between {I : Set ℝ} (hI : Convex ℝ I)
    {u v w : ℝ} (hu : u ∈ I) (hw : w ∈ I) (huv : u < v) (hvw : v < w) :
    v ∈ interior I := by
  have hsub : Set.Ioo u w ⊆ I := by
    intro z hz
    have hwu : 0 < w - u := sub_pos.mpr (huv.trans hvw)
    have hz_eq : z = ((w - z) / (w - u)) • u + ((z - u) / (w - u)) • w := by
      simp only [smul_eq_mul]
      field_simp [hwu.ne']
      ring
    rw [hz_eq]
    exact hI hu hw (div_nonneg (sub_nonneg.mpr hz.2.le) hwu.le)
      (div_nonneg (sub_nonneg.mpr hz.1.le) hwu.le) (by field_simp [hwu.ne']; ring)
  exact isOpen_Ioo.subset_interior_iff.mpr hsub ⟨huv, hvw⟩

private lemma isMeagre_sdiff_interior_of_convex {I : Set ℝ} (hI : Convex ℝ I) :
    IsMeagre (I \ interior I) := by
  refine isMeagre_of_countable_real (Set.Finite.countable ?_)
  by_cases h0 : (I \ interior I) = ∅
  · rw [h0]
    exact Set.finite_empty
  · obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr h0
    by_cases h1 : (I \ interior I) ⊆ {a}
    · exact (Set.finite_singleton a).subset h1
    · obtain ⟨b, hb, hba⟩ := Set.not_subset.mp h1
      have hne_ab : a ≠ b := fun h ↦ hba (h ▸ Set.mem_singleton a)
      have hsub : I \ interior I ⊆ {a, b} := by
        intro c hc
        by_contra hcab
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hcab
        have hca : c ≠ a := hcab.1
        have hcb : c ≠ b := hcab.2
        rcases lt_or_gt_of_ne hne_ab with hab | hba'
        · rcases lt_or_gt_of_ne hca with hca_lt | hac_lt
          · exact ha.2 (mem_interior_of_convex_between hI hc.1 hb.1 hca_lt hab)
          · rcases lt_or_gt_of_ne hcb with hcb_lt | hbc_lt
            · exact hc.2 (mem_interior_of_convex_between hI ha.1 hb.1 hac_lt hcb_lt)
            · exact hb.2 (mem_interior_of_convex_between hI ha.1 hc.1 hab hbc_lt)
        · rcases lt_or_gt_of_ne hcb with hcb_lt | hbc_lt
          · exact hb.2 (mem_interior_of_convex_between hI hc.1 ha.1 hcb_lt hba')
          · rcases lt_or_gt_of_ne hca with hca_lt | hac_lt
            · exact hc.2 (mem_interior_of_convex_between hI hb.1 ha.1 hbc_lt hca_lt)
            · exact ha.2 (mem_interior_of_convex_between hI hb.1 hc.1 hba' hac_lt)
      exact ((Set.finite_singleton b).insert a).subset hsub

private lemma piccard_exists_Ioo_midpoints_subset {B' : Set ℝ}
    (hBm : BaireMeasurableSet B') (hBnm : ¬ IsMeagre B') :
    ∃ x₀ r : ℝ, 0 < r ∧
      ∀ z ∈ Set.Ioo (x₀ - r) (x₀ + r), ∃ x ∈ B', 2 * z - x ∈ B' := by
  obtain ⟨U, hUo, hBU⟩ := hBm.residualEq_isOpen
  have hev := Filter.eventuallyEqSet_iff.mp hBU
  have hU_diff : IsMeagre (U \ B') := by
    rw [IsMeagre]
    exact Filter.mem_of_superset hev fun x hx hmem ↦ hmem.2 (hx.mpr hmem.1)
  have hB_diff : IsMeagre (B' \ U) := by
    rw [IsMeagre]
    exact Filter.mem_of_superset hev fun x hx hmem ↦ hmem.2 (hx.mp hmem.1)
  have hUne : U.Nonempty := by
    by_contra hUe
    rw [Set.not_nonempty_iff_eq_empty] at hUe
    subst hUe
    exact hBnm (hB_diff.mono (by simp))
  obtain ⟨x₀, hx₀U⟩ := hUne
  obtain ⟨r0, hr0, hr0_sub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hx₀U)
  rw [Real.ball_eq_Ioo] at hr0_sub
  refine ⟨x₀, r0 / 2, half_pos hr0, fun z hz ↦ ?_⟩
  let φ : ℝ ≃ₜ ℝ :=
    { toFun := fun x ↦ 2 * z - x
      invFun := fun x ↦ 2 * z - x
      left_inv := fun x ↦ by ring
      right_inv := fun x ↦ by ring
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
  let V : Set ℝ := Set.Ioo (x₀ - r0) (x₀ + r0) ∩ φ ⁻¹' Set.Ioo (x₀ - r0) (x₀ + r0)
  have hVo : IsOpen V := isOpen_Ioo.inter (isOpen_Ioo.preimage φ.continuous)
  have hzV : z ∈ V := by
    have hz_in : z ∈ Set.Ioo (x₀ - r0) (x₀ + r0) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨hz_in, ?_⟩
    change 2 * z - z ∈ Set.Ioo (x₀ - r0) (x₀ + r0)
    rwa [two_mul, add_sub_cancel_right]
  have hVnm : ¬ IsMeagre V := not_isMeagre_of_isOpen hVo ⟨z, hzV⟩
  have hE_meagre : IsMeagre ((U \ B') ∪ φ ⁻¹' (U \ B')) :=
    hU_diff.union (hU_diff.preimage_of_isOpenMap φ.continuous φ.isOpenMap)
  have hnot_sub : ¬ V ⊆ (U \ B') ∪ φ ⁻¹' (U \ B') := fun hsub ↦ hVnm (hE_meagre.mono hsub)
  obtain ⟨x, hxV, hxnotE⟩ := Set.not_subset.mp hnot_sub
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hxnotE
  have hxU : x ∈ U := hr0_sub hxV.1
  have hφxU : φ x ∈ U := hr0_sub hxV.2
  have hxB' : x ∈ B' := by
    by_contra hnx
    exact hxnotE.1 ⟨hxU, hnx⟩
  have hφxB' : 2 * z - x ∈ B' := by
    by_contra hnx
    exact hxnotE.2 ⟨hφxU, hnx⟩
  exact ⟨x, hxB', hφxB'⟩

/-- **Mehdi's theorem (continuity on `interior I`).** If `I ⊆ ℝ` is convex, `h` is
super-multiplicative on `(0, ∞)` with `t ≤ h t` on `(0, ∞)`, and `f` is `h`-mid-convex on `I`
and bounded above on a non-meager Baire-measurable subset `B ⊆ I`, then `f` is continuous on
`interior I`. -/
theorem mehdi_continuousOn_interior {h f : ℝ → ℝ} {I B : Set ℝ}
    (hI : Convex ℝ I)
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h I f)
    (hBI : B ⊆ I)
    (hBm : BaireMeasurableSet B)
    (hBnm : ¬ IsMeagre B)
    (hBbdd : BddAbove (f '' B)) :
    ContinuousOn f (interior I) := by
  obtain ⟨M, hM⟩ := hBbdd
  have hM_mem : ∀ x ∈ B, f x ≤ M := fun x hx ↦ hM ⟨x, hx, rfl⟩
  let B' : Set ℝ := B ∩ interior I
  have hB'm : BaireMeasurableSet B' := hBm.inter isOpen_interior.baireMeasurableSet
  have hB'nm : ¬ IsMeagre B' := by
    intro hm
    have hcov : B ⊆ B' ∪ (I \ interior I) := fun x hx ↦ by
      by_cases hxint : x ∈ interior I
      · exact Or.inl ⟨hx, hxint⟩
      · exact Or.inr ⟨hBI hx, hxint⟩
    exact hBnm ((hm.union (isMeagre_sdiff_interior_of_convex hI)).mono hcov)
  obtain ⟨x₀, r, hr, hpic⟩ := piccard_exists_Ioo_midpoints_subset hB'm hB'nm
  have hmid : IsMidConvexOn I f := isMidConvexOn_of_isHMidConvexOn hI hsup hge hf
  have hball_int : Set.Ioo (x₀ - r) (x₀ + r) ⊆ interior I := by
    intro z hz
    obtain ⟨x, hxB', hyB'⟩ := hpic z hz
    have hz_eq : z = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (2 * z - x) := by
      simp only [smul_eq_mul]
      ring
    rw [hz_eq]
    exact hI.interior hxB'.2 hyB'.2 (by norm_num) (by norm_num) (by norm_num)
  have hball_bdd : ∀ z ∈ Set.Ioo (x₀ - r) (x₀ + r), f z ≤ M := by
    intro z hz
    obtain ⟨x, hxB', hyB'⟩ := hpic z hz
    have hz_eq : z = (x + (2 * z - x)) / 2 := by ring
    have hle := hmid.2 (hBI hxB'.1) (hBI hyB'.1)
    rw [← hz_eq] at hle
    linarith [hM_mem x hxB'.1, hM_mem (2 * z - x) hyB'.1]
  have hx₀_int : x₀ ∈ interior I := hball_int ⟨by linarith, by linarith⟩
  refine (isOpen_interior.continuousOn_iff).mpr fun y hy ↦ ?_
  have hmin_int : min x₀ y ∈ interior I := by
    rcases min_cases x₀ y with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> rwa [hmin]
  have hmax_int : max x₀ y ∈ interior I := by
    rcases max_cases x₀ y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rwa [hmax]
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmin_int)
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmax_int)
  let a : ℝ := min x₀ y - δ₁ / 2
  let b : ℝ := max x₀ y + δ₂ / 2
  have ha_int : a ∈ interior I := by
    apply hδ₁_sub
    rw [Metric.mem_ball, Real.dist_eq, show a - min x₀ y = -(δ₁ / 2) by dsimp [a]; ring,
      abs_neg, abs_of_pos (half_pos hδ₁)]
    linarith
  have hb_int : b ∈ interior I := by
    apply hδ₂_sub
    rw [Metric.mem_ball, Real.dist_eq, show b - max x₀ y = δ₂ / 2 by dsimp [b]; ring,
      abs_of_pos (half_pos hδ₂)]
    linarith
  have hab_sub : Set.Ioo a b ⊆ interior I := by
    intro z hz
    have hba : 0 < b - a := by
      dsimp [a, b]
      linarith [(min_le_max : min x₀ y ≤ max x₀ y)]
    have hz_eq : z = ((b - z) / (b - a)) • a + ((z - a) / (b - a)) • b := by
      simp only [smul_eq_mul]
      field_simp [hba.ne']
      ring
    rw [hz_eq]
    exact hI.interior ha_int hb_int (div_nonneg (sub_nonneg.mpr hz.2.le) hba.le)
      (div_nonneg (sub_nonneg.mpr hz.1.le) hba.le) (by field_simp [hba.ne']; ring)
  have hf_ab : IsHMidConvexOn h (Set.Ioo a b) f :=
    fun _ hx _ hy' ↦ hf (interior_subset (hab_sub hx)) (interior_subset (hab_sub hy'))
  have hx₀_ab : x₀ ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [min_le_left x₀ y], by dsimp [b]; linarith [le_max_left x₀ y]⟩
  have hy_ab : y ∈ Set.Ioo a b :=
    ⟨by dsimp [a]; linarith [min_le_right x₀ y], by dsimp [b]; linarith [le_max_right x₀ y]⟩
  have hcont_ab := bernstein_doetsch_continuousOn_Ioo hsup hge hf_ab hx₀_ab
    ⟨Set.Ioo (x₀ - r) (x₀ + r), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩, M,
      fun z hz ↦ hball_bdd z hz.1⟩
  exact hcont_ab.continuousAt (isOpen_Ioo.mem_nhds hy_ab)

/-- **Mehdi's theorem (continuity and `h`-convexity on `interior I`).** Under the hypotheses of
Mehdi's theorem together with non-negativity of `f` on `interior I`, `f` is both continuous and
`h`-convex on `interior I`. -/
theorem mehdi_isHConvexOn_interior {h f : ℝ → ℝ} {I B : Set ℝ}
    (hI : Convex ℝ I)
    (hsup : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h I f)
    (hBI : B ⊆ I)
    (hBm : BaireMeasurableSet B)
    (hBnm : ¬ IsMeagre B)
    (hBbdd : BddAbove (f '' B))
    (hf_nonneg : ∀ x ∈ interior I, 0 ≤ f x) :
    ContinuousOn f (interior I) ∧ IsHConvexOn h (interior I) f := by
  have hcont : ContinuousOn f (interior I) :=
    mehdi_continuousOn_interior hI hsup hge hf hBI hBm hBnm hBbdd
  have hf_int : IsHMidConvexOn h (interior I) f :=
    fun _ hx _ hy ↦ hf (interior_subset hx) (interior_subset hy)
  have hmid_int : IsMidConvexOn (interior I) f :=
    isMidConvexOn_of_isHMidConvexOn hI.interior hsup hge hf_int
  have hconv : ConvexOn ℝ (interior I) f := hmid_int.convexOn_of_continuousOn hcont
  refine ⟨hcont, isHConvexOn_iff.mpr ⟨fun x hx ↦ hf_nonneg x hx, fun x hx y hy t ht ↦ ?_⟩⟩
  have hht : h t = t := eq_id_on_Ioi_of_isSuperMultiplicativeOn hsup hge ht.1
  have hh1mt : h (1 - t) = 1 - t :=
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hsup hge (sub_pos.mpr ht.2)
  rw [hht, hh1mt]
  simpa [smul_eq_mul] using hconv.2 hx hy ht.1.le (sub_pos.mpr ht.2).le (by ring)

/-- **Non-negativity counterexample for Mehdi's `h`-convexity conclusion.** The constant function
`f = -1` on `[0, 1]` with `h = abs` satisfies all continuity hypotheses of Mehdi's theorem (and
is continuous on `(0, 1)`), yet fails to be `h`-convex on `(0, 1)` because `f < 0`. -/
theorem exists_mehdi_counterexample_not_nonneg :
    ∃ (h f : ℝ → ℝ) (I B : Set ℝ),
      Convex ℝ I ∧ (∀ t : ℝ, 0 ≤ h t) ∧ IsMultiplicativeOn Set.univ h ∧ Continuous h ∧
        (∀ t : ℝ, t ≤ h t) ∧ h 0 = 0 ∧ h 1 = 1 ∧
        IsHMidConvexOn h I f ∧ B ⊆ I ∧ BaireMeasurableSet B ∧ ¬ IsMeagre B ∧
        BddAbove (f '' B) ∧ ContinuousOn f (interior I) ∧ ¬ IsHConvexOn h (interior I) f := by
  let I : Set ℝ := Set.Icc 0 1
  let f : ℝ → ℝ := fun _ ↦ -1
  have hBnm : ¬ IsMeagre I := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
      (hm.mono Set.Ioo_subset_Icc_self)
  refine ⟨abs, f, I, I, convex_Icc 0 1, abs_nonneg,
    ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ ↦ abs_mul x y⟩, continuous_abs, le_abs_self,
    abs_zero, abs_one, ?_, Set.Subset.rfl, isClosed_Icc.measurableSet.baireMeasurableSet, hBnm,
    ⟨-1, ?_⟩, continuousOn_const, ?_⟩
  · intro x _ y _
    dsimp [f]
    norm_num
  · rintro _ ⟨_, _, rfl⟩
    rfl
  · intro hhc
    have h12 : (1 / 2 : ℝ) ∈ interior I := by
      rw [interior_Icc]
      norm_num
    have hnn := (isHConvexOn_iff.mp hhc).1 h12
    dsimp [f] at hnn
    linarith

/-- **Counterexample showing Mehdi's theorem relies on the hypotheses on `h`.** Taking the
constant function `h = 2` on `[-1, 1]` and `f(x) = 1` at `0` and `1/2` elsewhere satisfies
`IsHMidConvexOn h [-1, 1] f`, `0 ≤ f`, and boundedness on `[-1, 1]`, yet `f` is discontinuous on
`interior [-1, 1] = (-1, 1)`. -/
theorem exists_mehdi_counterexample_unconstrained_h :
    ∃ (h f : ℝ → ℝ) (I B : Set ℝ),
      Convex ℝ I ∧ (∀ t : ℝ, 0 ≤ h t) ∧ Continuous h ∧
        IsHMidConvexOn h I f ∧ (∀ x : ℝ, 0 ≤ f x) ∧ B ⊆ I ∧ BaireMeasurableSet B ∧
        ¬ IsMeagre B ∧ BddAbove (f '' B) ∧ ¬ ContinuousOn f (interior I) := by
  let h : ℝ → ℝ := fun _ ↦ 2
  let f : ℝ → ℝ := fun x ↦ if x = 0 then 1 else 1 / 2
  let I : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hBnm : ¬ IsMeagre I := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo ⟨(0 : ℝ), by norm_num, by norm_num⟩
      (hm.mono Set.Ioo_subset_Icc_self)
  refine ⟨h, f, I, I, convex_Icc (-1) 1, fun _ ↦ by norm_num, continuous_const, ?_, ?_,
    Set.Subset.rfl, isClosed_Icc.measurableSet.baireMeasurableSet, hBnm, ⟨1, ?_⟩, ?_⟩
  · intro x _ y _
    dsimp [h, f]
    split_ifs <;> norm_num
  · intro x
    dsimp [f]
    split_ifs <;> norm_num
  · rintro _ ⟨x, _, rfl⟩
    dsimp [f]
    split_ifs <;> norm_num
  · intro hcont
    have h0_mem : (0 : ℝ) ∈ interior I := by
      rw [interior_Icc]
      norm_num
    let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    have hu_mem : ∀ n : ℕ, u n ∈ interior I := fun n ↦ by
      rw [interior_Icc]
      have hpos : 0 < u n := by dsimp [u]; positivity
      have hlt1 : u n < 1 := by
        dsimp [u]
        exact inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact ⟨by linarith, hlt1⟩
    have hu_tendsto : Filter.Tendsto u Filter.atTop (nhdsWithin 0 (interior I)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Filter.Eventually.of_forall hu_mem)
      exact tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have hflim : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f 0)) :=
      (hcont 0 h0_mem).tendsto.comp hu_tendsto
    have hf_half : f ∘ u = fun _ : ℕ ↦ (1 / 2 : ℝ) := by
      ext n
      have hpos : 0 < u n := by dsimp [u]; positivity
      dsimp [f]
      simp [hpos.ne']
    rw [hf_half] at hflim
    have hf0 : f 0 = 1 := by simp [f]
    rw [hf0] at hflim
    have h_eq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hflim
    norm_num at h_eq

/-! ### Non-Degenerate Intended-Domain Joint Witness -/

/-- **Simultaneous intended-domain witness for all automatic continuity theorems.** With
`h = abs`, `f(x) = x ^ 2 + 1` (nonlinear and strictly positive), `a = -1`, `b = 2`,
`I = [-1, 2]`, `M = (0, 1)`, and `B = [0, 1]`, all hypotheses and conclusions of Jensen's,
Bernstein–Doetsch's, Blumberg–Sierpiński's, Ostrowski's, and Mehdi's theorems hold
simultaneously. -/
theorem section3_intended_domain_witness :
    let h : ℝ → ℝ := abs
    let f : ℝ → ℝ := fun x ↦ x ^ 2 + 1
    let a : ℝ := -1
    let b : ℝ := 2
    let I : Set ℝ := Set.Icc a b
    let M : Set ℝ := Set.Ioo 0 1
    let B : Set ℝ := Set.Icc 0 1
    (∀ t : ℝ, 0 ≤ h t) ∧ IsMultiplicativeOn Set.univ h ∧ IsSuperMultiplicativeOn Set.univ h ∧
      Continuous h ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ 1) ∧ (∀ t : ℝ, t ≤ h t) ∧
      h 0 = 0 ∧ h 1 = 1 ∧ Convex ℝ I ∧ IsHMidConvexOn h I f ∧
      IsHMidConvexOn h (Set.Ioo a b) f ∧ (∀ x ∈ I, f x ≤ 5) ∧ (0 : ℝ) ∈ Set.Ioo a b ∧
      Set.Ioo a b ∈ nhds (0 : ℝ) ∧ Measurable ((Set.Ioo a b).domRestrict f) ∧
      M ⊆ Set.Ioo a b ∧ MeasureTheory.NullMeasurableSet M MeasureTheory.volume ∧
      0 < MeasureTheory.volume M ∧ (∀ x ∈ M, f x ≤ 2) ∧ B ⊆ I ∧ BaireMeasurableSet B ∧
      ¬ IsMeagre B ∧ BddAbove (f '' B) ∧ (∀ x ∈ interior I, 0 ≤ f x) ∧
      ContinuousOn f (Set.Ioo a b) ∧ ContinuousOn f (interior I) ∧
      IsHConvexOn h (interior I) f := by
  dsimp only
  let h : ℝ → ℝ := abs
  let f : ℝ → ℝ := fun x ↦ x ^ 2 + 1
  let a : ℝ := -1
  let b : ℝ := 2
  let I : Set ℝ := Set.Icc a b
  let M : Set ℝ := Set.Ioo 0 1
  let B : Set ℝ := Set.Icc 0 1
  have hnonneg : ∀ t : ℝ, 0 ≤ h t := abs_nonneg
  have hmul : IsMultiplicativeOn Set.univ h :=
    ⟨fun _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ ↦ abs_mul x y⟩
  have hsup : IsSuperMultiplicativeOn Set.univ h := hmul.isSuperMultiplicativeOn
  have hcont_h : Continuous h := continuous_abs
  have hbd01 : ∀ t ∈ Set.Icc (0 : ℝ) 1, h t ≤ 1 := fun t ht ↦ by
    dsimp [h]
    rw [abs_of_nonneg ht.1]
    exact ht.2
  have hge : ∀ t : ℝ, t ≤ h t := le_abs_self
  have h0 : h 0 = 0 := abs_zero
  have h1 : h 1 = 1 := abs_one
  have hI : Convex ℝ I := convex_Icc a b
  have hf_I : IsHMidConvexOn h I f := by
    intro x _ y _
    have hhalf : h (1 / 2) = 1 / 2 := abs_of_pos (by norm_num)
    rw [hhalf]
    dsimp [f]
    nlinarith [sq_nonneg (x - y)]
  have hf_Ioo : IsHMidConvexOn h (Set.Ioo a b) f :=
    fun _ hx _ hy ↦ hf_I (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy)
  have hbdd_I : ∀ x ∈ I, f x ≤ 5 := fun x hx ↦ by
    have hx_sq : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
    dsimp [f]
    linarith
  have hx₀ : (0 : ℝ) ∈ Set.Ioo a b := ⟨by norm_num, by norm_num⟩
  have hU : Set.Ioo a b ∈ nhds (0 : ℝ) := isOpen_Ioo.mem_nhds hx₀
  have hf_cont : Continuous f := (continuous_pow 2).add continuous_const
  have hf_meas : Measurable ((Set.Ioo a b).domRestrict f) :=
    hf_cont.measurable.comp measurable_subtype_coe
  have hMsub : M ⊆ Set.Ioo a b := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hMmeas : MeasureTheory.NullMeasurableSet M MeasureTheory.volume :=
    measurableSet_Ioo.nullMeasurableSet
  have hMpos : 0 < MeasureTheory.volume M := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hbdd_M : ∀ x ∈ M, f x ≤ 2 := fun x hx ↦ by
    have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [f]
    linarith
  have hBI : B ⊆ I := fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hBm : BaireMeasurableSet B := isClosed_Icc.measurableSet.baireMeasurableSet
  have hBnm : ¬ IsMeagre B := fun hm ↦
    not_isMeagre_of_isOpen isOpen_Ioo ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
      (hm.mono Set.Ioo_subset_Icc_self)
  have hBbdd : BddAbove (f '' B) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_sq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    dsimp [f]
    linarith
  have hf_nonneg : ∀ x ∈ interior I, 0 ≤ f x := fun x _ ↦ by
    dsimp [f]
    positivity
  have hcont_Ioo : ContinuousOn f (Set.Ioo a b) :=
    jensen_theorem_Ioo hmul hge hf_I hbdd_I
  have hsup_pos : IsSuperMultiplicativeOn (Set.Ioi 0) h :=
    ⟨fun _ hx _ hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ hsup.2 (Set.mem_univ _) (Set.mem_univ _)⟩
  obtain ⟨hcont_int, hhc_int⟩ := mehdi_isHConvexOn_interior hI hsup_pos (fun t _ ↦ hge t)
    hf_I hBI hBm hBnm hBbdd hf_nonneg
  exact ⟨hnonneg, hmul, hsup, hcont_h, hbd01, hge, h0, h1, hI, hf_I, hf_Ioo, hbdd_I, hx₀, hU,
    hf_meas, hMsub, hMmeas, hMpos, hbdd_M, hBI, hBm, hBnm, hBbdd, hf_nonneg, hcont_Ioo,
    hcont_int, hhc_int⟩

end Papers.arxiv_2409_02450
