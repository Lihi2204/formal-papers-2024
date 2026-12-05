module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2409_10682.GoldenL

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Outer-Boundary Crossings on the Golden L and Double-Pentagon Excursions

Continuation of the Golden L translation-surface engine for Kontorovich and Zhang, *On the
Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
Pentagon* (`arXiv:2409.10682`, `Submit.tex:172–202`, Figure `fig2`): outer-boundary crossing
finiteness, exact crossing counts `(a, b, c, d)` for a geodesic in direction `γ · (0, 1)ᵀ`,
the sheared right/left pentagons `P_R` and `P_L`, and alternating double-pentagon excursions.

## Main declarations

* `goldenJumpVec`, `finite_boundary_crossings`, `crossingFinset`, `mem_crossingFinset`,
  `cycNext`, `cycNext_bijective`, `sum_goldenJumpVec_eq_velocity`, `crossingCounts_eq_orbitVec`:
  finiteness and exact boundary-crossing counts on the Golden L.
* `ShearedPentagonEdge`, `ShearedPentagonRInterior`, `ShearedPentagonLInterior`, `shearedPLShift`,
  `shearedPentagonEdge_pairwise_disjoint`, `shearedPLShift_reflect`,
  `segment_mem_shearedPentagonRInterior`, `DoublePentagonExcursion`,
  `exists_excursion_of_geodesic`, `exists_excursion_of_mem_heckeSemigroup`: sheared double-pentagon
  decomposition and excursion existence for every `γ ∈ Γ⁺`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

private lemma phi_gt_one : (1 : ℝ) < Real.goldenRatio := Real.one_lt_goldenRatio
private lemma phi_pos : (0 : ℝ) < Real.goldenRatio := by linarith [phi_gt_one]
private lemma phi_sub_one_pos : 0 < Real.goldenRatio - 1 := by linarith [phi_gt_one]
private lemma phi_lt_two : Real.goldenRatio < 2 := by nlinarith [Real.goldenRatio_sq, phi_gt_one]
private lemma phi_mul_sub_one : Real.goldenRatio * (Real.goldenRatio - 1) = 1 := by
  nlinarith [Real.goldenRatio_sq]

/-! ### Section 1: Straight-line continuation, crossing finiteness, and crossing counts -/

private lemma const_of_locally_const_on_Icc {α : Type*} {a b : ℝ} (hab : a ≤ b) (f : ℝ → α)
    (hloc : ∀ t ∈ Set.Icc a b, ∃ δ > 0, ∀ s ∈ Set.Icc a b, |s - t| < δ → f s = f t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  let S : Set ℝ := {x ∈ Set.Icc a b | ∀ t ∈ Set.Icc a x, f t = f a}
  have ha : a ∈ S := ⟨⟨le_rfl, hab⟩, fun t ht ↦ by rw [le_antisymm ht.2 ht.1]⟩
  have hbdd : BddAbove S := ⟨b, fun _ hx ↦ hx.1.2⟩
  set c := sSup S
  have hac : a ≤ c := le_csSup hbdd ha
  have hcb : c ≤ b := csSup_le ⟨a, ha⟩ fun _ hx ↦ hx.1.2
  obtain ⟨δ, hδ, hcloc⟩ := hloc c ⟨hac, hcb⟩
  have hfc : f c = f a := by
    rcases eq_or_lt_of_le hac with heq | hlt
    · rw [← heq]
    · obtain ⟨x, hxS, hxc⟩ := (lt_csSup_iff hbdd ⟨a, ha⟩).mp (show c - δ < c by linarith)
      have hle : x ≤ c := le_csSup hbdd hxS
      rw [← hcloc x hxS.1 (by rw [abs_lt]; constructor <;> linarith), hxS.2 x ⟨hxS.1.1, le_rfl⟩]
  have hcS : c ∈ S := ⟨⟨hac, hcb⟩, fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact hfc
    · obtain ⟨x, hxS, htx⟩ := (lt_csSup_iff hbdd ⟨a, ha⟩).mp hlt
      exact hxS.2 t ⟨ht.1, le_of_lt htx⟩⟩
  have hcb_eq : c = b := by
    by_contra hne
    have hlt : c < b := lt_of_le_of_ne hcb hne
    set d := min b (c + δ / 2)
    have hdS : d ∈ S := ⟨⟨by linarith [lt_min hlt (show c < c + δ / 2 by linarith)],
        min_le_left _ _⟩, fun t ht ↦ by
      rcases le_or_gt t c with htc | hct
      · exact hcS.2 t ⟨ht.1, htc⟩
      · rw [hcloc t ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
          (by rw [abs_lt]; constructor <;> linarith [ht.2, min_le_right b (c + δ / 2)]), hfc]⟩
    exact not_lt_of_ge (le_csSup hbdd hdS) (lt_min hlt (by linarith))
  rw [← hcb_eq]; exact hcS.2

/-- Boundary identification shift vector at `p ∈ GoldenLRegular`: `(1, 0)` on `BA`, `(φ, 0)` on
`OB`, `(0, 1)` on `CD`, `(0, φ)` on `OC`, and `(0, 0)` on `GoldenLInterior`. -/
noncomputable def goldenJumpVec (p : ℝ × ℝ) : ℝ × ℝ :=
  if p.1 = 0 then
    if 1 < p.2 then (1, 0) else (Real.goldenRatio, 0)
  else if p.2 = 0 then
    if 1 < p.1 then (0, 1) else (0, Real.goldenRatio)
  else
    (0, 0)

private lemma goldenExp_fst_zero (p : ℝ × ℝ) (dy : ℝ) : (goldenExp p (0, dy)).1 = p.1 := by
  rw [goldenExp_def]; split_ifs <;> simp_all

private lemma goldenExp_of_fst_zero {p : ℝ × ℝ} (hp : p.1 = 0) (dy : ℝ) :
    goldenExp p (0, dy) = (0, p.2 + dy) := by
  rw [goldenExp_def]; simp [hp]

private lemma curve_fst_ne_zero_of_vx_zero {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : v.1 = 0) (hv2 : 0 < v.2) (t₀ : ℝ) :
    (curve t₀).1 ≠ 0 := by
  intro hx0
  have hT : 0 < 2 / v.2 := div_pos zero_lt_two hv2
  have hx_all : ∀ t ∈ Set.Icc t₀ (t₀ + 2 / v.2), (curve t).1 = 0 := fun t ht ↦ by
    rw [const_of_locally_const_on_Icc (by linarith) (fun u ↦ (curve u).1) (fun u _ ↦ by
      obtain ⟨δ, hδ, hloc⟩ := hc.2.2.2 u
      refine ⟨δ, hδ, fun s _ hst ↦ ?_⟩
      have hcur := hloc (s - u) hst; rw [add_sub_cancel, hv1, mul_zero] at hcur
      rw [hcur, goldenExp_fst_zero]) t ht, hx0]
  have hy_all : (curve (t₀ + 2 / v.2)).2 - (t₀ + 2 / v.2) * v.2 = (curve t₀).2 - t₀ * v.2 :=
    const_of_locally_const_on_Icc (by linarith) (fun u ↦ (curve u).2 - u * v.2) (fun u hu ↦ by
      obtain ⟨δ, hδ, hloc⟩ := hc.2.2.2 u
      refine ⟨δ, hδ, fun s _ hst ↦ ?_⟩
      have hcur := hloc (s - u) hst; rw [add_sub_cancel, hv1, mul_zero] at hcur
      rw [hcur, goldenExp_of_fst_zero (hx_all u hu)]; ring) (t₀ + 2 / v.2) ⟨by linarith, le_rfl⟩
  have hb := goldenLDomain_bounds (hc.1 (t₀ + 2 / v.2)).1
  have hb0 := goldenLDomain_bounds (hc.1 t₀).1
  have hmul : 2 / v.2 * v.2 = 2 := div_mul_cancel₀ 2 (ne_of_gt hv2)
  linarith [phi_lt_two]

private lemma curve_vx_pos_of_fst_zero {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) (t : ℝ)
    (hx0 : (curve t).1 = 0) : 0 < v.1 :=
  lt_of_le_of_ne hv1 fun h ↦ curve_fst_ne_zero_of_vx_zero hc h.symm hv2 t hx0

private lemma goldenExp_of_neg_jump {p v : ℝ × ℝ} (hp : p ∈ GoldenLRegular)
    (hv2 : 0 < v.2) (hx : p.1 = 0 → 0 < v.1) {h : ℝ} (hh : h < 0) :
    goldenExp p (h * v.1, h * v.2) =
      (p.1 + (goldenJumpVec p).1 + h * v.1, p.2 + (goldenJumpVec p).2 + h * v.2) := by
  rcases mem_goldenLRegular_cases hp with hint | ⟨hx0, hy1, _⟩ | ⟨hx0, _, hy1⟩ |
      ⟨hx1, _, hy0⟩ | ⟨hx0, hx1, hy0⟩
  · rw [mem_goldenLInterior_iff] at hint
    simp [goldenExp_def, goldenJumpVec, ne_of_gt hint.1, ne_of_gt hint.2.2.1]
  · simp [goldenExp_def, goldenJumpVec, hx0, hy1, show ¬ 0 ≤ h * v.1 by nlinarith [hx hx0]]
  · simp [goldenExp_def, goldenJumpVec, hx0, not_lt.mpr (le_of_lt hy1),
      show ¬ 0 ≤ h * v.1 by nlinarith [hx hx0]]
  · simp [goldenExp_def, goldenJumpVec, show p.1 ≠ 0 by linarith, hy0, hx1,
      show ¬ 0 ≤ h * v.2 by nlinarith]
  · simp [goldenExp_def, goldenJumpVec, ne_of_gt hx0, hy0, not_lt.mpr (le_of_lt hx1),
      show ¬ 0 ≤ h * v.2 by nlinarith]

private lemma geodesic_linear_on_gap {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) {a b : ℝ} (hab : a < b)
    (hint : ∀ t, a < t → t < b → curve t ∈ GoldenLInterior) :
    (∀ t, a ≤ t → t < b →
      curve t = ((curve a).1 + (t - a) * v.1, (curve a).2 + (t - a) * v.2)) ∧
    ((curve a).1 + (b - a) * v.1, (curve a).2 + (b - a) * v.2) =
      ((curve b).1 + (goldenJumpVec (curve b)).1, (curve b).2 + (goldenJumpVec (curve b)).2) := by
  have hseg : ∀ t, a ≤ t → t < b →
      curve t = ((curve a).1 + (t - a) * v.1, (curve a).2 + (t - a) * v.2) := fun t₁ ha1 h1b ↦ by
    have hG := const_of_locally_const_on_Icc ha1
      (fun u ↦ ((curve u).1 - u * v.1, (curve u).2 - u * v.2)) (fun u hu ↦ by
        obtain ⟨δ, hδ, hloc⟩ := hc.2.2.2 u
        refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
        have hcur := hloc (s - u) hst; rw [add_sub_cancel] at hcur
        rcases eq_or_lt_of_le hu.1 with rfl | hau
        · rw [goldenExp_of_nonneg (mul_nonneg (by linarith [hs.1]) hv1)
            (mul_nonneg (by linarith [hs.1]) (le_of_lt hv2))] at hcur
          ext <;> simp only [hcur] <;> ring
        · rw [goldenExp_of_interior (hint u hau (lt_of_le_of_lt hu.2 h1b))] at hcur
          ext <;> simp only [hcur] <;> ring) t₁ ⟨ha1, le_rfl⟩
    ext <;> linarith [congrArg Prod.fst hG, congrArg Prod.snd hG]
  refine ⟨hseg, ?_⟩
  obtain ⟨δ, hδ, hloc⟩ := hc.2.2.2 b
  let h : ℝ := -(min δ (b - a) / 2)
  have hm : 0 < min δ (b - a) := lt_min hδ (by linarith)
  have hh_neg : h < 0 := by dsimp [h]; linarith
  have hh_abs : |h| < δ := by rw [abs_of_neg hh_neg]; dsimp [h]; linarith [min_le_left δ (b - a)]
  have h1 := hloc h hh_abs
  rw [goldenExp_of_neg_jump (hc.1 b) hv2 (curve_vx_pos_of_fst_zero hc hv1 hv2 b) hh_neg] at h1
  have h2 := hseg (b + h) (by dsimp [h]; linarith [min_le_right δ (b - a)]) (by linarith)
  rw [h1] at h2; ext <;> linarith [congrArg Prod.fst h2, congrArg Prod.snd h2]

private lemma goldenLInterior_ball {p : ℝ × ℝ} (hp : p ∈ GoldenLInterior) :
    ∃ ε > 0, ∀ w : ℝ × ℝ, |w.1| < ε → |w.2| < ε → (p.1 + w.1, p.2 + w.2) ∈ GoldenLInterior := by
  have hbox : ∀ {a b : ℝ}, 0 < p.1 → p.1 < a → 0 < p.2 → p.2 < b →
      ∃ ε > 0, ∀ w : ℝ × ℝ, |w.1| < ε → |w.2| < ε →
        0 < p.1 + w.1 ∧ p.1 + w.1 < a ∧ 0 < p.2 + w.2 ∧ p.2 + w.2 < b :=
    fun {a b} h1 h2 h3 h4 ↦ ⟨min (min p.1 (a - p.1)) (min p.2 (b - p.2)), by positivity,
      fun w hw1 hw2 ↦ by
        rw [abs_lt] at hw1 hw2
        have m1 := min_le_left (min p.1 (a - p.1)) (min p.2 (b - p.2))
        have m2 := min_le_right (min p.1 (a - p.1)) (min p.2 (b - p.2))
        exact ⟨by linarith [min_le_left p.1 (a - p.1)], by linarith [min_le_right p.1 (a - p.1)],
          by linarith [min_le_left p.2 (b - p.2)], by linarith [min_le_right p.2 (b - p.2)]⟩⟩
  rcases hp with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · obtain ⟨ε, hε, h⟩ := hbox h1 h2 h3 h4; exact ⟨ε, hε, fun w h1 h2 ↦ Or.inl (h w h1 h2)⟩
  · obtain ⟨ε, hε, h⟩ := hbox h1 h2 h3 h4; exact ⟨ε, hε, fun w h1 h2 ↦ Or.inr (h w h1 h2)⟩

private lemma goldenExp_punctured_interior {p v : ℝ × ℝ} (hp : p ∈ GoldenLRegular)
    (hv2 : 0 < v.2) (hx : p.1 = 0 → 0 < v.1) :
    ∃ ε > 0, ∀ h : ℝ, 0 < |h| → |h * v.1| < ε → |h * v.2| < ε →
      goldenExp p (h * v.1, h * v.2) ∈ GoldenLInterior := by
  have hφ1 := phi_gt_one
  have hstep : ∀ {c d a b y : ℝ}, 1 / 2 < c → 0 < d → a < y → y < b →
      ∃ ε > 0, ∀ h dy : ℝ, 0 < |h| → |h * d| < ε → |dy| < ε →
        0 < (if 0 ≤ h * d then h * d else c + h * d) ∧
        (if 0 ≤ h * d then h * d else c + h * d) < c ∧ a < y + dy ∧ y + dy < b :=
    fun {c d a b y} hc hd ha hb ↦ ⟨min (min (y - a) (b - y)) (1 / 2), by positivity,
      fun h dy hne h1 h2 ↦ by
        rw [abs_lt] at h1 h2
        have m1 := min_le_left (min (y - a) (b - y)) (1 / 2)
        have m2 := min_le_right (min (y - a) (b - y)) (1 / 2)
        have a1 := min_le_left (y - a) (b - y); have a2 := min_le_right (y - a) (b - y)
        rcases lt_or_gt_of_ne (abs_pos.mp hne) with hn | hp'
        · simp only [show ¬ 0 ≤ h * d by nlinarith, ↓reduceIte]
          exact ⟨by linarith, by nlinarith, by linarith, by linarith⟩
        · simp only [show 0 ≤ h * d by nlinarith, ↓reduceIte]
          exact ⟨by nlinarith, by linarith, by linarith, by linarith⟩⟩
  rcases mem_goldenLRegular_cases hp with hint | ⟨hx0, hy1, hyφ⟩ | ⟨hx0, hy0, hy1⟩ |
      ⟨hx1, hxφ, hy0⟩ | ⟨hx0, hx1, hy0⟩
  · obtain ⟨ε, hε, hbox⟩ := goldenLInterior_ball hint
    exact ⟨ε, hε, fun h _ h1 h2 ↦ by rw [goldenExp_of_interior hint]; exact hbox _ h1 h2⟩
  · obtain ⟨ε, hε, hs⟩ := hstep (c := 1) (by norm_num) (hx hx0) hy1 hyφ
    refine ⟨ε, hε, fun h hne h1 h2 ↦ ?_⟩
    obtain ⟨a, b, c, d⟩ := hs h (h * v.2) hne h1 h2
    simp only [goldenExp_def, hx0, hy1, ↓reduceIte]
    split_ifs at a b ⊢ <;> exact Or.inl ⟨a, b, by linarith, d⟩
  · obtain ⟨ε, hε, hs⟩ := hstep (c := Real.goldenRatio) (by linarith) (hx hx0) hy0 hy1
    refine ⟨ε, hε, fun h hne h1 h2 ↦ ?_⟩
    obtain ⟨a, b, c, d⟩ := hs h (h * v.2) hne h1 h2
    simp only [goldenExp_def, hx0, not_lt.mpr (le_of_lt hy1), ↓reduceIte]
    split_ifs at a b ⊢ <;> exact Or.inr ⟨a, b, c, d⟩
  · obtain ⟨ε, hε, hs⟩ := hstep (c := 1) (by norm_num) hv2 hx1 hxφ
    refine ⟨ε, hε, fun h hne h1 h2 ↦ ?_⟩
    obtain ⟨a, b, c, d⟩ := hs h (h * v.1) hne h2 h1
    simp only [goldenExp_def, show p.1 ≠ 0 by linarith, hy0, hx1, ↓reduceIte]
    split_ifs at a b ⊢ <;> exact Or.inr ⟨by linarith, d, a, b⟩
  · obtain ⟨ε, hε, hs⟩ := hstep (c := Real.goldenRatio) (by linarith) hv2 hx0 hx1
    refine ⟨ε, hε, fun h hne h1 h2 ↦ ?_⟩
    obtain ⟨a, b, c, d⟩ := hs h (h * v.1) hne h2 h1
    simp only [goldenExp_def, ne_of_gt hx0, hy0, not_lt.mpr (le_of_lt hx1), ↓reduceIte]
    split_ifs at a b ⊢ <;> exact Or.inl ⟨c, d, a, b⟩

private lemma geodesic_isolated_boundary {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) (t : ℝ) :
    ∃ δ > 0, (∀ h, |h| < δ → curve (t + h) = goldenExp (curve t) (h * v.1, h * v.2)) ∧
      (∀ h, 0 < |h| → |h| < δ → curve (t + h) ∈ GoldenLInterior) := by
  obtain ⟨δ₀, hδ₀, hloc⟩ := hc.2.2.2 t
  obtain ⟨ε, hε, hpunc⟩ :=
    goldenExp_punctured_interior (hc.1 t) hv2 (curve_vx_pos_of_fst_zero hc hv1 hv2 t)
  set M := v.1 + v.2 + 1
  have hM : 0 < M := by positivity
  refine ⟨min δ₀ (ε / M), by positivity,
    fun h hh ↦ hloc h (lt_of_lt_of_le hh (min_le_left _ _)), fun h hne hh ↦ ?_⟩
  have hhε : |h| * M < ε := (lt_div_iff₀ hM).mp (lt_of_lt_of_le hh (min_le_right _ _))
  rw [hloc h (lt_of_lt_of_le hh (min_le_left _ _))]
  exact hpunc h hne (by rw [abs_mul, abs_of_nonneg hv1]; nlinarith [abs_nonneg h])
    (by rw [abs_mul, abs_of_pos hv2]; nlinarith [abs_nonneg h])

private lemma finite_boundary_crossings_Icc {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) :
    {t ∈ Set.Icc (0 : ℝ) 1 | curve t ∉ GoldenLInterior}.Finite := by
  choose δ hδ_pos _ hδ_int using fun t : ℝ ↦ geodesic_isolated_boundary hc hv1 hv2 t
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t ↦ Set.Ioo (t - δ t) (t + δ t))
    (fun _ ↦ isOpen_Ioo) fun t _ ↦
      Set.mem_iUnion.mpr ⟨t, by linarith [hδ_pos t], by linarith [hδ_pos t]⟩
  refine F.finite_toSet.subset fun s hs ↦ ?_
  have hsF := hF hs.1; simp only [Set.mem_iUnion] at hsF
  obtain ⟨t, htF, hst1, hst2⟩ := hsF
  by_contra hne
  have hin := hδ_int t (s - t) (abs_pos.mpr (sub_ne_zero.mpr (fun h ↦ hne (h ▸ htF))))
    (by rw [abs_lt]; constructor <;> linarith)
  rw [add_sub_cancel] at hin; exact hs.2 hin

/-- A unit-velocity geodesic with first-quadrant velocity `(v_x ≥ 0, v_y > 0)` crosses the outer
boundary of the Golden L only finitely many times in `[0, 1)`. -/
theorem finite_boundary_crossings {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) :
    {t ∈ Set.Ico (0 : ℝ) 1 | curve t ∉ GoldenLInterior}.Finite :=
  (finite_boundary_crossings_Icc hc hv1 hv2).subset fun _ ⟨ht, h⟩ ↦ ⟨⟨ht.1, le_of_lt ht.2⟩, h⟩

/-- The finite set of outer-boundary crossing times of `curve` in `[0, 1)`. -/
noncomputable def crossingFinset {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) : Finset ℝ :=
  (finite_boundary_crossings hc hv1 hv2).toFinset

/-- Membership characterization of `crossingFinset`. -/
theorem mem_crossingFinset {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) {t : ℝ} :
    t ∈ crossingFinset hc hv1 hv2 ↔ t ∈ Set.Ico (0 : ℝ) 1 ∧ curve t ∉ GoldenLInterior :=
  Set.Finite.mem_toFinset _

/-- Cyclic successor `k ↦ (k + 1) mod ℓ` on `Fin ℓ` for `0 < ℓ`. -/
def cycNext {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) : Fin ℓ :=
  ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩

/-- Unfolding identity for `cycNext`. -/
theorem cycNext_def {ℓ : ℕ} (hℓ : 0 < ℓ) (k : Fin ℓ) :
    cycNext hℓ k = ⟨(k.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := rfl

/-- `cycNext hℓ` is a bijection on `Fin ℓ`. -/
theorem cycNext_bijective {ℓ : ℕ} (hℓ : 0 < ℓ) : Function.Bijective (cycNext hℓ) := by
  refine Finite.injective_iff_bijective.mp fun i j h ↦ ?_
  have hm : (i.1 + 1) % ℓ = (j.1 + 1) % ℓ := congrArg Fin.val h
  rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr i.2) with hi | hi <;>
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr j.2) with hj | hj
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm; exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt hi, hj, Nat.mod_self] at hm; omega
  · rw [hi, Nat.mod_self, Nat.mod_eq_of_lt hj] at hm; omega
  · exact Fin.ext (by omega)

private lemma crossingFinset_pos {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) :
    0 < (crossingFinset hc hv1 hv2).card := by
  by_contra h0
  have hemp : crossingFinset hc hv1 hv2 = ∅ := Finset.card_eq_zero.mp (by omega)
  have hint : ∀ t, 0 ≤ t → t < 1 → curve t ∈ GoldenLInterior := fun t h0t ht1 ↦ by
    by_contra hnot
    have hmem : t ∈ crossingFinset hc hv1 hv2 :=
      (mem_crossingFinset hc hv1 hv2).mpr ⟨⟨h0t, ht1⟩, hnot⟩
    rw [hemp] at hmem; exact Finset.notMem_empty t hmem
  have hgap := (geodesic_linear_on_gap hc hv1 hv2 zero_lt_one
    fun t h1 h2 ↦ hint t (le_of_lt h1) h2).2
  have hc1 : curve 1 = curve 0 := by simpa using hc.2.1 0
  have hc0 := (mem_goldenLInterior_iff _).mp (hint 0 le_rfl zero_lt_one)
  have hj : goldenJumpVec (curve 0) = (0, 0) := by
    simp [goldenJumpVec, ne_of_gt hc0.1, ne_of_gt hc0.2.2.1]
  rw [hc1, hj] at hgap; linarith [congrArg Prod.snd hgap]

private def gapNext {ℓ : ℕ} (hℓ : 0 < ℓ) (emb : Fin ℓ ↪o ℝ) (k : Fin ℓ) : ℝ :=
  if h : k.1 + 1 < ℓ then emb ⟨k.1 + 1, h⟩ else emb ⟨0, hℓ⟩ + 1

private lemma sum_gapNext_sub {ℓ : ℕ} (hℓ : 0 < ℓ) (emb : Fin ℓ ↪o ℝ) :
    (∑ k : Fin ℓ, (gapNext hℓ emb k - emb k)) = 1 := by
  have hcy : (∑ k : Fin ℓ, emb (cycNext hℓ k)) = ∑ k : Fin ℓ, emb k :=
    Equiv.sum_comp (Equiv.ofBijective _ (cycNext_bijective hℓ)) emb
  let last : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ zero_lt_one⟩
  have hdiff : ∀ k : Fin ℓ, gapNext hℓ emb k =
      emb (cycNext hℓ k) + if k = last then (1 : ℝ) else 0 := fun k ↦ by
    unfold gapNext cycNext
    rcases lt_or_eq_of_le (Nat.add_one_le_iff.mpr k.2) with h | h
    · have hne : k ≠ last := fun heq ↦ by have := congrArg Fin.val heq; dsimp [last] at this; omega
      simp only [h, hne, ↓reduceDIte, ↓reduceIte, add_zero]
      exact congrArg emb (Fin.ext (Nat.mod_eq_of_lt h).symm)
    · have heq : k = last := Fin.ext (by dsimp [last]; omega)
      have hnl : ¬ k.1 + 1 < ℓ := by omega
      rw [dite_eq_right (fun h' ↦ absurd h' hnl)]; simp only [heq, ↓reduceIte]
      have hfin : (⟨0, hℓ⟩ : Fin ℓ) = ⟨(last.1 + 1) % ℓ, Nat.mod_lt _ hℓ⟩ :=
        Fin.ext (by dsimp only [last]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self])
      rw [hfin]
  simp_rw [hdiff, add_sub_right_comm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcy,
    sub_self, zero_add]
  rw [Finset.sum_ite_eq' Finset.univ last (fun _ ↦ (1 : ℝ))]; simp

private lemma sum_over_orderEmb (S : Finset ℝ) (f : ℝ → ℝ) :
    (∑ k : Fin S.card, f (S.orderEmbOfFin rfl k)) = ∑ s ∈ S, f s :=
  Finset.sum_bij (fun k _ ↦ S.orderEmbOfFin rfl k)
    (fun k _ ↦ S.orderEmbOfFin_mem rfl k)
    (fun _ _ _ _ h ↦ (S.orderEmbOfFin rfl).injective h)
    (fun s hs ↦ by
      have : s ∈ Set.range (S.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hs
      obtain ⟨k, hk⟩ := this; exact ⟨k, Finset.mem_univ _, hk⟩)
    (fun _ _ ↦ rfl)

private lemma crossingEmb_gap {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2)
    (k : Fin (crossingFinset hc hv1 hv2).card) :
    let hℓ := crossingFinset_pos hc hv1 hv2
    let emb := (crossingFinset hc hv1 hv2).orderEmbOfFin rfl
    emb k < gapNext hℓ emb k ∧
    curve (gapNext hℓ emb k) = curve (emb (cycNext hℓ k)) ∧
    (∀ t, emb k < t → t < gapNext hℓ emb k → curve t ∈ GoldenLInterior) := by
  dsimp only
  set hℓ := crossingFinset_pos hc hv1 hv2
  set emb := (crossingFinset hc hv1 hv2).orderEmbOfFin rfl
  have hmem : ∀ j : Fin (crossingFinset hc hv1 hv2).card,
      emb j ∈ Set.Ico (0 : ℝ) 1 ∧ curve (emb j) ∉ GoldenLInterior :=
    fun j ↦ (mem_crossingFinset hc hv1 hv2).mp ((crossingFinset hc hv1 hv2).orderEmbOfFin_mem rfl j)
  refine ⟨?_, ?_, ?_⟩
  · unfold gapNext; split_ifs with h
    · exact emb.strictMono (Nat.lt_succ_self k.1)
    · linarith [(hmem k).1.2, (hmem ⟨0, hℓ⟩).1.1]
  · unfold gapNext cycNext; split_ifs with h
    · exact congrArg (fun j ↦ curve (emb j)) (Fin.ext (Nat.mod_eq_of_lt h).symm)
    · rw [hc.2.1]
      exact congrArg (fun j ↦ curve (emb j))
        (Fin.ext (by dsimp only; rw [show k.1 + 1 = (crossingFinset hc hv1 hv2).card by omega,
          Nat.mod_self]))
  · intro t h1 h2; by_contra hnot
    by_cases ht1 : t < 1
    · have htS : t ∈ crossingFinset hc hv1 hv2 := (mem_crossingFinset hc hv1 hv2).mpr
        ⟨⟨le_trans (hmem k).1.1 (le_of_lt h1), ht1⟩, hnot⟩
      have hrg : t ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact htS
      obtain ⟨j, rfl⟩ := hrg
      have hkj : k < j := emb.strictMono.lt_iff_lt.mp h1
      have hsucc : k.1 + 1 < (crossingFinset hc hv1 hv2).card :=
        lt_of_le_of_lt (Nat.add_one_le_iff.mpr hkj) j.2
      have h2' : emb j < emb ⟨k.1 + 1, hsucc⟩ := by simpa [gapNext, hsucc] using h2
      have hlt : j.1 < k.1 + 1 := emb.strictMono.lt_iff_lt.mp h2'
      omega
    · have hnot_lt : ¬ k.1 + 1 < (crossingFinset hc hv1 hv2).card := fun h ↦ by
        have h2' : t < emb ⟨k.1 + 1, h⟩ := by simpa [gapNext, h] using h2
        linarith [(hmem ⟨k.1 + 1, h⟩).1.2]
      have h2' : t < emb ⟨0, hℓ⟩ + 1 := by simpa [gapNext, hnot_lt] using h2
      have htS : t - 1 ∈ crossingFinset hc hv1 hv2 := (mem_crossingFinset hc hv1 hv2).mpr
        ⟨⟨by linarith, by linarith [(hmem ⟨0, hℓ⟩).1.2]⟩, by
          have : curve (t - 1) = curve t := by rw [← hc.2.1 (t - 1), sub_add_cancel]
          rwa [this]⟩
      have hrg : t - 1 ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact htS
      obtain ⟨j, hj⟩ := hrg
      have : emb j < emb ⟨0, hℓ⟩ := by linarith
      exact Nat.not_lt_zero j.1 (emb.strictMono.lt_iff_lt.mp this)

/-- The sum of boundary-identification jump vectors over `crossingFinset` equals `v`. -/
theorem sum_goldenJumpVec_eq_velocity {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) :
    (∑ s ∈ crossingFinset hc hv1 hv2, (goldenJumpVec (curve s)).1) = v.1 ∧
    (∑ s ∈ crossingFinset hc hv1 hv2, (goldenJumpVec (curve s)).2) = v.2 := by
  set hℓ := crossingFinset_pos hc hv1 hv2
  set emb := (crossingFinset hc hv1 hv2).orderEmbOfFin rfl
  let cyc := Equiv.ofBijective _ (cycNext_bijective hℓ)
  have hlin : ∀ k : Fin (crossingFinset hc hv1 hv2).card,
      ((curve (emb k)).1 + (gapNext hℓ emb k - emb k) * v.1,
       (curve (emb k)).2 + (gapNext hℓ emb k - emb k) * v.2) =
      ((curve (emb (cyc k))).1 + (goldenJumpVec (curve (emb (cyc k)))).1,
       (curve (emb (cyc k))).2 + (goldenJumpVec (curve (emb (cyc k)))).2) := fun k ↦ by
    obtain ⟨hlt, hceq, hint⟩ := crossingEmb_gap hc hv1 hv2 k
    simpa [cyc, hceq] using (geodesic_linear_on_gap hc hv1 hv2 hlt hint).2
  have hsum : ∀ (proj : ℝ × ℝ → ℝ),
      (∀ k, proj (curve (emb k)) + (gapNext hℓ emb k - emb k) * proj v =
            proj (curve (emb (cyc k))) + proj (goldenJumpVec (curve (emb (cyc k))))) →
      (∑ s ∈ crossingFinset hc hv1 hv2, proj (goldenJumpVec (curve s))) = proj v := fun proj h ↦ by
    have heq := Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ h k
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at heq
    rw [sum_gapNext_sub hℓ emb, one_mul, Equiv.sum_comp cyc (fun k ↦ proj (curve (emb k))),
      Equiv.sum_comp cyc (fun k ↦ proj (goldenJumpVec (curve (emb k)))),
      sum_over_orderEmb (crossingFinset hc hv1 hv2) (fun s ↦ proj (goldenJumpVec (curve s)))] at heq
    linarith
  exact ⟨hsum Prod.fst fun k ↦ congrArg Prod.fst (hlin k),
    hsum Prod.snd fun k ↦ congrArg Prod.snd (hlin k)⟩

/-- Exact outer-boundary crossing counts for a unit-velocity geodesic of velocity
`(a + b φ, c + d φ)` (`a, b, c, d : ℕ`, `c + d φ > 0`): the crossings of `EF ↔ BA`, `DG ↔ OB`,
`EG ↔ CD`, and `AF ↔ OC` occur exactly `a`, `b`, `c`, and `d` times respectively. -/
theorem crossingCounts_eq_orbitVec {a b c d : ℕ} {curve : ℝ → ℝ × ℝ}
    (hv1 : 0 ≤ goldenToReal ⟨(a : ℤ), (b : ℤ)⟩)
    (hv2 : 0 < goldenToReal ⟨(c : ℤ), (d : ℤ)⟩)
    (hc : IsUnitVelocityGeodesic
      (goldenToReal ⟨(a : ℤ), (b : ℤ)⟩, goldenToReal ⟨(c : ℤ), (d : ℤ)⟩) curve) :
    let S := crossingFinset hc hv1 hv2
    (S.filter (fun t ↦ (curve t).1 = 0 ∧ 1 < (curve t).2)).card = a ∧
    (S.filter (fun t ↦ (curve t).1 = 0 ∧ (curve t).2 < 1)).card = b ∧
    (S.filter (fun t ↦ 1 < (curve t).1 ∧ (curve t).2 = 0)).card = c ∧
    (S.filter (fun t ↦ (curve t).1 < 1 ∧ (curve t).2 = 0)).card = d ∧
    S.card = a + b + c + d := by
  set S := crossingFinset hc hv1 hv2
  obtain ⟨hsum1, hsum2⟩ := sum_goldenJumpVec_eq_velocity hc hv1 hv2
  have hpt : ∀ s ∈ S,
      (goldenJumpVec (curve s)).1 =
        (if (curve s).1 = 0 ∧ 1 < (curve s).2 then (1 : ℝ) else 0) +
        (if (curve s).1 = 0 ∧ (curve s).2 < 1 then Real.goldenRatio else 0) ∧
      (goldenJumpVec (curve s)).2 =
        (if 1 < (curve s).1 ∧ (curve s).2 = 0 then (1 : ℝ) else 0) +
        (if (curve s).1 < 1 ∧ (curve s).2 = 0 then Real.goldenRatio else 0) ∧
      (1 : ℕ) =
        (if (curve s).1 = 0 ∧ 1 < (curve s).2 then 1 else 0) +
        (if (curve s).1 = 0 ∧ (curve s).2 < 1 then 1 else 0) +
        (if 1 < (curve s).1 ∧ (curve s).2 = 0 then 1 else 0) +
        (if (curve s).1 < 1 ∧ (curve s).2 = 0 then 1 else 0) := fun s hs ↦ by
    have hnot := ((mem_crossingFinset hc hv1 hv2).mp hs).2
    rcases mem_goldenLRegular_cases (hc.1 s) with h | ⟨h1, h2, _⟩ | ⟨h1, h0, h2⟩ |
        ⟨h1, _, h2⟩ | ⟨h0, h1, h2⟩
    · exact (hnot h).elim
    · simp [goldenJumpVec, h1, h2, not_lt.mpr (le_of_lt h2), show (curve s).2 ≠ 0 by linarith]
    · simp [goldenJumpVec, h1, h2, not_lt.mpr (le_of_lt h2), ne_of_gt h0]
    · simp [goldenJumpVec, h1, h2, not_lt.mpr (le_of_lt h1), show (curve s).1 ≠ 0 by linarith]
    · simp [goldenJumpVec, h1, h2, not_lt.mpr (le_of_lt h1), ne_of_gt h0]
  have h1 := Finset.sum_congr rfl fun s hs ↦ (hpt s hs).1
  have h2 := Finset.sum_congr rfl fun s hs ↦ (hpt s hs).2.1
  have h3 := Finset.sum_congr rfl fun s hs ↦ (hpt s hs).2.2
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2 h3
  have hab : (⟨((S.filter fun t ↦ (curve t).1 = 0 ∧ 1 < (curve t).2).card : ℤ),
      ((S.filter fun t ↦ (curve t).1 = 0 ∧ (curve t).2 < 1).card : ℤ)⟩ : GoldenInt) =
      ⟨(a : ℤ), (b : ℤ)⟩ := goldenToReal_injective (by
    rw [goldenToReal_mk, Int.cast_natCast, Int.cast_natCast, ← h1]; exact hsum1)
  have hcd : (⟨((S.filter fun t ↦ 1 < (curve t).1 ∧ (curve t).2 = 0).card : ℤ),
      ((S.filter fun t ↦ (curve t).1 < 1 ∧ (curve t).2 = 0).card : ℤ)⟩ : GoldenInt) =
      ⟨(c : ℤ), (d : ℤ)⟩ := goldenToReal_injective (by
    rw [goldenToReal_mk, Int.cast_natCast, Int.cast_natCast, ← h2]; exact hsum2)
  have ha : (S.filter fun t ↦ (curve t).1 = 0 ∧ 1 < (curve t).2).card = a := by
    injection hab with h _; exact Int.ofNat.inj h
  have hb : (S.filter fun t ↦ (curve t).1 = 0 ∧ (curve t).2 < 1).card = b := by
    injection hab with _ h; exact Int.ofNat.inj h
  have hc' : (S.filter fun t ↦ 1 < (curve t).1 ∧ (curve t).2 = 0).card = c := by
    injection hcd with h _; exact Int.ofNat.inj h
  have hd : (S.filter fun t ↦ (curve t).1 < 1 ∧ (curve t).2 = 0).card = d := by
    injection hcd with _ h; exact Int.ofNat.inj h
  rw [ha, hb, hc', hd] at h3
  exact ⟨ha, hb, hc', hd, h3⟩

/-! ### Section 2: Sheared double pentagon and primitive excursion sequence -/

/-- The five open edges of the sheared right pentagon `P_R` (`C=(1,0), D=(φ,0), E=(1,1),
A=(0,φ), B=(0,1)`) indexed counterclockwise: `0 ↦ CD`, `1 ↦ DE`, `2 ↦ EA`, `3 ↦ AB`, `4 ↦ BC`. -/
def ShearedPentagonEdge (e : Fin 5) : Set (ℝ × ℝ) :=
  match e with
  | 0 => {p | 1 < p.1 ∧ p.1 < Real.goldenRatio ∧ p.2 = 0}
  | 1 => {p | 0 < p.2 ∧ p.2 < 1 ∧ p.1 + (Real.goldenRatio - 1) * p.2 = Real.goldenRatio}
  | 2 => {p | 0 < p.1 ∧ p.1 < 1 ∧ (Real.goldenRatio - 1) * p.1 + p.2 = Real.goldenRatio}
  | 3 => {p | p.1 = 0 ∧ 1 < p.2 ∧ p.2 < Real.goldenRatio}
  | 4 => {p | 0 < p.1 ∧ p.1 < 1 ∧ p.1 + p.2 = 1}

/-- Unfolding identity for `ShearedPentagonEdge`. -/
theorem shearedPentagonEdge_def (e : Fin 5) :
    ShearedPentagonEdge e =
      match e with
      | 0 => {p | 1 < p.1 ∧ p.1 < Real.goldenRatio ∧ p.2 = 0}
      | 1 => {p | 0 < p.2 ∧ p.2 < 1 ∧ p.1 + (Real.goldenRatio - 1) * p.2 = Real.goldenRatio}
      | 2 => {p | 0 < p.1 ∧ p.1 < 1 ∧ (Real.goldenRatio - 1) * p.1 + p.2 = Real.goldenRatio}
      | 3 => {p | p.1 = 0 ∧ 1 < p.2 ∧ p.2 < Real.goldenRatio}
      | 4 => {p | 0 < p.1 ∧ p.1 < 1 ∧ p.1 + p.2 = 1} := rfl

/-- The open interior of the sheared right pentagon `P_R`. -/
def ShearedPentagonRInterior : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ 1 < p.1 + p.2 ∧
       p.1 + (Real.goldenRatio - 1) * p.2 < Real.goldenRatio ∧
       (Real.goldenRatio - 1) * p.1 + p.2 < Real.goldenRatio}

/-- The open interior of the sheared left pentagon `P_L = (1, 1) - P_R`. -/
def ShearedPentagonLInterior : Set (ℝ × ℝ) :=
  {p | (1 - p.1, 1 - p.2) ∈ ShearedPentagonRInterior}

/-- Translation vector identifying open edge `e` of `P_R` with the parallel open edge of `P_L`:
`CD ↦ (-φ, 1)`, `DE ↦ (-φ, 0)`, `EA ↦ (0, -φ)`, `AB ↦ (1, -φ)`, `BC ↦ (0, 0)`. -/
noncomputable def shearedPLShift (e : Fin 5) : ℝ × ℝ :=
  match e with
  | 0 => (-Real.goldenRatio, 1) | 1 => (-Real.goldenRatio, 0) | 2 => (0, -Real.goldenRatio)
  | 3 => (1, -Real.goldenRatio) | 4 => (0, 0)

/-- Unfolding identity for `shearedPLShift`. -/
theorem shearedPLShift_def (e : Fin 5) :
    shearedPLShift e =
      match e with
      | 0 => (-Real.goldenRatio, 1) | 1 => (-Real.goldenRatio, 0) | 2 => (0, -Real.goldenRatio)
      | 3 => (1, -Real.goldenRatio) | 4 => (0, 0) := rfl

private lemma phi_edge_dual {x y : ℝ} (h1 : y < 1)
    (heq : x + (Real.goldenRatio - 1) * y = Real.goldenRatio) :
    (Real.goldenRatio - 1) * x + y < Real.goldenRatio := by
  have hq : (Real.goldenRatio - 1) * (Real.goldenRatio - 1) = 2 - Real.goldenRatio := by
    nlinarith [Real.goldenRatio_sq]
  rw [show x = Real.goldenRatio - (Real.goldenRatio - 1) * y by linarith, mul_sub, ← mul_assoc,
    hq, mul_comm (Real.goldenRatio - 1) Real.goldenRatio, phi_mul_sub_one]
  nlinarith [phi_gt_one]

private lemma shearedPentagonEdge_bounds {e : Fin 5} {p : ℝ × ℝ}
    (hp : p ∈ ShearedPentagonEdge e) :
    0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 1 ≤ p.1 + p.2 ∧
    p.1 + (Real.goldenRatio - 1) * p.2 ≤ Real.goldenRatio ∧
    (Real.goldenRatio - 1) * p.1 + p.2 ≤ Real.goldenRatio ∧
    (e ≠ 3 → 0 < p.1) ∧ (e ≠ 0 → 0 < p.2) ∧ (e ≠ 4 → 1 < p.1 + p.2) ∧
    (e ≠ 1 → p.1 + (Real.goldenRatio - 1) * p.2 < Real.goldenRatio) ∧
    (e ≠ 2 → (Real.goldenRatio - 1) * p.1 + p.2 < Real.goldenRatio) := by
  have hφ1 := phi_gt_one; have hφ2 := phi_lt_two; have hφsq := Real.goldenRatio_sq
  fin_cases e <;> rcases hp with ⟨h1, h2, h3⟩
  · refine ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, fun _ ↦ by linarith,
      fun h ↦ absurd rfl h, fun _ ↦ by linarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  · have hd := phi_edge_dual h2 h3
    refine ⟨by nlinarith, by linarith, by nlinarith, by linarith, by linarith,
      fun _ ↦ by nlinarith, fun _ ↦ h1, fun _ ↦ by nlinarith, fun h ↦ absurd rfl h, fun _ ↦ hd⟩
  · have hd := phi_edge_dual h2 (by linarith)
    refine ⟨by linarith, by nlinarith, by nlinarith, by linarith, by linarith, fun _ ↦ h1,
      fun _ ↦ by nlinarith, fun _ ↦ by nlinarith, fun _ ↦ by linarith, fun h ↦ absurd rfl h⟩
  · refine ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, fun h ↦ absurd rfl h,
      fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩
  · refine ⟨by linarith, by linarith, by linarith, by nlinarith, by nlinarith, fun _ ↦ h1,
      fun _ ↦ by linarith, fun h ↦ absurd rfl h, fun _ ↦ by nlinarith, fun _ ↦ by nlinarith⟩

/-- The five open edges of the sheared right pentagon are pairwise disjoint. -/
theorem shearedPentagonEdge_pairwise_disjoint :
    Pairwise fun e₁ e₂ : Fin 5 ↦ Disjoint (ShearedPentagonEdge e₁) (ShearedPentagonEdge e₂) := by
  intro e₁ e₂ hne; rw [Set.disjoint_left]; intro p hp₁ hp₂
  have hb := shearedPentagonEdge_bounds hp₂
  fin_cases e₁ <;> rcases hp₁ with ⟨h1, _, h3⟩
  · linarith [hb.2.2.2.2.2.2.1 hne.symm]
  · linarith [hb.2.2.2.2.2.2.2.2.1 hne.symm]
  · linarith [hb.2.2.2.2.2.2.2.2.2 hne.symm]
  · linarith [hb.2.2.2.2.2.1 hne.symm]
  · linarith [hb.2.2.2.2.2.2.2.1 hne.symm]

/-- Shifting an open edge `e` of `P_R` by `shearedPLShift e` and reflecting through `(1/2, 1/2)`
maps `ShearedPentagonEdge e` back into itself. -/
theorem shearedPLShift_reflect {e : Fin 5} {p : ℝ × ℝ} (hp : p ∈ ShearedPentagonEdge e) :
    (1 - (p.1 + (shearedPLShift e).1), 1 - (p.2 + (shearedPLShift e).2)) ∈
      ShearedPentagonEdge e := by
  fin_cases e <;> rcases hp with ⟨h1, h2, h3⟩ <;>
    exact ⟨by simp only [shearedPLShift]; nlinarith, by simp only [shearedPLShift]; nlinarith,
      by simp only [shearedPLShift]; nlinarith⟩

/-- The open line segment connecting points on two distinct open edges of `P_R` lies strictly
inside `ShearedPentagonRInterior`. -/
theorem segment_mem_shearedPentagonRInterior {e₁ e₂ : Fin 5} (hne : e₁ ≠ e₂) {p q : ℝ × ℝ}
    (hp : p ∈ ShearedPentagonEdge e₁) (hq : q ∈ ShearedPentagonEdge e₂)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2) ∈ ShearedPentagonRInterior := by
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hs1, hs2, hs3, hs4, hs5⟩ := shearedPentagonEdge_bounds hp
  obtain ⟨hq1, hq2, hq3, hq4, hq5, qt1, qt2, qt3, qt4, qt5⟩ := shearedPentagonEdge_bounds hq
  have hlt : ∀ {a b c : ℝ}, a ≤ c → b ≤ c → (a < c ∨ b < c) → (1 - t) * a + t * b < c :=
    fun ha hb hs ↦ by rcases hs with h | h <;> nlinarith
  have hgt : ∀ {a b c : ℝ}, c ≤ a → c ≤ b → (c < a ∨ c < b) → c < (1 - t) * a + t * b :=
    fun ha hb hs ↦ by rcases hs with h | h <;> nlinarith
  have hne' : ∀ k : Fin 5, e₁ ≠ k ∨ e₂ ≠ k := fun k ↦
    if h : e₁ = k then Or.inr (h ▸ hne.symm) else Or.inl h
  refine ⟨hgt hp1 hq1 ((hne' 3).imp hs1 qt1), hgt hp2 hq2 ((hne' 0).imp hs2 qt2),
    by have := hgt hp3 hq3 ((hne' 4).imp hs3 qt3); linarith, ?_, ?_⟩
  · have := hlt hp4 hq4 ((hne' 1).imp hs4 qt4)
    rwa [show (1 - t) * (p.1 + (Real.goldenRatio - 1) * p.2) +
        t * (q.1 + (Real.goldenRatio - 1) * q.2) =
      ((1 - t) * p.1 + t * q.1) + (Real.goldenRatio - 1) * ((1 - t) * p.2 + t * q.2) by ring]
      at this
  · have := hlt hp5 hq5 ((hne' 2).imp hs5 qt5)
    rwa [show (1 - t) * ((Real.goldenRatio - 1) * p.1 + p.2) +
        t * ((Real.goldenRatio - 1) * q.1 + q.2) =
      (Real.goldenRatio - 1) * ((1 - t) * p.1 + t * q.1) + ((1 - t) * p.2 + t * q.2) by ring]
      at this

/-- A primitive cyclic double-pentagon excursion sequence of half-period `ℓ` and velocity `v` on
the sheared double pentagon `P_R ∪ P_L`: alternating straight segments inside `P_R` (from
`entryEdge k ∈ {CD (0), AB (3), BC (4)}` to `exitEdge k ∈ {DE (1), EA (2)}`) and inside `P_L`
(from the shifted `exitEdge k` to the shifted `entryEdge (cycNext len_pos k)`), with total travel
time `1` and injective entry and exit points. -/
structure DoublePentagonExcursion (v : ℝ × ℝ) (ℓ : ℕ) where
  /-- Positivity of the excursion half-period `ℓ`. -/
  len_pos : 0 < ℓ
  /-- Index in `Fin 5` of the `P_R` entry edge at step `k`. -/
  entryEdge : Fin ℓ → Fin 5
  /-- Index in `Fin 5` of the `P_R` exit edge at step `k`. -/
  exitEdge : Fin ℓ → Fin 5
  /-- Coordinates in `ℝ × ℝ` of the `P_R` entry point at step `k`. -/
  entryPt : Fin ℓ → ℝ × ℝ
  /-- Coordinates in `ℝ × ℝ` of the `P_R` exit point at step `k`. -/
  exitPt : Fin ℓ → ℝ × ℝ
  /-- Positive transit duration across `P_R` at step `k`. -/
  timeR : Fin ℓ → ℝ
  /-- Positive transit duration across `P_L` at step `k`. -/
  timeL : Fin ℓ → ℝ
  /-- Every `entryEdge k` lies in `{CD (0), AB (3), BC (4)}`. -/
  entryEdge_mem : ∀ k, entryEdge k = 0 ∨ entryEdge k = 3 ∨ entryEdge k = 4
  /-- Every `exitEdge k` lies in `{DE (1), EA (2)}`. -/
  exitEdge_mem : ∀ k, exitEdge k = 1 ∨ exitEdge k = 2
  /-- Every `entryPt k` lies in the open edge `ShearedPentagonEdge (entryEdge k)`. -/
  entryPt_mem : ∀ k, entryPt k ∈ ShearedPentagonEdge (entryEdge k)
  /-- Every `exitPt k` lies in the open edge `ShearedPentagonEdge (exitEdge k)`. -/
  exitPt_mem : ∀ k, exitPt k ∈ ShearedPentagonEdge (exitEdge k)
  /-- Strict positivity of `timeR k`. -/
  timeR_pos : ∀ k, 0 < timeR k
  /-- Strict positivity of `timeL k`. -/
  timeL_pos : ∀ k, 0 < timeL k
  /-- Linear flow across `P_R` from `entryPt k` to `exitPt k` in time `timeR k`. -/
  stepR : ∀ k, ((entryPt k).1 + timeR k * v.1, (entryPt k).2 + timeR k * v.2) = exitPt k
  /-- Interior containment in `ShearedPentagonRInterior` along the open `P_R` segment. -/
  segR_interior : ∀ k, ∀ s, 0 < s → s < timeR k →
    ((entryPt k).1 + s * v.1, (entryPt k).2 + s * v.2) ∈ ShearedPentagonRInterior
  /-- Linear flow across `P_L` from shifted `exitPt k` to shifted `entryPt (cycNext len_pos k)`. -/
  stepL : ∀ k,
    ((exitPt k).1 + (shearedPLShift (exitEdge k)).1 + timeL k * v.1,
     (exitPt k).2 + (shearedPLShift (exitEdge k)).2 + timeL k * v.2) =
    ((entryPt (cycNext len_pos k)).1 + (shearedPLShift (entryEdge (cycNext len_pos k))).1,
     (entryPt (cycNext len_pos k)).2 + (shearedPLShift (entryEdge (cycNext len_pos k))).2)
  /-- Interior containment in `ShearedPentagonLInterior` along the open `P_L` segment. -/
  segL_interior : ∀ k, ∀ s, 0 < s → s < timeL k →
    ((exitPt k).1 + (shearedPLShift (exitEdge k)).1 + s * v.1,
     (exitPt k).2 + (shearedPLShift (exitEdge k)).2 + s * v.2) ∈ ShearedPentagonLInterior
  /-- Unit normalization of the total travel time across all `ℓ` excursions. -/
  sum_time : (∑ k : Fin ℓ, (timeR k + timeL k)) = 1
  /-- Injectivity of the sequence of `P_R` entry points. -/
  entryPt_injective : Function.Injective entryPt
  /-- Injectivity of the sequence of `P_R` exit points. -/
  exitPt_injective : Function.Injective exitPt

/-- A primitive period-`1` unit-velocity geodesic is injective on every unit half-open interval
`[a, a + 1)`. -/
theorem IsUnitVelocityGeodesic.injOn_Ico_shift {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (a : ℝ) : Set.InjOn curve (Set.Ico a (a + 1)) := by
  have hshift : ∀ (n : ℤ) (t : ℝ), curve (t + n) = curve t := fun n ↦ by
    induction n using Int.induction_on with
    | zero => intro t; simp
    | succ k ih => intro t; rw [Int.cast_add, Int.cast_one, ← add_assoc, hc.2.1, ih]
    | pred k ih =>
      intro t; have h := ih (t - 1)
      have heq : t - 1 + ((-(k : ℤ) : ℤ) : ℝ) = t + ((-(k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; ring
      rw [heq] at h; rw [h, ← hc.2.1 (t - 1), sub_add_cancel]
  have hfr : ∀ t, curve (Int.fract t) = curve t := fun t ↦ by
    rw [← hshift ⌊t⌋ (Int.fract t), Int.fract_add_floor]
  intro t₁ ht₁ t₂ ht₂ h
  have hfeq : Int.fract t₁ = Int.fract t₂ := hc.2.2.1 ⟨Int.fract_nonneg t₁, Int.fract_lt_one t₁⟩
    ⟨Int.fract_nonneg t₂, Int.fract_lt_one t₂⟩ (by rw [hfr, hfr, h])
  have hsub : t₁ - t₂ = (⌊t₁⌋ : ℝ) - (⌊t₂⌋ : ℝ) := by
    linarith [Int.fract_add_floor t₁, Int.fract_add_floor t₂]
  have hfl : ⌊t₁⌋ - ⌊t₂⌋ = 0 := by
    have h1 := Int.cast_lt (R := ℝ).mp (show ((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℝ) < (1 : ℤ) by
      push_cast; linarith [ht₁.2, ht₂.1])
    have h2 := Int.cast_lt (R := ℝ).mp (show ((-1 : ℤ) : ℝ) < ((⌊t₁⌋ - ⌊t₂⌋ : ℤ) : ℝ) by
      push_cast; linarith [ht₁.1, ht₂.2])
    omega
  have : (⌊t₁⌋ : ℝ) - (⌊t₂⌋ : ℝ) = 0 := by exact_mod_cast hfl
  linarith

private noncomputable def deltaFwd (v q : ℝ × ℝ) : ℝ :=
  if q.1 = 0 then if 1 < q.2 then 0 else (1 - q.2) / (v.1 + v.2)
  else if 1 < q.1 then 0 else (1 - q.1) / (v.1 + v.2)

private noncomputable def deltaBack (v q : ℝ × ℝ) : ℝ :=
  if q.1 = 0 then
    if 1 < q.2 then (q.2 - 1) / ((Real.goldenRatio - 1) * v.1 + v.2)
    else (Real.goldenRatio - 1) * q.2 / (v.1 + (Real.goldenRatio - 1) * v.2)
  else
    if 1 < q.1 then (q.1 - 1) / (v.1 + (Real.goldenRatio - 1) * v.2)
    else (Real.goldenRatio - 1) * q.1 / ((Real.goldenRatio - 1) * v.1 + v.2)

private noncomputable def entryEdgeOfCross (q : ℝ × ℝ) : Fin 5 :=
  if q.1 = 0 then if 1 < q.2 then 3 else 4 else if 1 < q.1 then 0 else 4

private noncomputable def exitEdgeOfCross (q : ℝ × ℝ) : Fin 5 :=
  if q.1 = 0 then if 1 < q.2 then 2 else 1 else if 1 < q.1 then 1 else 2

private lemma cross_props {v q : ℝ × ℝ} (hq : q ∈ GoldenLRegular) (hnot : q ∉ GoldenLInterior)
    (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) (hvx : q.1 = 0 → 0 < v.1) :
    0 ≤ deltaFwd v q ∧ 0 < deltaBack v q ∧
    (entryEdgeOfCross q = 0 ∨ entryEdgeOfCross q = 3 ∨ entryEdgeOfCross q = 4) ∧
    (exitEdgeOfCross q = 1 ∨ exitEdgeOfCross q = 2) ∧
    (q.1 + deltaFwd v q * v.1, q.2 + deltaFwd v q * v.2) ∈
      ShearedPentagonEdge (entryEdgeOfCross q) ∧
    (q.1 + (goldenJumpVec q).1 - deltaBack v q * v.1,
     q.2 + (goldenJumpVec q).2 - deltaBack v q * v.2) ∈
      ShearedPentagonEdge (exitEdgeOfCross q) ∧
    ((goldenJumpVec q).1 + (shearedPLShift (exitEdgeOfCross q)).1,
     (goldenJumpVec q).2 + (shearedPLShift (exitEdgeOfCross q)).2) =
      shearedPLShift (entryEdgeOfCross q) ∧
    (exitEdgeOfCross q = 2 ∧ entryEdgeOfCross q = 3 ↔ q.1 = 0 ∧ 1 < q.2) ∧
    (exitEdgeOfCross q = 1 ∧ entryEdgeOfCross q = 4 ↔ q.1 = 0 ∧ q.2 < 1) ∧
    (exitEdgeOfCross q = 1 ∧ entryEdgeOfCross q = 0 ↔ 1 < q.1 ∧ q.2 = 0) ∧
    (exitEdgeOfCross q = 2 ∧ entryEdgeOfCross q = 4 ↔ q.1 < 1 ∧ q.2 = 0) := by
  have hφsub := phi_sub_one_pos
  have hD₀ : 0 < v.1 + v.2 := by linarith
  have hD₁ : 0 < v.1 + (Real.goldenRatio - 1) * v.2 := by nlinarith
  have hD₂ : 0 < (Real.goldenRatio - 1) * v.1 + v.2 := by nlinarith
  have hmul : ∀ {x y D : ℝ}, 0 < D → x / D * y * D = x * y := fun {_ _ _} hD ↦ by
    rw [mul_right_comm, div_mul_cancel₀ _ (ne_of_gt hD)]
  have hsub : ∀ {a b c D : ℝ}, 0 < D → b * c < a * D → b / D * c < a :=
    fun {a b c D} hD h ↦ lt_of_mul_lt_mul_right
      (by rw [hmul hD]; exact h) (le_of_lt hD)
  have hadd : ∀ {a b c D : ℝ}, 0 < D → a * D + b * c < D → a + b / D * c < 1 :=
    fun {a b c D} hD h ↦ lt_of_mul_lt_mul_right
      (by rw [add_mul, hmul hD, one_mul]; exact h) (le_of_lt hD)
  have heq : ∀ {a b c d e f D R : ℝ}, 0 < D → (a * b + d) * D - c * (a * e + f) = R * D →
      a * (b - c / D * e) + (d - c / D * f) = R := fun {a b c d e f D R} hD h ↦
    mul_right_cancel₀ (ne_of_gt hD) (by
      calc (a * (b - c / D * e) + (d - c / D * f)) * D
          = (a * b + d) * D - a * (c / D * e * D) - c / D * f * D := by ring
        _ = (a * b + d) * D - c * (a * e + f) := by rw [hmul hD, hmul hD]; ring
        _ = R * D := h)
  rcases mem_goldenLRegular_cases hq with hint | ⟨hx0, hy1, hyφ⟩ | ⟨hx0, hy0, hy1⟩ |
      ⟨hx1, hxφ, hy0⟩ | ⟨hx0, hx1, hy0⟩
  · exact (hnot hint).elim
  · have hv1p := hvx hx0
    have hdb : 0 < (q.2 - 1) / ((Real.goldenRatio - 1) * v.1 + v.2) := div_pos (by linarith) hD₂
    have hdbv : 0 < (q.2 - 1) / ((Real.goldenRatio - 1) * v.1 + v.2) * v.1 := mul_pos hdb hv1p
    have hdf : deltaFwd v q = 0 := by simp [deltaFwd, hx0, hy1]
    have hdb_eq : deltaBack v q = (q.2 - 1) / ((Real.goldenRatio - 1) * v.1 + v.2) := by
      simp [deltaBack, hx0, hy1]
    have hent : entryEdgeOfCross q = 3 := by simp [entryEdgeOfCross, hx0, hy1]
    have hext : exitEdgeOfCross q = 2 := by simp [exitEdgeOfCross, hx0, hy1]
    have hj : goldenJumpVec q = (1, 0) := by simp [goldenJumpVec, hx0, hy1]
    rw [hdf, hdb_eq, hent, hext, hj]
    dsimp only [ShearedPentagonEdge, shearedPLShift]
    refine ⟨le_rfl, hdb, Or.inr (Or.inl rfl), Or.inr rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨by rw [hx0, zero_add]; exact sub_pos.mpr (hsub hD₂ (by nlinarith)),
        by linarith, by rw [hx0, zero_add, add_zero]; exact heq hD₂ (by ring)⟩
    · ext <;> norm_num
    · exact ⟨fun _ ↦ ⟨hx0, hy1⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
  · have hv1p := hvx hx0
    have hdb : 0 < (Real.goldenRatio - 1) * q.2 / (v.1 + (Real.goldenRatio - 1) * v.2) :=
      div_pos (mul_pos hφsub hy0) hD₁
    have hdbv : 0 < (Real.goldenRatio - 1) * q.2 / (v.1 + (Real.goldenRatio - 1) * v.2) * v.2 :=
      mul_pos hdb hv2
    have hny1 : ¬ 1 < q.2 := not_lt.mpr (le_of_lt hy1)
    have hdf : deltaFwd v q = (1 - q.2) / (v.1 + v.2) := by simp [deltaFwd, hx0, hny1]
    have hdb_eq : deltaBack v q =
        (Real.goldenRatio - 1) * q.2 / (v.1 + (Real.goldenRatio - 1) * v.2) := by
      simp [deltaBack, hx0, hny1]
    have hent : entryEdgeOfCross q = 4 := by simp [entryEdgeOfCross, hx0, hny1]
    have hext : exitEdgeOfCross q = 1 := by simp [exitEdgeOfCross, hx0, hny1]
    have hj : goldenJumpVec q = (Real.goldenRatio, 0) := by simp [goldenJumpVec, hx0, hny1]
    rw [hdf, hdb_eq, hent, hext, hj]
    dsimp only [ShearedPentagonEdge, shearedPLShift]
    refine ⟨div_nonneg (by linarith) (le_of_lt hD₀), hdb, Or.inr (Or.inr rfl), Or.inl rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by rw [hx0, zero_add]; exact mul_pos (div_pos (by linarith) hD₀) hv1p,
        by rw [hx0, zero_add]; simpa using hadd (a := 0) hD₀ (by nlinarith), ?_⟩
      rw [hx0, zero_add]
      exact mul_right_cancel₀ (ne_of_gt hD₀) (by rw [add_mul, add_mul, hmul hD₀, hmul hD₀]; ring)
    · refine ⟨by rw [add_zero]; exact sub_pos.mpr (hsub hD₁ (by nlinarith)), by linarith, ?_⟩
      rw [hx0, zero_add, add_zero, add_comm]
      exact heq hD₁ (by ring)
    · ext <;> simp
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact ⟨fun _ ↦ ⟨hx0, hy1⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
  · have hxne : q.1 ≠ 0 := by linarith
    have hdb : 0 < (q.1 - 1) / (v.1 + (Real.goldenRatio - 1) * v.2) := div_pos (by linarith) hD₁
    have hdbv : 0 < (q.1 - 1) / (v.1 + (Real.goldenRatio - 1) * v.2) * v.2 := mul_pos hdb hv2
    have hdf : deltaFwd v q = 0 := by simp [deltaFwd, hxne, hx1]
    have hdb_eq : deltaBack v q = (q.1 - 1) / (v.1 + (Real.goldenRatio - 1) * v.2) := by
      simp [deltaBack, hxne, hx1]
    have hent : entryEdgeOfCross q = 0 := by simp [entryEdgeOfCross, hxne, hx1]
    have hext : exitEdgeOfCross q = 1 := by simp [exitEdgeOfCross, hxne, hx1]
    have hj : goldenJumpVec q = (0, 1) := by simp [goldenJumpVec, hxne, hy0, hx1]
    rw [hdf, hdb_eq, hent, hext, hj]
    dsimp only [ShearedPentagonEdge, shearedPLShift]
    refine ⟨le_rfl, hdb, Or.inl rfl, Or.inl rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · refine ⟨by rw [hy0, zero_add]; exact sub_pos.mpr (hsub hD₁ (by nlinarith)), by linarith, ?_⟩
      rw [add_zero, hy0, zero_add, add_comm]
      exact heq hD₁ (by ring)
    · ext <;> simp
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact ⟨fun _ ↦ ⟨hx1, hy0⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
  · have hxne : q.1 ≠ 0 := ne_of_gt hx0
    have hnx1 : ¬ 1 < q.1 := not_lt.mpr (le_of_lt hx1)
    have hdb : 0 < (Real.goldenRatio - 1) * q.1 / ((Real.goldenRatio - 1) * v.1 + v.2) :=
      div_pos (mul_pos hφsub hx0) hD₂
    have hdbv : 0 ≤ (Real.goldenRatio - 1) * q.1 / ((Real.goldenRatio - 1) * v.1 + v.2) * v.1 :=
      mul_nonneg hdb.le hv1
    have hdf : deltaFwd v q = (1 - q.1) / (v.1 + v.2) := by simp [deltaFwd, hxne, hnx1]
    have hdb_eq : deltaBack v q =
        (Real.goldenRatio - 1) * q.1 / ((Real.goldenRatio - 1) * v.1 + v.2) := by
      simp [deltaBack, hxne, hnx1]
    have hent : entryEdgeOfCross q = 4 := by simp [entryEdgeOfCross, hxne, hnx1]
    have hext : exitEdgeOfCross q = 2 := by simp [exitEdgeOfCross, hxne, hnx1]
    have hj : goldenJumpVec q = (0, Real.goldenRatio) := by
      simp [goldenJumpVec, hxne, hy0, hnx1]
    rw [hdf, hdb_eq, hent, hext, hj]
    dsimp only [ShearedPentagonEdge, shearedPLShift]
    refine ⟨div_nonneg (by linarith) (le_of_lt hD₀), hdb, Or.inr (Or.inr rfl), Or.inr rfl,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by linarith [mul_nonneg (div_nonneg (by linarith : 0 ≤ 1 - q.1) hD₀.le) hv1],
        hadd hD₀ (by nlinarith), ?_⟩
      rw [hy0, zero_add]
      exact mul_right_cancel₀ (ne_of_gt hD₀) (by rw [add_mul, add_mul, hmul hD₀, hmul hD₀]; ring)
    · refine ⟨by rw [add_zero]; exact sub_pos.mpr (hsub hD₂ (by nlinarith)), by linarith, ?_⟩
      rw [add_zero, hy0, zero_add]
      exact heq hD₂ (by ring)
    · ext <;> simp
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact iff_of_false (by decide) (by rintro ⟨h1, h2⟩; linarith)
    · exact ⟨fun _ ↦ ⟨hx1, hy0⟩, fun _ ↦ ⟨rfl, rfl⟩⟩

private lemma sum_edge_diff_modEq {ℓ a b c d : ℕ} (hℓ : 0 < ℓ) (entryE exitE : Fin ℓ → Fin 5)
    (hA : (Finset.univ.filter fun k ↦ exitE k = 2 ∧ entryE (cycNext hℓ k) = 3).card = a)
    (hB : (Finset.univ.filter fun k ↦ exitE k = 1 ∧ entryE (cycNext hℓ k) = 4).card = b)
    (hC : (Finset.univ.filter fun k ↦ exitE k = 1 ∧ entryE (cycNext hℓ k) = 0).card = c)
    (hD : (Finset.univ.filter fun k ↦ exitE k = 2 ∧ entryE (cycNext hℓ k) = 4).card = d)
    (hclass : ∀ k, (exitE k = 2 ∧ entryE (cycNext hℓ k) = 3) ∨
      (exitE k = 1 ∧ entryE (cycNext hℓ k) = 4) ∨ (exitE k = 1 ∧ entryE (cycNext hℓ k) = 0) ∨
      (exitE k = 2 ∧ entryE (cycNext hℓ k) = 4)) :
    2 * (∑ k : Fin ℓ, ((exitE k : ℤ) - (entryE k : ℤ))) ≡
      ((d : ℤ) - b) + 2 * ((c : ℤ) - a) [ZMOD 5] := by
  have hcyc : (∑ k : Fin ℓ, (entryE (cycNext hℓ k) : ℤ)) = ∑ k : Fin ℓ, (entryE k : ℤ) :=
    Equiv.sum_comp (Equiv.ofBijective _ (cycNext_bijective hℓ)) (fun k ↦ (entryE k : ℤ))
  have hpt : ∀ k : Fin ℓ, ((exitE k : ℤ) - (entryE (cycNext hℓ k) : ℤ)) =
      (if exitE k = 2 ∧ entryE (cycNext hℓ k) = 3 then (-1 : ℤ) else 0) +
      (if exitE k = 1 ∧ entryE (cycNext hℓ k) = 4 then (-3 : ℤ) else 0) +
      (if exitE k = 1 ∧ entryE (cycNext hℓ k) = 0 then (1 : ℤ) else 0) +
      (if exitE k = 2 ∧ entryE (cycNext hℓ k) = 4 then (-2 : ℤ) else 0) := fun k ↦ by
    rcases hclass k with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  have hsum : (∑ k : Fin ℓ, ((exitE k : ℤ) - (entryE k : ℤ))) = -(a : ℤ) - 3 * b + c - 2 * d := by
    rw [show (∑ k : Fin ℓ, ((exitE k : ℤ) - (entryE k : ℤ))) =
        ∑ k : Fin ℓ, ((exitE k : ℤ) - (entryE (cycNext hℓ k) : ℤ)) by
      simp only [Finset.sum_sub_distrib, hcyc]]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, hA, hB, hC, hD]; ring
  exact Int.modEq_iff_dvd.mpr ⟨(b : ℤ) + d, by rw [hsum]; ring⟩

private lemma exists_mkExcursion {v : ℝ × ℝ} {curve : ℝ → ℝ × ℝ}
    (hc : IsUnitVelocityGeodesic v curve) (hv1 : 0 ≤ v.1) (hv2 : 0 < v.2) :
    let hℓ := crossingFinset_pos hc hv1 hv2
    let emb := (crossingFinset hc hv1 hv2).orderEmbOfFin rfl
    ∃ ex : DoublePentagonExcursion v (crossingFinset hc hv1 hv2).card,
      (∀ k, ex.entryEdge k = entryEdgeOfCross (curve (emb k))) ∧
      (∀ k, ex.exitEdge k = exitEdgeOfCross (curve (emb (cycNext hℓ k)))) := by
  dsimp only
  set S := crossingFinset hc hv1 hv2
  set hℓ := crossingFinset_pos hc hv1 hv2; set emb := S.orderEmbOfFin rfl
  let cyc := Equiv.ofBijective _ (cycNext_bijective hℓ)
  have hmem : ∀ k : Fin S.card, emb k ∈ Set.Ico (0 : ℝ) 1 ∧ curve (emb k) ∉ GoldenLInterior :=
    fun k ↦ (mem_crossingFinset hc hv1 hv2).mp (S.orderEmbOfFin_mem rfl k)
  have hcp := fun k : Fin S.card ↦ cross_props (hc.1 (emb k)) (hmem k).2 hv1 hv2
    (curve_vx_pos_of_fst_zero hc hv1 hv2 (emb k))
  let entryE : Fin S.card → Fin 5 := fun k ↦ entryEdgeOfCross (curve (emb k))
  let exitE : Fin S.card → Fin 5 := fun k ↦ exitEdgeOfCross (curve (emb (cycNext hℓ k)))
  let entryP : Fin S.card → ℝ × ℝ := fun k ↦
    ((curve (emb k)).1 + deltaFwd v (curve (emb k)) * v.1,
     (curve (emb k)).2 + deltaFwd v (curve (emb k)) * v.2)
  let exitP : Fin S.card → ℝ × ℝ := fun k ↦
    let q := curve (emb (cycNext hℓ k))
    (q.1 + (goldenJumpVec q).1 - deltaBack v q * v.1,
     q.2 + (goldenJumpVec q).2 - deltaBack v q * v.2)
  let tR : Fin S.card → ℝ := fun k ↦
    (gapNext hℓ emb k - emb k) - deltaFwd v (curve (emb k)) -
      deltaBack v (curve (emb (cycNext hℓ k)))
  let tL : Fin S.card → ℝ := fun k ↦
    deltaBack v (curve (emb (cycNext hℓ k))) + deltaFwd v (curve (emb (cycNext hℓ k)))
  have hstepR : ∀ k, ((entryP k).1 + tR k * v.1, (entryP k).2 + tR k * v.2) = exitP k := fun k ↦ by
    obtain ⟨hlt, hceq, hint⟩ := crossingEmb_gap hc hv1 hv2 k
    have hlin := (geodesic_linear_on_gap hc hv1 hv2 hlt hint).2; rw [hceq] at hlin
    ext <;> dsimp only [entryP, exitP, tR] <;>
      linarith [congrArg Prod.fst hlin, congrArg Prod.snd hlin]
  have htR : ∀ k, 0 < tR k := fun k ↦ by
    have hφsub := phi_sub_one_pos; have hbe := shearedPentagonEdge_bounds (hcp k).2.2.2.2.1
    have h1 := congrArg Prod.fst (hstepR k); have h2 := congrArg Prod.snd (hstepR k)
    rcases (hcp (cycNext hℓ k)).2.2.2.1 with h | h
    · have hex := (hcp (cycNext hℓ k)).2.2.2.2.2.1; rw [h] at hex
      have hne : entryE k ≠ 1 := by rcases (hcp k).2.2.1 with e | e | e <;> simp [entryE, e]
      have hlt := hbe.2.2.2.2.2.2.2.2.1 hne; have hD : 0 < v.1 + (Real.goldenRatio - 1) * v.2 := by
        nlinarith
      nlinarith [hex.2.2]
    · have hex := (hcp (cycNext hℓ k)).2.2.2.2.2.1; rw [h] at hex
      have hne : entryE k ≠ 2 := by rcases (hcp k).2.2.1 with e | e | e <;> simp [entryE, e]
      have hlt := hbe.2.2.2.2.2.2.2.2.2 hne; have hD : 0 < (Real.goldenRatio - 1) * v.1 + v.2 := by
        nlinarith
      nlinarith [hex.2.2]
  have hstepL : ∀ k,
      ((exitP k).1 + (shearedPLShift (exitE k)).1 + tL k * v.1,
       (exitP k).2 + (shearedPLShift (exitE k)).2 + tL k * v.2) =
      ((entryP (cycNext hℓ k)).1 + (shearedPLShift (entryE (cycNext hℓ k))).1,
       (entryP (cycNext hℓ k)).2 + (shearedPLShift (entryE (cycNext hℓ k))).2) := fun k ↦ by
    have hsh := (hcp (cycNext hℓ k)).2.2.2.2.2.2.1
    ext <;> dsimp only [exitP, entryP, exitE, entryE, tL] <;>
      linarith [congrArg Prod.fst hsh, congrArg Prod.snd hsh]
  have hneRE : ∀ i j, entryE i ≠ exitE j := fun i j ↦ by
    rcases (hcp i).2.2.1 with hi | hi | hi <;> rcases (hcp (cycNext hℓ j)).2.2.2.1 with hj | hj <;>
      simp [entryE, exitE, hi, hj]
  let tEnt : Fin S.card → ℝ := fun k ↦ emb k + deltaFwd v (curve (emb k))
  let tExt : Fin S.card → ℝ := fun k ↦ gapNext hℓ emb k - deltaBack v (curve (emb (cycNext hℓ k)))
  have htOrd : ∀ k, emb k ≤ tEnt k ∧ tEnt k < tExt k ∧ tExt k < gapNext hℓ emb k := fun k ↦
    ⟨by dsimp [tEnt]; linarith [(hcp k).1], by dsimp [tEnt, tExt]; linarith [htR k],
     by dsimp [tExt]; linarith [(hcp (cycNext hℓ k)).2.1]⟩
  have hcur : ∀ k, curve (tEnt k) = entryP k ∧ curve (tExt k) = exitP k := fun k ↦ by
    obtain ⟨hlt, _, hint⟩ := crossingEmb_gap hc hv1 hv2 k
    have hseg := (geodesic_linear_on_gap hc hv1 hv2 hlt hint).1; obtain ⟨h1, h2, h3⟩ := htOrd k
    refine ⟨by rw [hseg (tEnt k) h1 (lt_trans h2 h3)]; ext <;> dsimp [tEnt, entryP] <;> ring,
      by rw [hseg (tExt k) (le_trans h1 (le_of_lt h2)) h3, ← hstepR k]
         ext <;> dsimp [tExt, entryP, tR] <;> ring⟩
  have hmono_gap : ∀ {i j : Fin S.card}, i < j → gapNext hℓ emb i ≤ emb j := fun {i j} hij ↦ by
    unfold gapNext; split_ifs with h
    · exact emb.monotone (Fin.mk_le_mk.mpr (Nat.add_one_le_iff.mpr hij))
    · have hijv : i.1 < j.1 := hij
      exact absurd (lt_of_le_of_lt hijv j.2) h
  have hIco : ∀ k, tEnt k ∈ Set.Ico (emb ⟨0, hℓ⟩) (emb ⟨0, hℓ⟩ + 1) ∧
      tExt k ∈ Set.Ico (emb ⟨0, hℓ⟩) (emb ⟨0, hℓ⟩ + 1) := fun k ↦ by
    have h0 : emb ⟨0, hℓ⟩ ≤ emb k := emb.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.1))
    have hgapLe : gapNext hℓ emb k ≤ emb ⟨0, hℓ⟩ + 1 := by
      unfold gapNext; split_ifs with h
      · linarith [(hmem ⟨k.1 + 1, h⟩).1.2, (hmem ⟨0, hℓ⟩).1.1]
      · exact le_rfl
    obtain ⟨h1, h2, h3⟩ := htOrd k
    exact ⟨⟨le_trans h0 h1, lt_of_lt_of_le (lt_trans h2 h3) hgapLe⟩,
      ⟨le_trans h0 (le_trans h1 (le_of_lt h2)), lt_of_lt_of_le h3 hgapLe⟩⟩
  refine ⟨
    { len_pos := hℓ, entryEdge := entryE, exitEdge := exitE, entryPt := entryP, exitPt := exitP,
      timeR := tR, timeL := tL, entryEdge_mem := fun k ↦ (hcp k).2.2.1,
      exitEdge_mem := fun k ↦ (hcp (cycNext hℓ k)).2.2.2.1,
      entryPt_mem := fun k ↦ (hcp k).2.2.2.2.1,
      exitPt_mem := fun k ↦ (hcp (cycNext hℓ k)).2.2.2.2.2.1, timeR_pos := htR,
      timeL_pos := fun k ↦ add_pos_of_pos_of_nonneg (hcp (cycNext hℓ k)).2.1
        (hcp (cycNext hℓ k)).1,
      stepR := hstepR,
      segR_interior := fun k s hs hst ↦ by
        have h := segment_mem_shearedPentagonRInterior (hneRE k k) (hcp k).2.2.2.2.1
          (hcp (cycNext hℓ k)).2.2.2.2.2.1 (div_pos hs (htR k)) ((div_lt_one (htR k)).mpr hst)
        have hd : s / tR k * tR k = s := div_mul_cancel₀ s (ne_of_gt (htR k))
        have hR1 := congrArg Prod.fst (hstepR k); have hR2 := congrArg Prod.snd (hstepR k)
        convert h using 1; ext <;> dsimp only [entryP, exitP] at hR1 hR2 ⊢
        · rw [← hR1]; linear_combination -v.1 * hd
        · rw [← hR2]; linear_combination -v.2 * hd,
      stepL := hstepL,
      segL_interior := fun k s hs hst ↦ by
        have htLk : 0 < tL k :=
          add_pos_of_pos_of_nonneg (hcp (cycNext hℓ k)).2.1 (hcp (cycNext hℓ k)).1
        have h := segment_mem_shearedPentagonRInterior (hneRE (cycNext hℓ k) k).symm
          (shearedPLShift_reflect (hcp (cycNext hℓ k)).2.2.2.2.2.1)
          (shearedPLShift_reflect (hcp (cycNext hℓ k)).2.2.2.2.1)
          (div_pos hs htLk) ((div_lt_one htLk).mpr hst)
        have hd : s / tL k * tL k = s := div_mul_cancel₀ s (ne_of_gt htLk)
        have hL1 := congrArg Prod.fst (hstepL k); have hL2 := congrArg Prod.snd (hstepL k)
        change (1 - _, 1 - _) ∈ ShearedPentagonRInterior
        convert h using 1; ext <;> dsimp only [entryP, exitP, exitE, entryE] at hL1 hL2 ⊢
        · rw [← hL1]; linear_combination v.1 * hd
        · rw [← hL2]; linear_combination v.2 * hd,
      sum_time := by
        have hcy : (∑ k : Fin S.card, deltaFwd v (curve (emb (cycNext hℓ k)))) =
            ∑ k : Fin S.card, deltaFwd v (curve (emb k)) :=
          Equiv.sum_comp cyc (fun k ↦ deltaFwd v (curve (emb k)))
        have hpt : ∀ k : Fin S.card, tR k + tL k = (gapNext hℓ emb k - emb k) +
            (deltaFwd v (curve (emb (cycNext hℓ k))) - deltaFwd v (curve (emb k))) := fun k ↦ by
          dsimp [tR, tL]; ring
        rw [Finset.sum_congr rfl fun k _ ↦ hpt k, Finset.sum_add_distrib, sum_gapNext_sub hℓ emb,
          Finset.sum_sub_distrib, hcy, sub_self, add_zero],
      entryPt_injective := fun i j hij ↦
        (StrictMono.injective fun i j h ↦ by
          have := htOrd i; have := htOrd j; linarith [hmono_gap h])
        (hc.injOn_Ico_shift (emb ⟨0, hℓ⟩) (hIco i).1 (hIco j).1
          (by rw [(hcur i).1, (hcur j).1, hij])),
      exitPt_injective := fun i j hij ↦
        (StrictMono.injective fun i j h ↦ by
          have := htOrd i; have := htOrd j; linarith [hmono_gap h])
        (hc.injOn_Ico_shift (emb ⟨0, hℓ⟩) (hIco i).2 (hIco j).2
          (by rw [(hcur i).2, (hcur j).2, hij])) },
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Every primitive closed geodesic on the Golden L with velocity `(a + b φ, c + d φ)`
(`a, b, c, d : ℕ`, `c + d φ > 0`) induces a primitive double-pentagon excursion sequence of
half-period `ℓ = a + b + c + d`, exact transition counts `(a, b, c, d)` for
`(EA→AB, DE→BC, DE→CD, EA→BC)`, exhaustive 4-type transition classification, and net edge-index
change satisfying `2 ∑ (exitEdge k - entryEdge k) ≡ (d - b) + 2(c - a) [ZMOD 5]`. -/
theorem exists_excursion_of_geodesic {a b c d : ℕ} {curve : ℝ → ℝ × ℝ}
    (hv1 : 0 ≤ goldenToReal ⟨(a : ℤ), (b : ℤ)⟩)
    (hv2 : 0 < goldenToReal ⟨(c : ℤ), (d : ℤ)⟩)
    (hc : IsUnitVelocityGeodesic
      (goldenToReal ⟨(a : ℤ), (b : ℤ)⟩, goldenToReal ⟨(c : ℤ), (d : ℤ)⟩) curve) :
    ∃ ex : DoublePentagonExcursion
        (goldenToReal ⟨(a : ℤ), (b : ℤ)⟩, goldenToReal ⟨(c : ℤ), (d : ℤ)⟩) (a + b + c + d),
      (Finset.univ.filter fun k ↦
        ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3).card = a ∧
      (Finset.univ.filter fun k ↦
        ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card = b ∧
      (Finset.univ.filter fun k ↦
        ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0).card = c ∧
      (Finset.univ.filter fun k ↦
        ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card = d ∧
      (∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
            (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
            (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
            (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4)) ∧
      2 * (∑ k : Fin (a + b + c + d), ((ex.exitEdge k : ℤ) - (ex.entryEdge k : ℤ))) ≡
        ((d : ℤ) - b) + 2 * ((c : ℤ) - a) [ZMOD 5] := by
  obtain ⟨ha, hb, hc', hd, hcard⟩ := crossingCounts_eq_orbitVec hv1 hv2 hc
  set S := crossingFinset hc hv1 hv2; rw [← hcard]
  set hℓ := crossingFinset_pos hc hv1 hv2; set emb := S.orderEmbOfFin rfl
  let cyc := Equiv.ofBijective _ (cycNext_bijective hℓ)
  obtain ⟨ex, hent, hext⟩ := exists_mkExcursion hc hv1 hv2
  have hmem : ∀ k : Fin S.card, emb k ∈ Set.Ico (0 : ℝ) 1 ∧ curve (emb k) ∉ GoldenLInterior :=
    fun k ↦ (mem_crossingFinset hc hv1 hv2).mp (S.orderEmbOfFin_mem rfl k)
  have hcp := fun k : Fin S.card ↦ cross_props (hc.1 (emb k)) (hmem k).2 hv1 hv2
    (curve_vx_pos_of_fst_zero hc hv1 hv2 (emb k))
  have hbij : ∀ (P : Fin S.card → Prop) [DecidablePred P] (Q : ℝ → Prop) [DecidablePred Q],
      (∀ k, P k ↔ Q (emb (cyc k))) → (Finset.univ.filter P).card = (S.filter Q).card :=
    fun P _ Q _ hiff ↦ Finset.card_bij (fun k _ ↦ emb (cyc k))
      (fun k hk ↦ Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl (cyc k),
        (hiff k).mp (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ _ _ h ↦ cyc.injective (emb.injective h))
      (fun s hs ↦ by
        obtain ⟨j, hj⟩ : s ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hs).1
        exact ⟨cyc.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hiff _).mpr (by simpa [hj] using (Finset.mem_filter.mp hs).2)⟩, by simpa using hj⟩)
  have hA : (Finset.univ.filter fun k ↦
      ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3).card = a :=
    (hbij _ _ fun k ↦ by rw [hext, hent]; exact (hcp (cyc k)).2.2.2.2.2.2.2.1).trans ha
  have hB : (Finset.univ.filter fun k ↦
      ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card = b :=
    (hbij _ _ fun k ↦ by rw [hext, hent]; exact (hcp (cyc k)).2.2.2.2.2.2.2.2.1).trans hb
  have hC : (Finset.univ.filter fun k ↦
      ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0).card = c :=
    (hbij _ _ fun k ↦ by rw [hext, hent]; exact (hcp (cyc k)).2.2.2.2.2.2.2.2.2.1).trans hc'
  have hD : (Finset.univ.filter fun k ↦
      ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card = d :=
    (hbij _ _ fun k ↦ by rw [hext, hent]; exact (hcp (cyc k)).2.2.2.2.2.2.2.2.2.2).trans hd
  have hclass : ∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
      (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
      (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) := fun k ↦ by
    rw [hext, hent]
    rcases mem_goldenLRegular_cases (hc.1 (emb (cyc k))) with h | ⟨h1, h2, _⟩ | ⟨h1, _, h2⟩ |
        ⟨h1, _, h2⟩ | ⟨_, h1, h2⟩
    · exact ((hmem (cyc k)).2 h).elim
    · exact Or.inl ((hcp (cyc k)).2.2.2.2.2.2.2.1.mpr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ((hcp (cyc k)).2.2.2.2.2.2.2.2.1.mpr ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inl ((hcp (cyc k)).2.2.2.2.2.2.2.2.2.1.mpr ⟨h1, h2⟩)))
    · exact Or.inr (Or.inr (Or.inr ((hcp (cyc k)).2.2.2.2.2.2.2.2.2.2.mpr ⟨h1, h2⟩)))
  exact ⟨ex, hA, hB, hC, hD, hclass,
    sum_edge_diff_modEq ex.len_pos ex.entryEdge ex.exitEdge hA hB hC hD hclass⟩

/-- For every `γ ∈ Γ⁺`, there exists a primitive double-pentagon excursion sequence of half-period
`ℓ = combEll γ` and velocity `γ · (0, 1)ᵀ`, with exact transition counts `(a, b, c, d)` matching
`orbitVec γ = (a + b φ, c + d φ)` and net edge-index change congruent to `combCong γ` mod `5`. -/
theorem exists_excursion_of_mem_heckeSemigroup {γ : GoldenSL} (hγ : γ ∈ heckeSemigroup) :
    ∃ (ℓ : ℕ) (ex : DoublePentagonExcursion
        (goldenToReal (orbitVec γ 0), goldenToReal (orbitVec γ 1)) ℓ),
      (ℓ : ℤ) = combEll γ ∧
      ((Finset.univ.filter fun k ↦
        ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3).card : ℤ) =
        (orbitVec γ 0).re ∧
      ((Finset.univ.filter fun k ↦
        ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card : ℤ) =
        (orbitVec γ 0).im ∧
      ((Finset.univ.filter fun k ↦
        ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0).card : ℤ) =
        (orbitVec γ 1).re ∧
      ((Finset.univ.filter fun k ↦
        ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4).card : ℤ) =
        (orbitVec γ 1).im ∧
      (∀ k, (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 3) ∨
            (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4) ∨
            (ex.exitEdge k = 1 ∧ ex.entryEdge (cycNext ex.len_pos k) = 0) ∨
            (ex.exitEdge k = 2 ∧ ex.entryEdge (cycNext ex.len_pos k) = 4)) ∧
      2 * (∑ k : Fin ℓ, ((ex.exitEdge k : ℤ) - (ex.entryEdge k : ℤ))) ≡ combCong γ [ZMOD 5] := by
  have h01 := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 0 1
  have h11 := isNonnegGoldenInt_entry_of_mem_heckeSemigroup hγ 1 1
  have hsum := one_le_entry_one_one_sum_of_mem_heckeSemigroup hγ
  rw [← orbitVec_zero] at h01; rw [← orbitVec_one] at h11 hsum
  set a := (orbitVec γ 0).re.toNat; set b := (orbitVec γ 0).im.toNat
  set c := (orbitVec γ 1).re.toNat; set d := (orbitVec γ 1).im.toNat
  have ha : (a : ℤ) = (orbitVec γ 0).re := Int.toNat_of_nonneg h01.1
  have hb : (b : ℤ) = (orbitVec γ 0).im := Int.toNat_of_nonneg h01.2
  have hc' : (c : ℤ) = (orbitVec γ 1).re := Int.toNat_of_nonneg h11.1
  have hd : (d : ℤ) = (orbitVec γ 1).im := Int.toNat_of_nonneg h11.2
  have hv0 : orbitVec γ 0 = ⟨(a : ℤ), (b : ℤ)⟩ := QuadraticAlgebra.ext ha.symm hb.symm
  have hv1' : orbitVec γ 1 = ⟨(c : ℤ), (d : ℤ)⟩ := QuadraticAlgebra.ext hc'.symm hd.symm
  have hv1 : 0 ≤ goldenToReal ⟨(a : ℤ), (b : ℤ)⟩ := by
    rw [goldenToReal_mk]; have := phi_pos; positivity
  have hv2 : 0 < goldenToReal ⟨(c : ℤ), (d : ℤ)⟩ := by
    rw [goldenToReal_mk]; simp only [Int.cast_natCast]
    have hcd : (1 : ℝ) ≤ (c : ℝ) + (d : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ c + d)
    nlinarith [phi_gt_one, Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨curve, hcur⟩ := exists_geodesic_of_mem_heckeSemigroup hγ
  rw [hv0, hv1'] at hcur
  obtain ⟨ex, hA, hB, hC, hD, hcl, hmod⟩ := exists_excursion_of_geodesic hv1 hv2 hcur
  rw [combEll_def, combCong_def, hv0, hv1']
  exact ⟨a + b + c + d, ex, by push_cast; ring, by simpa using congrArg Int.ofNat hA,
    by simpa using congrArg Int.ofNat hB, by simpa using congrArg Int.ofNat hC,
    by simpa using congrArg Int.ofNat hD, hcl, hmod⟩

end Papers.arxiv_2409_10682
