module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2402_18323.GapNavigationExample

/-!
# Planar Euclidean Obstructions and Gap-Sensor Environments (`ex:GapNavTrees`)

Completes the planar Euclidean analysis and environment formalization for `\label{ex:GapNavTrees}` /
`\label{fig:GNTCov}` (`main.tex` L1923–1961, `csr14.png`):
- **Non-commutativity of `gapCoverBA`**: proves `gapCoverBA xDiagB = xTopMidA` (`(5/2, 5/2) ↦
  (0, 19/4)`), `starGapCount gapA xTopMidA = 2`, `starGapCount gapB xDiagB = 3`,
  `gapCoverBA_not_commute_starGapCount`, `not_exists_homeomorph_starVisible_gapB_xDiagB`, and
  `gapCoverBA_not_commute_starVisible`.
- **Alcove 4-gap obstructions**: proves `starGapCount gapA xAlcoveA = 4` and
  `starGapCount gapB xAlcoveB = 4` at `(7 / 2, 0)`, refuting the 4-gap nonexistence claim at
  `main.tex:1957–1958`.
- **Gap-sensor environments**: proves the general `gapC_not_histEquiv_of_gapCount` theorem, plus
  concrete Borel environments `gapATopEnv`, `gapBTopEnv` (`HistEquiv`), and `gapCTopEnv`
  (`¬ HistEquiv`, `¬ IEquiv`, with lifted VR-glasses repair via `cor_lift_gapC_to_gapA`).
-/

public section
open Filter Set Topology
open scoped ENNReal NNReal Topology unitInterval
namespace Papers.arxiv_2402_18323

/-! ### 1. Non-commutativity of `gapCoverBA` at `xDiagB` (`3 ≠ 2`) -/
section GapCoverObstruction
private def reflX (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, p.2)

private lemma vis_pt_from_y0 {X : Set (ℝ × ℝ)} {y₀ x y : ℝ} (u : ℝ)
    (hvis : ∀ t : I, (1 - (t : ℝ)) • ((0 : ℝ), y₀) + (t : ℝ) • (x, y) ∈ X)
    (hu0 : 0 ≤ u) (hux : u ≤ x) (hx0 : 0 < x) : (u, (y₀ * (x - u) + u * y) / x) ∈ X := by
  have h := hvis ⟨u / x, div_nonneg hu0 hx0.le, (div_le_one hx0).2 hux⟩
  rwa [show (1 - u / x) • ((0 : ℝ), y₀) + (u / x) • (x, y) =
    (u, (y₀ * (x - u) + u * y) / x) by
    exact Prod.ext (by change (1 - u / x) * 0 + (u / x) * x = u; field_simp [hx0.ne']; ring)
      (by change (1 - u / x) * y₀ + (u / x) * y = _; field_simp [hx0.ne'])] at h

private lemma vis_pt_from_x52 {X : Set (ℝ × ℝ)} {x y : ℝ} (u : ℝ)
    (hvis : ∀ t : I, (1 - (t : ℝ)) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) + (t : ℝ) • (x, y) ∈ X)
    (hx : x < 5 / 2) (hux : x ≤ u) (hu : u ≤ 5 / 2) :
    (u, ((u - x) * (5 / 2) + (5 / 2 - u) * y) / (5 / 2 - x)) ∈ X := by
  have hden : 0 < 5 / 2 - x := sub_pos.2 hx
  have hne2 : 5 - 2 * x ≠ 0 := by linarith
  have h := hvis ⟨(5 / 2 - u) / (5 / 2 - x), div_nonneg (sub_nonneg.2 hu) hden.le,
    (div_le_one hden).2 (sub_le_sub_left hux _)⟩
  rwa [show (1 - (5 / 2 - u) / (5 / 2 - x)) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) +
    ((5 / 2 - u) / (5 / 2 - x)) • (x, y) =
    (u, ((u - x) * (5 / 2) + (5 / 2 - u) * y) / (5 / 2 - x)) by
    exact Prod.ext
      (by change (1 - (5 / 2 - u) / (5 / 2 - x)) * (5 / 2) +
          ((5 / 2 - u) / (5 / 2 - x)) * x = u; field_simp [hden.ne', hne2]; ring)
      (by change (1 - (5 / 2 - u) / (5 / 2 - x)) * (5 / 2) +
          ((5 / 2 - u) / (5 / 2 - x)) * y = _; field_simp [hden.ne', hne2]; ring)] at h

private lemma vis_pt_from_x52_gt {X : Set (ℝ × ℝ)} {x y : ℝ} (u : ℝ)
    (hvis : ∀ t : I, (1 - (t : ℝ)) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) + (t : ℝ) • (x, y) ∈ X)
    (hx : 5 / 2 < x) (hu0 : 5 / 2 ≤ u) (hux : u ≤ x) :
    (u, ((x - u) * (5 / 2) + (u - 5 / 2) * y) / (x - 5 / 2)) ∈ X := by
  have hden : 0 < x - 5 / 2 := sub_pos.2 hx
  have hne2 : 2 * x - 5 ≠ 0 := by linarith
  have h := hvis ⟨(u - 5 / 2) / (x - 5 / 2), div_nonneg (sub_nonneg.2 hu0) hden.le,
    (div_le_one hden).2 (sub_le_sub_right hux _)⟩
  rwa [show (1 - (u - 5 / 2) / (x - 5 / 2)) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) +
    ((u - 5 / 2) / (x - 5 / 2)) • (x, y) =
    (u, ((x - u) * (5 / 2) + (u - 5 / 2) * y) / (x - 5 / 2)) by
    exact Prod.ext
      (by change (1 - (u - 5 / 2) / (x - 5 / 2)) * (5 / 2) +
          ((u - 5 / 2) / (x - 5 / 2)) * x = u; field_simp [hden.ne', hne2]; ring)
      (by change (1 - (u - 5 / 2) / (x - 5 / 2)) * (5 / 2) +
          ((u - 5 / 2) / (x - 5 / 2)) * y = _; field_simp [hden.ne', hne2]; ring)] at h

/-- Diagonal point `(5 / 2, 5 / 2)` in `gapB`. -/
noncomputable def xDiagB : ↥gapB :=
  ⟨(5 / 2, 5 / 2), gapB_def ▸ mem_starAnnulus_iff.2
    ⟨by simp, by rw [γInAB_def]; norm_num, by rw [γOutBC_def]; norm_num⟩⟩
@[simp] theorem xDiagB_val : xDiagB.1 = (5 / 2, 5 / 2) := by rfl
/-- Midpoint `(0, 19 / 4)` on the top boundary segment `(x = 0)` of `gapA`. -/
noncomputable def xTopMidA : ↥gapA :=
  ⟨(0, 19 / 4), gapA_def ▸ mem_starAnnulus_iff.2
    ⟨by simp, by rw [γInAB_def]; norm_num, by rw [γOutA_def, γOutBC_def]; norm_num⟩⟩
@[simp] theorem xTopMidA_val : xTopMidA.1 = (0, 19 / 4) := by rfl

private lemma circle_c45_mem :
    (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) ∈
      Submonoid.unitSphere ℂ := by
  suffices h : ‖((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I‖ = 1 by
    simpa [Submonoid.unitSphere] using h
  rw [Complex.norm_def, Complex.normSq_apply]
  have hsq : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) + Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa using congrArg Real.sqrt hsq

/-- Explicit evaluation `gapCoverBA (5 / 2, 5 / 2) = (0, 19 / 4)`. -/
theorem gapCoverBA_xDiagB : gapCoverBA xDiagB = xTopMidA := by
  let c45 : Circle :=
    ⟨((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I, circle_c45_mem⟩
  let cI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  let sHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hc45_pair : ((c45 : ℂ).re, (c45 : ℂ).im) = (Real.sqrt 2 / 2) • ((1 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp [c45]) (by simp [c45])
  have hrt : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
  have hB' : gapBHomeomorph.symm (c45, sHalf) = xDiagB := Subtype.ext <| by
    rw [gapBHomeomorph_symm_val, hc45_pair, hom_γInAB _ hrt, hom_γOutBC _ hrt, xDiagB_val]
    have h1 : γInAB (1, 1) = 1 / 2 := by rw [γInAB_def]; norm_num
    have h2 : γOutBC (1, 1) = 1 / 3 := by rw [γOutBC_def]; norm_num
    rw [h1, h2]
    refine Prod.ext ?_ ?_ <;>
      (dsimp [sHalf]; field_simp [hrt.ne']; ring)
  have hB : gapBHomeomorph xDiagB = (c45, sHalf) := by rw [← hB', gapBHomeomorph.apply_symm_apply]
  have hcI_pair : ((cI : ℂ).re, (cI : ℂ).im) = ((0 : ℝ), (1 : ℝ)) :=
    Prod.ext (by simp [cI]) (by simp [cI])
  have hA : gapAHomeomorph.symm (cI, sHalf) = xTopMidA := Subtype.ext <| by
    rw [gapAHomeomorph_symm_val, hcI_pair, xTopMidA_val]
    have h1 : γInAB (0, 1) = 2 / 9 := by rw [γInAB_def]; norm_num
    have h2 : γOutA (0, 1) = 1 / 5 := by rw [γOutA_def, γOutBC_def]; norm_num
    rw [h1, h2]; refine Prod.ext ?_ ?_ <;> (dsimp [sHalf]; norm_num)
  have hsqC : c45 ^ 2 = cI := Subtype.ext <| by
    change (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I) ^ 2 =
      Complex.I
    rw [Complex.ext_iff]; simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    exact ⟨by ring, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]⟩
  rw [gapCoverBA_def]; dsimp; rw [hB, Prod.map_apply, id_eq, hsqC, hA]

private lemma mem_starVisible_gapA_topMid_nonneg {p : ↥gapA} (hp : 0 ≤ p.1.1) :
    p ∈ starVisible gapA xTopMidA ↔
      p.1.1 ≤ 3 ∧ (p.1.1 ≤ 2 → 0 ≤ p.1.2) ∧ (2 ≤ p.1.1 → 38 ≤ 9 * p.1.1 + 8 * p.1.2) := by
  rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
  have ⟨_, hIn, hOut⟩ := mem_starAnnulus_iff.1 (gapA_def ▸ hmem)
  rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h, γOutBC_def] at hOut
  rw [max_le_iff, max_le_iff, min_le_iff, abs_of_nonneg hp] at hOut
  rw [γInAB_def] at hIn; rw [le_max_iff, abs_of_nonneg hp] at hIn
  have h23 : 2 * x + 3 * |y| ≤ 15 := by linarith [hOut.1]
  constructor
  · intro hvis
    have hvis' : ∀ t : I, (1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y) ∈ gapA :=
      fun t ↦ xTopMidA_val ▸ (mem_starVisible_iff.1 hvis) t
    have hxy0 : x ≤ 2 → 0 ≤ y := fun hx2 ↦ by_contra fun hy ↦ by
      have hy' := not_le.1 hy; have hden : 0 < 19 / 4 - y := by linarith
      have h19 : 19 - 4 * y ≠ 0 := by linarith
      have hq := (mem_starAnnulus_iff.1 (gapA_def ▸
        hvis' ⟨(19 / 4) / (19 / 4 - y), by positivity, (div_le_one hden).2 (by linarith)⟩)).2.1
      have hpt : (1 - (19 / 4) / (19 / 4 - y)) • ((0 : ℝ), (19 / 4 : ℝ)) +
          ((19 / 4) / (19 / 4 - y)) • (x, y) = (19 * x / (19 - 4 * y), 0) :=
        Prod.ext (by change (1 - (19 / 4) / (19 / 4 - y)) * 0 +
            ((19 / 4) / (19 / 4 - y)) * x = _; field_simp [hden.ne', h19]; ring)
          (by change (1 - (19 / 4) / (19 / 4 - y)) * (19 / 4) +
            ((19 / 4) / (19 / 4 - y)) * y = 0; field_simp [hden.ne', h19]; ring)
      rw [hpt, γInAB_def, abs_zero, add_zero,
        abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hp) (by linarith))] at hq
      have hlt2 : 19 * x / (19 - 4 * y) < 2 := (div_lt_iff₀ (by linarith)).2 (by nlinarith)
      rcases le_max_iff.1 hq with _ | h1 <;> [linarith; linarith [(le_div_iff₀ (by norm_num)).1 h1]]
    have h38 : 2 ≤ x → 38 ≤ 9 * x + 8 * y := fun hx2 ↦ by_contra fun hlt ↦ by
      by_cases hneg : 19 * x + 8 * y < 38
      · have hy' : y < 0 := by linarith
        have hden : 0 < 19 / 4 - y := by linarith
        have h19 : 19 - 4 * y ≠ 0 := by linarith
        have hq := (mem_starAnnulus_iff.1 (gapA_def ▸
          hvis' ⟨(19 / 4) / (19 / 4 - y), by positivity, (div_le_one hden).2 (by linarith)⟩)).2.1
        have hpt : (1 - (19 / 4) / (19 / 4 - y)) • ((0 : ℝ), (19 / 4 : ℝ)) +
            ((19 / 4) / (19 / 4 - y)) • (x, y) = (19 * x / (19 - 4 * y), 0) :=
          Prod.ext (by change (1 - (19 / 4) / (19 / 4 - y)) * 0 +
              ((19 / 4) / (19 / 4 - y)) * x = _; field_simp [hden.ne', h19]; ring)
            (by change (1 - (19 / 4) / (19 / 4 - y)) * (19 / 4) +
              ((19 / 4) / (19 / 4 - y)) * y = 0; field_simp [hden.ne', h19]; ring)
        rw [hpt, γInAB_def, abs_zero, add_zero,
          abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num) hp) (by linarith))] at hq
        have hlt2 : 19 * x / (19 - 4 * y) < 2 := (div_lt_iff₀ (by linarith)).2 (by linarith)
        rcases le_max_iff.1 hq with _ | h1
        · linarith
        · linarith [(le_div_iff₀ (by norm_num)).1 h1]
      · obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half 1 (38 - (9 * x + 8 * y)) (19 - 4 * y)
          one_pos (by linarith) (by linarith [le_abs_self y])
        have hq := (mem_starAnnulus_iff.1 (gapA_def ▸
          vis_pt_from_y0 (2 - ε) hvis' (by linarith) (by linarith) (by linarith))).2.1
        rw [γInAB_def, abs_of_nonneg (by linarith), le_max_iff] at hq
        rcases hq with _ | h1; · linarith
        · have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).1 h1)
            (by linarith : 0 ≤ x)
          dsimp only at hm
          rw [mul_add, abs_div, abs_of_pos (by linarith : 0 < x),
            mul_div_cancel₀ _ (by linarith : x ≠ 0)] at hm
          rcases abs_cases (19 / 4 * (x - (2 - ε)) + (2 - ε) * y) with ⟨h_abs, _⟩ | ⟨h_abs, _⟩
          · rw [h_abs] at hm
            nlinarith only [hm, hε, hε2, hlt, hx2,
              show 2 * (x * (9 / 2) - (x * (2 - ε) + (19 / 4 * (x - (2 - ε)) + (2 - ε) * y))) =
                (38 - (9 * x + 8 * y)) / 2 + ε * (2 * x) - ε * (19 / 2 - 2 * y) by ring]
          · rw [h_abs] at hm
            nlinarith only [hm, hε, hneg, hx2, h23, le_abs_self y,
              show x * (9 / 2) - (x * (2 - ε) - (19 / 4 * (x - (2 - ε)) + (2 - ε) * y)) =
                (29 * x + 8 * y - 38) / 4 + ε * (19 / 4 + x - y) by ring]
    refine ⟨by_contra fun hx3 ↦ ?_, hxy0, h38⟩
    have hx3' := not_le.1 hx3
    have hy1 : |y| ≤ 1 := hOut.2.2.elim (fun _ ↦ by linarith) id
    have h9 : 38 ≤ 9 * x + 8 * y := h38 (by linarith)
    obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half ((x - 3) / 2) (5 * x + 4 * y - 19) (19 / 4 - y)
      (by linarith) (by linarith) (by linarith [le_abs_self y])
    have hq := (mem_starAnnulus_iff.1 (gapA_def ▸
      vis_pt_from_y0 (3 + ε) hvis' (by linarith) (by linarith) (by linarith))).2.2
    rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 ≤ 3 + ε) h,
      γOutBC_def, abs_of_pos (by linarith)] at hq
    rcases min_le_iff.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) with
      _ | h1; · linarith
    · have hm := le_trans (le_abs_self _) h1; rw [div_le_one (by linarith)] at hm; linarith
  · rw [mem_starVisible_iff]; rintro ⟨hx3, h1, h2⟩ t
    rw [xTopMidA_val]; set τ : ℝ := (t : ℝ); set qx := τ * x; set qy := (1 - τ) * (19 / 4) + τ * y
    have ht0 : 0 ≤ τ := t.2.1; have ht1 : τ ≤ 1 := t.2.2
    rw [show (1 - τ) • ((0 : ℝ), (19 / 4 : ℝ)) + τ • (x, y) = (qx, qy) by ext <;> simp [qx, qy]]
    have hInq : 1 ≤ γInAB (qx, qy) := by
      rw [γInAB_def, abs_of_nonneg (mul_nonneg ht0 hp)]
      by_cases h2q : 2 ≤ qx; · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 ?_)
        change _ ≤ qx + |qy|
        refine le_trans ?_ (add_le_add le_rfl (le_abs_self qy))
        by_cases hx2 : x ≤ 2
        · have hxy : 9 / 2 ≤ x + y := hIn.elim (fun h' ↦ by have := h2 (by linarith); linarith)
            fun h' ↦ by
              rw [abs_of_nonneg (h1 hx2), le_div_iff₀ (by norm_num)] at h'; linarith
          nlinarith only [ht0, ht1, hxy, show qx + qy = (1 - τ) * (19 / 4) + τ * (x + y) by
            dsimp [qx, qy]; ring]
        · have hqx2 : qx ≤ 2 := (not_le.1 h2q).le
          nlinarith only [ht0, not_lt.1 (not_le.1 hx2).le.not_gt, hqx2,
            mul_nonneg (mul_nonneg ht0 (by linarith : 0 ≤ x))
              (sub_nonneg.2 (h2 (le_of_not_ge hx2))),
            show 2 * x * (4 * (qx + qy) - 18) =
              (2 - qx) * x + qx * (9 * x + 8 * y - 38) by dsimp [qx, qy]; ring]
    have hOutq : γOutA (qx, qy) ≤ 1 := by
      rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd (mul_nonneg ht0 hp) h,
        γOutBC_def, abs_of_nonneg (mul_nonneg ht0 hp)]
      have habs : |qy| ≤ (1 - τ) * (19 / 4) + τ * |y| := (abs_add_le _ _).trans
        (add_le_add (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_mul, abs_of_nonneg ht0]))
      exact max_le (by dsimp [qx]; nlinarith only [ht0, ht1, h23, habs])
        (max_le (by nlinarith only [ht0, ht1, hx3])
          (min_le_of_left_le (by nlinarith only [ht0, ht1, hx3])))
    exact gapA_def ▸ mem_starAnnulus_iff.2
      ⟨fun h0 ↦ by rw [h0, γInAB_def] at hInq; simp at hInq; linarith, hInq, hOutq⟩

private lemma mem_gapA_of_nonpos {x y : ℝ} (hx0 : x ≤ 0) (hm : (x, y) ∈ gapA) : -3 ≤ x := by
  have hOut := (mem_starAnnulus_iff.1 (gapA_def ▸ hm)).2.2; rw [γOutA_def] at hOut
  rcases eq_or_lt_of_le hx0 with rfl | hx
  · norm_num
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge, max_le_iff] at hOut; linarith

private lemma mem_starVisible_gapA_topMid_of_nonpos {q : ↥gapA} (hq : q.1.1 ≤ 0) :
    q ∈ starVisible gapA xTopMidA ↔
      (|q.1.1| ≤ 2 → 0 ≤ q.1.2) ∧ (2 ≤ |q.1.1| → 38 ≤ 9 * |q.1.1| + 8 * q.1.2) := by
  rcases q with ⟨⟨x, y⟩, hmem⟩; dsimp at hq ⊢
  have hmem' := mem_starAnnulus_iff.1 (gapA_def ▸ hmem)
  have hx3 : -3 ≤ x := mem_gapA_of_nonpos hq hmem
  have hrefl : reflX (x, y) ∈ gapA := by
    rw [gapA_def, mem_starAnnulus_iff]
    refine ⟨fun h ↦ hmem'.1 (by dsimp [reflX] at h; ext <;> simp_all),
      by simpa only [γInAB_def, reflX, abs_neg] using hmem'.2.1, ?_⟩
    dsimp [reflX]
    rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 ≤ -x) h,
      γOutBC_def, abs_of_nonneg (by linarith : 0 ≤ -x)]
    rcases eq_or_lt_of_le hq with rfl | hx
    · have hO := hmem'.2.2; rw [γOutA_def, γOutBC_def] at hO; simpa using hO
    · have hOut := hmem'.2.2
      rw [γOutA_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge, max_le_iff] at hOut
      exact max_le (by linarith [hOut.1])
        (max_le (by linarith) (min_le_of_left_le (by linarith)))
  have hiff : ⟨(x, y), hmem⟩ ∈ starVisible gapA xTopMidA ↔
      (⟨reflX (x, y), hrefl⟩ : ↥gapA) ∈ starVisible gapA xTopMidA := by
    simp only [mem_starVisible_iff]; constructor <;> intro h t
    · have ht := h t
      have ht' : (1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y) ∈
          StarAnnulus γOutA γInAB := by
        rw [← gapA_def]; exact ht
      rw [mem_starAnnulus_iff] at ht'
      have hqx : ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y)).1 ≤ 0 := by
        dsimp; nlinarith [t.2.1]
      have hx_le : -3 ≤ ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y)).1 :=
        mem_gapA_of_nonpos hqx ht
      rw [xTopMidA_val, gapA_def, mem_starAnnulus_iff]
      refine ⟨fun h0 ↦ ht'.1 ?_, ?_, ?_⟩
      · dsimp [reflX] at h0; ext <;> dsimp <;> linarith [congrArg Prod.fst h0, congrArg Prod.snd h0]
      · have htIn := ht'.2.1; rw [γInAB_def] at htIn ⊢; dsimp [reflX] at htIn ⊢
        rwa [show (1 - (t : ℝ)) * 0 + (t : ℝ) * (-x) =
          -((1 - (t : ℝ)) * 0 + (t : ℝ) * x) by ring, abs_neg]
      · have hrx_nn : 0 ≤ ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • reflX (x, y)).1 :=
          by dsimp [reflX]; nlinarith [t.2.1]
        rw [γOutA_def, ite_eq_left_iff.mpr fun h' ↦ absurd hrx_nn h', γOutBC_def]
        rcases eq_or_lt_of_le hqx with hx0 | hqx'
        · have hOut := ht'.2.2
          rw [γOutA_def, ite_eq_left_iff.mpr fun h'' ↦ absurd hx0.symm.le h'',
            γOutBC_def, hx0, abs_zero] at hOut
          have hrx0 : ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • reflX (x, y)).1 = 0 :=
            by dsimp [reflX]; dsimp at hx0; linarith
          rw [hrx0, abs_zero]
          dsimp [reflX] at hOut ⊢; simpa using hOut
        · have hOut := ht'.2.2
          rw [γOutA_def, ite_eq_right_iff.mpr fun h'' ↦ absurd h'' hqx'.not_ge,
            max_le_iff] at hOut
          rw [abs_of_nonneg hrx_nn]
          dsimp [reflX] at hOut hrx_nn hx_le hqx' ⊢
          exact max_le (by linarith [hOut.1])
            (max_le (by linarith) (min_le_of_left_le (by linarith)))
    · have ht := h t; rw [xTopMidA_val] at ht ⊢
      have ht' := mem_starAnnulus_iff.1 (gapA_def ▸ ht)
      have hqx : 0 ≤ ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • reflX (x, y)).1 := by
        dsimp [reflX]; nlinarith [t.2.1]
      have hOut := ht'.2.2
      rw [γOutA_def, ite_eq_left_iff.mpr fun h' ↦ absurd hqx h', γOutBC_def,
        max_le_iff, max_le_iff, min_le_iff, abs_of_nonneg hqx] at hOut
      have hqx3 : -3 ≤ ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y)).1 := by
        dsimp; nlinarith [t.2.1, t.2.2, hx3]
      rw [gapA_def, mem_starAnnulus_iff]; refine ⟨fun h0 ↦ ht'.1 ?_, ?_, ?_⟩
      · dsimp [reflX]
        have hf := congrArg Prod.fst h0; have hs := congrArg Prod.snd h0
        dsimp at hf hs; exact Prod.ext (by linarith) (by linarith)
      · have htIn := ht'.2.1; rw [γInAB_def] at htIn ⊢; dsimp [reflX] at htIn ⊢
        rwa [show (1 - (t : ℝ)) * 0 + (t : ℝ) * x =
          -((1 - (t : ℝ)) * 0 + (t : ℝ) * (-x)) by ring, abs_neg]
      · have hqx_le : ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • (x, y)).1 ≤ 0 := by
          dsimp; nlinarith [t.2.1]
        rcases eq_or_lt_of_le hqx_le with hx0 | hqx_lt
        · rw [γOutA_def, ite_eq_left_iff.mpr fun h0 ↦ absurd hx0.symm.le h0,
            γOutBC_def, hx0, abs_zero]
          have hrx0 : ((1 - (t : ℝ)) • ((0 : ℝ), (19 / 4 : ℝ)) + (t : ℝ) • reflX (x, y)).1 = 0 :=
            by dsimp [reflX]; dsimp at hx0; linarith
          rw [hrx0] at hOut
          dsimp [reflX] at hOut ⊢
          exact max_le (by linarith [hOut.1])
            (max_le (by norm_num) (min_le_of_left_le (by norm_num)))
        · rw [γOutA_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hqx_lt.not_ge]
          dsimp [reflX] at hOut ⊢
          dsimp at hOut hqx3 ⊢
          exact max_le (by linarith [hOut.1]) (by linarith)
  rw [hiff, mem_starVisible_gapA_topMid_nonneg (by dsimp [reflX]; linarith)]
  simp only [reflX, abs_of_nonpos hq]; exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, h2⟩⟩

private lemma mem_starVisible_gapA_topMid_abs (q : ↥gapA) :
    q ∈ starVisible gapA xTopMidA ↔
      q.1.1 ≤ 3 ∧ (|q.1.1| ≤ 2 → 0 ≤ q.1.2) ∧ (2 ≤ |q.1.1| → 38 ≤ 9 * |q.1.1| + 8 * q.1.2) := by
  rcases le_total 0 q.1.1 with h | h
  · rw [abs_of_nonneg h]; exact mem_starVisible_gapA_topMid_nonneg h
  · rw [mem_starVisible_gapA_topMid_of_nonpos h]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1, h2⟩, fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩⟩

private lemma shadowSeg_gapA_topMid_sub : shadowSeg 2 3 (-(9 / 8)) (19 / 4) ⊆ gapA := by
  intro _ h; rw [mem_shadowSeg_iff] at h
  rw [gapA_def, mem_starAnnulus_iff]
  refine ⟨fun h0 ↦ by rw [h0] at h; dsimp at h; linarith [h.1.1], ?_, ?_⟩
  · rw [γInAB_def]
    exact le_max_of_le_left (by rw [abs_of_nonneg (by linarith [h.1.1])]; linarith [h.1.1])
  · rw [γOutA_def, ite_eq_left_iff.mpr fun hx ↦ absurd (by linarith [h.1.1]) hx,
      γOutBC_def, abs_of_nonneg (by linarith [h.1.1]), abs_of_nonneg (by linarith [h.1.2, h.2])]
    exact max_le (by linarith [h.1.1, h.1.2, h.2]) (max_le (by linarith [h.1.2])
      (min_le_of_left_le (by linarith [h.1.2])))

private lemma shadowSeg_gapA_topMid_left_sub : shadowSeg (-3) (-2) (9 / 8) (19 / 4) ⊆ gapA := by
  intro _ h; rw [mem_shadowSeg_iff] at h
  rw [gapA_def, mem_starAnnulus_iff]
  refine ⟨fun h0 ↦ by rw [h0] at h; dsimp at h; linarith [h.1.2], ?_, ?_⟩
  · rw [γInAB_def]
    exact le_max_of_le_left (by rw [abs_of_nonpos (by linarith [h.1.2])]; linarith [h.1.2])
  · rw [γOutA_def, ite_eq_right_iff.mpr fun hx ↦ absurd hx (by linarith [h.1.2]),
      abs_of_nonneg (by linarith [h.1.1, h.2])]
    exact max_le (by linarith [h.1.1, h.1.2, h.2]) (by linarith [h.1.1])

/-- Exact 2-segment frontier of `starVisible gapA xTopMidA` (`starGapCount = 2`). -/
theorem starFrontier_gapA_xTopMidA : starFrontier gapA xTopMidA =
    {p | p.1 ∈ shadowSeg (-3) (-2) (9 / 8) (19 / 4) ∪
      shadowSeg 2 3 (-(9 / 8)) (19 / 4)} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩
    have hIn := (mem_starAnnulus_iff.1 (gapA_def ▸ hmem)).2.1; rw [γInAB_def] at hIn
    obtain ⟨hx3, h1, h2⟩ := (mem_starVisible_gapA_topMid_abs ⟨(x, y), hmem⟩).1
      (mem_starVisible_of_frontier isClosed_gapA hF)
    dsimp at hx3 h1 h2
    by_contra hnot; push Not at hnot
    by_cases hax : |x| < 2
    · have hy52 : 5 / 2 < y := by
        rcases le_max_iff.1 hIn with _ | h'; · linarith
        · rw [abs_of_nonneg (h1 hax.le)] at h'; linarith
      exact not_frontier_open₂ hF (fun q ↦ |q.1|) (fun _ ↦ 2) (fun _ ↦ 0) Prod.snd
        ⟨hax, by linarith⟩ fun q hq ↦ (mem_starVisible_gapA_topMid_abs q).2
          ⟨by linarith [(abs_lt.1 hq.1).2], fun _ ↦ hq.2.le, fun h ↦ absurd h hq.1.not_ge⟩
    · have hax2 : 2 ≤ |x| := not_lt.1 hax
      rcases le_total 0 x with hp | hp
      · have hx2 : 2 ≤ x := by rwa [abs_of_nonneg hp] at hax2
        have h38 : 38 < 9 * x + 8 * y := lt_of_le_of_ne
          (by have h' := h2 hax2; rwa [abs_of_nonneg hp] at h') fun _ ↦
          hnot.2 (mem_shadowSeg_iff.2 ⟨⟨hx2, hx3⟩, by linarith⟩)
        exact not_frontier_open₂ hF (fun _ ↦ 0) Prod.fst (fun _ ↦ 0)
          (fun q ↦ min (q.2 - 1) (9 * q.1 + 8 * q.2 - 38))
          ⟨by dsimp; linarith, lt_min (by dsimp; linarith) (by dsimp; linarith)⟩
          fun q hq ↦ (mem_starVisible_gapA_topMid_nonneg hq.1.le).2
            ⟨by_contra fun hq3 ↦ by
              have hOut : γOutA q.1 ≤ 1 :=
                (mem_starAnnulus_iff.1 (by rw [← gapA_def]; exact q.2)).2.2
              rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd hq.1.le h] at hOut
              linarith [abs_fst_le_three_of_γOutBC hOut (by linarith [(lt_min_iff.1 hq.2).1]),
                abs_of_pos hq.1, not_le.1 hq3],
            fun _ ↦ by linarith [(lt_min_iff.1 hq.2).1],
            fun _ ↦ by linarith [(lt_min_iff.1 hq.2).2]⟩
      · have hx_neg : x ≤ -2 := by rw [abs_of_nonpos hp] at hax2; linarith
        have hx3' : -3 ≤ x := mem_gapA_of_nonpos hp hmem
        have h38 : 38 < 9 * (-x) + 8 * y := lt_of_le_of_ne
          (by have h' := h2 hax2; rwa [abs_of_nonpos hp] at h')
          fun _ ↦ hnot.1 (mem_shadowSeg_iff.2 ⟨⟨hx3', hx_neg⟩, by linarith⟩)
        exact not_frontier_open₂ hF Prod.fst (fun _ ↦ 0) (fun _ ↦ 0)
          (fun q ↦ min (q.2 - 1) (9 * (-q.1) + 8 * q.2 - 38))
          ⟨by dsimp; linarith, lt_min (by dsimp; linarith) (by dsimp; linarith)⟩
          fun q hq ↦ (mem_starVisible_gapA_topMid_of_nonpos hq.1.le).2
            ⟨fun _ ↦ by linarith [(lt_min_iff.1 hq.2).1], fun _ ↦ by
              rw [abs_of_nonpos hq.1.le]; linarith [(lt_min_iff.1 hq.2).2]⟩
  · rintro (h | h)
    · refine shadowSeg_frontier_along isClosed_gapA (by norm_num) (9 / 8) (19 / 4) 1 0
        shadowSeg_gapA_topMid_left_sub
        (fun t ht hm ↦ (mem_starVisible_gapA_topMid_of_nonpos (by linarith [ht.2])).2
          ⟨fun _ ↦ by linarith [ht.1, ht.2],
           fun _ ↦ by rw [abs_of_nonpos (by linarith [ht.2])]; linarith⟩)
        (fun t ht ↦ ⟨(-2 - t) / 2, by linarith [ht.2], fun δ hδ0 hδ ↦ by
          have hm : (t + 1 * δ, 9 / 8 * t + 19 / 4 + 0 * δ) ∈ gapA := by
            rw [gapA_def, mem_starAnnulus_iff]
            refine ⟨fun h0 ↦ by simp at h0; linarith [ht.1, hδ0], ?_, ?_⟩
            · rw [γInAB_def]; dsimp only
              rw [show t + 1 * δ = t + δ by ring]
              exact le_max_of_le_left
                (by rw [abs_of_nonpos (by linarith [ht.2, hδ])]; linarith [ht.2, hδ])
            · rw [γOutA_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [ht.2, hδ]),
                abs_of_nonneg (by linarith [ht.1, ht.2])]
              dsimp only
              exact max_le (by linarith [ht.1, ht.2, hδ0]) (by linarith [ht.1, hδ0])
          refine ⟨hm, fun hq ↦ by
            have hh := ((mem_starVisible_gapA_topMid_of_nonpos (by linarith [ht.2, hδ])).1 hq).2
              (by rw [abs_of_nonpos (by linarith [ht.2, hδ])]; linarith [ht.2, hδ])
            rw [abs_of_nonpos (by linarith [ht.2, hδ])] at hh; dsimp at hh; linarith⟩⟩) p h
    · refine shadowSeg_frontier_along isClosed_gapA (by norm_num) (-(9 / 8)) (19 / 4) (-1) 0
        shadowSeg_gapA_topMid_sub
        (fun t ht hm ↦ (mem_starVisible_gapA_topMid_nonneg (by linarith [ht.1])).2
          ⟨ht.2.le, fun _ ↦ by linarith [ht.1, ht.2], fun _ ↦ by linarith⟩)
        (fun t ht ↦ ⟨(t - 2) / 2, by linarith [ht.1], fun δ hδ0 hδ ↦ by
          have hm : (t + -1 * δ, -(9 / 8) * t + 19 / 4 + 0 * δ) ∈ gapA := by
            rw [gapA_def, mem_starAnnulus_iff]
            refine ⟨fun h0 ↦ by simp at h0; linarith [ht.2, hδ0], ?_, ?_⟩
            · rw [γInAB_def]; dsimp only
              exact le_max_of_le_left
                (by rw [abs_of_nonneg (by linarith [ht.1, hδ])]; linarith [ht.1, hδ])
            · rw [γOutA_def, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht.1, hδ]) h,
                γOutBC_def, abs_of_nonneg (by linarith [ht.1, hδ]),
                abs_of_nonneg (by linarith [ht.1, ht.2])]
              dsimp only
              exact max_le (by linarith [ht.1, ht.2, hδ0]) (max_le (by linarith [ht.2, hδ0])
                (min_le_of_left_le (by linarith [ht.2, hδ0])))
          refine ⟨hm, fun hq ↦ by
            have hh := ((mem_starVisible_gapA_topMid_nonneg (by linarith [ht.1, hδ])).1 hq).2.2
              (by linarith [ht.1, hδ])
            dsimp at hh; linarith⟩⟩) p h

/-- At `gapCoverBA xDiagB = (0, 19 / 4)` in `gapA`, `starGapCount` equals `2`. -/
theorem starGapCount_gapA_xTopMidA : starGapCount gapA xTopMidA = 2 :=
  starGapCount_shadowSeg2 (by norm_num) (by norm_num) _ _ _ _
    (Set.disjoint_left.2 fun _ h1 h2 ↦ by
      rw [mem_shadowSeg_iff] at h1 h2; linarith [h1.1.2, h2.1.1])
    shadowSeg_gapA_topMid_left_sub shadowSeg_gapA_topMid_sub starFrontier_gapA_xTopMidA

private lemma mem_starVisible_gapB_xDiagB {p : ↥gapB} : p ∈ starVisible gapB xDiagB ↔
    (p.1.1 ≤ 0 → 45 / 2 ≤ 4 * p.1.1 + 5 * p.1.2) ∧
    (0 ≤ p.1.1 → p.1.1 < 2 → 0 ≤ p.1.2 ∨ p.1.2 ≤ 10 * p.1.1 - 45 / 2) ∧
    (3 < p.1.1 → 3 * p.1.1 + p.1.2 ≤ 10) := by
  rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp
  have ⟨_, hIn, hOut⟩ := mem_starAnnulus_iff.1 (gapB_def ▸ hmem)
  rw [γOutBC_def] at hOut; rw [γInAB_def] at hIn
  rw [max_le_iff, max_le_iff, min_le_iff] at hOut; rw [le_max_iff] at hIn
  have h23 : 2 * |x| + 3 * |y| ≤ 15 := by linarith [hOut.1]
  have hx4 : |x| ≤ 4 := by linarith [hOut.2.1]
  constructor
  · intro hvis
    have hvis' : ∀ t : I, (1 - (t : ℝ)) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) + (t : ℝ) • (x, y) ∈ gapB :=
      fun t ↦ xDiagB_val ▸ (mem_starVisible_iff.1 hvis) t
    refine ⟨fun hx0 ↦ by_contra fun hlt ↦ ?_, fun hx0 hx2 ↦ by_contra fun hnot ↦ ?_,
      fun hx3 ↦ by_contra fun hgt ↦ ?_⟩
    · by_cases hneg : 14 * x - 5 * y < 45 / 2
      · have hq := (mem_starAnnulus_iff.1 (gapB_def ▸
          vis_pt_from_x52 0 hvis' (by linarith) hx0 (by norm_num))).2.1
        rw [γInAB_def, abs_zero, zero_add, le_max_iff] at hq
        rcases hq with h1 | h1; · norm_num at h1
        · have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).1 h1)
            (by linarith : 0 ≤ 5 / 2 - x)
          dsimp only at hm
          rw [abs_div, abs_of_pos (by linarith : 0 < 5 / 2 - x),
            mul_div_cancel₀ _ (by linarith : 5 / 2 - x ≠ 0), zero_sub, sub_zero] at hm
          rcases abs_cases ((-x) * (5 / 2) + (5 / 2) * y) with ⟨habs, _⟩ | ⟨habs, _⟩
          · rw [habs] at hm
            nlinarith only [hm, hlt, show 4 * x + 5 * y - 45 / 2 =
              2 * (((-x) * (5 / 2) + 5 / 2 * y) - 9 / 2 * (5 / 2 - x)) by ring]
          · rw [habs] at hm
            nlinarith only [hm, hneg, show 14 * x - 5 * y - 45 / 2 =
              2 * (-((-x) * (5 / 2) + 5 / 2 * y) - 9 / 2 * (5 / 2 - x)) by ring]
      · have hy0 : y < 0 := by linarith
        obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half 1 (45 / 2 - (10 * x - y)) (5 / 2 - y)
          one_pos (by linarith [(abs_le.1 (by linarith : |y| ≤ (15 - 2 * |x|) / 3)).1,
            abs_of_nonpos hx0]) (by linarith)
        have hq := (mem_starAnnulus_iff.1 (gapB_def ▸
          vis_pt_from_x52 (2 - ε) hvis' (by linarith) (by linarith) (by linarith))).2.1
        rw [γInAB_def, abs_of_nonneg (by linarith), le_max_iff] at hq
        rcases hq with h1 | h1; · linarith
        · have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).1 h1)
            (by linarith : 0 ≤ 5 / 2 - x)
          dsimp only at hm
          rw [mul_add, abs_div, abs_of_pos (by linarith : 0 < 5 / 2 - x),
            mul_div_cancel₀ _ (by linarith : 5 / 2 - x ≠ 0)] at hm
          rcases abs_cases ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y) with
            ⟨h_abs, _⟩ | ⟨h_abs, _⟩
          · rw [h_abs] at hm
            nlinarith only [hm, hε, hy0, hx0, show (5 / 2 - x) * (9 / 2) -
              ((5 / 2 - x) * (2 - ε) + ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y)) =
              (5 / 2 - y) / 2 + ε * (5 / 2 - x + 5 / 2 - y) by ring]
          · rw [h_abs] at hm
            nlinarith only [hm, hε, hε2, hx0,
              show 2 * ((5 / 2 - x) * (9 / 2) - ((5 / 2 - x) * (2 - ε) -
                ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y))) =
                45 / 2 - (10 * x - y) + 2 * ε * (5 / 2 - x) - 2 * ε * (5 / 2 - y) by ring]
    · push Not at hnot; have hy0 : y < 0 := hnot.1
      obtain ⟨ε, hε, hεm, hε2⟩ := exists_eps_half (min 1 (2 - x)) (y - (10 * x - 45 / 2))
        (5 / 2 - y) (lt_min one_pos (by linarith)) (by linarith) (by linarith)
      have hε' : ε ≤ 1 ∧ ε ≤ 2 - x := ⟨hεm.trans (min_le_left _ _), hεm.trans (min_le_right _ _)⟩
      have hq := (mem_starAnnulus_iff.1 (gapB_def ▸
        vis_pt_from_x52 (2 - ε) hvis' (by linarith) (by linarith) (by linarith))).2.1
      rw [γInAB_def, abs_of_nonneg (by linarith), le_max_iff] at hq
      rcases hq with h1 | h1; · linarith
      · have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).1 h1)
          (by linarith : 0 ≤ 5 / 2 - x)
        dsimp only at hm
        rw [mul_add, abs_div, abs_of_pos (by linarith : 0 < 5 / 2 - x),
          mul_div_cancel₀ _ (by linarith : 5 / 2 - x ≠ 0)] at hm
        rcases abs_cases ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y) with
          ⟨h_abs, _⟩ | ⟨h_abs, _⟩
        · rw [h_abs] at hm
          nlinarith only [hm, hε, hy0, hx0, hx2, show (5 / 2 - x) * (9 / 2) -
            ((5 / 2 - x) * (2 - ε) + ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y)) =
            (5 / 2 - y) / 2 + ε * (5 / 2 - x + 5 / 2 - y) by ring]
        · rw [h_abs] at hm
          nlinarith only [hm, hε, hε2, hx2,
            show 2 * ((5 / 2 - x) * (9 / 2) - ((5 / 2 - x) * (2 - ε) -
              ((2 - ε - x) * (5 / 2) + (5 / 2 - (2 - ε)) * y))) =
              y - (10 * x - 45 / 2) + 2 * ε * (5 / 2 - x) - 2 * ε * (5 / 2 - y) by ring]
    · have hy1 : |y| ≤ 1 := hOut.2.2.elim (fun h ↦ by
        rw [abs_of_pos (by linarith)] at h; linarith) id
      obtain ⟨ε, hε, _, hε2⟩ := exists_eps_half ((x - 3) / 2) ((3 * x + y - 10) / 2) (5 / 2 - y)
        (by linarith) (by linarith) (by linarith [le_abs_self y])
      have hq := (mem_starAnnulus_iff.1 (gapB_def ▸
        vis_pt_from_x52_gt (3 + ε) hvis' (by linarith) (by linarith) (by linarith))).2.2
      rw [γOutBC_def, abs_of_pos (by linarith)] at hq
      rcases min_le_iff.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) with
        h1 | h1; · linarith
      · dsimp only at h1; have hm := le_trans (le_abs_self _) h1
        rw [div_le_one (by linarith)] at hm; nlinarith only [hm, hε, hε2, hgt,
          show (x - (3 + ε)) * (5 / 2) + (3 + ε - 5 / 2) * y - (x - 5 / 2) =
            (3 * x + y - 10) / 2 - ε * (5 / 2 - y) by ring]
  · rw [mem_starVisible_iff]; rintro ⟨hL, hM, hR⟩ t
    rw [xDiagB_val]; set τ : ℝ := (t : ℝ)
    set qx := (1 - τ) * (5 / 2) + τ * x; set qy := (1 - τ) * (5 / 2) + τ * y
    have ht0 : 0 ≤ τ := t.2.1; have ht1 : τ ≤ 1 := t.2.2
    rw [show (1 - τ) • ((5 / 2 : ℝ), (5 / 2 : ℝ)) + τ • (x, y) = (qx, qy) by ext <;> simp [qx, qy]]
    have hOutq : γOutBC (qx, qy) ≤ 1 := by
      rw [γOutBC_def]
      have habsx : |qx| ≤ (1 - τ) * (5 / 2) + τ * |x| := (abs_add_le _ _).trans
        (add_le_add (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_mul, abs_of_nonneg ht0]))
      have habsy : |qy| ≤ (1 - τ) * (5 / 2) + τ * |y| := (abs_add_le _ _).trans
        (add_le_add (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_mul, abs_of_nonneg ht0]))
      refine max_le (by nlinarith only [ht0, ht1, h23, habsx, habsy])
        (max_le (by nlinarith only [ht0, ht1, hx4, habsx]) ?_)
      by_cases hq3 : |qx| ≤ 3; · exact min_le_of_left_le (by linarith)
      · have hx3 : 3 < x := by
          by_contra hx3'; have : |x| ≤ 3 := by
            rcases le_total 0 x with hx0 | hx0
            · rw [abs_of_nonneg hx0]; exact not_lt.1 hx3'
            · have hy45 := hL hx0; rw [abs_of_nonpos hx0] at h23 ⊢
              linarith [le_abs_self y]
          nlinarith only [ht0, ht1, habsx, this, not_le.1 hq3]
        have hqx_pos : 0 ≤ qx := by dsimp [qx]; nlinarith only [ht0, ht1, hx3]
        have h3x : 3 < qx := by rw [abs_of_nonneg hqx_pos] at hq3; exact not_le.1 hq3
        have hy1 : |y| ≤ 1 := hOut.2.2.elim (fun h ↦ by
          rw [abs_of_pos (by linarith)] at h; linarith) id
        exact min_le_of_right_le (abs_le.2
          ⟨by dsimp [qy]; nlinarith only [ht0, ht1, (abs_le.1 hy1).1], by
            nlinarith only [hR hx3, h3x, ht0, ht1, hx3,
              show 2 * ((x - 5 / 2) * (1 - qy)) =
                (10 - (3 * x + y)) + 2 * ((qx - 3) * (5 / 2 - y)) by dsimp [qx, qy]; ring,
              mul_nonneg (sub_pos.2 h3x).le (by linarith [(abs_le.1 hy1).2] : 0 ≤ 5 / 2 - y)]⟩)
    have hInq : 1 ≤ γInAB (qx, qy) := by
      rw [γInAB_def]; by_cases hq2 : 2 ≤ |qx|; · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 ?_)
        have hqx2 : |qx| < 2 := not_le.1 hq2
        have hx2 : x < 2 := by
          by_contra hx2'; dsimp [qx] at hqx2
          rw [abs_of_nonneg (by nlinarith only [ht0, ht1, not_lt.1 hx2'])] at hqx2
          nlinarith only [ht0, ht1, not_lt.1 hx2', hqx2]
        rcases le_total x 0 with hx0 | hx0
        · have hy45 : 45 / 2 ≤ 4 * x + 5 * y := hL hx0
          have hy_pos : 0 < y := by linarith
          have hxy : 9 / 2 ≤ -x + y := hIn.elim (fun h ↦ by linarith [abs_of_nonpos hx0])
            fun h ↦ by
              rw [abs_of_nonpos hx0, abs_of_pos hy_pos, le_div_iff₀ (by norm_num)] at h; linarith
          have hqy_pos : 0 ≤ qy := by dsimp [qy]; nlinarith only [ht0, ht1, hy_pos]
          rw [abs_of_nonneg hqy_pos]
          rcases le_total qx 0 with hqx0 | hqx0
          · rw [abs_of_nonpos hqx0]
            rcases eq_or_lt_of_le hx0 with rfl | hx_neg
            · have hτ1 : τ = 1 := by dsimp [qx] at hqx0; nlinarith only [ht1, hqx0]
              dsimp [qx, qy]; rw [hτ1]; linarith
            · have hqxx : x ≤ qx := by dsimp [qx]; nlinarith only [ht0, ht1, hx_neg]
              nlinarith only [hx_neg, hqx0, hqxx, hxy, hy45,
                mul_pos (by linarith : 0 < 2 * (-x)) (by linarith : 0 < 5 / 2 - x),
                mul_nonneg (neg_nonneg.2 hqx0)
                  (mul_nonneg (by linarith : 0 ≤ 5 / 2 - x) (sub_nonneg.2 hxy)),
                mul_nonneg (sub_nonneg.2 hqxx) (sub_nonneg.2 hy45),
                show 2 * (-x) * (5 / 2 - x) * (-qx + qy - 9 / 2) =
                  (-qx) * (2 * (5 / 2 - x) * (-x + y - 9 / 2)) +
                    (qx - x) * (4 * x + 5 * y - 45 / 2) by dsimp [qx, qy]; ring]
          · rw [abs_of_nonneg hqx0]
            have hq52 : qx ≤ 5 / 2 := by dsimp [qx]; nlinarith only [ht0, ht1, hx0]
            nlinarith only [ht0, ht1, hy45, hqx0, hq52, hx0,
              mul_nonneg hqx0 (by linarith : 0 ≤ 5 / 2 - x),
              mul_nonneg (sub_nonneg.2 hq52) (sub_nonneg.2 hy45),
              show 5 * (5 / 2 - x) * (qx + qy - 9 / 2) =
                qx * (5 / 2 - x) + (5 / 2 - qx) * (4 * x + 5 * y - 45 / 2) by
                dsimp [qx, qy]; ring]
        · have hqx_nn : 0 ≤ qx := by dsimp [qx]; nlinarith only [ht0, ht1, hx0]
          rw [abs_of_nonneg hqx_nn]
          rcases hM hx0 hx2 with hy0 | h10
          · have hxy : 9 / 2 ≤ x + y := hIn.elim (fun h ↦ by linarith [abs_of_nonneg hx0])
              fun h ↦ by
                rw [abs_of_nonneg hx0, abs_of_nonneg hy0, le_div_iff₀ (by norm_num)] at h; linarith
            have hqy0 : 0 ≤ qy := by dsimp [qy]; nlinarith only [ht0, ht1, hy0]
            rw [abs_of_nonneg hqy0]
            nlinarith only [ht0, ht1, hxy,
              show qx + qy = (1 - τ) * 5 + τ * (x + y) by dsimp [qx, qy]; ring]
          · have hy_neg : y < 0 := by linarith
            have hxy : 9 / 2 ≤ x - y := hIn.elim (fun h ↦ by linarith [abs_of_nonneg hx0])
              fun h ↦ by
                rw [abs_of_nonneg hx0, abs_of_neg hy_neg, le_div_iff₀ (by norm_num)] at h; linarith
            have hqx_lt2 : qx < 2 := by rwa [abs_of_nonneg hqx_nn] at hqx2
            have hqxx : x ≤ qx := by dsimp [qx]; nlinarith only [ht0, ht1, hx2]
            change _ ≤ qx + |qy|
            refine le_trans ?_ (add_le_add le_rfl (neg_le_abs qy))
            nlinarith only [hx2, hqx_lt2, hqxx, hxy, h10,
              mul_pos (by linarith : 0 < 2 * (2 - x)) (by linarith : 0 < 5 / 2 - x),
              mul_nonneg (mul_nonneg (sub_nonneg.2 hqx_lt2.le) (by linarith : 0 ≤ 5 / 2 - x))
                (sub_nonneg.2 hxy),
              mul_nonneg (sub_nonneg.2 hqxx) (sub_nonneg.2 h10),
              show 2 * (2 - x) * (5 / 2 - x) * (qx - qy - 9 / 2) =
                2 * (2 - qx) * (5 / 2 - x) * (x - y - 9 / 2) +
                  (qx - x) * (10 * x - 45 / 2 - y) by dsimp [qx, qy]; ring]
    exact gapB_def ▸ mem_starAnnulus_iff.2
      ⟨fun h0 ↦ by rw [h0, γInAB_def] at hInq; simp at hInq; linarith, hInq, hOutq⟩

private lemma segL_gapB_sub : shadowSeg (-(15 / 44)) 0 (-(4 / 5)) (9 / 2) ⊆ gapB := by
  intro _ h; rw [mem_shadowSeg_iff] at h
  rw [gapB_def, mem_starAnnulus_iff]
  refine ⟨fun h0 ↦ by rw [h0] at h; dsimp at h; linarith [h.1.2], ?_, ?_⟩
  · rw [γInAB_def]
    exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by
      rw [abs_of_nonpos h.1.2, abs_of_nonneg (by linarith [h.1.2, h.2])]; linarith [h.1.2, h.2]))
  · rw [γOutBC_def, abs_of_nonpos h.1.2, abs_of_nonneg (by linarith [h.1.2, h.2])]
    exact max_le (by linarith [h.1.1, h.2])
      (max_le (by linarith [h.1.1, h.1.2]) (min_le_of_left_le (by linarith [h.1.1])))

private lemma segM_gapB_sub : shadowSeg (15 / 8) 2 10 (-(45 / 2)) ⊆ gapB := by
  intro _ h; rw [mem_shadowSeg_iff] at h
  rw [gapB_def, mem_starAnnulus_iff]
  refine ⟨fun h0 ↦ by rw [h0] at h; dsimp at h; linarith [h.1.1], ?_, ?_⟩
  · rw [γInAB_def]
    exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by
      rw [abs_of_nonneg (by linarith [h.1.1]), abs_of_nonpos (by linarith [h.1.2, h.2])]
      linarith [h.1.2, h.2]))
  · rw [γOutBC_def, abs_of_nonneg (by linarith [h.1.1]),
      abs_of_nonpos (by linarith [h.1.2, h.2])]
    exact max_le (by linarith [h.1.1, h.2])
      (max_le (by linarith [h.1.2]) (min_le_of_left_le (by linarith [h.1.2])))

private lemma segR_gapB_sub : shadowSeg 3 (11 / 3) (-3) 10 ⊆ gapB := by
  rintro ⟨x, y⟩ h; rw [mem_shadowSeg_iff] at h; dsimp at h
  exact mem_gapB_of_two_le (by linarith [h.1.1]) (by linarith [h.1.2])
    (by rcases abs_cases y with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [h.1.1, h.1.2, h.2])
    (Or.inr (abs_le.2 ⟨by linarith [h.1.2, h.2], by linarith [h.1.1, h.2]⟩))

/-- Exact 3-segment frontier of `starVisible gapB xDiagB` (`starGapCount = 3`). -/
theorem starFrontier_gapB_xDiagB : starFrontier gapB xDiagB =
    {p | p.1 ∈ shadowSeg (-(15 / 44)) 0 (-(4 / 5)) (9 / 2) ∪
      shadowSeg (15 / 8) 2 10 (-(45 / 2)) ∪ shadowSeg 3 (11 / 3) (-3) 10} := by
  ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩
    have ⟨_, hIn, hOut⟩ := mem_starAnnulus_iff.1 (gapB_def ▸ hmem)
    rw [γOutBC_def] at hOut; rw [γInAB_def] at hIn
    rw [max_le_iff, max_le_iff, min_le_iff] at hOut; rw [le_max_iff] at hIn
    obtain ⟨hL, hM, hR⟩ :=
      mem_starVisible_gapB_xDiagB.1 (mem_starVisible_of_frontier isClosed_gapB hF)
    by_contra hnot; push Not at hnot
    by_cases hx0 : x ≤ 0
    · have h45 : 45 / 2 < 4 * x + 5 * y := lt_of_le_of_ne (hL hx0) fun _ ↦
        hnot.1.1 (mem_shadowSeg_iff.2 ⟨⟨by linarith [hOut.1, (abs_le.1 (by linarith :
          |y| ≤ (15 - 2 * |x|) / 3)).2, abs_of_nonpos hx0], hx0⟩, by linarith⟩)
      exact not_frontier_open₂ hF Prod.fst (fun _ ↦ 2) (fun _ ↦ 45 / 2)
        (fun q ↦ min (4 * q.1 + 5 * q.2) (45 / 2 + q.2))
        ⟨by dsimp; linarith, lt_min (by dsimp; linarith) (by dsimp; linarith)⟩
        fun q hq ↦ mem_starVisible_gapB_xDiagB.2
          ⟨fun _ ↦ by linarith [(lt_min_iff.1 hq.2).1],
           fun _ _ ↦ Or.inl (by linarith [(lt_min_iff.1 hq.2).2]),
           fun h ↦ absurd h (by linarith [hq.1])⟩
    · have hx0' : 0 < x := not_le.1 hx0
      by_cases hx2 : x < 2
      · rcases hM hx0'.le hx2 with hy0 | h10
        · have hy_pos : 0 < y := by
            rcases hIn with h' | h'; · linarith [abs_of_pos hx0']
            · rw [abs_of_pos hx0', abs_of_nonneg hy0, le_div_iff₀ (by norm_num)] at h'; linarith
          exact not_frontier_open₂ hF (fun _ ↦ 0) (fun q ↦ min q.1 (2 - q.1)) (fun _ ↦ 0) Prod.snd
            ⟨lt_min hx0' (sub_pos.2 hx2), hy_pos⟩ fun q hq ↦ mem_starVisible_gapB_xDiagB.2
              ⟨fun h ↦ absurd h (lt_min_iff.1 hq.1).1.not_ge, fun _ _ ↦ Or.inl hq.2.le,
               fun h ↦ absurd h (by linarith [(lt_min_iff.1 hq.1).2])⟩
        · have h10' : y < 10 * x - 45 / 2 := lt_of_le_of_ne h10 fun _ ↦
            hnot.1.2 (mem_shadowSeg_iff.2 ⟨⟨by linarith [hOut.1, (abs_le.1 (by linarith :
              |y| ≤ (15 - 2 * |x|) / 3)).1, abs_of_pos hx0'], hx2.le⟩, by linarith⟩)
          exact not_frontier_open₂ hF (fun _ ↦ 0) (fun q ↦ min q.1 (2 - q.1)) Prod.snd
            (fun q ↦ 10 * q.1 - 45 / 2) ⟨lt_min hx0' (sub_pos.2 hx2), h10'⟩
            fun q hq ↦ mem_starVisible_gapB_xDiagB.2
              ⟨fun h ↦ absurd h (lt_min_iff.1 hq.1).1.not_ge, fun _ _ ↦ Or.inr hq.2.le,
               fun h ↦ absurd h (by linarith [(lt_min_iff.1 hq.1).2])⟩
      · have hx2' : 2 ≤ x := not_lt.1 hx2
        by_cases hx2y : x = 2 ∧ y < -(5 / 2)
        · exact not_frontier_open₂ hF (fun _ ↦ 0) (fun q ↦ min q.1 (3 - q.1)) Prod.snd
            (fun q ↦ 10 * q.1 - 45 / 2)
            ⟨lt_min hx0' (by dsimp; linarith [hx2y.1]), by dsimp; linarith [hx2y.1, hx2y.2]⟩
            fun q hq ↦ mem_starVisible_gapB_xDiagB.2
              ⟨fun h ↦ absurd h (lt_min_iff.1 hq.1).1.not_ge, fun _ _ ↦ Or.inr hq.2.le,
               fun h ↦ absurd h (by linarith [(lt_min_iff.1 hq.1).2])⟩
        · by_cases hy1 : 1 < y
          · exact not_frontier_open₂ hF (fun _ ↦ 0) Prod.fst (fun _ ↦ 1) Prod.snd
              ⟨hx0', hy1⟩ fun q hq ↦ mem_starVisible_gapB_xDiagB.2
                ⟨fun h ↦ absurd h hq.1.not_ge, fun _ _ ↦ Or.inl (by linarith [hq.2]),
                 fun h ↦ absurd h <|
                   (abs_of_pos hq.1 ▸ abs_fst_le_three_of_γOutBC
                     (mem_starAnnulus_iff.1 (by rw [← gapB_def]; exact q.2)).2.2
                     hq.2).not_gt⟩
          · push Not at hy1
            by_cases hy_neg : x = 2 ∧ y = -(5 / 2)
            · exact False.elim (hnot.1.2 (mem_shadowSeg_iff.2 (by
                dsimp only; rw [hy_neg.1, hy_neg.2]
                exact ⟨⟨by norm_num, le_rfl⟩, by norm_num⟩)))
            · have h_above : -(5 / 2) < y ∨ 2 < x := by
                rcases eq_or_lt_of_le hx2' with rfl | hgt
                · left; by_contra hle; exact hx2y ⟨rfl, lt_of_le_of_ne (not_lt.1 hle)
                    fun heq ↦ hy_neg ⟨rfl, heq⟩⟩
                · exact Or.inr hgt
              have h310 : 3 * x + y < 10 := by
                by_cases hx3 : 3 < x
                · exact lt_of_le_of_ne (hR hx3) fun heq ↦ hnot.2 (mem_shadowSeg_iff.2
                    ⟨⟨hx3.le, by
                      have hy1' : |y| ≤ 1 := hOut.2.2.elim (fun h ↦ by
                        rw [abs_of_pos hx0'] at h; linarith) id
                      linarith [(abs_le.1 hy1').1]⟩, by linarith⟩)
                · push Not at hx3
                  refine lt_of_le_of_ne (by linarith) fun heq ↦ hnot.2 (mem_shadowSeg_iff.2
                    ⟨⟨by linarith, by linarith⟩, by linarith⟩)
              exact not_frontier_open₂ hF (fun _ ↦ 0) (fun q ↦ min q.1 (10 - (3 * q.1 + q.2)))
                (fun _ ↦ 0) (fun q ↦ max (q.1 - 2) (9 / 2 - (q.1 - q.2)))
                ⟨lt_min hx0' (by linarith), lt_max_iff.2 (by
                  rcases eq_or_lt_of_le hx2' with rfl | hgt
                  · exact Or.inr (by dsimp; linarith [h_above.resolve_right (lt_irrefl 2)])
                  · exact Or.inl (by dsimp; linarith))⟩
                fun q hq ↦ mem_starVisible_gapB_xDiagB.2
                  ⟨fun h ↦ absurd h (lt_min_iff.1 hq.1).1.not_ge,
                   fun _ hq2 ↦ Or.inl (by_contra fun hqy ↦ by
                     have hqy' := not_le.1 hqy
                     have hq_in : q.1.1 + (-q.1.2) < 9 / 2 := by
                       rcases lt_max_iff.1 hq.2 with hqgt | hq9
                       · exact absurd hqgt (by linarith)
                       · linarith
                     have hqIn :=
                       (mem_starAnnulus_iff.1
                         (by rw [← gapB_def]; exact q.2)).2.1
                     rw [γInAB_def, abs_of_pos (lt_min_iff.1 hq.1).1, abs_of_neg hqy'] at hqIn
                     rcases le_max_iff.1 hqIn with h' | h'
                     · linarith
                     · rw [le_div_iff₀ (by norm_num)] at h'; linarith),
                   fun _ ↦ by linarith [(lt_min_iff.1 hq.1).2]⟩
  · rintro ((h | h) | h)
    · refine shadowSeg_frontier_along isClosed_gapB (by norm_num) (-(4 / 5)) (9 / 2) 0 (-1)
        segL_gapB_sub
        (fun t ht _ ↦ mem_starVisible_gapB_xDiagB.2 ⟨fun _ ↦ by linarith,
          fun _ _ ↦ Or.inl (by linarith [ht.2]), fun h ↦ absurd h (by linarith [ht.2])⟩)
        (fun t ht ↦ ⟨min (-t) (min ((-(4 / 5) * t + 9 / 2) / 2)
          ((15 - (2 * (-t) + 3 * (-(4 / 5) * t + 9 / 2))) / 4)),
          lt_min (by linarith [ht.2]) (lt_min (by linarith [ht.1, ht.2]) (by linarith [ht.1])),
          fun δ hδ0 hδ1 ↦
            have h1 := hδ1.trans (min_le_left _ _)
            have h2 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
            have h3 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hm : (t + 0 * δ, -(4 / 5) * t + 9 / 2 + -1 * δ) ∈ gapB := by
              rw [gapB_def, mem_starAnnulus_iff]
              refine ⟨fun h0 ↦ by simp at h0; linarith [ht.2], ?_, ?_⟩
              · rw [γInAB_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -(4 / 5) * t + 9 / 2 + -1 * δ = -(4 / 5) * t + 9 / 2 - δ by ring]
                exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by
                  rw [abs_of_neg ht.2, abs_of_nonneg (by linarith [ht.1, ht.2])]
                  linarith [ht.2, h1]))
              · rw [γOutBC_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -(4 / 5) * t + 9 / 2 + -1 * δ = -(4 / 5) * t + 9 / 2 - δ by ring,
                  abs_of_neg ht.2, abs_of_nonneg (by linarith [ht.1, ht.2])]
                exact max_le (by linarith [ht.1, ht.2, hδ0])
                  (max_le (by linarith [ht.1, ht.2]) (min_le_of_left_le (by linarith [ht.1])))
            ⟨hm, fun hq ↦ by
              have hL := (mem_starVisible_gapB_xDiagB.1 hq).1 (by dsimp; linarith [ht.2])
              dsimp at hL; linarith⟩⟩) p h
    · refine shadowSeg_frontier_along isClosed_gapB (by norm_num) 10 (-(45 / 2)) 0 1
        segM_gapB_sub
        (fun t ht _ ↦ mem_starVisible_gapB_xDiagB.2 ⟨fun h ↦ absurd h (by linarith [ht.1]),
          fun _ _ ↦ Or.inr (by linarith), fun h ↦ absurd h (by linarith [ht.2])⟩)
        (fun t ht ↦ ⟨min 1 (min ((15 - (2 * t + 3 * (-(10 * t - 45 / 2)))) / 4)
          ((-(10 * t - 45 / 2) + t - 9 / 2) / 2)),
          lt_min one_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])),
          fun δ hδ0 hδ1 ↦
            have h1 := hδ1.trans (min_le_left _ _)
            have h2 := hδ1.trans ((min_le_right _ _).trans (min_le_left _ _))
            have h3 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hy_neg : 10 * t - 45 / 2 + δ < 0 := by linarith [ht.2]
            have hm : (t + 0 * δ, 10 * t + -(45 / 2) + 1 * δ) ∈ gapB := by
              rw [gapB_def, mem_starAnnulus_iff]
              refine ⟨fun h0 ↦ by simp at h0; linarith [ht.1], ?_, ?_⟩
              · rw [γInAB_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show 10 * t + -(45 / 2) + 1 * δ = 10 * t - 45 / 2 + δ by ring]
                exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by
                  rw [abs_of_pos (by linarith [ht.1]), abs_of_neg hy_neg]; linarith))
              · rw [γOutBC_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show 10 * t + -(45 / 2) + 1 * δ = 10 * t - 45 / 2 + δ by ring,
                  abs_of_pos (by linarith [ht.1]), abs_of_neg hy_neg]
                exact max_le (by linarith [ht.1, ht.2, hδ0])
                  (max_le (by linarith [ht.2]) (min_le_of_left_le (by linarith [ht.2])))
            ⟨hm, fun hq ↦ by
              rcases (mem_starVisible_gapB_xDiagB.1 hq).2.1 (by dsimp; linarith [ht.1])
                (by dsimp; linarith [ht.2]) with h0 | h0 <;> (dsimp at h0; linarith)⟩⟩) p h
    · refine shadowSeg_frontier_along isClosed_gapB (by norm_num) (-3) 10 0 1
        segR_gapB_sub
        (fun t ht _ ↦ mem_starVisible_gapB_xDiagB.2 ⟨fun h ↦ absurd h (by linarith [ht.1]),
          fun _ h ↦ absurd h (by linarith [ht.1]), fun _ ↦ by linarith⟩)
        (fun t ht ↦ ⟨(1 - |-3 * t + 10|) / 2,
          by
            have : |-3 * t + 10| < 1 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
            linarith,
          fun δ hδ0 hδ1 ↦
            have habs : |-3 * t + 10 + 1 * δ| ≤ 1 := by
              have hlt : |-3 * t + 10| < 1 := abs_lt.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
              exact (abs_add_le _ _).trans (by rw [one_mul, abs_of_pos hδ0]; linarith)
            have hm : (t + 0 * δ, -3 * t + 10 + 1 * δ) ∈ gapB :=
              mem_gapB_of_two_le (by linarith [ht.1]) (by linarith [ht.2])
                (by linarith [ht.2, habs]) (Or.inr habs)
            ⟨hm, fun hq ↦ by
              have hR := (mem_starVisible_gapB_xDiagB.1 hq).2.2 (by simpa using ht.1)
              dsimp at hR; linarith⟩⟩) p h

/-- At `xDiagB = (5 / 2, 5 / 2)` in `gapB`, `starGapCount gapB xDiagB = 3`. -/
theorem starGapCount_gapB_xDiagB : starGapCount gapB xDiagB = 3 := starGapCount_shadowSegs
  ![-(15 / 44), 15 / 8, 3] ![0, 2, 11 / 3] ![-(4 / 5), 10, -3] ![9 / 2, -(45 / 2), 10]
  (fun i ↦ by fin_cases i <;> norm_num)
  (fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ by
    fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
      (dsimp at hi hj; rw [mem_shadowSeg_iff] at hi hj
       linarith [hi.1.1, hi.1.2, hj.1.1, hj.1.2]))
  (fun p ↦ by
    rw [starFrontier_gapB_xDiagB]; dsimp
    exact ⟨fun h ↦ by rcases h with (h | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩],
      fun ⟨i, hi⟩ ↦ match i with
        | 0 => Or.inl (Or.inl hi) | 1 => Or.inl (Or.inr hi) | 2 => Or.inr hi⟩)
  (fun i ↦ by fin_cases i; exacts [segL_gapB_sub, segM_gapB_sub, segR_gapB_sub])

/-- Geometric disproof (`main.tex:1950–1952`): `gapCoverBA` does not commute globally with
`starGapCount` (`3 ≠ 2` at `xDiagB = (5 / 2, 5 / 2)`). -/
theorem gapCoverBA_not_commute_starGapCount :
    ¬ (∀ x : ↥gapB, starGapCount gapB x = starGapCount gapA (gapCoverBA x)) := fun h ↦ by
  have h3 := h xDiagB
  rw [gapCoverBA_xDiagB, starGapCount_gapB_xDiagB, starGapCount_gapA_xTopMidA] at h3
  omega

/-- No ambient homeomorphism `↥gapB ≃ₜ ↥gapA` maps `starVisible gapB xDiagB` onto
`starVisible gapA (gapCoverBA xDiagB)`. -/
theorem not_exists_homeomorph_starVisible_gapB_xDiagB :
    ¬ (∃ e : ↥gapB ≃ₜ ↥gapA, e '' starVisible gapB xDiagB = starVisible gapA (gapCoverBA xDiagB)) :=
  fun ⟨e, he⟩ ↦ by
    have hEq := starGapCount_eq_of_homeomorph e he
    rw [gapCoverBA_xDiagB, starGapCount_gapB_xDiagB, starGapCount_gapA_xTopMidA] at hEq
    omega

/-- `gapCoverBA` itself does not commute with `starVisible` (`xDiagB ∈ starVisible gapB xTopB`,
yet `gapCoverBA xDiagB = xTopMidA ∉ starVisible gapA xLeftA`). -/
theorem gapCoverBA_not_commute_starVisible :
    ¬ (∀ x : ↥gapB, gapCoverBA '' starVisible gapB x = starVisible gapA (gapCoverBA x)) := by
  intro h
  have hVis : xDiagB ∈ starVisible gapB xTopB :=
    (mem_starVisible_gapB_nonneg (by norm_num)).2
      ⟨fun h1 ↦ by norm_num at h1, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hMem : gapCoverBA xDiagB ∈ starVisible gapA (gapCoverBA xTopB) :=
    h xTopB ▸ ⟨xDiagB, hVis, rfl⟩
  rw [gapCoverBA_xTopB, gapCoverBA_xDiagB] at hMem
  rcases (mem_starVisible_gapA_nonneg (by norm_num)).1 hMem with h1 | h2
  · norm_num at h1
  · norm_num at h2
end GapCoverObstruction

/-! ### 2. Alcove 4-gap obstructions on `gapA` and `gapB` (`main.tex:1957–1958`) -/
section AlcoveFourGapObstruction
private lemma vis_pt_from_72_lt {X : Set (ℝ × ℝ)} {x y : ℝ} (u : ℝ)
    (hvis : ∀ t : I, (1 - (t : ℝ)) • ((7 / 2 : ℝ), (0 : ℝ)) + (t : ℝ) • (x, y) ∈ X)
    (hx : x < 7 / 2) (hxu : x ≤ u) (hu : u ≤ 7 / 2) :
    (u, (7 / 2 - u) * y / (7 / 2 - x)) ∈ X := by
  have hden : 0 < 7 / 2 - x := by linarith
  have hne2 : 7 - 2 * x ≠ 0 := by linarith
  have h := hvis ⟨(7 / 2 - u) / (7 / 2 - x), div_nonneg (by linarith) hden.le,
    (div_le_one hden).2 (by linarith)⟩
  rwa [show (1 - (7 / 2 - u) / (7 / 2 - x)) • ((7 / 2 : ℝ), (0 : ℝ)) +
    ((7 / 2 - u) / (7 / 2 - x)) • (x, y) = (u, (7 / 2 - u) * y / (7 / 2 - x)) by
    exact Prod.ext
      (by change (1 - (7 / 2 - u) / (7 / 2 - x)) * (7 / 2) +
          ((7 / 2 - u) / (7 / 2 - x)) * x = u; field_simp [hden.ne', hne2]; ring)
      (by change (1 - (7 / 2 - u) / (7 / 2 - x)) * 0 +
          ((7 / 2 - u) / (7 / 2 - x)) * y = _; ring)] at h

private lemma mem_starVisible_alcove {γOut : ℝ × ℝ → ℝ}
    (hOut_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → γOut p = γOutBC p)
    (x₀ : ↥(StarAnnulus γOut γInAB)) (hx₀ : x₀.1 = (7 / 2, 0))
    (p : ↥(StarAnnulus γOut γInAB)) :
    p ∈ starVisible (StarAnnulus γOut γInAB) x₀ ↔
      0 < p.1.1 ∧ (p.1.1 ≤ 3 → 2 * p.1.1 + |p.1.2| ≤ 7) ∧
      (p.1.1 < 2 → 35 / 2 ≤ 5 * p.1.1 + 3 * |p.1.2|) := by
  rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp
  have ⟨_, hIn, hOut0⟩ := mem_starAnnulus_iff.1 hmem
  rw [γInAB_def] at hIn
  constructor
  · intro hvis
    have hvis' : ∀ t : I, (1 - (t : ℝ)) • ((7 / 2 : ℝ), (0 : ℝ)) + (t : ℝ) • (x, y) ∈
        StarAnnulus γOut γInAB := fun t ↦ hx₀ ▸ (mem_starVisible_iff.1 hvis) t
    have hx_pos : 0 < x := by_contra fun hle ↦ by
      have hx0 := not_lt.1 hle
      have h0 := (mem_starAnnulus_iff.1
        (vis_pt_from_72_lt 0 hvis' (by linarith) hx0 (by norm_num))).2.2
      rw [hOut_nn _ le_rfl, γOutBC_def, abs_zero, mul_zero, zero_add] at h0
      have hy5 : |((7 / 2 - 0) * y / (7 / 2 - x))| ≤ 5 := by
        linarith [(le_max_left _ _).trans h0]
      have h74 := (mem_starAnnulus_iff.1
        (vis_pt_from_72_lt (7 / 4) hvis' (by linarith) (by linarith) (by norm_num))).2.1
      rw [γInAB_def, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 4)] at h74
      have habs : |((7 / 2 - 7 / 4) * y / (7 / 2 - x))| ≤ 5 / 2 := by
        rw [show (7 / 2 - (7 / 4 : ℝ)) * y / (7 / 2 - x) =
          (1 / 2) * ((7 / 2 - 0) * y / (7 / 2 - x)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      rcases le_max_iff.1 h74 with h1 | h1
      · linarith
      · linarith [(le_div_iff₀ (by norm_num)).1 h1]
    have hOut := hOut0; rw [hOut_nn _ hx_pos.le, γOutBC_def] at hOut
    rw [max_le_iff, max_le_iff, min_le_iff, abs_of_pos hx_pos] at hOut
    refine ⟨hx_pos, fun hx3 ↦ by_contra fun hgt ↦ ?_, fun hx2 ↦ by_contra fun hlt ↦ ?_⟩
    · obtain ⟨ε, hε, hεm, hε2⟩ := exists_eps_half (1 / 4) (2 * x + |y| - 7) (|y| + 1)
        (by norm_num) (by linarith) (by positivity)
      have hq := (mem_starAnnulus_iff.1
        (vis_pt_from_72_lt (3 + ε) hvis' (by linarith) (by linarith) (by linarith))).2.2
      rw [hOut_nn _ (by linarith), γOutBC_def, abs_of_pos (by linarith)] at hq
      rcases min_le_iff.1 ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) with
        h1 | h1; · linarith
      · have hden : 0 < 7 / 2 - x := by linarith
        rw [show (7 / 2 - (3 + ε)) * y / (7 / 2 - x) =
          ((1 / 2 - ε) / (7 / 2 - x)) * y by ring, abs_mul,
          abs_of_pos (div_pos (by linarith) hden), div_mul_eq_mul_div,
          div_le_one hden] at h1
        nlinarith only [h1, hε, hε2, hgt, le_abs_self y]
    · obtain ⟨ε, hε, hεm, hε2⟩ := exists_eps_half (min (1 / 2) (2 - x))
        (35 / 2 - (5 * x + 3 * |y|)) (|y| + 1)
        (lt_min (by norm_num) (by linarith)) (by linarith) (by positivity)
      have hε' : ε ≤ 1 / 2 ∧ ε ≤ 2 - x :=
        ⟨hεm.trans (min_le_left _ _), hεm.trans (min_le_right _ _)⟩
      have hq := (mem_starAnnulus_iff.1
        (vis_pt_from_72_lt (2 - ε) hvis' (by linarith) (by linarith) (by linarith))).2.1
      rw [γInAB_def, abs_of_pos (by linarith), le_max_iff] at hq
      rcases hq with h1 | h1; · linarith
      · have hden : 0 < 7 / 2 - x := by linarith
        have hm := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by norm_num)).1 h1) hden.le
        dsimp only at hm
        rw [mul_add, abs_div, abs_of_pos hden, mul_div_cancel₀ _ hden.ne'] at hm
        rw [show (7 / 2 - (2 - ε)) * y = (3 / 2 + ε) * y by ring, abs_mul,
          abs_of_pos (by linarith : 0 < 3 / 2 + ε)] at hm
        nlinarith only [hm, hε, hε2, hx2,
          show 2 * ((7 / 2 - x) * (9 / 2) - ((7 / 2 - x) * (2 - ε) + (3 / 2 + ε) * |y|)) =
            (35 / 2 - (5 * x + 3 * |y|)) - 2 * ε * |y| + 2 * ε * (7 / 2 - x) by ring]
  · rw [mem_starVisible_iff]; rintro ⟨hx_pos, h3, h2⟩ t
    rw [hx₀]; set τ : ℝ := (t : ℝ); set qx := (1 - τ) * (7 / 2) + τ * x; set qy := τ * y
    have ht0 : 0 ≤ τ := t.2.1; have ht1 : τ ≤ 1 := t.2.2
    have hqx_pos : 0 < qx := by
      rcases eq_or_lt_of_le ht0 with hτ0 | ht0'
      · dsimp [qx]; rw [← hτ0]; norm_num
      · dsimp [qx]; nlinarith only [ht0', ht1, hx_pos]
    have hOut := hOut0; rw [hOut_nn _ hx_pos.le, γOutBC_def] at hOut
    rw [max_le_iff, max_le_iff, min_le_iff, abs_of_pos hx_pos] at hOut
    rw [abs_of_pos hx_pos] at hIn
    rw [show (1 - τ) • ((7 / 2 : ℝ), (0 : ℝ)) + τ • (x, y) = (qx, qy) by ext <;> simp [qx, qy]]
    have hOutq : γOut (qx, qy) ≤ 1 := by
      rw [hOut_nn _ hqx_pos.le, γOutBC_def, abs_of_pos hqx_pos]
      have hqy_abs : |qy| = τ * |y| := by dsimp [qy]; rw [abs_mul, abs_of_nonneg ht0]
      refine max_le (by dsimp [qx]; rw [hqy_abs]; nlinarith only [ht0, ht1, hOut.1])
        (max_le (by dsimp [qx]; nlinarith only [ht0, ht1, hOut.2.1]) ?_)
      by_cases hq3 : qx ≤ 3; · exact min_le_of_left_le (by linarith)
      · have hqx3 := not_le.1 hq3
        refine min_le_of_right_le ?_; rw [hqy_abs]
        by_cases hx3 : x ≤ 3
        · have h27 := h3 hx3
          nlinarith only [ht0, ht1, hqx3, h27,
            show τ * (7 / 2 - x) = 7 / 2 - qx by dsimp [qx]; ring]
        · exact (mul_le_mul_of_nonneg_right ht1 (abs_nonneg y)).trans (by
            rw [one_mul]; exact hOut.2.2.elim (fun h ↦ by linarith [not_le.1 hx3]) id)
    have hInq : 1 ≤ γInAB (qx, qy) := by
      rw [γInAB_def, abs_of_pos hqx_pos]
      by_cases hq2 : 2 ≤ qx; · exact le_max_of_le_left (by linarith)
      · refine le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 ?_)
        have hqx2 := not_le.1 hq2
        have hx2 : x < 2 := by_contra fun hle ↦ by
          dsimp [qx] at hqx2; nlinarith only [ht0, ht1, not_lt.1 hle, hqx2]
        have h35 := h2 hx2
        have hqy_abs : |qy| = τ * |y| := by dsimp [qy]; rw [abs_mul, abs_of_nonneg ht0]
        rw [hqy_abs]
        nlinarith only [ht0, ht1, hqx2, h35,
          show 6 * (qx + τ * |y| - 9 / 2) =
            2 * (τ * (5 * x + 3 * |y| - 35 / 2)) + 4 * (2 - qx) by dsimp [qx]; ring]
    exact mem_starAnnulus_iff.2 ⟨fun h0 ↦ by linarith [congrArg Prod.fst h0], hInq, hOutq⟩

private lemma shadowSeg_alcove_sub1 {γOut : ℝ × ℝ → ℝ}
    (hOut_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → γOut p = γOutBC p) :
    shadowSeg (3 / 2) 3 (-2) 7 ⊆ StarAnnulus γOut γInAB := fun q hq ↦ by
  rw [mem_shadowSeg_iff] at hq
  refine mem_starAnnulus_iff.2 ⟨fun h0 ↦ by linarith [congrArg Prod.fst h0, hq.1.1], ?_, ?_⟩
  · rw [γInAB_def, abs_of_pos (by linarith [hq.1.1]), abs_of_nonneg (by linarith [hq.1.2, hq.2])]
    by_cases hq2 : 2 ≤ q.1
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by linarith [hq.1.2, hq.2]))
  · rw [hOut_nn _ (by linarith [hq.1.1]), γOutBC_def,
      abs_of_pos (by linarith [hq.1.1]), abs_of_nonneg (by linarith [hq.1.2, hq.2])]
    exact max_le (by linarith [hq.1.1, hq.2]) (max_le (by linarith [hq.1.2])
      (min_le_of_left_le (by linarith [hq.1.2])))

private lemma shadowSeg_alcove_sub2 {γOut : ℝ × ℝ → ℝ}
    (hOut_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → γOut p = γOutBC p) :
    shadowSeg (5 / 6) 2 (-(5 / 3)) (35 / 6) ⊆ StarAnnulus γOut γInAB := fun q hq ↦ by
  rw [mem_shadowSeg_iff] at hq
  refine mem_starAnnulus_iff.2 ⟨fun h0 ↦ by linarith [congrArg Prod.fst h0, hq.1.1], ?_, ?_⟩
  · rw [γInAB_def, abs_of_pos (by linarith [hq.1.1]), abs_of_nonneg (by linarith [hq.1.2, hq.2])]
    exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by linarith [hq.1.2, hq.2]))
  · rw [hOut_nn _ (by linarith [hq.1.1]), γOutBC_def,
      abs_of_pos (by linarith [hq.1.1]), abs_of_nonneg (by linarith [hq.1.2, hq.2])]
    exact max_le (by linarith [hq.1.1, hq.2]) (max_le (by linarith [hq.1.2])
      (min_le_of_left_le (by linarith [hq.1.2])))

private lemma starFrontier_alcove_nonneg {γOut : ℝ × ℝ → ℝ}
    (hOut_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → γOut p = γOutBC p)
    (hClosed : IsClosed (StarAnnulus γOut γInAB))
    (x₀ : ↥(StarAnnulus γOut γInAB)) (hx₀ : x₀.1 = (7 / 2, 0))
    {p : ↥(StarAnnulus γOut γInAB)} (hp : 0 ≤ p.1.2) :
    p ∈ starFrontier (StarAnnulus γOut γInAB) x₀ ↔
      p.1 ∈ shadowSeg (3 / 2) 3 (-2) 7 ∪ shadowSeg (5 / 6) 2 (-(5 / 3)) (35 / 6) := by
  simp only [Set.mem_union]; constructor
  · intro hF; rcases p with ⟨⟨x, y⟩, hmem⟩; dsimp at hp ⊢
    obtain ⟨hx_pos, h3, h2⟩ := (mem_starVisible_alcove hOut_nn x₀ hx₀ ⟨(x, y), hmem⟩).1
      (mem_starVisible_of_frontier hClosed hF)
    have hOut := (mem_starAnnulus_iff.1 hmem).2.2
    rw [hOut_nn _ hx_pos.le, γOutBC_def] at hOut
    rw [max_le_iff, max_le_iff, min_le_iff, abs_of_pos hx_pos, abs_of_nonneg hp] at hOut
    by_contra hnot; push Not at hnot
    by_cases hx3 : 3 < x
    · exact not_frontier_open₂ hF (fun _ ↦ 3) Prod.fst (fun _ ↦ 0) (fun _ ↦ 1)
        ⟨hx3, zero_lt_one⟩ fun q hq ↦ (mem_starVisible_alcove hOut_nn x₀ hx₀ q).2
          ⟨by linarith, fun h ↦ absurd h hq.1.not_ge, fun h ↦ absurd h (by linarith)⟩
    · push Not at hx3
      have h27 : 2 * x + y < 7 := lt_of_le_of_ne (by simpa [abs_of_nonneg hp] using h3 hx3) fun _ ↦
        hnot.1 (mem_shadowSeg_iff.2 ⟨⟨by linarith [hOut.1], hx3⟩, by linarith⟩)
      by_cases hx2 : x < 2
      · have h35 : 35 / 2 < 5 * x + 3 * y := lt_of_le_of_ne
          (by simpa [abs_of_nonneg hp] using h2 hx2)
          fun _ ↦ hnot.2 (mem_shadowSeg_iff.2 ⟨⟨by linarith [hOut.1], hx2.le⟩, by linarith⟩)
        exact not_frontier_open₂ hF (fun q ↦ max (2 * q.1 + |q.2| - 7) (-q.1)) (fun _ ↦ 0)
          (fun _ ↦ 35 / 2) (fun q ↦ 5 * q.1 + 3 * q.2)
          ⟨by dsimp; rw [abs_of_nonneg hp]; exact max_lt (by linarith) (by linarith), h35⟩
          (fun q hq ↦ (mem_starVisible_alcove hOut_nn x₀ hx₀ q).2
            ⟨by linarith [(max_lt_iff.1 hq.1).2],
             fun _ ↦ by linarith [(max_lt_iff.1 hq.1).1],
             fun _ ↦ by linarith [le_abs_self q.1.2, hq.2]⟩)
          ((((continuous_const.mul continuous_fst).add continuous_snd.abs).sub continuous_const).max
            continuous_fst.neg) continuous_const
          continuous_const ((continuous_const.mul continuous_fst).add
            (continuous_const.mul continuous_snd))
      · push Not at hx2
        have h_mid : 0 < max (x - 2) (max (5 * x + 3 * y - 35 / 2) (9 / 2 - (x + y))) := by
          rcases eq_or_lt_of_le hx2 with rfl | hlt
          · rcases lt_trichotomy y (5 / 2) with hy | rfl | hy
            · exact lt_max_of_lt_right (lt_max_of_lt_right (by linarith))
            · exact False.elim
                (hnot.2 (mem_shadowSeg_iff.2 ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩))
            · exact lt_max_of_lt_right (lt_max_of_lt_left (by linarith))
          · exact lt_max_of_lt_left (by linarith)
        exact not_frontier_open₂ hF (fun q ↦ max (2 * q.1 + |q.2| - 7) (-q.1)) (fun _ ↦ 0)
          (fun _ ↦ 0) (fun q ↦ min q.1 (max (q.1 - 2) (max (5 * q.1 + 3 * q.2 - 35 / 2)
            (9 / 2 - (q.1 + |q.2|)))))
          ⟨by dsimp; rw [abs_of_nonneg hp]; exact max_lt (by linarith) (by linarith),
           lt_min hx_pos (by dsimp; rwa [abs_of_nonneg hp])⟩
          (fun q hq ↦ (mem_starVisible_alcove hOut_nn x₀ hx₀ q).2
            ⟨(lt_min_iff.1 hq.2).1, fun _ ↦ by linarith [(max_lt_iff.1 hq.1).1], fun hq2 ↦ by
              have hqIn := (mem_starAnnulus_iff.1 q.2).2.1
              rw [γInAB_def, abs_of_pos (lt_min_iff.1 hq.2).1] at hqIn
              have hq9 : 9 / 2 ≤ q.1.1 + |q.1.2| := by
                rcases le_max_iff.1 hqIn with h' | h'; · linarith
                · rw [le_div_iff₀ (by norm_num)] at h'; linarith
              rcases lt_max_iff.1 (lt_min_iff.1 hq.2).2 with h1 | h1
              · linarith
              · rcases lt_max_iff.1 h1 with h5 | h9 <;> linarith [le_abs_self q.1.2]⟩)
          ((((continuous_const.mul continuous_fst).add continuous_snd.abs).sub continuous_const).max
            continuous_fst.neg) continuous_const
          continuous_const (continuous_fst.min ((continuous_fst.sub continuous_const).max
            ((((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub
              continuous_const).max
                (continuous_const.sub (continuous_fst.add continuous_snd.abs)))))
  · rintro (h | h)
    · refine shadowSeg_frontier_along hClosed (by norm_num) (-2) 7 0 1
        (shadowSeg_alcove_sub1 hOut_nn)
        (fun t ht _ ↦ (mem_starVisible_alcove hOut_nn x₀ hx₀ _).2
          ⟨by linarith [ht.1], fun _ ↦ by rw [abs_of_nonneg (by linarith [ht.2])]; linarith,
           fun _ ↦ by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]⟩)
        (fun t ht ↦ ⟨min ((15 - (2 * t + 3 * (-2 * t + 7))) / 4) 1,
          lt_min (by linarith [ht.1]) one_pos,
          fun δ hδ0 hδ1 ↦
            have h1 := hδ1.trans (min_le_left _ _)
            have hy_pos : 0 < -2 * t + 7 + δ := by linarith [ht.2]
            have hm : (t + 0 * δ, -2 * t + 7 + 1 * δ) ∈ StarAnnulus γOut γInAB := by
              refine mem_starAnnulus_iff.2 ⟨fun h0 ↦ by simp at h0; linarith [ht.1], ?_, ?_⟩
              · rw [γInAB_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -2 * t + 7 + 1 * δ = -2 * t + 7 + δ by ring,
                  abs_of_pos (by linarith [ht.1]), abs_of_pos hy_pos]
                by_cases ht2 : 2 ≤ t
                · exact le_max_of_le_left ((le_div_iff₀ (by norm_num)).2 (by linarith))
                · exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by linarith [ht.2]))
              · have hOut_p := hOut_nn (t + 0 * δ, -2 * t + 7 + 1 * δ) (by dsimp; linarith [ht.1])
                rw [hOut_p, γOutBC_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -2 * t + 7 + 1 * δ = -2 * t + 7 + δ by ring,
                  abs_of_pos (by linarith [ht.1]), abs_of_pos hy_pos]
                exact max_le (by linarith [ht.1, ht.2]) (max_le (by linarith [ht.2])
                  (min_le_of_left_le (by linarith [ht.2])))
            ⟨hm, fun hq ↦ by
              have hh := (mem_starVisible_alcove hOut_nn x₀ hx₀ _).1 hq |>.2.1
                (by dsimp; linarith [ht.2])
              dsimp at hh
              rw [show -2 * t + 7 + 1 * δ = -2 * t + 7 + δ by ring, abs_of_pos hy_pos] at hh
              linarith⟩⟩) p h
    · refine shadowSeg_frontier_along hClosed (by norm_num) (-(5 / 3)) (35 / 6) 0 (-1)
        (shadowSeg_alcove_sub2 hOut_nn)
        (fun t ht _ ↦ (mem_starVisible_alcove hOut_nn x₀ hx₀ _).2
          ⟨by linarith [ht.1],
           fun _ ↦ by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2],
           fun _ ↦ by rw [abs_of_nonneg (by linarith [ht.2])]; linarith⟩)
        (fun t ht ↦ ⟨min ((2 * t + 3 * (-(5 / 3) * t + 35 / 6)) / 6)
          (min (2 - t) ((t + (-(5 / 3) * t + 35 / 6) - 9 / 2) / 2)),
          lt_min (by linarith [ht.2]) (lt_min (by linarith [ht.2]) (by linarith [ht.2])),
          fun δ hδ0 hδ1 ↦
            have h1 := hδ1.trans (min_le_left _ _)
            have h3 := hδ1.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hy_pos : 0 < -(5 / 3) * t + 35 / 6 - δ := by linarith [ht.2]
            have hm : (t + 0 * δ, -(5 / 3) * t + 35 / 6 + -1 * δ) ∈ StarAnnulus γOut γInAB := by
              refine mem_starAnnulus_iff.2 ⟨fun h0 ↦ by simp at h0; linarith [ht.1], ?_, ?_⟩
              · rw [γInAB_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -(5 / 3) * t + 35 / 6 + -1 * δ = -(5 / 3) * t + 35 / 6 - δ by ring,
                  abs_of_pos (by linarith [ht.1]), abs_of_pos hy_pos]
                exact le_max_of_le_right ((le_div_iff₀ (by norm_num)).2 (by linarith))
              · have hOut_p := hOut_nn (t + 0 * δ, -(5 / 3) * t + 35 / 6 + -1 * δ)
                  (by dsimp; linarith [ht.1])
                rw [hOut_p, γOutBC_def]; dsimp only
                rw [show t + 0 * δ = t by ring,
                  show -(5 / 3) * t + 35 / 6 + -1 * δ = -(5 / 3) * t + 35 / 6 - δ by ring,
                  abs_of_pos (by linarith [ht.1]), abs_of_pos hy_pos]
                exact max_le (by linarith [ht.1, ht.2]) (max_le (by linarith [ht.2])
                  (min_le_of_left_le (by linarith [ht.2])))
            ⟨hm, fun hq ↦ by
              have hh := (mem_starVisible_alcove hOut_nn x₀ hx₀ _).1 hq |>.2.2
                (by dsimp; linarith [ht.2])
              dsimp at hh
              rw [show -(5 / 3) * t + 35 / 6 + -1 * δ = -(5 / 3) * t + 35 / 6 - δ by ring,
                abs_of_pos hy_pos] at hh
              linarith⟩⟩) p h

private lemma starGapCount_alcove_eq_four {γOut : ℝ × ℝ → ℝ} {X : Set (ℝ × ℝ)}
    (hX : X = StarAnnulus γOut γInAB)
    (hOut_nn : ∀ p : ℝ × ℝ, 0 ≤ p.1 → γOut p = γOutBC p)
    (hRefl : ∀ p : ℝ × ℝ, reflY p ∈ X ↔ p ∈ X) (hClosed : IsClosed X)
    (x₀ : ↥X) (hx₀ : x₀.1 = (7 / 2, 0)) : starGapCount X x₀ = 4 := by
  subst hX
  have hFr : ∀ p : ↥(StarAnnulus γOut γInAB), p ∈ starFrontier (StarAnnulus γOut γInAB) x₀ ↔
      p.1 ∈ shadowSeg (3 / 2) 3 (-2) 7 ∪ shadowSeg (3 / 2) 3 2 (-7) ∪
        shadowSeg (5 / 6) 2 (-(5 / 3)) (35 / 6) ∪ shadowSeg (5 / 6) 2 (5 / 3) (-(35 / 6)) := by
    intro p; simp only [Set.mem_union]
    rcases le_total 0 p.1.2 with hp | hp
    · rw [starFrontier_alcove_nonneg hOut_nn hClosed x₀ hx₀ hp]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl (Or.inl h1))) (fun h2 ↦ Or.inl (Or.inr h2)),
        by
          rintro (((h | h) | h) | h)
          · exact Or.inl h
          · rw [mem_shadowSeg_iff] at h; linarith [h.1.2]
          · exact Or.inr h
          · rw [mem_shadowSeg_iff] at h; linarith [h.1.2]⟩
    · rw [← (reflY_star hRefl (by simp [hx₀]) p).2,
        starFrontier_alcove_nonneg hOut_nn hClosed x₀ hx₀
          (by change 0 ≤ (reflY p.1).2; rw [reflY_def]; dsimp; linarith)]
      dsimp only; simp only [Set.mem_union]; rw [reflY_shadowSeg_iff, reflY_shadowSeg_iff]
      simp only [neg_neg]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (Or.inl (Or.inr h1))) Or.inr, by
        rintro (((h | h) | h) | h)
        · rw [mem_shadowSeg_iff] at h; linarith [h.1.2]
        · exact Or.inl h
        · rw [mem_shadowSeg_iff] at h; linarith [h.1.2]
        · exact Or.inr h⟩
  refine starGapCount_shadowSegs ![3 / 2, 3 / 2, 5 / 6, 5 / 6] ![3, 3, 2, 2]
    ![-2, 2, -(5 / 3), 5 / 3] ![7, -7, 35 / 6, -(35 / 6)]
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;>
        (dsimp at hi hj; rw [mem_shadowSeg_iff] at hi hj
         linarith [hi.1.1, hi.1.2, hj.1.1, hj.1.2]))
    (fun p ↦ (hFr p).trans
      ⟨fun h ↦ by rcases h with ((h | h) | h) | h; exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩],
       fun ⟨i, hi⟩ ↦ match i with
         | 0 => Or.inl (Or.inl (Or.inl hi)) | 1 => Or.inl (Or.inl (Or.inr hi))
         | 2 => Or.inl (Or.inr hi) | 3 => Or.inr hi⟩)
    (fun i ↦ by
      fin_cases i
      · exact shadowSeg_alcove_sub1 hOut_nn
      · exact fun _ hp ↦ (hRefl _).1
          (shadowSeg_alcove_sub1 hOut_nn (reflY_shadowSeg_iff.2 (by simpa using hp)))
      · exact shadowSeg_alcove_sub2 hOut_nn
      · exact fun _ hp ↦ (hRefl _).1
          (shadowSeg_alcove_sub2 hOut_nn (reflY_shadowSeg_iff.2 (by simpa using hp))))

/-- Alcove viewpoint `(7 / 2, 0)` inside `gapA`. -/
noncomputable def xAlcoveA : ↥gapA :=
  ⟨(7 / 2, 0), gapA_def ▸ mem_starAnnulus_iff.2
    ⟨by simp, by rw [γInAB_def]; norm_num, by rw [γOutA_def, γOutBC_def]; norm_num⟩⟩
@[simp] theorem xAlcoveA_val : xAlcoveA.1 = (7 / 2, 0) := by rfl
/-- Alcove viewpoint `(7 / 2, 0)` inside the right alcove of `gapB`. -/
noncomputable def xAlcoveB : ↥gapB :=
  ⟨(7 / 2, 0), gapB_def ▸ mem_starAnnulus_iff.2
    ⟨by simp, by rw [γInAB_def]; norm_num, by rw [γOutBC_def]; norm_num⟩⟩
@[simp] theorem xAlcoveB_val : xAlcoveB.1 = (7 / 2, 0) := by rfl

/-- Explicit covering identity `gapCoverBA (7 / 2, 0) = (7 / 2, 0)`. -/
theorem gapCoverBA_xAlcoveB : gapCoverBA xAlcoveB = xAlcoveA := by
  let s34 : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have h1p : (((1 : Circle) : ℂ).re, ((1 : Circle) : ℂ).im) = ((1 : ℝ), (0 : ℝ)) :=
    Prod.ext (by simp) (by simp)
  have hB' : gapBHomeomorph.symm (1, s34) = xAlcoveB := Subtype.ext <| by
    rw [gapBHomeomorph_symm_val, h1p, xAlcoveB_val]
    have hi : γInAB (1, 0) = 1 / 2 := by rw [γInAB_def]; norm_num
    have ho : γOutBC (1, 0) = 1 / 4 := by rw [γOutBC_def]; norm_num
    rw [hi, ho]; refine Prod.ext ?_ ?_ <;> (dsimp [s34]; norm_num)
  have hB : gapBHomeomorph xAlcoveB = (1, s34) := by rw [← hB', gapBHomeomorph.apply_symm_apply]
  have hA : gapAHomeomorph.symm (1, s34) = xAlcoveA := Subtype.ext <| by
    rw [gapAHomeomorph_symm_val, h1p, xAlcoveA_val]
    have hi : γInAB (1, 0) = 1 / 2 := by rw [γInAB_def]; norm_num
    have ho : γOutA (1, 0) = 1 / 4 := by rw [γOutA_def, γOutBC_def]; norm_num
    rw [hi, ho]; refine Prod.ext ?_ ?_ <;> (dsimp [s34]; norm_num)
  rw [gapCoverBA_def]; dsimp; rw [hB, Prod.map_apply, id_eq, one_pow, hA]

/-- At `xAlcoveA = (7 / 2, 0)` in `gapA`, `starGapCount gapA xAlcoveA = 4`. -/
theorem starGapCount_gapA_alcove_four : starGapCount gapA xAlcoveA = 4 :=
  starGapCount_alcove_eq_four gapA_def
    (fun p hp ↦ by rw [γOutA_def, ite_eq_left_iff.2 fun h ↦ absurd hp h])
    reflY_mem_gapA isClosed_gapA xAlcoveA xAlcoveA_val

/-- At `xAlcoveB = (7 / 2, 0)` in `gapB`, `starGapCount gapB xAlcoveB = 4`. -/
theorem starGapCount_gapB_alcove_four : starGapCount gapB xAlcoveB = 4 :=
  starGapCount_alcove_eq_four gapB_def (fun _ _ ↦ rfl)
    (fun p ↦ by simp only [gapB_def, mem_starAnnulus_iff, ne_eq, reflY_def, Prod.ext_iff,
      neg_eq_zero, γOutBC_def, γInAB_def, abs_neg])
    isClosed_gapB xAlcoveB xAlcoveB_val

/-- Geometric refutation (`main.tex:1957–1958`): 4-gap neighborhoods exist in `gapA`. -/
theorem not_all_starGapCount_ne_four_gapA : ¬ (∀ x : ↥gapA, starGapCount gapA x ≠ 4) :=
  fun h ↦ h xAlcoveA starGapCount_gapA_alcove_four

/-- Geometric refutation (`main.tex:1957–1958`): 4-gap neighborhoods exist in `gapB`. -/
theorem not_all_starGapCount_ne_four_gapB : ¬ (∀ x : ↥gapB, starGapCount gapB x ≠ 4) :=
  fun h ↦ h xAlcoveB starGapCount_gapB_alcove_four
end AlcoveFourGapObstruction

/-! ### 3. Gap-navigation sensor environments, distinguishability, and lifted repair -/
section GapNavigationEnvironments
/-- Geometric zone gap-count sensor on `gapA`, returning `4` inside the right alcove (`x > 3`)
and `2` outside (`xLeftA`, `xTopMidA`). -/
noncomputable def gapRegionSensorA (p : ↥gapA) : ℕ := if 3 < p.1.1 then 4 else 2
theorem measurable_gapRegionSensorA : Measurable gapRegionSensorA :=
  Measurable.ite (measurableSet_lt measurable_const
    (continuous_fst.comp continuous_subtype_val).measurable)
    measurable_const measurable_const
theorem gapRegionSensorA_xLeftA : gapRegionSensorA xLeftA = 2 := by
  simp [gapRegionSensorA, xLeftA_val]
theorem gapRegionSensorA_xTopMidA : gapRegionSensorA xTopMidA = 2 := by
  simp [gapRegionSensorA, xTopMidA_val]
theorem gapRegionSensorA_xAlcoveA : gapRegionSensorA xAlcoveA = 4 := by
  simp [gapRegionSensorA, xAlcoveA_val]; norm_num

/-- Geometric zone gap-count sensor on `gapC`, returning `4` in the wide cap/alcove zones
(`|y| > 5 / 2 ∨ |x| > 3`) including `xTopC = (0, 5)`, and `2` in the mid-corridor. -/
noncomputable def gapRegionSensorC (p : ↥gapC) : ℕ := if 5 / 2 < |p.1.2| ∨ 3 < |p.1.1| then 4 else 2
theorem measurable_gapRegionSensorC : Measurable gapRegionSensorC :=
  Measurable.ite
    ((measurableSet_lt measurable_const
        (continuous_snd.comp continuous_subtype_val).abs.measurable).union
      (measurableSet_lt measurable_const
        (continuous_fst.comp continuous_subtype_val).abs.measurable))
    measurable_const measurable_const
theorem gapRegionSensorC_xTopC : gapRegionSensorC xTopC = 4 := by
  simp [gapRegionSensorC, xTopC_val]

/-- Concrete gap-navigation `Environment` on `(↥gapA, xLeftA)` using `gapRegionSensorA` and
boundary dynamics `gapABoundaryAction`. -/
@[expose] noncomputable def gapATopEnv : Environment (MeasurableSignal TwoSignControl) ℕ :=
  Environment.ofStructure xLeftA ⟨gapRegionSensorA, measurable_gapRegionSensorA, gapABoundaryAction⟩

/-- Lifted gap-navigation `Environment` on `(↥gapB, xTopB)` along `gapCoverBA`. -/
@[expose] noncomputable def gapBTopEnv : Environment (MeasurableSignal TwoSignControl) ℕ :=
  Environment.ofStructure xTopB
    ⟨gapRegionSensorA ∘ gapCoverBA,
      measurable_gapRegionSensorA.comp isCoveringMap_gapCoverBA.continuous.measurable,
      liftInitPathAction gapATopEnv xTopB gapCoverBA isPointedCoveringMap_gapCoverBA⟩

/-- Gap-navigation `Environment` on `(↥gapC, xTopC)` combining the lifted path action over
`gapCoverCA` with the domain's own gap-count sensor `gapRegionSensorC`. -/
@[expose] noncomputable def gapCTopEnv : Environment (MeasurableSignal TwoSignControl) ℕ :=
  Environment.ofStructure xTopC
    ⟨gapRegionSensorC, measurable_gapRegionSensorC,
      liftInitPathAction gapATopEnv xTopC gapCoverCA isPointedCoveringMap_gapCoverCA⟩

/-- `gapATopEnv` and `gapBTopEnv` are historically and $\mathcal{I}$-equivalent via covering lift
along `gapCoverBA`. -/
theorem histEquiv_gapATopEnv_gapBTopEnv : HistEquiv gapATopEnv gapBTopEnv :=
  EnvHomomorphism.histEquiv (E' := gapBTopEnv) (E := gapATopEnv)
    ⟨gapCoverBA, isCoveringMap_gapCoverBA.continuous, gapCoverBA_xTopB,
      liftInitPathAction_comp gapATopEnv xTopB gapCoverBA isPointedCoveringMap_gapCoverBA,
      fun _ ↦ rfl⟩
theorem iEquiv_gapATopEnv_gapBTopEnv : IEquiv gapATopEnv gapBTopEnv :=
  (equivEquiv _ _).2 histEquiv_gapATopEnv_gapBTopEnv

/-- At `xTopB` and `xAlcoveB`, the lifted sensor of `gapBTopEnv` matches `starGapCount gapB`;
at `xDiagB`, it exhibits the planar Euclidean mismatch (`2 ≠ 3`). -/
theorem gapBTopEnv_h_xTopB :
    gapBTopEnv.h xTopB = starGapCount gapB xTopB := by
  change gapRegionSensorA (gapCoverBA xTopB) = _
  rw [gapCoverBA_xTopB, gapRegionSensorA_xLeftA, starGapCount_gapB_xTopB]
theorem gapBTopEnv_h_xAlcoveB :
    gapBTopEnv.h xAlcoveB = starGapCount gapB xAlcoveB := by
  change gapRegionSensorA (gapCoverBA xAlcoveB) = _
  rw [gapCoverBA_xAlcoveB, gapRegionSensorA_xAlcoveA, starGapCount_gapB_alcove_four]
theorem gapBTopEnv_h_ne_starGapCount_xDiagB :
    gapBTopEnv.h xDiagB ≠ starGapCount gapB xDiagB := by
  change gapRegionSensorA (gapCoverBA xDiagB) ≠ _
  rw [gapCoverBA_xDiagB, gapRegionSensorA_xTopMidA, starGapCount_gapB_xDiagB]; decide

private lemma not_hist_of_base_sensor_ne {𝒰 Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] (E₁ E₂ : Environment 𝒰 Y) (u : 𝒰) (hu : 0 < (ControlSpace.duration u : ℝ))
    (hne : E₁.h E₁.x₀ ≠ E₂.h E₂.x₀) : ¬ HistEquiv E₁ E₂ ∧ ¬ IEquiv E₁ E₂ := by
  have hi : ¬ IEquiv E₁ E₂ := fun h ↦ hne <| by
    have hEq := (iEquiv_def E₁ E₂).1 h u
    have h0 : 0 < (E₁.sensory u).duration := by simpa using hu
    have h1 : (E₁.sensory u).atTime 0 le_rfl h0 =
        (E₂.sensory u).atTime 0 le_rfl (by simpa using h0) :=
      SensorySignal.atTime_congr hEq le_rfl h0 (by simpa using h0)
    rw [Environment.sensory_atTime E₁ u le_rfl h0,
      Environment.sensory_atTime E₂ u le_rfl (by simpa using h0)] at h1
    simpa [Real.toNNReal_zero, ControlSpace.take_zero, InitPathAction.apply_empty] using h1
  exact ⟨fun hh ↦ hi ((equivEquiv _ _).2 hh), hi⟩

/-- General distinguishability theorem (`ex:GapNavTrees`): for ANY control space `𝒰` possessing a
positive-duration signal and ANY Borel gap-count environments on `(gapC, xTopC)`, `(gapA, xLeftA)`,
and `(gapB, xTopB)` whose sensors report `starGapCount` at the basepoints (`4` vs `2`), `EC` is
neither historically nor $\mathcal{I}$-equivalent to `EA` or `EB`. -/
theorem gapC_not_histEquiv_of_gapCount {𝒰 : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    (u : 𝒰) (hu : 0 < ControlSpace.duration u)
    (hA : ↥gapA → ℕ) (hhA : Measurable hA) (pA : InitPathAction 𝒰 ↥gapA xLeftA)
    (hB : ↥gapB → ℕ) (hhB : Measurable hB) (pB : InitPathAction 𝒰 ↥gapB xTopB)
    (hC : ↥gapC → ℕ) (hhC : Measurable hC) (pC : InitPathAction 𝒰 ↥gapC xTopC)
    (hA0 : hA xLeftA = starGapCount gapA xLeftA)
    (hB0 : hB xTopB = starGapCount gapB xTopB)
    (hC0 : hC xTopC = starGapCount gapC xTopC) :
    let EA := Environment.ofStructure xLeftA ⟨hA, hhA, pA⟩
    let EB := Environment.ofStructure xTopB ⟨hB, hhB, pB⟩
    let EC := Environment.ofStructure xTopC ⟨hC, hhC, pC⟩
    ¬ HistEquiv EC EA ∧ ¬ IEquiv EC EA ∧ ¬ HistEquiv EC EB ∧ ¬ IEquiv EC EB := by
  intro EA EB EC
  have hCA := not_hist_of_base_sensor_ne EC EA u hu (by
    change hC xTopC ≠ hA xLeftA
    rw [hC0, hA0, starGapCount_gapC_xTopC, starGapCount_gapA_xLeftA]; decide)
  have hCB := not_hist_of_base_sensor_ne EC EB u hu (by
    change hC xTopC ≠ hB xTopB
    rw [hC0, hB0, starGapCount_gapC_xTopC, starGapCount_gapB_xTopB]; decide)
  exact ⟨hCA.1, hCA.2, hCB.1, hCB.2⟩

private noncomputable def twoSignUnitCtrl : MeasurableSignal TwoSignControl :=
  MeasurableSignal.const ⟨1, Or.inr rfl⟩ 1

private lemma dur_twoSignUnitCtrl :
    0 < ControlSpace.duration twoSignUnitCtrl := by
  change 0 < (twoSignUnitCtrl.duration : ℝ≥0)
  rw [twoSignUnitCtrl, MeasurableSignal.duration_const]; exact one_pos

/-- Concrete distinguishability of `gapCTopEnv` from `gapATopEnv` and `gapBTopEnv`. -/
theorem not_histEquiv_gapCTopEnv_gapATopEnv : ¬ HistEquiv gapCTopEnv gapATopEnv :=
  (not_hist_of_base_sensor_ne gapCTopEnv gapATopEnv twoSignUnitCtrl dur_twoSignUnitCtrl (by
    change gapRegionSensorC xTopC ≠ gapRegionSensorA xLeftA
    rw [gapRegionSensorC_xTopC, gapRegionSensorA_xLeftA]; decide)).1
theorem not_iEquiv_gapCTopEnv_gapATopEnv : ¬ IEquiv gapCTopEnv gapATopEnv :=
  (not_hist_of_base_sensor_ne gapCTopEnv gapATopEnv twoSignUnitCtrl dur_twoSignUnitCtrl (by
    change gapRegionSensorC xTopC ≠ gapRegionSensorA xLeftA
    rw [gapRegionSensorC_xTopC, gapRegionSensorA_xLeftA]; decide)).2
theorem not_histEquiv_gapCTopEnv_gapBTopEnv : ¬ HistEquiv gapCTopEnv gapBTopEnv :=
  (not_hist_of_base_sensor_ne gapCTopEnv gapBTopEnv twoSignUnitCtrl dur_twoSignUnitCtrl (by
    change gapRegionSensorC xTopC ≠ gapRegionSensorA (gapCoverBA xTopB)
    rw [gapCoverBA_xTopB, gapRegionSensorC_xTopC, gapRegionSensorA_xLeftA]; decide)).1
theorem not_iEquiv_gapCTopEnv_gapBTopEnv : ¬ IEquiv gapCTopEnv gapBTopEnv :=
  (not_hist_of_base_sensor_ne gapCTopEnv gapBTopEnv twoSignUnitCtrl dur_twoSignUnitCtrl (by
    change gapRegionSensorC xTopC ≠ gapRegionSensorA (gapCoverBA xTopB)
    rw [gapCoverBA_xTopB, gapRegionSensorC_xTopC, gapRegionSensorA_xLeftA]; decide)).2

/-- Lifted VR-glasses sensor on `gapC` (`cor_lift_gapC_to_gapA`, `main.tex:1958–1960`): there exists
a measurable sensor `h' : ↥gapC → ℕ` making `gapC` with the same lifted dynamics equivalent to
both `gapATopEnv` and `gapBTopEnv`. -/
theorem exists_gapC_sensor_histEquiv_gapATopEnv :
    ∃ (h' : ↥gapC → ℕ) (hh' : Measurable h')
      (p' : InitPathAction (MeasurableSignal TwoSignControl) ↥gapC xTopC),
      HistEquiv gapATopEnv (Environment.ofStructure xTopC ⟨h', hh', p'⟩) ∧
      IEquiv gapATopEnv (Environment.ofStructure xTopC ⟨h', hh', p'⟩) ∧
      HistEquiv gapBTopEnv (Environment.ofStructure xTopC ⟨h', hh', p'⟩) ∧
      IEquiv gapBTopEnv (Environment.ofStructure xTopC ⟨h', hh', p'⟩) := by
  obtain ⟨h', hh', p', hHistA, hIA⟩ :=
    cor_lift_gapC_to_gapA gapRegionSensorA measurable_gapRegionSensorA gapABoundaryAction
  have hHistB : HistEquiv gapBTopEnv (Environment.ofStructure xTopC ⟨h', hh', p'⟩) :=
    equivalence_histEquiv.trans (equivalence_histEquiv.symm histEquiv_gapATopEnv_gapBTopEnv) hHistA
  exact ⟨h', hh', p', hHistA, hIA, hHistB, (equivEquiv _ _).2 hHistB⟩
end GapNavigationEnvironments
end Papers.arxiv_2402_18323
