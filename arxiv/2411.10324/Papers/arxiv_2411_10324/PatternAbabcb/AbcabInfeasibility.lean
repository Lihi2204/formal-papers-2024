module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Eleni Hübner-Rosenau,
   "One-dimensional inelastic collapse of four particles: asymmetric collision sequences and
   spherical billiard reduction", arXiv:2411.10324, https://arxiv.org/abs/2411.10324, DOI:
   https://doi.org/10.1088/1361-6544/adc9ee. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10324.Model
public import Papers.arxiv_2411_10324.PatternAbabcb.Homography
public import Papers.arxiv_2411_10324.PatternAbabcb.Certificates
public import Papers.arxiv_2411_10324.PatternAbabcb.CipraThresholds
public import Papers.arxiv_2411_10324.PatternAbabcb.AbcabSpectrum
public import Papers.arxiv_2411_10324.PatternAbabcb.AbcabTrajectory

import PaperLib.Algebra.Polynomial.SturmInterval

/-!
# Collision Order Failure and Infeasibility of Self-Similar `abcab` Trajectories

Completes the analysis of the `abcab` pattern from the remark in Section 3 of
`asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`, lines
321–326):

1. On `(0, cipraMaxR2)` (`3 - 2√2`), for both positive eigenvalue branches `abcabLowerLam r` and
   `abcabUpperLam r` and the unique positive fixed point `abcabPosX r` of the 5-step homography,
   `abcabPosX r` solves the fixed-point quadratic (`abcabPosX_solves_fix`), `q2[2] < 0`
   (`abcabQ2_2Num_neg_of_mem_Ioo`), `p2[2] > 0` (`abcabP2_2Num_pos_of_mem_Ioo`), and
   `abcabGapNum r lam (abcabPosX r) > 0` (`abcabGapNum_pos_of_mem_Ioo`).
2. Consequently, on `(0, cipraMaxR2)`, after the first `.a` and `.b` collisions, collision `.a`
   strictly precedes `.c` (`t_a < t_c`, `p3[0] < 0`), preventing `abcab`
   (`abcab_selfSimilar_collision_a_before_c`), and on the entire range `(0, 1)` there exist no
   self-similar `abcab` initial data (`not_isAbcabSelfSimilarData`).

All results hold under standard Lean axioms.

## Source correspondence

- `asymmetric_patterns_eleni.tex` (`arXiv:2411.10324`):
  Remark on the infeasibility of self-similar `abcab` trajectories (lines 321–326).

## Formalization Notes

None.
-/

public section

open Matrix WithLp

namespace Papers.arxiv_2411_10324

section AbcabSignAndResultantAnalysis

private lemma pos_on_connected_of_ne_zero {f : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hcont : ContinuousOn f s) (hne : ∀ r ∈ s, f r ≠ 0) {r₁ : ℝ} (hr₁ : r₁ ∈ s)
    (hpos : 0 < f r₁) : ∀ r ∈ s, 0 < f r := by
  intro r hr; by_contra hle; push Not at hle
  have hneg : f r < 0 := lt_of_le_of_ne hle (hne r hr)
  rcases le_total r r₁ with hrr₁ | hr₁r
  · have hsub : Set.Icc r r₁ ⊆ s := hs.ordConnected.out hr hr₁
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hrr₁ (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne c (hsub hc) hcz
  · have hsub : Set.Icc r₁ r ⊆ s := hs.ordConnected.out hr₁ hr
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hr₁r (hcont.mono hsub) ⟨hneg.le, hpos.le⟩
    exact hne c (hsub hc) hcz

private lemma abcabCp32_q22_resultant {r lam : ℝ} (hcp : abcabCp32 r lam = 0)
    (hq22 : abcabQ2_2Num r lam = 0) :
    -1024 * r ^ 5 * (r + 1) ^ 6 * (r ^ 2 - 6 * r + 1) ^ 2 * (5 * r ^ 2 - 6 * r + 5) = 0 := by
  have hcp' : 32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 = 0 := by
    rw [abcabCp32_apply] at hcp; exact hcp
  have hq' : (-16) * lam ^ 2 + (r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1) * lam +
      (-16 * r ^ 4) = 0 := by rw [abcabQ2_2Num_apply] at hq22; linear_combination hq22
  have hres := sylvester32_eq_zero hcp' hq'
  simp only [sylvester32Poly_def] at hres ⊢; linear_combination hres

private lemma r20_roots_bracket :
    abcabLowerLam (1 / 20) ∈ Set.Ioo ((69 : ℝ) / 10 ^ 6) (71 / 10 ^ 6) ∧
      abcabUpperLam (1 / 20) ∈ Set.Ioo ((3271 : ℝ) / 10000) (3273 / 10000) ∧
      abcabPosX (1 / 20) ∈ Set.Ioo ((1136 : ℝ) / 1000) (1137 / 1000) := by
  have hr : (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) cipraMaxR2 :=
    ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
  have htri := abcabCp32_roots_trichotomy hr
  have hx := abcabPosX_spec hr
  have hc_lo_a : 0 < abcabCp32 (1 / 20) (69 / 10 ^ 6) := by rw [abcabCp32_apply]; norm_num
  have hc_lo_b : abcabCp32 (1 / 20) (71 / 10 ^ 6) < 0 := by rw [abcabCp32_apply]; norm_num
  have hc_up_a : abcabCp32 (1 / 20) (3271 / 10000) < 0 := by rw [abcabCp32_apply]; norm_num
  have hc_up_b : 0 < abcabCp32 (1 / 20) (3273 / 10000) := by rw [abcabCp32_apply]; norm_num
  have hk_a : abcabFixedPtK (1 / 20) (1136 / 1000) < 0 := by rw [abcabFixedPtK_apply]; norm_num
  have hk_b : 0 < abcabFixedPtK (1 / 20) (1137 / 1000) := by rw [abcabFixedPtK_apply]; norm_num
  have hcl : Continuous (fun lam : ℝ ↦ abcabCp32 (1 / 20) lam) := by
    simp only [abcabCp32_apply]; fun_prop
  have hck : Continuous (fun x : ℝ ↦ abcabFixedPtK (1 / 20) x) := by
    simp only [abcabFixedPtK_apply]; fun_prop
  obtain ⟨l_lo, hl_lo, hzl_lo⟩ := intermediate_value_Icc' (by norm_num : (69 : ℝ) / 10 ^ 6 ≤
    71 / 10 ^ 6) hcl.continuousOn ⟨hc_lo_b.le, hc_lo_a.le⟩
  obtain ⟨l_up, hl_up, hzl_up⟩ := intermediate_value_Icc
    (by norm_num : (3271 : ℝ) / 10000 ≤ 3273 / 10000) hcl.continuousOn ⟨hc_up_a.le, hc_up_b.le⟩
  obtain ⟨x0, hx0, hzx0⟩ := intermediate_value_Icc (by norm_num : (1136 : ℝ) / 1000 ≤ 1137 / 1000)
    hck.continuousOn ⟨hk_a.le, hk_b.le⟩
  have hl_lo_eq : l_lo = abcabLowerLam (1 / 20) := by
    rcases htri.2.2.2.2.2.2 l_lo (by linarith [hl_lo.1]) hzl_lo with h | h
    · exact h
    · linarith [hl_lo.2, htri.2.2.1]
  have hl_up_eq : l_up = abcabUpperLam (1 / 20) := by
    rcases htri.2.2.2.2.2.2 l_up (by linarith [hl_up.1]) hzl_up with h | h
    · linarith [hl_up.1, htri.2.1]
    · exact h
  have hx0_eq : x0 = abcabPosX (1 / 20) := hx.2.2.2.1 x0 (by linarith [hx0.1]) hzx0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.1 fun h ↦ by rw [← h] at hzl_lo; linarith
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.2 fun h ↦ by rw [h] at hzl_lo; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.1 fun h ↦ by rw [← h] at hzl_up; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.2 fun h ↦ by rw [h] at hzl_up; linarith
  · rw [← hx0_eq]; exact lt_of_le_of_ne hx0.1 fun h ↦ by rw [← h] at hzx0; linarith
  · rw [← hx0_eq]; exact lt_of_le_of_ne hx0.2 fun h ↦ by rw [h] at hzx0; linarith

/-- On `(0, cipraMaxR2)`, `abcabQ2_2Num r lam < 0` on both positive eigenvalue branches. -/
theorem abcabQ2_2Num_neg_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    abcabQ2_2Num r (abcabLowerLam r) < 0 ∧ abcabQ2_2Num r (abcabUpperLam r) < 0 := by
  have hr20 : (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) cipraMaxR2 :=
    ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
  obtain ⟨hlo20, hup20, _⟩ := r20_roots_bracket
  have hne : ∀ (lam : ℝ → ℝ), (∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, abcabCp32 s (lam s) = 0) →
      ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, -abcabQ2_2Num s (lam s) ≠ 0 := by
    intro lam hcp s hs h0
    have hq0 : abcabQ2_2Num s (lam s) = 0 := neg_eq_zero.mp h0
    have hres := abcabCp32_q22_resultant (hcp s hs) hq0
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans cipraMaxR2_lt_one⟩
    have hq2 : s ^ 2 - 6 * s + 1 ≠ 0 := ((quadTwo_pos_iff hs01).mpr hs.2).ne'
    have h5 : 5 * s ^ 2 - 6 * s + 5 ≠ 0 := by nlinarith [sq_nonneg (5 * s - 3)]
    have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
    simp only [mul_eq_zero, pow_eq_zero_iff', ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
      and_true, hs.1.ne', hs1, hq2, h5, or_false] at hres
    norm_num at hres
  have hcont : ∀ (lam : ℝ → ℝ), ContinuousOn lam (Set.Ioo (0 : ℝ) cipraMaxR2) →
      ContinuousOn (fun s ↦ -abcabQ2_2Num s (lam s)) (Set.Ioo (0 : ℝ) cipraMaxR2) := by
    intro lam hl; simp only [abcabQ2_2Num_apply]
    have hlin : ContinuousOn (fun s : ℝ ↦ s ^ 4 - 12 * s ^ 3 + 6 * s ^ 2 - 12 * s + 1)
        (Set.Ioo (0 : ℝ) cipraMaxR2) := by fun_prop
    exact (((continuousOn_const.mul (hl.pow 2)).add (hlin.mul hl)).sub
      (continuousOn_const.mul (continuousOn_id.pow 4))).neg
  have h20_lo : 0 < -abcabQ2_2Num (1 / 20) (abcabLowerLam (1 / 20)) := by
    rw [abcabQ2_2Num_apply]; nlinarith [hlo20.1, hlo20.2]
  have h20_up : 0 < -abcabQ2_2Num (1 / 20) (abcabUpperLam (1 / 20)) := by
    rw [abcabQ2_2Num_apply]; nlinarith [hup20.1, hup20.2]
  exact ⟨neg_pos.mp (pos_on_connected_of_ne_zero (convex_Ioo 0 cipraMaxR2)
      (hcont abcabLowerLam continuousOn_abcabLowerLam)
      (hne abcabLowerLam fun s hs ↦ (abcabCp32_roots_trichotomy hs).2.2.2.2.1) hr20 h20_lo r hr),
    neg_pos.mp (pos_on_connected_of_ne_zero (convex_Ioo 0 cipraMaxR2)
      (hcont abcabUpperLam continuousOn_abcabUpperLam)
      (hne abcabUpperLam fun s hs ↦ (abcabCp32_roots_trichotomy hs).2.2.2.2.2.1) hr20 h20_up r hr)⟩

/-- Degree-12 palindromic resultant polynomial `abcabGapResP12` from eliminating `(x, λ)`. -/
noncomputable def abcabGapResP12 (r : ℝ) : ℝ :=
  r ^ 12 - 28 * r ^ 11 + 314 * r ^ 10 - 1868 * r ^ 9 + 6623 * r ^ 8 - 14424 * r ^ 7 +
    19020 * r ^ 6 - 14424 * r ^ 5 + 6623 * r ^ 4 - 1868 * r ^ 3 + 314 * r ^ 2 - 28 * r + 1
theorem abcabGapResP12_def : abcabGapResP12 = fun r : ℝ ↦
    r ^ 12 - 28 * r ^ 11 + 314 * r ^ 10 - 1868 * r ^ 9 + 6623 * r ^ 8 - 14424 * r ^ 7 +
      19020 * r ^ 6 - 14424 * r ^ 5 + 6623 * r ^ 4 - 1868 * r ^ 3 + 314 * r ^ 2 - 28 * r + 1 :=
  by rfl
@[simp, grind =] theorem abcabGapResP12_apply (r : ℝ) : abcabGapResP12 r =
    r ^ 12 - 28 * r ^ 11 + 314 * r ^ 10 - 1868 * r ^ 9 + 6623 * r ^ 8 - 14424 * r ^ 7 +
      19020 * r ^ 6 - 14424 * r ^ 5 + 6623 * r ^ 4 - 1868 * r ^ 3 + 314 * r ^ 2 - 28 * r + 1 :=
  by rfl

theorem abcabGapResP12_factor (r : ℝ) :
    abcabGapResP12 r = (r ^ 3 - 9 * r ^ 2 + 5 * r - 1) ^ 2 * (r ^ 3 - 5 * r ^ 2 + 9 * r - 1) ^ 2 :=
  by rw [abcabGapResP12_apply]; ring

private def abcabGapResP12List : List ℚ :=
  [1, -28, 314, -1868, 6623, -14424, 19020, -14424, 6623, -1868, 314, -28, 1]

private lemma abcabGapResP12_ratList (r : ℝ) :
    ((Polynomial.ratListToPoly abcabGapResP12List).map (Rat.castHom ℝ)).eval r =
      abcabGapResP12 r := by
  simp [abcabGapResP12List, Polynomial.ratListToPoly_cons, Polynomial.ratListToPoly_nil]; ring

/-- Unique real root of `abcabGapResP12` in `(0, 17158/100000)` lies in `(118/1000, 119/1000)`. -/
theorem existsUnique_root_abcabGapResP12_Ioo :
    (∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) (17158 / 100000) ∧ abcabGapResP12 r = 0) ∧
      (∃! r : ℝ, r ∈ Set.Ioo ((118 : ℝ) / 1000) (119 / 1000) ∧ abcabGapResP12 r = 0) := by
  refine ⟨?_, ?_⟩
  · simpa only [abcabGapResP12_ratList, Rat.cast_zero, Rat.cast_divInt, Int.cast_ofNat] using
      (Polynomial.polyUniqueRootIooBool_eq_true_iff abcabGapResP12List 0
        (Rat.divInt 17158 100000)).mp (by decide)
  · simpa only [abcabGapResP12_ratList, Rat.cast_divInt, Int.cast_ofNat] using
      (Polynomial.polyUniqueRootIooBool_eq_true_iff abcabGapResP12List
        (Rat.divInt 118 1000) (Rat.divInt 119 1000)).mp (by decide)

/-- Resultant elimination `(r^2 - 6 r + 1)^7 * abcabGapResP12 r = 0` and cubic factor
`r^3 - 5 r^2 + 9 r - 1 = 0` from `abcabCp32 = 0`, `c x^2 + (d - a) x - b = 0`, and
`abcabGapNum = 0` on `r ∈ (0, cipraMaxR2)`. -/
theorem abcabGap_resultant {r lam x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) (hlam : 0 < lam)
    (hcp : abcabCp32 r lam = 0)
    (hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0)
    (hgap : abcabGapNum r lam x = 0) :
    (r ^ 2 - 6 * r + 1) ^ 7 * abcabGapResP12 r = 0 ∧
      r ^ 3 - 5 * r ^ 2 + 9 * r - 1 = 0 := by
  have hrpos : 0 < r := hr.1
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  let q11 := (r - 1) ^ 2 * lam + 4 * r ^ 3
  let ax := 2 * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam * q11
  let bx := 2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) * abcabQ2_2Num r lam +
    (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam * abcabVNum r lam
  have hlin : ax * x + bx = 0 := by
    have hid : abcabGapNum r lam x = ax * x + bx := by
      simp only [ax, bx, q11, abcabGapNum_apply]; ring
    rwa [← hid]
  have helim := sylvester21_eq_zero (b₂ := abcabC r lam) (b₁ := abcabD r lam - abcabA r lam)
    (b₀ := -abcabB r lam) (c₁ := ax) (c₀ := bx) (by linear_combination hfix) hlin
  let qcore := (32 * r - 96) * lam ^ 3 +
    (-4 * r ^ 5 + 44 * r ^ 4 - 96 * r ^ 3 + 144 * r ^ 2 - 92 * r + 4) * lam ^ 2 +
    (-r ^ 8 + 11 * r ^ 7 - 33 * r ^ 6 + 91 * r ^ 5 - 171 * r ^ 4 + 57 * r ^ 3 -
      19 * r ^ 2 + r) * lam + (8 * r ^ 8 - 40 * r ^ 7 + 56 * r ^ 6 - 24 * r ^ 5)
  have hfac : abcabC r lam * bx ^ 2 - (abcabD r lam - abcabA r lam) * ax * bx +
      (-abcabB r lam) * ax ^ 2 =
      16 * lam * r ^ 3 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * q11 ^ 2 * qcore := by
    simp only [ax, bx, q11, qcore, abcabA_apply, abcabB_apply, abcabC_apply, abcabD_apply,
      abcabQ2_2Num_apply, abcabVNum_apply]; ring
  rw [hfac] at helim
  have hq2 : r ^ 2 - 6 * r + 1 ≠ 0 := ((quadTwo_pos_iff hr01).mpr hr.2).ne'
  have hq11_ne : q11 ≠ 0 := by dsimp [q11]; positivity
  have hrp1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hqcore : qcore = 0 := by
    have hpre : 16 * lam * r ^ 3 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * q11 ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam.ne')
        (pow_ne_zero 3 hr.1.ne')) (pow_ne_zero 3 hrp1)) hq2) (pow_ne_zero 2 hq11_ne)
    exact (mul_eq_zero.mp helim).resolve_left hpre
  let qrem := (8 * r ^ 4 - 8 * r ^ 3 + 56 * r ^ 2 + 40 * r - 32) * lam ^ 2 +
    (-r ^ 8 + 11 * r ^ 7 - 21 * r ^ 6 + 15 * r ^ 5 - 35 * r ^ 4 - 15 * r ^ 3 + 57 * r ^ 2 -
      11 * r) * lam + (8 * r ^ 8 - 40 * r ^ 7 + 24 * r ^ 6 + 72 * r ^ 5)
  have hrem_eq : 32 * qrem = 32 * qcore - (32 * r - 96) * abcabCp32 r lam := by
    simp only [qrem, qcore, abcabCp32_apply]; ring
  have hqrem : qrem = 0 := by
    have h0 : 32 * qrem = 0 := by rw [hrem_eq, hqcore, hcp]; ring
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hcp' : 32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 = 0 := by
    rw [abcabCp32_apply] at hcp; exact hcp
  have hres := sylvester32_eq_zero hcp' hqrem
  have hres_fac : sylvester32Poly 32 (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12)
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) (32 * r ^ 5)
      (8 * r ^ 4 - 8 * r ^ 3 + 56 * r ^ 2 + 40 * r - 32)
      (-r ^ 8 + 11 * r ^ 7 - 21 * r ^ 6 + 15 * r ^ 5 - 35 * r ^ 4 - 15 * r ^ 3 + 57 * r ^ 2 -
        11 * r)
      (8 * r ^ 8 - 40 * r ^ 7 + 24 * r ^ 6 + 72 * r ^ 5) =
      8192 * r ^ 7 * (r + 1) ^ 9 * (r - 1) ^ 2 * (r ^ 2 - 6 * r + 1) ^ 2 *
        (r ^ 3 - 5 * r ^ 2 + 9 * r - 1) ^ 2 := by
    rw [sylvester32Poly_def]; ring
  rw [hres_fac] at hres
  have hrm1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr01.2.ne
  have hpre : 8192 * r ^ 7 * (r + 1) ^ 9 * (r - 1) ^ 2 * (r ^ 2 - 6 * r + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 7 hr.1.ne'))
      (pow_ne_zero 9 hrp1)) (pow_ne_zero 2 hrm1)) (pow_ne_zero 2 hq2)
  have hcube : r ^ 3 - 5 * r ^ 2 + 9 * r - 1 = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hres).resolve_left hpre)
  refine ⟨?_, hcube⟩
  rw [abcabGapResP12_factor, hcube]; ring

private noncomputable def abcabQx (r x : ℝ) : ℝ :=
  (r ^ 4 - 4 * r ^ 3 - 10 * r ^ 2 - 4 * r + 1) * x ^ 2 +
    (-4 * r ^ 4 + 4 * r ^ 3 - 12 * r ^ 2 - 4 * r) * x +
    (-5 * r ^ 4 - 18 * r ^ 2 + 8 * r - 1)

private lemma abcabQx_apply (r x : ℝ) : abcabQx r x =
    (r ^ 4 - 4 * r ^ 3 - 10 * r ^ 2 - 4 * r + 1) * x ^ 2 +
      (-4 * r ^ 4 + 4 * r ^ 3 - 12 * r ^ 2 - 4 * r) * x +
      (-5 * r ^ 4 - 18 * r ^ 2 + 8 * r - 1) := by rfl

private lemma abcabCp32_fixedPt_qx_id (r lam x : ℝ) :
    let b2 := -8 * ((r - 1) ^ 2 * x + (r ^ 2 - 6 * r + 1))
    let fix_eq := abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam
    (r + 1) * (b2 ^ 2 * abcabCp32 r lam - (32 * lam * b2 - 64 * abcabQx r x) * fix_eq) =
      64 * (lam * (r ^ 4 * x + r ^ 4 - 4 * r ^ 3 * x - 8 * r ^ 3 - 10 * r ^ 2 * x - 2 * r ^ 2 -
        4 * r * x - 8 * r + x + 1) - 16 * r ^ 4) * abcabFixedPtK r x := by
  simp only [abcabCp32_apply, abcabA_apply, abcabB_apply, abcabC_apply, abcabD_apply,
    abcabQx_apply, abcabFixedPtK_apply]; ring

private lemma abcabFixedPtK_qx_resultant {r x : ℝ} (hk : abcabFixedPtK r x = 0)
    (hqx : abcabQx r x = 0) :
    4096 * r ^ 8 * (r + 1) ^ 6 * (r ^ 2 - 6 * r + 1) * (r ^ 3 - 5 * r ^ 2 + 9 * r - 1) ^ 2 = 0 := by
  have hk' : 2 * (r + 1) ^ 3 * (r ^ 2 - 6 * r + 1) * x ^ 3 +
      (r ^ 7 - 7 * r ^ 6 - 9 * r ^ 5 + 7 * r ^ 4 - 9 * r ^ 3 - 33 * r ^ 2 - 15 * r + 1) * x ^ 2 +
      (-4 * r ^ 7 + 4 * r ^ 6 + 6 * r ^ 5 - 34 * r ^ 4 - 40 * r ^ 3 + 6 * r - 2) * x +
      (-5 * r ^ 7 + 3 * r ^ 6 + 9 * r ^ 5 - 31 * r ^ 4 - 43 * r ^ 3 - 3 * r ^ 2 + 7 * r - 1) =
      0 := by rw [abcabFixedPtK_apply] at hk; exact hk
  have hq' : (r ^ 4 - 4 * r ^ 3 - 10 * r ^ 2 - 4 * r + 1) * x ^ 2 +
      (-4 * r ^ 4 + 4 * r ^ 3 - 12 * r ^ 2 - 4 * r) * x +
      (-5 * r ^ 4 - 18 * r ^ 2 + 8 * r - 1) = 0 := by
    rw [abcabQx_apply] at hqx; exact hqx
  have hres := sylvester32_eq_zero hk' hq'
  simp only [sylvester32Poly_def] at hres ⊢; linear_combination hres

private lemma p3gap_strictMono (r s : ℝ) (hrs : r < s) :
    r ^ 3 - 5 * r ^ 2 + 9 * r - 1 < s ^ 3 - 5 * s ^ 2 + 9 * s - 1 := by
  have hpos : 0 < 3 / 4 * (s + r - 10 / 3) ^ 2 + 1 / 4 * (s - r) ^ 2 + 2 / 3 := by positivity
  have hid : (s ^ 3 - 5 * s ^ 2 + 9 * s - 1) - (r ^ 3 - 5 * r ^ 2 + 9 * r - 1) =
      (s - r) * (3 / 4 * (s + r - 10 / 3) ^ 2 + 1 / 4 * (s - r) ^ 2 + 2 / 3) := by ring
  linarith [mul_pos (sub_pos.mpr hrs) hpos]

private lemma p3gap_ne_zero_of_le_118 {r : ℝ} (hr : r ≤ 118 / 1000) :
    r ^ 3 - 5 * r ^ 2 + 9 * r - 1 ≠ 0 := by
  have h118 : ((118 : ℝ) / 1000) ^ 3 - 5 * (118 / 1000) ^ 2 + 9 * (118 / 1000) - 1 < 0 := by
    norm_num
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact h118.ne
  · exact ((p3gap_strictMono r (118 / 1000) hlt).trans h118).ne

private lemma p3gap_ne_zero_of_ge_119 {r : ℝ} (hr : (119 : ℝ) / 1000 ≤ r) :
    r ^ 3 - 5 * r ^ 2 + 9 * r - 1 ≠ 0 := by
  have h119 : 0 < ((119 : ℝ) / 1000) ^ 3 - 5 * (119 / 1000) ^ 2 + 9 * (119 / 1000) - 1 := by
    norm_num
  rcases eq_or_lt_of_le hr with rfl | hlt
  · exact h119.ne'
  · exact (h119.trans (p3gap_strictMono (119 / 1000) r hlt)).ne'

private lemma r118_119_roots_bracket {r : ℝ} (hr : r ∈ Set.Icc ((118 : ℝ) / 1000) (119 / 1000)) :
    abcabLowerLam r ∈ Set.Ioo ((38 : ℝ) / 10000) (43 / 10000) ∧
      abcabUpperLam r ∈ Set.Ioo ((249 : ℝ) / 1000) (254 / 1000) ∧
      (22 : ℝ) / 10 < abcabPosX r := by
  have hr_ioo : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2 :=
    ⟨by linarith [hr.1], hr.2.trans_lt (by linarith [cipraMaxR2_bounds.1])⟩
  have htri := abcabCp32_roots_trichotomy hr_ioo
  have hx := abcabPosX_spec hr_ioo
  have hrk : ∀ k : ℕ, (118 / 1000 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (119 / 1000 : ℝ) ^ k := fun k ↦
    ⟨pow_le_pow_left₀ (by norm_num) hr.1 k, pow_le_pow_left₀ (by linarith [hr.1]) hr.2 k⟩
  have hr1 : (118 / 1000 : ℝ) ≤ r ∧ r ≤ 119 / 1000 := hr
  have hr2 := hrk 2; have hr3 := hrk 3; have hr4 := hrk 4; have hr5 := hrk 5
  have hr6 := hrk 6; have hr7 := hrk 7
  have hc_lo_a : 0 < abcabCp32 r (38 / 10000) := by
    have hid : abcabCp32 r (38 / 10000) = (39943 / 1250) * r ^ 5 +
        (949639 / 6250000) * r ^ 4 - (188917 / 3125000) * r ^ 3 +
        (142139 / 1562500) * r ^ 2 - (9139 / 625000) * r - 41876 / 244140625 := by
      rw [abcabCp32_apply]; ring
    rw [hid]; linarith [hr5.1, hr4.1, hr3.2, hr2.1, hr1.2]
  have hc_lo_b : abcabCp32 r (43 / 10000) < 0 := by
    have hid : abcabCp32 r (43 / 10000) = (79871 / 2500) * r ^ 5 +
        (4298151 / 25000000) * r ^ 4 - (854453 / 12500000) * r ^ 3 +
        (643151 / 6250000) * r ^ 2 - (41151 / 2500000) * r - 6854243 / 31250000000 := by
      rw [abcabCp32_apply]; ring
    rw [hid]; linarith [hr5.2, hr4.2, hr3.1, hr2.2, hr1.1]
  have hc_up_a : abcabCp32 r (249 / 1000) < 0 := by
    have hid : abcabCp32 r (249 / 1000) = (7253 / 250) * r ^ 5 +
        (2427999 / 250000) * r ^ 4 - (311997 / 125000) * r ^ 3 +
        (311499 / 62500) * r ^ 2 + (37101 / 25000) * r - 3906063 / 15625000 := by
      rw [abcabCp32_apply]; ring
    rw [hid]; linarith [hr5.2, hr4.2, hr3.1, hr2.2, hr1.2]
  have hc_up_b : 0 < abcabCp32 r (254 / 1000) := by
    have hid : abcabCp32 r (254 / 1000) = (3619 / 125) * r ^ 5 +
        (618871 / 62500) * r ^ 4 - (78613 / 31250) * r ^ 3 +
        (79121 / 15625) * r ^ 2 + (9779 / 6250) * r - 1951609 / 7812500 := by
      rw [abcabCp32_apply]; ring
    rw [hid]; linarith [hr5.1, hr4.1, hr3.2, hr2.1, hr1.1]
  have hk_a : abcabFixedPtK r (22 / 10) < 0 := by
    have hid : abcabFixedPtK r (22 / 10) = -(224 / 25) * r ^ 7 - (552 / 25) * r ^ 6 -
        (8 / 125) * r ^ 5 - (16976 / 125) * r ^ 4 - (59088 / 125) * r ^ 3 -
        (57608 / 125) * r ^ 2 - (14536 / 125) * r + 2592 / 125 := by
      rw [abcabFixedPtK_apply]; ring
    rw [hid]; linarith [hr7.1, hr6.1, hr5.1, hr4.1, hr3.1, hr2.1, hr1.1]
  have hcl : Continuous (fun lam : ℝ ↦ abcabCp32 r lam) := by
    simp only [abcabCp32_apply]; fun_prop
  obtain ⟨l_lo, hl_lo, hzl_lo⟩ := intermediate_value_Icc'
    (by norm_num : (38 : ℝ) / 10000 ≤ 43 / 10000) hcl.continuousOn ⟨hc_lo_b.le, hc_lo_a.le⟩
  obtain ⟨l_up, hl_up, hzl_up⟩ := intermediate_value_Icc
    (by norm_num : (249 : ℝ) / 1000 ≤ 254 / 1000) hcl.continuousOn ⟨hc_up_a.le, hc_up_b.le⟩
  have hl_lo_eq : l_lo = abcabLowerLam r := by
    rcases htri.2.2.2.2.2.2 l_lo (by linarith [hl_lo.1]) hzl_lo with h | h
    · exact h
    · linarith [hl_lo.2, hr.1, htri.2.2.1]
  have hl_up_eq : l_up = abcabUpperLam r := by
    rcases htri.2.2.2.2.2.2 l_up (by linarith [hl_up.1]) hzl_up with h | h
    · linarith [hl_up.1, hr.2, htri.2.1]
    · exact h
  have hx_gt : (22 : ℝ) / 10 < abcabPosX r := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hk_a; linarith [hx.2.2.1]
    · linarith [hx.2.2.2.2.2 (22 / 10) hlt]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, hx_gt⟩
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.1 fun h ↦ by rw [← h] at hzl_lo; linarith
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.2 fun h ↦ by rw [h] at hzl_lo; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.1 fun h ↦ by rw [← h] at hzl_up; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.2 fun h ↦ by rw [h] at hzl_up; linarith

private lemma r320_roots_bracket :
    abcabLowerLam (3 / 20) ∈ Set.Ioo ((13 : ℝ) / 1000) (14 / 1000) ∧
      abcabUpperLam (3 / 20) ∈ Set.Ioo ((208 : ℝ) / 1000) (209 / 1000) ∧
      abcabPosX (3 / 20) ∈ Set.Ioo ((59 : ℝ) / 10) 6 := by
  have hr : (3 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) cipraMaxR2 :=
    ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
  have htri := abcabCp32_roots_trichotomy hr
  have hx := abcabPosX_spec hr
  have hc_lo_a : 0 < abcabCp32 (3 / 20) (13 / 1000) := by rw [abcabCp32_apply]; norm_num
  have hc_lo_b : abcabCp32 (3 / 20) (14 / 1000) < 0 := by rw [abcabCp32_apply]; norm_num
  have hc_up_a : abcabCp32 (3 / 20) (208 / 1000) < 0 := by rw [abcabCp32_apply]; norm_num
  have hc_up_b : 0 < abcabCp32 (3 / 20) (209 / 1000) := by rw [abcabCp32_apply]; norm_num
  have hk_a : abcabFixedPtK (3 / 20) (59 / 10) < 0 := by rw [abcabFixedPtK_apply]; norm_num
  have hk_b : 0 < abcabFixedPtK (3 / 20) 6 := by rw [abcabFixedPtK_apply]; norm_num
  have hcl : Continuous (fun lam : ℝ ↦ abcabCp32 (3 / 20) lam) := by
    simp only [abcabCp32_apply]; fun_prop
  have hck : Continuous (fun x : ℝ ↦ abcabFixedPtK (3 / 20) x) := by
    simp only [abcabFixedPtK_apply]; fun_prop
  obtain ⟨l_lo, hl_lo, hzl_lo⟩ := intermediate_value_Icc'
    (by norm_num : (13 : ℝ) / 1000 ≤ 14 / 1000) hcl.continuousOn ⟨hc_lo_b.le, hc_lo_a.le⟩
  obtain ⟨l_up, hl_up, hzl_up⟩ := intermediate_value_Icc
    (by norm_num : (208 : ℝ) / 1000 ≤ 209 / 1000) hcl.continuousOn ⟨hc_up_a.le, hc_up_b.le⟩
  obtain ⟨x0, hx0, hzx0⟩ := intermediate_value_Icc (by norm_num : (59 : ℝ) / 10 ≤ 6)
    hck.continuousOn ⟨hk_a.le, hk_b.le⟩
  have hl_lo_eq : l_lo = abcabLowerLam (3 / 20) := by
    rcases htri.2.2.2.2.2.2 l_lo (by linarith [hl_lo.1]) hzl_lo with h | h
    · exact h
    · linarith [hl_lo.2, htri.2.2.1]
  have hl_up_eq : l_up = abcabUpperLam (3 / 20) := by
    rcases htri.2.2.2.2.2.2 l_up (by linarith [hl_up.1]) hzl_up with h | h
    · linarith [hl_up.1, htri.2.1]
    · exact h
  have hx0_eq : x0 = abcabPosX (3 / 20) := hx.2.2.2.1 x0 (by linarith [hx0.1]) hzx0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.1 fun h ↦ by rw [← h] at hzl_lo; linarith
  · rw [← hl_lo_eq]; exact lt_of_le_of_ne hl_lo.2 fun h ↦ by rw [h] at hzl_lo; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.1 fun h ↦ by rw [← h] at hzl_up; linarith
  · rw [← hl_up_eq]; exact lt_of_le_of_ne hl_up.2 fun h ↦ by rw [h] at hzl_up; linarith
  · rw [← hx0_eq]; exact lt_of_le_of_ne hx0.1 fun h ↦ by rw [← h] at hzx0; linarith
  · rw [← hx0_eq]; exact lt_of_le_of_ne hx0.2 fun h ↦ by rw [h] at hzx0; linarith

private lemma abcabQx_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabQx r (abcabPosX r) := by
  have hcont : ContinuousOn (fun s ↦ abcabQx s (abcabPosX s)) (Set.Ioo (0 : ℝ) cipraMaxR2) := by
    simp only [abcabQx_apply]
    have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Ioo 0 cipraMaxR2) := continuousOn_id
    have hx : ContinuousOn abcabPosX (Set.Ioo 0 cipraMaxR2) := continuousOn_abcabPosX
    have hc2 : ContinuousOn (fun s : ℝ ↦ s ^ 4 - 4 * s ^ 3 - 10 * s ^ 2 - 4 * s + 1)
        (Set.Ioo 0 cipraMaxR2) :=
      ((((hid.pow 4).sub (continuousOn_const.mul (hid.pow 3))).sub
        (continuousOn_const.mul (hid.pow 2))).sub (continuousOn_const.mul hid)).add
        continuousOn_const
    have hc1 : ContinuousOn (fun s : ℝ ↦ -4 * s ^ 4 + 4 * s ^ 3 - 12 * s ^ 2 - 4 * s)
        (Set.Ioo 0 cipraMaxR2) :=
      (((continuousOn_const.mul (hid.pow 4)).add (continuousOn_const.mul (hid.pow 3))).sub
        (continuousOn_const.mul (hid.pow 2))).sub (continuousOn_const.mul hid)
    have hc0 : ContinuousOn (fun s : ℝ ↦ -5 * s ^ 4 - 18 * s ^ 2 + 8 * s - 1)
        (Set.Ioo 0 cipraMaxR2) :=
      (((continuousOn_const.mul (hid.pow 4)).sub (continuousOn_const.mul (hid.pow 2))).add
        (continuousOn_const.mul hid)).sub continuousOn_const
    exact ((hc2.mul (hx.pow 2)).add (hc1.mul hx)).add hc0
  have hne : ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, s ^ 3 - 5 * s ^ 2 + 9 * s - 1 ≠ 0 →
      abcabQx s (abcabPosX s) ≠ 0 := by
    intro s hs hcub h0
    have hs01 : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans cipraMaxR2_lt_one⟩
    have hq2 : s ^ 2 - 6 * s + 1 ≠ 0 := ((quadTwo_pos_iff hs01).mpr hs.2).ne'
    have hres := abcabFixedPtK_qx_resultant (abcabPosX_spec hs).2.2.1 h0
    have hs1 : s + 1 ≠ 0 := by linarith [hs.1]
    simp only [mul_eq_zero, pow_eq_zero_iff', ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
      and_true, hs.1.ne', hs1, hq2, hcub, or_false] at hres
    norm_num at hres
  by_cases h1 : r ≤ 118 / 1000
  · have hr20 : (1 : ℝ) / 20 ∈ Set.Ioc (0 : ℝ) (118 / 1000) := ⟨by norm_num, by norm_num⟩
    have hsub1 : Set.Ioc (0 : ℝ) (118 / 1000) ⊆ Set.Ioo 0 cipraMaxR2 :=
      Set.Ioc_subset_Ioo_right (by linarith [cipraMaxR2_bounds.1])
    have hx20 := r20_roots_bracket.2.2
    have h20 : 0 < abcabQx (1 / 20) (abcabPosX (1 / 20)) := by
      have hxsq : ((1136 : ℝ) / 1000) ^ 2 ≤ abcabPosX (1 / 20) ^ 2 := by nlinarith [hx20.1]
      rw [abcabQx_apply]; linarith [hx20.1, hx20.2, hxsq]
    exact pos_on_connected_of_ne_zero (convex_Ioc 0 (118 / 1000)) (hcont.mono hsub1)
      (fun s hs ↦ hne s (hsub1 hs) (p3gap_ne_zero_of_le_118 hs.2)) hr20 h20 r ⟨hr.1, h1⟩
  · push Not at h1
    by_cases h2 : r ≤ 119 / 1000
    · obtain ⟨_, _, hx⟩ := r118_119_roots_bracket ⟨h1.le, h2⟩
      set d := abcabPosX r - 22 / 10
      have hd : 0 < d := sub_pos.mpr hx
      have hlo : (118 : ℝ) / 1000 ≤ r := h1.le
      have hrk : ∀ k : ℕ, (118 / 1000 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (119 / 1000 : ℝ) ^ k := fun k ↦
        ⟨pow_le_pow_left₀ (by norm_num) hlo k, pow_le_pow_left₀ (by linarith) h2 k⟩
      have hr2 := hrk 2; have hr3 := hrk 3; have hr4 := hrk 4
      have hc2 : 0 < r ^ 4 - 4 * r ^ 3 - 10 * r ^ 2 - 4 * r + 1 := by
        linarith [hr4.1, hr3.2, hr2.2]
      have hc1 : 0 < (2 / 5) * r ^ 4 - (68 / 5) * r ^ 3 - 56 * r ^ 2 - (108 / 5) * r + 22 / 5 := by
        linarith [hr4.1, hr3.2, hr2.2]
      have hc0 : 0 < (-224 / 25) * r ^ 4 - (264 / 25) * r ^ 3 - (464 / 5) * r ^ 2 -
          (504 / 25) * r + 96 / 25 := by linarith [hr4.2, hr3.2, hr2.2]
      have hdecomp : abcabQx r (abcabPosX r) =
          (r ^ 4 - 4 * r ^ 3 - 10 * r ^ 2 - 4 * r + 1) * d ^ 2 +
          ((2 / 5) * r ^ 4 - (68 / 5) * r ^ 3 - 56 * r ^ 2 - (108 / 5) * r + 22 / 5) * d +
          ((-224 / 25) * r ^ 4 - (264 / 25) * r ^ 3 - (464 / 5) * r ^ 2 -
            (504 / 25) * r + 96 / 25) := by dsimp [d]; rw [abcabQx_apply]; ring
      rw [hdecomp]; positivity
    · push Not at h2
      have hr320 : (3 : ℝ) / 20 ∈ Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 :=
        ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
      have hsub2 : Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 ⊆ Set.Ioo 0 cipraMaxR2 :=
        Set.Ico_subset_Ioo_left (by norm_num)
      have hx320 := r320_roots_bracket.2.2
      have h320 : 0 < abcabQx (3 / 20) (abcabPosX (3 / 20)) := by
        have hxsq : ((59 : ℝ) / 10) ^ 2 ≤ abcabPosX (3 / 20) ^ 2 := by nlinarith [hx320.1]
        rw [abcabQx_apply]; linarith [hx320.1, hx320.2, hxsq]
      exact pos_on_connected_of_ne_zero (convex_Ico (119 / 1000) cipraMaxR2) (hcont.mono hsub2)
        (fun s hs ↦ hne s (hsub2 hs) (p3gap_ne_zero_of_ge_119 hs.1)) hr320 h320 r ⟨h2.le, hr.2⟩

/-- On `(0, cipraMaxR2)`, `abcabPosX r` solves the fixed-point quadratic `c x^2 + (d - a) x - b = 0`
for both positive eigenvalue branches `abcabLowerLam r` and `abcabUpperLam r`. -/
theorem abcabPosX_solves_fix {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    (abcabC r (abcabLowerLam r) * abcabPosX r ^ 2 +
      (abcabD r (abcabLowerLam r) - abcabA r (abcabLowerLam r)) * abcabPosX r -
      abcabB r (abcabLowerLam r) = 0) ∧
    (abcabC r (abcabUpperLam r) * abcabPosX r ^ 2 +
      (abcabD r (abcabUpperLam r) - abcabA r (abcabUpperLam r)) * abcabPosX r -
      abcabB r (abcabUpperLam r) = 0) := by
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hq2 : 0 < r ^ 2 - 6 * r + 1 := (quadTwo_pos_iff hr01).mpr hr.2
  have hqx := abcabQx_pos_of_mem_Ioo hr
  have hx := (abcabPosX_spec hr).1
  have hk := (abcabPosX_spec hr).2.2.1
  have htri := abcabCp32_roots_trichotomy hr
  have hb2 : -8 * ((r - 1) ^ 2 * abcabPosX r + (r ^ 2 - 6 * r + 1)) < 0 := by
    have hnn : 0 ≤ (r - 1) ^ 2 * abcabPosX r := mul_nonneg (sq_nonneg _) hx.le
    linarith
  have hsolve : ∀ lam : ℝ, 0 < lam → abcabCp32 r lam = 0 →
      abcabC r lam * abcabPosX r ^ 2 + (abcabD r lam - abcabA r lam) * abcabPosX r -
        abcabB r lam = 0 := by
    intro lam hlam hcp
    have hid := abcabCp32_fixedPt_qx_id r lam (abcabPosX r)
    dsimp only at hid
    rw [hcp, hk, mul_zero, mul_zero, zero_sub] at hid
    have hfac : (r + 1) * (-(32 * lam * (-8 * ((r - 1) ^ 2 * abcabPosX r +
        (r ^ 2 - 6 * r + 1))) - 64 * abcabQx r (abcabPosX r))) *
        (abcabC r lam * abcabPosX r ^ 2 + (abcabD r lam - abcabA r lam) * abcabPosX r -
          abcabB r lam) = 0 := by linear_combination hid
    have hcoeff : 32 * lam * (-8 * ((r - 1) ^ 2 * abcabPosX r + (r ^ 2 - 6 * r + 1))) -
        64 * abcabQx r (abcabPosX r) < 0 := by
      have hm : lam * (-8 * ((r - 1) ^ 2 * abcabPosX r + (r ^ 2 - 6 * r + 1))) < 0 :=
        mul_neg_of_pos_of_neg hlam hb2
      linarith
    have hpre : (r + 1) * (-(32 * lam * (-8 * ((r - 1) ^ 2 * abcabPosX r +
        (r ^ 2 - 6 * r + 1))) - 64 * abcabQx r (abcabPosX r))) ≠ 0 :=
      mul_ne_zero (by linarith [hr.1]) (neg_ne_zero.mpr hcoeff.ne)
    exact (mul_eq_zero.mp hfac).resolve_left hpre
  exact ⟨hsolve _ htri.1 htri.2.2.2.2.1,
    hsolve _ ((half_pos hr.1).trans htri.2.2.1) htri.2.2.2.2.2.1⟩

/-- Numerator `2 ((r - 1)^2 λ + 4 r^3) x + abcabVNum r lam` of `p2[2]`. -/
noncomputable def abcabP2_2Num (r lam x : ℝ) : ℝ :=
  2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam

theorem abcabP2_2Num_def : abcabP2_2Num = fun r lam x : ℝ ↦
    2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by rfl

@[simp, grind =] theorem abcabP2_2Num_apply (r lam x : ℝ) : abcabP2_2Num r lam x =
    2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by rfl

private lemma abcabP2_2Num_resultant {r lam x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2)
    (hlam : 0 < lam) (hcp : abcabCp32 r lam = 0)
    (hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0)
    (hp22 : abcabP2_2Num r lam x = 0) :
    r ^ 3 - 5 * r ^ 2 + 9 * r - 1 = 0 := by
  have hrpos : 0 < r := hr.1
  have hrp1_pos : 0 < r + 1 := by linarith [hr.1]
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hq2 : r ^ 2 - 6 * r + 1 ≠ 0 := ((quadTwo_pos_iff hr01).mpr hr.2).ne'
  have hp' : (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) * x + abcabVNum r lam = 0 := by
    rw [abcabP2_2Num_apply] at hp22; exact hp22
  have helim := sylvester21_eq_zero (b₂ := abcabC r lam) (b₁ := abcabD r lam - abcabA r lam)
    (b₀ := -abcabB r lam) (c₁ := 2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) (c₀ := abcabVNum r lam)
    (by linear_combination hfix) hp'
  let f4 := 128 * lam ^ 4 + lam ^ 3 * (-24 * r ^ 4 + 160 * r ^ 3 + 16 * r ^ 2 + 96 * r + 8) +
    lam ^ 2 * (r ^ 8 - 14 * r ^ 7 + 46 * r ^ 6 - 22 * r ^ 5 + 96 * r ^ 4 + 150 * r ^ 3 -
      14 * r ^ 2 + 14 * r - 1) +
    lam * (2 * r ^ 9 - 20 * r ^ 8 + 22 * r ^ 7 + 104 * r ^ 6 - 82 * r ^ 5 + 108 * r ^ 4 -
      6 * r ^ 3) + 128 * r ^ 7
  have hfac : abcabC r lam * abcabVNum r lam ^ 2 -
      (abcabD r lam - abcabA r lam) * (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) * abcabVNum r lam +
      (-abcabB r lam) * (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3)) ^ 2 =
      -4 * r ^ 2 * (4 * lam + r * (r - 1) ^ 2) * f4 := by
    simp only [f4, abcabA_apply, abcabB_apply, abcabC_apply, abcabD_apply, abcabVNum_apply]; ring
  rw [hfac] at helim
  have hpre1 : -4 * r ^ 2 * (4 * lam + r * (r - 1) ^ 2) ≠ 0 := by
    have : 0 < 4 * r ^ 2 * (4 * lam + r * (r - 1) ^ 2) := by positivity
    linarith
  have hf4 : f4 = 0 := (mul_eq_zero.mp helim).resolve_left (by
    intro h0; exact hpre1 (by linear_combination h0))
  let rem := (-4 * r ^ 5 + 4 * r ^ 4 + 48 * r ^ 3 - 112 * r ^ 2 + 84 * r - 20) * lam ^ 2 +
    (r ^ 8 - 15 * r ^ 7 + 47 * r ^ 6 - 65 * r ^ 5 + 183 * r ^ 4 - 137 * r ^ 3 + 57 * r ^ 2 -
      7 * r) * lam + (-8 * r ^ 8 + 72 * r ^ 7 - 120 * r ^ 6 + 56 * r ^ 5)
  have hrem_id : 1024 * f4 -
      (4096 * lam - 256 * r ^ 4 + 2048 * r ^ 3 + 2560 * r ^ 2 - 2048 * r + 1792) *
        abcabCp32 r lam = -1024 * (r + 1) * rem := by
    simp only [f4, rem, abcabCp32_apply]; ring
  have hrem0 : rem = 0 := by
    have h0 : -1024 * (r + 1) * rem = 0 := by rw [← hrem_id, hf4, hcp]; ring
    exact (mul_eq_zero.mp h0).resolve_left (by linarith [hr.1])
  have hcp' : 32 * lam ^ 3 + (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12) * lam ^ 2 +
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) * lam + 32 * r ^ 5 = 0 := by
    rw [abcabCp32_apply] at hcp; exact hcp
  have hres := sylvester32_eq_zero hcp' hrem0
  have hres_fac : sylvester32Poly 32 (-4 * r ^ 4 + 24 * r ^ 3 - 16 * r ^ 2 + 40 * r - 12)
      (-12 * r ^ 5 + 40 * r ^ 4 - 16 * r ^ 3 + 24 * r ^ 2 - 4 * r) (32 * r ^ 5)
      (-4 * r ^ 5 + 4 * r ^ 4 + 48 * r ^ 3 - 112 * r ^ 2 + 84 * r - 20)
      (r ^ 8 - 15 * r ^ 7 + 47 * r ^ 6 - 65 * r ^ 5 + 183 * r ^ 4 - 137 * r ^ 3 + 57 * r ^ 2 -
        7 * r)
      (-8 * r ^ 8 + 72 * r ^ 7 - 120 * r ^ 6 + 56 * r ^ 5) =
      -1024 * r ^ 9 * (r + 1) ^ 6 * (r ^ 2 - 6 * r + 1) ^ 2 * (r ^ 3 - 5 * r ^ 2 + 9 * r - 1) *
        (r ^ 4 - 10 * r ^ 3 + 30 * r ^ 2 - 18 * r + 5) ^ 2 := by
    rw [sylvester32Poly_def]; ring
  rw [hres_fac] at hres
  have hq4 : r ^ 4 - 10 * r ^ 3 + 30 * r ^ 2 - 18 * r + 5 ≠ 0 := by
    have hid : r ^ 4 - 10 * r ^ 3 + 30 * r ^ 2 - 18 * r + 5 =
        (r ^ 2 - 5 * r + 2) ^ 2 + (r + 1) ^ 2 := by ring
    rw [hid]; positivity
  have hrp1 : r + 1 ≠ 0 := by linarith [hr.1]
  have hpre2 : -1024 * r ^ 9 * (r + 1) ^ 6 * (r ^ 2 - 6 * r + 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 9 hr.1.ne'))
      (pow_ne_zero 6 hrp1)) (pow_ne_zero 2 hq2)
  have hprod := (mul_eq_zero.mp hres).resolve_right (pow_ne_zero 2 hq4)
  exact (mul_eq_zero.mp hprod).resolve_left hpre2

private lemma p22_r20_pos {lam x : ℝ} (hx : x ∈ Set.Ioo ((1136 : ℝ) / 1000) (1137 / 1000))
    (hlam : lam ∈ Set.Ioo ((69 : ℝ) / 10 ^ 6) (71 / 10 ^ 6) ∨
      lam ∈ Set.Ioo ((3271 : ℝ) / 10000) (3273 / 10000)) :
    0 < abcabP2_2Num (1 / 20) lam x := by
  rcases hlam with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hsq : lam ^ 2 ≤ ((71 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
    have hlx : ((1 / 20 - 1 : ℝ) ^ 2 * (69 / 10 ^ 6) + 4 * (1 / 20) ^ 3) * (1136 / 1000) ≤
        ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x := by nlinarith [hx.1]
    rw [abcabP2_2Num_apply, abcabVNum_apply]; linarith
  · have hsq : lam ^ 2 ≤ ((3273 : ℝ) / 10000) ^ 2 := by nlinarith
    have hlx : ((1 / 20 - 1 : ℝ) ^ 2 * (3271 / 10000) + 4 * (1 / 20) ^ 3) * (1136 / 1000) ≤
        ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x := by nlinarith [hx.1]
    rw [abcabP2_2Num_apply, abcabVNum_apply]; linarith

private lemma p22_r320_pos {lam x : ℝ} (hx : x ∈ Set.Ioo ((59 : ℝ) / 10) 6)
    (hlam : lam ∈ Set.Ioo ((13 : ℝ) / 1000) (14 / 1000) ∨
      lam ∈ Set.Ioo ((208 : ℝ) / 1000) (209 / 1000)) :
    0 < abcabP2_2Num (3 / 20) lam x := by
  rcases hlam with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hsq : lam ^ 2 ≤ ((14 : ℝ) / 1000) ^ 2 := by nlinarith
    have hlx : ((3 / 20 - 1 : ℝ) ^ 2 * (13 / 1000) + 4 * (3 / 20) ^ 3) * (59 / 10) ≤
        ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x := by nlinarith [hx.1]
    rw [abcabP2_2Num_apply, abcabVNum_apply]; linarith
  · have hsq : lam ^ 2 ≤ ((209 : ℝ) / 1000) ^ 2 := by nlinarith
    have hlx : ((3 / 20 - 1 : ℝ) ^ 2 * (208 / 1000) + 4 * (3 / 20) ^ 3) * (59 / 10) ≤
        ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x := by nlinarith [hx.1]
    rw [abcabP2_2Num_apply, abcabVNum_apply]; linarith

private lemma p22_118_119_pos {r lam x : ℝ} (hr : r ∈ Set.Icc ((118 : ℝ) / 1000) (119 / 1000))
    (hx : (22 : ℝ) / 10 < x)
    (hlam : lam ∈ Set.Ioo ((38 : ℝ) / 10000) (43 / 10000) ∨
      lam ∈ Set.Ioo ((249 : ℝ) / 1000) (254 / 1000)) :
    0 < abcabP2_2Num r lam x := by
  have hrk : ∀ k : ℕ, (118 / 1000 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (119 / 1000 : ℝ) ^ k := fun k ↦
    ⟨pow_le_pow_left₀ (by norm_num) hr.1 k, pow_le_pow_left₀ (by linarith [hr.1]) hr.2 k⟩
  have hr2 := hrk 2; have hr3 := hrk 3; have hr4 := hrk 4; have hr5 := hrk 5
  have hrm1 : (r - 1) ^ 2 ∈ Set.Icc ((881 / 1000 : ℝ) ^ 2) ((882 / 1000 : ℝ) ^ 2) :=
    ⟨by nlinarith [hr.2], by nlinarith [hr.1]⟩
  have hlin_v : (118 / 1000 : ℝ) ^ 4 - 6 * (119 / 1000) ^ 3 + 2 * (118 / 1000) ^ 2 -
      6 * (119 / 1000) + 1 ≤ r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1 := by
    linarith [hr4.1, hr3.2, hr2.1, hr.2]
  have hc0_v : 2 * (118 / 1000 : ℝ) ^ 5 - 4 * (119 / 1000) ^ 4 + 2 * (118 / 1000) ^ 3 ≤
      2 * r ^ 5 - 4 * r ^ 4 + 2 * r ^ 3 := by linarith [hr5.1, hr4.2, hr3.1]
  have hv_eq : abcabVNum r lam = -8 * lam ^ 2 +
      (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam + (2 * r ^ 5 - 4 * r ^ 4 + 2 * r ^ 3) := by
    rw [abcabVNum_apply]; ring
  rw [abcabP2_2Num_apply, hv_eq]
  rcases hlam with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hq11_lo : (881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3 ≤
        (r - 1) ^ 2 * lam + 4 * r ^ 3 := by nlinarith [hrm1.1, hr3.1]
    have hlx : 2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x := by nlinarith [hx, hq11_lo]
    have hlam_sq : lam ^ 2 ≤ (43 / 10000 : ℝ) ^ 2 := by nlinarith
    have hlv : ((118 / 1000 : ℝ) ^ 4 - 6 * (119 / 1000) ^ 3 + 2 * (118 / 1000) ^ 2 -
        6 * (119 / 1000) + 1) * (38 / 10000) ≤
        (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam := by nlinarith [hlin_v]
    linarith [hlx, hlam_sq, hlv, hc0_v]
  · have hq11_lo : (881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3 ≤
        (r - 1) ^ 2 * lam + 4 * r ^ 3 := by nlinarith [hrm1.1, hr3.1]
    have hlx : 2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x := by nlinarith [hx, hq11_lo]
    have hlam_sq : lam ^ 2 ≤ (254 / 1000 : ℝ) ^ 2 := by nlinarith
    have hlv : ((118 / 1000 : ℝ) ^ 4 - 6 * (119 / 1000) ^ 3 + 2 * (118 / 1000) ^ 2 -
        6 * (119 / 1000) + 1) * (249 / 1000) ≤
        (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam := by nlinarith [hlin_v]
    linarith [hlx, hlam_sq, hlv, hc0_v]

private lemma continuousOn_abcabVNum {lam : ℝ → ℝ}
    (hl : ContinuousOn lam (Set.Ioo (0 : ℝ) cipraMaxR2)) :
    ContinuousOn (fun s ↦ abcabVNum s (lam s)) (Set.Ioo (0 : ℝ) cipraMaxR2) := by
  simp only [abcabVNum_apply]
  have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Ioo 0 cipraMaxR2) := continuousOn_id
  exact (((((((((continuousOn_const.mul (hid.pow 5)).add
    ((hid.pow 4).mul hl)).sub (continuousOn_const.mul (hid.pow 4))).sub
    ((continuousOn_const.mul (hid.pow 3)).mul hl)).add
    (continuousOn_const.mul (hid.pow 3))).add
    ((continuousOn_const.mul (hid.pow 2)).mul hl)).sub
    ((continuousOn_const.mul hid).mul hl)).sub
    (continuousOn_const.mul (hl.pow 2))).add hl)

/-- On `(0, cipraMaxR2)`, `abcabP2_2Num r lam (abcabPosX r) > 0` on both positive branches. -/
theorem abcabP2_2Num_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabP2_2Num r (abcabLowerLam r) (abcabPosX r) ∧
      0 < abcabP2_2Num r (abcabUpperLam r) (abcabPosX r) := by
  have hcont : ∀ (lam : ℝ → ℝ), ContinuousOn lam (Set.Ioo (0 : ℝ) cipraMaxR2) →
      ContinuousOn (fun s ↦ abcabP2_2Num s (lam s) (abcabPosX s))
        (Set.Ioo (0 : ℝ) cipraMaxR2) := by
    intro lam hl
    simp only [abcabP2_2Num_apply]
    have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Ioo 0 cipraMaxR2) := continuousOn_id
    have hx : ContinuousOn abcabPosX (Set.Ioo 0 cipraMaxR2) := continuousOn_abcabPosX
    have hq11 : ContinuousOn (fun s : ℝ ↦ (s - 1) ^ 2 * lam s + 4 * s ^ 3)
        (Set.Ioo 0 cipraMaxR2) :=
      (((hid.sub continuousOn_const).pow 2).mul hl).add (continuousOn_const.mul (hid.pow 3))
    exact ((continuousOn_const.mul hq11).mul hx).add (continuousOn_abcabVNum hl)
  have hne : ∀ (lam : ℝ → ℝ), (∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < lam s ∧
        abcabCp32 s (lam s) = 0 ∧
        abcabC s (lam s) * abcabPosX s ^ 2 +
          (abcabD s (lam s) - abcabA s (lam s)) * abcabPosX s - abcabB s (lam s) = 0) →
      ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, s ^ 3 - 5 * s ^ 2 + 9 * s - 1 ≠ 0 →
      abcabP2_2Num s (lam s) (abcabPosX s) ≠ 0 := by
    intro lam hspec s hs hcub h0
    obtain ⟨hlp, hcp, hfix⟩ := hspec s hs
    exact hcub (abcabP2_2Num_resultant hs hlp hcp hfix h0)
  have hlo_spec : ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < abcabLowerLam s ∧
      abcabCp32 s (abcabLowerLam s) = 0 ∧
      abcabC s (abcabLowerLam s) * abcabPosX s ^ 2 +
        (abcabD s (abcabLowerLam s) - abcabA s (abcabLowerLam s)) * abcabPosX s -
        abcabB s (abcabLowerLam s) = 0 := fun s hs ↦
    ⟨(abcabCp32_roots_trichotomy hs).1, (abcabCp32_roots_trichotomy hs).2.2.2.2.1,
      (abcabPosX_solves_fix hs).1⟩
  have hup_spec : ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < abcabUpperLam s ∧
      abcabCp32 s (abcabUpperLam s) = 0 ∧
      abcabC s (abcabUpperLam s) * abcabPosX s ^ 2 +
        (abcabD s (abcabUpperLam s) - abcabA s (abcabUpperLam s)) * abcabPosX s -
        abcabB s (abcabUpperLam s) = 0 := fun s hs ↦
    ⟨(half_pos hs.1).trans (abcabCp32_roots_trichotomy hs).2.2.1,
      (abcabCp32_roots_trichotomy hs).2.2.2.2.2.1, (abcabPosX_solves_fix hs).2⟩
  by_cases h1 : r ≤ 118 / 1000
  · obtain ⟨hlo20, hup20, hx20⟩ := r20_roots_bracket
    have hr20 : (1 : ℝ) / 20 ∈ Set.Ioc (0 : ℝ) (118 / 1000) := ⟨by norm_num, by norm_num⟩
    have hsub : Set.Ioc (0 : ℝ) (118 / 1000) ⊆ Set.Ioo 0 cipraMaxR2 :=
      Set.Ioc_subset_Ioo_right (by linarith [cipraMaxR2_bounds.1])
    refine ⟨pos_on_connected_of_ne_zero (convex_Ioc 0 (118 / 1000))
        ((hcont _ continuousOn_abcabLowerLam).mono hsub)
        (fun s hs ↦ hne _ hlo_spec s (hsub hs) (p3gap_ne_zero_of_le_118 hs.2))
        hr20 (p22_r20_pos hx20 (Or.inl hlo20)) r ⟨hr.1, h1⟩,
      pos_on_connected_of_ne_zero (convex_Ioc 0 (118 / 1000))
        ((hcont _ continuousOn_abcabUpperLam).mono hsub)
        (fun s hs ↦ hne _ hup_spec s (hsub hs) (p3gap_ne_zero_of_le_118 hs.2))
        hr20 (p22_r20_pos hx20 (Or.inr hup20)) r ⟨hr.1, h1⟩⟩
  · push Not at h1
    by_cases h2 : r ≤ 119 / 1000
    · obtain ⟨hlo, hup, hx⟩ := r118_119_roots_bracket ⟨h1.le, h2⟩
      exact ⟨p22_118_119_pos ⟨h1.le, h2⟩ hx (Or.inl hlo),
        p22_118_119_pos ⟨h1.le, h2⟩ hx (Or.inr hup)⟩
    · push Not at h2
      obtain ⟨hlo320, hup320, hx320⟩ := r320_roots_bracket
      have hr320 : (3 : ℝ) / 20 ∈ Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 :=
        ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
      have hsub : Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 ⊆ Set.Ioo 0 cipraMaxR2 :=
        Set.Ico_subset_Ioo_left (by norm_num)
      refine ⟨pos_on_connected_of_ne_zero (convex_Ico (119 / 1000) cipraMaxR2)
          ((hcont _ continuousOn_abcabLowerLam).mono hsub)
          (fun s hs ↦ hne _ hlo_spec s (hsub hs) (p3gap_ne_zero_of_ge_119 hs.1))
          hr320 (p22_r320_pos hx320 (Or.inl hlo320)) r ⟨h2.le, hr.2⟩,
        pos_on_connected_of_ne_zero (convex_Ico (119 / 1000) cipraMaxR2)
          ((hcont _ continuousOn_abcabUpperLam).mono hsub)
          (fun s hs ↦ hne _ hup_spec s (hsub hs) (p3gap_ne_zero_of_ge_119 hs.1))
          hr320 (p22_r320_pos hx320 (Or.inr hup320)) r ⟨h2.le, hr.2⟩⟩

private lemma gapNum_r20_pos {lam x : ℝ} (hx : x ∈ Set.Ioo ((1136 : ℝ) / 1000) (1137 / 1000))
    (hlam : lam ∈ Set.Ioo ((69 : ℝ) / 10 ^ 6) (71 / 10 ^ 6) ∨
      lam ∈ Set.Ioo ((3271 : ℝ) / 10000) (3273 / 10000)) :
    0 < abcabGapNum (1 / 20) lam x := by
  have hp22 := p22_r20_pos hx hlam
  rcases hlam with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hq22_lo : -16 * ((71 : ℝ) / 10 ^ 6) ^ 2 +
        ((1 / 20 : ℝ) ^ 4 - 12 * (1 / 20) ^ 3 + 6 * (1 / 20) ^ 2 - 12 * (1 / 20) + 1) *
          (69 / 10 ^ 6) - 16 * (1 / 20) ^ 4 ≤ abcabQ2_2Num (1 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((71 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
      rw [abcabQ2_2Num_apply]; linarith
    have hp22_lo : (155 : ℝ) / 100000 ≤
        2 * ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x + abcabVNum (1 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((71 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith
      have hlx : ((1 / 20 - 1 : ℝ) ^ 2 * (69 / 10 ^ 6) + 4 * (1 / 20) ^ 3) * (1136 / 1000) ≤
          ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x := by nlinarith [hx.1]
      rw [abcabVNum_apply]; linarith
    have hu_hi : (1 / 20 : ℝ) * (1 / 20 - 1) ^ 2 + 4 * lam ≤
        (1 / 20) * (1 / 20 - 1) ^ 2 + 4 * (71 / 10 ^ 6) := by linarith
    have hu_pos : 0 < (1 / 20 : ℝ) * (1 / 20 - 1) ^ 2 + 4 * lam := by linarith
    rw [abcabGapNum_apply]; nlinarith
  · have hq22_lo : -16 * ((3273 : ℝ) / 10000) ^ 2 +
        ((1 / 20 : ℝ) ^ 4 - 12 * (1 / 20) ^ 3 + 6 * (1 / 20) ^ 2 - 12 * (1 / 20) + 1) *
          (3271 / 10000) - 16 * (1 / 20) ^ 4 ≤ abcabQ2_2Num (1 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((3273 : ℝ) / 10000) ^ 2 := by nlinarith
      rw [abcabQ2_2Num_apply]; linarith
    have hp22_lo : (45 : ℝ) / 1000 ≤
        2 * ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x + abcabVNum (1 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((3273 : ℝ) / 10000) ^ 2 := by nlinarith
      have hlx : ((1 / 20 - 1 : ℝ) ^ 2 * (3271 / 10000) + 4 * (1 / 20) ^ 3) * (1136 / 1000) ≤
          ((1 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (1 / 20) ^ 3) * x := by nlinarith [hx.1]
      rw [abcabVNum_apply]; linarith
    have hu_hi : (1 / 20 : ℝ) * (1 / 20 - 1) ^ 2 + 4 * lam ≤
        (1 / 20) * (1 / 20 - 1) ^ 2 + 4 * (3273 / 10000) := by linarith
    have hu_pos : 0 < (1 / 20 : ℝ) * (1 / 20 - 1) ^ 2 + 4 * lam := by linarith
    rw [abcabGapNum_apply]; nlinarith

private lemma gapNum_r320_pos {lam x : ℝ} (hx : x ∈ Set.Ioo ((59 : ℝ) / 10) 6)
    (hlam : lam ∈ Set.Ioo ((13 : ℝ) / 1000) (14 / 1000) ∨
      lam ∈ Set.Ioo ((208 : ℝ) / 1000) (209 / 1000)) :
    0 < abcabGapNum (3 / 20) lam x := by
  rcases hlam with ⟨hl, hh⟩ | ⟨hl, hh⟩
  · have hq22_lo : -16 * ((14 : ℝ) / 1000) ^ 2 +
        ((3 / 20 : ℝ) ^ 4 - 12 * (3 / 20) ^ 3 + 6 * (3 / 20) ^ 2 - 12 * (3 / 20) + 1) *
          (14 / 1000) - 16 * (3 / 20) ^ 4 ≤ abcabQ2_2Num (3 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((14 : ℝ) / 1000) ^ 2 := by nlinarith
      rw [abcabQ2_2Num_apply]; linarith
    have hp22_lo : (27 : ℝ) / 100 ≤
        2 * ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x + abcabVNum (3 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((14 : ℝ) / 1000) ^ 2 := by nlinarith
      have hlx : ((3 / 20 - 1 : ℝ) ^ 2 * (13 / 1000) + 4 * (3 / 20) ^ 3) * (59 / 10) ≤
          ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x := by nlinarith [hx.1]
      rw [abcabVNum_apply]; linarith
    have hu_hi : (3 / 20 : ℝ) * (3 / 20 - 1) ^ 2 + 4 * lam ≤
        (3 / 20) * (3 / 20 - 1) ^ 2 + 4 * (14 / 1000) := by linarith
    have hu_pos : 0 < (3 / 20 : ℝ) * (3 / 20 - 1) ^ 2 + 4 * lam := by linarith
    rw [abcabGapNum_apply]; nlinarith
  · have hq22_lo : -16 * ((209 : ℝ) / 1000) ^ 2 +
        ((3 / 20 : ℝ) ^ 4 - 12 * (3 / 20) ^ 3 + 6 * (3 / 20) ^ 2 - 12 * (3 / 20) + 1) *
          (209 / 1000) - 16 * (3 / 20) ^ 4 ≤ abcabQ2_2Num (3 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((209 : ℝ) / 1000) ^ 2 := by nlinarith
      rw [abcabQ2_2Num_apply]; linarith
    have hp22_lo : (16 : ℝ) / 10 ≤
        2 * ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x + abcabVNum (3 / 20) lam := by
      have hsq : lam ^ 2 ≤ ((209 : ℝ) / 1000) ^ 2 := by nlinarith
      have hlx : ((3 / 20 - 1 : ℝ) ^ 2 * (208 / 1000) + 4 * (3 / 20) ^ 3) * (59 / 10) ≤
          ((3 / 20 - 1 : ℝ) ^ 2 * lam + 4 * (3 / 20) ^ 3) * x := by nlinarith [hx.1]
      rw [abcabVNum_apply]; linarith
    have hu_hi : (3 / 20 : ℝ) * (3 / 20 - 1) ^ 2 + 4 * lam ≤
        (3 / 20) * (3 / 20 - 1) ^ 2 + 4 * (209 / 1000) := by linarith
    have hu_pos : 0 < (3 / 20 : ℝ) * (3 / 20 - 1) ^ 2 + 4 * lam := by linarith
    rw [abcabGapNum_apply]; nlinarith

private lemma gapNum_118_119_pos {r lam x : ℝ} (hr : r ∈ Set.Icc ((118 : ℝ) / 1000) (119 / 1000))
    (hx : (22 : ℝ) / 10 < x)
    (hlam : lam ∈ Set.Ioo ((38 : ℝ) / 10000) (43 / 10000) ∨
      lam ∈ Set.Ioo ((249 : ℝ) / 1000) (254 / 1000)) : 0 < abcabGapNum r lam x := by
  have hrk : ∀ k : ℕ, (118 / 1000 : ℝ) ^ k ≤ r ^ k ∧ r ^ k ≤ (119 / 1000 : ℝ) ^ k := fun k ↦
    ⟨pow_le_pow_left₀ (by norm_num) hr.1 k, pow_le_pow_left₀ (by linarith only [hr.1]) hr.2 k⟩
  have hr2 := hrk 2; have hr3 := hrk 3; have hr4 := hrk 4; have hr5 := hrk 5
  have hq_lo : (119 / 1000 : ℝ) ^ 2 - 6 * (119 / 1000) + 1 ≤ r ^ 2 - 6 * r + 1 := by
    have hid : (r ^ 2 - 6 * r + 1) - ((119 / 1000 : ℝ) ^ 2 - 6 * (119 / 1000) + 1) =
        (119 / 1000 - r) * (6 - r - 119 / 1000) := by ring
    have hdiff := mul_nonneg (sub_nonneg.mpr hr.2)
      (by linarith only [hr.2] : 0 ≤ 6 - r - 119 / 1000)
    linarith only [hid, hdiff]
  have hrp1 : (1118 / 1000 : ℝ) ^ 2 ≤ (r + 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hr.1]) 2
  have hrm1_lo : (881 / 1000 : ℝ) ^ 2 ≤ (r - 1) ^ 2 := by
    rw [show (r - 1) ^ 2 = (1 - r) ^ 2 by ring]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [hr.2]) 2
  have hrm1_hi : (r - 1) ^ 2 ≤ (882 / 1000 : ℝ) ^ 2 := by
    rw [show (r - 1) ^ 2 = (1 - r) ^ 2 by ring]
    exact pow_le_pow_left₀ (by linarith only [hr.2]) (by linarith only [hr.1]) 2
  have hlin_q22_lo : (118 / 1000 : ℝ) ^ 4 - 12 * (119 / 1000) ^ 3 + 6 * (118 / 1000) ^ 2 -
      12 * (119 / 1000) + 1 ≤ r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1 := by
    linarith only [hr4.1, hr3.2, hr2.1, hr.2]
  have hlin_v : (118 / 1000 : ℝ) ^ 4 - 6 * (119 / 1000) ^ 3 + 2 * (118 / 1000) ^ 2 -
      6 * (119 / 1000) + 1 ≤ r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1 := by
    linarith only [hr4.1, hr3.2, hr2.1, hr.2]
  have hc0_v : 2 * (118 / 1000 : ℝ) ^ 5 - 4 * (119 / 1000) ^ 4 + 2 * (118 / 1000) ^ 3 ≤
      2 * r ^ 5 - 4 * r ^ 4 + 2 * r ^ 3 := by
    linarith only [hr5.1, hr4.2, hr3.1]
  have hc1_a : (1118 / 1000 : ℝ) ^ 2 * ((119 / 1000 : ℝ) ^ 2 - 6 * (119 / 1000) + 1) ≤
      (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) :=
    mul_le_mul hrp1 hq_lo (by norm_num) (by positivity)
  have hv_eq : abcabVNum r lam = -8 * lam ^ 2 +
      (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam +
      (2 * r ^ 5 - 4 * r ^ 4 + 2 * r ^ 3) := by
    rw [abcabVNum_apply]; ring
  set Lq22 : ℝ :=
    (118 / 1000 : ℝ) ^ 4 - 12 * (119 / 1000) ^ 3 + 6 * (118 / 1000) ^ 2 - 12 * (119 / 1000) + 1
  set Lv : ℝ :=
    (118 / 1000 : ℝ) ^ 4 - 6 * (119 / 1000) ^ 3 + 2 * (118 / 1000) ^ 2 - 6 * (119 / 1000) + 1
  set C0v : ℝ := 2 * (118 / 1000 : ℝ) ^ 5 - 4 * (119 / 1000) ^ 4 + 2 * (118 / 1000) ^ 3
  set C1a : ℝ := (1118 / 1000 : ℝ) ^ 2 * ((119 / 1000 : ℝ) ^ 2 - 6 * (119 / 1000) + 1)
  have hLq22_neg : Lq22 ≤ 0 := by norm_num [Lq22]
  have hLv_nn : 0 ≤ Lv := by norm_num [Lv]
  have hC1a_nn : 0 ≤ C1a := by norm_num [C1a]
  rcases hlam with ⟨hl_lo, hl_hi⟩ | ⟨hl_lo, hl_hi⟩
  · have hL_lam : Lq22 * (43 / 10000) ≤ (r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1) * lam :=
      (mul_le_mul_of_nonpos_left hl_hi.le hLq22_neg).trans
        (mul_le_mul_of_nonneg_right hlin_q22_lo (by linarith only [hl_lo]))
    have hlam_sq : lam ^ 2 ≤ (43 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hl_lo]) hl_hi.le 2
    have hq22_lo : -16 * (43 / 10000 : ℝ) ^ 2 + Lq22 * (43 / 10000) - 16 * (119 / 1000) ^ 4 ≤
        abcabQ2_2Num r lam := by
      rw [abcabQ2_2Num_apply]; linarith only [hL_lam, hlam_sq, hr4.2]
    have hq11_lo : (881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3 ≤
        (r - 1) ^ 2 * lam + 4 * r ^ 3 := by
      have hm := mul_le_mul hrm1_lo hl_lo.le (by norm_num) (by positivity)
      linarith only [hm, hr3.1]
    have hlx : 2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x :=
      mul_le_mul (by linarith only [hq11_lo]) hx.le (by norm_num) (by positivity)
    have hlv : Lv * (38 / 10000) ≤ (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam :=
      mul_le_mul hlin_v hl_lo.le (by norm_num) (hLv_nn.trans hlin_v)
    have hp22_lo : 2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
        8 * (43 / 10000) ^ 2 + Lv * (38 / 10000) + C0v ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by
      calc 2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
            8 * (43 / 10000) ^ 2 + Lv * (38 / 10000) + C0v
          = 2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) +
            (-8 * (43 / 10000) ^ 2 + Lv * (38 / 10000) + C0v) := by ring
        _ ≤ 2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by
          rw [hv_eq]
          exact add_le_add hlx (add_le_add (add_le_add
            (mul_le_mul_of_nonpos_left hlam_sq (by norm_num)) hlv) hc0_v)
    have hc1_b : C1a * (38 / 10000) ≤ (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam :=
      mul_le_mul hc1_a hl_lo.le (by norm_num) (hC1a_nn.trans hc1_a)
    have hterm1 : (C1a * (38 / 10000)) *
        (2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
          8 * (43 / 10000) ^ 2 + Lv * (38 / 10000) + C0v) ≤
        (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam *
          (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam) :=
      mul_le_mul hc1_b hp22_lo (by norm_num [Lv, C0v]) (by positivity)
    have hu_hi : r * (r - 1) ^ 2 + 4 * lam ≤
        (119 / 1000) * (882 / 1000) ^ 2 + 4 * (43 / 10000) := by
      have hm := mul_le_mul hr.2 hrm1_hi (by positivity) (by norm_num)
      linarith only [hm, hl_hi]
    have hu2_nn : 0 ≤ 2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
        (add_nonneg (mul_nonneg (by linarith only [hr.1]) (sq_nonneg (r - 1)))
          (by linarith only [hl_lo]))
    have hu2_hi : 2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) ≤
        2 * (119 / 1000) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (43 / 10000)) :=
      mul_le_mul (by linarith only [hr2.2]) hu_hi
        (by linarith only [hr.1, hrm1_lo, hl_lo,
          mul_nonneg (by linarith only [hr.1] : 0 ≤ r) (sq_nonneg (r - 1))]) (by norm_num)
    have hq22_lneg :
        -16 * (43 / 10000 : ℝ) ^ 2 + Lq22 * (43 / 10000) - 16 * (119 / 1000) ^ 4 ≤ 0 := by
      norm_num [Lq22]
    have hterm2 : 2 * (119 / 1000 : ℝ) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (43 / 10000)) *
        (-16 * (43 / 10000 : ℝ) ^ 2 + Lq22 * (43 / 10000) - 16 * (119 / 1000) ^ 4) ≤
        2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) * abcabQ2_2Num r lam :=
      (mul_le_mul_of_nonpos_right hu2_hi hq22_lneg).trans
        (mul_le_mul_of_nonneg_left hq22_lo hu2_nn)
    have hnum : 0 < (C1a * (38 / 10000)) *
        (2 * ((881 / 1000 : ℝ) ^ 2 * (38 / 10000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
          8 * (43 / 10000) ^ 2 + Lv * (38 / 10000) + C0v) +
        2 * (119 / 1000 : ℝ) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (43 / 10000)) *
          (-16 * (43 / 10000 : ℝ) ^ 2 + Lq22 * (43 / 10000) - 16 * (119 / 1000) ^ 4) := by
      norm_num [C1a, Lv, C0v, Lq22]
    rw [abcabGapNum_apply]; linarith only [hterm1, hterm2, hnum]
  · have hL_lam : Lq22 * (254 / 1000) ≤ (r ^ 4 - 12 * r ^ 3 + 6 * r ^ 2 - 12 * r + 1) * lam :=
      (mul_le_mul_of_nonpos_left hl_hi.le hLq22_neg).trans
        (mul_le_mul_of_nonneg_right hlin_q22_lo (by linarith only [hl_lo]))
    have hlam_sq : lam ^ 2 ≤ (254 / 1000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith only [hl_lo]) hl_hi.le 2
    have hq22_lo : -16 * (254 / 1000 : ℝ) ^ 2 + Lq22 * (254 / 1000) - 16 * (119 / 1000) ^ 4 ≤
        abcabQ2_2Num r lam := by
      rw [abcabQ2_2Num_apply]; linarith only [hL_lam, hlam_sq, hr4.2]
    have hq11_lo : (881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3 ≤
        (r - 1) ^ 2 * lam + 4 * r ^ 3 := by
      have hm := mul_le_mul hrm1_lo hl_lo.le (by norm_num) (by positivity)
      linarith only [hm, hr3.1]
    have hlx : 2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x :=
      mul_le_mul (by linarith only [hq11_lo]) hx.le (by norm_num) (by positivity)
    have hlv : Lv * (249 / 1000) ≤ (r ^ 4 - 6 * r ^ 3 + 2 * r ^ 2 - 6 * r + 1) * lam :=
      mul_le_mul hlin_v hl_lo.le (by norm_num) (hLv_nn.trans hlin_v)
    have hp22_lo : 2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
        8 * (254 / 1000) ^ 2 + Lv * (249 / 1000) + C0v ≤
        2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by
      calc 2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
            8 * (254 / 1000) ^ 2 + Lv * (249 / 1000) + C0v
          = 2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) +
            (-8 * (254 / 1000) ^ 2 + Lv * (249 / 1000) + C0v) := by ring
        _ ≤ 2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam := by
          rw [hv_eq]
          exact add_le_add hlx (add_le_add (add_le_add
            (mul_le_mul_of_nonpos_left hlam_sq (by norm_num)) hlv) hc0_v)
    have hc1_b : C1a * (249 / 1000) ≤ (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam :=
      mul_le_mul hc1_a hl_lo.le (by norm_num) (hC1a_nn.trans hc1_a)
    have hterm1 : (C1a * (249 / 1000)) *
        (2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
          8 * (254 / 1000) ^ 2 + Lv * (249 / 1000) + C0v) ≤
        (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) * lam *
          (2 * ((r - 1) ^ 2 * lam + 4 * r ^ 3) * x + abcabVNum r lam) :=
      mul_le_mul hc1_b hp22_lo (by norm_num [Lv, C0v]) (by positivity)
    have hu_hi : r * (r - 1) ^ 2 + 4 * lam ≤
        (119 / 1000) * (882 / 1000) ^ 2 + 4 * (254 / 1000) := by
      have hm := mul_le_mul hr.2 hrm1_hi (by positivity) (by norm_num)
      linarith only [hm, hl_hi]
    have hu2_nn : 0 ≤ 2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg r))
        (add_nonneg (mul_nonneg (by linarith only [hr.1]) (sq_nonneg (r - 1)))
          (by linarith only [hl_lo]))
    have hu2_hi : 2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) ≤
        2 * (119 / 1000) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (254 / 1000)) :=
      mul_le_mul (by linarith only [hr2.2]) hu_hi
        (by linarith only [hr.1, hrm1_lo, hl_lo,
          mul_nonneg (by linarith only [hr.1] : 0 ≤ r) (sq_nonneg (r - 1))]) (by norm_num)
    have hq22_lneg :
        -16 * (254 / 1000 : ℝ) ^ 2 + Lq22 * (254 / 1000) - 16 * (119 / 1000) ^ 4 ≤ 0 := by
      norm_num [Lq22]
    have hterm2 : 2 * (119 / 1000 : ℝ) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (254 / 1000)) *
        (-16 * (254 / 1000 : ℝ) ^ 2 + Lq22 * (254 / 1000) - 16 * (119 / 1000) ^ 4) ≤
        2 * r ^ 2 * (r * (r - 1) ^ 2 + 4 * lam) * abcabQ2_2Num r lam :=
      (mul_le_mul_of_nonpos_right hu2_hi hq22_lneg).trans
        (mul_le_mul_of_nonneg_left hq22_lo hu2_nn)
    have hnum : 0 < (C1a * (249 / 1000)) *
        (2 * ((881 / 1000 : ℝ) ^ 2 * (249 / 1000) + 4 * (118 / 1000) ^ 3) * (22 / 10) -
          8 * (254 / 1000) ^ 2 + Lv * (249 / 1000) + C0v) +
        2 * (119 / 1000 : ℝ) ^ 2 * ((119 / 1000) * (882 / 1000) ^ 2 + 4 * (254 / 1000)) *
          (-16 * (254 / 1000 : ℝ) ^ 2 + Lq22 * (254 / 1000) - 16 * (119 / 1000) ^ 4) := by
      norm_num [C1a, Lv, C0v, Lq22]
    rw [abcabGapNum_apply]; linarith only [hterm1, hterm2, hnum]

/-- On `(0, cipraMaxR2)`, `abcabGapNum r lam (abcabPosX r) > 0` for both `abcabLowerLam`
and `abcabUpperLam`. -/
theorem abcabGapNum_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2) :
    0 < abcabGapNum r (abcabLowerLam r) (abcabPosX r) ∧
      0 < abcabGapNum r (abcabUpperLam r) (abcabPosX r) := by
  have hcont : ∀ (lam : ℝ → ℝ), ContinuousOn lam (Set.Ioo (0 : ℝ) cipraMaxR2) →
      ContinuousOn (fun s ↦ abcabGapNum s (lam s) (abcabPosX s))
        (Set.Ioo (0 : ℝ) cipraMaxR2) := by
    intro lam hl
    simp only [abcabGapNum_apply, abcabQ2_2Num_apply]
    have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Ioo 0 cipraMaxR2) := continuousOn_id
    have hx : ContinuousOn abcabPosX (Set.Ioo 0 cipraMaxR2) := continuousOn_abcabPosX
    have hq22 : ContinuousOn (fun s : ℝ ↦ -16 * lam s ^ 2 +
        (s ^ 4 - 12 * s ^ 3 + 6 * s ^ 2 - 12 * s + 1) * lam s - 16 * s ^ 4)
        (Set.Ioo 0 cipraMaxR2) :=
      ((continuousOn_const.mul (hl.pow 2)).add
        ((((((hid.pow 4).sub (continuousOn_const.mul (hid.pow 3))).add
          (continuousOn_const.mul (hid.pow 2))).sub (continuousOn_const.mul hid)).add
          continuousOn_const).mul hl)).sub (continuousOn_const.mul (hid.pow 4))
    have ht1 : ContinuousOn (fun s : ℝ ↦ 2 * s ^ 2 * (s * (s - 1) ^ 2 + 4 * lam s))
        (Set.Ioo 0 cipraMaxR2) :=
      (continuousOn_const.mul (hid.pow 2)).mul
        ((hid.mul ((hid.sub continuousOn_const).pow 2)).add (continuousOn_const.mul hl))
    have hc2 : ContinuousOn (fun s : ℝ ↦ (s + 1) ^ 2 * (s ^ 2 - 6 * s + 1) * lam s)
        (Set.Ioo 0 cipraMaxR2) :=
      (((hid.add continuousOn_const).pow 2).mul
        (((hid.pow 2).sub (continuousOn_const.mul hid)).add continuousOn_const)).mul hl
    have hp22 : ContinuousOn (fun s : ℝ ↦
        2 * ((s - 1) ^ 2 * lam s + 4 * s ^ 3) * abcabPosX s + abcabVNum s (lam s))
        (Set.Ioo 0 cipraMaxR2) :=
      ((continuousOn_const.mul ((((hid.sub continuousOn_const).pow 2).mul hl).add
        (continuousOn_const.mul (hid.pow 3)))).mul hx).add (continuousOn_abcabVNum hl)
    exact (ht1.mul hq22).add (hc2.mul hp22)
  have hne : ∀ (lam : ℝ → ℝ), (∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < lam s ∧
        abcabCp32 s (lam s) = 0 ∧
        abcabC s (lam s) * abcabPosX s ^ 2 +
          (abcabD s (lam s) - abcabA s (lam s)) * abcabPosX s - abcabB s (lam s) = 0) →
      ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, s ^ 3 - 5 * s ^ 2 + 9 * s - 1 ≠ 0 →
      abcabGapNum s (lam s) (abcabPosX s) ≠ 0 := by
    intro lam hspec s hs hcub h0
    obtain ⟨hlp, hcp, hfix⟩ := hspec s hs
    exact hcub (abcabGap_resultant hs hlp hcp hfix h0).2
  have hlo_spec : ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < abcabLowerLam s ∧
      abcabCp32 s (abcabLowerLam s) = 0 ∧
      abcabC s (abcabLowerLam s) * abcabPosX s ^ 2 +
        (abcabD s (abcabLowerLam s) - abcabA s (abcabLowerLam s)) * abcabPosX s -
        abcabB s (abcabLowerLam s) = 0 := fun s hs ↦
    ⟨(abcabCp32_roots_trichotomy hs).1, (abcabCp32_roots_trichotomy hs).2.2.2.2.1,
      (abcabPosX_solves_fix hs).1⟩
  have hup_spec : ∀ s ∈ Set.Ioo (0 : ℝ) cipraMaxR2, 0 < abcabUpperLam s ∧
      abcabCp32 s (abcabUpperLam s) = 0 ∧
      abcabC s (abcabUpperLam s) * abcabPosX s ^ 2 +
        (abcabD s (abcabUpperLam s) - abcabA s (abcabUpperLam s)) * abcabPosX s -
        abcabB s (abcabUpperLam s) = 0 := fun s hs ↦
    ⟨(half_pos hs.1).trans (abcabCp32_roots_trichotomy hs).2.2.1,
      (abcabCp32_roots_trichotomy hs).2.2.2.2.2.1, (abcabPosX_solves_fix hs).2⟩
  by_cases h1 : r ≤ 118 / 1000
  · obtain ⟨hlo20, hup20, hx20⟩ := r20_roots_bracket
    have hr20 : (1 : ℝ) / 20 ∈ Set.Ioc (0 : ℝ) (118 / 1000) := ⟨by norm_num, by norm_num⟩
    have hsub : Set.Ioc (0 : ℝ) (118 / 1000) ⊆ Set.Ioo 0 cipraMaxR2 :=
      Set.Ioc_subset_Ioo_right (by linarith [cipraMaxR2_bounds.1])
    refine ⟨pos_on_connected_of_ne_zero (convex_Ioc 0 (118 / 1000))
        ((hcont _ continuousOn_abcabLowerLam).mono hsub)
        (fun s hs ↦ hne _ hlo_spec s (hsub hs) (p3gap_ne_zero_of_le_118 hs.2))
        hr20 (gapNum_r20_pos hx20 (Or.inl hlo20)) r ⟨hr.1, h1⟩,
      pos_on_connected_of_ne_zero (convex_Ioc 0 (118 / 1000))
        ((hcont _ continuousOn_abcabUpperLam).mono hsub)
        (fun s hs ↦ hne _ hup_spec s (hsub hs) (p3gap_ne_zero_of_le_118 hs.2))
        hr20 (gapNum_r20_pos hx20 (Or.inr hup20)) r ⟨hr.1, h1⟩⟩
  · push Not at h1
    by_cases h2 : r ≤ 119 / 1000
    · obtain ⟨hlo, hup, hx⟩ := r118_119_roots_bracket ⟨h1.le, h2⟩
      exact ⟨gapNum_118_119_pos ⟨h1.le, h2⟩ hx (Or.inl hlo),
        gapNum_118_119_pos ⟨h1.le, h2⟩ hx (Or.inr hup)⟩
    · push Not at h2
      obtain ⟨hlo320, hup320, hx320⟩ := r320_roots_bracket
      have hr320 : (3 : ℝ) / 20 ∈ Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 :=
        ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
      have hsub : Set.Ico ((119 : ℝ) / 1000) cipraMaxR2 ⊆ Set.Ioo 0 cipraMaxR2 :=
        Set.Ico_subset_Ioo_left (by norm_num)
      refine ⟨pos_on_connected_of_ne_zero (convex_Ico (119 / 1000) cipraMaxR2)
          ((hcont _ continuousOn_abcabLowerLam).mono hsub)
          (fun s hs ↦ hne _ hlo_spec s (hsub hs) (p3gap_ne_zero_of_ge_119 hs.1))
          hr320 (gapNum_r320_pos hx320 (Or.inl hlo320)) r ⟨h2.le, hr.2⟩,
        pos_on_connected_of_ne_zero (convex_Ico (119 / 1000) cipraMaxR2)
          ((hcont _ continuousOn_abcabUpperLam).mono hsub)
          (fun s hs ↦ hne _ hup_spec s (hsub hs) (p3gap_ne_zero_of_ge_119 hs.1))
          hr320 (gapNum_r320_pos hx320 (Or.inr hup320)) r ⟨h2.le, hr.2⟩⟩

end AbcabSignAndResultantAnalysis

section AbcabGlobalInfeasibility

/-- The five-step collision block `a, b, c, a, b`. -/
def abcabBlock : Fin 5 → CollisionType
  | 0 => .a
  | 1 => .b
  | 2 => .c
  | 3 => .a
  | 4 => .b

@[simp, grind =] theorem abcabBlock_zero : abcabBlock 0 = .a := by rfl
@[simp, grind =] theorem abcabBlock_one : abcabBlock 1 = .b := by rfl
@[simp, grind =] theorem abcabBlock_two : abcabBlock 2 = .c := by rfl
@[simp, grind =] theorem abcabBlock_three : abcabBlock 3 = .a := by rfl
@[simp, grind =] theorem abcabBlock_four : abcabBlock 4 = .b := by rfl

/-- Infinite periodic `abcab` collision pattern. -/
def abcabSeq (k : ℕ) : CollisionType := abcabBlock ⟨k % 5, Nat.mod_lt k (by decide)⟩

theorem abcabSeq_def (k : ℕ) :
    abcabSeq k = abcabBlock ⟨k % 5, Nat.mod_lt k (by decide)⟩ := by rfl

theorem abcabSeq_periodic : IsEventuallyPeriodicPattern abcabSeq 5 0 := by
  rw [isEventuallyPeriodicPattern_def]
  exact ⟨by decide, fun i _ ↦ by simp [abcabSeq_def, Nat.add_mod_right]⟩

private lemma abcabStepP0_eq (x : ℝ) : abcabStepP0 x = !₂[1, 0, x] := by
  ext i; fin_cases i <;> simp

private lemma abcabStepQ0_eq (u v : ℝ) : abcabStepQ0 u v = !₂[-1, u, v] := by
  ext i; fin_cases i <;> simp

/-- Normalized self-similar 5-step `abcab` binary collision data with parameter `r`, velocity
scaling `lam > 0`, position scaling `μ > 0`, initial velocity `!₂[-1, u, v]`, and initial
position `!₂[1, 0, x]`. -/
def IsAbcabSelfSimilarData (r lam μ u v x : ℝ) : Prop :=
  0 < lam ∧ 0 < μ ∧ HasNoTripleContact !₂[1, 0, x] ∧
    ∃ p q : Fin 6 → EuclideanSpace ℝ (Fin 3), ∃ dt : Fin 5 → ℝ,
      p 0 = !₂[1, 0, x] ∧ q 0 = !₂[-1, u, v] ∧
      (∀ i : Fin 5, IsBinaryCollisionStep r (abcabBlock i)
        (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i)) ∧
      q 5 = lam • q 0 ∧ p 5 = μ • p 0

theorem isAbcabSelfSimilarData_def (r lam μ u v x : ℝ) :
    IsAbcabSelfSimilarData r lam μ u v x ↔
      0 < lam ∧ 0 < μ ∧ HasNoTripleContact !₂[1, 0, x] ∧
        ∃ p q : Fin 6 → EuclideanSpace ℝ (Fin 3), ∃ dt : Fin 5 → ℝ,
          p 0 = !₂[1, 0, x] ∧ q 0 = !₂[-1, u, v] ∧
          (∀ i : Fin 5, IsBinaryCollisionStep r (abcabBlock i)
            (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i)) ∧
          q 5 = lam • q 0 ∧ p 5 = μ • p 0 := by
  exact Iff.rfl

/-- Unnormalized self-similar 5-step `abcab` binary collision data starting from a non-triple
`.b`-contact configuration `(p₀, q₀)` with `q₀ 0 < 0` reduces by scaling invariance to
`IsAbcabSelfSimilarData`. -/
theorem isAbcabSelfSimilarData_of_unnormalized {r lam μ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < μ)
    {p q : Fin 6 → EuclideanSpace ℝ (Fin 3)} {dt : Fin 5 → ℝ}
    (hp0_in : InFirstOctant (p 0)) (hp0_b : p 0 1 = 0)
    (hp0_nt : HasNoTripleContact (p 0)) (hq0_neg : q 0 0 < 0)
    (hstep : ∀ i : Fin 5, IsBinaryCollisionStep r (abcabBlock i)
      (p i.castSucc) (q i.castSucc) (p i.succ) (q i.succ) (dt i))
    (hq5 : q 5 = lam • q 0) (hp5 : p 5 = μ • p 0) :
    IsAbcabSelfSimilarData r lam μ
      (q 0 1 / (-q 0 0)) (q 0 2 / (-q 0 0)) (p 0 2 / p 0 0) := by
  have hp0_nt' := (hasNoTripleContact_iff (p 0)).mp hp0_nt
  have hp0_in' := (inFirstOctant_iff (p 0)).mp hp0_in
  have hp0_ne : p 0 0 ≠ 0 := fun h0 ↦ hp0_nt'.1 ⟨h0, hp0_b⟩
  have hp0_pos : 0 < p 0 0 := lt_of_le_of_ne hp0_in'.1 hp0_ne.symm
  have hnq : 0 < -q 0 0 := neg_pos.mpr hq0_neg
  set α : ℝ := (p 0 0)⁻¹
  set β : ℝ := (-q 0 0)⁻¹
  have hα : 0 < α := inv_pos.mpr hp0_pos
  have hβ : 0 < β := inv_pos.mpr hnq
  have hp0_eq : α • p 0 = !₂[1, 0, p 0 2 / p 0 0] := by
    ext i; fin_cases i
    · simp [α, inv_mul_cancel₀ hp0_pos.ne']
    · simp [hp0_b]
    · simp [α, div_eq_inv_mul]
  have hq0_eq : β • q 0 = !₂[-1, q 0 1 / (-q 0 0), q 0 2 / (-q 0 0)] := by
    ext i; fin_cases i
    · have : β * q 0 0 = -1 := by
        calc β * q 0 0 = -((-q 0 0)⁻¹ * (-q 0 0)) := by dsimp [β]; ring
          _ = -1 := by rw [inv_mul_cancel₀ hnq.ne']
      simpa using this
    · simp [β, div_eq_inv_mul]
    · simp [β, div_eq_inv_mul]
  have hnt' : HasNoTripleContact !₂[1, 0, p 0 2 / p 0 0] := by
    refine (hasNoTripleContact_iff _).mpr ⟨by intro ⟨h0, _⟩; norm_num at h0, fun ⟨_, h2⟩ ↦ ?_⟩
    simp at h2; exact hp0_nt'.2 ⟨hp0_b, h2.resolve_right hp0_pos.ne'⟩
  refine ⟨hlam, hmu, hnt', fun k ↦ α • p k, fun k ↦ β • q k, fun i ↦ (α / β) * dt i,
    hp0_eq, hq0_eq, fun i ↦ (hstep i).smul hα hβ (abcabBlock i), ?_, ?_⟩
  · dsimp only; rw [hq5, smul_comm]
  · dsimp only; rw [hp5, smul_comm]

/-- Mechanism of `abcab` infeasibility on `(0, cipraMaxR2)`
(`asymmetric_patterns_eleni.tex:321-326`):
for either positive eigenvalue branch `lam ∈ {abcabLowerLam r, abcabUpperLam r}` and candidate
fixed point `x = abcabPosX r`, after the first `.a` and `.b` collisions, `p₂` and `q₂` approach
both `.a` and `.c`, collision `.a` strictly precedes `.c` (`-p₂ 0 / q₂ 0 < -p₂ 2 / q₂ 2`),
forcing `abcabStepP3 r u v x 0 < 0` and an actual binary collision of type `.a` from `(p₂, q₂)`. -/
theorem abcab_selfSimilar_collision_a_before_c {r lam : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2)
    (hbr : lam = abcabLowerLam r ∨ lam = abcabUpperLam r) :
    let u := abcabU r lam; let v := abcabV r lam; let x := abcabPosX r
    let p₂ := abcabStepP2 r u v x; let q₂ := abcabStepQ2 r u v
    0 < p₂ 0 ∧ p₂ 1 = 0 ∧ 0 < p₂ 2 ∧ q₂ 0 < 0 ∧ 0 < q₂ 1 ∧ q₂ 2 < 0 ∧
      -p₂ 0 / q₂ 0 < -p₂ 2 / q₂ 2 ∧ abcabStepP3 r u v x 0 < 0 ∧
      ∃ p₃' q₃', IsBinaryCollisionStep r .a p₂ q₂ p₃' q₃' (-p₂ 0 / q₂ 0) := by
  dsimp only
  have htri := abcabCp32_roots_trichotomy hr
  have hx := abcabPosX_spec hr
  have hq22 := abcabQ2_2Num_neg_of_mem_Ioo hr
  have hp22 := abcabP2_2Num_pos_of_mem_Ioo hr
  have hgap := abcabGapNum_pos_of_mem_Ioo hr
  have hrpos : 0 < r := hr.1
  have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans cipraMaxR2_lt_one⟩
  have hq2_pos : 0 < r ^ 2 - 6 * r + 1 := (quadTwo_pos_iff hr01).mpr hr.2
  have hlam : 0 < lam := hbr.elim (fun h ↦ h.symm ▸ htri.1)
    (fun h ↦ h.symm ▸ (half_pos hr.1).trans htri.2.2.1)
  have hq22n : abcabQ2_2Num r lam < 0 :=
    hbr.elim (fun h ↦ h.symm ▸ hq22.1) (fun h ↦ h.symm ▸ hq22.2)
  have hp22n : 0 < abcabP2_2Num r lam (abcabPosX r) :=
    hbr.elim (fun h ↦ h.symm ▸ hp22.1) (fun h ↦ h.symm ▸ hp22.2)
  have hgap_pos : 0 < abcabGapNum r lam (abcabPosX r) :=
    hbr.elim (fun h ↦ h.symm ▸ hgap.1) (fun h ↦ h.symm ▸ hgap.2)
  obtain ⟨hq11, hq20, hq22_eq, _, _, hp20, hp22_eq⟩ :=
    abcabStep_coords (x := abcabPosX r) hr.1 hlam
  have hq11_ne : abcabStepQ1 r (abcabU r lam) (abcabV r lam) 1 ≠ 0 := by
    rw [hq11]; exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  have hp21 : abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 1 = 0 := by
    simp only [abcabStepP2_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hq11_ne]; ring
  have hp20_pos : 0 < abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 := by
    rw [hp20]; positivity
  have hp22_pos : 0 < abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 2 := by
    rw [hp22_eq]; exact div_pos (by simpa [abcabP2_2Num_apply] using hp22n) (by positivity)
  have hq20_neg : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0 < 0 := by
    rw [hq20]; exact div_neg_of_neg_of_pos (by nlinarith [hq2_pos, hlam]) (by positivity)
  have hq21_pos : 0 < abcabStepQ2 r (abcabU r lam) (abcabV r lam) 1 := by
    have hmul : -r * (-((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2))) =
        r * ((r - 1) ^ 2 * lam + 4 * r ^ 3) / (2 * (r + 1) * (lam + r ^ 2)) := by ring
    rw [abcabStepQ2_def, collisionOp_b_one, hq11, hmul]; positivity
  have hq22_neg : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 < 0 := by
    rw [hq22_eq]; exact div_neg_of_neg_of_pos hq22n (by positivity)
  have hp30_eq := abcabStepP3_0_eq (x := abcabPosX r) hr.1 hlam hq22_neg.ne
  have hp30_neg : abcabStepP3 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 < 0 := by
    rw [hp30_eq]
    have hden_neg : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 * 4 * abcabP2Den r lam < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq22_neg (by norm_num))
        (abcabP2Den_pos hr.1 hlam)
    exact div_neg_of_pos_of_neg hgap_pos hden_neg
  have hta_lt_tc :
      -abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 /
        abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0 <
      -abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 2 /
        abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 := by
    have hp3_expand : abcabStepP3 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 =
        abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 +
          (-abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 2 /
            abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2) *
            abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0 := by
      simp only [abcabStepP3_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hp3_expand] at hp30_neg
    have hid : (-abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0) *
        (-abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 2 /
          abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 -
        (-abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 /
          abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0)) =
        -(abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 +
          (-abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 2 /
            abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2) *
            abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0) := by
      have hcancel : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0 *
          (abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 /
            abcabStepQ2 r (abcabU r lam) (abcabV r lam) 0) =
          abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r) 0 :=
        mul_div_cancel₀ _ hq20_neg.ne
      linear_combination -hcancel
    nlinarith [hq20_neg, hp30_neg, hid]
  refine ⟨hp20_pos, hp21, hp22_pos, hq20_neg, hq21_pos, hq22_neg, hta_lt_tc, hp30_neg, ?_⟩
  set p₂ := abcabStepP2 r (abcabU r lam) (abcabV r lam) (abcabPosX r)
  set q₂ := abcabStepQ2 r (abcabU r lam) (abcabV r lam)
  set dt := -p₂ 0 / q₂ 0
  have hdt_pos : 0 < dt := div_pos_of_neg_of_neg (neg_neg_of_pos hp20_pos) hq20_neg
  refine ⟨p₂ + dt • q₂, collisionOp r .a q₂, ?_⟩
  rw [isBinaryCollisionStep_iff, CollisionType.pairIndex_a]
  refine ⟨(inFirstOctant_iff _).mpr ⟨hp20_pos.le, hp21.symm.le, hp22_pos.le⟩,
    fun i hi ↦ ?_, hp20_pos, hq20_neg, rfl, rfl, fun j hj ↦ ?_, rfl⟩
  · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢
    · linarith
    · exact hq21_pos
    · linarith
  · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hj ⊢
    · exact absurd rfl hj
    · rw [hp21, zero_add]; exact mul_pos hdt_pos hq21_pos
    · have hid : p₂ 2 + dt * q₂ 2 = (-q₂ 2) * (-p₂ 2 / q₂ 2 - dt) := by
        dsimp [dt]; field_simp [hq22_neg.ne, hq20_neg.ne]; ring
      rw [hid]; exact mul_pos (neg_pos.mpr hq22_neg) (sub_pos.mpr hta_lt_tc)

/-- Global `abcab` infeasibility (`asymmetric_patterns_eleni.tex:321-326`): for every `r ∈ (0, 1)`,
no self-similar `abcab` initial data exist. -/
theorem not_isAbcabSelfSimilarData {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (lam μ u v x : ℝ) : ¬ IsAbcabSelfSimilarData r lam μ u v x := by
  rintro ⟨hlam, hmu, hnt, p, q, dt, hp0, hq0, hstep, hq5, hp5⟩
  have hx_nonneg : 0 ≤ x := by
    have h0 := ((inFirstOctant_iff _).mp
      ((isBinaryCollisionStep_iff _ _ _ _ _ _ _).mp (hstep 0)).1).2.2
    simpa [hp0] using h0
  have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg fun hx0 ↦
    ((hasNoTripleContact_iff _).mp hnt).2 ⟨by simp, by simp [hx0]⟩
  have h0_iff := (isBinaryCollisionStep_iff r .a (p 0) (q 0) (p 1) (q 1) (dt 0)).mp (hstep 0)
  have h1_iff := (isBinaryCollisionStep_iff r .b (p 1) (q 1) (p 2) (q 2) (dt 1)).mp (hstep 1)
  have h2_iff := (isBinaryCollisionStep_iff r .c (p 2) (q 2) (p 3) (q 3) (dt 2)).mp (hstep 2)
  have h3_iff := (isBinaryCollisionStep_iff r .a (p 3) (q 3) (p 4) (q 4) (dt 3)).mp (hstep 3)
  have h4_iff := (isBinaryCollisionStep_iff r .b (p 4) (q 4) (p 5) (q 5) (dt 4)).mp (hstep 4)
  have hq0_eq : q 0 = abcabStepQ0 u v := hq0.trans (abcabStepQ0_eq u v).symm
  have hp0_eq : p 0 = abcabStepP0 x := hp0.trans (abcabStepP0_eq x).symm
  have hq1_eq : q 1 = abcabStepQ1 r u v := by rw [h0_iff.2.2.2.2.2.2.2, hq0_eq, abcabStepQ1_def]
  have hp1_eq : p 1 = abcabStepP1 r u v x := by
    rw [h0_iff.2.2.2.2.2.1, h0_iff.2.2.2.2.1, hp0_eq, hq0_eq, abcabStepP1_def]
    simp only [CollisionType.pairIndex_a]
  have hq2_eq : q 2 = abcabStepQ2 r u v := by rw [h1_iff.2.2.2.2.2.2.2, hq1_eq, abcabStepQ2_def]
  have hp2_eq : p 2 = abcabStepP2 r u v x := by
    rw [h1_iff.2.2.2.2.2.1, h1_iff.2.2.2.2.1, hp1_eq, hq1_eq, abcabStepP2_def]
    simp only [CollisionType.pairIndex_b]
  have hq3_eq : q 3 = abcabStepQ3 r u v := by rw [h2_iff.2.2.2.2.2.2.2, hq2_eq, abcabStepQ3_def]
  have hp3_eq : p 3 = abcabStepP3 r u v x := by
    rw [h2_iff.2.2.2.2.2.1, h2_iff.2.2.2.2.1, hp2_eq, hq2_eq, abcabStepP3_def]
    simp only [CollisionType.pairIndex_c]
  have hq4_eq : q 4 = abcabStepQ4 r u v := by rw [h3_iff.2.2.2.2.2.2.2, hq3_eq, abcabStepQ4_def]
  have hp4_eq : p 4 = abcabStepP4 r u v x := by
    rw [h3_iff.2.2.2.2.2.1, h3_iff.2.2.2.2.1, hp3_eq, hq3_eq, abcabStepP4_def]
    simp only [CollisionType.pairIndex_a]
  have hq5_eq : q 5 = abcabStepQ5 r u v := by rw [h4_iff.2.2.2.2.2.2.2, hq4_eq, abcabStepQ5_def]
  have hp5_eq : p 5 = abcabStepP5 r u v x := by
    rw [h4_iff.2.2.2.2.2.1, h4_iff.2.2.2.2.1, hp4_eq, hq4_eq, abcabStepP5_def]
    simp only [CollisionType.pairIndex_b]
  have hop_eq : abcabStepQ5 r u v = abcabOp r !₂[-1, u, v] := by
    simp [abcabStepQ5_def, abcabStepQ4_def, abcabStepQ3_def, abcabStepQ2_def,
      abcabStepQ1_def, abcabStepQ0_eq, abcabOp_eq_comp]
  have heig : abcabOp r !₂[-1, u, v] = lam • !₂[-1, u, v] := by
    rw [← hop_eq, ← hq5_eq, hq5, hq0]
  have hne0 : (!₂[-1, u, v] : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) h0
    norm_num at this
  have hcp : abcabCp32 r lam = 0 :=
    (abcabCp32_eq_zero_iff_exists_eigenvec r lam).mpr ⟨!₂[-1, u, v], hne0, heig⟩
  obtain ⟨hu_eq, hv_eq⟩ := eq_abcabU_and_abcabV_of_eigenvec hr.1 hlam heig
  subst hu_eq; subst hv_eq
  have hq22_neg : abcabStepQ2 r (abcabU r lam) (abcabV r lam) 2 < 0 := by
    simpa [hq2_eq, CollisionType.pairIndex_c] using h2_iff.2.2.2.1
  have hq30_neg : abcabStepQ3 r (abcabU r lam) (abcabV r lam) 0 < 0 := by
    simpa [hq3_eq, CollisionType.pairIndex_a] using h3_iff.2.2.2.1
  have hhom := abcabStepP5_homog (x := x) hr.1 hlam hq22_neg.ne hq30_neg.ne
  dsimp only at hhom
  have hp50 : abcabStepP5 r (abcabU r lam) (abcabV r lam) x 0 = μ := by
    simpa [hp0] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) (hp5_eq.symm.trans hp5)
  have hp52 : abcabStepP5 r (abcabU r lam) (abcabV r lam) x 2 = μ * x := by
    simpa [hp0] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) (hp5_eq.symm.trans hp5)
  rw [hp50, hp52] at hhom
  have hfix : abcabC r lam * x ^ 2 + (abcabD r lam - abcabA r lam) * x - abcabB r lam = 0 := by
    apply mul_left_cancel₀ hmu.ne'
    rw [mul_zero]
    linear_combination hhom
  by_cases hr_lt : r < cipraMaxR2
  · have hr_ioo : r ∈ Set.Ioo (0 : ℝ) cipraMaxR2 := ⟨hr.1, hr_lt⟩
    have hlam_br := (abcabCp32_roots_trichotomy hr_ioo).2.2.2.2.2.2 lam hlam hcp
    have hq2_pos : 0 < r ^ 2 - 6 * r + 1 := (quadTwo_pos_iff hr).mpr hr_lt
    have hk_eq := abcabFixedPtK_eq_zero_of_mem_Ioo hr hcp hfix
    have hk0 : abcabFixedPtK r x = 0 := (mul_eq_zero.mp hk_eq).resolve_left hq2_pos.ne'
    have hx_eq : x = abcabPosX r := (abcabPosX_spec hr_ioo).2.2.2.1 x hx_pos.le hk0
    subst hx_eq
    have hp30_neg := (abcab_selfSimilar_collision_a_before_c hr_ioo hlam_br).2.2.2.2.2.2.2.1
    have hp30_pos : 0 < p 3 0 := by
      simpa [CollisionType.pairIndex_c] using
        h2_iff.2.2.2.2.2.2.1 0 (by rw [CollisionType.pairIndex_c]; decide)
    rw [hp3_eq] at hp30_pos
    linarith
  · push Not at hr_lt
    exact abcab_no_fixedPt_of_ge_cipraMaxR2 ⟨hr_lt, hr.2⟩ hlam.le hx_pos.le hcp hfix

/-- Concrete witness of `abcab` infeasibility at `r = 1 / 20 ∈ (0, cipraMaxR2)`: no self-similar
`abcab` initial data exist, and for both positive eigenvalue branches `abcabLowerLam (1 / 20)` and
`abcabUpperLam (1 / 20)`, collision `.a` strictly precedes `.c` after the first `.b` collision. -/
theorem abcab_infeasible_at_one_twentieth :
    (∀ lam μ u v x : ℝ, ¬ IsAbcabSelfSimilarData (1 / 20) lam μ u v x) ∧
    (let lam := abcabLowerLam (1 / 20);
     let u := abcabU (1 / 20) lam; let v := abcabV (1 / 20) lam; let x := abcabPosX (1 / 20);
     let p₂ := abcabStepP2 (1 / 20) u v x; let q₂ := abcabStepQ2 (1 / 20) u v;
     -p₂ 0 / q₂ 0 < -p₂ 2 / q₂ 2 ∧ abcabStepP3 (1 / 20) u v x 0 < 0 ∧
       ∃ p₃' q₃', IsBinaryCollisionStep (1 / 20) .a p₂ q₂ p₃' q₃' (-p₂ 0 / q₂ 0)) ∧
    (let lam := abcabUpperLam (1 / 20);
     let u := abcabU (1 / 20) lam; let v := abcabV (1 / 20) lam; let x := abcabPosX (1 / 20);
     let p₂ := abcabStepP2 (1 / 20) u v x; let q₂ := abcabStepQ2 (1 / 20) u v;
     -p₂ 0 / q₂ 0 < -p₂ 2 / q₂ 2 ∧ abcabStepP3 (1 / 20) u v x 0 < 0 ∧
       ∃ p₃' q₃', IsBinaryCollisionStep (1 / 20) .a p₂ q₂ p₃' q₃' (-p₂ 0 / q₂ 0)) := by
  have hr : (1 : ℝ) / 20 ∈ Set.Ioo (0 : ℝ) cipraMaxR2 :=
    ⟨by norm_num, by linarith [cipraMaxR2_bounds.1]⟩
  have hlo := abcab_selfSimilar_collision_a_before_c hr (Or.inl rfl)
  have hup := abcab_selfSimilar_collision_a_before_c hr (Or.inr rfl)
  exact ⟨not_isAbcabSelfSimilarData ⟨by norm_num, by norm_num⟩, hlo.2.2.2.2.2.2, hup.2.2.2.2.2.2⟩

end AbcabGlobalInfeasibility

end Papers.arxiv_2411_10324
