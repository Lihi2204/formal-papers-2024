module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v1),
   https://arxiv.org/abs/2403.19693v1, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19693.StatementA

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Minimax Approximant and Certified Enclosures for the Upper-Branch Family

This module formalizes the equioscillation equation, existence and uniqueness of the minimax
approximant over `q ∈ (0, ∞)` on `(0, π / 2)`, and certified decimal enclosures for `q₀`,
`supAbsError jordanPhiA (Ioo 0 (π / 2)) q₀`, and `coeffA q₀` for the upper-branch Jordan-type
family `φ_{A(q), q}` from Miloš Mićović and Branko Malešević, *"Jordan-Type Inequalities and
Stratification"* (`arXiv:2403.19693v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.statementA_part_v`: unique equioscillation exponent
  `q₀ ∈ (q1A, q2A)`, strict minimax optimality over `q ∈ (0, ∞)` on `(0, π / 2)`, and certified
  decimal enclosures `1.84823 < q₀ < 1.84824`,
  `0.0026604 < supAbsError jordanPhiA (Ioo 0 (π / 2)) q₀ < 0.0026605`, and
  `0.043803 < coeffA q₀ < 0.043804`.
* `Papers.arxiv_2403_19693.existsUnique_equioscillation_jordanPhiA`: existence and uniqueness
  of the equioscillation parameter `q₀ ∈ (q1A, q2A)`.
* `Papers.arxiv_2403_19693.existsUnique_minimax_jordanPhiA`: existence and uniqueness of the
  minimax approximant of `jordanPhiA` over `(0, ∞)` on `(0, π / 2)`.

## Source correspondence

* `arXiv.TeX`:
  - Statement 1(v) (`\label{Statement_A}`, lines 486–522; proof
    `\label{system_A_1}`, lines 780–791): `statementA_part_v`,
    `existsUnique_equioscillation_jordanPhiA`, `existsUnique_minimax_jordanPhiA`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2403_19693

/-! ### Local Analytical Helpers -/

private lemma one_sub_two_div_pi_pos : 0 < 1 - 2 / Real.pi := by
  rw [sub_pos, div_lt_one Real.pi_pos]
  linarith [Real.pi_gt_three]

private lemma sincNumer₁_eq (x : ℝ) : sincNumer₁ x = x * Real.cos x - Real.sin x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact mul_right_cancel₀ (pow_ne_zero 2 hx) ((div_eq_div_iff (pow_ne_zero 2 hx)
      (pow_ne_zero 2 hx)).mp ((deriv_sinc_of_ne_zero hx).symm.trans
      (Real.hasDerivAt_sinc_of_ne_zero hx).deriv))

private lemma exists_zero_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hanti : StrictAntiOn f (Icc a b))
    (ha : 0 < f a) (hb : f b < 0) :
    ∃ c ∈ Ioo a b, f c = 0 ∧ (∀ x ∈ Ico a c, 0 < f x) ∧ (∀ x ∈ Ioc c b, f x < 0) ∧
      (∀ x ∈ Icc a b, f x = 0 → x = c) := by
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc' hab.le hcont ⟨hb.le, ha.le⟩
  have hca : a < c := lt_of_le_of_ne hc.1 (by rintro rfl; linarith)
  have hcb : c < b := lt_of_le_of_ne hc.2 (by rintro rfl; linarith)
  refine ⟨c, ⟨hca, hcb⟩, hfc, fun x hx ↦ hfc ▸ hanti ⟨hx.1, hx.2.le.trans hcb.le⟩ hc hx.2,
    fun x hx ↦ hfc ▸ hanti hc ⟨hca.le.trans hx.1.le, hx.2⟩ hx.1, fun x hx hfx ↦ ?_⟩
  rcases lt_trichotomy x c with hlt | rfl | hgt
  · exact ((hfc ▸ hanti hx hc hlt).ne' hfx).elim
  · rfl
  · exact ((hfc ▸ hanti hc hx hgt).ne hfx).elim

private lemma Ioo_pi_div_two_nonempty : (Ioo (0 : ℝ) (Real.pi / 2)).Nonempty :=
  ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos]⟩

/-! ### Positive and Negative Supremum Envelopes -/

private noncomputable def supPosA (q : ℝ) : ℝ := sSup (jordanPhiA q '' Ioo 0 (Real.pi / 2))

private noncomputable def supNegA (q : ℝ) : ℝ :=
  sSup ((fun x ↦ -jordanPhiA q x) '' Ioo 0 (Real.pi / 2))

private lemma bddAbove_jordanPhiA {q : ℝ} (hq : 0 < q) :
    BddAbove (jordanPhiA q '' Ioo 0 (Real.pi / 2)) ∧
      BddAbove ((fun x ↦ -jordanPhiA q x) '' Ioo 0 (Real.pi / 2)) ∧
      BddAbove ((fun x ↦ |jordanPhiA q x|) '' Ioo 0 (Real.pi / 2)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (((continuousOn_jordanPhiA hq).mono fun (_ : ℝ) (hx : _ ∈ Icc 0 (Real.pi / 2)) ↦ hx.1).norm)
  have hsub : ∀ x ∈ Ioo 0 (Real.pi / 2), |jordanPhiA q x| ≤ C := fun x hx ↦
    hC (Set.mem_image_of_mem (fun t ↦ ‖jordanPhiA q t‖) ⟨hx.1.le, hx.2.le⟩)
  refine ⟨⟨C, ?_⟩, ⟨C, ?_⟩, ⟨C, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (le_abs_self _).trans (hsub x hx)
  · rintro _ ⟨x, hx, rfl⟩; exact (neg_le_abs _).trans (hsub x hx)
  · rintro _ ⟨x, hx, rfl⟩; exact hsub x hx

private lemma bddBelow_supAbsError_jordanPhiA :
    BddBelow (supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) '' Ioi 0) :=
  ⟨0, by
    rintro _ ⟨q, hq, rfl⟩
    exact supAbsError_nonneg Ioo_pi_div_two_nonempty (bddAbove_jordanPhiA hq).2.2⟩

private lemma supAbsError_eq_max {q : ℝ} (hq : 0 < q) :
    supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q = max (supPosA q) (supNegA q) := by
  obtain ⟨hb1, hb2, hb3⟩ := bddAbove_jordanPhiA hq
  have hne := Ioo_pi_div_two_nonempty
  refine le_antisymm (supAbsError_le hne fun x hx ↦ abs_le'.mpr
    ⟨(le_csSup hb1 ⟨x, hx, rfl⟩).trans (le_max_left _ _),
     (le_csSup hb2 ⟨x, hx, rfl⟩).trans (le_max_right _ _)⟩) (max_le ?_ ?_)
  · exact csSup_le (hne.image _) (forall_mem_image.mpr fun x hx ↦
      (le_abs_self _).trans (abs_le_supAbsError hb3 hx))
  · exact csSup_le (hne.image _) (forall_mem_image.mpr fun x hx ↦
      (neg_le_abs _).trans (abs_le_supAbsError hb3 hx))

private lemma supPosA_eq_of_max {q m : ℝ} (hm : m ∈ Ioo 0 (Real.pi / 2))
    (hmax : ∀ x ∈ Ioo 0 (Real.pi / 2), jordanPhiA q x ≤ jordanPhiA q m) :
    supPosA q = jordanPhiA q m :=
  le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem (jordanPhiA q) hm⟩
      (forall_mem_image.mpr hmax))
    (le_csSup ⟨jordanPhiA q m, forall_mem_image.mpr hmax⟩
      (Set.mem_image_of_mem (jordanPhiA q) hm))

private lemma supNegA_eq_of_min {q m : ℝ} (hm : m ∈ Ioo 0 (Real.pi / 2))
    (hmin : ∀ x ∈ Ioo 0 (Real.pi / 2), jordanPhiA q m ≤ jordanPhiA q x) :
    supNegA q = -jordanPhiA q m :=
  le_antisymm (csSup_le ⟨_, Set.mem_image_of_mem (fun t ↦ -jordanPhiA q t) hm⟩
      (forall_mem_image.mpr fun x hx ↦ neg_le_neg (hmin x hx)))
    (le_csSup ⟨-jordanPhiA q m, forall_mem_image.mpr fun x hx ↦ neg_le_neg (hmin x hx)⟩
      (Set.mem_image_of_mem (fun t ↦ -jordanPhiA q t) hm))

private lemma supPosA_supNegA_Ioo {q : ℝ} (hq : q ∈ Ioo q1A q2A) :
    ∃ m₁ ∈ Ioo 0 (Real.pi / 2), ∃ m₂ ∈ Ioo 0 (Real.pi / 2),
      supPosA q = jordanPhiA q m₁ ∧ supNegA q = -jordanPhiA q m₂ ∧
      0 < supPosA q ∧ 0 < supNegA q := by
  obtain ⟨m₁, hm₁, m₂, hm₂, _, _, _, _, hm₁_pos, hm₂_neg, hgmax, hgmin, _⟩ :=
    statementA_part_iv hq
  have hp := supPosA_eq_of_max hm₁ fun x hx ↦
    if h : x = m₁ then h ▸ le_rfl else (hgmax x hx h).le
  have hn := supNegA_eq_of_min hm₂ fun x hx ↦
    if h : x = m₂ then h ▸ le_rfl else (hgmin x hx h).le
  exact ⟨m₁, hm₁, m₂, hm₂, hp, hn, hp ▸ hm₁_pos, hn ▸ neg_pos.mpr hm₂_neg⟩

private lemma supPosA_q1A_pos_and_supNegA_zero : 0 < supPosA q1A ∧ supNegA q1A = 0 := by
  obtain ⟨m, hm, _, _, hm_pos, hgmax, _⟩ := statementA_part_iv_q1
  have hp := supPosA_eq_of_max hm fun x hx ↦
    if h : x = m then h ▸ le_rfl else (hgmax x hx h).le
  refine ⟨hp ▸ hm_pos, le_antisymm
    (csSup_le ⟨_, Set.mem_image_of_mem (fun t ↦ -jordanPhiA q1A t) hm⟩
      (forall_mem_image.mpr fun x hx ↦ by linarith [(statementA_part_i ⟨q1A_pos, le_rfl⟩ hx).1]))
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)⟩
  have hcont := (continuousOn_jordanPhiA q1A_pos 0 self_mem_Ici).tendsto
  rw [jordanPhiA_zero q1A_pos] at hcont
  obtain ⟨x, hx, hlt⟩ := Filter.Eventually.exists (Filter.inter_mem
    (Ioo_mem_nhdsGT Real.pi_div_two_pos)
    ((hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually (Iio_mem_nhds hε)))
  simp only [Set.mem_ofPred_eq] at hlt
  have hle : -jordanPhiA q1A x ≤ supNegA q1A :=
    le_csSup (bddAbove_jordanPhiA q1A_pos).2.1 ⟨x, hx, rfl⟩
  linarith

private lemma supPosA_q2A_zero_and_supNegA_pos : supPosA q2A = 0 ∧ 0 < supNegA q2A := by
  obtain ⟨m, hm, _, _, hm_neg, hgmin, _⟩ := statementA_part_iv_q2
  have hn := supNegA_eq_of_min hm fun x hx ↦
    if h : x = m then h ▸ le_rfl else (hgmin x hx h).le
  refine ⟨le_antisymm
    (csSup_le ⟨_, Set.mem_image_of_mem (jordanPhiA q2A) hm⟩
      (forall_mem_image.mpr fun x hx ↦ (statementA_part_iii le_rfl hx).2.le))
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_), hn ▸ neg_pos.mpr hm_neg⟩
  have hcont := (continuousOn_jordanPhiA q2A_pos 0 self_mem_Ici).tendsto
  rw [jordanPhiA_zero q2A_pos] at hcont
  obtain ⟨x, hx, hlt⟩ := Filter.Eventually.exists (Filter.inter_mem
    (Ioo_mem_nhdsGT Real.pi_div_two_pos)
    ((hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).eventually
      (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)))
  simp only [Set.mem_ofPred_eq] at hlt
  have hle : jordanPhiA q2A x ≤ supPosA q2A :=
    le_csSup (bddAbove_jordanPhiA q2A_pos).1 ⟨x, hx, rfl⟩
  linarith [hlt.1, hle]

private lemma strictAntiOn_supPosA : StrictAntiOn supPosA (Icc q1A q2A) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have h1pos : 0 < q₁ := q1A_pos.trans_le hq₁.1
  have h2pos : 0 < q₂ := lt_trans q1A_pos (hq₁.1.trans_lt hlt)
  rcases eq_or_lt_of_le hq₂.2 with rfl | hq₂_lt
  · rw [supPosA_q2A_zero_and_supNegA_pos.1]
    rcases eq_or_lt_of_le hq₁.1 with rfl | hq₁_gt
    · exact supPosA_q1A_pos_and_supNegA_zero.1
    · obtain ⟨_, _, _, _, _, _, hpos, _⟩ := supPosA_supNegA_Ioo ⟨hq₁_gt, hlt⟩
      exact hpos
  · obtain ⟨m₁, hm₁, _, _, hp₂, _⟩ := supPosA_supNegA_Ioo ⟨hq₁.1.trans_lt hlt, hq₂_lt⟩
    rw [hp₂]
    have hle : jordanPhiA q₁ m₁ ≤ supPosA q₁ :=
      le_csSup (bddAbove_jordanPhiA h1pos).1 ⟨m₁, hm₁, rfl⟩
    exact ((decreasinglyStratifiedOn_iff.mp jordanPhiA_decreasinglyStratified m₁ hm₁
        q₁ (mem_Ioi.mpr h1pos) q₂ (mem_Ioi.mpr h2pos)).mp hlt).trans_le hle

private lemma strictMonoOn_supNegA : StrictMonoOn supNegA (Icc q1A q2A) := by
  intro q₁ hq₁ q₂ hq₂ hlt
  have h1pos : 0 < q₁ := q1A_pos.trans_le hq₁.1
  have h2pos : 0 < q₂ := lt_trans q1A_pos (hq₁.1.trans_lt hlt)
  rcases eq_or_lt_of_le hq₁.1 with rfl | hq₁_gt
  · rw [supPosA_q1A_pos_and_supNegA_zero.2]
    rcases eq_or_lt_of_le hq₂.2 with rfl | hq₂_lt
    · exact supPosA_q2A_zero_and_supNegA_pos.2
    · obtain ⟨_, _, _, _, _, _, _, hpos⟩ := supPosA_supNegA_Ioo ⟨hlt, hq₂_lt⟩
      exact hpos
  · obtain ⟨_, _, m₂, hm₂, _, hn₁, _⟩ := supPosA_supNegA_Ioo ⟨hq₁_gt, hlt.trans_le hq₂.2⟩
    rw [hn₁]
    have hle : -jordanPhiA q₂ m₂ ≤ supNegA q₂ :=
      le_csSup (bddAbove_jordanPhiA h2pos).2.1 ⟨m₂, hm₂, rfl⟩
    exact (neg_lt_neg ((decreasinglyStratifiedOn_iff.mp jordanPhiA_decreasinglyStratified m₂ hm₂
        q₁ (mem_Ioi.mpr h1pos) q₂ (mem_Ioi.mpr h2pos)).mp hlt)).trans_le hle

private lemma continuousOn_supPosA_and_supNegA :
    ContinuousOn supPosA (Icc q1A q2A) ∧ ContinuousOn supNegA (Icc q1A q2A) := by
  have hlip : ∀ x ∈ Ioo 0 (Real.pi / 2), ∀ q₁ ∈ Icc q1A q2A, ∀ q₂ ∈ Icc q1A q2A,
      |jordanPhiA q₁ x - jordanPhiA q₂ x| ≤ |q₁ - q₂| := fun x hx q₁ hq₁ q₂ hq₂ ↦ by
    have hbd : ∀ r : ℝ, 1 ≤ r → ‖(1 - 2 / Real.pi) * (2 * x / Real.pi) ^ r *
        Real.log (2 * x / Real.pi)‖ ≤ 1 := fun r hr ↦ by
      have hu0 : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx.1) Real.pi_pos
      have hu1 : 2 * x / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [hx.2])
      have hc0 : 0 ≤ 1 - 2 / Real.pi := sub_nonneg.mpr
        ((div_le_one Real.pi_pos).mpr Real.two_le_pi)
      have hc1 : 1 - 2 / Real.pi ≤ 1 := by linarith [div_pos two_pos Real.pi_pos]
      have hur : (2 * x / Real.pi) ^ r ≤ 2 * x / Real.pi := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le hr
      have hlog : -Real.log (2 * x / Real.pi) ≤ (2 * x / Real.pi)⁻¹ - 1 := by
        rw [← Real.log_inv]
        exact Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
      have hprod : (2 * x / Real.pi) ^ r * (-Real.log (2 * x / Real.pi)) ≤ 1 := by
        calc (2 * x / Real.pi) ^ r * (-Real.log (2 * x / Real.pi))
            ≤ (2 * x / Real.pi) * ((2 * x / Real.pi)⁻¹ - 1) :=
              mul_le_mul hur hlog (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le)) hu0.le
          _ = 1 - 2 * x / Real.pi := by field_simp [hu0.ne', hx.1.ne']
          _ ≤ 1 := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hc0,
        abs_of_pos (Real.rpow_pos_of_pos hu0 r),
        abs_of_nonpos (Real.log_nonpos hu0.le hu1.le), mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg hu0.le r)
        (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le))) hc1).trans hprod
    have h1 : 1 < q1A := lt_trans (by norm_num) q1A_gt
    simpa [Real.norm_eq_abs] using
      (convex_Ici (1 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hasDerivAt_jordanPhiA_q hx.1).hasDerivWithinAt) (fun r hr ↦ hbd r hr)
        (h1.le.trans hq₂.1) (h1.le.trans hq₁.1)
  have hne := Ioo_pi_div_two_nonempty
  have hsp : ∀ q₁ ∈ Icc q1A q2A, ∀ q₂ ∈ Icc q1A q2A,
      supPosA q₁ - supPosA q₂ ≤ |q₁ - q₂| := fun q₁ hq₁ q₂ hq₂ ↦ by
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) (forall_mem_image.mpr fun x hx ↦ ?_)
    have hle : jordanPhiA q₂ x ≤ supPosA q₂ :=
      le_csSup (bddAbove_jordanPhiA (q1A_pos.trans_le hq₂.1)).1 ⟨x, hx, rfl⟩
    linarith [(le_abs_self _).trans (hlip x hx q₁ hq₁ q₂ hq₂), hle]
  have hsn : ∀ q₁ ∈ Icc q1A q2A, ∀ q₂ ∈ Icc q1A q2A,
      supNegA q₁ - supNegA q₂ ≤ |q₁ - q₂| := fun q₁ hq₁ q₂ hq₂ ↦ by
    rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) (forall_mem_image.mpr fun x hx ↦ ?_)
    have hle : -jordanPhiA q₂ x ≤ supNegA q₂ :=
      le_csSup (bddAbove_jordanPhiA (q1A_pos.trans_le hq₂.1)).2.1 ⟨x, hx, rfl⟩
    linarith [(neg_le_abs _).trans (hlip x hx q₁ hq₁ q₂ hq₂), hle]
  refine ⟨Metric.continuousOn_iff.mpr fun q₁ hq₁ ε hε ↦ ⟨ε, hε, fun q₂ hq₂ hd ↦ ?_⟩,
    Metric.continuousOn_iff.mpr fun q₁ hq₁ ε hε ↦ ⟨ε, hε, fun q₂ hq₂ hd ↦ ?_⟩⟩
  · rw [Real.dist_eq] at hd ⊢
    exact (abs_le.mpr ⟨by linarith [abs_sub_comm q₁ q₂ ▸ hsp q₁ hq₁ q₂ hq₂],
      by linarith [hsp q₂ hq₂ q₁ hq₁]⟩).trans_lt hd
  · rw [Real.dist_eq] at hd ⊢
    exact (abs_le.mpr ⟨by linarith [abs_sub_comm q₁ q₂ ▸ hsn q₁ hq₁ q₂ hq₂],
      by linarith [hsn q₂ hq₂ q₁ hq₁]⟩).trans_lt hd

/-! ### Certified Rational Enclosure Infrastructure -/

private lemma smooth_log_bounds (i j k : ℤ) (lo hi : ℝ)
    (hbounds : lo < i * (if 0 ≤ i then (0.6931471803 : ℝ) else 0.6931471808) +
      j * (if 0 ≤ j then (1.0986122885 : ℝ) else 1.0986122888) +
      k * (if 0 ≤ k then (1.6094379123 : ℝ) else 1.6094379126) ∧
      i * (if 0 ≤ i then (0.6931471808 : ℝ) else 0.6931471803) +
      j * (if 0 ≤ j then (1.0986122888 : ℝ) else 1.0986122885) +
      k * (if 0 ≤ k then (1.6094379126 : ℝ) else 1.6094379123) < hi) :
    lo < Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) ∧
      Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) < hi := by
  have hb {n : ℤ} {a b l : ℝ} (hl : a < l ∧ l < b) :
      (n : ℝ) * (if 0 ≤ n then a else b) ≤ n * l ∧
        n * l ≤ n * (if 0 ≤ n then b else a) := by
    split_ifs with h
    · have hn : (0 : ℝ) ≤ n := by exact_mod_cast h
      exact ⟨mul_le_mul_of_nonneg_left hl.1.le hn, mul_le_mul_of_nonneg_left hl.2.le hn⟩
    · have hn : (n : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      exact ⟨mul_le_mul_of_nonpos_left hl.2.le hn, mul_le_mul_of_nonpos_left hl.1.le hn⟩
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have bi := hb (n := i) ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩
  have bj := hb (n := j) ⟨Real.log_three_gt_d9, Real.log_three_lt_d9⟩
  have bk := hb (n := k) ⟨Real.log_five_gt_d9, Real.log_five_lt_d9⟩
  exact ⟨by linarith [hbounds.1, bi.1, bj.1, bk.1], by linarith [hbounds.2, bi.2, bj.2, bk.2]⟩

private lemma log_via_smooth {x : ℝ} (x₁ x₂ : ℝ) (i j k : ℤ) (lc₁ lc₂ lo hi : ℝ)
    (hx₁ : 0 < x₁) (hx : x₁ ≤ x ∧ x ≤ x₂)
    (hlc : lc₁ < Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) ∧
      Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) < lc₂)
    (ht : |1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)| < 1 ∧
      |1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)| < 1)
    (hbounds : lo ≤ lc₁ + (-(1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) -
      (1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) ^ 2 / 2 -
      (1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) ^ 3 / 3 -
      |1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)| ^ 4 /
        (1 - |1 - x₁ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)|)) ∧
      lc₂ + (-(1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) -
      (1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) ^ 2 / 2 -
      (1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)) ^ 3 / 3 +
      |1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)| ^ 4 /
        (1 - |1 - x₂ / ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k)|)) ≤ hi) :
    lo < Real.log x ∧ Real.log x < hi := by
  set c : ℝ := (2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k
  have hc : 0 < c := by positivity
  have hx₂ : 0 < x₂ := hx₁.trans_le (hx.1.trans hx.2)
  have hser : ∀ {t : ℝ}, |t| < 1 →
      -t - t ^ 2 / 2 - t ^ 3 / 3 - |t| ^ 4 / (1 - |t|) ≤ Real.log (1 - t) ∧
        Real.log (1 - t) ≤ -t - t ^ 2 / 2 - t ^ 3 / 3 + |t| ^ 4 / (1 - |t|) := fun {t} ht' ↦ by
    have h := Real.abs_log_sub_add_sum_range_le ht' 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    norm_num at h
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have heq₁ : Real.log x₁ = Real.log c + Real.log (1 - (1 - x₁ / c)) := by
    rw [show 1 - (1 - x₁ / c) = x₁ / c by ring, ← Real.log_mul hc.ne' (div_pos hx₁ hc).ne',
      mul_div_cancel₀ _ hc.ne']
  have heq₂ : Real.log x₂ = Real.log c + Real.log (1 - (1 - x₂ / c)) := by
    rw [show 1 - (1 - x₂ / c) = x₂ / c by ring, ← Real.log_mul hc.ne' (div_pos hx₂ hc).ne',
      mul_div_cancel₀ _ hc.ne']
  have h1 := (hser ht.1).1
  have h2 := (hser ht.2).2
  have hm1 := Real.log_le_log hx₁ hx.1
  have hm2 := Real.log_le_log (hx₁.trans_le hx.1) hx.2
  exact ⟨by linarith [hbounds.1, hlc.1, heq₁, h1, hm1],
    by linarith [hbounds.2, hlc.2, heq₂, h2, hm2]⟩

private lemma rpow_via_smooth {b e : ℝ} (y₁ y₂ : ℝ) (i j k : ℤ) (lc₁ lc₂ lo hi : ℝ)
    (hb : 0 < b) (hy : y₁ ≤ Real.log b * e ∧ Real.log b * e ≤ y₂)
    (hlc : lc₁ < Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) ∧
      Real.log ((2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k) < lc₂)
    (hz : |y₁ - lc₂| ≤ 1 ∧ |y₂ - lc₁| ≤ 1)
    (hbounds : lo ≤ (2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k *
      (1 + (y₁ - lc₂) + (y₁ - lc₂) ^ 2 / 2 + (y₁ - lc₂) ^ 3 / 6 - (y₁ - lc₂) ^ 4 * (5 / 96)) ∧
      (2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k *
      (1 + (y₂ - lc₁) + (y₂ - lc₁) ^ 2 / 2 + (y₂ - lc₁) ^ 3 / 6 +
        (y₂ - lc₁) ^ 4 * (5 / 96)) ≤ hi) :
    lo < b ^ e ∧ b ^ e < hi := by
  set c : ℝ := (2 : ℝ) ^ i * (3 : ℝ) ^ j * (5 : ℝ) ^ k
  have hc : 0 < c := by positivity
  have hexp : ∀ {z : ℝ}, |z| ≤ 1 →
      1 + z + z ^ 2 / 2 + z ^ 3 / 6 - z ^ 4 * (5 / 96) ≤ Real.exp z ∧
        Real.exp z ≤ 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 * (5 / 96) := fun {z} hz' ↦ by
    have h := Real.exp_bound hz' (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at h
    have hz4 : |z| ^ 4 = z ^ 4 := by
      calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
        _ = (z ^ 2) ^ 2 := by rw [sq_abs]
        _ = z ^ 4 := by ring
    rw [hz4] at h
    norm_num at h
    rw [abs_le] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [Real.rpow_def_of_pos hb]
  have heq₁ : c * Real.exp (y₁ - lc₂) < Real.exp (Real.log b * e) := by
    rw [← Real.exp_log hc, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [hy.1, hlc.2])
  have heq₂ : Real.exp (Real.log b * e) < c * Real.exp (y₂ - lc₁) := by
    rw [← Real.exp_log hc, ← Real.exp_add]
    exact Real.exp_lt_exp.mpr (by linarith [hy.2, hlc.1])
  have b1 := mul_le_mul_of_nonneg_left (hexp hz.1).1 hc.le
  have b2 := mul_le_mul_of_nonneg_left (hexp hz.2).2 hc.le
  exact ⟨lt_of_le_of_lt (hbounds.1.trans b1) heq₁, lt_of_lt_of_le heq₂ (b2.trans hbounds.2)⟩

private lemma rpow_ratio_bounds {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : 0 < r)
    (hsmall : r * (b - a) / a ≤ 1) :
    1 + r * (b - a) / b ≤ (b / a) ^ r ∧
      (b / a) ^ r ≤ 1 + r * (b - a) / a + (r * (b - a) / a) ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have hba : 1 ≤ b / a := (one_le_div ha).mpr hab
  rw [Real.rpow_def_of_pos (div_pos hb ha)]
  have hlog_lo : (b - a) / b ≤ Real.log (b / a) := by
    have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [← inv_div b a, Real.log_inv] at h
    have h1 : 1 - a / b = (b - a) / b := by field_simp [hb.ne']
    linarith [inv_div b a]
  have hlog_hi : Real.log (b / a) ≤ (b - a) / a := by
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have h1 : b / a - 1 = (b - a) / a := by field_simp [ha.ne']
    linarith
  refine ⟨?_, ?_⟩
  · calc 1 + r * (b - a) / b = 1 + (b - a) / b * r := by ring
      _ ≤ 1 + Real.log (b / a) * r := by nlinarith
      _ ≤ Real.exp (Real.log (b / a) * r) := by
        linarith [Real.add_one_le_exp (Real.log (b / a) * r)]
  · have hnn : 0 ≤ Real.log (b / a) * r := mul_nonneg (Real.log_nonneg hba) hr.le
    have hle : Real.log (b / a) * r ≤ r * (b - a) / a := by
      calc Real.log (b / a) * r ≤ (b - a) / a * r := mul_le_mul_of_nonneg_right hlog_hi hr.le
        _ = r * (b - a) / a := by ring
    have hexp := Real.abs_exp_sub_one_sub_id_le (x := Real.log (b / a) * r)
      (by rw [abs_of_nonneg hnn]; exact hle.trans hsmall)
    have hexp' : Real.exp (Real.log (b / a) * r) ≤
        1 + Real.log (b / a) * r + (Real.log (b / a) * r) ^ 2 := by
      linarith [(abs_le.mp hexp).2]
    nlinarith

private lemma sinc_bounds_at {x s₁ s₂ d₁ d₂ : ℝ} (hx : 0 < x)
    (hbounds : s₁ ≤ (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000) / x ∧
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800) / x ≤ s₂ ∧
      d₁ ≤ (x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200) -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
        x ^ 11 / 39916800 + x ^ 13 / 6227020800)) / x ^ 2 ∧
      (x * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600) -
      (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
        x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000)) / x ^ 2 ≤ d₂) :
    s₁ < Real.sinc x ∧ Real.sinc x < s₂ ∧ d₁ < deriv Real.sinc x ∧ deriv Real.sinc x < d₂ := by
  have hsin_lo := sinPoly_even_lt_sin 3 hx
  have hsin_hi := sin_lt_sinPoly_odd 3 hx
  have hcos_lo := cosPoly_even_lt_cos 3 hx
  have hcos_hi := cos_lt_cosPoly_odd (by norm_num : 1 ≤ 3) hx
  have hs7 : sinPoly (2 * 3 + 1) x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 +
      x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 := by
    rw [sinPoly_succ 6, sinPoly_succ 5, sinPoly_succ 4, sinPoly_succ 3,
      sinPoly_succ 2, sinPoly_succ 1, sinPoly_succ 0, sinPoly_zero]
    norm_num [Nat.factorial]; ring
  have hs8 : sinPoly (2 * 3 + 2) x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 +
      x ^ 9 / 362880 - x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000 := by
    rw [sinPoly_succ 7, hs7]
    norm_num [Nat.factorial]; ring
  have hc7 : cosPoly (2 * 3 + 1) x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 := by
    rw [cosPoly_succ 6, cosPoly_succ 5, cosPoly_succ 4, cosPoly_succ 3,
      cosPoly_succ 2, cosPoly_succ 1, cosPoly_one]
    norm_num [Nat.factorial]; ring
  have hc8 : cosPoly (2 * 3 + 2) x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 := by
    rw [cosPoly_succ 7, hc7]
    norm_num [Nat.factorial]; ring
  rw [hs8] at hsin_lo
  rw [hs7] at hsin_hi
  rw [hc8] at hcos_lo
  rw [hc7] at hcos_hi
  rw [Real.sinc_of_ne_zero hx.ne', deriv_sinc_of_ne_zero hx.ne', sincNumer₁_eq]
  refine ⟨hbounds.1.trans_lt (div_lt_div_of_pos_right (by linarith) hx),
    (div_lt_div_of_pos_right (by linarith) hx).trans_le hbounds.2.1,
    hbounds.2.2.1.trans_lt (div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hx)),
    (div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hx)).trans_le hbounds.2.2.2⟩

private lemma sinc_bounds_048188 :
    (0.961745473 : ℝ) < Real.sinc 0.48188 ∧ Real.sinc 0.48188 < 0.961745474 ∧
      (-0.156927582 : ℝ) < deriv Real.sinc 0.48188 ∧ deriv Real.sinc 0.48188 < -0.156927581 :=
  sinc_bounds_at (by norm_num) (by norm_num)

private lemma sinc_bounds_048205 :
    (0.961718791 : ℝ) < Real.sinc 0.48205 ∧ Real.sinc 0.48205 < 0.961718792 ∧
      (-0.156980354 : ℝ) < deriv Real.sinc 0.48205 ∧ deriv Real.sinc 0.48205 < -0.156980353 :=
  sinc_bounds_at (by norm_num) (by norm_num)

private lemma sinc_bounds_130388 :
    (0.739783435 : ℝ) < Real.sinc 1.30388 ∧ Real.sinc 1.30388 < 0.739783436 ∧
      (-0.365083610 : ℝ) < deriv Real.sinc 1.30388 ∧ deriv Real.sinc 1.30388 < -0.365083608 :=
  sinc_bounds_at (by norm_num) (by norm_num)

private lemma sinc_bounds_130391 :
    (0.739772482 : ℝ) < Real.sinc 1.30391 ∧ Real.sinc 1.30391 < 0.739772483 ∧
      (-0.365089003 : ℝ) < deriv Real.sinc 1.30391 ∧ deriv Real.sinc 1.30391 < -0.365089002 :=
  sinc_bounds_at (by norm_num) (by norm_num)

private lemma deriv_sinc_strictAntiOn : StrictAntiOn (deriv Real.sinc) (Ioo 0 (Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (Real.pi / 2))
    (fun x hx ↦ (hasDerivAt_deriv_sinc_of_ne_zero hx.1.ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioo] at hx
  rw [(hasDerivAt_deriv_sinc_of_ne_zero hx.1.ne').deriv]
  exact div_neg_of_neg_of_pos (sincNumer₂_neg_of_mem_Ioo hx) (pow_pos hx.1 3)

private lemma f1A_rpow_bounds {q x u_lo u_hi : ℝ} (hq : 0 < q) (hx : 0 < x)
    (hu_pos : 0 < u_lo) (hu : u_lo < (2 * x / Real.pi) ^ q ∧ (2 * x / Real.pi) ^ q < u_hi) :
    q * (3.141592653 - 2) / (3.141592654 * x) * u_lo < f1A q * x ^ (q - 1) ∧
      f1A q * x ^ (q - 1) < q * (3.141592654 - 2) / (3.141592653 * x) * u_hi := by
  have hpi1 : (3.141592653 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi2 : Real.pi < (3.141592654 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  rw [f1A_mul_rpow_eq hx, Real.rpow_add (div_pos (mul_pos two_pos hx) Real.pi_pos) q 1,
    Real.rpow_one]
  have heq : q * (Real.pi - 2) / 2 * ((2 * x / Real.pi) ^ q * (2 * x / Real.pi)) / x ^ 2 =
      q * (Real.pi - 2) / (Real.pi * x) * (2 * x / Real.pi) ^ q := by
    field_simp [Real.pi_pos.ne', hx.ne']
  rw [heq]
  have hn1 : q * (3.141592653 - 2) < q * (Real.pi - 2) := mul_lt_mul_of_pos_left (by linarith) hq
  have hn2 : q * (Real.pi - 2) < q * (3.141592654 - 2) := mul_lt_mul_of_pos_left (by linarith) hq
  have hc_lo := div_lt_div₀ hn1 (mul_lt_mul_of_pos_right hpi2 hx).le
    (mul_nonneg hq.le (by linarith)) (by positivity)
  have hc_hi := div_lt_div₀ hn2 (mul_lt_mul_of_pos_right hpi1 hx).le
    (by positivity) (by positivity)
  exact ⟨mul_lt_mul'' hc_lo hu.1 (div_nonneg (mul_nonneg hq.le (by norm_num)) (by positivity))
      hu_pos.le,
    mul_lt_mul'' hc_hi hu.2 (div_nonneg (mul_nonneg hq.le (by linarith)) (by positivity))
      (Real.rpow_nonneg (by positivity) _)⟩

private lemma certify_at_q {q u1_lo u1_hi u2_lo u2_hi piq_lo piq_hi
    p_lo p_hi n_lo n_hi c_lo c_hi : ℝ}
    (hu1 : u1_lo < (2 * (0.48188 : ℝ) / Real.pi) ^ q ∧
      (2 * (0.48188 : ℝ) / Real.pi) ^ q < u1_hi)
    (hu2 : u2_lo < (2 * (1.30388 : ℝ) / Real.pi) ^ q ∧
      (2 * (1.30388 : ℝ) / Real.pi) ^ q < u2_hi)
    (hpiq : piq_lo < Real.pi ^ (q + 1) ∧ Real.pi ^ (q + 1) < piq_hi)
    (hnum : q ∈ Ioo (1.84 : ℝ) 1.85 ∧ 0 < u1_lo ∧ 0 < u2_lo ∧ 0 < piq_lo ∧
      0 < (-0.156927582 : ℝ) + q * (3.141592653 - 2) / (3.141592654 * 0.48188) * u1_lo ∧
      (-0.156980353 : ℝ) + q * (3.141592654 - 2) / (3.141592653 * 0.48188) * u1_hi *
        (1 + (q - 1) * (0.48205 - 0.48188) / 0.48188 +
          ((q - 1) * (0.48205 - 0.48188) / 0.48188) ^ 2) < 0 ∧
      (-0.365083608 : ℝ) + q * (3.141592654 - 2) / (3.141592653 * 1.30388) * u2_hi < 0 ∧
      0 < (-0.365089003 : ℝ) + q * (3.141592653 - 2) / (3.141592654 * 1.30388) * u2_lo *
        (1 + (q - 1) * (1.30391 - 1.30388) / 1.30391) ∧
      p_lo ≤ (0.961745473 : ℝ) - 1 + u1_lo * (1 - 2 / 3.141592653) ∧
      (0.961745474 : ℝ) - 1 + u1_hi * (1 - 2 / 3.141592654) +
        (0.48205 - 0.48188) * ((-0.156927581 : ℝ) +
          q * (3.141592654 - 2) / (3.141592653 * 0.48188) * u1_hi *
            (1 + (q - 1) * (0.48205 - 0.48188) / 0.48188 +
              ((q - 1) * (0.48205 - 0.48188) / 0.48188) ^ 2)) ≤ p_hi ∧
      n_lo ≤ -((0.739783436 : ℝ) - 1 + u2_hi * (1 - 2 / 3.141592654)) ∧
      -((0.739783435 : ℝ) - 1 + u2_lo * (1 - 2 / 3.141592653)) +
        (1.30391 - 1.30388) * -((-0.365089003 : ℝ) +
          q * (3.141592653 - 2) / (3.141592654 * 1.30388) * u2_lo) ≤ n_hi ∧
      c_lo ≤ (3.141592653 - 2) / piq_hi ∧ (3.141592654 - 2) / piq_lo ≤ c_hi) :
    (p_lo < supPosA q ∧ supPosA q < p_hi) ∧
    (n_lo < supNegA q ∧ supNegA q < n_hi) ∧
    (c_lo < coeffA q ∧ coeffA q < c_hi) := by
  obtain ⟨hq, hu1_pos, hu2_pos, hpiq_pos, hd1_a1, hd1_b1, hd1_a2, hd1_b2,
    hp_lo, hp_hi, hn_lo, hn_hi, hc_lo, hc_hi⟩ := hnum
  have hpi1 : (3.141592653 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi2 : Real.pi < (3.141592654 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hq_pos : 0 < q := by linarith only [hq.1]
  have hqm1_pos : 0 < q - 1 := by linarith only [hq.1]
  have hq_mem : q ∈ Ioo q1A q2A := ⟨q1A_lt.trans (by linarith only [hq.1]),
    by rw [q2A_def]; linarith only [hq.2]⟩
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_lt, _, _, _, _, _, hgmax, hgmin, hcrit, _⟩ :=
    statementA_part_iv hq_mem
  have hp_eq := supPosA_eq_of_max hm₁ fun x hx ↦
    if h : x = m₁ then h ▸ le_rfl else (hgmax x hx h).le
  have hn_eq := supNegA_eq_of_min hm₂ fun x hx ↦
    if h : x = m₂ then h ▸ le_rfl else (hgmin x hx h).le
  have hg1 := sinc_bounds_048188
  have hg2 := sinc_bounds_048205
  have hg3 := sinc_bounds_130388
  have hg4 := sinc_bounds_130391
  obtain ⟨hfa1_lo, hfa1_hi⟩ := f1A_rpow_bounds hq_pos (by norm_num) hu1_pos hu1
  obtain ⟨hfa2_lo, hfa2_hi⟩ := f1A_rpow_bounds hq_pos (by norm_num) hu2_pos hu2
  have hrat1 := rpow_ratio_bounds (a := 0.48188) (b := 0.48205) (r := q - 1)
    (by norm_num) (by norm_num) hqm1_pos (by norm_num; linarith only [hq.2])
  have hrat2 := rpow_ratio_bounds (a := 1.30388) (b := 1.30391) (r := q - 1)
    (by norm_num) (by norm_num) hqm1_pos (by norm_num; linarith only [hq.2])
  have hfa1_pos : 0 < f1A q * (0.48188 : ℝ) ^ (q - 1) :=
    mul_pos (f1A_pos hq_pos) (Real.rpow_pos_of_pos (by norm_num) _)
  have hfa1_le_fb1 : f1A q * (0.48188 : ℝ) ^ (q - 1) ≤ f1A q * (0.48205 : ℝ) ^ (q - 1) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) (by norm_num) hqm1_pos.le)
      (f1A_pos hq_pos).le
  have hfb1_hi : f1A q * (0.48205 : ℝ) ^ (q - 1) <
      q * (3.141592654 - 2) / (3.141592653 * 0.48188) * u1_hi *
        (1 + (q - 1) * (0.48205 - 0.48188) / 0.48188 +
          ((q - 1) * (0.48205 - 0.48188) / 0.48188) ^ 2) := by
    have hmul : (0.48205 : ℝ) ^ (q - 1) =
        (0.48188 : ℝ) ^ (q - 1) * ((0.48205 : ℝ) / 0.48188) ^ (q - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), mul_div_cancel₀ _ (by norm_num)]
    rw [hmul, ← mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrat1.2 hfa1_pos.le)
      (mul_lt_mul_of_pos_right hfa1_hi (by positivity))
  have hfb2_lo : q * (3.141592653 - 2) / (3.141592654 * 1.30388) * u2_lo *
      (1 + (q - 1) * (1.30391 - 1.30388) / 1.30391) < f1A q * (1.30391 : ℝ) ^ (q - 1) := by
    have hmul : (1.30391 : ℝ) ^ (q - 1) =
        (1.30388 : ℝ) ^ (q - 1) * ((1.30391 : ℝ) / 1.30388) ^ (q - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), mul_div_cancel₀ _ (by norm_num)]
    rw [hmul, ← mul_assoc]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hfa2_lo (by positivity))
      (mul_le_mul_of_nonneg_left hrat2.1
        (mul_pos (f1A_pos hq_pos) (Real.rpow_pos_of_pos (by norm_num) _)).le)
  have hphi1_a1 : 0 < phiAD1 q 0.48188 := by
    rw [phiAD1_apply]; linarith only [hd1_a1, hg1.2.2.1, hfa1_lo]
  have hphi1_b1 : phiAD1 q 0.48205 < 0 := by
    rw [phiAD1_apply]; linarith only [hd1_b1, hg2.2.2.2, hfb1_hi]
  have hphi1_a2 : phiAD1 q 1.30388 < 0 := by
    rw [phiAD1_apply]; linarith only [hd1_a2, hg3.2.2.2, hfa2_hi]
  have hphi1_b2 : 0 < phiAD1 q 1.30391 := by
    rw [phiAD1_apply]; linarith only [hd1_b2, hg4.2.2.1, hfb2_lo]
  obtain ⟨r₁, hr₁, hr₁0⟩ := intermediate_value_Icc' (f := phiAD1 q)
    (by norm_num : (0.48188 : ℝ) ≤ 0.48205)
    ((continuousOn_phiAD1 q).mono fun _ hx ↦
      mem_Ioi.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.48188) hx.1))
    ⟨hphi1_b1.le, hphi1_a1.le⟩
  obtain ⟨r₂, hr₂, hr₂0⟩ := intermediate_value_Icc (f := phiAD1 q)
    (by norm_num : (1.30388 : ℝ) ≤ 1.30391)
    ((continuousOn_phiAD1 q).mono fun _ hx ↦
      mem_Ioi.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1.30388) hx.1))
    ⟨hphi1_a2.le, hphi1_b2.le⟩
  have hr₁_mem : r₁ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith only [hr₁.1], by linarith only [hr₁.2, hpi1]⟩
  have hr₂_mem : r₂ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨by linarith only [hr₂.1], by linarith only [hr₂.2, hpi1]⟩
  have hr₁_crit :=
    (hcrit r₁ hr₁_mem).mp ((hasDerivAt_jordanPhiA_phiAD1 hr₁_mem.1).deriv.trans hr₁0)
  have hr₂_crit :=
    (hcrit r₂ hr₂_mem).mp ((hasDerivAt_jordanPhiA_phiAD1 hr₂_mem.1).deriv.trans hr₂0)
  have hm₁_ivl : m₁ ∈ Ioo (0.48188 : ℝ) 0.48205 := by
    have hm1_eq : m₁ = r₁ := by
      rcases hr₁_crit with h1 | h1
      · exact h1.symm
      · rcases hr₂_crit with h2 | h2 <;> linarith only [h1, h2, hr₁.2, hr₂.1, hm_lt]
    rw [hm1_eq]
    exact ⟨lt_of_le_of_ne hr₁.1 fun heq ↦ by rw [← heq] at hr₁0; exact hphi1_a1.ne' hr₁0,
      lt_of_le_of_ne hr₁.2 fun heq ↦ by rw [heq] at hr₁0; exact hphi1_b1.ne hr₁0⟩
  have hm₂_ivl : m₂ ∈ Ioo (1.30388 : ℝ) 1.30391 := by
    have hm2_eq : m₂ = r₂ := by
      rcases hr₂_crit with h2 | h2
      · rcases hr₁_crit with h1 | h1 <;> linarith only [h1, h2, hr₁.2, hr₂.1, hm_lt]
      · exact h2.symm
    rw [hm2_eq]
    exact ⟨lt_of_le_of_ne hr₂.1 fun heq ↦ by rw [← heq] at hr₂0; exact hphi1_a2.ne hr₂0,
      lt_of_le_of_ne hr₂.2 fun heq ↦ by rw [heq] at hr₂0; exact hphi1_b2.ne' hr₂0⟩
  have hc1 : 1 - 2 / (3.141592653 : ℝ) < 1 - 2 / Real.pi := by
    have hd := div_lt_div_of_pos_left two_pos (by norm_num : (0 : ℝ) < 3.141592653) hpi1
    linarith only [hd]
  have hc2 : 1 - 2 / Real.pi < 1 - 2 / (3.141592654 : ℝ) := by
    have hd := div_lt_div_of_pos_left two_pos Real.pi_pos hpi2
    linarith only [hd]
  have hphi_at : ∀ {x s_lo s_hi u_lo u_hi : ℝ}, 0 < x → 0 < u_lo →
      s_lo < Real.sinc x ∧ Real.sinc x < s_hi →
      u_lo < (2 * x / Real.pi) ^ q ∧ (2 * x / Real.pi) ^ q < u_hi →
      s_lo - 1 + u_lo * (1 - 2 / 3.141592653) < jordanPhiA q x ∧
        jordanPhiA q x < s_hi - 1 + u_hi * (1 - 2 / 3.141592654) := by
    intro x s_lo s_hi u_lo u_hi hx hu_p hs hu
    rw [jordanPhiA_eq hx.le]
    have hm1 := mul_lt_mul'' hu.1 hc1 hu_p.le (by norm_num)
    have hm2 := mul_lt_mul'' hu.2 hc2 (Real.rpow_nonneg (by positivity) _)
      one_sub_two_div_pi_pos.le
    exact ⟨by linarith only [hs.1, hm1], by linarith only [hs.2, hm2]⟩
  have hphi_a1_bounds := hphi_at (by norm_num) hu1_pos ⟨hg1.1, hg1.2.1⟩ hu1
  have hphi_a2_bounds := hphi_at (by norm_num) hu2_pos ⟨hg3.1, hg3.2.1⟩ hu2
  set M₁ : ℝ := (-0.156927581 : ℝ) +
    q * (3.141592654 - 2) / (3.141592653 * 0.48188) * u1_hi *
      (1 + (q - 1) * (0.48205 - 0.48188) / 0.48188 +
        ((q - 1) * (0.48205 - 0.48188) / 0.48188) ^ 2)
  have hmvt₁ : jordanPhiA q m₁ - jordanPhiA q 0.48188 ≤ M₁ * (m₁ - 0.48188) := by
    refine (convex_Icc (0.48188 : ℝ) m₁).image_sub_le_mul_sub_of_deriv_le
      ((continuousOn_jordanPhiA hq_pos).mono fun _ hx ↦
        mem_Ici.mpr ((by norm_num : (0 : ℝ) ≤ 0.48188).trans hx.1))
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 0.48188) hx.1
        exact (hasDerivAt_jordanPhiA_phiAD1 hx0).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
      0.48188 (left_mem_Icc.mpr hm₁_ivl.1.le) m₁ (right_mem_Icc.mpr hm₁_ivl.1.le) hm₁_ivl.1.le
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 0.48188) hx.1
    rw [(hasDerivAt_jordanPhiA_phiAD1 hx0).deriv, phiAD1_apply]
    dsimp only [M₁]
    have hds := deriv_sinc_strictAntiOn ⟨by norm_num, by linarith only [hpi1]⟩
      ⟨hx0, by linarith only [hx.2, hm₁_ivl.2, hpi1]⟩ hx.1
    have hfx := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx0.le (hx.2.trans hm₁_ivl.2).le hqm1_pos.le)
      (f1A_pos hq_pos).le
    linarith only [hds, hg1.2.2.2, hfx, hfb1_hi]
  set M₂ : ℝ := (-0.365089003 : ℝ) +
    q * (3.141592653 - 2) / (3.141592654 * 1.30388) * u2_lo
  have hmvt₂ : M₂ * (m₂ - 1.30388) ≤ jordanPhiA q m₂ - jordanPhiA q 1.30388 := by
    refine (convex_Icc (1.30388 : ℝ) m₂).mul_sub_le_image_sub_of_le_deriv
      ((continuousOn_jordanPhiA hq_pos).mono fun _ hx ↦
        mem_Ici.mpr ((by norm_num : (0 : ℝ) ≤ 1.30388).trans hx.1))
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1.30388) hx.1
        exact (hasDerivAt_jordanPhiA_phiAD1 hx0).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ ?_)
      1.30388 (left_mem_Icc.mpr hm₂_ivl.1.le) m₂ (right_mem_Icc.mpr hm₂_ivl.1.le) hm₂_ivl.1.le
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1.30388) hx.1
    rw [(hasDerivAt_jordanPhiA_phiAD1 hx0).deriv, phiAD1_apply]
    dsimp only [M₂]
    have hds := deriv_sinc_strictAntiOn ⟨hx0, by linarith only [hx.2, hm₂_ivl.2, hpi1]⟩
      ⟨by norm_num, by linarith only [hpi1]⟩ (hx.2.trans hm₂_ivl.2)
    have hfx := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hx.1.le hqm1_pos.le) (f1A_pos hq_pos).le
    linarith only [hds, hg4.2.2.1, hfx, hfa2_lo]
  have ha1_lt_m1 := hgmax _ ⟨by norm_num, by linarith only [hpi1]⟩ hm₁_ivl.1.ne
  have hm2_lt_a2 := hgmin _ ⟨by norm_num, by linarith only [hpi1]⟩ hm₂_ivl.1.ne
  have hM₁_pos : 0 < M₁ := by
    dsimp only [M₁]
    linarith only [hd1_a1, hfa1_lo, hfa1_le_fb1, hfb1_hi]
  have hM₂_neg : M₂ < 0 := by
    dsimp only [M₂]
    linarith only [hd1_a2, hfa2_lo, hfa2_hi]
  have hstep₁ : M₁ * (m₁ - 0.48188) < M₁ * (0.48205 - 0.48188) :=
    mul_lt_mul_of_pos_left (by linarith only [hm₁_ivl.2]) hM₁_pos
  have hstep₂ : M₂ * (1.30391 - 1.30388) < M₂ * (m₂ - 1.30388) :=
    mul_lt_mul_of_neg_left (by linarith only [hm₂_ivl.2]) hM₂_neg
  have hp_upper : jordanPhiA q m₁ < p_hi := by
    calc jordanPhiA q m₁
        = jordanPhiA q 0.48188 + (jordanPhiA q m₁ - jordanPhiA q 0.48188) := by ring
      _ < (0.961745474 - 1 + u1_hi * (1 - 2 / 3.141592654)) +
            M₁ * (0.48205 - 0.48188) :=
          add_lt_add_of_lt_of_le hphi_a1_bounds.2 (hmvt₁.trans hstep₁.le)
      _ = 0.961745474 - 1 + u1_hi * (1 - 2 / 3.141592654) +
            (0.48205 - 0.48188) * M₁ := by ring
      _ ≤ p_hi := hp_hi
  have hn_upper : -jordanPhiA q m₂ < n_hi := by
    calc -jordanPhiA q m₂
        = -jordanPhiA q 1.30388 + -(jordanPhiA q m₂ - jordanPhiA q 1.30388) := by ring
      _ < -((0.739783435 : ℝ) - 1 + u2_lo * (1 - 2 / 3.141592653)) +
            -(M₂ * (1.30391 - 1.30388)) :=
          add_lt_add_of_lt_of_le (neg_lt_neg hphi_a2_bounds.1)
            (neg_le_neg (hstep₂.le.trans hmvt₂))
      _ = -((0.739783435 : ℝ) - 1 + u2_lo * (1 - 2 / 3.141592653)) +
            (1.30391 - 1.30388) * -M₂ := by ring
      _ ≤ n_hi := hn_hi
  rw [hp_eq, hn_eq, coeffA_apply]
  refine ⟨⟨by linarith only [hp_lo, hphi_a1_bounds.1, ha1_lt_m1], hp_upper⟩,
    ⟨by linarith only [hn_lo, hphi_a2_bounds.2, hm2_lt_a2], hn_upper⟩,
    ⟨hc_lo.trans_lt (div_lt_div₀ (by linarith only [hpi1]) hpiq.2.le
       (by linarith only [hpi1]) (by positivity)),
     (div_lt_div₀ (by linarith only [hpi2]) hpiq.1.le (by norm_num) hpiq_pos).trans_le hc_hi⟩⟩

private lemma certified_qLo_and_qHi :
    ((0.0026604 : ℝ) < supNegA 1.8482345 ∧ supNegA 1.8482345 < supPosA 1.8482345 ∧
      supPosA 1.8482345 < 0.0026605 ∧ coeffA 1.8482345 < 0.043804) ∧
    (supPosA 1.8482356 < supNegA 1.8482356 ∧ (0.043803 : ℝ) < coeffA 1.8482356) := by
  have hpi1 : (3.1415926535 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  have hpi2 : Real.pi < (3.1415926536 : ℝ) := lt_trans Real.pi_lt_d20 (by norm_num)
  have hlpi := log_via_smooth (x := Real.pi) 3.1415926535 3.1415926536
    (-3) 0 2 1.139434282 1.139434285 1.144729884 1.144729889
    (by norm_num) ⟨hpi1.le, hpi2.le⟩
    (smooth_log_bounds (-3) 0 2 1.139434282 1.139434285 (by norm_num))
    (by norm_num) (by norm_num)
  have hlu1 := log_via_smooth (x := 2 * 0.48188 / Real.pi)
    (2 * 0.48188 / 3.1415926536) (2 * 0.48188 / 3.1415926535)
    6 1 (-4) (-1.180256281) (-1.180256275) (-1.181642868) (-1.181642861)
    (by norm_num)
    ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi2.le,
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi1.le⟩
    (smooth_log_bounds 6 1 (-4) (-1.180256281) (-1.180256275) (by norm_num))
    (by norm_num) (by norm_num)
  have hlu2 := log_via_smooth (x := 2 * 1.30388 / Real.pi)
    (2 * 1.30388 / 3.1415926536) (2 * 1.30388 / 3.1415926535)
    5 4 (-5) (-0.187004508) (-0.187004502) (-0.186238274) (-0.186238267)
    (by norm_num)
    ⟨div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi2.le,
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi1.le⟩
    (smooth_log_bounds 5 4 (-5) (-0.187004508) (-0.187004502) (by norm_num))
    (by norm_num) (by norm_num)
  have hlc_u1 := smooth_log_bounds (-4) 2 (-1) (-2.184802059) (-2.184802055) (by norm_num)
  have hlc_u2 := smooth_log_bounds 5 (-2) (-1) (-0.340926589) (-0.340926585) (by norm_num)
  have hlc_pi := smooth_log_bounds (-3) (-1) 4 3.259697817 3.259697822 (by norm_num)
  have hu1_pos : 0 < 2 * (0.48188 : ℝ) / Real.pi := div_pos (by norm_num) Real.pi_pos
  have hu2_pos : 0 < 2 * (1.30388 : ℝ) / Real.pi := div_pos (by norm_num) Real.pi_pos
  have cLo := certify_at_q (q := 1.8482345) (p_lo := 0.00266046) (p_hi := 0.00266049)
    (n_lo := 0.00266041) (n_hi := 0.00266044) (c_lo := 0.0438037) (c_hi := 0.0438039)
    (rpow_via_smooth (-1.181642868 * 1.8482345) (-1.181642861 * 1.8482345)
      (-4) 2 (-1) (-2.184802059) (-2.184802055) 0.112595545 0.112595550 hu1_pos
      ⟨by linarith only [hlu1.1], by linarith only [hlu1.2]⟩ hlc_u1 (by norm_num) (by norm_num))
    (rpow_via_smooth (-0.186238274 * 1.8482345) (-0.186238267 * 1.8482345)
      5 (-2) (-1) (-0.340926589) (-0.340926585) 0.708778647 0.708778660 hu2_pos
      ⟨by linarith only [hlu2.1], by linarith only [hlu2.2]⟩ hlc_u2 (by norm_num) (by norm_num))
    (rpow_via_smooth (1.144729884 * (1.8482345 + 1)) (1.144729889 * (1.8482345 + 1))
      (-3) (-1) 4 3.259697817 3.259697822 26.061500 26.061502 Real.pi_pos
      ⟨by linarith only [hlpi.1], by linarith only [hlpi.2]⟩ hlc_pi (by norm_num) (by norm_num))
    (by norm_num)
  have cHi := certify_at_q (q := 1.8482356) (p_lo := 0.00266041) (p_hi := 0.00266044)
    (n_lo := 0.00266046) (n_hi := 0.00266049) (c_lo := 0.0438037) (c_hi := 0.0438039)
    (rpow_via_smooth (-1.181642868 * 1.8482356) (-1.181642861 * 1.8482356)
      (-4) 2 (-1) (-2.184802059) (-2.184802055) 0.112595399 0.112595403 hu1_pos
      ⟨by linarith only [hlu1.1], by linarith only [hlu1.2]⟩ hlc_u1 (by norm_num) (by norm_num))
    (rpow_via_smooth (-0.186238274 * 1.8482356) (-0.186238267 * 1.8482356)
      5 (-2) (-1) (-0.340926589) (-0.340926585) 0.708778500 0.708778518 hu2_pos
      ⟨by linarith only [hlu2.1], by linarith only [hlu2.2]⟩ hlc_u2 (by norm_num) (by norm_num))
    (rpow_via_smooth (1.144729884 * (1.8482356 + 1)) (1.144729889 * (1.8482356 + 1))
      (-3) (-1) 4 3.259697817 3.259697822 26.061533 26.061535 Real.pi_pos
      ⟨by linarith only [hlpi.1], by linarith only [hlpi.2]⟩ hlc_pi (by norm_num) (by norm_num))
    (by norm_num)
  exact ⟨⟨by linarith only [cLo.2.1.1], by linarith only [cLo.2.1.2, cLo.1.1],
    by linarith only [cLo.1.2], by linarith only [cLo.2.2.2]⟩,
    ⟨by linarith only [cHi.1.2, cHi.2.1.1], by linarith only [cHi.2.2.1]⟩⟩

/-! ### Equioscillation and Unique Minimax Approximant -/

/-- There exists a unique exponent `q₀ ∈ (q1A, q2A)` at which the unique local maximum `m₁` and
unique local minimum `m₂` of `jordanPhiA q₀` on `(0, π / 2)` satisfy the equioscillation
identity `|jordanPhiA q₀ m₁| = |jordanPhiA q₀ m₂|`. Moreover, `jordanPhiA q₀` is the strict
unique minimax approximant of the family `jordanPhiA` over `q ∈ (0, ∞)` on `(0, π / 2)`, and
satisfies the certified decimal enclosures `1.84823 < q₀ < 1.84824`,
`0.0026604 < supAbsError jordanPhiA (Ioo 0 (π / 2)) q₀ < 0.0026605`, and
`0.043803 < coeffA q₀ < 0.043804`. -/
theorem statementA_part_v :
    ∃ q₀ ∈ Ioo q1A q2A,
      (∃ m₁ ∈ Ioo 0 (Real.pi / 2), ∃ m₂ ∈ Ioo 0 (Real.pi / 2),
        m₁ < m₂ ∧ IsLocalMax (jordanPhiA q₀) m₁ ∧ IsLocalMin (jordanPhiA q₀) m₂ ∧
        |jordanPhiA q₀ m₁| = |jordanPhiA q₀ m₂| ∧
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ = |jordanPhiA q₀ m₁|) ∧
      (∀ q ∈ Ioo q1A q2A, ∀ m₁ ∈ Ioo 0 (Real.pi / 2), ∀ m₂ ∈ Ioo 0 (Real.pi / 2),
        IsLocalMax (jordanPhiA q) m₁ → IsLocalMin (jordanPhiA q) m₂ →
        |jordanPhiA q m₁| = |jordanPhiA q m₂| → q = q₀) ∧
      IsMinimaxApproximantOn jordanPhiA (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ ∧
      (∀ q ∈ Ioi 0, q ≠ q₀ →
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ <
          supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q) ∧
      ((1.84823 : ℝ) < q₀ ∧ q₀ < 1.84824) ∧
      ((0.0026604 : ℝ) < supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ ∧
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ < 0.0026605) ∧
      ((0.043803 : ℝ) < coeffA q₀ ∧ coeffA q₀ < 0.043804) := by
  obtain ⟨hcP, hcN⟩ := continuousOn_supPosA_and_supNegA
  have hanti_diff : StrictAntiOn (fun q ↦ supPosA q - supNegA q) (Icc q1A q2A) :=
    fun a ha b hb hab ↦
      sub_lt_sub (strictAntiOn_supPosA ha hb hab) (strictMonoOn_supNegA ha hb hab)
  obtain ⟨q₀, hq₀, hdiff0, _, _, hdiff_uniq⟩ :=
    exists_zero_of_strictAntiOn q1A_lt_q2A (hcP.sub hcN) hanti_diff
      (show 0 < supPosA q1A - supNegA q1A by
        linarith [supPosA_q1A_pos_and_supNegA_zero.1, supPosA_q1A_pos_and_supNegA_zero.2])
      (show supPosA q2A - supNegA q2A < 0 by
        linarith [supPosA_q2A_zero_and_supNegA_pos.1, supPosA_q2A_zero_and_supNegA_pos.2])
  have heq0 : supPosA q₀ = supNegA q₀ := sub_eq_zero.mp hdiff0
  have hq₀_pos : 0 < q₀ := q1A_pos.trans hq₀.1
  obtain ⟨m₁, hm₁, m₂, hm₂, hm_lt, _, _, _, hm₁_pos, hm₂_neg, hgmax, hgmin, _, hlmax, hlmin⟩ :=
    statementA_part_iv hq₀
  have hp0 := supPosA_eq_of_max hm₁ fun x hx ↦
    if h : x = m₁ then h ▸ le_rfl else (hgmax x hx h).le
  have hn0 := supNegA_eq_of_min hm₂ fun x hx ↦
    if h : x = m₂ then h ▸ le_rfl else (hgmin x hx h).le
  have hd0_eq : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ = supPosA q₀ := by
    rw [supAbsError_eq_max hq₀_pos, heq0, max_self]
  have habs_m1 : |jordanPhiA q₀ m₁| = supPosA q₀ := by rw [abs_of_pos hm₁_pos, hp0]
  have habs_m2 : |jordanPhiA q₀ m₂| = supNegA q₀ := by rw [abs_of_neg hm₂_neg, hn0]
  have hstrict_min : ∀ q ∈ Ioi (0 : ℝ), q ≠ q₀ →
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ <
        supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q := by
    intro q hq hne
    rw [hd0_eq, supAbsError_eq_max hq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine lt_of_lt_of_le ?_ (le_max_left _ _)
      rcases le_or_gt q q1A with hle1 | hgt1
      · refine (strictAntiOn_supPosA (left_mem_Icc.mpr q1A_lt_q2A.le)
          ⟨hq₀.1.le, hq₀.2.le⟩ hq₀.1).trans_le ?_
        obtain ⟨m, hm, _, _, _, hgmax1, _⟩ := statementA_part_iv_q1
        rw [supPosA_eq_of_max hm fun x hx ↦
          if h : x = m then h ▸ le_rfl else (hgmax1 x hx h).le]
        have hle : jordanPhiA q m ≤ supPosA q :=
          le_csSup (bddAbove_jordanPhiA hq).1 ⟨m, hm, rfl⟩
        exact (statementA_part_i ⟨hq, hle1⟩ hm).2.trans hle
      · exact strictAntiOn_supPosA ⟨hgt1.le, (hlt.trans hq₀.2).le⟩ ⟨hq₀.1.le, hq₀.2.le⟩ hlt
    · rw [heq0]
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rcases lt_or_ge q q2A with hlt2 | hge2
      · exact strictMonoOn_supNegA ⟨hq₀.1.le, hq₀.2.le⟩ ⟨(hq₀.1.trans hgt).le, hlt2.le⟩ hgt
      · refine (strictMonoOn_supNegA ⟨hq₀.1.le, hq₀.2.le⟩
          (right_mem_Icc.mpr q1A_lt_q2A.le) hq₀.2).trans_le ?_
        obtain ⟨m, hm, _, _, _, hgmin2, _⟩ := statementA_part_iv_q2
        rw [supNegA_eq_of_min hm fun x hx ↦
          if h : x = m then h ▸ le_rfl else (hgmin2 x hx h).le]
        have hle : -jordanPhiA q m ≤ supNegA q :=
          le_csSup (bddAbove_jordanPhiA hq).2.1 ⟨m, hm, rfl⟩
        exact (neg_le_neg (statementA_part_iii hge2 hm).1).trans hle
  have hminimax : IsMinimaxApproximantOn jordanPhiA (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ := by
    rw [isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty]
    refine ⟨hq₀_pos, fun q hq ↦ (bddAbove_jordanPhiA hq).2.2, le_antisymm
      (csInf_le bddBelow_supAbsError_jordanPhiA ⟨q₀, hq₀_pos, rfl⟩)
      (le_csInf ⟨supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀, q₀, hq₀_pos, rfl⟩ ?_)⟩
    rintro _ ⟨q, hq, rfl⟩
    by_cases heq : q = q₀
    · rw [heq]
    · exact (hstrict_min q hq heq).le
  obtain ⟨⟨hLo_n1, hLo_np, hLo_p2, hLo_c⟩, ⟨hHi_pn, hHi_c⟩⟩ := certified_qLo_and_qHi
  have hqLo_mem : (1.8482345 : ℝ) ∈ Icc q1A q2A :=
    ⟨q1A_lt.le.trans (by norm_num), by rw [q2A_def]; norm_num⟩
  have hqHi_mem : (1.8482356 : ℝ) ∈ Icc q1A q2A :=
    ⟨q1A_lt.le.trans (by norm_num), by rw [q2A_def]; norm_num⟩
  have hqLo_lt : (1.8482345 : ℝ) < q₀ := by
    by_contra! hle
    exact (not_lt_of_ge (hanti_diff.antitoneOn ⟨hq₀.1.le, hq₀.2.le⟩ hqLo_mem hle))
      (by linarith [hdiff0, hLo_np])
  have hqHi_gt : q₀ < (1.8482356 : ℝ) := by
    by_contra! hge
    exact (not_lt_of_ge (hanti_diff.antitoneOn hqHi_mem ⟨hq₀.1.le, hq₀.2.le⟩ hge))
      (by linarith [hdiff0, hHi_pn])
  have hd0_lo : (0.0026604 : ℝ) < supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ := by
    rw [hd0_eq, heq0]
    exact hLo_n1.trans (strictMonoOn_supNegA hqLo_mem ⟨hq₀.1.le, hq₀.2.le⟩ hqLo_lt)
  have hd0_hi : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ < 0.0026605 := by
    rw [hd0_eq]
    exact (strictAntiOn_supPosA hqLo_mem ⟨hq₀.1.le, hq₀.2.le⟩ hqLo_lt).trans hLo_p2
  have hc_lo : (0.043803 : ℝ) < coeffA q₀ := by
    refine hHi_c.trans ?_
    rw [coeffA_apply, coeffA_apply]
    exact div_lt_div_of_pos_left (by linarith [Real.pi_gt_three])
      (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.pi_gt_three]) (by linarith))
  have hc_hi : coeffA q₀ < 0.043804 := by
    refine lt_trans ?_ hLo_c
    rw [coeffA_apply, coeffA_apply]
    exact div_lt_div_of_pos_left (by linarith [Real.pi_gt_three])
      (Real.rpow_pos_of_pos Real.pi_pos _)
      (Real.rpow_lt_rpow_of_exponent_lt (by linarith [Real.pi_gt_three]) (by linarith))
  refine ⟨q₀, hq₀,
    ⟨m₁, hm₁, m₂, hm₂, hm_lt, (hlmax m₁ hm₁).mpr rfl, (hlmin m₂ hm₂).mpr rfl,
      by rw [habs_m1, habs_m2, heq0], by rw [hd0_eq, habs_m1]⟩,
    fun q hq y₁ hy₁ y₂ hy₂ hmax hmin habs ↦ ?_,
    hminimax, hstrict_min, ⟨by linarith, by linarith⟩, ⟨hd0_lo, hd0_hi⟩, ⟨hc_lo, hc_hi⟩⟩
  obtain ⟨z₁, hz₁, z₂, hz₂, _, _, _, _, hz₁_pos, hz₂_neg, hz_gmax, hz_gmin, _,
    hz_lmax, hz_lmin⟩ := statementA_part_iv hq
  rw [(hz_lmax y₁ hy₁).mp hmax, (hz_lmin y₂ hy₂).mp hmin, abs_of_pos hz₁_pos,
    abs_of_neg hz₂_neg] at habs
  have hpq := supPosA_eq_of_max hz₁ fun x hx ↦
    if h : x = z₁ then h ▸ le_rfl else (hz_gmax x hx h).le
  have hnq := supNegA_eq_of_min hz₂ fun x hx ↦
    if h : x = z₂ then h ▸ le_rfl else (hz_gmin x hx h).le
  exact hdiff_uniq q ⟨hq.1.le, hq.2.le⟩ (sub_eq_zero.mpr (by linarith))

/-- Existence and uniqueness of the equioscillation parameter `q₀ ∈ (q1A, q2A)` for
`jordanPhiA` on `(0, π / 2)`. -/
theorem existsUnique_equioscillation_jordanPhiA :
    ∃! q₀ ∈ Ioo q1A q2A,
      ∃ m₁ ∈ Ioo 0 (Real.pi / 2), ∃ m₂ ∈ Ioo 0 (Real.pi / 2),
        IsLocalMax (jordanPhiA q₀) m₁ ∧ IsLocalMin (jordanPhiA q₀) m₂ ∧
        |jordanPhiA q₀ m₁| = |jordanPhiA q₀ m₂| := by
  obtain ⟨q₀, hq₀, ⟨m₁, hm₁, m₂, hm₂, _, hlmax, hlmin, habs, _⟩, huniq, _⟩ := statementA_part_v
  refine ⟨q₀, ⟨hq₀, m₁, hm₁, m₂, hm₂, hlmax, hlmin, habs⟩, ?_⟩
  rintro q ⟨hq, y₁, hy₁, y₂, hy₂, hmax, hmin, heq⟩
  exact huniq q hq y₁ hy₁ y₂ hy₂ hmax hmin heq

/-- Existence and uniqueness of the minimax approximant of `jordanPhiA` over `(0, ∞)` on
`(0, π / 2)`. -/
theorem existsUnique_minimax_jordanPhiA :
    ∃! q₀ ∈ Ioi 0, IsMinimaxApproximantOn jordanPhiA (Ioi 0) (Ioo 0 (Real.pi / 2)) q₀ := by
  obtain ⟨q₀, hq₀, _, _, hmin₀, hstrict, _⟩ := statementA_part_v
  have hq₀_pos : q₀ ∈ Ioi (0 : ℝ) := q1A_pos.trans hq₀.1
  refine ⟨q₀, ⟨hq₀_pos, hmin₀⟩, ?_⟩
  rintro q' ⟨hq'_pos, hmin'⟩
  by_contra hne
  have hlt : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ <
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q' := hstrict q' hq'_pos hne
  have hle : supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q' ≤
      supAbsError jordanPhiA (Ioo 0 (Real.pi / 2)) q₀ := by
    rw [← ((isMinimaxApproximantOn_iff Ioo_pi_div_two_nonempty).mp hmin').2.2]
    exact csInf_le bddBelow_supAbsError_jordanPhiA ⟨q₀, hq₀_pos, rfl⟩
  linarith

end Papers.arxiv_2403_19693
