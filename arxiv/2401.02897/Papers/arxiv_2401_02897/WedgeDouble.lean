module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.WedgeDoubleBase

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Claim 3.4: Double-Wedge Red-Blue Boundary Adjustment

This module proves Claim 3.4 (`main.tex:436-443`) of *Robust Bichromatic Classification using
Two Lines* (`arXiv:2401.02897`), including full resolution of parallel red-blue pairs into
strictly non-parallel double wedges.

## Main results

- `claim_lines_on_points_double` (Claim 3.4, `main.tex:436-443`): every double wedge with at
  least one correctly classified point of each color can be adjusted to a double wedge whose
  two bounding lines each pass through a red and a blue point without increasing the outlier set.
-/

public section

namespace Papers.arxiv_2401_02897

/-! ### Section 1: Envelope Walk and Parallel-Pair Resolution for Claim 3.4 -/

/-- Unified envelope walk (`σy ∈ {1, -1}`): walks along the blue boundary of
`{ q | (∀ b ∈ B_set, 0 ≤ σy * (q.2 - b*(q.1))) ∧ (∀ r ∈ R_opp, 0 ≤ σy * (r*(q.1) - q.2)) ∧
       (∀ r ∈ R_same, 0 ≤ σy * (q.2 - r*(q.1))) }`
in `x`-direction `s ∈ {1, -1}` starting from `(v_cur, b_cur)`. Either finds a red-blue vertex
`w = dualIntersect bStar rStar` in the polygon with `w.1 ≠ x₀`, OR terminates at an unbounded
blue ray `b_end ∈ B_set` whose potential `σy * s * b_end.1` dominates `B_set` and separates
`R_opp` from `R_same`. -/
private lemma env_walk {B R B_set R_opp R_same : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R)
    (hBs : B_set ⊆ B) (hRo : R_opp ⊆ R) (hRs : R_same ⊆ R)
    (x₀ s σy : ℝ) (hs : s = 1 ∨ s = -1) (hσy : σy = 1 ∨ σy = -1) :
    ∀ (k : ℕ) (b_cur : ℝ × ℝ) (v_cur : ℝ × ℝ),
      b_cur ∈ B_set →
      (B_set.filter (fun b ↦ decProp (σy * s * b_cur.1 < σy * s * b.1))).card ≤ k →
      0 ≤ s * (v_cur.1 - x₀) →
      dualEval b_cur v_cur.1 = v_cur.2 →
      (∀ b ∈ B_set, 0 ≤ σy * (v_cur.2 - dualEval b v_cur.1)) →
      (∀ r ∈ R_opp, 0 ≤ σy * (dualEval r v_cur.1 - v_cur.2)) →
      (∀ r ∈ R_same, 0 ≤ σy * (v_cur.2 - dualEval r v_cur.1)) →
      (0 < s * (v_cur.1 - x₀) ∨
        ((∀ b ∈ B_set, σy * s * b_cur.1 < σy * s * b.1 →
            0 < σy * (v_cur.2 - dualEval b v_cur.1)) ∧
         (∀ r ∈ R_opp, σy * s * r.1 < σy * s * b_cur.1 →
            0 < σy * (dualEval r v_cur.1 - v_cur.2)) ∧
         (∀ r ∈ R_same, σy * s * b_cur.1 < σy * s * r.1 →
            0 < σy * (v_cur.2 - dualEval r v_cur.1)))) →
      (∃ bStar ∈ B_set, ∃ rStar ∈ R_opp ∪ R_same,
        let w := dualIntersect bStar rStar
        w.1 ≠ x₀ ∧
        (∀ b ∈ B_set, 0 ≤ σy * (w.2 - dualEval b w.1)) ∧
        (∀ r ∈ R_opp, 0 ≤ σy * (dualEval r w.1 - w.2)) ∧
        (∀ r ∈ R_same, 0 ≤ σy * (w.2 - dualEval r w.1))) ∨
      (∃ b_end ∈ B_set,
        (∀ b ∈ B_set, σy * s * b.1 ≤ σy * s * b_end.1) ∧
        (∀ r ∈ R_opp, σy * s * b_end.1 < σy * s * r.1) ∧
        (∀ r ∈ R_same, σy * s * r.1 < σy * s * b_end.1)) := by
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hσs_ne : σy * s ≠ 0 := by rcases hs with rfl | rfl <;> rcases hσy with rfl | rfl <;> norm_num
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro b_cur v_cur hb_cur hcard hx_ge hcur_on hB_ge hRo_ge hRs_ge hstart
    let badB := B_set.filter (fun b ↦ decProp (σy * s * b_cur.1 < σy * s * b.1))
    let badRo := R_opp.filter (fun r ↦ decProp (σy * s * r.1 < σy * s * b_cur.1))
    let badRs := R_same.filter (fun r ↦ decProp (σy * s * b_cur.1 < σy * s * r.1))
    let cand := badB ∪ (badRo ∪ badRs)
    by_cases hcand : cand.Nonempty
    · let tOf (p : ℝ × ℝ) : ℝ := s * ((dualIntersect b_cur p).1 - v_cur.1)
      let ts := cand.image tOf
      obtain ⟨pStar, hpStar_mem, hpStar_eq⟩ :=
        Finset.mem_image.mp (Finset.min'_mem ts (hcand.image _))
      set tMin := ts.min' (hcand.image _)
      have ht_eq : tMin = tOf pStar := hpStar_eq.symm
      have hstep_val : ∀ (p : ℝ × ℝ) (t : ℝ),
          σy * (dualEval b_cur (v_cur.1 + s * t) - dualEval p (v_cur.1 + s * t)) =
            σy * (v_cur.2 - dualEval p v_cur.1) + t * (σy * s * (b_cur.1 - p.1)) := fun p t ↦ by
        rw [← hcur_on]; simp only [dualEval_eq_mul_sub]; ring
      have hp_bx : ∀ p ∈ cand, b_cur.1 ≠ p.1 := fun p hp ↦ by
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h1).2
          intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2a).2
            intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
          · have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2b).2
            intro heq; rw [heq] at hlt; exact lt_irrefl _ hlt
      have htOf_nonneg : ∀ p ∈ cand, 0 ≤ tOf p := fun p hp ↦ by
        have hbx := hp_bx p hp
        have hzero := hstep_val p (tOf p)
        have hx_at : v_cur.1 + s * tOf p = (dualIntersect b_cur p).1 := by
          simp only [tOf]; rw [← mul_assoc, hs_sq, one_mul]; ring
        rw [hx_at, dualEval_dualIntersect_left, dualEval_dualIntersect_right hbx, sub_self,
          mul_zero] at hzero
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hb := (Finset.mem_filter.mp h1).1
          have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h1).2
          have hge := hB_ge p hb; nlinarith
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · have hr := (Finset.mem_filter.mp h2a).1
            have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2a).2
            have hge := hRo_ge p hr; nlinarith
          · have hr := (Finset.mem_filter.mp h2b).1
            have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2b).2
            have hge := hRs_ge p hr; nlinarith
      have htMin_nonneg : 0 ≤ tMin := by rw [ht_eq]; exact htOf_nonneg pStar hpStar_mem
      set w := dualIntersect b_cur pStar
      have hw_x : w.1 = v_cur.1 + s * tMin := by
        rw [ht_eq]; simp only [tOf, w]; rw [← mul_assoc, hs_sq, one_mul]; ring
      have hw_y : w.2 = dualEval b_cur (v_cur.1 + s * tMin) := by
        rw [← hw_x]; exact (dualEval_dualIntersect_left b_cur pStar).symm
      have hsx_pos : 0 < s * (w.1 - x₀) := by
        have heq : s * (w.1 - x₀) = s * (v_cur.1 - x₀) + tMin := by
          rw [hw_x]
          calc s * (v_cur.1 + s * tMin - x₀)
              = s * (v_cur.1 - x₀) + (s * s) * tMin := by ring
            _ = s * (v_cur.1 - x₀) + tMin := by rw [hs_sq, one_mul]
        rw [heq]
        rcases hstart with hpos | ⟨hB_st, hRo_st, hRs_st⟩
        · linarith
        · have ht_pos : 0 < tMin := by
            rw [ht_eq]
            have hbx := hp_bx pStar hpStar_mem
            have hzero := hstep_val pStar (tOf pStar)
            have hx_at : v_cur.1 + s * tOf pStar = w.1 := by rw [← ht_eq, hw_x]
            rw [hx_at, dualEval_dualIntersect_left, dualEval_dualIntersect_right hbx, sub_self,
              mul_zero] at hzero
            rcases Finset.mem_union.mp hpStar_mem with h1 | h2
            · have hb := (Finset.mem_filter.mp h1).1
              have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h1).2
              have hst := hB_st pStar hb hlt; nlinarith
            · rcases Finset.mem_union.mp h2 with h2a | h2b
              · have hr := (Finset.mem_filter.mp h2a).1
                have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2a).2
                have hst := hRo_st pStar hr hlt; nlinarith
              · have hr := (Finset.mem_filter.mp h2b).1
                have hlt := (decProp_eq_true _).mp (Finset.mem_filter.mp h2b).2
                have hst := hRs_st pStar hr hlt; nlinarith
          linarith
      have hwB : ∀ b ∈ B_set, 0 ≤ σy * (w.2 - dualEval b w.1) := fun b hb ↦ by
        rw [hw_y, hw_x, hstep_val b tMin]
        by_cases hlt : σy * s * b_cur.1 < σy * s * b.1
        · have hmem : b ∈ cand := Finset.mem_union_left _ (by simp [badB, hb, hlt])
          have htle : tMin ≤ tOf b := Finset.min'_le ts _ (Finset.mem_image.mpr ⟨b, hmem, rfl⟩)
          have hbx := hp_bx b hmem
          have hzero := hstep_val b (tOf b)
          have hx_at : v_cur.1 + s * tOf b = (dualIntersect b_cur b).1 := by
            simp only [tOf]; rw [← mul_assoc, hs_sq, one_mul]; ring
          rw [hx_at, dualEval_dualIntersect_left, dualEval_dualIntersect_right hbx, sub_self,
            mul_zero] at hzero
          nlinarith
        · push Not at hlt; nlinarith [hB_ge b hb, htMin_nonneg]
      have hwRo : ∀ r ∈ R_opp, 0 ≤ σy * (dualEval r w.1 - w.2) := fun r hr ↦ by
        rw [hw_y, hw_x]
        have hneg : σy * (dualEval r (v_cur.1 + s * tMin) - dualEval b_cur (v_cur.1 + s * tMin)) =
            σy * (dualEval r v_cur.1 - v_cur.2) + tMin * (σy * s * (r.1 - b_cur.1)) := by
          have := hstep_val r tMin; linarith
        rw [hneg]
        by_cases hlt : σy * s * r.1 < σy * s * b_cur.1
        · have hmem : r ∈ cand :=
            Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [badRo, hr, hlt]))
          have htle : tMin ≤ tOf r := Finset.min'_le ts _ (Finset.mem_image.mpr ⟨r, hmem, rfl⟩)
          have hbx := hp_bx r hmem
          have hzero := hstep_val r (tOf r)
          have hx_at : v_cur.1 + s * tOf r = (dualIntersect b_cur r).1 := by
            simp only [tOf]; rw [← mul_assoc, hs_sq, one_mul]; ring
          rw [hx_at, dualEval_dualIntersect_left, dualEval_dualIntersect_right hbx, sub_self,
            mul_zero] at hzero
          nlinarith
        · push Not at hlt; nlinarith [hRo_ge r hr, htMin_nonneg]
      have hwRs : ∀ r ∈ R_same, 0 ≤ σy * (w.2 - dualEval r w.1) := fun r hr ↦ by
        rw [hw_y, hw_x, hstep_val r tMin]
        by_cases hlt : σy * s * b_cur.1 < σy * s * r.1
        · have hmem : r ∈ cand :=
            Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [badRs, hr, hlt]))
          have htle : tMin ≤ tOf r := Finset.min'_le ts _ (Finset.mem_image.mpr ⟨r, hmem, rfl⟩)
          have hbx := hp_bx r hmem
          have hzero := hstep_val r (tOf r)
          have hx_at : v_cur.1 + s * tOf r = (dualIntersect b_cur r).1 := by
            simp only [tOf]; rw [← mul_assoc, hs_sq, one_mul]; ring
          rw [hx_at, dualEval_dualIntersect_left, dualEval_dualIntersect_right hbx, sub_self,
            mul_zero] at hzero
          nlinarith
        · push Not at hlt; nlinarith [hRs_ge r hr, htMin_nonneg]
      rcases Finset.mem_union.mp hpStar_mem with hBhit | hRhit
      · have hpStar_B : pStar ∈ B_set := (Finset.mem_filter.mp hBhit).1
        have hpStar_lt : σy * s * b_cur.1 < σy * s * pStar.1 :=
          (decProp_eq_true _).mp (Finset.mem_filter.mp hBhit).2
        have hssub : B_set.filter (fun b ↦ decProp (σy * s * pStar.1 < σy * s * b.1)) ⊂ badB := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨pStar, hBhit, by simp⟩
          · intro b hb
            simp only [badB, Finset.mem_filter, decProp_eq_true] at hb ⊢
            exact ⟨hb.1, lt_trans hpStar_lt hb.2⟩
        have hlt_k : (B_set.filter (fun b ↦ decProp (σy * s * pStar.1 < σy * s * b.1))).card < k :=
          lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
        exact ih _ hlt_k pStar w hpStar_B le_rfl (le_of_lt hsx_pos)
          (dualEval_dualIntersect_right (hp_bx pStar hpStar_mem))
          hwB hwRo hwRs (Or.inl hsx_pos)
      · have hrU : pStar ∈ R_opp ∪ R_same := by
          rcases Finset.mem_union.mp hRhit with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).1
        left
        refine ⟨b_cur, hb_cur, pStar, hrU, ?_, hwB, hwRo, hwRs⟩
        intro heq; rw [heq, sub_self, mul_zero] at hsx_pos; exact lt_irrefl 0 hsx_pos
    · right
      refine ⟨b_cur, hb_cur, fun b hb ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_contra hlt; push Not at hlt
        exact hcand ⟨b, Finset.mem_union_left _ (by simp [badB, hb, hlt])⟩
      · have hne : b_cur.1 ≠ r.1 :=
          hgp.distinctX b_cur (Finset.mem_union_left R (hBs hb_cur))
            r (Finset.mem_union_right B (hRo hr))
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hBs hb_cur) (h ▸ hRo hr))
        have hnot : ¬ σy * s * r.1 < σy * s * b_cur.1 := fun hlt ↦
          hcand ⟨r, Finset.mem_union_right _ (Finset.mem_union_left _ (by simp [badRo, hr, hlt]))⟩
        exact lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦
          hne (mul_left_cancel₀ hσs_ne (by linarith : (σy * s) * b_cur.1 = (σy * s) * r.1)))
      · have hne : b_cur.1 ≠ r.1 :=
          hgp.distinctX b_cur (Finset.mem_union_left R (hBs hb_cur))
            r (Finset.mem_union_right B (hRs hr))
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hBs hb_cur) (h ▸ hRs hr))
        have hnot : ¬ σy * s * b_cur.1 < σy * s * r.1 := fun hlt ↦
          hcand ⟨r, Finset.mem_union_right _ (Finset.mem_union_right _ (by simp [badRs, hr, hlt]))⟩
        exact lt_of_le_of_ne (not_lt.mp hnot) (fun h ↦
          hne (mul_left_cancel₀ hσs_ne (by linarith : (σy * s) * b_cur.1 = (σy * s) * r.1)))

/-- Resolves a parallel red-blue pair `v₁ = dualIntersect b₁ r₁`, `v₂ = dualIntersect b₂ r₂`
sharing the same slope `v₁.1 = v₂.1` (`v₂.2 < v₁.2`) into a strictly non-parallel red-blue pair
(`w₁.1 ≠ w₂.1`) preserving all classifications on `B'` and `R'`. -/
private lemma resolve_parallel_double_bowtie {B R B' R' : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB' : B' ⊆ B) (hR' : R' ⊆ R)
    {b₁ b₂ r₁ r₂ : ℝ × ℝ}
    (hb₁ : b₁ ∈ B) (hr₁ : r₁ ∈ R) (hb₂ : b₂ ∈ B) (hr₂ : r₂ ∈ R)
    (hx_eq : (dualIntersect b₁ r₁).1 = (dualIntersect b₂ r₂).1)
    (hy_lt : (dualIntersect b₂ r₂).2 < (dualIntersect b₁ r₁).2)
    (hB_ok : ∀ b ∈ B', dualProd (dualIntersect b₁ r₁) (dualIntersect b₂ r₂) b ≤ 0)
    (hR_ok : ∀ r ∈ R', 0 ≤ dualProd (dualIntersect b₁ r₁) (dualIntersect b₂ r₂) r) :
    ∃ bA ∈ B, ∃ rA ∈ R, ∃ bB ∈ B, ∃ rB ∈ R, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (dualIntersect bA rA).1 ≠ (dualIntersect bB rB).1 ∧
      (∀ b ∈ B', σ * dualProd (dualIntersect bA rA) (dualIntersect bB rB) b ≤ 0) ∧
      (∀ r ∈ R', 0 ≤ σ * dualProd (dualIntersect bA rA) (dualIntersect bB rB) r) := by
  set v₁ := dualIntersect b₁ r₁
  set v₂ := dualIntersect b₂ r₂
  set x₀ := v₁.1
  have hv2_x : v₂.1 = x₀ := hx_eq.symm
  have hbr1_x : b₁.1 ≠ r₁.1 :=
    hgp.distinctX b₁ (Finset.mem_union_left R hb₁) r₁ (Finset.mem_union_right B hr₁)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₁ (h ▸ hr₁))
  have hbr2_x : b₂.1 ≠ r₂.1 :=
    hgp.distinctX b₂ (Finset.mem_union_left R hb₂) r₂ (Finset.mem_union_right B hr₂)
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hr₂))
  have hv1_b1 : dualEval b₁ x₀ = v₁.2 := dualEval_dualIntersect_left b₁ r₁
  have hv1_r1 : dualEval r₁ x₀ = v₁.2 := dualEval_dualIntersect_right hbr1_x
  have hv2_b2 : dualEval b₂ x₀ = v₂.2 := by rw [← hv2_x]; exact dualEval_dualIntersect_left b₂ r₂
  have hv2_r2 : dualEval r₂ x₀ = v₂.2 := by rw [← hv2_x]; exact dualEval_dualIntersect_right hbr2_x
  have hB_band : ∀ b ∈ B', v₂.2 ≤ dualEval b x₀ ∧ dualEval b x₀ ≤ v₁.2 := fun b hb ↦ by
    have h := hB_ok b hb; simp only [dualProd_eq_mul] at h; rw [hv2_x] at h
    constructor <;> by_contra hlt <;> push Not at hlt <;> nlinarith
  have hR_out : ∀ r ∈ R', dualEval r x₀ ≤ v₂.2 ∨ v₁.2 ≤ dualEval r x₀ := fun r hr ↦ by
    have h := hR_ok r hr; simp only [dualProd_eq_mul] at h; rw [hv2_x] at h
    by_contra hnot; push Not at hnot; nlinarith
  -- Include `r₂` in `R₁_dn` and `r₁` in `R₂_up` so the envelope walks automatically check them!
  let B₁ := B'.filter (fun b ↦ decProp (b ≠ b₂)) ∪ {b₁}
  let B₂ := B'.filter (fun b ↦ decProp (b ≠ b₁)) ∪ {b₂}
  let R_up := R'.filter (fun r ↦ decProp (v₁.2 ≤ dualEval r x₀))
  let R_dn := R'.filter (fun r ↦ decProp (dualEval r x₀ ≤ v₂.2))
  let R₁_up := R_up ∪ {r₁}
  let R₁_dn := R_dn ∪ {r₂}
  let R₂_dn := R_dn ∪ {r₂}
  let R₂_up := R_up ∪ {r₁}
  have hB₁_sub : B₁ ⊆ B := by
    intro b hb; rcases Finset.mem_union.mp hb with h | h
    · exact hB' (Finset.mem_filter.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hb₁
  have hB₂_sub : B₂ ⊆ B := by
    intro b hb; rcases Finset.mem_union.mp hb with h | h
    · exact hB' (Finset.mem_filter.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hb₂
  have hRu_sub : R₁_up ⊆ R := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hR' (Finset.mem_filter.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hr₁
  have hRd_sub : R₁_dn ⊆ R := by
    intro r hr; rcases Finset.mem_union.mp hr with h | h
    · exact hR' (Finset.mem_filter.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hr₂
  have hnot_v1 : ∀ p ∈ B ∪ R, p ≠ b₁ → p ≠ r₁ → dualEval p x₀ ≠ v₁.2 := fun p hp hp1 hp2 hz ↦
    hgp.not_three_dual_concurrent (Finset.mem_union_left R hb₁) (Finset.mem_union_right B hr₁) hp
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₁ (h ▸ hr₁)) hp1.symm hp2.symm v₁
      ⟨hv1_b1, hv1_r1, hz⟩
  have hnot_v2 : ∀ p ∈ B ∪ R, p ≠ b₂ → p ≠ r₂ → dualEval p x₀ ≠ v₂.2 := fun p hp hp1 hp2 hz ↦
    hgp.not_three_dual_concurrent (Finset.mem_union_left R hb₂) (Finset.mem_union_right B hr₂) hp
      (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hr₂)) hp1.symm hp2.symm v₂
      ⟨by rw [hv2_x]; exact hv2_b2, by rw [hv2_x]; exact hv2_r2, by rw [hv2_x]; exact hz⟩
  let s₁ : ℝ := if b₁.1 < r₁.1 then 1 else -1
  have hs₁ : s₁ = 1 ∨ s₁ = -1 := by dsimp only [s₁]; split_ifs <;> simp
  have hs₁_lt : s₁ * b₁.1 < s₁ * r₁.1 := by
    dsimp only [s₁]; split_ifs with hlt
    · linarith
    · have : r₁.1 < b₁.1 := lt_of_le_of_ne (not_lt.mp hlt) hbr1_x.symm; linarith
  have hwalk1 := env_walk hgp hB₁_sub hRu_sub hRd_sub x₀ s₁ 1 hs₁ (Or.inl rfl)
    B₁.card b₁ v₁ (Finset.mem_union_right _ (by simp))
    (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [x₀]) hv1_b1
    (fun b hb ↦ by
      rw [one_mul]; rcases Finset.mem_union.mp hb with h | h
      · linarith [(hB_band b (Finset.mem_filter.mp h).1).2]
      · rw [Finset.mem_singleton.mp h, hv1_b1, sub_self])
    (fun r hr ↦ by
      rw [one_mul]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv1_r1, sub_self])
    (fun r hr ↦ by
      rw [one_mul]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv2_r2]; linarith)
    (Or.inr ⟨fun b hb hlt ↦ by
      rw [one_mul]
      have hne_b1 : b ≠ b₁ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hne_r1 : b ≠ r₁ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB₁_sub hb) (h ▸ hr₁)
      have hle : dualEval b x₀ ≤ v₁.2 := by
        rcases Finset.mem_union.mp hb with h | h
        · exact (hB_band b (Finset.mem_filter.mp h).1).2
        · exfalso; exact hne_b1 (Finset.mem_singleton.mp h)
      have hne := hnot_v1 b (Finset.mem_union_left R (hB₁_sub hb)) hne_b1 hne_r1
      linarith [lt_of_le_of_ne hle hne],
     fun r hr hlt ↦ by
      rw [one_mul]
      have hne_r1 : r ≠ r₁ := fun h ↦ by rw [h] at hlt; simp only [one_mul] at hlt; linarith
      have hne_b1 : r ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₁ (h ▸ hRu_sub hr)
      have hge : v₁.2 ≤ dualEval r x₀ := by
        rcases Finset.mem_union.mp hr with h | h
        · exact (decProp_eq_true _).mp (Finset.mem_filter.mp h).2
        · exfalso; exact hne_r1 (Finset.mem_singleton.mp h)
      have hne := (hnot_v1 r (Finset.mem_union_right B (hRu_sub hr)) hne_b1 hne_r1).symm
      linarith [lt_of_le_of_ne hge hne],
     fun r hr _ ↦ by
      rw [one_mul]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv2_r2]; linarith⟩)
  rcases hwalk1 with ⟨bA, hbA, rA, hrA, hw_ne, hwB, hwRu, hwRd⟩ | ⟨bEnd1, hbEnd1, hE1_B, hE1_Ru,
    hE1_Rd⟩
  · have hrA_R : rA ∈ R := by
      rcases Finset.mem_union.mp hrA with h | h
      · exact hRu_sub h
      · exact hRd_sub h
    refine ⟨bA, hB₁_sub hbA, rA, hrA_R, b₂, hb₂, r₂, hr₂, 1, Or.inl rfl,
      by rw [hv2_x]; exact hw_ne, ?_, ?_⟩
    · intro b hb
      rw [one_mul]; simp only [dualProd_eq_mul]; rw [hv2_x]
      by_cases hb_eq : b = b₂
      · rw [hb_eq, hv2_b2, sub_self, mul_zero]
      · have hbm : b ∈ B₁ := Finset.mem_union_left _ (by simp [hb, hb_eq])
        have h1 : 0 ≤ (dualIntersect bA rA).2 - dualEval b (dualIntersect bA rA).1 := by
          simpa using hwB b hbm
        have hlt_b : v₂.2 < dualEval b x₀ :=
          lt_of_le_of_ne (hB_band b hb).1
            (hnot_v2 b (Finset.mem_union_left R (hB' hb)) hb_eq
              (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb) (h ▸ hr₂))).symm
        nlinarith
    · intro r hr
      rw [one_mul]; simp only [dualProd_eq_mul]; rw [hv2_x]
      by_cases hr_eq : r = r₂
      · rw [hr_eq, hv2_r2, sub_self, mul_zero]
      · rcases hR_out r hr with hdn | hup
        · have hrm : r ∈ R₁_dn := Finset.mem_union_left _ (by simp [R_dn, hr, hdn])
          have h1 : 0 ≤ (dualIntersect bA rA).2 - dualEval r (dualIntersect bA rA).1 := by
            simpa using hwRd r hrm
          have hlt_r : dualEval r x₀ < v₂.2 :=
            lt_of_le_of_ne hdn
              (hnot_v2 r (Finset.mem_union_right B (hR' hr))
                (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hR' hr)) hr_eq)
          nlinarith
        · have hrm : r ∈ R₁_up := Finset.mem_union_left _ (by simp [R_up, hr, hup])
          have h1 : 0 ≤ dualEval r (dualIntersect bA rA).1 - (dualIntersect bA rA).2 := by
            simpa using hwRu r hrm
          nlinarith
  let s₂ : ℝ := if r₂.1 < b₂.1 then 1 else -1
  have hs₂ : s₂ = 1 ∨ s₂ = -1 := by dsimp only [s₂]; split_ifs <;> simp
  have hs₂_lt : (-1) * s₂ * b₂.1 < (-1) * s₂ * r₂.1 := by
    dsimp only [s₂]; split_ifs with hlt
    · linarith
    · have : b₂.1 < r₂.1 := lt_of_le_of_ne (not_lt.mp hlt) hbr2_x; linarith
  have hwalk2 := env_walk hgp hB₂_sub hRd_sub hRu_sub x₀ s₂ (-1) hs₂ (Or.inr rfl)
    B₂.card b₂ v₂ (Finset.mem_union_right _ (by simp))
    (Finset.card_le_card (Finset.filter_subset _ _)) (by simp [hv2_x])
    (by rw [hv2_x]; exact hv2_b2)
    (fun b hb ↦ by
      rw [hv2_x]; rcases Finset.mem_union.mp hb with h | h
      · linarith [(hB_band b (Finset.mem_filter.mp h).1).1]
      · rw [Finset.mem_singleton.mp h, hv2_b2]; linarith)
    (fun r hr ↦ by
      rw [hv2_x]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv2_r2]; linarith)
    (fun r hr ↦ by
      rw [hv2_x]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv1_r1]; linarith)
    (Or.inr ⟨fun b hb hlt ↦ by
      rw [hv2_x]
      have hne_b2 : b ≠ b₂ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
      have hne_r2 : b ≠ r₂ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB₂_sub hb) (h ▸ hr₂)
      have hge : v₂.2 ≤ dualEval b x₀ := by
        rcases Finset.mem_union.mp hb with h | h
        · exact (hB_band b (Finset.mem_filter.mp h).1).1
        · exfalso; exact hne_b2 (Finset.mem_singleton.mp h)
      have hne := (hnot_v2 b (Finset.mem_union_left R (hB₂_sub hb)) hne_b2 hne_r2).symm
      linarith [lt_of_le_of_ne hge hne],
     fun r hr hlt ↦ by
      rw [hv2_x]
      have hne_r2 : r ≠ r₂ := fun h ↦ by rw [h] at hlt; linarith
      have hne_b2 : r ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hRd_sub hr)
      have hle : dualEval r x₀ ≤ v₂.2 := by
        rcases Finset.mem_union.mp hr with h | h
        · exact (decProp_eq_true _).mp (Finset.mem_filter.mp h).2
        · exfalso; exact hne_r2 (Finset.mem_singleton.mp h)
      have hne := hnot_v2 r (Finset.mem_union_right B (hRd_sub hr)) hne_b2 hne_r2
      linarith [lt_of_le_of_ne hle hne],
     fun r hr _ ↦ by
      rw [hv2_x]; rcases Finset.mem_union.mp hr with h | h
      · linarith [(decProp_eq_true _).mp (Finset.mem_filter.mp h).2]
      · rw [Finset.mem_singleton.mp h, hv1_r1]; linarith⟩)
  rcases hwalk2 with ⟨bB, hbB, rB, hrB, hw_ne, hwB, hwRd, hwRu⟩ | ⟨bEnd2, hbEnd2, hE2_B, hE2_Rd,
    hE2_Ru⟩
  · have hrB_R : rB ∈ R := by
      rcases Finset.mem_union.mp hrB with h | h
      · exact hRd_sub h
      · exact hRu_sub h
    refine ⟨b₁, hb₁, r₁, hr₁, bB, hB₂_sub hbB, rB, hrB_R, 1, Or.inl rfl, hw_ne.symm, ?_, ?_⟩
    · intro b hb
      rw [one_mul]; simp only [dualProd_eq_mul]
      by_cases hb_eq : b = b₁
      · rw [hb_eq, hv1_b1, sub_self, zero_mul]
      · have hbm : b ∈ B₂ := Finset.mem_union_left _ (by simp [hb, hb_eq])
        have h1 : (dualIntersect bB rB).2 - dualEval b (dualIntersect bB rB).1 ≤ 0 := by
          linarith [hwB b hbm]
        have hlt_b : dualEval b x₀ < v₁.2 :=
          lt_of_le_of_ne (hB_band b hb).2
            (hnot_v1 b (Finset.mem_union_left R (hB' hb)) hb_eq
              (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb) (h ▸ hr₁)))
        nlinarith
    · intro r hr
      rw [one_mul]; simp only [dualProd_eq_mul]
      by_cases hr_eq : r = r₁
      · rw [hr_eq, hv1_r1, sub_self, zero_mul]
      · rcases hR_out r hr with hdn | hup
        · have hrm : r ∈ R₂_dn := Finset.mem_union_left _ (by simp [R_dn, hr, hdn])
          have h1 : 0 ≤ (dualIntersect bB rB).2 - dualEval r (dualIntersect bB rB).1 := by
            linarith [hwRd r hrm]
          nlinarith
        · have hrm : r ∈ R₂_up := Finset.mem_union_left _ (by simp [R_up, hr, hup])
          have h1 : (dualIntersect bB rB).2 - dualEval r (dualIntersect bB rB).1 ≤ 0 := by
            linarith [hwRu r hrm]
          have hlt_r : v₁.2 < dualEval r x₀ :=
            lt_of_le_of_ne hup
              (hnot_v1 r (Finset.mem_union_right B (hR' hr))
                (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₁ (h ▸ hR' hr)) hr_eq).symm
          nlinarith
  -- Both rays escaped! Note `r₁ ∈ R₁_up = R₂_up` and `r₂ ∈ R₁_dn = R₂_dn`!
  simp only [one_mul, neg_mul, neg_lt_neg_iff,
    neg_le_neg_iff] at hE1_B hE1_Ru hE1_Rd hE2_B hE2_Rd hE2_Ru
  have hr1_u : r₁ ∈ R₁_up := Finset.mem_union_right _ (by simp)
  have hr2_d : r₂ ∈ R₁_dn := Finset.mem_union_right _ (by simp)
  have hb1_1 : b₁ ∈ B₁ := Finset.mem_union_right _ (by simp)
  have hb2_2 : b₂ ∈ B₂ := Finset.mem_union_right _ (by simp)
  -- `s₁ ≠ s₂` is immediately impossible!
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hneg : s₂ = -s₁ := by
      rcases hs₁ with h1 | h1
      · rcases hs₂ with h2 | h2
        · exfalso; exact hne (h1.trans h2.symm)
        · rw [h1, h2]
      · rcases hs₂ with h2 | h2
        · rw [h1, h2]; norm_num
        · exfalso; exact hne (h1.trans h2.symm)
    have h1 := hE1_Ru r₁ hr1_u
    have h2 := hE1_Rd r₂ hr2_d
    have h3 := hE2_Ru r₁ hr1_u
    have h4 := hE2_Rd r₂ hr2_d
    rw [hneg] at h3 h4
    linarith
  -- Now `s₁ = s₂`! Every `b ∈ B₂` has `s₁ * r_dn.1 < s₁ * bEnd2.1 ≤ s₁ * b.1` and every `r_up` has
  -- `s₁ * bEnd2.1 < s₁ * r_up.1` AND `s₁ * bEnd1.1 < s₁ * r_up.1`, while every `r_dn` has
  -- `s₁ * r_dn.1 < s₁ * bEnd1.1` AND `s₁ * r_dn.1 < s₁ * bEnd2.1`!
  rw [← hs_eq] at hE2_B hE2_Rd hE2_Ru
  -- Check the 4-point base case (`∀ b ∈ B', b = b₁ ∨ b = b₂` AND `∀ r ∈ R', r = r₁ ∨ r = r₂`)!
  by_cases hbase4 : (∀ b ∈ B', b = b₁ ∨ b = b₂) ∧ (∀ r ∈ R', r = r₁ ∨ r = r₂)
  · -- Pair `v₁` with `w := dualIntersect b₁ r₂` as an HOURGLASS (`σ = -1`)!
    have hlt1 : s₁ * r₂.1 < s₁ * b₁.1 := by
      -- Since `b₁ ∈ B₁`, wait: is `s₁ * r₂.1 < s₁ * b₁.1`?
      -- Wait: `hE1_Rd r₂` gives `s₁ * r₂.1 < s₁ * bEnd1.1`, AND in `hbase4`, `B₁ ⊆ {b₁}` so `bEnd1
      -- = b₁`!
      have hbEnd1_eq : bEnd1 = b₁ := by
        rcases Finset.mem_union.mp hbEnd1 with h | h
        · have hf := Finset.mem_filter.mp h
          rcases hbase4.1 bEnd1 hf.1 with rfl | h2
          · rfl
          · exfalso; exact ((decProp_eq_true _).mp hf.2) h2
        · exact Finset.mem_singleton.mp h
      rw [← hbEnd1_eq]; exact hE1_Rd r₂ hr2_d
    have hlt2 : s₁ * r₂.1 < s₁ * b₂.1 := by
      have hbEnd2_eq : bEnd2 = b₂ := by
        rcases Finset.mem_union.mp hbEnd2 with h | h
        · have hf := Finset.mem_filter.mp h
          rcases hbase4.1 bEnd2 hf.1 with h1 | rfl
          · exfalso; exact ((decProp_eq_true _).mp hf.2) h1
          · rfl
        · exact Finset.mem_singleton.mp h
      rw [← hbEnd2_eq]; exact hE2_Rd r₂ hr2_d
    have hbr12_x : b₁.1 ≠ r₂.1 := fun h ↦ by rw [h] at hlt1; exact lt_irrefl _ hlt1
    set w := dualIntersect b₁ r₂
    have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with h1 | h1 <;> (rw [h1]; norm_num)
    -- `(b₁.1 - r₂.1) * (w.1 - x₀) = v₂.2 - v₁.2 < 0` ⇒ `s₁ * (w.1 - x₀) < 0`!
    have hwx_neg : s₁ * (w.1 - x₀) < 0 := by
      have hid : (b₁.1 - r₂.1) * (w.1 - x₀) = v₂.2 - v₁.2 := by
        have h1 := dualEval_dualIntersect_left b₁ r₂
        have h2 := dualEval_dualIntersect_right hbr12_x
        simp only [dualEval_eq_mul_sub] at h1 h2 hv1_b1 hv2_r2; linarith
      have hmul : (s₁ * (b₁.1 - r₂.1)) * (s₁ * (w.1 - x₀)) = v₂.2 - v₁.2 := by
        calc (s₁ * (b₁.1 - r₂.1)) * (s₁ * (w.1 - x₀))
            = (s₁ * s₁) * ((b₁.1 - r₂.1) * (w.1 - x₀)) := by ring
          _ = v₂.2 - v₁.2 := by rw [hs₁_sq, one_mul, hid]
      nlinarith
    refine ⟨b₁, hb₁, r₁, hr₁, b₁, hb₁, r₂, hr₂, -1, Or.inr rfl, ?_, ?_, ?_⟩
    · intro heq
      have hx' : w.1 = x₀ := heq.symm
      rw [hx', sub_self, mul_zero] at hwx_neg; exact lt_irrefl 0 hwx_neg
    · intro b hb
      rcases hbase4.1 b hb with hb_eq | hb_eq
      · rw [hb_eq]; simp only [dualProd_eq_mul]; rw [hv1_b1, sub_self, zero_mul, mul_zero]
      · rw [hb_eq]
        -- Check `dualProd v₁ w b₂ ≥ 0`:
        -- `v₁.2 - b₂*(x₀) = v₁.2 - v₂.2 > 0`, and `w.2 - b₂*(w.1) = (r₂.1 - b₂.1)*(w.1 - x₀) > 0`.
        have hw_b2 : w.2 - dualEval b₂ w.1 = (r₂.1 - b₂.1) * (w.1 - x₀) := by
          have h2 := dualEval_dualIntersect_right hbr12_x
          simp only [dualEval_eq_mul_sub] at h2 hv2_r2 hv2_b2 ⊢; linarith
        have hpos_w : 0 < w.2 - dualEval b₂ w.1 := by
          have hmul : (s₁ * (r₂.1 - b₂.1)) * (s₁ * (w.1 - x₀)) = (r₂.1 - b₂.1) * (w.1 - x₀) := by
            calc _ = (s₁ * s₁) * ((r₂.1 - b₂.1) * (w.1 - x₀)) := by ring
              _ = _ := by rw [hs₁_sq, one_mul]
          rw [hw_b2, ← hmul]; nlinarith
        simp only [dualProd_eq_mul]; rw [hv2_b2]; nlinarith
    · intro r hr
      rcases hbase4.2 r hr with hr_eq | hr_eq
      · rw [hr_eq]; simp only [dualProd_eq_mul]; rw [hv1_r1, sub_self, zero_mul, mul_zero]
      · rw [hr_eq]; simp only [dualProd_eq_mul]
        rw [dualEval_dualIntersect_right hbr12_x, sub_self, mul_zero, mul_zero]
  · -- Otherwise `∃ b ∈ B', b ≠ b₁ ∧ b ≠ b₂` OR `∃ r ∈ R', r ≠ r₁ ∧ r ≠ r₂`!
    -- Apply `simplex_pivot_rb_vertex` to `Q ⊆ P₂_opp` (fixing `v₁`, `σ = -1`, hourglass)!
    let B₂' := B₂
    let R₂_dn' := R_dn ∪ {r₂}
    let R₂_up' := R_up.filter (fun r ↦ decProp (r ≠ r₁))
    let R₂' := R₂_dn' ∪ R₂_up'
    have hR₂'_sub : R₂' ⊆ R := by
      intro r hr; rcases Finset.mem_union.mp hr with h | h
      · exact hRd_sub h
      · exact hR' (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    -- Signs for `Q = P₂_opp`:
    -- For `b ∈ B₂'`: `y ≥ b*(x)`, i.e. `cB b = 1`.
    -- For `r ∈ R₂_dn'`: `y ≤ r*(x)`, i.e. `cR r = -1`.
    -- For `r ∈ R₂_up'`: `y ≥ r*(x)`, i.e. `cR r = 1`.
    let cB : ℝ × ℝ → ℝ := fun _ ↦ 1
    let cR : ℝ × ℝ → ℝ := fun r ↦ if decProp (r ∈ R₂_dn') then -1 else 1
    have hdisj_ud : Disjoint R₂_dn' R₂_up' := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      have hle : dualEval r x₀ ≤ v₂.2 := by
        rcases Finset.mem_union.mp hr1 with h | h
        · exact (decProp_eq_true _).mp (Finset.mem_filter.mp h).2
        · rw [Finset.mem_singleton.mp h, hv2_r2]
      have hge : v₁.2 ≤ dualEval r x₀ :=
        (decProp_eq_true _).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2
      linarith
    -- Pick `r_max_dn ∈ R₂_dn'` maximizing `s₁ * r.1`!
    have hRdn_ne : R₂_dn'.Nonempty := ⟨r₂, Finset.mem_union_right _ (by simp)⟩
    let rMax_vals := R₂_dn'.image (fun r ↦ s₁ * r.1)
    obtain ⟨r_dn, hr_dn, hr_dn_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem rMax_vals (hRdn_ne.image _))
    have hr_dn_max : ∀ r ∈ R₂_dn', s₁ * r.1 ≤ s₁ * r_dn.1 := fun r hr ↦ by
      have := Finset.le_max' rMax_vals _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
      rw [← hr_dn_eq] at this; exact this
    -- Key slope ordering: `∀ r ∈ R₂_dn', s₁ * r.1 < s₁ * bEnd2.1 ≤ s₁ * b.1` (for all `b ∈ B₂'`)
    -- AND `∀ r ∈ R₂_up', s₁ * bEnd2.1 < s₁ * r.1`!
    -- Therefore, at `x_far := x₀ - s₁ * T` for HUGE `T > 0`, `r_dn*(x_far)` is strictly ABOVE
    -- every `b*(x_far)` (`b ∈ B₂'`) and every `r_up*(x_far)` (`r_up ∈ R₂_up'`), and `≤ r*(x_far)`
    -- for every `r ∈ R₂_dn'`!
    have hs₁_sq : s₁ * s₁ = 1 := by rcases hs₁ with h1 | h1 <;> (rw [h1]; norm_num)
    have hslope_dn_B : ∀ b ∈ B₂', s₁ * r_dn.1 < s₁ * b.1 := fun b hb ↦
      lt_of_lt_of_le (hE2_Rd r_dn hr_dn) (hE2_B b hb)
    have hslope_dn_up : ∀ r ∈ R₂_up', s₁ * r_dn.1 < s₁ * r.1 := fun r hr ↦
      lt_trans (hE2_Rd r_dn hr_dn) (hE2_Ru r (Finset.mem_union_left _ (Finset.mem_filter.mp hr).1))
    -- Pick `T > 0` large enough that at `x_far = x₀ - s₁ * T`:
    -- 1. `∀ b ∈ B₂', b*(x_far) < r_dn*(x_far)`
    -- 2. `∀ r ∈ R₂_up', r*(x_far) < r_dn*(x_far)`
    -- 3. `∀ r ∈ R₂_dn', r ≠ r_dn → r_dn*(x_far) < r*(x_far)`
    -- 4. `∀ r ∈ R₂_up', r*(x_far) < b₂*(x_far)` (using `bEnd2`).
    -- Notice: for ANY two lines `p, q` with `s₁ * q.1 < s₁ * p.1`,
    -- `q*(x₀ - s₁ * T) - p*(x₀ - s₁ * T) = (q*(x₀) - p*(x₀)) + T * (s₁ * p.1 - s₁ * q.1)`!
    let boundT (p q : ℝ × ℝ) : ℝ :=
      if s₁ * q.1 < s₁ * p.1 then (|p.1 * x₀ - p.2 - (q.1 * x₀ - q.2)| + 1) / (s₁ * p.1 - s₁ * q.1)
      else 0
    let allPairs := (B₂' ∪ R₂') ×ˢ (B₂' ∪ R₂')
    have hall_ne : allPairs.Nonempty :=
      Finset.Nonempty.product ⟨b₂, Finset.mem_union_left _ hb2_2⟩
        ⟨b₂, Finset.mem_union_left _ hb2_2⟩
    let T : ℝ := (allPairs.image (fun pq ↦ boundT pq.1 pq.2)).sup' (hall_ne.image _) id + 1
    have hT_pos : 0 < T := by
      have h0 : (0 : ℝ) ≤
          (allPairs.image (fun pq ↦ boundT pq.1 pq.2)).sup' (hall_ne.image _) id := by
        have hmem : boundT b₂ b₂ ∈ allPairs.image (fun pq ↦ boundT pq.1 pq.2) :=
          Finset.mem_image.mpr ⟨(b₂, b₂), Finset.mem_product.mpr ⟨Finset.mem_union_left _ hb2_2,
            Finset.mem_union_left _ hb2_2⟩, rfl⟩
        have hle := Finset.le_sup' id hmem
        simp only [boundT, lt_irrefl, ↓reduceIte] at hle; exact hle
      linarith
    have hfar_lt : ∀ p ∈ B₂' ∪ R₂', ∀ q ∈ B₂' ∪ R₂', s₁ * q.1 < s₁ * p.1 →
        dualEval p (x₀ - s₁ * T) < dualEval q (x₀ - s₁ * T) := by
      intro p hp q hq hlt
      have hmem : boundT p q ∈ allPairs.image (fun pq ↦ boundT pq.1 pq.2) :=
        Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
      have hle : boundT p q < T := lt_of_le_of_lt (Finset.le_sup' id hmem) (by linarith)
      simp only [boundT, hlt, ↓reduceIte] at hle
      have hdiff_pos : 0 < s₁ * p.1 - s₁ * q.1 := by linarith
      have hmul := (div_lt_iff₀ hdiff_pos).mp hle
      have hid : dualEval q (x₀ - s₁ * T) - dualEval p (x₀ - s₁ * T) =
          (dualEval q x₀ - dualEval p x₀) + T * (s₁ * p.1 - s₁ * q.1) := by
        simp only [dualEval_eq_mul_sub]; ring
      have habs := le_abs_self (p.1 * x₀ - p.2 - (q.1 * x₀ - q.2))
      simp only [dualEval_eq_mul_sub] at hid ⊢; linarith
    let x_far : ℝ := x₀ - s₁ * T
    let q_top : ℝ × ℝ := (x_far, dualEval r_dn x_far)
    have hqtop_B : ∀ b ∈ B₂', 0 ≤ affDual (cB b) b q_top := fun b hb ↦ by
      simp only [affDual_eq_mul, cB, one_mul, q_top]
      exact le_of_lt (sub_pos.mpr (hfar_lt b (Finset.mem_union_left _ hb) r_dn
        (Finset.mem_union_right _ (Finset.mem_union_left _ hr_dn)) (hslope_dn_B b hb)))
    have hqtop_R : ∀ r ∈ R₂', 0 ≤ affDual (cR r) r q_top := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with hrd | hru
      · simp only [affDual_eq_mul, cR, hrd, decProp_eq_true, ↓reduceIte, q_top]
        by_cases heq : r = r_dn
        · rw [heq, sub_self, mul_zero]
        · have hlt : s₁ * r.1 < s₁ * r_dn.1 := by
            have hne : r.1 ≠ r_dn.1 :=
              hgp.distinctX r (Finset.mem_union_right B (hRd_sub hrd))
                r_dn (Finset.mem_union_right B (hRd_sub hr_dn)) heq
            exact lt_of_le_of_ne (hr_dn_max r hrd) (fun h ↦
              hne (mul_left_cancel₀ (by rcases hs₁ with h1 | h1 <;> (rw [h1]; norm_num)) h))
          linarith [hfar_lt r_dn (Finset.mem_union_right _ (Finset.mem_union_left _ hr_dn))
            r (Finset.mem_union_right _ hr) hlt]
      · have hnot : r ∉ R₂_dn' := Finset.disjoint_right.mp hdisj_ud hru
        have hnot' : decProp (r ∈ R₂_dn') = false := (decProp_eq_false _).mpr hnot
        simp only [affDual_eq_mul, cR, hnot', Bool.false_eq_true, ↓reduceIte, one_mul, q_top]
        exact le_of_lt (sub_pos.mpr (hfar_lt r (Finset.mem_union_right _ hr) r_dn
          (Finset.mem_union_right _ (Finset.mem_union_left _ hr_dn)) (hslope_dn_up r hru)))
    have hqtop_eq : affDual (cR r_dn) r_dn q_top = 0 := by
      simp [affDual_eq_mul, cR, hr_dn, q_top]
    -- Now take `y_blue := max_{b ∈ B₂'} dualEval b x_far`, attained at `b_top ∈ B₂'`!
    let bVals := B₂'.image (fun b ↦ dualEval b x_far)
    have hB2_ne : B₂'.Nonempty := ⟨b₂, hb2_2⟩
    obtain ⟨b_top, hb_top, hb_top_eq⟩ :=
      Finset.mem_image.mp (Finset.max'_mem bVals (hB2_ne.image _))
    let w_blue : ℝ × ℝ := (x_far, dualEval b_top x_far)
    have hwblue_B : ∀ b ∈ B₂', 0 ≤ affDual (cB b) b w_blue := fun b hb ↦ by
      simp only [affDual_eq_mul, cB, one_mul, w_blue]
      have hle := Finset.le_max' bVals _ (Finset.mem_image.mpr ⟨b, hb, rfl⟩)
      rw [← hb_top_eq] at hle; linarith
    have hwblue_R : ∀ r ∈ R₂', 0 ≤ affDual (cR r) r w_blue := fun r hr ↦ by
      rcases Finset.mem_union.mp hr with hrd | hru
      · simp only [affDual_eq_mul, cR, hrd, decProp_eq_true, ↓reduceIte, w_blue]
        have hlt_top : dualEval b_top x_far < dualEval r_dn x_far :=
          hfar_lt b_top (Finset.mem_union_left _ hb_top) r_dn
            (Finset.mem_union_right _ (Finset.mem_union_left _ hr_dn)) (hslope_dn_B b_top hb_top)
        have hle_r : dualEval r_dn x_far ≤ dualEval r x_far := by
          have := hqtop_R r hr
          simp only [affDual_eq_mul, cR, hrd, decProp_eq_true, ↓reduceIte, q_top] at this; linarith
        linarith
      · have hnot : r ∉ R₂_dn' := Finset.disjoint_right.mp hdisj_ud hru
        have hnot' : decProp (r ∈ R₂_dn') = false := (decProp_eq_false _).mpr hnot
        simp only [affDual_eq_mul, cR, hnot', Bool.false_eq_true, ↓reduceIte, one_mul, w_blue]
        -- Since `s₁ * bEnd2.1 < s₁ * r.1`, `r*(x_far) < bEnd2*(x_far) ≤ b_top*(x_far)`!
        have hlt1 : dualEval r x_far < dualEval bEnd2 x_far :=
          hfar_lt r (Finset.mem_union_right _ hr) bEnd2 (Finset.mem_union_left _ hbEnd2)
            (hE2_Ru r (Finset.mem_union_left _ (Finset.mem_filter.mp hru).1))
        have hle2 : dualEval bEnd2 x_far ≤ dualEval b_top x_far := by
          have := Finset.le_max' bVals _ (Finset.mem_image.mpr ⟨bEnd2, hbEnd2, rfl⟩)
          rw [← hb_top_eq] at this; exact this
        linarith
    have hwblue_eq : affDual (cB b_top) b_top w_blue = 0 := by
      simp [affDual_eq_mul, cB, w_blue]
    -- Apply `simplex_pivot_rb_vertex` to `Q`!
    obtain ⟨bStar, hbStar, rStar, hrStar, hvB, hvR⟩ :=
      simplex_pivot_rb_vertex hgp hB₂_sub hR₂'_sub cB cR
        (fun _ _ ↦ Or.inl rfl) (fun r _ ↦ by dsimp only [cR]; split_ifs <;> simp)
        hb_top (Finset.mem_union_left _ hr_dn) hwblue_B hwblue_R hwblue_eq hqtop_B hqtop_eq
    set w := dualIntersect bStar rStar
    -- Prove `w.1 ≠ x₀`: if `w.1 = x₀`, then `w.2 ≥ b₂*(x₀) = v₂.2` and `w.2 ≤ r₂*(x₀) = v₂.2`,
    -- so `w = v₂`, contradicting `¬ hbase4`!
    have hw_ne_x0 : w.1 ≠ x₀ := by
      intro hx
      have hy_ge : v₂.2 ≤ w.2 := by
        have := hvB b₂ hb2_2; simp only [affDual_eq_mul, cB, one_mul, hx, hv2_b2] at this; linarith
      have hy_le : w.2 ≤ v₂.2 := by
        have hr2_dn : r₂ ∈ R₂_dn' := Finset.mem_union_right _ (by simp)
        have := hvR r₂ (Finset.mem_union_left _ hr2_dn)
        simp only [affDual_eq_mul, cR, hr2_dn, decProp_eq_true, ↓reduceIte, hx, hv2_r2] at this
        linarith
      have hy_eq : w.2 = v₂.2 := le_antisymm hy_le hy_ge
      apply hbase4
      constructor
      · intro b hb
        by_contra hnot; push Not at hnot
        have hbm : b ∈ B₂' := Finset.mem_union_left _ (by simp [hb, hnot.1])
        have hge : dualEval b x₀ ≤ v₂.2 := by
          have := hvB b hbm; simp only [affDual_eq_mul, cB, one_mul, hx, hy_eq] at this; linarith
        have hle := (hB_band b hb).1
        exact hnot_v2 b (Finset.mem_union_left R (hB' hb)) hnot.2
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint (hB' hb) (h ▸ hr₂)) (le_antisymm hge hle)
      · intro r hr
        by_contra hnot; push Not at hnot
        rcases hR_out r hr with hdn | hup
        · have hrm : r ∈ R₂_dn' := Finset.mem_union_left _ (by simp [R_dn, hr, hdn])
          have hge : v₂.2 ≤ dualEval r x₀ := by
            have := hvR r (Finset.mem_union_left _ hrm)
            simp only [affDual_eq_mul, cR, hrm, decProp_eq_true, ↓reduceIte, hx,
              hy_eq] at this; linarith
          exact hnot_v2 r (Finset.mem_union_right B (hR' hr))
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hR' hr)) hnot.2
            (le_antisymm hdn hge)
        · have hrm : r ∈ R₂_up' := by simp [R₂_up', R_up, hr, hup, hnot.1]
          have hnotd : r ∉ R₂_dn' := Finset.disjoint_right.mp hdisj_ud hrm
          have hnotd' : decProp (r ∈ R₂_dn') = false := (decProp_eq_false _).mpr hnotd
          have hle : dualEval r x₀ ≤ v₂.2 := by
            have := hvR r (Finset.mem_union_right _ hrm)
            simp only [affDual_eq_mul, cR, hnotd', Bool.false_eq_true, ↓reduceIte, one_mul, hx,
              hy_eq] at this
            linarith
          linarith
    refine ⟨b₁, hb₁, r₁, hr₁, bStar, hB₂_sub hbStar, rStar, hR₂'_sub hrStar, -1, Or.inr rfl,
      hw_ne_x0.symm, ?_, ?_⟩
    · intro b hb
      simp only [dualProd_eq_mul]
      by_cases hb_eq : b = b₁
      · rw [hb_eq, hv1_b1, sub_self, zero_mul, mul_zero]
      · have hbm : b ∈ B₂' := Finset.mem_union_left _ (by simp [hb, hb_eq])
        have h1 : 0 ≤ w.2 - dualEval b w.1 := by simpa [affDual_eq_mul, cB] using hvB b hbm
        have h2 : 0 ≤ v₁.2 - dualEval b x₀ := by linarith [(hB_band b hb).2]
        nlinarith
    · intro r hr
      simp only [dualProd_eq_mul]
      by_cases hr_eq : r = r₁
      · rw [hr_eq, hv1_r1, sub_self, zero_mul, mul_zero]
      · rcases hR_out r hr with hdn | hup
        · have hrm : r ∈ R₂_dn' := Finset.mem_union_left _ (by simp [R_dn, hr, hdn])
          have h1 : w.2 - dualEval r w.1 ≤ 0 := by
            have := hvR r (Finset.mem_union_left _ hrm)
            simp only [affDual_eq_mul, cR, hrm, decProp_eq_true, ↓reduceIte] at this; linarith
          have h2 : 0 ≤ v₁.2 - dualEval r x₀ := by linarith
          nlinarith
        · have hrm : r ∈ R₂_up' := by simp [R₂_up', R_up, hr, hup, hr_eq]
          have hnotd : r ∉ R₂_dn' := Finset.disjoint_right.mp hdisj_ud hrm
          have hnotd' : decProp (r ∈ R₂_dn') = false := (decProp_eq_false _).mpr hnotd
          have h1 : 0 ≤ w.2 - dualEval r w.1 := by
            have := hvR r (Finset.mem_union_right _ hrm)
            simp only [affDual_eq_mul, cR, hnotd', Bool.false_eq_true, ↓reduceIte, one_mul] at this
            linarith
          have h2 : v₁.2 - dualEval r x₀ ≤ 0 := by linarith
          nlinarith

/-- Symmetric wrapper for `replace_one_endpoint_double` accepting any `σ ∈ {1, -1}`. -/
private lemma replace_one_endpoint_signed {B R B' R' : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (hB' : B' ⊆ B) (hR' : R' ⊆ R)
    (hB'_ne : B'.Nonempty) (hR'_ne : R'.Nonempty)
    (q₁ q₂ : ℝ × ℝ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hB_ok : ∀ b ∈ B', σ * dualProd q₁ q₂ b ≤ 0)
    (hR_ok : ∀ r ∈ R', 0 ≤ σ * dualProd q₁ q₂ r) :
    ∃ bStar ∈ B, ∃ rStar ∈ R, ∃ σ' : ℝ, (σ' = 1 ∨ σ' = -1) ∧
      dualIntersect bStar rStar ≠ q₂ ∧
      (∀ b ∈ B', σ' * dualProd (dualIntersect bStar rStar) q₂ b ≤ 0) ∧
      (∀ r ∈ R', 0 ≤ σ' * dualProd (dualIntersect bStar rStar) q₂ r) := by
  rcases hσ with rfl | rfl
  · exact replace_one_endpoint_double hgp hB' hR' hB'_ne hR'_ne q₁ q₂
      (fun b hb ↦ by simpa using hB_ok b hb) (fun r hr ↦ by simpa using hR_ok r hr)
  · have hgp_sw : GeneralPosition R B :=
      ⟨hgp.disjoint.symm, by rw [Finset.union_comm]; exact hgp.three_le_card,
       fun p hp q hq hne ↦
         hgp.distinctX p (by rwa [Finset.union_comm]) q (by rwa [Finset.union_comm]) hne,
       fun p hp q hq hne ↦
         hgp.distinctY p (by rwa [Finset.union_comm]) q (by rwa [Finset.union_comm]) hne,
       fun p hp q hq r hr h1 h2 h3 ↦ hgp.noThreeCollinear p (by rwa [Finset.union_comm])
         q (by rwa [Finset.union_comm]) r (by rwa [Finset.union_comm]) h1 h2 h3⟩
    obtain ⟨rStar, hrStar, bStar, hbStar, σ', hσ', hne, hR', hB'⟩ :=
      replace_one_endpoint_double hgp_sw hR' hB' hR'_ne hB'_ne q₁ q₂
        (fun r hr ↦ by linarith [hR_ok r hr]) (fun b hb ↦ by linarith [hB_ok b hb])
    have hbx : rStar.1 ≠ bStar.1 :=
      hgp.distinctX rStar (Finset.mem_union_right B hrStar) bStar (Finset.mem_union_left R hbStar)
        (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbStar (h ▸ hrStar))
    have hcomm : dualIntersect bStar rStar = dualIntersect rStar bStar :=
      (dualIntersect_comm hbx).symm
    refine ⟨bStar, hbStar, rStar, hrStar, -σ', by rcases hσ' with rfl | rfl <;> simp,
      by rwa [hcomm], ?_, ?_⟩
    · intro b hb; rw [hcomm]; linarith [hB' b hb]
    · intro r hr; rw [hcomm]; linarith [hR' r hr]

/-- **Claim 3.4** (`main.tex:436-443`): Every double wedge `W` with at least one correctly
classified blue point and at least one correctly classified red point can be adjusted into a
double wedge `W'` whose two bounding lines each pass through a red and a blue point, with
`allOutliers B R W'.region ⊆ allOutliers B R W.region`. -/
theorem claim_lines_on_points_double {B R : Finset (ℝ × ℝ)}
    (hgp : GeneralPosition B R) (W : DoubleWedge)
    (hB : ∃ b ∈ B, b ∈ W.region) (hR : ∃ r ∈ R, r ∉ interior W.region) :
    ∃ W' : DoubleWedge,
      W'.line1.hasRedAndBlue B R ∧
      W'.line2.hasRedAndBlue B R ∧
      allOutliers B R W'.region ⊆ allOutliers B R W.region := by
  obtain ⟨q₁, q₂, hlt, hB_eq, hR_eq⟩ := exists_nonVert_doubleWedge_eq hgp W
  let B' := B.filter (fun b ↦ decProp (b ∈ W.region))
  let R' := R.filter (fun r ↦ decProp (r ∉ interior W.region))
  have hB'_sub : B' ⊆ B := Finset.filter_subset _ _
  have hR'_sub : R' ⊆ R := Finset.filter_subset _ _
  have hB'_ne : B'.Nonempty := by obtain ⟨b, hb, hbm⟩ := hB; exact ⟨b, by simp [B', hb, hbm]⟩
  have hR'_ne : R'.Nonempty := by obtain ⟨r, hr, hrm⟩ := hR; exact ⟨r, by simp [R', hr, hrm]⟩
  -- Initial sign `σ₀` (`1` for bowtie, `-1` for hourglass).
  let σ₀ : ℝ := match W.kind with | .bowtie => 1 | .hourglass => -1
  have hσ₀ : σ₀ = 1 ∨ σ₀ = -1 := by cases hk : W.kind <;> simp [σ₀, hk]
  have hB0 : ∀ b ∈ B', σ₀ * dualProd q₁ q₂ b ≤ 0 := fun b hb ↦ by
    have hbB : b ∈ B := (Finset.mem_filter.mp hb).1
    have hbm : b ∈ W.region := (decProp_eq_true _).mp (Finset.mem_filter.mp hb).2
    have hm' := (hB_eq b hbB).mpr hbm
    cases hk : W.kind
    · simp only [σ₀, hk, one_mul]
      rw [hk] at hm'; exact (mem_bowtie_iff_dual_crosses hlt b).mp hm'
    · simp only [σ₀, hk]
      rw [hk] at hm'; linarith [(mem_hourglass_iff_dual_same_side hlt b).mp hm']
  have hR0 : ∀ r ∈ R', 0 ≤ σ₀ * dualProd q₁ q₂ r := fun r hr ↦ by
    have hrR : r ∈ R := (Finset.mem_filter.mp hr).1
    have hrm : r ∉ interior W.region := (decProp_eq_true _).mp (Finset.mem_filter.mp hr).2
    have hm' : r ∉ interior (⟨primalLine q₁, primalLine q₂, WithBot.coe_lt_coe.mpr hlt, W.kind⟩ :
        DoubleWedge).region := fun h ↦ hrm ((hR_eq r hrR).mp h)
    cases hk : W.kind
    · simp only [σ₀, hk, one_mul]
      rw [hk] at hm'
      exact not_lt.mp (fun h ↦ hm' ((mem_interior_bowtie_iff_dual_strict hlt r).mpr h))
    · simp only [σ₀, hk]
      rw [hk] at hm'
      linarith [not_lt.mp (fun h ↦ hm' ((mem_interior_hourglass_iff_dual_strict hlt r).mpr h))]
  -- Step 1: replace `q₁` by red-blue `v₁ = dualIntersect b₁ r₁`.
  obtain ⟨b₁, hb₁, r₁, hr₁, σ₁, hσ₁, _, hB1, hR1⟩ :=
    replace_one_endpoint_signed hgp hB'_sub hR'_sub hB'_ne hR'_ne q₁ q₂ σ₀ hσ₀ hB0 hR0
  -- Step 2: replace `q₂` by red-blue `v₂ = dualIntersect b₂ r₂ ≠ v₁`.
  obtain ⟨b₂, hb₂, r₂, hr₂, σ₂, hσ₂, hv21_ne, hB2, hR2⟩ :=
    replace_one_endpoint_signed hgp hB'_sub hR'_sub hB'_ne hR'_ne q₂ (dualIntersect b₁ r₁) σ₁ hσ₁
      (fun b hb ↦ by rw [dualProd_comm]; exact hB1 b hb)
      (fun r hr ↦ by rw [dualProd_comm]; exact hR1 r hr)
  -- Helper: assemble `DoubleWedge` from any non-parallel red-blue pair!
  have mk_result : ∀ bA ∈ B, ∀ rA ∈ R, ∀ bB ∈ B, ∀ rB ∈ R, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (dualIntersect bA rA).1 ≠ (dualIntersect bB rB).1 →
      (∀ b ∈ B', σ * dualProd (dualIntersect bA rA) (dualIntersect bB rB) b ≤ 0) →
      (∀ r ∈ R', 0 ≤ σ * dualProd (dualIntersect bA rA) (dualIntersect bB rB) r) →
      ∃ W' : DoubleWedge,
        W'.line1.hasRedAndBlue B R ∧ W'.line2.hasRedAndBlue B R ∧
        allOutliers B R W'.region ⊆ allOutliers B R W.region := by
    intro bA hbA rA hrA bB hbB rB hrB σ hσ hxne hBf hRf
    set uA := dualIntersect bA rA
    set uB := dualIntersect bB rB
    let k : DoubleWedgeKind := if σ = 1 then .bowtie else .hourglass
    have build_ordered : ∀ p₁ p₂ : ℝ × ℝ, p₁.1 < p₂.1 →
        (primalLine p₁).hasRedAndBlue B R → (primalLine p₂).hasRedAndBlue B R →
        (∀ b ∈ B', σ * dualProd p₁ p₂ b ≤ 0) →
        (∀ r ∈ R', 0 ≤ σ * dualProd p₁ p₂ r) →
        ∃ W' : DoubleWedge,
          W'.line1.hasRedAndBlue B R ∧ W'.line2.hasRedAndBlue B R ∧
          allOutliers B R W'.region ⊆ allOutliers B R W.region := by
      intro p₁ p₂ hp_lt hrb1 hrb2 hBp hRp
      let W' : DoubleWedge := ⟨primalLine p₁, primalLine p₂, WithBot.coe_lt_coe.mpr hp_lt, k⟩
      refine ⟨W', hrb1, hrb2, fun p hp ↦ ?_⟩
      rw [mem_allOutliers] at hp ⊢
      rcases hp with hr | hb
      · left
        rw [mem_redOutliers] at hr ⊢
        refine ⟨hr.1, ?_⟩
        by_contra hnot
        have hr' : p ∈ R' := by simp [R', hr.1, hnot]
        have hge := hRp p hr'
        rcases hσ with rfl | rfl
        · have hk : k = .bowtie := by simp [k]
          have hst : dualProd p₁ p₂ p < 0 := by
            have := hr.2; simp only [W', hk] at this
            exact (mem_interior_bowtie_iff_dual_strict hp_lt p).mp this
          linarith
        · have hk : k = .hourglass := by simp [k]; norm_num
          have hst : 0 < dualProd p₁ p₂ p := by
            have := hr.2; simp only [W', hk] at this
            exact (mem_interior_hourglass_iff_dual_strict hp_lt p).mp this
          linarith
      · right
        rw [mem_blueOutliers_of_isClosed W'.isClosed_region] at hb
        rw [mem_blueOutliers_of_isClosed W.isClosed_region]
        refine ⟨hb.1, fun hmem ↦ hb.2 ?_⟩
        have hb' : p ∈ B' := by simp [B', hb.1, hmem]
        have hbp := hBp p hb'
        rcases hσ with rfl | rfl
        · have hk : k = .bowtie := by simp [k]
          simp only [W', hk]
          exact (mem_bowtie_iff_dual_crosses hp_lt p).mpr
            (by simp only [dualProd_eq_mul] at hbp; linarith)
        · have hk : k = .hourglass := by simp [k]; norm_num
          simp only [W', hk]
          exact (mem_hourglass_iff_dual_same_side hp_lt p).mpr (by linarith)
    rcases lt_or_gt_of_ne hxne with hlt' | hgt'
    · exact build_ordered uA uB hlt' (dualIntersect_hasRedAndBlue hgp hbA hrA)
        (dualIntersect_hasRedAndBlue hgp hbB hrB) hBf hRf
    · exact build_ordered uB uA hgt' (dualIntersect_hasRedAndBlue hgp hbB hrB)
        (dualIntersect_hasRedAndBlue hgp hbA hrA)
        (fun b hb ↦ by rw [dualProd_comm]; exact hBf b hb)
        (fun r hr ↦ by rw [dualProd_comm]; exact hRf r hr)
  -- Either `v₁.1 ≠ v₂.1` already, OR resolve the parallel pair!
  by_cases hxne : (dualIntersect b₁ r₁).1 ≠ (dualIntersect b₂ r₂).1
  · exact mk_result b₁ hb₁ r₁ hr₁ b₂ hb₂ r₂ hr₂ σ₂ hσ₂ hxne
      (fun b hb ↦ by rw [dualProd_comm]; exact hB2 b hb)
      (fun r hr ↦ by rw [dualProd_comm]; exact hR2 r hr)
  · push Not at hxne
    have hyne : (dualIntersect b₂ r₂).2 ≠ (dualIntersect b₁ r₁).2 := fun hy ↦
      hv21_ne (Prod.ext hxne.symm hy)
    rcases hσ₂ with rfl | rfl
    · rcases lt_or_gt_of_ne hyne with hylt | hygt
      · obtain ⟨bA, hbA, rA, hrA, bB, hbB, rB, hrB, σ, hσ, hne, hBf, hRf⟩ :=
          resolve_parallel_double_bowtie hgp hB'_sub hR'_sub hb₁ hr₁ hb₂ hr₂ hxne hylt
            (fun b hb ↦ by rw [dualProd_comm]; simpa using hB2 b hb)
            (fun r hr ↦ by rw [dualProd_comm]; simpa using hR2 r hr)
        exact mk_result bA hbA rA hrA bB hbB rB hrB σ hσ hne hBf hRf
      · obtain ⟨bA, hbA, rA, hrA, bB, hbB, rB, hrB, σ, hσ, hne, hBf, hRf⟩ :=
          resolve_parallel_double_bowtie hgp hB'_sub hR'_sub hb₂ hr₂ hb₁ hr₁ hxne.symm hygt
            (fun b hb ↦ by simpa using hB2 b hb) (fun r hr ↦ by simpa using hR2 r hr)
        exact mk_result bA hbA rA hrA bB hbB rB hrB σ hσ hne hBf hRf
    · -- Hourglass (`σ₂ = -1`): swap `B ↔ R` and call `resolve_parallel_double_bowtie`!
      have hgp_sw : GeneralPosition R B :=
        ⟨hgp.disjoint.symm, by rw [Finset.union_comm]; exact hgp.three_le_card,
         fun p hp q hq hne ↦
           hgp.distinctX p (by rwa [Finset.union_comm]) q (by rwa [Finset.union_comm]) hne,
         fun p hp q hq hne ↦
           hgp.distinctY p (by rwa [Finset.union_comm]) q (by rwa [Finset.union_comm]) hne,
         fun p hp q hq r hr h1 h2 h3 ↦ hgp.noThreeCollinear p (by rwa [Finset.union_comm])
           q (by rwa [Finset.union_comm]) r (by rwa [Finset.union_comm]) h1 h2 h3⟩
      have hbr1_x : b₁.1 ≠ r₁.1 :=
        hgp.distinctX b₁ (Finset.mem_union_left R hb₁) r₁ (Finset.mem_union_right B hr₁)
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₁ (h ▸ hr₁))
      have hbr2_x : b₂.1 ≠ r₂.1 :=
        hgp.distinctX b₂ (Finset.mem_union_left R hb₂) r₂ (Finset.mem_union_right B hr₂)
          (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hb₂ (h ▸ hr₂))
      have hc1 : dualIntersect r₁ b₁ = dualIntersect b₁ r₁ := (dualIntersect_comm hbr1_x).symm
      have hc2 : dualIntersect r₂ b₂ = dualIntersect b₂ r₂ := (dualIntersect_comm hbr2_x).symm
      rcases lt_or_gt_of_ne hyne with hylt | hygt
      · obtain ⟨rA, hrA, bA, hbA, rB, hrB, bB, hbB, σ, hσ, hne, hRf, hBf⟩ :=
          resolve_parallel_double_bowtie hgp_sw hR'_sub hB'_sub hr₁ hb₁ hr₂ hb₂
            (by rw [hc1, hc2]; exact hxne) (by rw [hc1, hc2]; exact hylt)
            (fun r hr ↦ by rw [hc1, hc2, dualProd_comm]; linarith [hR2 r hr])
            (fun b hb ↦ by rw [hc1, hc2, dualProd_comm]; linarith [hB2 b hb])
        have hAx : bA.1 ≠ rA.1 :=
          hgp.distinctX bA (Finset.mem_union_left R hbA) rA (Finset.mem_union_right B hrA)
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbA (h ▸ hrA))
        have hBx : bB.1 ≠ rB.1 :=
          hgp.distinctX bB (Finset.mem_union_left R hbB) rB (Finset.mem_union_right B hrB)
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB (h ▸ hrB))
        exact mk_result bA hbA rA hrA bB hbB rB hrB (-σ) (by rcases hσ with rfl | rfl <;> simp)
          (by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; exact hne)
          (fun b hb ↦ by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; linarith [hBf b hb])
          (fun r hr ↦ by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; linarith [hRf r hr])
      · obtain ⟨rA, hrA, bA, hbA, rB, hrB, bB, hbB, σ, hσ, hne, hRf, hBf⟩ :=
          resolve_parallel_double_bowtie hgp_sw hR'_sub hB'_sub hr₂ hb₂ hr₁ hb₁
            (by rw [hc1, hc2]; exact hxne.symm) (by rw [hc1, hc2]; exact hygt)
            (fun r hr ↦ by rw [hc1, hc2]; linarith [hR2 r hr])
            (fun b hb ↦ by rw [hc1, hc2]; linarith [hB2 b hb])
        have hAx : bA.1 ≠ rA.1 :=
          hgp.distinctX bA (Finset.mem_union_left R hbA) rA (Finset.mem_union_right B hrA)
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbA (h ▸ hrA))
        have hBx : bB.1 ≠ rB.1 :=
          hgp.distinctX bB (Finset.mem_union_left R hbB) rB (Finset.mem_union_right B hrB)
            (fun h ↦ Finset.disjoint_left.mp hgp.disjoint hbB (h ▸ hrB))
        exact mk_result bA hbA rA hrA bB hbB rB hrB (-σ) (by rcases hσ with rfl | rfl <;> simp)
          (by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; exact hne)
          (fun b hb ↦ by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; linarith [hBf b hb])
          (fun r hr ↦ by rw [dualIntersect_comm hAx, dualIntersect_comm hBx]; linarith [hRf r hr])

end Papers.arxiv_2401_02897
