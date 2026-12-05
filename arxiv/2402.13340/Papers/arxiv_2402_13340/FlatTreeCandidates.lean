module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.FlatTreeBarriers

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Candidate Island Size Bounds on `FlatTree` (Section 2)

Bounds the cardinality of every non-vertical candidate monochromatic island (both blue and red)
that is disjoint from all active vertical red barriers at heights strictly above `ℓ'`, proving
strictly fewer than `2 * redCount ℓ'` points (`main.tex:270-377`).

## Main results

* `Papers.arxiv_2402_13340.blue_interRegion_card_lt`: inter-region blue islands use `≤ 3`
  squares (`≤ 42 < 2 * redCount ℓ'`).
* `Papers.arxiv_2402_13340.blue_intraRegion_card_lt`: intra-region blue islands have
  `< 2 * redCount ℓ'` points.
* `Papers.arxiv_2402_13340.red_candidate_card_lt`: red candidate islands outside
  `verticalRedLayer R ℓ'` have `< 2 * redCount ℓ'` points.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Blue Island Size Bounds (Inter-Region and Intra-Region) -/

/-- Any blue island disjoint from all vertical red barriers at heights `> ℓ'` that spans across
at least one such barrier uses at most `3` squares and hence has at most `42 < 2 * redCount ℓ'`
points (`main.tex:299-368`). -/
theorem blue_interRegion_card_lt {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    (ℓ' : Fin ℓ) {B : Finset Point}
    (hB_blue : ∀ p ∈ B, p ∈ flatTreeBlueSet ℓ ε δ)
    (hB_disj : ∀ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))), ℓ'.val < m.val →
      Disjoint (convexHull ℝ (B : Set Point))
        (convexHull ℝ (verticalRedIsland R m jm : Set Point)))
    (hspan : ∃ b₀ ∈ B, ∃ b₁ ∈ B, ∃ s₀ s₁ : SquareIdx ℓ,
      b₀ ∈ flatTreeBlueAt ε δ s₀ ∧ b₁ ∈ flatTreeBlueAt ε δ s₁ ∧
      ∃ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))),
        ℓ'.val < m.val ∧
        xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val ∧
        xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val) :
    B.card < 2 * redCount ℓ'.val := by
  classical
  obtain ⟨b₀, hb₀B, b₁, hb₁B, s₀, s₁, hb₀s, hb₁s, m₀, jm₀, hm₀_gt, hlo₀, hhi₀⟩ := hspan
  have hseg_disj : ∀ {a b : Point}, a ∈ B → b ∈ B →
      ∀ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))), ℓ'.val < m.val →
        ¬ (segment ℝ a b ∩ convexHull ℝ (verticalRedIsland R m jm : Set Point)).Nonempty := by
    intro a b ha hb m jm hm ⟨z, hz_seg, hz_V⟩
    have hzB : z ∈ convexHull ℝ (B : Set Point) :=
      segment_subset_convexHull (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hz_seg
    exact Set.disjoint_left.mp (hB_disj m jm hm) hzB hz_V
  have hpair_props : ∀ {a b : Point} {sa sb : SquareIdx ℓ},
      a ∈ B → b ∈ B → a ∈ flatTreeBlueAt ε δ sa → b ∈ flatTreeBlueAt ε δ sb →
      ∀ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))), ℓ'.val < m.val →
        xCoord sa.height.val sa.pos.val < xCoord m.val jm.val →
        xCoord m.val jm.val < xCoord sb.height.val sb.pos.val →
        sa.top = sb.top ∧ m.val ≤ sa.height.val ∧ m.val ≤ sb.height.val := by
    intro a b sa sb ha hb has hbs m jm hm hlo hhi
    have hgap : xCoord sa.height.val sa.pos.val + 1 < xCoord sb.height.val sb.pos.val := by omega
    obtain ⟨m', jm', hlo', hhi', hd0, hd1, hmax⟩ := exists_max_height_between
      (xCoord_pos _ _) (by omega) (xCoord_lt _ _) hgap
    have hm'_ge : m.val ≤ m'.val := (hmax m jm hlo hhi).1
    have hm'_gt : ℓ'.val < m'.val := lt_of_lt_of_le hm hm'_ge
    have ha_sq := bluePt_in_square hδ hδε has
    have hb_sq := bluePt_in_square hδ hδε hbs
    have hsame : sa.top = sb.top := by
      by_contra hopp
      exact hseg_disj ha hb m' jm' hm'_gt
        (barrier_crossing_opposite_side hδ hδε hε_small hR hopp
          ⟨ha_sq.1, ha_sq.2.1⟩ ⟨hb_sq.1, hb_sq.2.1⟩ hlo' hhi' hd0 hd1)
    have hmin_ge : ¬ (sa.height.val < m'.val ∨ sb.height.val < m'.val) := fun hlt ↦
      hseg_disj ha hb m' jm' hm'_gt
        (barrier_crossing_min_lt hδ hδε hε_small hR
          ⟨ha_sq.1, ha_sq.2.1⟩ ⟨hb_sq.1, hb_sq.2.1⟩ hlo' hhi' hd0 hd1 hlt)
    push Not at hmin_ge
    exact ⟨hsame, hm'_ge.trans hmin_ge.1, hm'_ge.trans hmin_ge.2⟩
  have h01 := hpair_props hb₀B hb₁B hb₀s hb₁s m₀ jm₀ hm₀_gt hlo₀ hhi₀
  let S_B : Finset (SquareIdx ℓ) :=
    Finset.univ.filter fun s ↦ (B ∩ flatTreeBlueAt ε δ s).Nonempty
  have hSB_props : ∀ s ∈ S_B, ℓ'.val < s.height.val ∧ s.top = s₀.top := by
    intro s hs
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨hbB, hbs⟩ := Finset.mem_inter.mp hb
    rcases lt_trichotomy (xCoord s.height.val s.pos.val) (xCoord m₀.val jm₀.val) with
      hlt | heq | hgt
    · have hp := hpair_props hbB hb₁B hbs hb₁s m₀ jm₀ hm₀_gt hlt hhi₀
      exact ⟨lt_of_lt_of_le hm₀_gt hp.2.1, hp.1.trans h01.1.symm⟩
    · obtain ⟨hi, _⟩ := xCoord_inj heq
      refine ⟨by omega, ?_⟩
      by_contra hopp
      have h0sq := bluePt_in_square hδ hδε hb₀s
      have h1sq := bluePt_in_square hδ hδε hb₁s
      have hsq := bluePt_in_square hδ hδε hbs
      obtain ⟨z, hz_tri, hz_V⟩ := triangle_crossing_xaxis_hits_barrier hδ hδε hε_small hR
        h01.1 hopp ⟨h0sq.1, h0sq.2.1⟩ ⟨h1sq.1, h1sq.2.1⟩ ⟨hsq.1, hsq.2.1⟩ hlo₀ hhi₀ heq
      have hzB : z ∈ convexHull ℝ (B : Set Point) :=
        convexHull_mono (by
          intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl | rfl <;> assumption) hz_tri
      exact Set.disjoint_left.mp (hB_disj m₀ jm₀ hm₀_gt) hzB hz_V
    · have hp := hpair_props hb₀B hbB hb₀s hbs m₀ jm₀ hm₀_gt hlo₀ hgt
      exact ⟨lt_of_lt_of_le hm₀_gt hp.2.2, hp.1.symm⟩
  have hno_peak : ∀ sa ∈ S_B, ∀ sb ∈ S_B, ∀ sc ∈ S_B,
      xCoord sa.height.val sa.pos.val < xCoord sb.height.val sb.pos.val →
      xCoord sb.height.val sb.pos.val < xCoord sc.height.val sc.pos.val →
      sb.height.val < sa.height.val ∧ sb.height.val < sc.height.val := by
    intro sa hsa sb hsb sc hsc hab hbc
    obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp hsa).2
    obtain ⟨pc, hpc⟩ := (Finset.mem_filter.mp hsc).2
    obtain ⟨hpaB, hpas⟩ := Finset.mem_inter.mp hpa
    obtain ⟨hpcB, hpcs⟩ := Finset.mem_inter.mp hpc
    have hgap : xCoord sa.height.val sa.pos.val + 1 < xCoord sc.height.val sc.pos.val := by omega
    obtain ⟨m', jm', hlo', hhi', hd0, hd1, hmax⟩ := exists_max_height_between
      (xCoord_pos _ _) (by omega) (xCoord_lt _ _) hgap
    have hm'_ge : sb.height.val ≤ m'.val := (hmax sb.height sb.pos hab hbc).1
    have hm'_gt : ℓ'.val < m'.val := lt_of_lt_of_le (hSB_props sb hsb).1 hm'_ge
    have hasq := bluePt_in_square hδ hδε hpas
    have hcsq := bluePt_in_square hδ hδε hpcs
    have hmin_ge : ¬ (sa.height.val < m'.val ∨ sc.height.val < m'.val) := fun hlt ↦
      hseg_disj hpaB hpcB m' jm' hm'_gt
        (barrier_crossing_min_lt hδ hδε hε_small hR
          ⟨hasq.1, hasq.2.1⟩ ⟨hcsq.1, hcsq.2.1⟩ hlo' hhi' hd0 hd1 hlt)
    push Not at hmin_ge
    have hgt_a : m'.val < sa.height.val := by
      rcases eq_or_lt_of_le hmin_ge.1 with heq | hgt
      · exfalso
        have hpos_lt : sa.pos.val < jm'.val := by
          have : 2 ^ m'.val + sa.pos.val * 2 ^ (m'.val + 1) <
              2 ^ m'.val + jm'.val * 2 ^ (m'.val + 1) := by simpa [xCoord_eq, heq] using hlo'
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left this)
        have hdiff : xCoord m'.val jm'.val - xCoord sa.height.val sa.pos.val =
            (jm'.val - sa.pos.val) * 2 ^ (m'.val + 1) := by
          simp only [xCoord_eq, ← heq]; rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        have hge : 2 ^ (m'.val + 1) ≤ (jm'.val - sa.pos.val) * 2 ^ (m'.val + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hpow : 2 ^ (m'.val + 1) = 2 * 2 ^ m'.val := by rw [pow_succ]; ring
        rw [hdiff] at hd0; omega
      · exact hgt
    have hgt_c : m'.val < sc.height.val := by
      rcases eq_or_lt_of_le hmin_ge.2 with heq | hgt
      · exfalso
        have hpos_lt : jm'.val < sc.pos.val := by
          have : 2 ^ m'.val + jm'.val * 2 ^ (m'.val + 1) <
              2 ^ m'.val + sc.pos.val * 2 ^ (m'.val + 1) := by simpa [xCoord_eq, heq] using hhi'
          exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left this)
        have hdiff : xCoord sc.height.val sc.pos.val - xCoord m'.val jm'.val =
            (sc.pos.val - jm'.val) * 2 ^ (m'.val + 1) := by
          simp only [xCoord_eq, ← heq]; rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        have hge : 2 ^ (m'.val + 1) ≤ (sc.pos.val - jm'.val) * 2 ^ (m'.val + 1) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hpow : 2 ^ (m'.val + 1) = 2 * 2 ^ m'.val := by rw [pow_succ]; ring
        rw [hdiff] at hd1; omega
      · exact hgt
    exact ⟨lt_of_le_of_lt hm'_ge hgt_a, lt_of_le_of_lt hm'_ge hgt_c⟩
  have hSB_le3 : S_B.card ≤ 3 := by
    by_contra hgt
    push Not at hgt
    let X : Finset ℕ := S_B.image fun s ↦ xCoord s.height.val s.pos.val
    have hX_inj : Set.InjOn (fun s : SquareIdx ℓ ↦ xCoord s.height.val s.pos.val) (S_B : Set _)
      := by
      intro a ha b hb heq
      obtain ⟨hi, hj⟩ := xCoord_inj heq
      exact SquareIdx.ext_val ((hSB_props a ha).2.trans (hSB_props b hb).2.symm) hi hj
    have hX_card : X.card = S_B.card := Finset.card_image_of_injOn hX_inj
    have hXne : X.Nonempty := Finset.card_pos.mp (by omega)
    let x1 := X.min' hXne
    let x4 := X.max' hXne
    let X' := (X.erase x1).erase x4
    have hX'_card : 2 ≤ X'.card := by
      have h1 : X.card - 1 ≤ (X.erase x1).card := by
        rw [Finset.card_erase_of_mem (Finset.min'_mem X hXne)]
      have h2 : (X.erase x1).card - 1 ≤ X'.card := Finset.pred_card_le_card_erase
      omega
    have hX'ne : X'.Nonempty := Finset.card_pos.mp (by omega)
    let x2 := X'.min' hX'ne
    let x3 := X'.max' hX'ne
    have hx2_in : x2 ∈ X' := Finset.min'_mem X' hX'ne
    have hx3_in : x3 ∈ X' := Finset.max'_mem X' hX'ne
    have hx23_lt : x2 < x3 := by
      have hle : x2 ≤ x3 := Finset.min'_le X' x3 hx3_in
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hsub : X' ⊆ {x2} := fun y hy ↦ by
        have hlo := Finset.min'_le X' y hy
        have hhi := Finset.le_max' X' y hy
        simp [show y = x2 by omega]
      have := Finset.card_le_card hsub
      simp at this; omega
    have hx2_X : x2 ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2_in)
    have hx3_X : x3 ∈ X := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3_in)
    have hx12_lt : x1 < x2 := lt_of_le_of_ne (Finset.min'_le X x2 hx2_X)
      (Ne.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase hx2_in)).1)
    have hx34_lt : x3 < x4 := lt_of_le_of_ne (Finset.le_max' X x3 hx3_X)
      (Finset.mem_erase.mp hx3_in).1
    obtain ⟨sa, hsa, hxa⟩ := Finset.mem_image.mp (Finset.min'_mem X hXne)
    obtain ⟨sb, hsb, hxb⟩ := Finset.mem_image.mp hx2_X
    obtain ⟨sc, hsc, hxc⟩ := Finset.mem_image.mp hx3_X
    obtain ⟨sd, hsd, hxd⟩ := Finset.mem_image.mp (Finset.max'_mem X hXne)
    have hlt1 := (hno_peak sa hsa sb hsb sc hsc (by omega) (by omega)).2
    have hlt2 := (hno_peak sb hsb sc hsc sd hsd (by omega) (by omega)).1
    omega
  have hB_sub : B ⊆ S_B.biUnion (flatTreeBlueAt ε δ) := by
    intro p hpB
    rcases mem_flatTreeBlueSet_iff.mp (hB_blue p hpB) with ⟨s, hps⟩
    exact Finset.mem_biUnion.mpr ⟨s,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_inter.mpr ⟨hpB, hps⟩⟩⟩, hps⟩
  have hcard_le : B.card ≤ 42 := by
    calc B.card ≤ (S_B.biUnion (flatTreeBlueAt ε δ)).card := Finset.card_le_card hB_sub
      _ ≤ ∑ s ∈ S_B, (flatTreeBlueAt ε δ s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ S_B, 14 := Finset.sum_le_sum fun s _ ↦ card_flatTreeBlueAt_le ε δ s
      _ = S_B.card * 14 := by simp
      _ ≤ 3 * 14 := Nat.mul_le_mul_right 14 hSB_le3
      _ = 42 := rfl
  have hrc : 64 ≤ redCount ℓ'.val := by
    simp only [redCount_eq]
    have : 2 ^ 6 ≤ 2 ^ (ℓ'.val + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  omega

/-- Any blue island NOT spanning across any barrier at height `> ℓ'` lies in a single closed region
of at most `2^(ℓ' + 1) + 1` integer `x`-coordinates, so has `< 2 * redCount ℓ'` points
(`main.tex:370-377`). -/
theorem blue_intraRegion_card_lt {ℓ : ℕ} {ε δ : ℝ} (ℓ' : Fin ℓ) {B : Finset Point}
    (hB_blue : ∀ p ∈ B, p ∈ flatTreeBlueSet ℓ ε δ)
    (hno_span : ¬ ∃ b₀ ∈ B, ∃ b₁ ∈ B, ∃ s₀ s₁ : SquareIdx ℓ,
      b₀ ∈ flatTreeBlueAt ε δ s₀ ∧ b₁ ∈ flatTreeBlueAt ε δ s₁ ∧
      ∃ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))),
        ℓ'.val < m.val ∧
        xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val ∧
        xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val) :
    B.card < 2 * redCount ℓ'.val := by
  classical
  let S_B : Finset (SquareIdx ℓ) :=
    Finset.univ.filter fun s ↦ (B ∩ flatTreeBlueAt ε δ s).Nonempty
  have hB_sub : B ⊆ S_B.biUnion (flatTreeBlueAt ε δ) := by
    intro p hpB
    rcases mem_flatTreeBlueSet_iff.mp (hB_blue p hpB) with ⟨s, hps⟩
    exact Finset.mem_biUnion.mpr ⟨s,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_inter.mpr ⟨hpB, hps⟩⟩⟩, hps⟩
  by_cases hSB_empty : S_B = ∅
  · have hB0 : B = ∅ := Finset.subset_empty.mp (by simpa [hSB_empty] using hB_sub)
    rw [hB0, Finset.card_empty]
    simp only [redCount_eq]; positivity
  · let X : Finset ℕ := S_B.image fun s ↦ xCoord s.height.val s.pos.val
    have hXne : X.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hSB_empty).image _
    let x_min := X.min' hXne
    let x_max := X.max' hXne
    have hno_mult : ∀ x : ℕ, x_min < x → x < x_max → ¬ (2 ^ (ℓ'.val + 1) ∣ x) := by
      intro x hx1 hx2 hdvd
      obtain ⟨s₀, hs₀, hx₀⟩ := Finset.mem_image.mp (Finset.min'_mem X hXne)
      obtain ⟨s₁, hs₁, hx₁⟩ := Finset.mem_image.mp (Finset.max'_mem X hXne)
      have hx_pos : 1 ≤ x := by omega
      have hx_lt : x < 2 ^ ℓ :=
        lt_trans hx2 (by dsimp only [x_max]; rw [← hx₁]; exact xCoord_lt s₁.height s₁.pos)
      obtain ⟨m, jm, hxm⟩ := xCoord_surj hx_pos hx_lt
      have hm_gt : ℓ'.val < m.val := by
        by_contra hle
        push Not at hle
        rw [← hxm] at hdvd
        have hrew : xCoord m.val jm.val = 2 ^ m.val * (2 * jm.val + 1) := by
          simp only [xCoord_eq]; rw [pow_succ]; ring
        rw [hrew] at hdvd
        have hpow : 2 ^ (ℓ'.val + 1) = 2 ^ m.val * 2 ^ (ℓ'.val + 1 - m.val) := by
          rw [← pow_add, show m.val + (ℓ'.val + 1 - m.val) = ℓ'.val + 1 by omega]
        rw [hpow] at hdvd
        have hd2 : 2 ^ (ℓ'.val + 1 - m.val) ∣ 2 * jm.val + 1 :=
          (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ m.val)).mp hdvd
        have h2 : 2 ∣ 2 * jm.val + 1 := (dvd_pow_self 2 (by omega)).trans hd2
        omega
      obtain ⟨b₀, hb₀⟩ := (Finset.mem_filter.mp hs₀).2
      obtain ⟨b₁, hb₁⟩ := (Finset.mem_filter.mp hs₁).2
      exact hno_span ⟨b₀, (Finset.mem_inter.mp hb₀).1, b₁, (Finset.mem_inter.mp hb₁).1,
        s₀, s₁, (Finset.mem_inter.mp hb₀).2, (Finset.mem_inter.mp hb₁).2,
        m, jm, hm_gt, by omega, by omega⟩
    have hdiff_le : x_max - x_min ≤ 2 ^ (ℓ'.val + 1) := by
      by_contra hgt
      push Not at hgt
      let W := 2 ^ (ℓ'.val + 1)
      have hW_pos : 0 < W := by positivity
      let nextMult := (x_min / W + 1) * W
      have h1 : x_min < nextMult := by
        have hdm := Nat.div_add_mod x_min W
        have hml := Nat.mod_lt x_min hW_pos
        have hcm : (x_min / W) * W = W * (x_min / W) := mul_comm _ _
        dsimp only [nextMult]; rw [add_mul, one_mul, hcm]; omega
      have h2 : nextMult < x_max := by
        have hdle := Nat.div_mul_le_self x_min W
        have hWeq : W = 2 ^ (ℓ'.val + 1) := rfl
        dsimp only [nextMult]; rw [add_mul, one_mul]; omega
      exact hno_mult nextMult h1 h2 (dvd_mul_left W _)
    have hX_sub : X ⊆ Finset.Icc x_min (x_min + 2 ^ (ℓ'.val + 1)) := by
      intro x hx
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le X x hx, by
        have := Finset.le_max' X x hx; omega⟩
    have hX_card : X.card ≤ 2 ^ (ℓ'.val + 1) + 1 := by
      calc X.card ≤ (Finset.Icc x_min (x_min + 2 ^ (ℓ'.val + 1))).card :=
            Finset.card_le_card hX_sub
        _ = 2 ^ (ℓ'.val + 1) + 1 := by simp [Nat.card_Icc]; omega
    have hSB_card : S_B.card ≤ 2 * X.card := by
      have hmap : S_B.card ≤ ((Finset.univ : Finset Bool) ×ˢ X).card := by
        have hinj : Set.InjOn (fun s : SquareIdx ℓ ↦ (s.top, xCoord s.height.val s.pos.val))
            (S_B : Set _) := by
          intro a _ b _ heq
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hi, hj⟩ := xCoord_inj heq.2
          exact SquareIdx.ext_val heq.1 hi hj
        rw [← Finset.card_image_of_injOn hinj]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
      simpa using hmap
    have hcard_le : B.card ≤ 14 * (2 * (2 ^ (ℓ'.val + 1) + 1)) := by
      calc B.card ≤ (S_B.biUnion (flatTreeBlueAt ε δ)).card := Finset.card_le_card hB_sub
        _ ≤ ∑ s ∈ S_B, (flatTreeBlueAt ε δ s).card := Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ S_B, 14 := Finset.sum_le_sum fun s _ ↦ card_flatTreeBlueAt_le ε δ s
        _ = S_B.card * 14 := by simp
        _ ≤ (2 * (2 ^ (ℓ'.val + 1) + 1)) * 14 := Nat.mul_le_mul_right 14 (by omega)
        _ = 14 * (2 * (2 ^ (ℓ'.val + 1) + 1)) := by ring
    have h2pow : 2 ^ (ℓ'.val + 1) = 2 * 2 ^ ℓ'.val := by rw [pow_succ]; ring
    have hrc : 2 * redCount ℓ'.val = 128 * 2 ^ ℓ'.val := by
      simp only [redCount_eq]; rw [pow_add]; norm_num; ring
    have hpos : 1 ≤ 2 ^ ℓ'.val := Nat.one_le_two_pow
    omega

/-! ### Red Candidate Island Size Bound (via Observations 1, 2, 3) -/

/-- Every red monochromatic island disjoint from all active barriers (`m > ℓ'`) that is NOT in
`verticalRedLayer R ℓ'` has strictly fewer than `2 * redCount ℓ'` points (`main.tex:270-297`). -/
theorem red_candidate_card_lt {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε)
    (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hObs1 : ∀ s₁ s₂ s₃ : SquareIdx ℓ,
      s₁.top = s₂.top → s₁.height = s₂.height → s₁.pos.val < s₂.pos.val →
      (s₃.top ≠ s₁.top ∨ s₃.height ≠ s₁.height) →
      ∀ p₁ p₂ p₃ : Point,
        dist p₁ (squareCenter s₁) < δ / 2 →
        dist p₂ (squareCenter s₂) < δ / 2 →
        dist p₃ (squareCenter s₃) < δ / 2 →
        ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point))
    (hObs2 : ∀ (i : Fin ℓ) (j : Fin (2 ^ (ℓ - 1 - i.val))) (s₃ : SquareIdx ℓ),
      s₃ ≠ ⟨true, i, j⟩ → s₃ ≠ ⟨false, i, j⟩ →
      ∀ p₁ p₂ p₃ : Point,
        dist p₁ (squareCenter ⟨true, i, j⟩) < δ / 2 →
        dist p₂ (squareCenter ⟨false, i, j⟩) < δ / 2 →
        dist p₃ (squareCenter s₃) < δ / 2 →
        ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point))
    (hObs3 : ∀ s₁ s₂ s₃ : SquareIdx ℓ,
      0 < s₁.height.val →
      s₂.height.val = s₁.height.val - 1 →
      (s₂.pos.val = 2 * s₁.pos.val ∨ s₂.pos.val = 2 * s₁.pos.val + 1) →
      s₃.height.val ≤ s₁.height.val →
      xCoord s₁.height.val s₁.pos.val - 2 ^ s₁.height.val <
        xCoord s₃.height.val s₃.pos.val →
      xCoord s₃.height.val s₃.pos.val <
        xCoord s₁.height.val s₁.pos.val + 2 ^ s₁.height.val →
      s₃ ≠ s₁ → s₃ ≠ s₂ →
      ∀ p₁ p₂ p₃ : Point,
        dist p₁ (squareCenter s₁) < δ / 2 →
        dist p₂ (squareCenter s₂) < δ / 2 →
        dist p₃ (squareCenter s₃) < δ / 2 →
        ∃ b ∈ flatTreeBlueSet ℓ ε δ, b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R)
    (ℓ' : Fin ℓ) {I : Finset Point}
    (hI : IsMonochromaticIsland (flatTreePoints ε δ R) (flatTreeColor R) I)
    (hI_red : ∀ p ∈ I, p ∈ flatTreeRedSet R)
    (hI_disj : ∀ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))), ℓ'.val < m.val →
      Disjoint (convexHull ℝ (I : Set Point))
        (convexHull ℝ (verticalRedIsland R m jm : Set Point)))
    (hI_not : I ∉ verticalRedLayer R ℓ') :
    I.card < 2 * redCount ℓ'.val := by
  classical
  have hR' := isValidFlatTreeRed_iff.mp hR
  let S_I : Finset (SquareIdx ℓ) := Finset.univ.filter fun s ↦ (I ∩ R s).Nonempty
  have hI_sub : I ⊆ S_I.biUnion R := by
    intro p hpI
    rcases mem_flatTreeRedSet_iff.mp (hI_red p hpI) with ⟨s, hps⟩
    exact Finset.mem_biUnion.mpr ⟨s,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_inter.mpr ⟨hpI, hps⟩⟩⟩, hps⟩
  have hno_blue_tri : ∀ {p₁ p₂ p₃ : Point}, p₁ ∈ I → p₂ ∈ I → p₃ ∈ I →
      ∀ b ∈ flatTreeBlueSet ℓ ε δ, b ∉ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
    intro p₁ p₂ p₃ h1 h2 h3 b hbB hbH
    have hbI : b ∈ I := hI.mem_of_mem_convexHull (mem_flatTreePoints_iff.mpr (Or.inr hbB))
      (convexHull_mono (by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption) hbH)
    exact Finset.disjoint_left.mp (disjoint_red_blue hδ hδε hε_small hδ_small hR)
      (hI_red b hbI) hbB
  have hSI_h : ∀ s ∈ S_I, s.height.val ≤ ℓ'.val := by
    intro s hs
    by_contra hgt
    push Not at hgt
    obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨hpI, hps⟩ := Finset.mem_inter.mp hp
    have hpV : p ∈ verticalRedIsland R s.height s.pos := by
      rw [mem_verticalRedIsland_iff]
      cases ht : s.top
      · left
        have hseq : s = ⟨false, s.height, s.pos⟩ := SquareIdx.ext_val ht rfl rfl
        rwa [← hseq]
      · right
        have hseq : s = ⟨true, s.height, s.pos⟩ := SquareIdx.ext_val ht rfl rfl
        rwa [← hseq]
    exact Set.disjoint_left.mp (hI_disj s.height s.pos hgt)
      (subset_convexHull ℝ _ hpI) (subset_convexHull ℝ _ hpV)
  have hSI_ne : S_I.Nonempty := by
    obtain ⟨p, hpI⟩ := hI.nonempty
    rcases mem_flatTreeRedSet_iff.mp (hI_red p hpI) with ⟨s, hps⟩
    exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, Finset.mem_inter.mpr ⟨hpI, hps⟩⟩⟩⟩
  obtain ⟨s_base, hs_base⟩ := hSI_ne
  let W := 2 ^ (ℓ'.val + 1)
  have hW_pos : 0 < W := by positivity
  let k₀ := xCoord s_base.height.val s_base.pos.val / W
  have hk₀_lt : k₀ < 2 ^ (ℓ - 1 - ℓ'.val) := by
    have hlt := xCoord_lt s_base.height s_base.pos
    have hprod : 2 ^ ℓ = 2 ^ (ℓ - 1 - ℓ'.val) * W := by
      dsimp only [W]; rw [← pow_add]; congr 1; omega
    exact (Nat.div_lt_iff_lt_mul hW_pos).mpr (by linarith)
  let j₀ : Fin (2 ^ (ℓ - 1 - ℓ'.val)) := ⟨k₀, hk₀_lt⟩
  have hSI_region : ∀ s ∈ S_I,
      k₀ * W < xCoord s.height.val s.pos.val ∧
        xCoord s.height.val s.pos.val < (k₀ + 1) * W := by
    have hno_div : ∀ s ∈ S_I, ¬ (W ∣ xCoord s.height.val s.pos.val) := by
      intro s hs hdvd
      have hle := hSI_h s hs
      have hrew : xCoord s.height.val s.pos.val = 2 ^ s.height.val * (2 * s.pos.val + 1) := by
        simp only [xCoord_eq]; rw [pow_succ]; ring
      rw [hrew] at hdvd
      have hpow : W = 2 ^ s.height.val * 2 ^ (ℓ'.val + 1 - s.height.val) := by
        dsimp only [W]
        rw [← pow_add, show s.height.val + (ℓ'.val + 1 - s.height.val) = ℓ'.val + 1 by omega]
      rw [hpow] at hdvd
      have hd2 : 2 ^ (ℓ'.val + 1 - s.height.val) ∣ 2 * s.pos.val + 1 :=
        (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ s.height.val)).mp hdvd
      have h2 : 2 ∣ 2 * s.pos.val + 1 := (dvd_pow_self 2 (by omega)).trans hd2
      omega
    have hno_cross : ∀ sa ∈ S_I, ∀ sb ∈ S_I,
        ∀ x : ℕ, xCoord sa.height.val sa.pos.val < x → x < xCoord sb.height.val sb.pos.val →
          ¬ (W ∣ x) := by
      intro sa hsa sb hsb x hx1 hx2 hdvd
      have hx_lt : x < 2 ^ ℓ := lt_trans hx2 (xCoord_lt sb.height sb.pos)
      obtain ⟨m, jm, hxm⟩ := xCoord_surj (by omega) hx_lt
      have hm_gt : ℓ'.val < m.val := by
        by_contra hle
        push Not at hle
        rw [← hxm] at hdvd
        have hrew : xCoord m.val jm.val = 2 ^ m.val * (2 * jm.val + 1) := by
          simp only [xCoord_eq]; rw [pow_succ]; ring
        rw [hrew] at hdvd
        have hpow : W = 2 ^ m.val * 2 ^ (ℓ'.val + 1 - m.val) := by
          dsimp only [W]
          rw [← pow_add, show m.val + (ℓ'.val + 1 - m.val) = ℓ'.val + 1 by omega]
        rw [hpow] at hdvd
        have h2 : 2 ∣ 2 * jm.val + 1 := (dvd_pow_self 2 (by omega)).trans
          ((Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ m.val)).mp hdvd)
        omega
      obtain ⟨m', jm', hlo', hhi', hd0, hd1, hmax⟩ := exists_max_height_between
        (xCoord_pos sa.height.val sa.pos.val) (by omega) (xCoord_lt sb.height sb.pos) (by omega)
      have hm'_gt : ℓ'.val < m'.val := lt_of_lt_of_le hm_gt (hmax m jm (by omega) (by omega)).1
      obtain ⟨pa, hpa⟩ := (Finset.mem_filter.mp hsa).2
      obtain ⟨pb, hpb⟩ := (Finset.mem_filter.mp hsb).2
      obtain ⟨hpaI, hpas⟩ := Finset.mem_inter.mp hpa
      obtain ⟨hpbI, hpbs⟩ := Finset.mem_inter.mp hpb
      have hpa_c := redPt_in_open_ball_coords hR hpas
      have hpb_c := redPt_in_open_ball_coords hR hpbs
      obtain ⟨z, hz_seg, hz_V⟩ := barrier_crossing_min_lt (s₀ := sa) (s₁ := sb)
        (b₀ := pa) (b₁ := pb)
        hδ hδε hε_small hR
        ⟨by linarith [hpa_c.1], by linarith [hpa_c.2]⟩
        ⟨by linarith [hpb_c.1], by linarith [hpb_c.2]⟩
        hlo' hhi' hd0 hd1 (Or.inl (lt_of_le_of_lt (hSI_h sa hsa) hm'_gt))
      have hzI : z ∈ convexHull ℝ (I : Set Point) :=
        segment_subset_convexHull (Finset.mem_coe.mpr hpaI) (Finset.mem_coe.mpr hpbI) hz_seg
      exact Set.disjoint_left.mp (hI_disj m' jm' hm'_gt) hzI hz_V
    have hbase_lo : k₀ * W < xCoord s_base.height.val s_base.pos.val := by
      have hmod := Nat.div_add_mod (xCoord s_base.height.val s_base.pos.val) W
      have hne0 : xCoord s_base.height.val s_base.pos.val % W ≠ 0 := fun h ↦
        hno_div s_base hs_base (Nat.dvd_of_mod_eq_zero h)
      have : k₀ * W = W * (xCoord s_base.height.val s_base.pos.val / W) := by
        dsimp only [k₀]; ring
      omega
    have hbase_hi : xCoord s_base.height.val s_base.pos.val < (k₀ + 1) * W := by
      have hmod := Nat.div_add_mod (xCoord s_base.height.val s_base.pos.val) W
      have hlt := Nat.mod_lt (xCoord s_base.height.val s_base.pos.val) hW_pos
      have : (k₀ + 1) * W = W * (xCoord s_base.height.val s_base.pos.val / W) + W := by
        dsimp only [k₀]; ring
      omega
    intro s hs
    constructor
    · by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hno_div s hs (heq ▸ dvd_mul_left W k₀)
      · exact hno_cross s hs s_base hs_base (k₀ * W) hlt hbase_lo (dvd_mul_left W k₀)
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hlt
      · exact hno_div s hs (heq ▸ dvd_mul_left W (k₀ + 1))
      · exact hno_cross s_base hs_base s hs ((k₀ + 1) * W) hbase_hi hlt
          (dvd_mul_left W (k₀ + 1))
  have hI_card_sum : I.card ≤ ∑ s ∈ S_I, redCount s.height.val := by
    calc I.card ≤ (S_I.biUnion R).card := Finset.card_le_card hI_sub
      _ ≤ ∑ s ∈ S_I, (R s).card := Finset.card_biUnion_le
      _ = ∑ s ∈ S_I, redCount s.height.val := Finset.sum_congr rfl fun s _ ↦ (hR' s).1
  let sTop : SquareIdx ℓ := ⟨true, ℓ', j₀⟩
  let sBot : SquareIdx ℓ := ⟨false, ℓ', j₀⟩
  have htop_eq : ∀ s ∈ S_I, s.height.val = ℓ'.val → s = sTop ∨ s = sBot := by
    intro s hs hh
    have hreg := hSI_region s hs
    have hx_eq : xCoord s.height.val s.pos.val = 2 ^ ℓ'.val + s.pos.val * W := by
      simp only [xCoord_eq, hh, W]
    rw [hx_eq] at hreg
    have hW2 : W = 2 * 2 ^ ℓ'.val := by dsimp only [W]; rw [pow_succ]; ring
    have hpos_eq : s.pos.val = k₀ := by
      have h1 : k₀ * W < 2 ^ ℓ'.val + s.pos.val * W := hreg.1
      have h2 : 2 ^ ℓ'.val + s.pos.val * W < (k₀ + 1) * W := hreg.2
      have h2pow_pos : 0 < 2 ^ ℓ'.val := by positivity
      have hle1 : k₀ ≤ s.pos.val := by
        by_contra hlt; push Not at hlt
        have : (s.pos.val + 1) * W ≤ k₀ * W := Nat.mul_le_mul_right W hlt
        rw [add_mul, one_mul] at this; omega
      have hle2 : s.pos.val ≤ k₀ := by
        by_contra hgt; push Not at hgt
        have : (k₀ + 1) * W ≤ s.pos.val * W := Nat.mul_le_mul_right W hgt
        omega
      omega
    cases ht : s.top
    · right; exact SquareIdx.ext_val ht hh hpos_eq
    · left; exact SquareIdx.ext_val ht hh hpos_eq
  have hObs1_layer : (∃ s_a ∈ S_I, ∃ s_b ∈ S_I, s_a.top ≠ s_b.top ∨ s_a.height ≠ s_b.height) →
      ∀ (t : Bool) (i : Fin ℓ),
        (S_I.filter fun s ↦ s.top = t ∧ s.height = i).card ≤ 1 := by
    intro ⟨sa, hsa, sb, hsb, hdiff⟩ t i
    rw [Finset.card_le_one]
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨hs₁I, ht₁, hh₁⟩ := Finset.mem_filter.mp hs₁
    obtain ⟨hs₂I, ht₂, hh₂⟩ := Finset.mem_filter.mp hs₂
    by_contra hne
    have hpos_ne : s₁.pos.val ≠ s₂.pos.val := fun hp ↦
      hne (SquareIdx.ext_val (ht₁.trans ht₂.symm) (congr_arg Fin.val (hh₁.trans hh₂.symm)) hp)
    have hex_other : ∃ s₃ ∈ S_I, s₃.top ≠ t ∨ s₃.height ≠ i := by
      by_cases ha : sa.top ≠ t ∨ sa.height ≠ i
      · exact ⟨sa, hsa, ha⟩
      · push Not at ha
        refine ⟨sb, hsb, ?_⟩
        rcases hdiff with h1 | h2
        · left; exact fun hb ↦ h1 (ha.1.trans hb.symm)
        · right; exact fun hb ↦ h2 (ha.2.trans hb.symm)
    obtain ⟨s₃, hs₃, h3diff⟩ := hex_other
    obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hs₁I).2
    obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hs₂I).2
    obtain ⟨p₃, hp₃⟩ := (Finset.mem_filter.mp hs₃).2
    obtain ⟨hp₁I, hp₁R⟩ := Finset.mem_inter.mp hp₁
    obtain ⟨hp₂I, hp₂R⟩ := Finset.mem_inter.mp hp₂
    obtain ⟨hp₃I, hp₃R⟩ := Finset.mem_inter.mp hp₃
    rcases lt_or_gt_of_ne hpos_ne with hlt | hgt
    · obtain ⟨b, hbB, hbH⟩ := hObs1 s₁ s₂ s₃ (ht₁.trans ht₂.symm) (hh₁.trans hh₂.symm) hlt
        (by
          rcases h3diff with h | h <;>
            [exact Or.inl (ht₁.symm ▸ h); exact Or.inr (hh₁.symm ▸ h)])
        p₁ p₂ p₃ ((hR' s₁).2 p₁ hp₁R) ((hR' s₂).2 p₂ hp₂R) ((hR' s₃).2 p₃ hp₃R)
      exact hno_blue_tri hp₁I hp₂I hp₃I b hbB hbH
    · obtain ⟨b, hbB, hbH⟩ := hObs1 s₂ s₁ s₃ (ht₂.trans ht₁.symm) (hh₂.trans hh₁.symm) hgt
        (by
          rcases h3diff with h | h <;>
            [exact Or.inl (ht₂.symm ▸ h); exact Or.inr (hh₂.symm ▸ h)])
        p₂ p₁ p₃ ((hR' s₂).2 p₂ hp₂R) ((hR' s₁).2 p₁ hp₁R) ((hR' s₃).2 p₃ hp₃R)
      exact hno_blue_tri hp₂I hp₁I hp₃I b hbB hbH
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, redCount i + 64 = 2 ^ (n + 6) := by
    intro n
    induction n with
    | zero => simp [redCount_eq]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 : redCount k = 2 ^ (k + 6) := rfl
      have h2 : 2 ^ (k + 1 + 6) = 2 ^ (k + 6) + 2 ^ (k + 6) := by
        rw [show k + 1 + 6 = (k + 6) + 1 by omega, pow_succ]; ring
      omega
  -- Unified Case 2 helper: exactly one of `sTop`, `sBot` lies in `S_I`.
  have hsingle_top : ∀ btop : Bool,
      let s_top : SquareIdx ℓ := ⟨btop, ℓ', j₀⟩
      s_top ∈ S_I → (⟨!btop, ℓ', j₀⟩ : SquareIdx ℓ) ∉ S_I →
      I.card < 2 * redCount ℓ'.val := by
    intro btop s_top htop_in hbot_out
    have hother_lt : ∀ s ∈ S_I, s ≠ s_top → s.height.val < ℓ'.val := by
      intro s hs hne
      rcases eq_or_lt_of_le (hSI_h s hs) with hh | hlt
      · rcases htop_eq s hs hh with rfl | rfl
        · cases btop
          · exact absurd hs hbot_out
          · exact absurd rfl hne
        · cases btop
          · exact absurd rfl hne
          · exact absurd hs hbot_out
      · exact hlt
    by_cases hchild : ∃ s₂ ∈ S_I, s₂.height.val + 1 = ℓ'.val
    · obtain ⟨s₂, hs₂, hs₂h⟩ := hchild
      have hℓ'_pos : 0 < ℓ'.val := by omega
      have h2j : s₂.pos.val = 2 * j₀.val ∨ s₂.pos.val = 2 * j₀.val + 1 := by
        have hreg := hSI_region s₂ hs₂
        have hx2 : xCoord s₂.height.val s₂.pos.val =
            2 ^ (ℓ'.val - 1) + s₂.pos.val * 2 ^ ℓ'.val := by
          dsimp only [xCoord_eq]
          congr 1
          · rw [show s₂.height.val = ℓ'.val - 1 by omega]
          · rw [hs₂h]
        rw [hx2] at hreg
        have hW2 : W = 2 * 2 ^ ℓ'.val := by dsimp only [W]; rw [pow_succ]; ring
        have h2pow : 2 ^ ℓ'.val = 2 * 2 ^ (ℓ'.val - 1) := by
          conv_lhs => rw [show ℓ'.val = (ℓ'.val - 1) + 1 by omega, pow_succ, mul_comm]
        have hpos : 0 < 2 ^ (ℓ'.val - 1) := by positivity
        have hlo_p : 2 * j₀.val ≤ s₂.pos.val := by
          by_contra hlt; push Not at hlt
          have : (s₂.pos.val + 1) * 2 ^ ℓ'.val ≤ 2 * j₀.val * 2 ^ ℓ'.val :=
            Nat.mul_le_mul_right _ hlt
          have h1 : k₀ * W = 2 * j₀.val * 2 ^ ℓ'.val := by dsimp only [j₀]; rw [hW2]; ring
          rw [add_mul, one_mul] at this; omega
        have hhi_p : s₂.pos.val ≤ 2 * j₀.val + 1 := by
          by_contra hgt; push Not at hgt
          have : (2 * j₀.val + 2) * 2 ^ ℓ'.val ≤ s₂.pos.val * 2 ^ ℓ'.val :=
            Nat.mul_le_mul_right _ (by omega)
          have h1 : (k₀ + 1) * W = (2 * j₀.val + 2) * 2 ^ ℓ'.val := by
            dsimp only [j₀]; rw [hW2]; ring
          omega
        omega
      have hsub2 : S_I ⊆ {s_top, s₂} := by
        intro s₃ hs₃
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hneither
        push Not at hneither
        have hreg3 := hSI_region s₃ hs₃
        have hxtop : xCoord ℓ'.val j₀.val = k₀ * W + 2 ^ ℓ'.val := by
          simp only [xCoord_eq]; dsimp only [j₀, W]; ring
        have hW2 : W = 2 * 2 ^ ℓ'.val := by dsimp only [W]; rw [pow_succ]; ring
        obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp htop_in).2
        obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hs₂).2
        obtain ⟨p₃, hp₃⟩ := (Finset.mem_filter.mp hs₃).2
        obtain ⟨b, hbB, hbH⟩ := hObs3 s_top s₂ s₃ hℓ'_pos (by dsimp only [s_top]; omega) h2j
          (hSI_h s₃ hs₃)
          (by dsimp only [s_top]; rw [hxtop]; omega)
          (by
            dsimp only [s_top]; rw [hxtop]
            have : (k₀ + 1) * W = k₀ * W + 2 * 2 ^ ℓ'.val := by rw [hW2]; ring
            omega)
          hneither.1 hneither.2 p₁ p₂ p₃
          ((hR' s_top).2 p₁ (Finset.mem_inter.mp hp₁).2)
          ((hR' s₂).2 p₂ (Finset.mem_inter.mp hp₂).2)
          ((hR' s₃).2 p₃ (Finset.mem_inter.mp hp₃).2)
        exact hno_blue_tri (Finset.mem_inter.mp hp₁).1 (Finset.mem_inter.mp hp₂).1
          (Finset.mem_inter.mp hp₃).1 b hbB hbH
      have hsum_le : ∑ s ∈ S_I, redCount s.height.val ≤
          redCount ℓ'.val + redCount (ℓ'.val - 1) := by
        calc ∑ s ∈ S_I, redCount s.height.val
            ≤ ∑ s ∈ ({s_top, s₂} : Finset (SquareIdx ℓ)), redCount s.height.val :=
              Finset.sum_le_sum_of_subset hsub2
          _ ≤ redCount s_top.height.val + redCount s₂.height.val := by
              by_cases h : s_top = s₂
              · subst h; simp
              · rw [Finset.sum_pair h]
          _ = redCount ℓ'.val + redCount (ℓ'.val - 1) := by
              rw [show s₂.height.val = ℓ'.val - 1 by omega]
      have hrc_lt : redCount (ℓ'.val - 1) < redCount ℓ'.val := by
        simp only [redCount_eq]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    · push Not at hchild
      by_cases honly : S_I = {s_top}
      · have : I.card ≤ redCount ℓ'.val := by simpa [honly] using hI_card_sum
        have : 0 < redCount ℓ'.val := by simp only [redCount_eq]; positivity
        omega
      · obtain ⟨s_oth, hs_oth, hne_oth⟩ : ∃ s ∈ S_I, s ≠ s_top := by
          by_contra hall; push Not at hall
          apply honly; ext s; simp only [Finset.mem_singleton]
          exact ⟨hall s, fun h ↦ h ▸ htop_in⟩
        have hoth_lt : s_oth.height.val < ℓ'.val := hother_lt s_oth hs_oth hne_oth
        have hlayer1 := hObs1_layer
          ⟨s_top, htop_in, s_oth, hs_oth,
            Or.inr (by intro h; have := congr_arg Fin.val h; dsimp only [s_top] at this; omega)⟩
        have hℓ'2 : 2 ≤ ℓ'.val := by have := hchild s_oth hs_oth; omega
        have hsum_rest : ∑ s ∈ S_I.erase s_top, redCount s.height.val ≤
            2 * ∑ i ∈ Finset.range (ℓ'.val - 1), redCount i := by
          let Lset := (Finset.univ : Finset Bool) ×ˢ (Finset.range (ℓ'.val - 1))
          have hsub_u : S_I.erase s_top ⊆ Lset.biUnion fun ti ↦
              S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2 := by
            intro s hs
            obtain ⟨hne, hsI⟩ := Finset.mem_erase.mp hs
            have hlt := hother_lt s hsI hne
            have hne1 := hchild s hsI
            refine Finset.mem_biUnion.mpr ⟨(s.top, s.height.val),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩,
              Finset.mem_filter.mpr ⟨hsI, rfl, rfl⟩⟩
          have hdisj_u : (Lset : Set (Bool × ℕ)).PairwiseDisjoint fun ti ↦
              S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2 := by
            intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro s ha hb
            exact hab (Prod.ext
              ((Finset.mem_filter.mp ha).2.1.symm.trans (Finset.mem_filter.mp hb).2.1)
              ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2))
          calc ∑ s ∈ S_I.erase s_top, redCount s.height.val
              ≤ ∑ ti ∈ Lset, ∑ s ∈ (S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2),
                  redCount s.height.val :=
                (Finset.sum_le_sum_of_subset hsub_u).trans (Finset.sum_biUnion hdisj_u).le
            _ ≤ ∑ ti ∈ Lset, redCount ti.2 := by
                apply Finset.sum_le_sum
                intro ⟨t, i⟩ hti
                have hi : i < ℓ := lt_trans (Finset.mem_range.mp (Finset.mem_product.mp hti).2)
                  (by omega)
                have hfeq : (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i) =
                    (S_I.filter fun s ↦ s.top = t ∧ s.height = ⟨i, hi⟩) := by
                  ext s; simp [Fin.ext_iff]
                have hcard1 := hfeq ▸ hlayer1 t ⟨i, hi⟩
                calc ∑ s ∈ (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i),
                      redCount s.height.val
                    = ∑ _s ∈ (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i), redCount i :=
                      Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.2]
                  _ = (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i).card * redCount i := by
                      simp
                  _ ≤ 1 * redCount i := Nat.mul_le_mul_right _ hcard1
                  _ = redCount i := one_mul _
            _ = 2 * ∑ i ∈ Finset.range (ℓ'.val - 1), redCount i := by
                simp only [Lset, Finset.sum_product, Finset.sum_const, Finset.card_univ,
                  Fintype.card_bool, smul_eq_mul]
        have hsplit : ∑ s ∈ S_I, redCount s.height.val =
            redCount ℓ'.val + ∑ s ∈ S_I.erase s_top, redCount s.height.val := by
          rw [← Finset.add_sum_erase S_I (fun s ↦ redCount s.height.val) htop_in]
        have hgeom_val := hgeom (ℓ'.val - 1)
        have h2pow_eq : 2 ^ (ℓ'.val - 1 + 6) * 2 = 2 ^ (ℓ'.val + 6) := by
          rw [← pow_succ, show ℓ'.val - 1 + 6 + 1 = ℓ'.val + 6 by omega]
        have hrc_eq : redCount ℓ'.val = 2 ^ (ℓ'.val + 6) := rfl
        omega
  by_cases hplus : sTop ∈ S_I <;> by_cases hminus : sBot ∈ S_I
  · -- Case 1: Both `sTop ∈ S_I` and `sBot ∈ S_I` → by Obs 2, `S_I ⊆ {sTop, sBot}`!
    have hsub_pair : S_I ⊆ {sTop, sBot} := by
      intro s₃ hs₃
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hneither
      push Not at hneither
      obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hplus).2
      obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hminus).2
      obtain ⟨p₃, hp₃⟩ := (Finset.mem_filter.mp hs₃).2
      obtain ⟨b, hbB, hbH⟩ := hObs2 ℓ' j₀ s₃ hneither.1 hneither.2 p₁ p₂ p₃
        ((hR' sTop).2 p₁ (Finset.mem_inter.mp hp₁).2)
        ((hR' sBot).2 p₂ (Finset.mem_inter.mp hp₂).2)
        ((hR' s₃).2 p₃ (Finset.mem_inter.mp hp₃).2)
      exact hno_blue_tri (Finset.mem_inter.mp hp₁).1 (Finset.mem_inter.mp hp₂).1
        (Finset.mem_inter.mp hp₃).1 b hbB hbH
    have hI_sub_V : I ⊆ verticalRedIsland R ℓ' j₀ := by
      intro p hpI
      rcases Finset.mem_biUnion.mp (hI_sub hpI) with ⟨s, hs, hps⟩
      rcases Finset.mem_insert.mp (hsub_pair hs) with rfl | hs'
      · exact mem_verticalRedIsland_iff.mpr (Or.inr hps)
      · rw [Finset.mem_singleton.mp hs'] at hps
        exact mem_verticalRedIsland_iff.mpr (Or.inl hps)
    have hne_V : I ≠ verticalRedIsland R ℓ' j₀ := fun heq ↦
      hI_not (mem_verticalRedLayer_iff.mpr ⟨j₀, heq.symm⟩)
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI_sub_V, hne_V⟩)
    rwa [verticalRedIsland_card hδ hδε hε_small hR ℓ' j₀] at hlt
  · exact hsingle_top true hplus hminus
  · exact hsingle_top false hminus hplus
  · -- Case 3: Neither `sTop` nor `sBot` is in `S_I`, so every `s ∈ S_I` has `s.height < ℓ'`.
    have hall_lt : ∀ s ∈ S_I, s.height.val < ℓ'.val := by
      intro s hs
      rcases eq_or_lt_of_le (hSI_h s hs) with hh | hlt
      · rcases htop_eq s hs hh with rfl | rfl
        · exact absurd hs hplus
        · exact absurd hs hminus
      · exact hlt
    by_cases hmulti : ∃ sa ∈ S_I, ∃ sb ∈ S_I, sa.top ≠ sb.top ∨ sa.height ≠ sb.height
    · have hlayer1 := hObs1_layer hmulti
      let Lset := (Finset.univ : Finset Bool) ×ˢ (Finset.range ℓ'.val)
      have hsub_u : S_I ⊆ Lset.biUnion fun ti ↦
          S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2 := by
        intro s hs
        exact Finset.mem_biUnion.mpr ⟨(s.top, s.height.val),
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (hall_lt s hs)⟩,
          Finset.mem_filter.mpr ⟨hs, rfl, rfl⟩⟩
      have hdisj_u : (Lset : Set (Bool × ℕ)).PairwiseDisjoint fun ti ↦
          S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2 := by
        intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro s ha hb
        exact hab (Prod.ext ((Finset.mem_filter.mp ha).2.1.symm.trans (Finset.mem_filter.mp hb).2.1)
          ((Finset.mem_filter.mp ha).2.2.symm.trans (Finset.mem_filter.mp hb).2.2))
      have hsum_le : ∑ s ∈ S_I, redCount s.height.val ≤
          2 * ∑ i ∈ Finset.range ℓ'.val, redCount i := by
        calc ∑ s ∈ S_I, redCount s.height.val
            ≤ ∑ ti ∈ Lset, ∑ s ∈ (S_I.filter fun s ↦ s.top = ti.1 ∧ s.height.val = ti.2),
                redCount s.height.val :=
              (Finset.sum_le_sum_of_subset hsub_u).trans (Finset.sum_biUnion hdisj_u).le
          _ ≤ ∑ ti ∈ Lset, redCount ti.2 := by
              apply Finset.sum_le_sum
              intro ⟨t, i⟩ hti
              have hi : i < ℓ := lt_trans (Finset.mem_range.mp (Finset.mem_product.mp hti).2)
                ℓ'.isLt
              have hfeq : (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i) =
                  (S_I.filter fun s ↦ s.top = t ∧ s.height = ⟨i, hi⟩) := by
                ext s; simp [Fin.ext_iff]
              have hcard1 := hfeq ▸ hlayer1 t ⟨i, hi⟩
              calc ∑ s ∈ (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i),
                    redCount s.height.val
                  = ∑ _s ∈ (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i), redCount i :=
                    Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.2]
                _ = (S_I.filter fun s ↦ s.top = t ∧ s.height.val = i).card * redCount i := by
                    simp
                _ ≤ 1 * redCount i := Nat.mul_le_mul_right _ hcard1
                _ = redCount i := one_mul _
          _ = 2 * ∑ i ∈ Finset.range ℓ'.val, redCount i := by
              simp only [Lset, Finset.sum_product, Finset.sum_const, Finset.card_univ,
                Fintype.card_bool, smul_eq_mul]
      have hgeom_val := hgeom ℓ'.val
      have hrc_eq : redCount ℓ'.val = 2 ^ (ℓ'.val + 6) := rfl
      omega
    · push Not at hmulti
      set i := s_base.height.val
      have hi_lt : i < ℓ'.val := hall_lt s_base hs_base
      have hcard_SI : S_I.card ≤ 2 ^ (ℓ'.val - i) := by
        let Pset := Finset.Ico (k₀ * 2 ^ (ℓ'.val - i)) ((k₀ + 1) * 2 ^ (ℓ'.val - i))
        have hinj : Set.InjOn (fun s : SquareIdx ℓ ↦ s.pos.val) (S_I : Set _) := by
          intro a ha b hb hp
          have ha' := hmulti a ha s_base hs_base
          have hb' := hmulti b hb s_base hs_base
          exact SquareIdx.ext_val (ha'.1.trans hb'.1.symm)
            (congr_arg Fin.val (ha'.2.trans hb'.2.symm)) hp
        have hsub_P : S_I.image (fun s ↦ s.pos.val) ⊆ Pset := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
          have hs_eq := hmulti s hs s_base hs_base
          have hreg := hSI_region s hs
          have hsh : s.height.val = i := congr_arg Fin.val hs_eq.2
          have hW_f : W = 2 ^ (ℓ'.val - i) * 2 ^ (i + 1) := by
            dsimp only [W]; rw [← pow_add]; congr 1; omega
          have hx_f : xCoord s.height.val s.pos.val = 2 ^ i + s.pos.val * 2 ^ (i + 1) := by
            simp only [xCoord_eq, hsh]
          rw [hx_f, hW_f] at hreg
          have h2pos : 0 < 2 ^ i := by positivity
          have h2s : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
          refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
          · by_contra hlt; push Not at hlt
            have : (s.pos.val + 1) * 2 ^ (i + 1) ≤ (k₀ * 2 ^ (ℓ'.val - i)) * 2 ^ (i + 1) :=
              Nat.mul_le_mul_right _ hlt
            have h1 : k₀ * (2 ^ (ℓ'.val - i) * 2 ^ (i + 1)) =
                (k₀ * 2 ^ (ℓ'.val - i)) * 2 ^ (i + 1) := by ring
            rw [add_mul, one_mul] at this; omega
          · by_contra hge; push Not at hge
            have : ((k₀ + 1) * 2 ^ (ℓ'.val - i)) * 2 ^ (i + 1) ≤ s.pos.val * 2 ^ (i + 1) :=
              Nat.mul_le_mul_right _ hge
            have h1 : (k₀ + 1) * (2 ^ (ℓ'.val - i) * 2 ^ (i + 1)) =
                ((k₀ + 1) * 2 ^ (ℓ'.val - i)) * 2 ^ (i + 1) := by ring
            omega
        calc S_I.card = (S_I.image fun s ↦ s.pos.val).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ Pset.card := Finset.card_le_card hsub_P
          _ = 2 ^ (ℓ'.val - i) := by
              simp only [Pset, Nat.card_Ico]; rw [add_mul, one_mul, Nat.add_sub_cancel_left]
      have hsum_le : ∑ s ∈ S_I, redCount s.height.val ≤ redCount ℓ'.val := by
        calc ∑ s ∈ S_I, redCount s.height.val
            = ∑ _s ∈ S_I, redCount i := Finset.sum_congr rfl fun s hs ↦ by
                rw [congr_arg Fin.val (hmulti s hs s_base hs_base).2]
          _ = S_I.card * redCount i := by simp
          _ ≤ 2 ^ (ℓ'.val - i) * 2 ^ (i + 6) := Nat.mul_le_mul_right _ hcard_SI
          _ = 2 ^ (ℓ'.val + 6) := by rw [← pow_add]; congr 1; omega
          _ = redCount ℓ'.val := rfl
      have hrc_pos : 0 < redCount ℓ'.val := by simp only [redCount_eq]; positivity
      omega

end Papers.arxiv_2402_13340
