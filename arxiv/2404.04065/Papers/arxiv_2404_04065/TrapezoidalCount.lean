module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.TrapezoidalMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Trapezoidal Map Insertion Counting Bound

Proves `card_destroyed_le_created_add_two`: inserting a single segment `e ∉ S` into `S` destroys at
most `|𝒯(insert e S) \ 𝒯(S)| + 2` trapezoids.
-/

public section

namespace Papers.arxiv_2404_04065


/-- When inserting `e ∉ S` into `S`, the number of destroyed trapezoids `|𝒯(S) \ 𝒯(insert e S)|`
is at most `|𝒯(insert e S) \ 𝒯(S)| + 2`. -/
theorem card_destroyed_le_created_add_two {M : ℕ} {segs : Fin M → PlanarSeg}
    (hnc : NonCrossing segs) (S : Finset (Fin M)) {e : Fin M} (he : e ∉ S) :
    ((trapKeys segs S : Set (TrapKey M)) \
        (trapKeys segs (insert e S) : Set (TrapKey M))).ncard ≤
      ((trapKeys segs (insert e S) : Set (TrapKey M)) \
        (trapKeys segs S : Set (TrapKey M))).ncard + 2 := by
  classical
  rw [← Finset.coe_sdiff, ← Finset.coe_sdiff, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let S' := insert e S
  let Old := trapKeys segs S \ trapKeys segs S'
  let New := trapKeys segs S' \ trapKeys segs S
  let Tag := TrapKey M ⊕ Bool
  let target : Finset Tag := (New.image Sum.inl) ∪ (({false, true} : Finset Bool).image Sum.inr)
  have htarget_card : target.card ≤ New.card + 2 := by
    calc target.card
        ≤ (New.image Sum.inl).card + (({false, true} : Finset Bool).image Sum.inr).card :=
          Finset.card_union_le _ _
      _ ≤ New.card + ({false, true} : Finset Bool).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = New.card + 2 := by simp
  have hnew_of_mem : ∀ {K : TrapKey M} {q : ℝ × ℝ}, K ∈ Old → IsGenericFor segs S' q →
      q ∈ trapRegion segs K → trapKey segs S' q ∈ New := by
    intro K q hK hq_gen hq_reg
    obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp (Finset.mem_sdiff.mp hK).1
    have hq_genS := hq_gen.mono (Finset.subset_insert e S)
    have hKq := trapKey_eq_of_mem_trapRegion hnc hp hq_genS hq_reg
    refine Finset.mem_sdiff.mpr ⟨mem_trapKeys_iff.mpr ⟨q, hq_gen, rfl⟩, fun hmemS ↦ ?_⟩
    obtain ⟨r, hr, hr_eq⟩ := mem_trapKeys_iff.mp hmemS
    have heq : trapKey segs S p = trapKey segs S' q := by
      rw [← hKq, trapKey_eq_of_mem_trapRegion hnc hr hq_genS (hr_eq ▸ mem_trapRegion_self), hr_eq]
    exact (Finset.mem_sdiff.mp hK).2 (heq ▸ mem_trapKeys_iff.mpr ⟨q, hq_gen, rfl⟩)
  have hclaim : ∀ K ∈ Old,
      (∃ xL, K.leftX = some xL ∧ (segs e).lo = some xL ∧
        (∀ ib, K.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
        (∀ it, K.top = some it → (segs e).eval xL < (segs it).eval xL)) ∨
      (∃ xL, K.leftX = some xL ∧ (segs e).hi = some xL ∧
        (∀ ib, K.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
        (∀ it, K.top = some it → (segs e).eval xL < (segs it).eval xL)) ∨
      (∃ K' ∈ New, K'.leftX = K.leftX ∧
        ∃ q, IsGenericFor segs S' q ∧ q ∈ trapRegion segs K ∧ trapKey segs S' q = K') := by
    intro K hK
    obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp (Finset.mem_sdiff.mp hK).1
    cases hl : leftBound segs S p with
    | none =>
      let badX := insert p.1 (segXCoords segs S')
      let x₀ : ℝ := badX.min' (Finset.insert_nonempty _ _) - 1
      have hx₀_lt : ∀ x ∈ segXCoords segs S', x₀ < x := fun x hx ↦ by
        have := Finset.min'_le badX x (Finset.mem_insert_of_mem hx); linarith
      have hx₀_ltp : x₀ < p.1 := by
        have := Finset.min'_le badX p.1 (Finset.mem_insert_self _ _); linarith
      obtain ⟨y₀, hy₀⟩ := (trapRegion_vertical_nonempty hnc hp
        (fun _ hl' ↦ by rw [hl] at hl'; simp at hl')
        (fun r hr ↦ lt_trans (show x₀ - 1 < p.1 by linarith [hx₀_ltp])
          (rightBound_spec hr).2.1)).2.2.2
      obtain ⟨q, ⟨hq_reg, hqx⟩, hq_gen⟩ := exists_generic_in_open segs S'
        ((isOpen_trapRegion segs _).inter (isOpen_lt continuous_fst continuous_const))
        ⟨(x₀ - 1, y₀), hy₀, by change x₀ - 1 < x₀; linarith⟩
      right; right
      refine ⟨trapKey segs S' q, hnew_of_mem hK hq_gen hq_reg, ?_, q, hq_gen, hq_reg, rfl⟩
      simp only [trapKey_leftX, hl]
      cases hlq : leftBound segs S' q with
      | none => rfl
      | some lq =>
        have hqx' : q.1 < x₀ := hqx
        exfalso; linarith [hx₀_lt lq (leftBound_spec hlq).1, (leftBound_spec hlq).2.1, hqx']
    | some xL =>
      let after := (insert p.1 (segXCoords segs S')).filter (fun x ↦ xL < x)
      have hafter_ne : after.Nonempty :=
        ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (leftBound_spec hl).2.1⟩⟩
      let x₁ : ℝ := after.min' hafter_ne
      have hx₁_gt : xL < x₁ := (Finset.mem_filter.mp (Finset.min'_mem after hafter_ne)).2
      have hno_x_between : ∀ x ∈ segXCoords segs S', xL < x → x₁ ≤ x := fun x hx hlt ↦
        Finset.min'_le after x (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hlt⟩)
      have hx₁_lep : x₁ ≤ p.1 := Finset.min'_le after p.1
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (leftBound_spec hl).2.1⟩)
      have hfinish : ∀ q, IsGenericFor segs S' q →
          q ∈ trapRegion segs (trapKey segs S p) → q.1 < x₁ →
          IsLeftObstacle segs S' (belowSeg segs S' q) (aboveSeg segs S' q) q.1 xL →
          (∃ K' ∈ New, K'.leftX = some xL ∧
            ∃ q', IsGenericFor segs S' q' ∧ q' ∈ trapRegion segs (trapKey segs S p) ∧
              trapKey segs S' q' = K') := by
        intro q hq_gen hq_reg hqx hobs_q
        have hxL_in : xL ∈ segXCoords segs S' :=
          Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.subset_insert e S)
            (leftBound_spec hl).1
        obtain ⟨lq, hlq, hle⟩ := le_leftBound_of_obstacle hxL_in hobs_q
        have hlq_eq : lq = xL := le_antisymm (by
          by_contra hgt; push Not at hgt
          linarith [hno_x_between lq (leftBound_spec hlq).1 hgt, (leftBound_spec hlq).2.1]) hle
        exact ⟨trapKey segs S' q, hnew_of_mem hK hq_gen hq_reg,
          by rw [trapKey_leftX, hlq, hlq_eq], q, hq_gen, hq_reg, rfl⟩
      obtain ⟨-, -, hobs⟩ := leftBound_spec hl
      have he_dom_of_x0 : ∀ {x₀ qx : ℝ}, xL < x₀ → x₀ < x₁ → xL < qx → qx < x₁ →
          (segs e).inDom qx → (segs e).inDom x₀ := fun hx0_gt hx0_lt hq_gt hq_lt hed ↦
        ⟨fun l hl' ↦ by
          by_contra hlt; push Not at hlt
          linarith [hed.1 l hl',
            hno_x_between l (mem_segXCoords_of_lo segs (Finset.mem_insert_self e S) hl')
              (lt_trans hx0_gt hlt)],
         fun r hr' ↦ by
          by_contra hlt; push Not at hlt
          linarith [hed.2 r hr',
            hno_x_between r (mem_segXCoords_of_hi segs (Finset.mem_insert_self e S) hr')
              (lt_of_lt_of_le hq_gt (hed.2 r hr'))]⟩
      rcases hobs.2 with ⟨ib, hb, hlo⟩ | ⟨it, ht, hlo⟩ | ⟨k, hk, hend, hkb, hkt⟩
      · right; right
        let x₀ := (xL + x₁) / 2
        have hx0_gt : xL < x₀ := by dsimp only [x₀]; linarith
        have hx0_lt : x₀ < x₁ := by dsimp only [x₀]; linarith
        have hvert := trapRegion_vertical_nonempty hnc hp
          (fun l hl' ↦ by rw [hl] at hl'; injection hl' with h; subst h; exact hx0_gt)
          (fun r hr ↦ lt_trans (lt_of_lt_of_le hx0_lt hx₁_lep) (rightBound_spec hr).2.1)
        obtain ⟨y₀, hy₀⟩ := hvert.2.2.2
        let useCap := (segs e).inDom x₀ ∧ (segs ib).eval x₀ < (segs e).eval x₀
        let U : Set (ℝ × ℝ) := trapRegion segs (trapKey segs S p) ∩ { q | q.1 < x₁ } ∩
          if useCap then { q | q.2 < (segs e).eval q.1 } else Set.univ
        have hUopen : IsOpen U :=
          ((isOpen_trapRegion segs _).inter (isOpen_lt continuous_fst continuous_const)).inter (by
            split_ifs
            · have hc : Continuous (fun q : ℝ × ℝ ↦ (segs e).a * q.1 + (segs e).b) := by fun_prop
              simpa [PlanarSeg.eval_eq] using isOpen_lt continuous_snd hc
            · exact isOpen_univ)
        have hUne : U.Nonempty := by
          by_cases hc : useCap
          · let y' := ((segs ib).eval x₀ + min y₀ ((segs e).eval x₀)) / 2
            have hy_ltmin : (segs ib).eval x₀ < min y₀ ((segs e).eval x₀) :=
              lt_min (hy₀.2.2.1 ib hb) hc.2
            have hy_gt : (segs ib).eval x₀ < y' := by dsimp only [y']; linarith
            have hy_lt0 : y' < y₀ := by
              dsimp only [y']; linarith [min_le_left y₀ ((segs e).eval x₀)]
            have hy_lte : y' < (segs e).eval x₀ := by
              dsimp only [y']; linarith [min_le_right y₀ ((segs e).eval x₀)]
            refine ⟨(x₀, y'), ⟨⟨hy₀.1, hy₀.2.1,
              fun b' hb' ↦ by
                simp only [trapKey_bot, hb, Option.some.injEq] at hb'; subst hb'; exact hy_gt,
              fun t' ht' ↦ lt_trans hy_lt0 (hy₀.2.2.2 t' ht')⟩, hx0_lt⟩, ?_⟩
            simpa [hc] using hy_lte
          · exact ⟨(x₀, y₀), ⟨hy₀, hx0_lt⟩, by simp [hc]⟩
        obtain ⟨q, ⟨⟨hq_reg, hqx⟩, hqe⟩, hq_gen⟩ := exists_generic_in_open segs S' hUopen hUne
        have hq_genS := hq_gen.mono (Finset.subset_insert e S)
        have hbotS : belowSeg segs S q = some ib := by
          have := congrArg TrapKey.bot (trapKey_eq_of_mem_trapRegion hnc hp hq_genS hq_reg)
          simpa [trapKey_bot, hb] using this
        have hbotS' : belowSeg segs S' q = some ib := by
          have hne_e : e ≠ ib := fun h ↦ he (h ▸ (belowSeg_spec hb).1)
          have hbi0 : (segs ib).inDom x₀ :=
            ⟨fun l hl' ↦ ((hvert.1 ib hb).1 l hl').le, fun r hr' ↦ ((hvert.1 ib hb).2 r hr').le⟩
          cases hbq' : belowSeg segs S' q with
          | none =>
            linarith [belowSeg_eq_none_iff.mp hbq' ib
              (Finset.mem_insert_of_mem (belowSeg_spec hb).1) (belowSeg_spec hbotS).2.1,
              (belowSeg_spec hbotS).2.2.1]
          | some b' =>
            congr 1; by_contra hne
            have hb's := belowSeg_spec hbq'
            have hle_b := hb's.2.2.2 ib (Finset.mem_insert_of_mem (belowSeg_spec hb).1)
              (belowSeg_spec hbotS).2.1 (belowSeg_spec hbotS).2.2.1
            have hlt_b := lt_of_le_of_ne hle_b (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
              (Finset.mem_insert_of_mem (belowSeg_spec hb).1) hb's.1 (Ne.symm hne) hq_gen.1
              (belowSeg_spec hbotS).2.1 hb's.2.1)
            rcases Finset.mem_insert.mp hb's.1 with hb'e | hb'S
            · subst b'
              have hed0 := he_dom_of_x0 hx0_gt hx0_lt (hq_reg.1 xL hl) hqx hb's.2.1
              have hle0 := eval_lt_of_nonCrossing_interval hnc hne_e.symm
                (belowSeg_spec hbotS).2.1 hbi0 hb's.2.1 hed0 hlt_b
              have hlt0 : (segs ib).eval x₀ < (segs e).eval x₀ := lt_of_le_of_ne hle0 fun heq ↦ by
                rcases (hnc ib e hne_e.symm x₀ hbi0 hed0 heq).1 with hlo' | hhi'
                · exact ((hvert.1 ib hb).1 x₀ hlo').ne rfl
                · exact ((hvert.1 ib hb).2 x₀ hhi').ne rfl
              have huc : useCap := ⟨hed0, hlt0⟩
              simp only [huc, ↓reduceIte] at hqe
              exact absurd hqe (not_lt.mpr hb's.2.2.1.le)
            · linarith [(belowSeg_spec hbotS).2.2.2 b' hb'S hb's.2.1 hb's.2.2.1]
        have hres := hfinish q hq_gen hq_reg hqx ⟨hq_reg.1 xL hl, Or.inl ⟨ib, hbotS', hlo⟩⟩
        simpa [trapKey_leftX, hl] using hres
      · right; right
        let x₀ := (xL + x₁) / 2
        have hx0_gt : xL < x₀ := by dsimp only [x₀]; linarith
        have hx0_lt : x₀ < x₁ := by dsimp only [x₀]; linarith
        have hvert := trapRegion_vertical_nonempty hnc hp
          (fun l hl' ↦ by rw [hl] at hl'; injection hl' with h; subst h; exact hx0_gt)
          (fun r hr ↦ lt_trans (lt_of_lt_of_le hx0_lt hx₁_lep) (rightBound_spec hr).2.1)
        obtain ⟨y₀, hy₀⟩ := hvert.2.2.2
        let useFlr := (segs e).inDom x₀ ∧ (segs e).eval x₀ < (segs it).eval x₀
        let U : Set (ℝ × ℝ) := trapRegion segs (trapKey segs S p) ∩ { q | q.1 < x₁ } ∩
          if useFlr then { q | (segs e).eval q.1 < q.2 } else Set.univ
        have hUopen : IsOpen U :=
          ((isOpen_trapRegion segs _).inter (isOpen_lt continuous_fst continuous_const)).inter (by
            split_ifs
            · have hc : Continuous (fun q : ℝ × ℝ ↦ (segs e).a * q.1 + (segs e).b) := by fun_prop
              simpa [PlanarSeg.eval_eq] using isOpen_lt hc continuous_snd
            · exact isOpen_univ)
        have hUne : U.Nonempty := by
          by_cases hc : useFlr
          · let y' := (max y₀ ((segs e).eval x₀) + (segs it).eval x₀) / 2
            have hy_gtmax : max y₀ ((segs e).eval x₀) < (segs it).eval x₀ :=
              max_lt (hy₀.2.2.2 it ht) hc.2
            have hy_lt : y' < (segs it).eval x₀ := by dsimp only [y']; linarith
            have hy_gt0 : y₀ < y' := by
              dsimp only [y']; linarith [le_max_left y₀ ((segs e).eval x₀)]
            have hy_gte : (segs e).eval x₀ < y' := by
              dsimp only [y']; linarith [le_max_right y₀ ((segs e).eval x₀)]
            refine ⟨(x₀, y'), ⟨⟨hy₀.1, hy₀.2.1,
              fun b' hb' ↦ lt_trans (hy₀.2.2.1 b' hb') hy_gt0,
              fun t' ht' ↦ by
                simp only [trapKey_top, ht, Option.some.injEq] at ht'; subst ht'; exact hy_lt⟩,
              hx0_lt⟩, ?_⟩
            simpa [hc] using hy_gte
          · exact ⟨(x₀, y₀), ⟨hy₀, hx0_lt⟩, by simp [hc]⟩
        obtain ⟨q, ⟨⟨hq_reg, hqx⟩, hqe⟩, hq_gen⟩ := exists_generic_in_open segs S' hUopen hUne
        have hq_genS := hq_gen.mono (Finset.subset_insert e S)
        have htopS : aboveSeg segs S q = some it := by
          have := congrArg TrapKey.top (trapKey_eq_of_mem_trapRegion hnc hp hq_genS hq_reg)
          simpa [trapKey_top, ht] using this
        have htopS' : aboveSeg segs S' q = some it := by
          have hne_e : e ≠ it := fun h ↦ he (h ▸ (aboveSeg_spec ht).1)
          have hti0 : (segs it).inDom x₀ :=
            ⟨fun l hl' ↦ ((hvert.2.1 it ht).1 l hl').le, fun r hr' ↦ ((hvert.2.1 it ht).2 r hr').le⟩
          cases htq' : aboveSeg segs S' q with
          | none =>
            linarith [aboveSeg_eq_none_iff.mp htq' it
              (Finset.mem_insert_of_mem (aboveSeg_spec ht).1) (aboveSeg_spec htopS).2.1,
              (aboveSeg_spec htopS).2.2.1]
          | some t' =>
            congr 1; by_contra hne
            have ht's := aboveSeg_spec htq'
            have hle_t := ht's.2.2.2 it (Finset.mem_insert_of_mem (aboveSeg_spec ht).1)
              (aboveSeg_spec htopS).2.1 (aboveSeg_spec htopS).2.2.1
            have hlt_t := lt_of_le_of_ne hle_t (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
              ht's.1 (Finset.mem_insert_of_mem (aboveSeg_spec ht).1) hne hq_gen.1
              ht's.2.1 (aboveSeg_spec htopS).2.1)
            rcases Finset.mem_insert.mp ht's.1 with ht'e | ht'S
            · subst t'
              have hed0 := he_dom_of_x0 hx0_gt hx0_lt (hq_reg.1 xL hl) hqx ht's.2.1
              have hle0 := eval_lt_of_nonCrossing_interval hnc hne_e
                ht's.2.1 hed0 (aboveSeg_spec htopS).2.1 hti0 hlt_t
              have hlt0 : (segs e).eval x₀ < (segs it).eval x₀ := lt_of_le_of_ne hle0 fun heq ↦ by
                rcases (hnc e it hne_e x₀ hed0 hti0 heq).2 with hlo' | hhi'
                · exact ((hvert.2.1 it ht).1 x₀ hlo').ne rfl
                · exact ((hvert.2.1 it ht).2 x₀ hhi').ne rfl
              have huf : useFlr := ⟨hed0, hlt0⟩
              simp only [huf, ↓reduceIte] at hqe
              exact absurd hqe (not_lt.mpr ht's.2.2.1.le)
            · linarith [(aboveSeg_spec htopS).2.2.2 t' ht'S ht's.2.1 ht's.2.2.1]
        have hres := hfinish q hq_gen hq_reg hqx
          ⟨hq_reg.1 xL hl, Or.inr (Or.inl ⟨it, htopS', hlo⟩)⟩
        simpa [trapKey_leftX, hl] using hres
      · let yL : ℝ := (segs k).eval xL
        by_cases he_hit : (segs e).inDom xL ∧ (segs e).eval xL = yL
        · have hne_ek : e ≠ k := fun h ↦ he (h ▸ hk)
          have hk_dom : (segs k).inDom xL := by
            rcases hend with hlo | hhi
            · exact ⟨fun l' hl' ↦ by rw [hlo] at hl'; injection hl' with h; exact h.symm.le,
                fun r' hr' ↦ ((segs k).lo_lt_hi xL r' hlo hr').le⟩
            · exact ⟨fun l' hl' ↦ ((segs k).lo_lt_hi l' xL hl' hhi).le,
                fun r' hr' ↦ by rw [hhi] at hr'; injection hr' with h; exact h.le⟩
          rcases (hnc e k hne_ek xL he_hit.1 hk_dom he_hit.2).1 with hlo | hhi
          · left; exact ⟨xL, hl, hlo, fun ib hb ↦ by rw [he_hit.2]; exact hkb ib hb,
              fun it ht ↦ by rw [he_hit.2]; exact hkt it ht⟩
          · right; left; exact ⟨xL, hl, hhi, fun ib hb ↦ by rw [he_hit.2]; exact hkb ib hb,
              fun it ht ↦ by rw [he_hit.2]; exact hkt it ht⟩
        · right; right
          obtain ⟨δ0, hδ0, hbox0⟩ := trapRegion_right_of_vert_pt hl hkb hkt
          let δ1 := min δ0 ((x₁ - xL) / 2)
          have hδ1 : 0 < δ1 := lt_min hδ0 (by linarith)
          have hbox_e : ∃ δ > 0, δ ≤ δ1 ∧
              ∀ q ∈ Set.Ioo xL (xL + δ) ×ˢ Set.Ioo (yL - δ) (yL + δ), IsGenericFor segs S' q →
                (∀ ib, belowSeg segs S' q = some ib → (segs ib).eval xL < yL) ∧
                (∀ it, aboveSeg segs S' q = some it → yL < (segs it).eval xL) := by
            have hof_S : ∀ q ∈ Set.Ioo xL (xL + δ1) ×ˢ Set.Ioo (yL - δ1) (yL + δ1),
                IsGenericFor segs S' q →
                (∀ ib ∈ S, belowSeg segs S' q = some ib → (segs ib).eval xL < yL) ∧
                (∀ it ∈ S, aboveSeg segs S' q = some it → yL < (segs it).eval xL) := by
              intro q hq hqg
              have hqgS := hqg.mono (Finset.subset_insert e S)
              have hq_reg := hbox0 q.1 ⟨hq.1.1, by linarith [hq.1.2, min_le_left δ0 ((x₁ -
                xL) / 2)]⟩
                q.2 ⟨by linarith [hq.2.1, min_le_left δ0 ((x₁ - xL) / 2)],
                  by linarith [hq.2.2, min_le_left δ0 ((x₁ - xL) / 2)]⟩
              have hkq := trapKey_eq_of_mem_trapRegion hnc hp hqgS hq_reg
              refine ⟨fun ib hibS hib ↦ ?_, fun it hitS hit ↦ ?_⟩
              · have hbi := belowSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hqgS hib hibS
                exact hkb ib (by
                  have := congrArg TrapKey.bot hkq; simpa [trapKey_bot, hbi] using this.symm)
              · have hti := aboveSeg_eq_of_subset_mem hnc (Finset.subset_insert e S) hqgS hit hitS
                exact hkt it (by
                  have := congrArg TrapKey.top hkq; simpa [trapKey_top, hti] using this.symm)
            by_cases he_dom : (segs e).inDom xL
            · have hne_y : (segs e).eval xL ≠ yL := fun h ↦ he_hit ⟨he_dom, h⟩
              let δ := min δ1 (|yL - (segs e).eval xL| / (2 * (|(segs e).a| + 2)))
              have hδ : 0 < δ :=
                lt_min hδ1 (div_pos (abs_pos.mpr (sub_ne_zero.mpr hne_y.symm)) (by positivity))
              refine ⟨δ, hδ, min_le_left _ _, fun q hq hqg ↦ ?_⟩
              have hδ_le1 : δ ≤ δ1 := min_le_left _ _
              have hq1 : q ∈ Set.Ioo xL (xL + δ1) ×ˢ Set.Ioo (yL - δ1) (yL + δ1) :=
                ⟨⟨hq.1.1, by linarith [hq.1.2]⟩,
                 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
              have hS_res := hof_S q hq1 hqg
              have hdiff_bound : |(segs e).eval q.1 - (segs e).eval xL| + |q.2 - yL| <
                  |yL - (segs e).eval xL| := by
                have hdx : q.1 - xL < δ := by linarith [hq.1.2]
                have hdx0 : 0 < q.1 - xL := sub_pos.mpr hq.1.1
                have hev : (segs e).eval q.1 - (segs e).eval xL = (segs e).a * (q.1 - xL) := by
                  simp [PlanarSeg.eval_eq]; ring
                have h1 : |(segs e).eval q.1 - (segs e).eval xL| ≤ |(segs e).a| * δ := by
                  rw [hev, abs_mul, abs_of_pos hdx0]
                  exact mul_le_mul_of_nonneg_left hdx.le (abs_nonneg _)
                have h2 : |q.2 - yL| < δ := abs_lt.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
                have h3 : |(segs e).a| * δ + 2 * δ ≤ |yL - (segs e).eval xL| / 2 := by
                  have hle := min_le_right δ1 (|yL - (segs e).eval xL| / (2 * (|(segs e).a| + 2)))
                  have hne : |(segs e).a| + 2 ≠ 0 := by positivity
                  have hc : (|(segs e).a| + 2) *
                      (|yL - (segs e).eval xL| / (2 * (|(segs e).a| + 2))) =
                      |yL - (segs e).eval xL| / 2 := by
                    field_simp [hne]
                  have hmul := (mul_le_mul_of_nonneg_left hle (by positivity)).trans hc.le
                  linarith [show |(segs e).a| * δ + 2 * δ = (|(segs e).a| + 2) * δ by ring]
                have hpos : 0 < |yL - (segs e).eval xL| :=
                  abs_pos.mpr (sub_ne_zero.mpr hne_y.symm)
                linarith
              refine ⟨fun ib hib ↦ ?_, fun it hit ↦ ?_⟩
              · rcases Finset.mem_insert.mp (belowSeg_spec hib).1 with hibe | hibS
                · subst ib
                  rcases lt_or_gt_of_ne hne_y with hel | heg
                  · exact hel
                  · exfalso
                    have hlt := (belowSeg_spec hib).2.2.1
                    have h1 := le_abs_self ((segs e).eval xL - (segs e).eval q.1)
                    have h2 := le_abs_self (q.2 - yL)
                    rw [abs_sub_comm] at h1
                    rw [abs_of_neg (sub_neg.mpr heg)] at hdiff_bound
                    linarith
                · exact hS_res.1 ib hibS hib
              · rcases Finset.mem_insert.mp (aboveSeg_spec hit).1 with hite | hitS
                · subst it
                  rcases lt_or_gt_of_ne hne_y with hel | heg
                  · exfalso
                    have hlt := (aboveSeg_spec hit).2.2.1
                    have h1 := le_abs_self ((segs e).eval q.1 - (segs e).eval xL)
                    have h2 := le_abs_self (yL - q.2)
                    rw [abs_sub_comm] at h2
                    rw [abs_of_pos (sub_pos.mpr hel)] at hdiff_bound
                    linarith
                  · exact heg
                · exact hS_res.2 it hitS hit
            · refine ⟨δ1, hδ1, le_rfl, fun q hq hqg ↦ ?_⟩
              have hS_res := hof_S q hq hqg
              have he_not_q : ¬ (segs e).inDom q.1 := by
                intro hed
                simp only [PlanarSeg.inDom_iff, not_and_or, not_forall, not_le] at he_dom
                rcases he_dom with ⟨l, hl', hxl⟩ | ⟨r, hr', hxr⟩
                · have hx_b := hno_x_between l
                    (mem_segXCoords_of_lo segs (Finset.mem_insert_self e S) hl') hxl
                  linarith [hed.1 l hl', hq.1.2, min_le_right δ0 ((x₁ - xL) / 2)]
                · linarith [hed.2 r hr', hq.1.1]
              refine ⟨fun ib hib ↦ ?_, fun it hit ↦ ?_⟩
              · rcases Finset.mem_insert.mp (belowSeg_spec hib).1 with hibe | hibS
                · exact absurd (hibe ▸ (belowSeg_spec hib).2.1) he_not_q
                · exact hS_res.1 ib hibS hib
              · rcases Finset.mem_insert.mp (aboveSeg_spec hit).1 with hite | hitS
                · exact absurd (hite ▸ (aboveSeg_spec hit).2.1) he_not_q
                · exact hS_res.2 it hitS hit
          obtain ⟨δ, hδ, hδle, hbe⟩ := hbox_e
          obtain ⟨q, hqU, hqg⟩ := exists_generic_in_open segs S' (isOpen_Ioo.prod isOpen_Ioo)
            ⟨(xL + δ / 2, yL),
              ⟨by change xL < xL + δ / 2; linarith, by change xL + δ / 2 < xL + δ; linarith⟩,
              ⟨by change yL - δ < yL; linarith, by change yL < yL + δ; linarith⟩⟩
          have hq_reg := hbox0 q.1 ⟨hqU.1.1, by linarith [hqU.1.2, hδle.trans (min_le_left _ _)]⟩
            q.2 ⟨by linarith [hqU.2.1, hδle.trans (min_le_left _ _)],
              by linarith [hqU.2.2, hδle.trans (min_le_left _ _)]⟩
          have hqx : q.1 < x₁ := by linarith [hqU.1.2, hδle.trans (min_le_right _ _)]
          obtain ⟨hqb', hqt'⟩ := hbe q hqU hqg
          have hres := hfinish q hqg hq_reg hqx
            ⟨hq_reg.1 xL hl, Or.inr (Or.inr ⟨k, Finset.mem_insert_of_mem hk, hend, hqb', hqt'⟩)⟩
          simpa [trapKey_leftX, hl] using hres
  let tagOf (K : TrapKey M) : Tag :=
    if hK : K ∈ Old then
      if h1 : ∃ xL, K.leftX = some xL ∧ (segs e).lo = some xL ∧
          (∀ ib, K.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
          (∀ it, K.top = some it → (segs e).eval xL < (segs it).eval xL) then
        Sum.inr false
      else if h2 : ∃ xL, K.leftX = some xL ∧ (segs e).hi = some xL ∧
          (∀ ib, K.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
          (∀ it, K.top = some it → (segs e).eval xL < (segs it).eval xL) then
        Sum.inr true
      else
        Sum.inl (Classical.choose (((hclaim K hK).resolve_left h1).resolve_left h2))
    else Sum.inr false
  have hcard_old : Old.card ≤ target.card := by
    refine Finset.card_le_card_of_injOn tagOf (fun K hK ↦ ?_) ?_
    · have hK' : K ∈ Old := Finset.mem_coe.mp hK
      simp only [tagOf, hK', ↓reduceDIte]
      split_ifs with h1 h2
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨false, by simp, rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨true, by simp, rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨_, (Classical.choose_spec (((hclaim K hK').resolve_left h1).resolve_left h2)).1, rfl⟩)
    intro K₁ hK₁ K₂ hK₂ hteq
    have hK₁' : K₁ ∈ Old := Finset.mem_coe.mp hK₁
    have hK₂' : K₂ ∈ Old := Finset.mem_coe.mp hK₂
    simp only [tagOf, hK₁', hK₂', ↓reduceDIte] at hteq
    have eq_of_vert : ∀ {A B : TrapKey M} {xL yL : ℝ},
        A ∈ trapKeys segs S → B ∈ trapKeys segs S → A.leftX = some xL → B.leftX = some xL →
        (∀ ib, A.bot = some ib → (segs ib).eval xL < yL) →
        (∀ it, A.top = some it → yL < (segs it).eval xL) →
        (∀ ib, B.bot = some ib → (segs ib).eval xL < yL) →
        (∀ it, B.top = some it → yL < (segs it).eval xL) → A = B := by
      intro A B xL yL hA hB hAl hBl hAb hAt hBb hBt
      obtain ⟨pA, -, rfl⟩ := mem_trapKeys_iff.mp hA
      obtain ⟨pB, -, rfl⟩ := mem_trapKeys_iff.mp hB
      simp only [trapKey_leftX, trapKey_bot, trapKey_top] at hAl hBl hAb hAt hBb hBt
      obtain ⟨δ₁, hδ₁, h1⟩ := trapRegion_right_of_vert_pt hAl hAb hAt
      obtain ⟨δ₂, hδ₂, h2⟩ := trapRegion_right_of_vert_pt hBl hBb hBt
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      exact eq_of_trapRegion_inter_nonempty hnc hA hB ⟨(xL + δ / 2, yL),
        h1 _ ⟨by linarith, by linarith [min_le_left δ₁ δ₂]⟩ _
          ⟨by linarith [min_le_left δ₁ δ₂], by linarith [min_le_left δ₁ δ₂]⟩,
        h2 _ ⟨by linarith, by linarith [min_le_right δ₁ δ₂]⟩ _
          ⟨by linarith [min_le_right δ₁ δ₂], by linarith [min_le_right δ₁ δ₂]⟩⟩
    have hboth3 : ∀ {h1a h1b h2a h2b},
        Classical.choose (((hclaim K₁ hK₁').resolve_left h1a).resolve_left h1b) =
        Classical.choose (((hclaim K₂ hK₂').resolve_left h2a).resolve_left h2b) → K₁ = K₂ := by
      intro h1a h1b h2a h2b hK'eq
      have hs1 := Classical.choose_spec (((hclaim K₁ hK₁').resolve_left h1a).resolve_left h1b)
      have hs2 := Classical.choose_spec (((hclaim K₂ hK₂').resolve_left h2a).resolve_left h2b)
      set K' := Classical.choose (((hclaim K₂ hK₂').resolve_left h2a).resolve_left h2b)
      rw [hK'eq] at hs1
      obtain ⟨-, hxl1, q₁, hq1_gen, hq1_reg, hq1_eq⟩ := hs1
      obtain ⟨-, hxl2, q₂, hq2_gen, hq2_reg, hq2_eq⟩ := hs2
      have hq1_in' : q₁ ∈ trapRegion segs K' := hq1_eq ▸ mem_trapRegion_self
      have hq2_in' : q₂ ∈ trapRegion segs K' := hq2_eq ▸ mem_trapRegion_self
      let m : ℝ := min q₁.1 q₂.1
      let x₀ : ℝ := match K'.leftX with
        | none => m - 1
        | some l => (l + m) / 2
      have hx0_lt1 : x₀ < q₁.1 := by
        cases hl : K'.leftX with
        | none => dsimp only [x₀]; rw [hl]; linarith [min_le_left q₁.1 q₂.1]
        | some l =>
          dsimp only [x₀]; rw [hl]
          linarith [lt_min (hq1_in'.1 l hl) (hq2_in'.1 l hl), min_le_left q₁.1 q₂.1]
      have hx0_lt2 : x₀ < q₂.1 := by
        cases hl : K'.leftX with
        | none => dsimp only [x₀]; rw [hl]; linarith [min_le_right q₁.1 q₂.1]
        | some l =>
          dsimp only [x₀]; rw [hl]
          linarith [lt_min (hq1_in'.1 l hl) (hq2_in'.1 l hl), min_le_right q₁.1 q₂.1]
      have hx0_gt : ∀ l, K'.leftX = some l → l < x₀ := fun l hl ↦ by
        dsimp only [x₀]; rw [hl]; linarith [lt_min (hq1_in'.1 l hl) (hq2_in'.1 l hl)]
      have hvert' := trapRegion_vertical_nonempty hnc hq1_gen
        (fun l hl ↦ hx0_gt l (hq1_eq ▸ hl))
        (fun r hr ↦ lt_trans hx0_lt1 (hq1_in'.2.1 r (hq1_eq ▸ hr)))
      obtain ⟨y₀, hy₀'⟩ := hvert'.2.2.2
      have hy₀ : (x₀, y₀) ∈ trapRegion segs K' := hq1_eq ▸ hy₀'
      have hmem_of : ∀ {K : TrapKey M} {q : ℝ × ℝ}, K ∈ trapKeys segs S →
          K'.leftX = K.leftX → IsGenericFor segs S' q → q ∈ trapRegion segs K →
          trapKey segs S' q = K' → x₀ < q.1 → (x₀, y₀) ∈ trapRegion segs K := by
        intro K q hKS hxl hqg hqr hqe hxlt
        obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp hKS
        have hqgS := hqg.mono (Finset.subset_insert e S)
        have hkq := trapKey_eq_of_mem_trapRegion hnc hp hqgS hqr
        have hvertK := trapRegion_vertical_nonempty hnc hp
          (fun l hl ↦ hx0_gt l (hxl.trans hl)) (fun r hr ↦ lt_trans hxlt (hqr.2.1 r hr))
        have hvertQ' := trapRegion_vertical_nonempty hnc hqg
          (fun l hl ↦ hx0_gt l (hqe ▸ hl))
          (fun r hr ↦ lt_trans hxlt ((hqe ▸ mem_trapRegion_self).2.1 r (hqe ▸ hr)))
        refine ⟨fun l hl ↦ hx0_gt l (hxl.trans hl), fun r hr ↦ lt_trans hxlt (hqr.2.1 r hr), ?_, ?_⟩
        · intro ib hib
          have hibq : belowSeg segs S q = some ib := by
            rw [trapKey_bot] at hib
            have := congrArg TrapKey.bot hkq; simpa [trapKey_bot, hib] using this
          cases hb' : K'.bot with
          | none =>
            exfalso
            have hbq' : belowSeg segs S' q = none := by rw [← hqe] at hb'; exact hb'
            linarith [belowSeg_eq_none_iff.mp hbq' ib
              (Finset.mem_insert_of_mem (belowSeg_spec hibq).1) (belowSeg_spec hibq).2.1,
              (belowSeg_spec hibq).2.2.1]
          | some ib' =>
            have hbq' : belowSeg segs S' q = some ib' := by rw [← hqe] at hb'; exact hb'
            by_cases heq : ib = ib'
            · subst heq; exact hy₀.2.2.1 ib hb'
            · have hle_q := (belowSeg_spec hbq').2.2.2 ib
                (Finset.mem_insert_of_mem (belowSeg_spec hibq).1)
                (belowSeg_spec hibq).2.1 (belowSeg_spec hibq).2.2.1
              have hlt_q := lt_of_le_of_ne hle_q (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
                (Finset.mem_insert_of_mem (belowSeg_spec hibq).1) (belowSeg_spec hbq').1
                heq hqg.1 (belowSeg_spec hibq).2.1 (belowSeg_spec hbq').2.1)
              have hbi : (segs ib).inDom x₀ :=
                ⟨fun l hl ↦ ((hvertK.1 ib hib).1 l hl).le,
                 fun r hr ↦ ((hvertK.1 ib hib).2 r hr).le⟩
              have hbi' : (segs ib').inDom x₀ :=
                ⟨fun l hl ↦ ((hvertQ'.1 ib' hbq').1 l hl).le,
                 fun r hr ↦ ((hvertQ'.1 ib' hbq').2 r hr).le⟩
              exact lt_of_le_of_lt (eval_lt_of_nonCrossing_interval hnc heq
                (belowSeg_spec hibq).2.1 hbi (belowSeg_spec hbq').2.1 hbi' hlt_q)
                (hy₀.2.2.1 ib' hb')
        · intro it hit
          have hitq : aboveSeg segs S q = some it := by
            rw [trapKey_top] at hit
            have := congrArg TrapKey.top hkq; simpa [trapKey_top, hit] using this
          cases ht' : K'.top with
          | none =>
            exfalso
            have htq' : aboveSeg segs S' q = none := by rw [← hqe] at ht'; exact ht'
            linarith [aboveSeg_eq_none_iff.mp htq' it
              (Finset.mem_insert_of_mem (aboveSeg_spec hitq).1) (aboveSeg_spec hitq).2.1,
              (aboveSeg_spec hitq).2.2.1]
          | some it' =>
            have htq' : aboveSeg segs S' q = some it' := by rw [← hqe] at ht'; exact ht'
            by_cases heq : it' = it
            · subst heq; exact hy₀.2.2.2 it' ht'
            · have hle_q := (aboveSeg_spec htq').2.2.2 it
                (Finset.mem_insert_of_mem (aboveSeg_spec hitq).1)
                (aboveSeg_spec hitq).2.1 (aboveSeg_spec hitq).2.2.1
              have hlt_q := lt_of_le_of_ne hle_q (eval_ne_of_nonCrossing_of_notMem_xCoords hnc
                (aboveSeg_spec htq').1 (Finset.mem_insert_of_mem (aboveSeg_spec hitq).1)
                heq hqg.1 (aboveSeg_spec htq').2.1 (aboveSeg_spec hitq).2.1)
              have hti : (segs it).inDom x₀ :=
                ⟨fun l hl ↦ ((hvertK.2.1 it hit).1 l hl).le,
                 fun r hr ↦ ((hvertK.2.1 it hit).2 r hr).le⟩
              have hti' : (segs it').inDom x₀ :=
                ⟨fun l hl ↦ ((hvertQ'.2.1 it' htq').1 l hl).le,
                 fun r hr ↦ ((hvertQ'.2.1 it' htq').2 r hr).le⟩
              exact lt_of_lt_of_le (hy₀.2.2.2 it' ht')
                (eval_lt_of_nonCrossing_interval hnc heq
                  (aboveSeg_spec htq').2.1 hti' (aboveSeg_spec hitq).2.1 hti hlt_q)
      exact eq_of_trapRegion_inter_nonempty hnc
        (Finset.mem_sdiff.mp hK₁').1 (Finset.mem_sdiff.mp hK₂').1
        ⟨(x₀, y₀),
          hmem_of (Finset.mem_sdiff.mp hK₁').1 hxl1 hq1_gen hq1_reg hq1_eq hx0_lt1,
          hmem_of (Finset.mem_sdiff.mp hK₂').1 hxl2 hq2_gen hq2_reg hq2_eq hx0_lt2⟩
    by_cases h1a : ∃ xL, K₁.leftX = some xL ∧ (segs e).lo = some xL ∧
        (∀ ib, K₁.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
        (∀ it, K₁.top = some it → (segs e).eval xL < (segs it).eval xL)
    · simp only [h1a, ↓reduceDIte] at hteq
      by_cases h2a : ∃ xL, K₂.leftX = some xL ∧ (segs e).lo = some xL ∧
          (∀ ib, K₂.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
          (∀ it, K₂.top = some it → (segs e).eval xL < (segs it).eval xL)
      · obtain ⟨x1, hxl1, hlo1, hb1, ht1⟩ := h1a
        obtain ⟨x2, hxl2, hlo2, hb2, ht2⟩ := h2a
        rw [hlo1] at hlo2; injection hlo2 with hx; subst hx
        exact eq_of_vert (Finset.mem_sdiff.mp hK₁').1 (Finset.mem_sdiff.mp hK₂').1
          hxl1 hxl2 hb1 ht1 hb2 ht2
      · simp only [h2a, ↓reduceDIte] at hteq
        split_ifs at hteq
        cases hteq
    · simp only [h1a, ↓reduceDIte] at hteq
      by_cases h1b : ∃ xL, K₁.leftX = some xL ∧ (segs e).hi = some xL ∧
          (∀ ib, K₁.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
          (∀ it, K₁.top = some it → (segs e).eval xL < (segs it).eval xL)
      · simp only [h1b, ↓reduceDIte] at hteq
        by_cases h2a : ∃ xL, K₂.leftX = some xL ∧ (segs e).lo = some xL ∧
            (∀ ib, K₂.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
            (∀ it, K₂.top = some it → (segs e).eval xL < (segs it).eval xL)
        · simp only [h2a, ↓reduceDIte] at hteq; cases hteq
        · simp only [h2a, ↓reduceDIte] at hteq
          by_cases h2b : ∃ xL, K₂.leftX = some xL ∧ (segs e).hi = some xL ∧
              (∀ ib, K₂.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
              (∀ it, K₂.top = some it → (segs e).eval xL < (segs it).eval xL)
          · obtain ⟨x1, hxl1, hhi1, hb1, ht1⟩ := h1b
            obtain ⟨x2, hxl2, hhi2, hb2, ht2⟩ := h2b
            rw [hhi1] at hhi2; injection hhi2 with hx; subst hx
            exact eq_of_vert (Finset.mem_sdiff.mp hK₁').1 (Finset.mem_sdiff.mp hK₂').1
              hxl1 hxl2 hb1 ht1 hb2 ht2
          · simp only [h2b, ↓reduceDIte] at hteq; cases hteq
      · simp only [h1b, ↓reduceDIte] at hteq
        by_cases h2a : ∃ xL, K₂.leftX = some xL ∧ (segs e).lo = some xL ∧
            (∀ ib, K₂.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
            (∀ it, K₂.top = some it → (segs e).eval xL < (segs it).eval xL)
        · simp only [h2a, ↓reduceDIte] at hteq; cases hteq
        · simp only [h2a, ↓reduceDIte] at hteq
          by_cases h2b : ∃ xL, K₂.leftX = some xL ∧ (segs e).hi = some xL ∧
              (∀ ib, K₂.bot = some ib → (segs ib).eval xL < (segs e).eval xL) ∧
              (∀ it, K₂.top = some it → (segs e).eval xL < (segs it).eval xL)
          · simp only [h2b, ↓reduceDIte] at hteq; cases hteq
          · simp only [h2b, ↓reduceDIte] at hteq
            injection hteq with hK'eq
            exact hboth3 (h1a := h1a) (h1b := h1b) (h2a := h2a) (h2b := h2b) hK'eq
  exact hcard_old.trans htarget_card


end Papers.arxiv_2404_04065
