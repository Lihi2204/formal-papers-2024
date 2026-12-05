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

public import Papers.arxiv_2402_13340.FlatTreeCandidates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bound for Disjoint-Greedy (Section 2)

Completes the formalization of Section 2 (`main.tex:148-396`) of Steven van den Broek,
Wouter Meulemans, and Bettina Speckmann, *Greedy Monochromatic Island Partitions*
(`arXiv:2402.13340`): Lemma 1 (`lemma:disjoint-greedy:greedy-sol-lower`), the `6ℓ` optimal
partition upper bound, and Lemma 2 (`lemma:disjoint-greedy:lower`, the `Ω(n / log^2 n)`
approximation-ratio lower bound).

## Main results

* `Papers.arxiv_2402_13340.disjointGreedy_flatTree_superset`: Lemma 1
  (`lemma:disjoint-greedy:greedy-sol-lower`, `main.tex:222-226`).
* `Papers.arxiv_2402_13340.optPartition_flatTree_le`: `Opt_P ≤ 6 * ℓ` on `FlatTree(ℓ, ε, δ)`.
* `Papers.arxiv_2402_13340.disjointGreedy_approxRatio_lower`: Lemma 2
  (`lemma:disjoint-greedy:lower`, `main.tex:388-390`).
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### Lemma 1 (`lemma:disjoint-greedy:greedy-sol-lower`) -/

/-- Cardinality of `verticalRedLayer R i` is `2 ^ (ℓ - 1 - i)`. -/
theorem card_verticalRedLayer {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R) (i : Fin ℓ) :
    (verticalRedLayer R i).card = 2 ^ (ℓ - 1 - i.val) := by
  have hinj : Function.Injective (verticalRedIsland R i) := by
    intro j₁ j₂ heq
    by_contra hne
    have hdisj := verticalRedIsland_pairwise_disjoint hδ hδε hε_small hR
      (i₁ := i) (i₂ := i) (j₁ := j₁) (j₂ := j₂) (fun h ↦ hne (Fin.ext (Prod.mk.inj h).2))
    have hne_pt : (verticalRedIsland R i j₁).Nonempty := by
      rw [← Finset.card_pos, verticalRedIsland_card hδ hδε hε_small hR i j₁]
      simp only [redCount_eq]; positivity
    obtain ⟨p, hp⟩ := hne_pt
    exact Set.disjoint_left.mp hdisj (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ (heq ▸ hp))
  have hcard : (verticalRedLayer R i).card =
      ((Finset.univ : Finset (Fin (2 ^ (ℓ - 1 - i.val)))).image (verticalRedIsland R i)).card := by
    congr 1; ext I; simp [mem_verticalRedLayer_iff]
  rw [hcard, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Total number of vertical red islands in `V = verticalRedIslands R` is `2^ℓ - 1`. -/
theorem card_verticalRedIslands {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R) :
    (verticalRedIslands R).card = 2 ^ ℓ - 1 := by
  classical
  have hpw : ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)).PairwiseDisjoint
      (verticalRedLayer R) := by
    intro i₁ _ i₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro I hI₁ hI₂
    obtain ⟨j₁, rfl⟩ := mem_verticalRedLayer_iff.mp hI₁
    obtain ⟨j₂, heq⟩ := mem_verticalRedLayer_iff.mp hI₂
    have hdisj := verticalRedIsland_pairwise_disjoint hδ hδε hε_small hR
      (i₁ := i₁) (i₂ := i₂) (j₁ := j₁) (j₂ := j₂) (fun h ↦ hne (Fin.ext (Prod.mk.inj h).1))
    have hne_pt : (verticalRedIsland R i₁ j₁).Nonempty := by
      rw [← Finset.card_pos, verticalRedIsland_card hδ hδε hε_small hR i₁ j₁]
      simp only [redCount_eq]; positivity
    obtain ⟨p, hp⟩ := hne_pt
    exact Set.disjoint_left.mp hdisj (subset_convexHull ℝ _ hp)
      (subset_convexHull ℝ _ (heq.symm ▸ hp))
  have heq_u : verticalRedIslands R = Finset.univ.biUnion (verticalRedLayer R) := by
    ext I; simp [mem_verticalRedIslands_iff, mem_verticalRedLayer_iff]
  rw [heq_u, Finset.card_biUnion hpw]
  have hsum : ∑ i : Fin ℓ, (verticalRedLayer R i).card = ∑ k ∈ Finset.range ℓ, 2 ^ k := by
    calc ∑ i : Fin ℓ, (verticalRedLayer R i).card
        = ∑ i : Fin ℓ, 2 ^ (ℓ - 1 - i.val) :=
          Finset.sum_congr rfl fun i _ ↦ card_verticalRedLayer hδ hδε hε_small hR i
      _ = ∑ k ∈ Finset.range ℓ, 2 ^ (ℓ - 1 - k) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ (ℓ - 1 - k)) ℓ
      _ = ∑ k ∈ Finset.range ℓ, 2 ^ k := Finset.sum_range_reflect (fun k ↦ 2 ^ k) ℓ
  rw [hsum]
  have hpow : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have := hpow ℓ
  omega

/-- Parameterized core of Lemma 1: for any `(ε, δ)` satisfying `exists_good_params`, every
disjoint-greedy run on `FlatTree(ℓ, ε, δ)` selects all `2^ℓ - 1` vertical red islands first. -/
private lemma disjointGreedy_flatTree_superset_of_params {ℓ : ℕ} {ε δ : ℝ}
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
    {L : List (Finset Point)}
    (hL : IsDisjointGreedyRun (flatTreePoints ε δ R) (flatTreeColor R) L) :
    verticalRedIslands R ⊆ L.toFinset ∧ 2 ^ ℓ - 1 ≤ L.length := by
  have hL_nodup := hL.nodup
  rw [isDisjointGreedyRun_iff] at hL
  have hlayers : ∀ k : ℕ, k ≤ ℓ →
      2 ^ k - 1 ≤ L.length ∧
      (L.take (2 ^ k - 1)).toFinset =
        (Finset.univ.filter fun m : Fin ℓ ↦ ℓ - k ≤ m.val).biUnion (verticalRedLayer R) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      ext I
      simp only [pow_zero, Nat.sub_self, List.take_zero, List.toFinset_nil, Finset.notMem_empty,
        Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, false_iff, not_exists]
      intro m hm; omega
    | succ k ih =>
      intro hk1
      obtain ⟨hlen_prev, hprev_eq⟩ := ih (by omega)
      let ℓ' : Fin ℓ := ⟨ℓ - 1 - k, by omega⟩
      let prevSet :=
        (Finset.univ.filter fun m : Fin ℓ ↦ ℓ'.val < m.val).biUnion (verticalRedLayer R)
      have hprev_eq' : (L.take (2 ^ k - 1)).toFinset = prevSet := by
        rw [hprev_eq]; congr 1; ext m; simp [ℓ']; omega
      have hprev_card : prevSet.card = 2 ^ k - 1 := by
        rw [← hprev_eq', List.toFinset_card_of_nodup hL_nodup.take, List.length_take,
          Nat.min_eq_left hlen_prev]
      have hlayer_card : (verticalRedLayer R ℓ').card = 2 ^ k := by
        rw [card_verticalRedLayer hδ hδε hε_small hR ℓ']
        congr 1; dsimp only [ℓ']; omega
      have hdisj_pl : Disjoint prevSet (verticalRedLayer R ℓ') := by
        rw [Finset.disjoint_left]
        intro I hIp hIl
        rcases Finset.mem_biUnion.mp hIp with ⟨m, hm, hIm⟩
        have hm_gt : ℓ'.val < m.val := (Finset.mem_filter.mp hm).2
        obtain ⟨jm, rfl⟩ := mem_verticalRedLayer_iff.mp hIm
        obtain ⟨j', heq⟩ := mem_verticalRedLayer_iff.mp hIl
        have hdisj := verticalRedIsland_pairwise_disjoint hδ hδε hε_small hR
          (i₁ := m) (i₂ := ℓ') (j₁ := jm) (j₂ := j')
          (by intro h; have := (Prod.mk.inj h).1; omega)
        have hne_pt : (verticalRedIsland R m jm).Nonempty := by
          rw [← Finset.card_pos, verticalRedIsland_card hδ hδε hε_small hR m jm]
          simp only [redCount_eq]; positivity
        obtain ⟨p, hp⟩ := hne_pt
        exact Set.disjoint_left.mp hdisj (subset_convexHull ℝ _ hp)
          (subset_convexHull ℝ _ (heq.symm ▸ hp))
      have hstep : ∀ d : ℕ, d ≤ 2 ^ k →
          ∃ hlen_d : 2 ^ k - 1 + d ≤ L.length,
          ∀ j : ℕ, 2 ^ k - 1 ≤ j → (hj : j < 2 ^ k - 1 + d) →
            L[j]'(lt_of_lt_of_le hj hlen_d) ∈ verticalRedLayer R ℓ' := by
        intro d
        induction d with
        | zero =>
          intro _
          exact ⟨by omega, fun j h1 h2 ↦ by omega⟩
        | succ d ihd =>
          intro hd
          obtain ⟨hlen_d, hmem_d⟩ := ihd (by omega)
          let t := 2 ^ k - 1 + d
          have htake_sub : (L.take t).toFinset ⊆ prevSet ∪ verticalRedLayer R ℓ' := by
            intro I hI
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
            simp only [List.length_take] at hr
            have hrt : r < t := lt_of_lt_of_le hr (Nat.min_le_left _ _)
            have hrL : r < L.length := lt_of_lt_of_le hr (Nat.min_le_right _ _)
            rw [List.getElem_take]
            by_cases hrp : r < 2 ^ k - 1
            · apply Finset.mem_union_left
              rw [← hprev_eq', List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨r, by simp [hrp, hrL], by simp [List.getElem_take]⟩
            · exact Finset.mem_union_right _ (hmem_d r (by omega) hrt)
          have hcard_lt : (L.take t).toFinset.card < (prevSet ∪ verticalRedLayer R ℓ').card := by
            rw [Finset.card_union_of_disjoint hdisj_pl, hprev_card, hlayer_card,
              List.toFinset_card_of_nodup hL_nodup.take, List.length_take, Nat.min_eq_left hlen_d]
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          obtain ⟨G, hG_u, hG_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
          have hG_layer : G ∈ verticalRedLayer R ℓ' := by
            rcases Finset.mem_union.mp hG_u with hGp | hGl
            · exfalso; apply hG_not
              rw [← hprev_eq'] at hGp
              obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hGp)
              simp only [List.length_take] at hr
              rw [List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨r, by simp only [List.length_take]; omega, by simp [List.getElem_take]⟩
            · exact hGl
          obtain ⟨jG, rfl⟩ := mem_verticalRedLayer_iff.mp hG_layer
          have hG_disj : ∀ (r : ℕ) (hr : r < t),
              Disjoint (convexHull ℝ (verticalRedIsland R ℓ' jG : Set Point))
                (convexHull ℝ (L[r]'(lt_of_lt_of_le hr hlen_d) : Set Point)) := by
            intro r hr
            have hr_in : L[r]'(lt_of_lt_of_le hr hlen_d) ∈ (L.take t).toFinset := by
              rw [List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨r, by simp [hr, lt_of_lt_of_le hr hlen_d], by simp [List.getElem_take]⟩
            have hne_G : verticalRedIsland R ℓ' jG ≠ L[r]'(lt_of_lt_of_le hr hlen_d) :=
              fun heq ↦ hG_not (heq ▸ hr_in)
            rcases Finset.mem_union.mp (htake_sub hr_in) with hRp | hRl
            · rcases Finset.mem_biUnion.mp hRp with ⟨m, hm, hIm⟩
              obtain ⟨jm, heq⟩ := mem_verticalRedLayer_iff.mp hIm
              rw [← heq]
              exact verticalRedIsland_pairwise_disjoint hδ hδε hε_small hR
                (fun h ↦ by
                  have := (Finset.mem_filter.mp hm).2
                  have := (Prod.mk.inj h).1; omega)
            · obtain ⟨j', heq⟩ := mem_verticalRedLayer_iff.mp hRl
              rw [← heq]
              exact verticalRedIsland_pairwise_disjoint hδ hδε hε_small hR
                (fun h ↦ hne_G (by rw [← heq, Fin.ext (Prod.mk.inj h).2]))
          have ht_lt : t < L.length := by
            by_contra hge
            have hlen_eq : L.length = t := by omega
            have hne_G : (verticalRedIsland R ℓ' jG).Nonempty := by
              rw [← Finset.card_pos, verticalRedIsland_card hδ hδε hε_small hR ℓ' jG]
              simp only [redCount_eq]; positivity
            obtain ⟨p, hpG⟩ := hne_G
            have hpS : p ∈ flatTreePoints ε δ R :=
              (isMonochromaticIsland_verticalRedIsland hδ hδε hε_small hδ_small hR ℓ' jG).subset
                hpG
            rw [← hL.2.1] at hpS
            rcases Finset.mem_biUnion.mp hpS with ⟨I, hI, hpI⟩
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
            exact Set.disjoint_left.mp (hG_disj r (by omega))
              (subset_convexHull ℝ _ hpG) (subset_convexHull ℝ _ hpI)
          have hLt_ge : 2 * redCount ℓ'.val ≤ (L[t]'ht_lt).card := by
            have h1 := (hL.2.2 t ht_lt).2 (verticalRedIsland R ℓ' jG)
              (isMonochromaticIsland_verticalRedIsland hδ hδε hε_small hδ_small hR ℓ' jG)
              (fun r hr ↦ hG_disj r hr)
            rwa [verticalRedIsland_card hδ hδε hε_small hR ℓ' jG] at h1
          have hLt_disj_bar : ∀ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))), ℓ'.val < m.val →
              Disjoint (convexHull ℝ (L[t]'ht_lt : Set Point))
                (convexHull ℝ (verticalRedIsland R m jm : Set Point)) := by
            intro m jm hm
            have hm_in : verticalRedIsland R m jm ∈ prevSet :=
              Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩,
                mem_verticalRedLayer_iff.mpr ⟨jm, rfl⟩⟩
            rw [← hprev_eq', List.mem_toFinset, List.mem_iff_getElem] at hm_in
            rcases hm_in with ⟨r, hr, heq⟩
            simp only [List.length_take] at hr
            have hrt : r < t := by omega
            have hget : L[r]'(lt_of_lt_of_le hrt ht_lt.le) = verticalRedIsland R m jm := by
              simpa [List.getElem_take] using heq
            rw [← hget]
            exact (hL.2.2 t ht_lt).1 r hrt
          have hLt_layer : L[t]'ht_lt ∈ verticalRedLayer R ℓ' := by
            by_contra hnot
            have hLt_isl := hL.1 _ (List.getElem_mem ht_lt)
            obtain ⟨p₀, hp₀⟩ := hLt_isl.nonempty
            rcases mem_flatTreePoints_iff.mp (hLt_isl.subset hp₀) with hp₀R | hp₀B
            · have hall_red : ∀ p ∈ L[t]'ht_lt, p ∈ flatTreeRedSet R := by
                intro p hp
                have hc : flatTreeColor R p = true := by
                  rw [hLt_isl.isMonochromatic.eq_of_mem hp hp₀, flatTreeColor_of_mem_red hp₀R]
                by_contra hnr
                rw [flatTreeColor_of_notMem_red hnr] at hc; cases hc
              have hlt := red_candidate_card_lt hδ hδε hε_small hδ_small hObs1 hObs2 hObs3
                hR ℓ' hLt_isl hall_red hLt_disj_bar hnot
              omega
            · have hnotR₀ : p₀ ∉ flatTreeRedSet R :=
                Finset.disjoint_right.mp (disjoint_red_blue hδ hδε hε_small hδ_small hR) hp₀B
              have hall_blue : ∀ p ∈ L[t]'ht_lt, p ∈ flatTreeBlueSet ℓ ε δ := by
                intro p hp
                have hc : flatTreeColor R p = false := by
                  rw [hLt_isl.isMonochromatic.eq_of_mem hp hp₀, flatTreeColor_of_notMem_red hnotR₀]
                rcases mem_flatTreePoints_iff.mp (hLt_isl.subset hp) with hpR | hpB
                · rw [flatTreeColor_of_mem_red hpR] at hc; cases hc
                · exact hpB
              by_cases hsp : ∃ b₀ ∈ L[t]'ht_lt, ∃ b₁ ∈ L[t]'ht_lt, ∃ s₀ s₁ : SquareIdx ℓ,
                  b₀ ∈ flatTreeBlueAt ε δ s₀ ∧ b₁ ∈ flatTreeBlueAt ε δ s₁ ∧
                  ∃ (m : Fin ℓ) (jm : Fin (2 ^ (ℓ - 1 - m.val))),
                    ℓ'.val < m.val ∧
                    xCoord s₀.height.val s₀.pos.val < xCoord m.val jm.val ∧
                    xCoord m.val jm.val < xCoord s₁.height.val s₁.pos.val
              · have hlt := blue_interRegion_card_lt hδ hδε hε_small hR ℓ' hall_blue
                  hLt_disj_bar hsp
                omega
              · have hlt := blue_intraRegion_card_lt ℓ' hall_blue hsp
                omega
          refine ⟨by omega, fun j h1 h2 ↦ ?_⟩
          rcases lt_or_eq_of_le (show j ≤ t by omega) with hlt | rfl
          · exact hmem_d j h1 hlt
          · exact hLt_layer
      obtain ⟨hlen_new, hmem_new⟩ := hstep (2 ^ k) le_rfl
      have hpow_step : 2 ^ k - 1 + 2 ^ k = 2 ^ (k + 1) - 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        rw [pow_succ]; omega
      refine ⟨by omega, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro I hI
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hI)
        simp only [List.length_take] at hr
        have hr1 : r < 2 ^ (k + 1) - 1 := lt_of_lt_of_le hr (Nat.min_le_left _ _)
        have hrL : r < L.length := lt_of_lt_of_le hr (Nat.min_le_right _ _)
        rw [List.getElem_take]
        by_cases hrp : r < 2 ^ k - 1
        · have hIp : L[r]'hrL ∈ prevSet := by
            rw [← hprev_eq', List.mem_toFinset, List.mem_iff_getElem]
            exact ⟨r, by simp [hrp, hrL], by simp [List.getElem_take]⟩
          rcases Finset.mem_biUnion.mp hIp with ⟨m, hm, hIm⟩
          exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by have := (Finset.mem_filter.mp hm).2; dsimp only [ℓ'] at this; omega⟩, hIm⟩
        · exact Finset.mem_biUnion.mpr ⟨ℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only [ℓ']; omega⟩, hmem_new r (by omega) (by omega)⟩
      · have hbi_eq :
            (Finset.univ.filter fun m : Fin ℓ ↦ ℓ - (k + 1) ≤ m.val).biUnion (verticalRedLayer R) =
            prevSet ∪ verticalRedLayer R ℓ' := by
          ext I
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, prevSet]
          constructor
          · rintro ⟨m, hm, hIm⟩
            by_cases hgt : ℓ'.val < m.val
            · exact Or.inl ⟨m, hgt, hIm⟩
            · have heq : m = ℓ' := Fin.ext (by dsimp only [ℓ'] at *; omega)
              exact Or.inr (heq ▸ hIm)
          · rintro (⟨m, hm, hIm⟩ | hIl)
            · exact ⟨m, by dsimp only [ℓ'] at hm; omega, hIm⟩
            · exact ⟨ℓ', by dsimp only [ℓ']; omega, hIl⟩
        rw [hbi_eq, Finset.card_union_of_disjoint hdisj_pl, hprev_card, hlayer_card,
          List.toFinset_card_of_nodup hL_nodup.take, List.length_take,
          Nat.min_eq_left (by omega)]
        omega
  obtain ⟨hlen, htake⟩ := hlayers ℓ le_rfl
  refine ⟨?_, hlen⟩
  intro I hI
  have hI_take : I ∈ (L.take (2 ^ ℓ - 1)).toFinset := by
    rw [htake]
    obtain ⟨i, j, rfl⟩ := mem_verticalRedIslands_iff.mp hI
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
      mem_verticalRedLayer_iff.mpr ⟨j, rfl⟩⟩
  exact List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hI_take))

/-- **Lemma 1** (`lemma:disjoint-greedy:greedy-sol-lower`, `main.tex:222-226`): For every `ℓ ≥ 1`,
there exist `ε, δ > 0` such that on `FlatTree(ℓ, ε, δ)` with any valid red placement `R`, every
execution `L` of the disjoint-greedy algorithm returns a superset of the `2^ℓ - 1` vertical red
islands `V = verticalRedIslands R`. -/
theorem disjointGreedy_flatTree_superset {ℓ : ℕ} (_hℓ : 1 ≤ ℓ) :
    ∃ ε δ : ℝ, 0 < δ ∧ δ < ε ∧
      ∀ (R : SquareIdx ℓ → Finset Point), IsValidFlatTreeRed δ R →
        ∀ (L : List (Finset Point)),
          IsDisjointGreedyRun (flatTreePoints ε δ R) (flatTreeColor R) L →
            verticalRedIslands R ⊆ L.toFinset ∧ 2 ^ ℓ - 1 ≤ L.length := by
  obtain ⟨ε, δ, hδ, hδε, hε_small, hδ_small, hObs1, hObs2, hObs3⟩ := exists_good_params ℓ
  exact ⟨ε, δ, hδ, hδε, fun R hR L hL ↦
    disjointGreedy_flatTree_superset_of_params hδ hδε hε_small hδ_small hObs1 hObs2 hObs3 hR hL⟩

/-! ### Optimal Partition Upper Bound (`≤ 6ℓ`), Point Counts, and Lemma 2 -/

/-- Vertical separation between distinct horizontal layers `(t₁, i₁) ≠ (t₂, i₂)`:
`|±yHeight i₁ - ±yHeight i₂| ≥ 2 / 2^ℓ`. -/
private lemma layer_y_sep {ℓ : ℕ} {t₁ t₂ : Bool} {i₁ i₂ : Fin ℓ}
    (hne : t₁ ≠ t₂ ∨ i₁ ≠ i₂) :
    2 / (2 : ℝ) ^ ℓ ≤
      |(if t₁ then yHeight i₁.val else - yHeight i₁.val) -
        (if t₂ then yHeight i₂.val else - yHeight i₂.val)| := by
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero (fun h0 ↦ by have := i₁.isLt; omega)
  have h2ℓ2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ ℓ := pow_le_pow_right₀ (by norm_num) hℓ1
  have h2div : 2 / (2 : ℝ) ^ ℓ ≤ 1 := (div_le_one (by positivity)).mpr h2ℓ2
  rcases hne with ht_ne | hh_ne
  · cases t₁ <;> cases t₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add] at ht_ne ⊢
    · exact absurd rfl ht_ne
    · rw [abs_of_neg (by linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1])]
      linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1]
    · rw [abs_of_pos (by linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1])]
      linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1]
    · exact absurd rfl ht_ne
  · cases t₁ <;> cases t₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hh_ne) with hlt | hgt
      · have hg := yHeight_gap hlt
        rw [abs_of_pos (by linarith [show (0 : ℝ) < 2 / (2 : ℝ) ^ ℓ by positivity])]; linarith
      · have hg := yHeight_gap hgt
        rw [abs_of_neg (by linarith [show (0 : ℝ) < 2 / (2 : ℝ) ^ ℓ by positivity])]; linarith
    · rw [abs_of_neg (by linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1])]
      linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1]
    · rw [abs_of_pos (by linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1])]
      linarith [(yHeight_bounds i₁.val).1, (yHeight_bounds i₂.val).1]
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hh_ne) with hlt | hgt
      · have hg := yHeight_gap hlt
        rw [abs_of_neg (by linarith [show (0 : ℝ) < 2 / (2 : ℝ) ^ ℓ by positivity])]; linarith
      · have hg := yHeight_gap hgt
        rw [abs_of_pos (by linarith [show (0 : ℝ) < 2 / (2 : ℝ) ^ ℓ by positivity])]; linarith

/-- No blue point of `FlatTree(ℓ, ε, δ)` lies strictly inside the open horizontal strip
`|y - y_c| < δ / 2` around any layer `y_c = ± yHeight i`. -/
private lemma bluePt_not_in_open_horizontal_strip {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (t : Bool) (i : Fin ℓ) {b : Point} (hb : b ∈ flatTreeBlueSet ℓ ε δ) :
    δ / 2 ≤ |b 1 - (if t then yHeight i.val else - yHeight i.val)| := by
  set yc : ℝ := if t then yHeight i.val else - yHeight i.val
  rcases mem_flatTreeBlueSet_iff.mp hb with ⟨s, hbs⟩
  by_cases hsame : s.top = t ∧ s.height = i
  · rcases mem_flatTreeBlueAt_iff.mp hbs with ⟨nb, hnb, σ, rfl⟩
    have hcy : (squareCenter s) 1 = yc := by simp [squareCenter_one, hsame.1, hsame.2, yc]
    rw [← hcy]
    have hne : squareCenter s ≠ squareCenter nb := fun heq ↦
      self_notMem_squareNeighbors s (squareCenter_inj heq ▸ hnb)
    have hsgn : |(if σ then (1 : ℝ) else -1)| = 1 := by cases σ <;> simp
    let v := squareCenter nb - squareCenter s
    by_cases hdy : v 1 = 0
    · have hdx : v 0 ≠ 0 := by
        intro hx0; apply hne
        ext c; fin_cases c
        · change (squareCenter s) 0 = (squareCenter nb) 0
          simp only [v, PiLp.sub_apply] at hx0; linarith
        · change (squareCenter s) 1 = (squareCenter nb) 1
          simp only [v, PiLp.sub_apply] at hdy; linarith
      obtain ⟨r, hb_eq, _, _, _, _, _⟩ := outerTangentSqPt_spec hδ hδε hne σ
      have hnorm : ‖v‖ = |v 0| := by
        have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, hdy]
        nlinarith [norm_nonneg v, sq_abs (v 0), abs_nonneg (v 0)]
      have hu1 : ((1 / ‖v‖) • v) 1 = 0 := by simp [hdy]
      have hu0_abs : |((1 / ‖v‖) • v) 0| = 1 := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, hnorm, abs_abs]
        exact inv_mul_cancel₀ (abs_ne_zero.mpr hdx)
      have hdiff1 :
          outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 1 - (squareCenter s) 1 =
          (if σ then (1 : ℝ) else -1) * (δ / 2) * ((1 / ‖v‖) • v) 0 := by
        dsimp only [v] at hdy ⊢
        rw [hb_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one, hdy]; ring
      rw [hdiff1, abs_mul, abs_mul, hu0_abs, mul_one, hsgn, one_mul, abs_of_pos (half_pos hδ)]
    · have hv1_ge : 2 / (2 : ℝ) ^ ℓ ≤ |v 1| := by
        have hdiff_layer : nb.top ≠ s.top ∨ nb.height ≠ s.height := by
          by_contra h; push Not at h; apply hdy; simp [v, squareCenter_one, h.1, h.2]
        simpa only [v, PiLp.sub_apply, squareCenter_one] using layer_y_sep hdiff_layer
      have hv_norm_le : ‖v‖ ≤ 6 * (2 : ℝ) ^ ℓ := by
        have h0 : |v 0| ≤ (2 : ℝ) ^ ℓ := by
          simp only [v, PiLp.sub_apply, squareCenter_zero, abs_le]
          have h1 : (0 : ℝ) ≤ (xCoord nb.height.val nb.pos.val : ℝ) := by positivity
          have h2 : (xCoord nb.height.val nb.pos.val : ℝ) ≤ (2 : ℝ) ^ ℓ := by
            exact_mod_cast (xCoord_lt nb.height nb.pos).le
          have h3 : (0 : ℝ) ≤ (xCoord s.height.val s.pos.val : ℝ) := by positivity
          have h4 : (xCoord s.height.val s.pos.val : ℝ) ≤ (2 : ℝ) ^ ℓ := by
            exact_mod_cast (xCoord_lt s.height s.pos).le
          exact ⟨by linarith, by linarith⟩
        have h1 : |v 1| ≤ 5 * (2 : ℝ) ^ ℓ := by
          have h2ℓ : (1 : ℝ) ≤ (2 : ℝ) ^ ℓ := one_le_pow₀ (by norm_num)
          simp only [v, PiLp.sub_apply, squareCenter_one, abs_le]
          have ha := yHeight_bounds nb.height.val
          have hb' := yHeight_bounds s.height.val
          cases nb.top <;> cases s.top <;> simp <;> constructor <;> linarith
        have hsq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs]
        nlinarith [norm_nonneg v, sq_abs (v 0), sq_abs (v 1), abs_nonneg (v 0), abs_nonneg (v 1),
          show (0 : ℝ) ≤ (2 : ℝ) ^ ℓ by positivity]
      have hL : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
      obtain ⟨r, hb_eq, hr_lo, _, _, _, _⟩ := outerTangentSqPt_spec hδ hδε hne σ
      have hu1_ge : 1 / (3 * (2 : ℝ) ^ (2 * ℓ)) ≤ |((1 / ‖v‖) • v) 1| := by
        simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, one_div, abs_inv, abs_of_pos hL]
        rw [← one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hL]
        have h2pow : (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ := by
          rw [show 2 * ℓ = ℓ + ℓ by omega, pow_add]
        have h1 : 2 ≤ (2 : ℝ) ^ ℓ * |v 1| := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ ℓ)).mp hv1_ge
          linarith
        rw [h2pow]
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ℓ by positivity]
      have hu0_le : |((1 / ‖v‖) • v) 0| ≤ 1 := by
        have h1 : ‖(1 / ‖v‖) • v‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hL)]; field_simp [hL.ne']
        have hsq : ‖(1 / ‖v‖) • v‖ ^ 2 =
            (((1 / ‖v‖) • v) 0) ^ 2 + (((1 / ‖v‖) • v) 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, mul_pow]
        nlinarith [sq_abs (((1 / ‖v‖) • v) 0)]
      have hdiff1 :
          outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 1 - (squareCenter s) 1 =
          r * ((1 / ‖v‖) • v) 1 + (if σ then (1 : ℝ) else -1) * (δ / 2) * ((1 / ‖v‖) • v) 0 := by
        rw [hb_eq]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]; ring
      have h2nd : |(if σ then (1 : ℝ) else -1) * (δ / 2) * ((1 / ‖v‖) • v) 0| ≤ δ / 2 := by
        rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos (half_pos hδ)]; nlinarith
      have h1st : (ε - δ) / (6 * (2 : ℝ) ^ (2 * ℓ)) ≤ |r * ((1 / ‖v‖) • v) 1| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
        have heq : (ε - δ) / (6 * (2 : ℝ) ^ (2 * ℓ)) =
            ((ε - δ) / 2) * (1 / (3 * (2 : ℝ) ^ (2 * ℓ))) := by ring
        rw [heq]
        exact mul_le_mul hr_lo hu1_ge (by positivity) (by linarith)
      have htri : |r * ((1 / ‖v‖) • v) 1| -
            |(if σ then (1 : ℝ) else -1) * (δ / 2) * ((1 / ‖v‖) • v) 0| ≤
          |outerTangentSqPt ε δ (squareCenter s) (squareCenter nb) σ 1 - (squareCenter s) 1| := by
        rw [hdiff1]
        have := abs_sub_abs_le_abs_sub (r * ((1 / ‖v‖) • v) 1)
          (- ((if σ then (1 : ℝ) else -1) * (δ / 2) * ((1 / ‖v‖) • v) 0))
        simpa [sub_neg_eq_add, abs_neg] using this
      have hδ_mul : δ * (64 * (2 : ℝ) ^ (2 * ℓ)) < ε := (lt_div_iff₀ (by positivity)).mp hδ_small
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * ℓ) := one_le_pow₀ (by norm_num)
      have hgap : δ ≤ (ε - δ) / (6 * (2 : ℝ) ^ (2 * ℓ)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
  · have hsq := (bluePt_in_square hδ hδε hbs).2.1
    have hsep : 2 / (2 : ℝ) ^ ℓ ≤ |(squareCenter s) 1 - yc| := by
      have hdiff_layer : s.top ≠ t ∨ s.height ≠ i := by
        by_contra h; push Not at h; exact hsame h
      simpa only [squareCenter_one, yc] using layer_y_sep hdiff_layer
    have htri := abs_sub_abs_le_abs_sub ((squareCenter s) 1 - yc) ((squareCenter s) 1 - b 1)
    rw [show ((squareCenter s) 1 - yc) - ((squareCenter s) 1 - b 1) = b 1 - yc by ring,
      abs_sub_comm ((squareCenter s) 1) (b 1)] at htri
    have hε_ℓ : ε < 1 / (2 : ℝ) ^ ℓ := by
      have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
      have : 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) ≤ 1 / (2 : ℝ) ^ ℓ :=
        div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
      linarith
    have h2eq : (2 : ℝ) / (2 : ℝ) ^ ℓ = 2 * (1 / (2 : ℝ) ^ ℓ) := by ring
    linarith

/-- The optimal monochromatic island partition on `FlatTree(ℓ, ε, δ)` has size at most `6 * ℓ`
(`main.tex:391-395`, via 3 horizontal strips per layer `(t, i)`). -/
theorem optPartition_flatTree_le {ℓ : ℕ} {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R) :
    optPartition (flatTreePoints ε δ R) (flatTreeColor R) ≤ 6 * ℓ := by
  classical
  let yc (t : Bool) (i : Fin ℓ) : ℝ := if t then yHeight i.val else - yHeight i.val
  let strip (k : Fin 3 × Bool × Fin ℓ) : Set Point :=
    let y := yc k.2.1 k.2.2
    if k.1 = 0 then {p : Point | |p 1 - y| < δ / 2}
    else if k.1 = 1 then {p : Point | y + δ / 2 ≤ p 1 ∧ p 1 ≤ y + ε / 2}
    else {p : Point | y - ε / 2 ≤ p 1 ∧ p 1 ≤ y - δ / 2}
  have hconv_strip : ∀ k, Convex ℝ (strip k) := by
    intro ⟨c, t, i⟩ a ha b hb u v hu hv huv
    simp only [strip] at ha hb ⊢
    fin_cases c
    · change |(u • a + v • b) 1 - yc t i| < δ / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hrew : u * a 1 + v * b 1 - yc t i = u * (a 1 - yc t i) + v * (b 1 - yc t i) := by
        linear_combination (yc t i) * huv
      rw [hrew]
      have htri : |u * (a 1 - yc t i) + v * (b 1 - yc t i)| ≤
          u * |a 1 - yc t i| + v * |b 1 - yc t i| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv])
      have ha' : |a 1 - yc t i| < δ / 2 := by simpa using ha
      have hb' : |b 1 - yc t i| < δ / 2 := by simpa using hb
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1; simpa using hb'
      · nlinarith
    · have ha' : yc t i + δ / 2 ≤ a 1 ∧ a 1 ≤ yc t i + ε / 2 := by simpa using ha
      have hb' : yc t i + δ / 2 ≤ b 1 ∧ b 1 ≤ yc t i + ε / 2 := by simpa using hb
      change yc t i + δ / 2 ≤ (u • a + v • b) 1 ∧ (u • a + v • b) 1 ≤ yc t i + ε / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlo : u * (yc t i + δ / 2) + v * (yc t i + δ / 2) = yc t i + δ / 2 := by
        linear_combination (yc t i + δ / 2) * huv
      have hhi : u * (yc t i + ε / 2) + v * (yc t i + ε / 2) = yc t i + ε / 2 := by
        linear_combination (yc t i + ε / 2) * huv
      exact ⟨by linarith [mul_le_mul_of_nonneg_left ha'.1 hu, mul_le_mul_of_nonneg_left hb'.1 hv],
        by linarith [mul_le_mul_of_nonneg_left ha'.2 hu, mul_le_mul_of_nonneg_left hb'.2 hv]⟩
    · have ha' : yc t i - ε / 2 ≤ a 1 ∧ a 1 ≤ yc t i - δ / 2 := by simpa using ha
      have hb' : yc t i - ε / 2 ≤ b 1 ∧ b 1 ≤ yc t i - δ / 2 := by simpa using hb
      change yc t i - ε / 2 ≤ (u • a + v • b) 1 ∧ (u • a + v • b) 1 ≤ yc t i - δ / 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hlo : u * (yc t i - ε / 2) + v * (yc t i - ε / 2) = yc t i - ε / 2 := by
        linear_combination (yc t i - ε / 2) * huv
      have hhi : u * (yc t i - δ / 2) + v * (yc t i - δ / 2) = yc t i - δ / 2 := by
        linear_combination (yc t i - δ / 2) * huv
      exact ⟨by linarith [mul_le_mul_of_nonneg_left ha'.1 hu, mul_le_mul_of_nonneg_left hb'.1 hv],
        by linarith [mul_le_mul_of_nonneg_left ha'.2 hu, mul_le_mul_of_nonneg_left hb'.2 hv]⟩
  have hstrip_bounds : ∀ k p, p ∈ strip k → |p 1 - yc k.2.1 k.2.2| ≤ ε / 2 := by
    intro ⟨c, t, i⟩ p hp
    simp only [strip] at hp
    change |p 1 - yc t i| ≤ ε / 2
    fin_cases c
    · have hp' : |p 1 - yc t i| < δ / 2 := by simpa using hp
      linarith
    · have hp' : yc t i + δ / 2 ≤ p 1 ∧ p 1 ≤ yc t i + ε / 2 := by simpa using hp
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
    · have hp' : yc t i - ε / 2 ≤ p 1 ∧ p 1 ≤ yc t i - δ / 2 := by simpa using hp
      rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hstrip_disj : Pairwise fun k₁ k₂ ↦ Disjoint (strip k₁) (strip k₂) := by
    intro ⟨c₁, t₁, i₁⟩ ⟨c₂, t₂, i₂⟩ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    by_cases hti : t₁ = t₂ ∧ i₁ = i₂
    · rcases hti with ⟨rfl, rfl⟩
      have hc : c₁ ≠ c₂ := fun h ↦ hne (by rw [h])
      have h0 : ∀ q ∈ strip (0, t₁, i₁), |q 1 - yc t₁ i₁| < δ / 2 := fun q hq ↦ hq
      have h1 : ∀ q ∈ strip (1, t₁, i₁),
          yc t₁ i₁ + δ / 2 ≤ q 1 ∧ q 1 ≤ yc t₁ i₁ + ε / 2 := fun q hq ↦ hq
      have h2 : ∀ q ∈ strip (2, t₁, i₁),
          yc t₁ i₁ - ε / 2 ≤ q 1 ∧ q 1 ≤ yc t₁ i₁ - δ / 2 := fun q hq ↦ hq
      fin_cases c₁ <;> fin_cases c₂
      · exact absurd rfl hc
      · have a := abs_lt.mp (h0 p hp₁); have b := h1 p hp₂; linarith
      · have a := abs_lt.mp (h0 p hp₁); have b := h2 p hp₂; linarith
      · have a := h1 p hp₁; have b := abs_lt.mp (h0 p hp₂); linarith
      · exact absurd rfl hc
      · have a := h1 p hp₁; have b := h2 p hp₂; linarith
      · have a := h2 p hp₁; have b := abs_lt.mp (h0 p hp₂); linarith
      · have a := h2 p hp₁; have b := h1 p hp₂; linarith
      · exact absurd rfl hc
    · have hb₁ : |p 1 - yc t₁ i₁| ≤ ε / 2 := hstrip_bounds ⟨c₁, t₁, i₁⟩ p hp₁
      have hb₂ : |p 1 - yc t₂ i₂| ≤ ε / 2 := hstrip_bounds ⟨c₂, t₂, i₂⟩ p hp₂
      have hsep : 2 / (2 : ℝ) ^ ℓ ≤ |yc t₁ i₁ - yc t₂ i₂| :=
        layer_y_sep (by by_contra h; push Not at h; exact hti h)
      have htri : |yc t₁ i₁ - yc t₂ i₂| ≤ |p 1 - yc t₁ i₁| + |p 1 - yc t₂ i₂| := by
        rw [show yc t₁ i₁ - yc t₂ i₂ = (p 1 - yc t₂ i₂) - (p 1 - yc t₁ i₁) by ring]
        exact (abs_sub _ _).trans (by linarith)
      have hε_ℓ : ε < 1 / (2 : ℝ) ^ ℓ := by
        have hle : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * ℓ) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
        have : 1 / (64 * (2 : ℝ) ^ (2 * ℓ)) ≤ 1 / (2 : ℝ) ^ ℓ :=
          div_le_div_of_nonneg_left (by norm_num) hpos (by linarith)
        linarith
      have h2eq : (2 : ℝ) / (2 : ℝ) ^ ℓ = 2 * (1 / (2 : ℝ) ^ ℓ) := by ring
      linarith
  let block (k : Fin 3 × Bool × Fin ℓ) : Finset Point :=
    (flatTreePoints ε δ R).filter fun p ↦ p ∈ strip k
  let P : Finset (Finset Point) := (Finset.univ.image block).filter Finset.Nonempty
  have hP : IsIslandPartition (flatTreePoints ε δ R) (flatTreeColor R) P := by
    rw [isIslandPartition_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨hI_img, hI_ne⟩ := Finset.mem_filter.mp hI
      rcases Finset.mem_image.mp hI_img with ⟨⟨c, t, i⟩, _, rfl⟩
      rw [isMonochromaticIsland_iff]
      refine ⟨?_, hI_ne, ?_⟩
      · rw [EuclideanGeometry.isIslandIn_iff_subset]
        refine ⟨Finset.filter_subset _ _, fun q hqS hqH ↦ ?_⟩
        have hq_st : q ∈ strip (c, t, i) :=
          convexHull_min (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
            (hconv_strip (c, t, i)) hqH
        exact Finset.mem_filter.mpr ⟨hqS, hq_st⟩
      · rw [isMonochromatic_iff]
        intro p hp q hq
        obtain ⟨hpS, hp_st⟩ := Finset.mem_filter.mp hp
        obtain ⟨hqS, hq_st⟩ := Finset.mem_filter.mp hq
        fin_cases c
        · have hpR : p ∈ flatTreeRedSet R := by
            rcases mem_flatTreePoints_iff.mp hpS with hR' | hB'
            · exact hR'
            · exfalso
              have hge := bluePt_not_in_open_horizontal_strip hδ hδε hε_small hδ_small t i hB'
              have hp' : |p 1 - yc t i| < δ / 2 := by simpa [strip] using hp_st
              dsimp only [yc] at hp'; linarith
          have hqR : q ∈ flatTreeRedSet R := by
            rcases mem_flatTreePoints_iff.mp hqS with hR' | hB'
            · exact hR'
            · exfalso
              have hge := bluePt_not_in_open_horizontal_strip hδ hδε hε_small hδ_small t i hB'
              have hq' : |q 1 - yc t i| < δ / 2 := by simpa [strip] using hq_st
              dsimp only [yc] at hq'; linarith
          rw [flatTreeColor_of_mem_red hpR, flatTreeColor_of_mem_red hqR]
        · have hnotR : ∀ x ∈ flatTreePoints ε δ R, x ∈ strip (1, t, i) → x ∉ flatTreeRedSet R := by
            intro x _ hx_st hxR
            rcases mem_flatTreeRedSet_iff.mp hxR with ⟨s, hxs⟩
            have hx_red : x ∈ strip (0, s.top, s.height) := by
              change |x 1 - yc s.top s.height| < δ / 2
              simpa [yc, squareCenter_one] using (redPt_in_open_ball_coords hR hxs).2
            exact Set.disjoint_left.mp
              (hstrip_disj (show (0, s.top, s.height) ≠ (1, t, i) by simp)) hx_red hx_st
          rw [flatTreeColor_of_notMem_red (hnotR p hpS hp_st),
            flatTreeColor_of_notMem_red (hnotR q hqS hq_st)]
        · have hnotR : ∀ x ∈ flatTreePoints ε δ R, x ∈ strip (2, t, i) → x ∉ flatTreeRedSet R := by
            intro x _ hx_st hxR
            rcases mem_flatTreeRedSet_iff.mp hxR with ⟨s, hxs⟩
            have hx_red : x ∈ strip (0, s.top, s.height) := by
              change |x 1 - yc s.top s.height| < δ / 2
              simpa [yc, squareCenter_one] using (redPt_in_open_ball_coords hR hxs).2
            exact Set.disjoint_left.mp
              (hstrip_disj (show (0, s.top, s.height) ≠ (2, t, i) by simp)) hx_red hx_st
          rw [flatTreeColor_of_notMem_red (hnotR p hpS hp_st),
            flatTreeColor_of_notMem_red (hnotR q hqS hq_st)]
    · ext p
      simp only [Finset.mem_biUnion, id_eq, P, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨I, ⟨⟨k, rfl⟩, _⟩, hpI⟩
        exact (Finset.mem_filter.mp hpI).1
      · intro hpS
        rcases mem_flatTreePoints_iff.mp hpS with hpR | hpB
        · rcases mem_flatTreeRedSet_iff.mp hpR with ⟨s, hps⟩
          have hst : p ∈ strip (0, s.top, s.height) := by
            change |p 1 - yc s.top s.height| < δ / 2
            simpa [yc, squareCenter_one] using (redPt_in_open_ball_coords hR hps).2
          have hpb : p ∈ block (0, s.top, s.height) := Finset.mem_filter.mpr ⟨hpS, hst⟩
          exact ⟨block (0, s.top, s.height), ⟨⟨(0, s.top, s.height), rfl⟩, ⟨p, hpb⟩⟩, hpb⟩
        · rcases mem_flatTreeBlueSet_iff.mp hpB with ⟨s, hps⟩
          have hsq := (bluePt_in_square hδ hδε hps).2.1
          have hge := bluePt_not_in_open_horizontal_strip hδ hδε hε_small hδ_small
            s.top s.height hpB
          simp only [squareCenter_one] at hsq
          have hst : p ∈ strip (1, s.top, s.height) ∨ p ∈ strip (2, s.top, s.height) := by
            by_cases hsign : 0 ≤ p 1 - yc s.top s.height
            · left
              change yc s.top s.height + δ / 2 ≤ p 1 ∧ p 1 ≤ yc s.top s.height + ε / 2
              dsimp only [yc] at hsign ⊢
              rw [abs_of_nonneg hsign] at hge hsq
              exact ⟨by linarith, by linarith⟩
            · right
              change yc s.top s.height - ε / 2 ≤ p 1 ∧ p 1 ≤ yc s.top s.height - δ / 2
              dsimp only [yc] at hsign ⊢
              rw [abs_of_neg (by linarith)] at hge hsq
              exact ⟨by linarith, by linarith⟩
          rcases hst with h1 | h2
          · have hpb : p ∈ block (1, s.top, s.height) := Finset.mem_filter.mpr ⟨hpS, h1⟩
            exact ⟨block (1, s.top, s.height), ⟨⟨(1, s.top, s.height), rfl⟩, ⟨p, hpb⟩⟩, hpb⟩
          · have hpb : p ∈ block (2, s.top, s.height) := Finset.mem_filter.mpr ⟨hpS, h2⟩
            exact ⟨block (2, s.top, s.height), ⟨⟨(2, s.top, s.height), rfl⟩, ⟨p, hpb⟩⟩, hpb⟩
    · intro I hI J hJ hIJ
      obtain ⟨hI_img, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hI)
      obtain ⟨hJ_img, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hJ)
      rcases Finset.mem_image.mp hI_img with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hJ_img with ⟨k₂, _, rfl⟩
      have hk : k₁ ≠ k₂ := fun h ↦ hIJ (by rw [h])
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      exact Set.disjoint_left.mp (hstrip_disj hk)
        (convexHull_min (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
          (hconv_strip k₁) hx₁)
        (convexHull_min (fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2)
          (hconv_strip k₂) hx₂)
  have hP_card : P.card ≤ 6 * ℓ := by
    calc P.card ≤ (Finset.univ.image block).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin 3 × Bool × Fin ℓ)).card := Finset.card_image_le
      _ = 6 * ℓ := by simp; ring
  exact (optPartition_le_card hP).trans hP_card

/-- Point count bounds for `FlatTree(ℓ, ε, δ)`: `ℓ * 2^(ℓ + 6) ≤ |S| ≤ 92 * ℓ * 2^ℓ` (`ℓ ≥ 1`). -/
theorem card_flatTreePoints_bounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ε δ : ℝ}
    (hδ : 0 < δ) (hδε : δ < ε) (hε_small : ε < 1 / (64 * (2 : ℝ) ^ (2 * ℓ)))
    (hδ_small : δ < ε / (64 * (2 : ℝ) ^ (2 * ℓ)))
    {R : SquareIdx ℓ → Finset Point} (hR : IsValidFlatTreeRed δ R) :
    ℓ * 2 ^ (ℓ + 6) ≤ (flatTreePoints ε δ R).card ∧
      (flatTreePoints ε δ R).card ≤ 92 * ℓ * 2 ^ ℓ := by
  classical
  have hR' := isValidFlatTreeRed_iff.mp hR
  have hred_eq : (flatTreeRedSet R).card = ℓ * 2 ^ (ℓ + 6) := by
    have hpw : ((Finset.univ : Finset (SquareIdx ℓ)) : Set (SquareIdx ℓ)).PairwiseDisjoint R := by
      intro s₁ _ s₂ _ hne
      exact disjoint_red_sets hδ hδε hε_small hR hne
    have hbi : flatTreeRedSet R = Finset.univ.biUnion R := by
      ext p; simp [mem_flatTreeRedSet_iff]
    rw [hbi, Finset.card_biUnion hpw]
    let sqEquiv : SquareIdx ℓ ≃ Bool × Σ i : Fin ℓ, Fin (2 ^ (ℓ - 1 - i.val)) :=
      { toFun := fun s ↦ (s.top, ⟨s.height, s.pos⟩)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hsum : ∑ s : SquareIdx ℓ, (R s).card =
        ∑ p : Bool × Σ i : Fin ℓ, Fin (2 ^ (ℓ - 1 - i.val)), redCount p.2.1.val := by
      rw [← Fintype.sum_equiv sqEquiv (fun s ↦ (R s).card)
        (fun p ↦ redCount p.2.1.val) (fun s ↦ (hR' s).1)]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_bool, smul_eq_mul]
    have hterm : ∀ i : Fin ℓ, 2 ^ (ℓ - 1 - i.val) * redCount i.val = 2 ^ (ℓ + 5) := fun i ↦ by
      simp only [redCount_eq]; rw [← pow_add]; congr 1; omega
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show ℓ + 6 = (ℓ + 5) + 1 by omega, pow_succ]; ring
  have hblue_le : (flatTreeBlueSet ℓ ε δ).card ≤ 28 * 2 ^ ℓ := by
    have hbi : flatTreeBlueSet ℓ ε δ =
        (Finset.univ : Finset (SquareIdx ℓ)).biUnion (flatTreeBlueAt ε δ) := by
      ext p; simp [mem_flatTreeBlueSet_iff]
    rw [hbi]
    have hcard_sq : Fintype.card (SquareIdx ℓ) = 2 * (2 ^ ℓ - 1) := by
      let sqEquiv : SquareIdx ℓ ≃ Bool × Σ i : Fin ℓ, Fin (2 ^ (ℓ - 1 - i.val)) :=
        { toFun := fun s ↦ (s.top, ⟨s.height, s.pos⟩)
          invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr sqEquiv, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_sigma]
      simp only [Fintype.card_fin]
      have hsum : ∑ i : Fin ℓ, 2 ^ (ℓ - 1 - i.val) = 2 ^ ℓ - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ (ℓ - 1 - k))]
        have hrefl : ∑ k ∈ Finset.range ℓ, 2 ^ (ℓ - 1 - k) = ∑ k ∈ Finset.range ℓ, 2 ^ k := by
          rw [← Finset.sum_range_reflect (fun k ↦ 2 ^ k) ℓ]
        rw [hrefl]
        have hpow : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
          intro n; induction n with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
        have := hpow ℓ; omega
      rw [hsum]
    calc (Finset.univ.biUnion (flatTreeBlueAt ε δ)).card
        ≤ ∑ s : SquareIdx ℓ, (flatTreeBlueAt ε δ s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : SquareIdx ℓ, 14 := Finset.sum_le_sum fun s _ ↦ card_flatTreeBlueAt_le ε δ s
      _ = Fintype.card (SquareIdx ℓ) * 14 := by simp
      _ = 2 * (2 ^ ℓ - 1) * 14 := by rw [hcard_sq]
      _ ≤ 28 * 2 ^ ℓ := by omega
  have hpts_eq : flatTreePoints ε δ R = flatTreeRedSet R ∪ flatTreeBlueSet ℓ ε δ := by
    ext p; simp [mem_flatTreePoints_iff]
  rw [hpts_eq, Finset.card_union_of_disjoint (disjoint_red_blue hδ hδε hε_small hδ_small hR),
    hred_eq]
  have hred_rew : ℓ * 2 ^ (ℓ + 6) = 64 * ℓ * 2 ^ ℓ := by rw [pow_add]; norm_num; ring
  have h28 : 28 * 2 ^ ℓ ≤ 28 * ℓ * 2 ^ ℓ := by
    have : 28 ≤ 28 * ℓ := Nat.le_mul_of_pos_right 28 (by omega)
    exact Nat.mul_le_mul_right _ this
  have h92 : 64 * ℓ * 2 ^ ℓ + 28 * ℓ * 2 ^ ℓ = 92 * ℓ * 2 ^ ℓ := by ring
  exact ⟨by omega, by omega⟩

/-- **Lemma 2** (`lemma:disjoint-greedy:lower`, `main.tex:388-390`): The disjoint-greedy algorithm
has an approximation ratio of `Ω(n / log^2 n)`. Concretely, there is an explicit constant
`c = 1 / 4416 > 0` such that for every `ℓ ≥ 2`, there is a two-colored planar point set `(S, col)`
of size `n ≥ 2^(ℓ + 6)` on which every disjoint-greedy run `L` satisfies
`c * (n / (log n)^2) ≤ |L| / Opt_P`. -/
theorem disjointGreedy_approxRatio_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ ℓ : ℕ, 2 ≤ ℓ →
      ∃ (S : Finset Point) (col : Point → Bool),
        2 ^ (ℓ + 6) ≤ S.card ∧
        ∀ L : List (Finset Point), IsDisjointGreedyRun S col L →
          c * ((S.card : ℝ) / (Real.log (S.card : ℝ)) ^ 2) ≤
            (L.length : ℝ) / (optPartition S col : ℝ) := by
  refine ⟨1 / 4416, by norm_num, fun ℓ hℓ ↦ ?_⟩
  obtain ⟨ε, δ, hδ, hδε, hε_small, hδ_small, hObs1, hObs2, hObs3⟩ := exists_good_params ℓ
  let R := defaultFlatTreeRed ℓ δ
  have hR : IsValidFlatTreeRed δ R := isValidFlatTreeRed_default hδ
  refine ⟨flatTreePoints ε δ R, flatTreeColor R, ?_, fun L hL ↦ ?_⟩
  · have hlo := (card_flatTreePoints_bounds (by omega) hδ hδε hε_small hδ_small hR).1
    have : 2 ^ (ℓ + 6) ≤ ℓ * 2 ^ (ℓ + 6) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hopt_le : optPartition (flatTreePoints ε δ R) (flatTreeColor R) ≤ 6 * ℓ :=
      optPartition_flatTree_le hδ hδε hε_small hδ_small hR
    have hcard_b := card_flatTreePoints_bounds (by omega) hδ hδε hε_small hδ_small hR
    have hneS : (flatTreePoints ε δ R).Nonempty := Finset.card_pos.mp (by
      have : 0 < ℓ * 2 ^ (ℓ + 6) := by positivity
      omega)
    have hopt_pos : (0 : ℝ) < (optPartition (flatTreePoints ε δ R) (flatTreeColor R) : ℝ) := by
      exact_mod_cast optPartition_pos_of_nonempty hneS
    have hL_ge : 2 ^ ℓ - 1 ≤ L.length :=
      (disjointGreedy_flatTree_superset_of_params hδ hδε hε_small hδ_small
        hObs1 hObs2 hObs3 hR hL).2
    have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hL_real : (2 : ℝ) ^ ℓ / 2 ≤ (L.length : ℝ) := by
      have h1 : 2 ^ (ℓ - 1) ≤ 2 ^ ℓ - 1 := by
        have h2 : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
          conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
        have : 1 ≤ 2 ^ (ℓ - 1) := Nat.one_le_two_pow
        omega
      have h2 : (2 : ℝ) ^ (ℓ - 1) ≤ (L.length : ℝ) := by exact_mod_cast h1.trans hL_ge
      have h3 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      linarith
    have hratio_lb : (2 : ℝ) ^ ℓ / (12 * (ℓ : ℝ)) ≤
        (L.length : ℝ) / (optPartition (flatTreePoints ε δ R) (flatTreeColor R) : ℝ) := by
      have hopt_r : (optPartition (flatTreePoints ε δ R) (flatTreeColor R) : ℝ) ≤ 6 * (ℓ : ℝ) := by
        exact_mod_cast hopt_le
      calc (2 : ℝ) ^ ℓ / (12 * (ℓ : ℝ))
          = ((2 : ℝ) ^ ℓ / 2) / (6 * (ℓ : ℝ)) := by ring
        _ ≤ (L.length : ℝ) / (6 * (ℓ : ℝ)) := div_le_div_of_nonneg_right hL_real (by positivity)
        _ ≤ (L.length : ℝ) / (optPartition (flatTreePoints ε δ R) (flatTreeColor R) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hopt_pos hopt_r
    have hlog_lb : (ℓ : ℝ) / 2 ≤ Real.log ((flatTreePoints ε δ R).card : ℝ) := by
      have hhalf_lt_log2 : (1 / 2 : ℝ) < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      have h2ℓ_le_n : (2 : ℝ) ^ ℓ ≤ ((flatTreePoints ε δ R).card : ℝ) := by
        have : 2 ^ ℓ ≤ ℓ * 2 ^ (ℓ + 6) := by
          have h1 : 2 ^ ℓ ≤ 2 ^ (ℓ + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
        exact_mod_cast this.trans hcard_b.1
      calc (ℓ : ℝ) / 2 = (ℓ : ℝ) * (1 / 2) := by ring
        _ ≤ (ℓ : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_left hhalf_lt_log2.le hℓ_pos.le
        _ = Real.log ((2 : ℝ) ^ ℓ) := (Real.log_pow 2 ℓ).symm
        _ ≤ Real.log ((flatTreePoints ε δ R).card : ℝ) :=
            Real.log_le_log h2ℓ_pos h2ℓ_le_n
    have hlog_pos : 0 < Real.log ((flatTreePoints ε δ R).card : ℝ) := by linarith
    have hlog_sq : ((ℓ : ℝ) / 2) ^ 2 ≤ (Real.log ((flatTreePoints ε δ R).card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlog_lb 2
    have hn_ub : ((flatTreePoints ε δ R).card : ℝ) ≤ 92 * (ℓ : ℝ) * (2 : ℝ) ^ ℓ := by
      exact_mod_cast hcard_b.2
    have hquot_ub : ((flatTreePoints ε δ R).card : ℝ) /
        (Real.log ((flatTreePoints ε δ R).card : ℝ)) ^ 2 ≤
        368 * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by
      calc ((flatTreePoints ε δ R).card : ℝ) / (Real.log ((flatTreePoints ε δ R).card : ℝ)) ^ 2
          ≤ (92 * (ℓ : ℝ) * (2 : ℝ) ^ ℓ) / ((ℓ : ℝ) / 2) ^ 2 :=
            div_le_div₀ (by positivity) hn_ub (by positivity) hlog_sq
        _ = 368 * (2 : ℝ) ^ ℓ / (ℓ : ℝ) := by field_simp [hℓ_pos.ne']; ring
    have hmul : (1 / 4416 : ℝ) * (((flatTreePoints ε δ R).card : ℝ) /
        (Real.log ((flatTreePoints ε δ R).card : ℝ)) ^ 2) ≤ (2 : ℝ) ^ ℓ / (12 * (ℓ : ℝ)) := by
      calc (1 / 4416 : ℝ) * (((flatTreePoints ε δ R).card : ℝ) /
              (Real.log ((flatTreePoints ε δ R).card : ℝ)) ^ 2)
          ≤ (1 / 4416 : ℝ) * (368 * (2 : ℝ) ^ ℓ / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hquot_ub (by norm_num)
        _ = (2 : ℝ) ^ ℓ / (12 * (ℓ : ℝ)) := by ring
    exact hmul.trans hratio_lb

/-! ### Witnesses for Section 2 Clerical Source Typos (`main.tex:197, 203`) -/

/-- Witness for the `r_j` vs. `r_i` clerical typo on `main.tex:197`: for `ℓ = 2`, assigning
`2^(j + 6)` points instead of `2^(i + 6)` gives `V_{0, 1}` size `256 > 128 = |V_{1, 0}|`,
contradicting `main.tex:250` where the root `V_{ℓ - 1, 0}` must be strictly larger than lower
vertical islands. -/
theorem section2_rj_typo_witness : 2 * redCount 0 < 2 * redCount 1 := by
  simp only [redCount_eq]; norm_num

/-- Witness for the `y`-axis vs. `x`-axis reflection typo on `main.tex:203`: reflecting the top
square center `(1, 1/2)` over the `y`-axis yields `(-1, 1/2)` with a distinct `x`-coordinate,
whereas reflecting over the `x`-axis yields `(1, -1/2)` vertically aligned with `(1, 1/2)` as
required by `main.tex:214-217, 303-304`. -/
theorem section2_yaxis_typo_witness :
    pt (-1) (1 / 2) 0 ≠ pt 1 (1 / 2) 0 ∧ pt 1 (-(1 / 2)) 0 = pt 1 (1 / 2) 0 := by
  simp; norm_num

end Papers.arxiv_2402_13340
