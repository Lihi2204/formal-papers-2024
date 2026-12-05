module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.EuclideanEmbedding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# APX Membership of Euclidean Linear Max-Min Diversification (Theorem 4.5)

This module proves the **APX membership** half of **Theorem 4.5**
(`thm:hardness_euclidean_metrics`) of Fahrbach et al. (`arXiv:2405.18754`): Max-Min
Diversification with Monotone Linear Utility in Euclidean spaces `ℝ^d` admits a polynomial-time
`1/2`-approximation algorithm (`approxEuclideanLinearMDMS`), comparing the `k` heaviest points
against a diametrical pair via exact integer squared distances.

## Main definitions

* `Papers.arxiv_2405_18754.topKIndices`, `Papers.arxiv_2405_18754.diamPair`,
  `Papers.arxiv_2405_18754.approxEuclideanLinearMDMS`.

## Main results

* `Papers.arxiv_2405_18754.euclideanLinearMDMS_in_APX`: polynomial-time `1/2`-approximation for
  Euclidean linear MDMS.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### APX membership: polynomial-time `1/2`-approximation in Euclidean space -/

/-- One greedy weight-selection step: prepend an unchosen index of maximum weight. -/
def pickMaxWeightStep (weights : List ℕ) (acc : List ℕ) : List ℕ :=
  let rem := (List.range weights.length).filter fun i ↦ !(acc.any fun x ↦ x == i)
  if rem.isEmpty then acc
  else
    let best := rem.foldl
      (fun b i ↦ if decide (weights.getD b 0 < weights.getD i 0) then i else b) (rem.headD 0)
    best :: acc

/-- Select `min inst.k inst.size` heaviest distinct point indices of `inst`. -/
def topKIndices (inst : EuclideanLinearMDMSInstance) : List ℕ :=
  (List.range (min inst.k inst.size)).foldl (fun acc _ ↦ pickMaxWeightStep inst.weights acc) []

/-- Update step for locating a diametrical pair maximizing `ptSqDistNat`. -/
def diamPairStep (inst : EuclideanLinearMDMSInstance) (best p : ℕ × ℕ) : ℕ × ℕ :=
  if decide (inst.ptSqDistNat best.1 best.2 < inst.ptSqDistNat p.1 p.2) then p else best

/-- Compute a pair `(u*, v*)` attaining `inst.diamSqNat`. -/
def diamPair (inst : EuclideanLinearMDMSInstance) : ℕ × ℕ :=
  ((List.range inst.size).flatMap fun i ↦
    (List.range inst.size).map fun j ↦ (i, j)).foldl (diamPairStep inst) (0, 0)

/-- Polynomial-time `1/2`-approximation algorithm for Euclidean linear MDMS comparing the
`k` heaviest points against a diametrical pair using exact integer squared distances. -/
def approxEuclideanLinearMDMS (inst : EuclideanLinearMDMSInstance) : List ℕ :=
  let topK := topKIndices inst
  if decide (inst.k < 2) || decide (inst.size < 2) then topK
  else
    let w := inst.weightSumNat topK
    let d := inst.diamSqNat
    if decide (w * w < inst.lam * inst.lam * d) then
      let p := diamPair inst
      [p.1, p.2]
    else topK

private theorem foldl_argmax_prop (weights : List ℕ) (l : List ℕ) (b0 : ℕ) :
    let best := l.foldl (fun b i ↦ if decide (weights.getD b 0 < weights.getD i 0) then i else b) b0
    (best = b0 ∨ best ∈ l) ∧
    weights.getD b0 0 ≤ weights.getD best 0 ∧
    ∀ i ∈ l, weights.getD i 0 ≤ weights.getD best 0 := by
  induction l generalizing b0 with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    let b1 := if decide (weights.getD b0 0 < weights.getD x 0) then x else b0
    have hb1_mem : b1 = b0 ∨ b1 = x := by
      dsimp [b1]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hb0_le : weights.getD b0 0 ≤ weights.getD b1 0 := by
      dsimp [b1]; split_ifs with h
      · exact (of_decide_eq_true h).le
      · exact le_rfl
    have hx_le : weights.getD x 0 ≤ weights.getD b1 0 := by
      dsimp [b1]; split_ifs with h
      · exact le_rfl
      · exact Nat.le_of_not_lt (decide_eq_false_iff_not.1 (Bool.eq_false_iff.2 h))
    obtain ⟨hmem, hge1, hall⟩ := ih b1
    refine ⟨?_, hb0_le.trans hge1, fun i hi ↦ ?_⟩
    · rcases hmem with heq | hxs
      · rcases hb1_mem with hb | hb
        · exact Or.inl (heq.trans hb)
        · exact Or.inr (by rw [heq, hb]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem x hxs)
    · rcases List.mem_cons.1 hi with rfl | hxs
      · exact hx_le.trans hge1
      · exact hall i hxs

private theorem topK_foldl_inv (weights : List ℕ) (t : ℕ) (ht : t ≤ weights.length) :
    let acc := (List.range t).foldl (fun a _ ↦ pickMaxWeightStep weights a) []
    acc.length = t ∧ acc.Nodup ∧ (∀ i ∈ acc, i < weights.length) ∧
    (∀ i < weights.length, i ∉ acc → ∀ j ∈ acc, weights.getD i 0 ≤ weights.getD j 0) := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ weights.length := by omega
    obtain ⟨hlen, hnodup, hlt, hdom⟩ := ih hm
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range m).foldl (fun a _ ↦ pickMaxWeightStep weights a) []
    unfold pickMaxWeightStep
    set rem := (List.range weights.length).filter fun i ↦ !(acc.any fun x ↦ x == i)
    have hrem_mem : ∀ i, i ∈ rem ↔ i < weights.length ∧ i ∉ acc := by
      intro i
      simp only [rem, List.mem_filter, List.mem_range, Bool.not_eq_true', List.any_eq_false,
        beq_iff_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun hi ↦ h2 i hi rfl⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun x hx heq ↦ h2 (heq ▸ hx)⟩⟩
    have hrem_ne : rem ≠ [] := by
      intro hemp
      have hsub : (Finset.univ : Finset (Fin weights.length)) ⊆
          (acc.filterMap fun i ↦
            if h : i < weights.length then some ⟨i, h⟩ else none).toFinset := by
        intro v _
        have hv_not : v.1 ∉ rem := by simp [hemp]
        have hv_acc : v.1 ∈ acc := by
          by_contra hnot
          exact hv_not ((hrem_mem v.1).2 ⟨v.2, hnot⟩)
        simp only [List.mem_toFinset, List.mem_filterMap]
        exact ⟨v.1, hv_acc, by simp [v.2]⟩
      have hcard := Finset.card_le_card hsub
      have hle_len : (acc.filterMap fun i : ℕ ↦
          if h : i < weights.length then some (⟨i, h⟩ : Fin weights.length)
          else none).toFinset.card ≤ acc.length :=
        (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    cases hrem_eq : rem with
    | nil => exact absurd hrem_eq hrem_ne
    | cons r0 rs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons]
      have harg := foldl_argmax_prop weights (r0 :: rs) r0
      set best := (r0 :: rs).foldl
        (fun b i ↦ if decide (weights.getD b 0 < weights.getD i 0) then i else b) r0
      have hbest_in_rem : best ∈ rem := by
        rw [hrem_eq]
        rcases harg.1 with heq | hmem
        · rw [heq]; exact List.mem_cons_self
        · exact hmem
      have hbest_prop := (hrem_mem best).1 hbest_in_rem
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hbest_prop.2, hnodup⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.1 hi with rfl | hi'
        · exact hbest_prop.1
        · exact hlt i hi'
      · intro i hi hnot j hj
        have hi_not_acc : i ∉ acc := fun h ↦ hnot (List.mem_cons_of_mem best h)
        rcases List.mem_cons.1 hj with rfl | hj'
        · have hi_rem : i ∈ r0 :: rs := hrem_eq ▸ (hrem_mem i).2 ⟨hi, hi_not_acc⟩
          exact harg.2.2 i hi_rem
        · exact hdom i hi hi_not_acc j hj'

private theorem topKIndices_utility_ge (inst : EuclideanLinearMDMSInstance) (h : inst.IsValid)
    {S : Finset (Fin inst.size)} (hcard : S.card ≤ inst.k) :
    inst.utility (S.image inst.pointReal) ≤ (inst.weightSumNat (topKIndices inst) : ℝ) := by
  rw [EuclideanLinearMDMSInstance.utility_image_eq h,
    EuclideanLinearMDMSInstance.cast_weightSumNat_eq_utility inst h,
    EuclideanLinearMDMSInstance.utility_image_eq h]
  have hinv := topK_foldl_inv inst.weights (min inst.k inst.size) (Nat.min_le_right _ _)
  let T : Finset (Fin inst.size) := inst.toFinset (topKIndices inst)
  have hT_eq : ∀ i : Fin inst.size, i ∈ T ↔ i.1 ∈ topKIndices inst := fun i ↦
    inst.mem_toFinset_iff (topKIndices inst) i
  have hTcard : T.card = min inst.k inst.size := by
    rw [← hinv.1, ← List.toFinset_card_of_nodup hinv.2.1]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ List.mem_toFinset.2 ((hT_eq i).1 hi))
      (fun _ _ _ _ heq ↦ Fin.ext heq)
      fun n hn ↦ ?_
    have hn_mem : n ∈ topKIndices inst := List.mem_toFinset.1 hn
    exact ⟨⟨n, hinv.2.2.1 n hn_mem⟩, (hT_eq _).2 hn_mem, rfl⟩
  have hSleT : S.card ≤ T.card := by
    rw [hTcard]
    exact le_min hcard (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
  have hdiff_le : (S \ T).card ≤ (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hsum_nat : ∑ i ∈ S, inst.weights.getD i.1 0 ≤ ∑ i ∈ T, inst.weights.getD i.1 0 := by
    have hST : ∑ i ∈ S \ T, inst.weights.getD i.1 0 + ∑ i ∈ S ∩ T, inst.weights.getD i.1 0 =
        ∑ i ∈ S, inst.weights.getD i.1 0 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    have hTS : ∑ i ∈ T \ S, inst.weights.getD i.1 0 + ∑ i ∈ T ∩ S, inst.weights.getD i.1 0 =
        ∑ i ∈ T, inst.weights.getD i.1 0 := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T S), Finset.sdiff_union_inter]
    rw [← hST, ← hTS, Finset.inter_comm T S]
    refine Nat.add_le_add_right ?_ _
    by_cases hne : (S \ T).Nonempty
    · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_mem_eq_sup (S \ T) hne
        (fun i : Fin inst.size ↦ inst.weights.getD i.1 0)
      have hi0_not : i0.1 ∉ topKIndices inst := fun hm ↦
        (Finset.mem_sdiff.1 hi0).2 ((hT_eq i0).2 hm)
      calc ∑ i ∈ S \ T, inst.weights.getD i.1 0
          ≤ ∑ _i ∈ S \ T, inst.weights.getD i0.1 0 :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [← hmax]
              exact Finset.le_sup (f := fun j : Fin inst.size ↦ inst.weights.getD j.1 0) hi
        _ = (S \ T).card * inst.weights.getD i0.1 0 := by simp
        _ ≤ (T \ S).card * inst.weights.getD i0.1 0 := Nat.mul_le_mul_right _ hdiff_le
        _ = ∑ _j ∈ T \ S, inst.weights.getD i0.1 0 := by simp
        _ ≤ ∑ j ∈ T \ S, inst.weights.getD j.1 0 :=
            Finset.sum_le_sum fun j hj ↦
              hinv.2.2.2 i0.1 i0.2 hi0_not j.1 ((hT_eq j).1 (Finset.mem_sdiff.1 hj).1)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  exact_mod_cast hsum_nat

private theorem diamPair_foldl_prop (inst : EuclideanLinearMDMSInstance) (l : List (ℕ × ℕ))
    (b0 : ℕ × ℕ) :
    let best := l.foldl (diamPairStep inst) b0
    (best = b0 ∨ best ∈ l) ∧
    inst.ptSqDistNat b0.1 b0.2 ≤ inst.ptSqDistNat best.1 best.2 ∧
    ∀ p ∈ l, inst.ptSqDistNat p.1 p.2 ≤ inst.ptSqDistNat best.1 best.2 := by
  induction l generalizing b0 with
  | nil => exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hb1_mem : diamPairStep inst b0 x = b0 ∨ diamPairStep inst b0 x = x := by
      unfold diamPairStep; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hb0_le : inst.ptSqDistNat b0.1 b0.2 ≤
        inst.ptSqDistNat (diamPairStep inst b0 x).1 (diamPairStep inst b0 x).2 := by
      unfold diamPairStep; split_ifs with h
      · exact (of_decide_eq_true h).le
      · exact le_rfl
    have hx_le : inst.ptSqDistNat x.1 x.2 ≤
        inst.ptSqDistNat (diamPairStep inst b0 x).1 (diamPairStep inst b0 x).2 := by
      unfold diamPairStep; split_ifs with h
      · exact le_rfl
      · exact Nat.le_of_not_lt (decide_eq_false_iff_not.1 (Bool.eq_false_iff.2 h))
    obtain ⟨hmem, hge1, hall⟩ := ih (diamPairStep inst b0 x)
    refine ⟨?_, hb0_le.trans hge1, fun p hp ↦ ?_⟩
    · rcases hmem with heq | hxs
      · rcases hb1_mem with hb | hb
        · exact Or.inl (heq.trans hb)
        · exact Or.inr (by rw [heq, hb]; exact List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem x hxs)
    · rcases List.mem_cons.1 hp with rfl | hxs
      · exact hx_le.trans hge1
      · exact hall p hxs

private theorem diamPair_spec (inst : EuclideanLinearMDMSInstance) (h : inst.IsValid)
    (hsz : 2 ≤ inst.size) :
    (diamPair inst).1 < inst.size ∧ (diamPair inst).2 < inst.size ∧
    (diamPair inst).1 ≠ (diamPair inst).2 ∧
    inst.ptSqDistNat (diamPair inst).1 (diamPair inst).2 = inst.diamSqNat := by
  have hprop := diamPair_foldl_prop inst
    ((List.range inst.size).flatMap fun i ↦ (List.range inst.size).map fun j ↦ (i, j)) (0, 0)
  have hbd : (diamPair inst).1 < inst.size ∧ (diamPair inst).2 < inst.size := by
    rcases hprop.1 with h0 | hmem
    · change diamPair inst = (0, 0) at h0
      rw [h0]; exact ⟨by omega, by omega⟩
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      obtain ⟨i, hi, j, hj, heq⟩ := hmem
      change (i, j) = diamPair inst at heq
      rw [← heq]; exact ⟨hi, hj⟩
  have hdist_eq : inst.ptSqDistNat (diamPair inst).1 (diamPair inst).2 = inst.diamSqNat := by
    refine le_antisymm (inst.ptSqDistNat_le_diamSqNat hbd.1 hbd.2) ?_
    refine inst.diamSqNat_le_of_forall fun i hi j hj ↦ ?_
    exact hprop.2.2 (i, j) (by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨i, hi, j, hj, rfl⟩)
  have hne : (diamPair inst).1 ≠ (diamPair inst).2 := by
    intro heq
    have h0 : inst.ptSqDistNat (diamPair inst).1 (diamPair inst).2 = 0 := by
      have hR : (inst.ptSqDistNat (diamPair inst).1 (diamPair inst).2 : ℝ) = 0 := by
        have := EuclideanLinearMDMSInstance.cast_ptSqDistNat_eq_dist_sq inst
          ⟨(diamPair inst).1, hbd.1⟩ ⟨(diamPair inst).2, hbd.2⟩
        rw [this, show (⟨(diamPair inst).1, hbd.1⟩ : Fin inst.size) = ⟨(diamPair inst).2, hbd.2⟩
          from Fin.ext heq]
        simp
      exact_mod_cast hR
    have hpos : 0 < inst.ptSqDistNat 0 1 := by
      have hR := EuclideanLinearMDMSInstance.cast_ptSqDistNat_eq_dist_sq inst
        ⟨0, by omega⟩ ⟨1, by omega⟩
      have hne01 : inst.pointReal ⟨0, by omega⟩ ≠ inst.pointReal ⟨1, by omega⟩ :=
        fun hEq ↦ by
          have := EuclideanLinearMDMSInstance.pointReal_injective h hEq
          simp at this
      have hposR :
          (0 : ℝ) < dist (inst.pointReal ⟨0, by omega⟩) (inst.pointReal ⟨1, by omega⟩) ^ 2 :=
        sq_pos_of_pos (dist_pos.2 hne01)
      rw [← hR] at hposR
      exact_mod_cast hposR
    have hge := hprop.2.2 (0, 1) (by
      simp only [List.mem_flatMap, List.mem_map, List.mem_range]
      exact ⟨0, by omega, 1, by omega, rfl⟩)
    change inst.ptSqDistNat 0 1 ≤ inst.ptSqDistNat (diamPair inst).1 (diamPair inst).2 at hge
    omega
  exact ⟨hbd.1, hbd.2, hne, hdist_eq⟩

private theorem computableInPolyTime_topKIndices :
    ComputableInPolyTime topKIndices encEuclideanLinearMDMSInstance (encList encUnary) := by
  unfold topKIndices
  simp_rw [EuclideanLinearMDMSInstance.size_eq_weights_length]
  have hinst : ComputableInPolyTime (fun x : EuclideanLinearMDMSInstance ↦ x)
      encEuclideanLinearMDMSInstance encEuclideanLinearMDMSInstance := .id'
  have hW := encEuclideanLinearMDMSInstance_weights_polyTime hinst
  have hK := encEuclideanLinearMDMSInstance_k_polyTime hinst
  have hSz := hW.trans (ComputableInPolyTime.length_list _)
  have hmin : ComputableInPolyTime (fun inst : EuclideanLinearMDMSInstance ↦
      min inst.k inst.weights.length) encEuclideanLinearMDMSInstance encUnary := by
    have heq : (fun inst : EuclideanLinearMDMSInstance ↦ min inst.k inst.weights.length) =
        fun inst ↦
          if decide (inst.k < inst.weights.length) then inst.k else inst.weights.length := by
      funext inst; by_cases h : inst.k < inst.weights.length
      · simp [h, min_eq_left h.le]
      · simp [h, min_eq_right (Nat.le_of_not_lt h)]
    rw [heq]
    exact (ComputableInPolyTime.unary_lt' hK hSz).ite' hK hSz
  let encW := encList encNat
  let encP := encPair encW (encList encUnary)
  have hstep0 : ComputableInPolyTime
      (fun p : List ℕ × List ℕ ↦ pickMaxWeightStep p.1 p.2)
      encP (encList encUnary) := by
    unfold pickMaxWeightStep
    have hw := ComputableInPolyTime.fst encW (encList encUnary)
    have hacc := ComputableInPolyTime.snd encW (encList encUnary)
    have hrem : ComputableInPolyTime
        (fun p : List ℕ × List ℕ ↦
          (List.range p.1.length).filter fun i ↦ !(p.2.any fun x ↦ x == i))
        encP (encList encUnary) := by
      refine ComputableInPolyTime.filterWithInput
        ((hw.trans (ComputableInPolyTime.length_list _)).trans ComputableInPolyTime.range) ?_
      have hp1 := ComputableInPolyTime.fst encP encUnary
      have hi1 := ComputableInPolyTime.snd encP encUnary
      have hany : ComputableInPolyTime
          (fun q : (List ℕ × List ℕ) × ℕ ↦ q.1.2.any fun x ↦ x == q.2)
          (encPair encP encUnary) encBool := by
        refine ComputableInPolyTime.anyWithInput (hp1.trans hacc) ?_
        have hq := ComputableInPolyTime.fst (encPair encP encUnary) encUnary
        have hx := ComputableInPolyTime.snd (encPair encP encUnary) encUnary
        exact ComputableInPolyTime.unary_beq hx (hq.trans hi1)
      exact hany.trans (ComputableInPolyTime.of_finite Bool.not)
    have hbest : ComputableInPolyTime
        (fun p : List ℕ × List ℕ ↦
          ((List.range p.1.length).filter fun i ↦ !(p.2.any fun x ↦ x == i)).foldl
            (fun b i ↦ if decide (p.1.getD b 0 < p.1.getD i 0) then i else b)
            (((List.range p.1.length).filter fun i ↦ !(p.2.any fun x ↦ x == i)).headD 0))
        encP encUnary := by
      have hargstep : ComputableInPolyTime
          (fun q : (List ℕ × ℕ) × ℕ ↦
            if decide (q.1.1.getD q.1.2 0 < q.1.1.getD q.2 0) then q.2 else q.1.2)
          (encPair (encPair encW encUnary) encUnary) encUnary := by
        have hq1 := ComputableInPolyTime.fst (encPair encW encUnary) encUnary
        have hw' := hq1.trans (ComputableInPolyTime.fst encW encUnary)
        have hb' := hq1.trans (ComputableInPolyTime.snd encW encUnary)
        have hi' := ComputableInPolyTime.snd (encPair encW encUnary) encUnary
        have hwb := ComputableInPolyTime.listGetDWithInput hw' hb' 0
        have hwi := ComputableInPolyTime.listGetDWithInput hw' hi' 0
        exact (ComputableInPolyTime.binary_lt' hwb hwi).ite' hi' hb'
      have hB : PolyBounded (fun p : List ℕ × List ℕ ↦ (encP p).length)
          (fun p : List ℕ × List ℕ ↦ p.1.length) :=
        (hw.trans (ComputableInPolyTime.length_list _)).polyBounded
      refine ComputableInPolyTime.foldlWith (encP := encW) (encA := encUnary)
        (encB := encUnary) (encL := encList encUnary)
        (step := fun w b i ↦ if decide (w.getD b 0 < w.getD i 0) then i else b)
        hw hrem (hrem.trans (ComputableInPolyTime.headD 0)) hargstep hB ?_
      intro p i _
      simp only [encUnary_apply, List.length_replicate]
      set rem := (List.range p.1.length).filter fun j ↦ !(p.2.any fun x ↦ x == j)
      have hprop := foldl_argmax_prop p.1 (rem.take i) (rem.headD 0)
      rcases hprop.1 with h0 | hmem
      · rw [h0]
        cases hrem_eq : rem with
        | nil => simp
        | cons r0 rs =>
          simp only [List.headD_cons]
          have hr0 : r0 ∈ rem := hrem_eq ▸ List.mem_cons_self
          exact (List.mem_range.1 (List.mem_filter.1 hr0).1).le
      · exact (List.mem_range.1 (List.mem_filter.1 (List.mem_of_mem_take hmem)).1).le
    exact (hrem.trans (ComputableInPolyTime.listIsEmpty' encUnary)).ite' hacc (hbest.cons' hacc)
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × List ℕ) × ℕ ↦ pickMaxWeightStep p.1.1 p.1.2)
      (encPair encP encUnary) (encList encUnary) :=
    (ComputableInPolyTime.fst encP encUnary).trans hstep0
  have hB : PolyBounded (fun inst : EuclideanLinearMDMSInstance ↦
      (encEuclideanLinearMDMSInstance inst).length)
      (fun inst : EuclideanLinearMDMSInstance ↦
        inst.weights.length * (2 * inst.weights.length + 1)) := by
    have hSzB : PolyBounded (fun inst : EuclideanLinearMDMSInstance ↦
        (encEuclideanLinearMDMSInstance inst).length)
        (fun inst : EuclideanLinearMDMSInstance ↦ inst.weights.length) := hSz.polyBounded
    exact hSzB.mul (((PolyBounded.const 2).mul hSzB).add (.const 1))
  refine ComputableInPolyTime.foldlWith (encP := encW) (encA := encUnary)
    (encB := encList encUnary) (encL := encList encUnary)
    (step := fun w acc _ ↦ pickMaxWeightStep w acc)
    hW (hmin.trans ComputableInPolyTime.range) (.const []) hstep hB ?_
  intro inst i hi
  rw [List.length_range] at hi
  have htake : (List.range (min inst.k inst.weights.length)).take i = List.range i := by
    refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ by simp
  rw [htake]
  have hinv := topK_foldl_inv inst.weights i (hi.trans (Nat.min_le_right _ _))
  have hle := length_encList_le encUnary
    ((List.range i).foldl (fun a _ ↦ pickMaxWeightStep inst.weights a) [])
    (b := inst.weights.length) (fun u hu ↦ by
      simp only [encUnary_apply, List.length_replicate]
      exact (hinv.2.2.1 u hu).le)
  exact hle.trans (Nat.mul_le_mul_right _ (by rw [hinv.1]; exact hi.trans (Nat.min_le_right _ _)))

private theorem computableInPolyTime_diamPair :
    ComputableInPolyTime diamPair encEuclideanLinearMDMSInstance (encPair encUnary encUnary) := by
  unfold diamPair
  simp_rw [EuclideanLinearMDMSInstance.size_eq_weights_length]
  have hinst : ComputableInPolyTime (fun x : EuclideanLinearMDMSInstance ↦ x)
      encEuclideanLinearMDMSInstance encEuclideanLinearMDMSInstance := .id'
  have hSz := (encEuclideanLinearMDMSInstance_weights_polyTime hinst).trans
    (ComputableInPolyTime.length_list _)
  have hpairs : ComputableInPolyTime
      (fun inst : EuclideanLinearMDMSInstance ↦
        (List.range inst.weights.length).flatMap fun i ↦
          (List.range inst.weights.length).map fun j ↦ (i, j))
      encEuclideanLinearMDMSInstance (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.flatMapWithInput (hSz.trans ComputableInPolyTime.range) ?_
    have h1 := ComputableInPolyTime.fst encEuclideanLinearMDMSInstance encUnary
    have hi := ComputableInPolyTime.snd encEuclideanLinearMDMSInstance encUnary
    refine ComputableInPolyTime.mapWithInput ((h1.trans hSz).trans ComputableInPolyTime.range) ?_
    have h2 := ComputableInPolyTime.fst (encPair encEuclideanLinearMDMSInstance encUnary) encUnary
    have hj := ComputableInPolyTime.snd (encPair encEuclideanLinearMDMSInstance encUnary) encUnary
    exact (h2.trans hi).prod hj
  let encU2 := encPair encUnary encUnary
  have hstep : ComputableInPolyTime
      (fun q : (EuclideanLinearMDMSInstance × (ℕ × ℕ)) × (ℕ × ℕ) ↦
        diamPairStep q.1.1 q.1.2 q.2)
      (encPair (encPair encEuclideanLinearMDMSInstance encU2) encU2) encU2 := by
    unfold diamPairStep
    have hq1 := ComputableInPolyTime.fst (encPair encEuclideanLinearMDMSInstance encU2) encU2
    have hI := hq1.trans (ComputableInPolyTime.fst encEuclideanLinearMDMSInstance encU2)
    have hbest := hq1.trans (ComputableInPolyTime.snd encEuclideanLinearMDMSInstance encU2)
    have hp := ComputableInPolyTime.snd (encPair encEuclideanLinearMDMSInstance encU2) encU2
    have hd1 := ((hI.prod hbest.fst').prod hbest.snd').trans
      EuclideanLinearMDMSInstance.computableInPolyTime_ptSqDistNat
    have hd2 := ((hI.prod hp.fst').prod hp.snd').trans
      EuclideanLinearMDMSInstance.computableInPolyTime_ptSqDistNat
    exact (ComputableInPolyTime.binary_lt' hd1 hd2).ite' hp hbest
  have hB : PolyBounded (fun inst : EuclideanLinearMDMSInstance ↦
      (encEuclideanLinearMDMSInstance inst).length)
      (fun inst : EuclideanLinearMDMSInstance ↦
        2 * inst.weights.length + inst.weights.length + 1) := by
    have hSzB : PolyBounded (fun inst : EuclideanLinearMDMSInstance ↦
        (encEuclideanLinearMDMSInstance inst).length)
        (fun inst : EuclideanLinearMDMSInstance ↦ inst.weights.length) := hSz.polyBounded
    exact (((PolyBounded.const 2).mul hSzB).add hSzB).add (.const 1)
  refine ComputableInPolyTime.foldlWith (encP := encEuclideanLinearMDMSInstance)
    (encA := encU2) (encB := encU2) (encL := encList encU2)
    hinst hpairs (.const (0, 0)) hstep hB ?_
  intro inst i _
  have hprop := diamPair_foldl_prop inst
    (((List.range inst.weights.length).flatMap fun a ↦
      (List.range inst.weights.length).map fun b ↦ (a, b)).take i) (0, 0)
  simp only [encU2, length_encPair, encUnary_apply, List.length_replicate]
  rcases hprop.1 with h0 | hmem
  · rw [h0]; omega
  · have hmem' := List.mem_of_mem_take hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem'
    obtain ⟨a, ha, b, hb, heq⟩ := hmem'
    rw [← heq]; omega

/-- **Theorem 4.5 (`thm:hardness_euclidean_metrics`, APX-membership)**: Euclidean linear MDMS
belongs to APX, admitting a polynomial-time `1/2`-approximation (`approxEuclideanLinearMDMS`). -/
theorem euclideanLinearMDMS_in_APX :
    ComputableInPolyTime approxEuclideanLinearMDMS encEuclideanLinearMDMSInstance
      (encList encUnary) ∧
    (∀ inst : EuclideanLinearMDMSInstance,
      (inst.toFinset (approxEuclideanLinearMDMS inst)).card ≤ inst.k) ∧
    (∀ inst : EuclideanLinearMDMSInstance, (h : inst.IsValid) →
      (1 / 2 : ℝ) * inst.opt ≤ inst.obj (inst.toFinset (approxEuclideanLinearMDMS inst))) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold approxEuclideanLinearMDMS
    simp_rw [EuclideanLinearMDMSInstance.size_eq_weights_length]
    have hinst : ComputableInPolyTime (fun x : EuclideanLinearMDMSInstance ↦ x)
        encEuclideanLinearMDMSInstance encEuclideanLinearMDMSInstance := .id'
    have htop := computableInPolyTime_topKIndices
    have hK := encEuclideanLinearMDMSInstance_k_polyTime hinst
    have hSz := (encEuclideanLinearMDMSInstance_weights_polyTime hinst).trans
      (ComputableInPolyTime.length_list _)
    have hcond1 := ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_lt' hK (.const 2))
      (ComputableInPolyTime.unary_lt' hSz (.const 2))
    have hw := (hinst.prod htop).trans EuclideanLinearMDMSInstance.computableInPolyTime_weightSumNat
    have hd := EuclideanLinearMDMSInstance.computableInPolyTime_diamSqNat
    have hlam := encEuclideanLinearMDMSInstance_lam_polyTime hinst
    have hcond2 := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' hw hw)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_mul' hlam hlam) hd)
    have hpair := computableInPolyTime_diamPair
    have hpairList : ComputableInPolyTime
        (fun inst : EuclideanLinearMDMSInstance ↦ [(diamPair inst).1, (diamPair inst).2])
        encEuclideanLinearMDMSInstance (encList encUnary) :=
      hpair.fst'.cons' (hpair.snd'.cons' (.const []))
    exact hcond1.ite' htop (hcond2.ite' hpairList htop)
  · intro inst
    have htop_card : (inst.toFinset (topKIndices inst)).card ≤ inst.k := by
      have hinv := topK_foldl_inv inst.weights (min inst.k inst.size) (Nat.min_le_right _ _)
      have hle : (inst.toFinset (topKIndices inst)).card ≤ (topKIndices inst).length := by
        calc (inst.toFinset (topKIndices inst)).card
            ≤ (topKIndices inst).toFinset.card := by
              refine Finset.card_le_card_of_injOn Fin.val
                (fun i hi ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ ≤ (topKIndices inst).length := List.toFinset_card_le _
      exact hle.trans (by unfold topKIndices; rw [hinv.1]; exact Nat.min_le_left _ _)
    dsimp only [approxEuclideanLinearMDMS]
    split_ifs with h1 h2
    · exact htop_card
    · have hk2 : 2 ≤ inst.k := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
        exact h1.1
      have hle2 : (inst.toFinset [(diamPair inst).1, (diamPair inst).2]).card ≤ 2 := by
        calc (inst.toFinset [(diamPair inst).1, (diamPair inst).2]).card
            ≤ ([(diamPair inst).1, (diamPair inst).2] : List ℕ).toFinset.card := by
              refine Finset.card_le_card_of_injOn Fin.val
                (fun i hi ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
          _ ≤ 2 := List.toFinset_card_le _
      exact hle2.trans hk2
    · exact htop_card
  · intro inst h
    obtain ⟨S, hScard, hSopt⟩ := inst.exists_opt_subset h
    rw [← hSopt]
    have hutil_le : inst.utility (S.image inst.pointReal) ≤
        (inst.weightSumNat (topKIndices inst) : ℝ) := topKIndices_utility_ge inst h hScard
    have hdiv_le : diversity inst.groundSet (S.image inst.pointReal) ≤
        Real.sqrt (inst.diamSqNat : ℝ) := by
      rw [inst.sqrt_diamSqNat_eq_diameter]
      exact diversity_le_diameter (Finset.image_subset_image (Finset.subset_univ S))
    have hopt_le : inst.obj S ≤
        (inst.weightSumNat (topKIndices inst) : ℝ) +
          (inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ) := by
      rw [inst.obj_eq_add]
      have hlam_nn : (0 : ℝ) ≤ (inst.lam : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp only [approxEuclideanLinearMDMS]
    split_ifs with h1 h2
    · have htop_lt2 : (inst.toFinset (topKIndices inst)).card < 2 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        have hinv := topK_foldl_inv inst.weights (min inst.k inst.size) (Nat.min_le_right _ _)
        have hle : (inst.toFinset (topKIndices inst)).card ≤ min inst.k inst.size := by
          calc (inst.toFinset (topKIndices inst)).card
              ≤ (topKIndices inst).toFinset.card := by
                refine Finset.card_le_card_of_injOn Fin.val
                  (fun i hi ↦ List.mem_toFinset.2 (Finset.mem_filter.1 hi).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
            _ ≤ (topKIndices inst).length := List.toFinset_card_le _
            _ = min inst.k inst.size := hinv.1
        rcases h1 with hk | hs <;> omega
      rw [inst.obj_toFinset_eq h]
      have hdiv_eq : Real.sqrt (inst.divSqNat (topKIndices inst) : ℝ) =
          Real.sqrt (inst.diamSqNat : ℝ) := by
        rw [inst.sqrt_divSqNat_eq_diversity h, inst.sqrt_diamSqNat_eq_diameter,
          diversity_eq_diameter_of_card_le_one]
        rw [Finset.card_image_of_injective _ (inst.pointReal_injective h)]; omega
      rw [hdiv_eq]
      have hnn : (0 : ℝ) ≤ (inst.weightSumNat (topKIndices inst) : ℝ) +
          (inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ) := by positivity
      linarith
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
      simp only [decide_eq_true_eq] at h2
      obtain ⟨hu_lt, hv_lt, huv_ne, hdist_eq⟩ := diamPair_spec inst h h1.2
      rw [inst.obj_toFinset_eq h]
      have hdiv_pair : Real.sqrt (inst.divSqNat [(diamPair inst).1, (diamPair inst).2] : ℝ) =
          Real.sqrt (inst.diamSqNat : ℝ) := by
        rw [inst.sqrt_divSqNat_eq_diversity h, ← hdist_eq,
          inst.sqrt_ptSqDistNat_eq_dist ⟨(diamPair inst).1, hu_lt⟩ ⟨(diamPair inst).2, hv_lt⟩]
        have hpair_set : inst.toFinset [(diamPair inst).1, (diamPair inst).2] =
            {⟨(diamPair inst).1, hu_lt⟩, ⟨(diamPair inst).2, hv_lt⟩} := by
          ext i
          rw [inst.mem_toFinset_iff]
          simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]
        rw [hpair_set, Finset.image_insert, Finset.image_singleton]
        refine le_antisymm ?_ ?_
        · exact diversity_le_dist (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
            (fun hEq ↦ huv_ne (congrArg Fin.val (inst.pointReal_injective h hEq)))
        · refine le_diversity_of_card_ge_two ?_ fun a ha b hb hab ↦ ?_
          · rw [Finset.card_pair
              (fun hEq ↦ huv_ne (congrArg Fin.val (inst.pointReal_injective h hEq)))]
          · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hab
            · exact le_rfl
            · rw [dist_comm]
            · exact absurd rfl hab
      rw [hdiv_pair]
      have hw_le : (inst.weightSumNat (topKIndices inst) : ℝ) ≤
          (inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ) := by
        have hsq : ((inst.weightSumNat (topKIndices inst) : ℝ)) ^ 2 ≤
            ((inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have h2R : ((inst.weightSumNat (topKIndices inst) *
              inst.weightSumNat (topKIndices inst) : ℕ) : ℝ) ≤
              ((inst.lam * inst.lam * inst.diamSqNat : ℕ) : ℝ) := Nat.cast_le.2 h2.le
          push_cast at h2R
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (inst.weightSumNat (topKIndices inst)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) inst.lam) (Real.sqrt_nonneg (inst.diamSqNat : ℝ))]
      have hw0 : (0 : ℝ) ≤ (inst.weightSumNat [(diamPair inst).1, (diamPair inst).2] : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · simp only [decide_eq_true_eq, not_lt] at h2
      rw [inst.obj_toFinset_eq h]
      have hlam_le : (inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ) ≤
          (inst.weightSumNat (topKIndices inst) : ℝ) := by
        have hsq : ((inst.lam : ℝ) * Real.sqrt (inst.diamSqNat : ℝ)) ^ 2 ≤
            ((inst.weightSumNat (topKIndices inst) : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have h2R : ((inst.lam * inst.lam * inst.diamSqNat : ℕ) : ℝ) ≤
              ((inst.weightSumNat (topKIndices inst) *
                inst.weightSumNat (topKIndices inst) : ℕ) : ℝ) := Nat.cast_le.2 h2
          push_cast at h2R
          nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) (inst.weightSumNat (topKIndices inst)),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) inst.lam) (Real.sqrt_nonneg (inst.diamSqNat : ℝ))]
      have hdiv0 : (0 : ℝ) ≤ (inst.lam : ℝ) * Real.sqrt (inst.divSqNat (topKIndices inst) : ℝ) := by
        positivity
      linarith


end Papers.arxiv_2405_18754
