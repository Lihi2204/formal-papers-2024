module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Dallot, Maciej Pacut, Marcin
   Bienkowski, Darya Melnyk, Stefan Schmid, "Learning Minimum Linear Arrangement of Cliques and
   Lines", arXiv:2405.15963, https://arxiv.org/abs/2405.15963. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2405_15963.LineRearrange

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Online Learning of Minimum Linear Arrangement of Lines (Section 4)

This module formalizes the algorithm and distributional invariants of Section 4 of Julien Dallot,
Maciej Pacut, Marcin Bienkowski, Darya Melnyk, and Stefan Schmid, *Learning Minimum Linear
Arrangement of Cliques and Lines* (`arXiv:2405.15963`): Algorithm 2 (`alg:lines`) as a
`BehavioralStrategy (lineProblem n)`, the relative-order invariant, and the orientation invariant
(`lem:proba_direction`). The rearranging cost analysis and competitive ratio are proved in
`Papers.arxiv_2405_15963.RandLinesCost`.

## Main definitions

* `Papers.arxiv_2405_15963.randLineMoveStep`, `Papers.arxiv_2405_15963.randLineRearrStep`,
  `Papers.arxiv_2405_15963.randLinePermStep`: moving and rearranging phases of Algorithm 2.
* `Papers.arxiv_2405_15963.randLineStrategy`: Algorithm 2 (`alg:lines`) as a
  `BehavioralStrategy (lineProblem n)`.
* `Papers.arxiv_2405_15963.randLinePermDist`: law of the permutation maintained by Algorithm 2.

## Main results

* `isPathOrder_eq_or_reverse`: uniqueness of path orderings of a component up to reversal.
* `kendallDist_rearrange_decomp`: exact decomposition of forward/reverse rearranging costs.
* `proba_left_or_right_line`: `P[X ≺ Y] = |X × Y ∩ L_{π₀}| / (|X| · |Y|)` for Algorithm 2.
* `proba_direction` (`lem:proba_direction`):
  `P[orientedAlong · L] = |L_{\vec{X}} ∩ L₀| / C(|X|, 2)`.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2405_15963

open Cslib.DataStructure.Online
open Cslib.DataStructure.ListUpdate

/-! ### Uniqueness of path orderings up to reversal -/

private theorem isPathOrder_eq_of_head_eq {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {M₁ M₂ : List (Fin n)} (h₁ : IsPathOrder G C M₁) (h₂ : IsPathOrder G C M₂)
    (hlen : M₁.length = M₂.length) (hpos : 0 < M₁.length)
    (hhead : M₂[0]'(by omega) = M₁[0]'hpos) : M₂ = M₁ := by
  obtain ⟨hnd₁, hmem₁, hadj₁, honly₁⟩ := isPathOrder_iff.mp h₁
  obtain ⟨hnd₂, hmem₂, hadj₂, _⟩ := isPathOrder_iff.mp h₂
  have hget : ∀ (i : ℕ) (hi : i < M₁.length), M₂[i]'(by omega) = M₁[i]'hi := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i with
      | 0 => exact hhead
      | 1 =>
        have hadj01 : G.Adj (M₁[0]'hpos) (M₂[1]'(by omega)) := by
          rw [← hhead]; exact hadj₂ 0 (by omega)
        obtain ⟨k, hk, hpair⟩ := honly₁ _ ((hmem₁ _).mp (List.getElem_mem hpos))
          _ ((hmem₂ _).mp (List.getElem_mem (by omega))) hadj01
        rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
        · have hk_eq : k = 0 := by
            have hfin : (⟨k, by omega⟩ : Fin M₁.length) = ⟨0, hpos⟩ :=
              List.nodup_iff_injective_getElem.mp hnd₁ hk0
            exact congr_arg Fin.val hfin
          subst hk_eq; exact hk1.symm
        · have hfin : (⟨k + 1, hk⟩ : Fin M₁.length) = ⟨0, hpos⟩ :=
            List.nodup_iff_injective_getElem.mp hnd₁ hk1
          have := congr_arg Fin.val hfin
          dsimp only at this; omega
      | j + 2 =>
        have hprev := ih (j + 1) (by omega) (by omega)
        have hpp := ih j (by omega) (by omega)
        have hadj_step : G.Adj (M₁[j + 1]'(by omega)) (M₂[j + 2]'(by omega)) := by
          rw [← hprev]; exact hadj₂ (j + 1) (by omega)
        obtain ⟨k, hk, hpair⟩ := honly₁ _ ((hmem₁ _).mp (List.getElem_mem (by omega)))
          _ ((hmem₂ _).mp (List.getElem_mem (by omega))) hadj_step
        rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
        · have hk_eq : k = j + 1 := by
            have hfin : (⟨k, by omega⟩ : Fin M₁.length) = ⟨j + 1, by omega⟩ :=
              List.nodup_iff_injective_getElem.mp hnd₁ hk0
            exact congr_arg Fin.val hfin
          subst hk_eq; exact hk1.symm
        · have hk_eq : k = j := by
            have hfin : (⟨k + 1, hk⟩ : Fin M₁.length) = ⟨j + 1, by omega⟩ :=
              List.nodup_iff_injective_getElem.mp hnd₁ hk1
            have := congr_arg Fin.val hfin
            dsimp only at this; omega
          subst k
          have hcontra : M₂[j + 2]'(by omega) = M₂[j]'(by omega) := hk0.symm.trans hpp.symm
          have hfin : (⟨j + 2, by omega⟩ : Fin M₂.length) = ⟨j, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hnd₂ hcontra
          have := congr_arg Fin.val hfin
          dsimp only at this; omega
  exact List.ext_getElem hlen.symm fun i hi₁ hi₂ ↦ hget i hi₂

/-- Any two path orderings of the same connected component agree up to reversal. -/
theorem isPathOrder_eq_or_reverse {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hC : C ∈ components G) {L₁ L₂ : List (Fin n)}
    (h₁ : IsPathOrder G C L₁) (h₂ : IsPathOrder G C L₂) :
    L₂ = L₁ ∨ L₂ = L₁.reverse := by
  classical
  obtain ⟨hnd₁, hmem₁, _, _⟩ := isPathOrder_iff.mp h₁
  obtain ⟨hnd₂, hmem₂, _, honly₂⟩ := isPathOrder_iff.mp h₂
  have hlen₁ : L₁.length = C.card := by
    have : L₁.toFinset = C := by ext x; simp [hmem₁]
    rw [← this, List.toFinset_card_of_nodup hnd₁]
  have hlen₂ : L₂.length = C.card := by
    have : L₂.toFinset = C := by ext x; simp [hmem₂]
    rw [← this, List.toFinset_card_of_nodup hnd₂]
  have hlen : L₁.length = L₂.length := hlen₁.trans hlen₂.symm
  have hpos : 0 < L₁.length := hlen₁ ▸ Finset.card_pos.mpr (nonempty_of_mem_components hC)
  by_cases h1 : L₁.length ≤ 1
  · left
    refine List.ext_getElem hlen.symm fun i hi₁ hi₂ ↦ ?_
    have hi0 : i = 0 := by omega
    subst hi0
    have hmem_L1 : L₂[0]'hi₁ ∈ L₁ := (hmem₁ _).mpr ((hmem₂ _).mp (List.getElem_mem hi₁))
    obtain ⟨k, hk, hk_eq⟩ := List.mem_iff_getElem.mp hmem_L1
    have hk0 : k = 0 := by omega
    subst hk0; exact hk_eq.symm
  · have hdeg0 : vertexDegree G (L₂[0]'(by omega)) ≤ 1 := by
      rw [vertexDegree_eq_card_filter]
      have hsub : (Finset.univ.filter fun w : Fin n ↦ G.Adj (L₂[0]'(by omega)) w) ⊆
          {L₂[1]'(by omega)} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hwC : w ∈ C := by
          obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
          have h0C : L₂[0]'(by omega) ∈ compFinset G v := (hmem₂ _).mp (List.getElem_mem _)
          exact mem_compFinset.mpr ((mem_compFinset.mp h0C).trans hw.2.reachable)
        obtain ⟨k, hk, hpair⟩ := honly₂ _ ((hmem₂ _).mp (List.getElem_mem _)) w hwC hw.2
        rw [Finset.mem_singleton]
        rcases hpair with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
        · have hk_eq : k = 0 := by
            have hfin : (⟨k, by omega⟩ : Fin L₂.length) = ⟨0, by omega⟩ :=
              List.nodup_iff_injective_getElem.mp hnd₂ hk0
            exact congr_arg Fin.val hfin
          subst hk_eq; exact hk1.symm
        · have hfin : (⟨k + 1, hk⟩ : Fin L₂.length) = ⟨0, by omega⟩ :=
            List.nodup_iff_injective_getElem.mp hnd₂ hk1
          have := congr_arg Fin.val hfin
          dsimp only at this; omega
      exact (Finset.card_le_card hsub).trans (by simp)
    obtain ⟨j, hj, hj_eq, hj_fl⟩ :=
      endpoint_is_first_or_last h₁ ((hmem₂ _).mp (List.getElem_mem (by omega))) hdeg0
    rcases hj_fl with rfl | hj_last
    · exact Or.inl (isPathOrder_eq_of_head_eq h₁ h₂ hlen hpos hj_eq.symm)
    · right
      refine isPathOrder_eq_of_head_eq h₁.reverse h₂ (by rw [List.length_reverse]; exact hlen)
        (by rw [List.length_reverse]; exact hpos) ?_
      rw [List.getElem_reverse]
      have hconv : L₁[L₁.length - 1 - 0]'(by omega) = L₁[j]'hj := by congr 1; omega
      rw [hconv, hj_eq]

/-! ### Algorithm 2 (`alg:lines`) as a `BehavioralStrategy` -/

/-- Moving phase of Algorithm 2 on line graph `G`, permutation `π`, and request `r`. -/
noncomputable def randLineMoveStep {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (r : Fin n × Fin n) : PMF (Equiv.Perm (Fin n)) := by
  classical
  exact if IsValidLineMerge G r then
    let X := compFinset G r.1
    let Z := compFinset G r.2
    have hpos : 0 < X.card + Z.card :=
      Nat.add_pos_left (Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩) _
    PMF.map (fun b ↦ if b then moveBlockTo π Z X else moveBlockTo π X Z)
      (coinPMF X.card Z.card hpos)
  else
    PMF.pure π

/-- Rearranging phase of Algorithm 2 on line graph `G`, intermediate permutation `π`, and request
`r`: chooses forward rearrangement with probability `c₂ / (c₁ + c₂)` and reverse rearrangement with
probability `c₁ / (c₁ + c₂)`. -/
noncomputable def randLineRearrStep {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (r : Fin n × Fin n) : PMF (Equiv.Perm (Fin n)) := by
  classical
  exact if h : IsLineGraph G ∧ IsValidLineMerge G r ∧
      IsContiguous π (compFinset G r.1 ∪ compFinset G r.2) then
    let L := mergedPathOrder h.1 r
    let π₁ := rearrangeBlock π L
    let π₂ := rearrangeBlock π L.reverse
    let c₁ := kendallDist π π₁
    let c₂ := kendallDist π π₂
    have hpos : 0 < c₂ + c₁ := by
      have hL := mergedPathOrder_isPathOrder h.1 h.2.1
      obtain ⟨hnd, hmem, _, _⟩ := isPathOrder_iff.mp hL
      have hfin : L.toFinset = compFinset G r.1 ∪ compFinset G r.2 := by ext x; simp [L, hmem]
      have hne : L.toFinset.Nonempty :=
        hfin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
      have hsum := kendallDist_rearrangeBlock_add_reverse hnd hne (hfin ▸ h.2.2)
      have hnr := (isValidLineMerge_iff.mp h.2.1).1
      have hdisj := disjoint_of_mem_components (compFinset_mem_components G r.1)
        (compFinset_mem_components G r.2) (fun heq ↦ hnr (compFinset_eq_iff.mp heq))
      have hcard2 : 2 ≤ L.toFinset.card := by
        rw [hfin, Finset.card_union_of_disjoint hdisj]
        have h1 := Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩
        have h2 := Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩
        omega
      have hcpos : 0 < L.toFinset.card.choose 2 := Nat.choose_pos hcard2
      dsimp only [c₁, c₂, π₁, π₂, L] at hcpos ⊢
      omega
    PMF.map (fun b ↦ if b then π₁ else π₂) (coinPMF c₂ c₁ hpos)
  else
    PMF.pure π

/-- Combined moving-then-rearranging step of Algorithm 2 on `(G, π)` and request `r`. -/
noncomputable def randLinePermStep {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (r : Fin n × Fin n) : PMF (Equiv.Perm (Fin n)) :=
  (randLineMoveStep G π r).bind fun π_mid ↦ randLineRearrStep G π_mid r

/-- Expected value under `randLinePermStep` decomposes sequentially into moving then rearranging. -/
theorem tsum_randLinePermStep_mul {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n))
    (r : Fin n × Fin n) (f : Equiv.Perm (Fin n) → ℝ≥0∞) :
    (∑' π', (randLinePermStep G π r) π' * f π') =
      ∑' π_mid, (randLineMoveStep G π r) π_mid *
        ∑' π', (randLineRearrStep G π_mid r) π' * f π' := by
  rw [randLinePermStep, Cslib.Probability.PMF.tsum_bind_mul]

/-- Explicit form of `randLineMoveStep` on a valid line merge. -/
theorem randLineMoveStep_of_valid {n : ℕ} {G : SimpleGraph (Fin n)} {π : Equiv.Perm (Fin n)}
    {r : Fin n × Fin n} (hval : IsValidLineMerge G r) :
    randLineMoveStep G π r =
      PMF.map (fun b ↦ if b then moveBlockTo π (compFinset G r.2) (compFinset G r.1)
        else moveBlockTo π (compFinset G r.1) (compFinset G r.2))
        (coinPMF (compFinset G r.1).card (compFinset G r.2).card
          (Nat.add_pos_left (Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩) _)) := by
  classical
  unfold randLineMoveStep
  split_ifs
  rfl

/-- `randLineMoveStep` is the pure point mass on invalid requests. -/
theorem randLineMoveStep_of_not_valid {n : ℕ} {G : SimpleGraph (Fin n)}
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hnv : ¬ IsValidLineMerge G r) :
    randLineMoveStep G π r = PMF.pure π := by
  classical
  unfold randLineMoveStep
  split_ifs
  rfl

/-- Explicit form of `randLineRearrStep` on a valid line merge with contiguous merged block. -/
theorem randLineRearrStep_of_valid {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hval : IsValidLineMerge G r)
    (hcontig : IsContiguous π (compFinset G r.1 ∪ compFinset G r.2)) :
    ∃ hpos : 0 < kendallDist π (rearrangeBlock π (mergedPathOrder hG r).reverse) +
        kendallDist π (rearrangeBlock π (mergedPathOrder hG r)),
      randLineRearrStep G π r =
        PMF.map (fun b ↦ if b then rearrangeBlock π (mergedPathOrder hG r)
          else rearrangeBlock π (mergedPathOrder hG r).reverse)
          (coinPMF (kendallDist π (rearrangeBlock π (mergedPathOrder hG r).reverse))
            (kendallDist π (rearrangeBlock π (mergedPathOrder hG r))) hpos) := by
  classical
  have hcond : IsLineGraph G ∧ IsValidLineMerge G r ∧
      IsContiguous π (compFinset G r.1 ∪ compFinset G r.2) := ⟨hG, hval, hcontig⟩
  have hL := mergedPathOrder_isPathOrder hG hval
  obtain ⟨hnd, hmem, _, _⟩ := isPathOrder_iff.mp hL
  have hfin : (mergedPathOrder hG r).toFinset = compFinset G r.1 ∪ compFinset G r.2 := by
    ext x; simp [hmem]
  have hne : (mergedPathOrder hG r).toFinset.Nonempty :=
    hfin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
  have hsum := kendallDist_rearrangeBlock_add_reverse hnd hne (hfin ▸ hcontig)
  have hnr := (isValidLineMerge_iff.mp hval).1
  have hdisj := disjoint_of_mem_components (compFinset_mem_components G r.1)
    (compFinset_mem_components G r.2) (fun heq ↦ hnr (compFinset_eq_iff.mp heq))
  have hcard2 : 2 ≤ (mergedPathOrder hG r).toFinset.card := by
    rw [hfin, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩
    have h2 := Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩
    omega
  have hpos : 0 < kendallDist π (rearrangeBlock π (mergedPathOrder hG r).reverse) +
      kendallDist π (rearrangeBlock π (mergedPathOrder hG r)) := by
    have hcpos : 0 < (mergedPathOrder hG r).toFinset.card.choose 2 := Nat.choose_pos hcard2
    omega
  refine ⟨hpos, ?_⟩
  unfold randLineRearrStep
  rw [dite_eq_left_of_eq_true (eq_true hcond)]

/-- `randLineRearrStep` is the pure point mass on invalid requests. -/
theorem randLineRearrStep_of_not_valid {n : ℕ} {G : SimpleGraph (Fin n)}
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hnv : ¬ IsValidLineMerge G r) :
    randLineRearrStep G π r = PMF.pure π := by
  classical
  have hnot : ¬ (IsLineGraph G ∧ IsValidLineMerge G r ∧
      IsContiguous π (compFinset G r.1 ∪ compFinset G r.2)) := fun h ↦ hnv h.2.1
  unfold randLineRearrStep
  rw [dite_eq_right_of_eq_false (eq_false hnot)]

/-- `randLinePermStep` is the pure point mass on invalid line requests. -/
theorem randLinePermStep_of_not_valid {n : ℕ} {G : SimpleGraph (Fin n)}
    {π : Equiv.Perm (Fin n)} {r : Fin n × Fin n} (hnv : ¬ IsValidLineMerge G r) :
    randLinePermStep G π r = PMF.pure π := by
  rw [randLinePermStep, randLineMoveStep_of_not_valid hnv, PMF.pure_bind,
    randLineRearrStep_of_not_valid hnv]

/-- **Algorithm 2 (`alg:lines`, `main.tex:706-718`)**: randomized online algorithm for Minimum
Linear Arrangement of collections of lines. -/
noncomputable abbrev randLineStrategy (n : ℕ) : BehavioralStrategy (lineProblem n) where
  Mem := (lineProblem n).State
  ValidMem s := IsLineGraph s.1 ∧ IsMinLA s.1 s.2
  project s := s
  init s₀ := s₀
  step s r := PMF.map (fun π' ↦ (lineMergeStep s.1 r, π')) (randLinePermStep s.1 s.2 r)
  valid_init {s₀} hs₀ := by
    change s₀.1 = ⊥ at hs₀
    exact ⟨⟨hs₀ ▸ isLineGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩, rfl⟩
  valid_step {m} r hm m' hm' := by
    rw [PMF.mem_support_map_iff] at hm'
    obtain ⟨π', hπ'_supp, rfl⟩ := hm'
    have hG' : IsLineGraph (lineMergeStep m.1 r) := isLineGraph_lineMergeStep hm.1 r
    by_cases hval : IsValidLineMerge m.1 r
    · rw [randLinePermStep, PMF.mem_support_bind_iff] at hπ'_supp
      obtain ⟨π_mid, hmid_supp, hrearr_supp⟩ := hπ'_supp
      rw [randLineMoveStep_of_valid hval, PMF.mem_support_map_iff] at hmid_supp
      obtain ⟨b, _, rfl⟩ := hmid_supp
      set X := compFinset m.1 r.1
      set Z := compFinset m.1 r.2
      have hX_mem : X ∈ components m.1 := compFinset_mem_components m.1 r.1
      have hZ_mem : Z ∈ components m.1 := compFinset_mem_components m.1 r.2
      have hXZ_ne : X ≠ Z := fun heq ↦ (isValidLineMerge_iff.mp hval).1 (compFinset_eq_iff.mp heq)
      have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
      have hneX : X.Nonempty := ⟨r.1, self_mem_compFinset m.1 r.1⟩
      have hneZ : Z.Nonempty := ⟨r.2, self_mem_compFinset m.1 r.2⟩
      have hX_c : IsContiguous m.2 X := isMinLA_lineGraph_contiguous hm.1 hm.2 hX_mem
      have hZ_c : IsContiguous m.2 Z := isMinLA_lineGraph_contiguous hm.1 hm.2 hZ_mem
      have hmid_min : IsMinLA m.1 (if b then moveBlockTo m.2 Z X else moveBlockTo m.2 X Z) := by
        cases b
        · exact moveBlockTo_isMinLA_line_pre hm.1 hm.2 hX_mem hZ_mem hXZ_ne
        · exact moveBlockTo_isMinLA_line_pre hm.1 hm.2 hZ_mem hX_mem hXZ_ne.symm
      have hmid_contig : IsContiguous (if b then moveBlockTo m.2 Z X else moveBlockTo m.2 X Z)
          (X ∪ Z) := by
        cases b
        · exact moveBlockTo_isContiguous_union hX_c hZ_c hXZ hneX hneZ
        · rw [Finset.union_comm]
          exact moveBlockTo_isContiguous_union hZ_c hX_c hXZ.symm hneZ hneX
      obtain ⟨_, hrearr_eq⟩ := randLineRearrStep_of_valid hm.1 hval hmid_contig
      rw [hrearr_eq, PMF.mem_support_map_iff] at hrearr_supp
      obtain ⟨c, _, rfl⟩ := hrearr_supp
      have hmin_both := rearrangeBlock_isMinLA_line hm.1 hval hmid_min hmid_contig
      have hmin_c : IsMinLA (lineMergeStep m.1 r)
          (if c then rearrangeBlock (if b then moveBlockTo m.2 Z X else moveBlockTo m.2 X Z)
              (mergedPathOrder hm.1 r)
            else rearrangeBlock (if b then moveBlockTo m.2 Z X else moveBlockTo m.2 X Z)
              (mergedPathOrder hm.1 r).reverse) := by
        cases c <;> [exact hmin_both.2; exact hmin_both.1]
      exact ⟨⟨hG', hmin_c⟩, ⟨hm.1, rfl, fun _ ↦ hmin_c, fun hnv ↦ absurd hval hnv⟩⟩
    · rw [randLinePermStep, randLineMoveStep_of_not_valid hval, PMF.pure_bind,
        randLineRearrStep_of_not_valid hval, PMF.support_pure, Set.mem_singleton_iff] at hπ'_supp
      subst hπ'_supp
      have hnoop : lineMergeStep m.1 r = m.1 := lineMergeStep_of_not_valid hval
      exact ⟨⟨hG', hnoop.symm ▸ hm.2⟩, ⟨hm.1, rfl, fun hv ↦ absurd hv hval, fun _ ↦ rfl⟩⟩

/-- Law of the permutation produced by `randLineStrategy n` after serving `reqs` from `s₀`. -/
noncomputable def randLinePermDist {n : ℕ} (s₀ : (lineProblem n).State)
    (reqs : List (Fin n × Fin n)) : PMF (Equiv.Perm (Fin n)) :=
  ((randLineStrategy n).runMemDist (PMF.pure s₀) reqs).map Prod.snd

/-- Every state in the support of `runMemDist` of `randLineStrategy n` has deterministic graph
`lineGraphAfter s₀.1 reqs` and valid MinLA permutation. -/
theorem randLine_runMemDist_support {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) :
    ∀ s ∈ ((randLineStrategy n).runMemDist (PMF.pure s₀) reqs).support,
      s.1 = lineGraphAfter s₀.1 reqs ∧ IsLineGraph s.1 ∧ IsMinLA s.1 s.2 := by
  have haux : ∀ (μ : PMF (lineProblem n).State) (G : SimpleGraph (Fin n))
      (rs : List (Fin n × Fin n)),
      (∀ s ∈ μ.support, s.1 = G ∧ IsLineGraph s.1 ∧ IsMinLA s.1 s.2) →
      ∀ s ∈ ((randLineStrategy n).runMemDist μ rs).support,
        s.1 = lineGraphAfter G rs ∧ IsLineGraph s.1 ∧ IsMinLA s.1 s.2 := by
    intro μ G rs
    induction rs generalizing μ G with
    | nil => intro h; rw [lineGraphAfter_nil]; exact h
    | cons r rs ih =>
      intro hμ
      rw [BehavioralStrategy.runMemDist_cons, lineGraphAfter_cons]
      refine ih _ _ fun s' hs' ↦ ?_
      rw [PMF.mem_support_bind_iff] at hs'
      obtain ⟨s, hs, hs'_step⟩ := hs'
      obtain ⟨hsG, hs_l, hs_min⟩ := hμ s hs
      have hval := (randLineStrategy n).valid_step r ⟨hs_l, hs_min⟩ s' hs'_step
      exact ⟨hval.2.2.1.trans (hsG ▸ rfl), hval.1.1, hval.1.2⟩
  refine haux (PMF.pure s₀) s₀.1 reqs fun s hs ↦ ?_
  rw [PMF.support_pure, Set.mem_singleton_iff] at hs
  subst s
  change s₀.1 = ⊥ at hs₀
  exact ⟨rfl, hs₀ ▸ isLineGraph_bot, hs₀ ▸ isMinLA_bot s₀.2⟩

/-- Every permutation in the support of `randLinePermDist s₀ reqs` is a MinLA of
`lineGraphAfter s₀.1 reqs`. -/
theorem randLinePermDist_support_isMinLA {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) :
    ∀ π ∈ (randLinePermDist s₀ reqs).support, IsMinLA (lineGraphAfter s₀.1 reqs) π := by
  intro π hπ
  rw [randLinePermDist, PMF.mem_support_map_iff] at hπ
  obtain ⟨s, hs, rfl⟩ := hπ
  obtain ⟨hsG, _, hs_min⟩ := randLine_runMemDist_support hs₀ reqs s hs
  rwa [← hsG]

/-- Expectation of a permutation function under `runMemDist` equals its expectation under
`randLinePermDist`. -/
theorem tsum_randLine_runMemDist_mul {n : ℕ} (s₀ : (lineProblem n).State)
    (reqs : List (Fin n × Fin n)) (f : Equiv.Perm (Fin n) → ℝ≥0∞) :
    (∑' s, ((randLineStrategy n).runMemDist (PMF.pure s₀) reqs) s * f s.2) =
      ∑' π, (randLinePermDist s₀ reqs) π * f π := by
  rw [randLinePermDist, Cslib.Probability.PMF.tsum_map_mul]

/-- Snoc evolution of `randLinePermDist`. -/
theorem randLinePermDist_append_singleton {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n)) (r : Fin n × Fin n) :
    randLinePermDist s₀ (reqs ++ [r]) =
      (randLinePermDist s₀ reqs).bind
        (fun π ↦ randLinePermStep (lineGraphAfter s₀.1 reqs) π r) := by
  set μ := (randLineStrategy n).runMemDist (PMF.pure s₀) reqs
  set G := lineGraphAfter s₀.1 reqs
  have hsupp : ∀ s ∈ μ.support, s.1 = G :=
    fun s hs ↦ (randLine_runMemDist_support hs₀ reqs s hs).1
  ext π'
  rw [randLinePermDist, randLinePermDist]
  rw [BehavioralStrategy.runMemDist_append (B := randLineStrategy n),
    BehavioralStrategy.runMemDist_cons (B := randLineStrategy n),
    BehavioralStrategy.runMemDist_nil (B := randLineStrategy n)]
  rw [PMF.map_bind, PMF.bind_map]
  simp only [PMF.bind_apply]
  refine tsum_congr fun s ↦ ?_
  by_cases hs : s ∈ μ.support
  · congr 1
    have hGs : s.1 = G := hsupp s hs
    change ((randLinePermStep s.1 s.2 r).map
        (fun π ↦ (lineMergeStep s.1 r, π))).map Prod.snd π' =
      randLinePermStep G s.2 r π'
    rw [PMF.map_comp, hGs]
    change (PMF.map id (randLinePermStep G s.2 r)) π' = _
    rw [PMF.map_id]
  · have hz : ((randLineStrategy n).runMemDist (PMF.pure s₀) reqs) s = 0 :=
      (PMF.apply_eq_zero_iff μ s).mpr hs
    simp [hz]

/-- `lineGraphAfter` preserves `IsLineGraph`. -/
theorem isLineGraph_lineGraphAfter {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    (reqs : List (Fin n × Fin n)) : IsLineGraph (lineGraphAfter G reqs) := by
  induction reqs generalizing G with
  | nil => rw [lineGraphAfter_nil]; exact hG
  | cons r rs ih => rw [lineGraphAfter_cons]; exact ih (isLineGraph_lineMergeStep hG r)

/-! ### Exact rearranging cost decomposition -/

/-- Exact evaluation of `kendallDist π_mid (rearrangeBlock π_mid L)` and its reverse in terms of
the three pre-merge events (`orientedAlong π LX`, `blockLeft π X Z`, `orientedAlong π LZ`). -/
theorem kendallDist_rearrange_decomp {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsLineGraph G)
    {r : Fin n × Fin n} (hval : IsValidLineMerge G r) {π π_mid : Equiv.Perm (Fin n)}
    (hπ_mid : IsMinLA G π_mid)
    (hcontig : IsContiguous π_mid (compFinset G r.1 ∪ compFinset G r.2))
    (horX : orientedAlong π_mid (pathOrderEndingAt hG r.1) ↔
      orientedAlong π (pathOrderEndingAt hG r.1))
    (horZ : orientedAlong π_mid (pathOrderStartingAt hG r.2) ↔
      orientedAlong π (pathOrderStartingAt hG r.2))
    (hbl : blockLeft π_mid (compFinset G r.1) (compFinset G r.2) ↔
      blockLeft π (compFinset G r.1) (compFinset G r.2))
    [Decidable (orientedAlong π (pathOrderEndingAt hG r.1))]
    [Decidable (orientedAlong π (pathOrderStartingAt hG r.2))]
    [Decidable (blockLeft π (compFinset G r.1) (compFinset G r.2))] :
    let X := compFinset G r.1
    let Z := compFinset G r.2
    let LX := pathOrderEndingAt hG r.1
    let LZ := pathOrderStartingAt hG r.2
    let L := mergedPathOrder hG r
    kendallDist π_mid (rearrangeBlock π_mid L.reverse) =
      (if orientedAlong π LX then X.card.choose 2 else 0) +
      (if blockLeft π X Z then X.card * Z.card else 0) +
      (if orientedAlong π LZ then Z.card.choose 2 else 0) ∧
    kendallDist π_mid (rearrangeBlock π_mid L) =
      (if ¬ orientedAlong π LX then X.card.choose 2 else 0) +
      (if ¬ blockLeft π X Z then X.card * Z.card else 0) +
      (if ¬ orientedAlong π LZ then Z.card.choose 2 else 0) := by
  dsimp only
  obtain ⟨hnr, hdeg1, hdeg2⟩ := isValidLineMerge_iff.mp hval
  obtain ⟨hLX, _, _⟩ := pathOrderEndingAt_spec hG hdeg1
  obtain ⟨hLZ, _, _⟩ := pathOrderStartingAt_spec hG hdeg2
  obtain ⟨hLX_nd, hLX_mem, _, _⟩ := isPathOrder_iff.mp hLX
  obtain ⟨hLZ_nd, hLZ_mem, _, _⟩ := isPathOrder_iff.mp hLZ
  have hL := mergedPathOrder_isPathOrder hG hval
  obtain ⟨hL_nd, hL_mem, _, _⟩ := isPathOrder_iff.mp hL
  set X := compFinset G r.1
  set Z := compFinset G r.2
  set LX := pathOrderEndingAt hG r.1
  set LZ := pathOrderStartingAt hG r.2
  set L := mergedPathOrder hG r
  have hX_mem : X ∈ components G := compFinset_mem_components G r.1
  have hZ_mem : Z ∈ components G := compFinset_mem_components G r.2
  have hXZ_ne : X ≠ Z := fun heq ↦ hnr (compFinset_eq_iff.mp heq)
  have hXZ : Disjoint X Z := disjoint_of_mem_components hX_mem hZ_mem hXZ_ne
  have hL_fin : L.toFinset = X ∪ Z := by ext x; simp [L, X, Z, hL_mem]
  have hL_ne : L.toFinset.Nonempty :=
    hL_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
  have hL_rev_fin : L.reverse.toFinset = X ∪ Z := by ext x; simp [L, X, Z, hL_mem]
  have hL_rev_ne : L.reverse.toFinset.Nonempty :=
    hL_rev_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
  -- Helper: for any path component `C` with path order `M`, `|pathPairs M ∩ L_{π_mid}|` is
  -- `C.card.choose 2` if `orientedAlong π_mid M`, else `0`.
  have hcomp_pairs : ∀ (C : Finset (Fin n)) (M : List (Fin n)) (hM : IsPathOrder G C M)
      [Decidable (orientedAlong π_mid M)],
      (pathPairs M ∩ leftOfSet π_mid).card =
        if orientedAlong π_mid M then C.card.choose 2 else 0 := by
    intro C M hM _
    obtain ⟨hM_nd, hM_mem, _, _⟩ := isPathOrder_iff.mp hM
    by_cases hor : orientedAlong π_mid M
    · rw [ite_eq_left hor]
      have hsub : pathPairs M ⊆ leftOfSet π_mid := fun ⟨u, v⟩ hp ↦
        mem_leftOfSet.mpr ((lt_of_mem_pathPairs hM_nd hp).1 hor)
      rw [Finset.inter_eq_left.mpr hsub, card_pathPairs hM_nd hM_mem]
    · rw [ite_eq_right hor]
      rcases orientedAlong_or_reverse hG hπ_mid hM with hf | hr
      · exact absurd hf hor
      · have hempty : pathPairs M ∩ leftOfSet π_mid = ∅ := by
          ext ⟨u, v⟩
          simp only [Finset.mem_inter, mem_leftOfSet, Finset.notMem_empty, iff_false, not_and]
          intro hp hlt
          exact lt_irrefl _ (lt_trans hlt ((lt_of_mem_pathPairs hM_nd hp).2 hr))
        rw [hempty, Finset.card_empty]
  have hcross_pairs : ∀ [Decidable (blockLeft π_mid X Z)],
      ((X ×ˢ Z) ∩ leftOfSet π_mid).card =
        if blockLeft π_mid X Z then X.card * Z.card else 0 := by
    intro _
    have hX_c := isMinLA_lineGraph_contiguous hG hπ_mid hX_mem
    have hZ_c := isMinLA_lineGraph_contiguous hG hπ_mid hZ_mem
    rcases block_left_or_right hX_c hZ_c hXZ with hbl' | hbr'
    · rw [ite_eq_left hbl']
      have hsub : X ×ˢ Z ⊆ leftOfSet π_mid := fun ⟨x, z⟩ hp ↦
        mem_leftOfSet.mpr (hbl' x (Finset.mem_product.mp hp).1 z (Finset.mem_product.mp hp).2)
      rw [Finset.inter_eq_left.mpr hsub, Finset.card_product]
    · have hnot : ¬ blockLeft π_mid X Z :=
        blockLeft_asymm (nonempty_of_mem_components hZ_mem) (nonempty_of_mem_components hX_mem) hbr'
      rw [ite_eq_right hnot]
      have hempty : (X ×ˢ Z) ∩ leftOfSet π_mid = ∅ := by
        ext ⟨x, z⟩
        simp only [Finset.mem_inter, Finset.mem_product, mem_leftOfSet, Finset.notMem_empty,
          iff_false, not_and]
        rintro ⟨hx, hz⟩ hlt
        exact lt_irrefl _ (lt_trans hlt (hbr' z hz x hx))
      rw [hempty, Finset.card_empty]
  -- Evaluate `c₂ = |pathPairs L ∩ leftOfSet π_mid|`:
  have hpp : pathPairs L = pathPairs LX ∪ (X ×ˢ Z) ∪ pathPairs LZ := by
    rw [show L = LX ++ LZ from mergedPathOrder_eq hG r]
    exact pathPairs_append hLX_nd hLZ_nd hLX_mem hLZ_mem hXZ
  have hdisj1 : Disjoint (pathPairs LX) (X ×ˢ Z) := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    rw [mem_pathPairs] at h1; rw [Finset.mem_product] at h2
    exact Finset.disjoint_left.mp hXZ ((hLX_mem v).mp h1.2.1) h2.2
  have hdisj2 : Disjoint (pathPairs LX ∪ (X ×ˢ Z)) (pathPairs LZ) := by
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
    rw [mem_pathPairs] at h2
    rcases Finset.mem_union.mp h1 with h | h
    · rw [mem_pathPairs] at h
      exact Finset.disjoint_left.mp hXZ ((hLX_mem u).mp h.1) ((hLZ_mem u).mp h2.1)
    · rw [Finset.mem_product] at h
      exact Finset.disjoint_left.mp hXZ h.1 ((hLZ_mem u).mp h2.1)
  have hc2 : kendallDist π_mid (rearrangeBlock π_mid L.reverse) =
      (if orientedAlong π LX then X.card.choose 2 else 0) +
      (if blockLeft π X Z then X.card * Z.card else 0) +
      (if orientedAlong π LZ then Z.card.choose 2 else 0) := by
    let _ := Classical.dec (orientedAlong π_mid LX)
    let _ := Classical.dec (orientedAlong π_mid LZ)
    let _ := Classical.dec (blockLeft π_mid X Z)
    rw [kendallDist_rearrangeBlock (List.nodup_reverse.mpr hL_nd) hL_rev_ne (hL_rev_fin ▸ hcontig),
      List.reverse_reverse, hpp, Finset.union_inter_distrib_right,
      Finset.union_inter_distrib_right,
      Finset.card_union_of_disjoint (hdisj2.mono
        (by rw [← Finset.union_inter_distrib_right]; exact Finset.inter_subset_left)
        Finset.inter_subset_left),
      Finset.card_union_of_disjoint (hdisj1.mono Finset.inter_subset_left Finset.inter_subset_left),
      hcomp_pairs X LX hLX, hcross_pairs, hcomp_pairs Z LZ hLZ]
    congr 1
    · congr 1
      · by_cases h : orientedAlong π LX
        · rw [ite_eq_left (horX.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hm ↦ h (horX.mp hm)), ite_eq_right h]
      · by_cases h : blockLeft π X Z
        · rw [ite_eq_left (hbl.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun hm ↦ h (hbl.mp hm)), ite_eq_right h]
    · by_cases h : orientedAlong π LZ
      · rw [ite_eq_left (horZ.mpr h), ite_eq_left h]
      · rw [ite_eq_right (fun hm ↦ h (horZ.mp hm)), ite_eq_right h]
  -- Evaluate `c₁` from `c₁ + c₂ = (X ∪ Z).card.choose 2 = C(|X|,2) + |X||Z| + C(|Z|,2)`:
  have hsum := kendallDist_rearrangeBlock_add_reverse hL_nd hL_ne (hL_fin ▸ hcontig)
  have hcard_u : L.toFinset.card = X.card + Z.card := by
    rw [hL_fin, Finset.card_union_of_disjoint hXZ]
  have hchoose_add : (X.card + Z.card).choose 2 =
      X.card.choose 2 + X.card * Z.card + Z.card.choose 2 := by
    have h1 : 2 * X.card.choose 2 = X.card * (X.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self X.card).two_dvd]
    have h2 : 2 * Z.card.choose 2 = Z.card * (Z.card - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self Z.card).two_dvd]
    have h3 : 2 * (X.card + Z.card).choose 2 = (X.card + Z.card) * (X.card + Z.card - 1) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (Nat.even_mul_pred_self (X.card + Z.card)).two_dvd]
    have hx1 : 1 ≤ X.card := Finset.card_pos.mpr ⟨r.1, self_mem_compFinset G r.1⟩
    have hz1 : 1 ≤ Z.card := Finset.card_pos.mpr ⟨r.2, self_mem_compFinset G r.2⟩
    zify [hx1, hz1, (show 1 ≤ X.card + Z.card by omega)] at h1 h2 h3 ⊢
    linarith
  rw [hcard_u, hchoose_add] at hsum
  refine ⟨by convert hc2, ?_⟩
  have h2nd : kendallDist π_mid (rearrangeBlock π_mid L) =
      (if ¬ orientedAlong π LX then X.card.choose 2 else 0) +
      (if ¬ blockLeft π X Z then X.card * Z.card else 0) +
      (if ¬ orientedAlong π LZ then Z.card.choose 2 else 0) := by
    have hnot_add : ∀ {p : Prop} [Decidable p] (a : ℕ),
        (if p then a else 0) + (if ¬ p then a else 0) = a := by
      intro p _ a
      by_cases h : p
      · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), add_zero]
      · rw [ite_eq_right h, ite_eq_left h, zero_add]
    have h1 := hnot_add (p := orientedAlong π LX) (X.card.choose 2)
    have h2 := hnot_add (p := blockLeft π X Z) (X.card * Z.card)
    have h3 := hnot_add (p := orientedAlong π LZ) (Z.card.choose 2)
    omega
  convert h2nd

/-! ### Relative-order invariant `proba_left_or_right_line` -/

/-- Relative-order invariant (`lem:proba_left_or_right`) for Algorithm 2 on lines: rearranging only
permutes vertices inside `X ∪ Z`, leaving inter-component ordering probabilities identical to
Algorithm 1. -/
theorem proba_left_or_right_line {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {X Y : Finset (Fin n)} (hX : X ∈ components (lineGraphAfter s₀.1 reqs))
    (hY : Y ∈ components (lineGraphAfter s₀.1 reqs)) (hXY : X ≠ Y) :
    permProb (randLinePermDist s₀ reqs) (fun π ↦ blockLeft π X Y) =
      (((X ×ˢ Y) ∩ leftOfSet s₀.2).card : ℝ) / ((X.card * Y.card : ℕ) : ℝ) := by
  classical
  induction reqs using List.reverseRecOn generalizing X Y with
  | nil =>
    have hs₀_bot : s₀.1 = ⊥ := hs₀
    rw [lineGraphAfter_nil, hs₀_bot] at hX hY
    obtain ⟨x, rfl⟩ := mem_components_iff.mp hX
    obtain ⟨y, rfl⟩ := mem_components_iff.mp hY
    rw [compFinset_bot, compFinset_bot] at hXY ⊢
    have hν : randLinePermDist s₀ [] = PMF.pure s₀.2 := by
      rw [randLinePermDist, BehavioralStrategy.runMemDist_nil (B := randLineStrategy n),
        PMF.map, PMF.pure_bind]
      rfl
    rw [hν, permProb_eq_sum_indicator, Finset.sum_eq_single s₀.2]
    · simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul, Finset.card_singleton, mul_one,
        Nat.cast_one, div_one, Finset.singleton_product_singleton]
      by_cases hlt : s₀.2 x < s₀.2 y
      · have hbl : blockLeft s₀.2 {x} {y} := by
          intro a ha b hb; rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]; exact hlt
        have hinter : ({(x, y)} ∩ leftOfSet s₀.2 : Finset (Fin n × Fin n)) = {(x, y)} := by
          ext p; simp only [Finset.mem_inter, Finset.mem_singleton, mem_leftOfSet]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hlt⟩⟩
        simp [hbl, hinter]
      · have hbl : ¬ blockLeft s₀.2 {x} {y} := fun h ↦
          hlt (h x (Finset.mem_singleton_self x) y (Finset.mem_singleton_self y))
        have hinter : ({(x, y)} ∩ leftOfSet s₀.2 : Finset (Fin n × Fin n)) = ∅ := by
          ext p; simp only [Finset.mem_inter, Finset.mem_singleton, mem_leftOfSet,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl; exact hlt
        simp [hbl, hinter]
    · intro π _ hne; simp [PMF.pure_apply_of_ne _ _ hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  | append_singleton rs r ih =>
    set G := lineGraphAfter s₀.1 rs
    set ν := randLinePermDist s₀ rs
    have hG_line : IsLineGraph G := isLineGraph_lineGraphAfter (hs₀ ▸ isLineGraph_bot) rs
    have hG_app : lineGraphAfter s₀.1 (rs ++ [r]) = lineMergeStep G r := by
      rw [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil]
    rw [hG_app] at hX hY
    rw [randLinePermDist_append_singleton hs₀ rs r]
    by_cases hval : IsValidLineMerge G r
    · set A := compFinset G r.1
      set B := compFinset G r.2
      have hA_mem : A ∈ components G := compFinset_mem_components G r.1
      have hB_mem : B ∈ components G := compFinset_mem_components G r.2
      have hAB_ne : A ≠ B := fun heq ↦ (isValidLineMerge_iff.mp hval).1 (compFinset_eq_iff.mp heq)
      have hAB_disj : Disjoint A B := disjoint_of_mem_components hA_mem hB_mem hAB_ne
      have hneA : A.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
      have hneB : B.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
      have hpos : 0 < A.card + B.card := Nat.add_pos_left (Finset.card_pos.mpr hneA) _
      have hsupp_min : ∀ π ∈ ν.support, IsMinLA G π := by
        intro π hπ
        rw [show ν = randLinePermDist s₀ rs from rfl, randLinePermDist,
          PMF.mem_support_map_iff] at hπ
        obtain ⟨s, hs, rfl⟩ := hπ
        obtain ⟨hsG, _, hs_min⟩ := randLine_runMemDist_support hs₀ rs s hs
        change s.1 = G at hsG; rwa [← hsG]
      have hcomps := (components_lineMergeStep hval).1
      -- Rearranging does not change `blockLeft · X Y` for any distinct `X, Y ∈ components G'`:
      have hrearr_inv : ∀ π_mid : Equiv.Perm (Fin n),
          IsContiguous π_mid (A ∪ B) →
          permProb (randLineRearrStep G π_mid r) (fun π ↦ blockLeft π X Y) =
            if blockLeft π_mid X Y then (1 : ℝ) else 0 := by
        intro π_mid hmid_c
        obtain ⟨hpos_r, hrearr_eq⟩ := randLineRearrStep_of_valid hG_line hval hmid_c
        have hL := mergedPathOrder_isPathOrder hG_line hval
        obtain ⟨hL_nd, hL_mem, _, _⟩ := isPathOrder_iff.mp hL
        set L := mergedPathOrder hG_line r
        have hL_fin : L.toFinset = A ∪ B := by ext w; simp [L, A, B, hL_mem]
        have hL_ne : L.toFinset.Nonempty :=
          hL_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hL_rev_fin : L.reverse.toFinset = A ∪ B := by ext w; simp [L, A, B, hL_mem]
        have hL_rev_ne : L.reverse.toFinset.Nonempty :=
          hL_rev_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hXY_disj : Disjoint X Y := disjoint_of_mem_components hX hY hXY
        have hX_or : X = A ∪ B ∨ Disjoint X (A ∪ B) := by
          rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hX
          rcases hX with rfl | ⟨hXB, hXA, hXG⟩
          · exact Or.inl rfl
          · exact Or.inr (Finset.disjoint_union_right.mpr
              ⟨disjoint_of_mem_components hXG hA_mem hXA,
                disjoint_of_mem_components hXG hB_mem hXB⟩)
        have hY_or : Y = A ∪ B ∨ Disjoint Y (A ∪ B) := by
          rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hY
          rcases hY with rfl | ⟨hYB, hYA, hYG⟩
          · exact Or.inl rfl
          · exact Or.inr (Finset.disjoint_union_right.mpr
              ⟨disjoint_of_mem_components hYG hA_mem hYA,
                disjoint_of_mem_components hYG hB_mem hYB⟩)
        have hfwd : blockLeft (rearrangeBlock π_mid L) X Y ↔ blockLeft π_mid X Y :=
          rearrangeBlock_blockLeft_iff hL_nd hL_ne (hL_fin ▸ hmid_c)
            (hL_fin.symm ▸ hX_or) (hL_fin.symm ▸ hY_or) hXY_disj
        have hbwd : blockLeft (rearrangeBlock π_mid L.reverse) X Y ↔ blockLeft π_mid X Y :=
          rearrangeBlock_blockLeft_iff (List.nodup_reverse.mpr hL_nd) hL_rev_ne
            (hL_rev_fin ▸ hmid_c) (hL_rev_fin.symm ▸ hX_or) (hL_rev_fin.symm ▸ hY_or) hXY_disj
        rw [hrearr_eq, permProb_eq_sum_indicator, Cslib.Probability.PMF.sum_map_mul,
          Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
        rw [show mergedPathOrder hG_line r = L from rfl]
        simp only [hfwd, hbwd]
        set c₁ := kendallDist π_mid (rearrangeBlock π_mid L)
        set c₂ := kendallDist π_mid (rearrangeBlock π_mid L.reverse)
        have hposR : ((c₂ + c₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_r)
        by_cases hbl : blockLeft π_mid X Y
        · rw [ite_eq_left hbl, mul_one, mul_one, ← add_div, ← Nat.cast_add, div_self hposR]
        · rw [ite_eq_right hbl]; ring
      -- Combine with the moving coin flip:
      have hprob_step :
          permProb (ν.bind fun π ↦ randLinePermStep G π r) (fun π ↦ blockLeft π X Y) =
            (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) X Y) +
            (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
              permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) X Y) := by
        rw [permProb_bind]
        have hinner : ∀ π ∈ ν.support,
            permProb (randLinePermStep G π r) (fun π' ↦ blockLeft π' X Y) =
              (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
                (if blockLeft (moveBlockTo π B A) X Y then (1 : ℝ) else 0) +
              (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
                (if blockLeft (moveBlockTo π A B) X Y then (1 : ℝ) else 0) := by
          intro π hπ
          have hA_c := isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem
          have hB_c := isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem
          have hc_BA : IsContiguous (moveBlockTo π B A) (A ∪ B) := by
            rw [Finset.union_comm]
            exact moveBlockTo_isContiguous_union hB_c hA_c hAB_disj.symm hneB hneA
          have hc_AB : IsContiguous (moveBlockTo π A B) (A ∪ B) :=
            moveBlockTo_isContiguous_union hA_c hB_c hAB_disj hneA hneB
          rw [randLinePermStep, permProb_bind, randLineMoveStep_of_valid hval,
            Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
          rw [show compFinset G r.1 = A from rfl, show compFinset G r.2 = B from rfl,
            hrearr_inv _ hc_BA, hrearr_inv _ hc_AB]
        have hsum_eq :
            (∑ π : Equiv.Perm (Fin n),
                (ν π).toReal * permProb (randLinePermStep G π r) (fun π' ↦ blockLeft π' X Y)) =
            ∑ π : Equiv.Perm (Fin n),
              (ν π).toReal *
                ((A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
                  (if blockLeft (moveBlockTo π B A) X Y then (1 : ℝ) else 0) +
                (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) *
                  (if blockLeft (moveBlockTo π A B) X Y then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          by_cases hπ : π ∈ ν.support
          · rw [hinner π hπ]
          · have hz : (ν π).toReal = 0 := by rw [(PMF.apply_eq_zero_iff ν π).mpr hπ]; simp
            simp [hz]
        rw [hsum_eq]
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [permProb_eq_sum_indicator, permProb_eq_sum_indicator]
        simp only [Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun π _ ↦ ?_; rw [mul_left_comm]; congr!)
      rw [hprob_step]
      rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hX hY
      have hp_sum_one :
          (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) +
          (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) = 1 := by
        have hposR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        rw [← add_div, ← Nat.cast_add, div_self hposR]
      rcases hX with rfl | ⟨hXB, hXA, hXG⟩ <;> rcases hY with rfl | ⟨hYB, hYA, hYG⟩
      · exact absurd rfl hXY
      · have hYA_disj : Disjoint Y A := disjoint_of_mem_components hYG hA_mem hYA
        have hYB_disj : Disjoint Y B := disjoint_of_mem_components hYG hB_mem hYB
        have hneY : Y.Nonempty := nonempty_of_mem_components hYG
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) (A ∪ B) Y) =
            permProb ν (fun π ↦ blockLeft π A Y) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          rw [Finset.union_comm]
          exact (moveBlockTo_blockLeft_union_iff
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hYG)
            hAB_disj.symm hYB_disj hYA_disj hneB hneA hneY).1
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) (A ∪ B) Y) =
            permProb ν (fun π ↦ blockLeft π B Y) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          exact (moveBlockTo_blockLeft_union_iff
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hYG)
            hAB_disj hYA_disj hYB_disj hneA hneB hneY).1
        rw [h1, h2, ih hA_mem hYG hYA.symm, ih hB_mem hYG hYB.symm]
        have hcard_union : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        have hcard_inter : (((A ∪ B) ×ˢ Y) ∩ leftOfSet s₀.2).card =
            ((A ×ˢ Y) ∩ leftOfSet s₀.2).card + ((B ×ˢ Y) ∩ leftOfSet s₀.2).card := by
          rw [Finset.union_product, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1' h2'
          rw [Finset.mem_inter, Finset.mem_product] at h1' h2'
          exact Finset.disjoint_left.mp hAB_disj h1'.1.1 h2'.1.1
        rw [hcard_union, hcard_inter]
        have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneA).ne'
        have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneB).ne'
        have hY_ne : (Y.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneY).ne'
        have hAB_neR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        push_cast; field_simp
      · have hXA_disj : Disjoint X A := disjoint_of_mem_components hXG hA_mem hXA
        have hXB_disj : Disjoint X B := disjoint_of_mem_components hXG hB_mem hXB
        have hneX : X.Nonempty := nonempty_of_mem_components hXG
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) X (A ∪ B)) =
            permProb ν (fun π ↦ blockLeft π X A) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          rw [Finset.union_comm]
          exact (moveBlockTo_blockLeft_union_iff
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hXG)
            hAB_disj.symm hXB_disj hXA_disj hneB hneA hneX).2
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) X (A ∪ B)) =
            permProb ν (fun π ↦ blockLeft π X B) := by
          refine permProb_congr_on_support fun π hπ ↦ ?_
          exact (moveBlockTo_blockLeft_union_iff
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
            (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hXG)
            hAB_disj hXA_disj hXB_disj hneA hneB hneX).2
        rw [h1, h2, ih hXG hA_mem hXA, ih hXG hB_mem hXB]
        have hcard_union : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        have hcard_inter : ((X ×ˢ (A ∪ B)) ∩ leftOfSet s₀.2).card =
            ((X ×ˢ A) ∩ leftOfSet s₀.2).card + ((X ×ˢ B) ∩ leftOfSet s₀.2).card := by
          rw [Finset.product_union, Finset.union_inter_distrib_right,
            Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1' h2'
          rw [Finset.mem_inter, Finset.mem_product] at h1' h2'
          exact Finset.disjoint_left.mp hAB_disj h1'.1.2 h2'.1.2
        rw [hcard_union, hcard_inter]
        have hA_ne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneA).ne'
        have hB_ne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneB).ne'
        have hX_ne : (X.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hneX).ne'
        have hAB_neR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        push_cast; field_simp
      · have hXA_disj : Disjoint X A := disjoint_of_mem_components hXG hA_mem hXA
        have hXB_disj : Disjoint X B := disjoint_of_mem_components hXG hB_mem hXB
        have hYA_disj : Disjoint Y A := disjoint_of_mem_components hYG hA_mem hYA
        have hYB_disj : Disjoint Y B := disjoint_of_mem_components hYG hB_mem hYB
        have h1 : permProb ν (fun π ↦ blockLeft (moveBlockTo π B A) X Y) =
            permProb ν (fun π ↦ blockLeft π X Y) :=
          permProb_congr_on_support fun π hπ ↦
            moveBlockTo_blockLeft_other_iff
              (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
              (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
              hAB_disj.symm hXB_disj hYB_disj hneB hneA
        have h2 : permProb ν (fun π ↦ blockLeft (moveBlockTo π A B) X Y) =
            permProb ν (fun π ↦ blockLeft π X Y) :=
          permProb_congr_on_support fun π hπ ↦
            moveBlockTo_blockLeft_other_iff
              (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hA_mem)
              (isMinLA_lineGraph_contiguous hG_line (hsupp_min π hπ) hB_mem)
              hAB_disj hXA_disj hYA_disj hneA hneB
        rw [h1, h2, ← add_mul, hp_sum_one, one_mul, ih hXG hYG hXY]
    · have hnoop : lineMergeStep G r = G := lineMergeStep_of_not_valid hval
      rw [hnoop] at hX hY
      have hbind : ν.bind (fun π ↦ randLinePermStep G π r) = ν := by
        have hstep : ∀ π, randLinePermStep G π r = PMF.pure π := fun π ↦ by
          rw [randLinePermStep, randLineMoveStep_of_not_valid hval, PMF.pure_bind,
            randLineRearrStep_of_not_valid hval]
        simp_rw [hstep, PMF.bind_pure]
      rw [hbind]
      exact ih hX hY hXY

/-! ### Lemma `lem:proba_direction` (`main.tex:800-807`) -/

/-- **Lemma `lem:proba_direction` (`main.tex:800-807`)**: for any connected component `C` of size
at least `2` in `G = lineGraphAfter ⊥ reqs` and any path ordering `L` of `C`,
`P[orientedAlong π L] = |pathPairs L ∩ L_{π₀}| / C(|C|, 2)`. -/
theorem proba_direction {n : ℕ} {s₀ : (lineProblem n).State}
    (hs₀ : (lineProblem n).ValidInit s₀) (reqs : List (Fin n × Fin n))
    {C : Finset (Fin n)} (hC : C ∈ components (lineGraphAfter s₀.1 reqs))
    (hcard : 2 ≤ C.card) {L : List (Fin n)}
    (hL : IsPathOrder (lineGraphAfter s₀.1 reqs) C L) :
    permProb (randLinePermDist s₀ reqs) (fun π ↦ orientedAlong π L) =
      ((pathPairs L ∩ leftOfSet s₀.2).card : ℝ) / ((C.card.choose 2 : ℕ) : ℝ) := by
  classical
  induction reqs using List.reverseRecOn generalizing C L with
  | nil =>
    have hs₀_bot : s₀.1 = ⊥ := hs₀
    rw [lineGraphAfter_nil, hs₀_bot] at hC
    obtain ⟨v, rfl⟩ := mem_components_iff.mp hC
    rw [compFinset_bot, Finset.card_singleton] at hcard
    omega
  | append_singleton rs r ih =>
    set G := lineGraphAfter s₀.1 rs
    set ν := randLinePermDist s₀ rs
    have hG_line : IsLineGraph G := isLineGraph_lineGraphAfter (hs₀ ▸ isLineGraph_bot) rs
    have hG_app : lineGraphAfter s₀.1 (rs ++ [r]) = lineMergeStep G r := by
      rw [lineGraphAfter_append, lineGraphAfter_cons, lineGraphAfter_nil]
    rw [hG_app] at hC hL
    rw [randLinePermDist_append_singleton hs₀ rs r]
    by_cases hval : IsValidLineMerge G r
    · set A := compFinset G r.1
      set B := compFinset G r.2
      have hA_mem : A ∈ components G := compFinset_mem_components G r.1
      have hB_mem : B ∈ components G := compFinset_mem_components G r.2
      have hAB_ne : A ≠ B := fun heq ↦ (isValidLineMerge_iff.mp hval).1 (compFinset_eq_iff.mp heq)
      have hAB_disj : Disjoint A B := disjoint_of_mem_components hA_mem hB_mem hAB_ne
      have hneA : A.Nonempty := ⟨r.1, self_mem_compFinset G r.1⟩
      have hneB : B.Nonempty := ⟨r.2, self_mem_compFinset G r.2⟩
      have hpos : 0 < A.card + B.card := Nat.add_pos_left (Finset.card_pos.mpr hneA) _
      have hsupp_min : ∀ π ∈ ν.support, IsMinLA G π := by
        intro π hπ
        rw [show ν = randLinePermDist s₀ rs from rfl, randLinePermDist,
          PMF.mem_support_map_iff] at hπ
        obtain ⟨s, hs, rfl⟩ := hπ
        obtain ⟨hsG, _, hs_min⟩ := randLine_runMemDist_support hs₀ rs s hs
        change s.1 = G at hsG; rwa [← hsG]
      have hcomps := (components_lineMergeStep hval).1
      rw [hcomps, Finset.mem_insert, Finset.mem_erase, Finset.mem_erase] at hC
      rcases hC with rfl | ⟨hCB, hCA, hCG⟩
      · -- Newly merged component `C = A ∪ B`: first prove for `L₀ = mergedPathOrder hG_line r`.
        have hL₀ := mergedPathOrder_isPathOrder hG_line hval
        obtain ⟨hL₀_nd, hL₀_mem, _, _⟩ := isPathOrder_iff.mp hL₀
        obtain ⟨hLA, _, _⟩ := pathOrderEndingAt_spec hG_line (isValidLineMerge_iff.mp hval).2.1
        obtain ⟨hLB, _, _⟩ := pathOrderStartingAt_spec hG_line (isValidLineMerge_iff.mp hval).2.2
        obtain ⟨hLA_nd, hLA_mem, _, _⟩ := isPathOrder_iff.mp hLA
        obtain ⟨hLB_nd, hLB_mem, _, _⟩ := isPathOrder_iff.mp hLB
        set L₀ := mergedPathOrder hG_line r
        set LA := pathOrderEndingAt hG_line r.1
        set LB := pathOrderStartingAt hG_line r.2
        have hL₀_fin : L₀.toFinset = A ∪ B := by ext x; simp [L₀, A, B, hL₀_mem]
        have hL₀_ne : L₀.toFinset.Nonempty :=
          hL₀_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hL₀_rev_fin : L₀.reverse.toFinset = A ∪ B := by ext x; simp [L₀, A, B, hL₀_mem]
        have hL₀_rev_ne : L₀.reverse.toFinset.Nonempty :=
          hL₀_rev_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hlen_L₀ : 2 ≤ L₀.length := by
          have : L₀.length = (A ∪ B).card := by
            rw [← hL₀_fin, List.toFinset_card_of_nodup hL₀_nd]
          change 2 ≤ (A ∪ B).card at hcard
          omega
        have hcard_u : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB_disj
        -- Conditional probability of `orientedAlong · L₀` given `π ∈ ν.support`:
        have hcond_L₀ : ∀ π ∈ ν.support,
            permProb (randLinePermStep G π r) (fun π' ↦ orientedAlong π' L₀) =
              ((if orientedAlong π LA then A.card.choose 2 else 0 : ℕ) +
               (if blockLeft π A B then A.card * B.card else 0 : ℕ) +
               (if orientedAlong π LB then B.card.choose 2 else 0 : ℕ) : ℝ) /
              (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by
          intro π hπ
          have hπ_min := hsupp_min π hπ
          have hA_c := isMinLA_lineGraph_contiguous hG_line hπ_min hA_mem
          have hB_c := isMinLA_lineGraph_contiguous hG_line hπ_min hB_mem
          have hrearr_L₀ : ∀ π_mid : Equiv.Perm (Fin n),
              IsMinLA G π_mid → IsContiguous π_mid (A ∪ B) →
              (orientedAlong π_mid LA ↔ orientedAlong π LA) →
              (orientedAlong π_mid LB ↔ orientedAlong π LB) →
              (blockLeft π_mid A B ↔ blockLeft π A B) →
              permProb (randLineRearrStep G π_mid r) (fun π' ↦ orientedAlong π' L₀) =
                ((if orientedAlong π LA then A.card.choose 2 else 0 : ℕ) +
                 (if blockLeft π A B then A.card * B.card else 0 : ℕ) +
                 (if orientedAlong π LB then B.card.choose 2 else 0 : ℕ) : ℝ) /
                (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by
            intro π_mid hmid_min hmid_c horA horB hblAB
            obtain ⟨hpos_r, hrearr_eq⟩ := randLineRearrStep_of_valid hG_line hval hmid_c
            have hdec := kendallDist_rearrange_decomp hG_line hval hmid_min hmid_c horA horB hblAB
            have hsum_c := kendallDist_rearrangeBlock_add_reverse hL₀_nd hL₀_ne (hL₀_fin ▸ hmid_c)
            rw [hL₀_fin] at hsum_c
            have hmin_both := rearrangeBlock_isMinLA_line hG_line hval hmid_min hmid_c
            have hor_fwd : orientedAlong (rearrangeBlock π_mid L₀) L₀ :=
              rearrangeBlock_orientedAlong hL₀_nd hL₀_ne
            have hor_bwd : ¬ orientedAlong (rearrangeBlock π_mid L₀.reverse) L₀ := by
              rw [← orientedAlong_reverse_iff (isLineGraph_lineMergeStep hG_line r) hmin_both.2 hL₀
                hlen_L₀]
              exact rearrangeBlock_orientedAlong (List.nodup_reverse.mpr hL₀_nd) hL₀_rev_ne
            rw [hrearr_eq, permProb_eq_sum_indicator, Cslib.Probability.PMF.sum_map_mul,
              Fintype.sum_bool]
            simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
            rw [show mergedPathOrder hG_line r = L₀ from rfl, ite_eq_left hor_fwd,
              ite_eq_right hor_bwd, mul_one, mul_zero, add_zero, add_comm, hsum_c, hdec.1]
            push_cast; rfl
          have hmid_BA_min := moveBlockTo_isMinLA_line_pre hG_line hπ_min hB_mem hA_mem hAB_ne.symm
          have hmid_AB_min := moveBlockTo_isMinLA_line_pre hG_line hπ_min hA_mem hB_mem hAB_ne
          have hmid_BA_c : IsContiguous (moveBlockTo π B A) (A ∪ B) := by
            rw [Finset.union_comm]
            exact moveBlockTo_isContiguous_union hB_c hA_c hAB_disj.symm hneB hneA
          have hmid_AB_c : IsContiguous (moveBlockTo π A B) (A ∪ B) :=
            moveBlockTo_isContiguous_union hA_c hB_c hAB_disj hneA hneB
          have hbl_BA : blockLeft (moveBlockTo π B A) A B ↔ blockLeft π A B := by
            constructor <;> intro h a ha b hb
            · by_contra hnot
              have hba : π b < π a := by
                rcases block_left_or_right hA_c hB_c hAB_disj with h1 | h1
                · exact absurd (h1 a ha b hb) hnot
                · exact h1 b hb a ha
              have hba' := (moveBlockTo_rel_XZ hB_c hA_c hAB_disj.symm hneB hneA hb ha).mpr hba
              exact lt_irrefl _ (lt_trans (h a ha b hb) hba')
            · by_contra hnot
              have hba' : moveBlockTo π B A b < moveBlockTo π B A a := by
                rcases block_left_or_right
                  (moveBlockTo_isContiguous_target hB_c hA_c hAB_disj.symm hneB hneA)
                  (moveBlockTo_isContiguous_self hB_c hA_c hAB_disj.symm hneB hneA)
                  hAB_disj with h1 | h1
                · exact absurd (h1 a ha b hb) hnot
                · exact h1 b hb a ha
              have hba := (moveBlockTo_rel_XZ hB_c hA_c hAB_disj.symm hneB hneA hb ha).mp hba'
              exact lt_irrefl _ (lt_trans (h a ha b hb) hba)
          have hbl_AB : blockLeft (moveBlockTo π A B) A B ↔ blockLeft π A B :=
            ⟨fun h a ha b hb ↦
                (moveBlockTo_rel_XZ hA_c hB_c hAB_disj hneA hneB ha hb).mp (h a ha b hb),
             fun h a ha b hb ↦
                (moveBlockTo_rel_XZ hA_c hB_c hAB_disj hneA hneB ha hb).mpr (h a ha b hb)⟩
          rw [randLinePermStep, permProb_bind, randLineMoveStep_of_valid hval,
            Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
          rw [show compFinset G r.1 = A from rfl, show compFinset G r.2 = B from rfl,
            hrearr_L₀ _ hmid_BA_min hmid_BA_c
              (moveBlockTo_orientedAlong_iff hG_line hπ_min hB_mem hA_mem hAB_ne.symm hA_mem hLA)
              (moveBlockTo_orientedAlong_iff hG_line hπ_min hB_mem hA_mem hAB_ne.symm hB_mem hLB)
              hbl_BA,
            hrearr_L₀ _ hmid_AB_min hmid_AB_c
              (moveBlockTo_orientedAlong_iff hG_line hπ_min hA_mem hB_mem hAB_ne hA_mem hLA)
              (moveBlockTo_orientedAlong_iff hG_line hπ_min hA_mem hB_mem hAB_ne hB_mem hLB)
              hbl_AB, ← add_mul]
          have hposR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
          have h1 : (A.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) +
              (B.card : ℝ) / ((A.card + B.card : ℕ) : ℝ) = 1 := by
            rw [← add_div, ← Nat.cast_add, div_self hposR]
          rw [h1, one_mul]
        -- Average `hcond_L₀` over `π ~ ν` to get the exact formula for `L₀`:
        have hprob_L₀ :
            permProb (ν.bind fun π ↦ randLinePermStep G π r) (fun π ↦ orientedAlong π L₀) =
            ((pathPairs L₀ ∩ leftOfSet s₀.2).card : ℝ) / (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by
          rw [permProb_bind]
          have hsum_eq :
              (∑ π : Equiv.Perm (Fin n),
                (ν π).toReal * permProb (randLinePermStep G π r) (fun π' ↦ orientedAlong π' L₀)) =
              ((A.card.choose 2 : ℝ) * permProb ν (fun π ↦ orientedAlong π LA) +
               ((A.card * B.card : ℕ) : ℝ) * permProb ν (fun π ↦ blockLeft π A B) +
               (B.card.choose 2 : ℝ) * permProb ν (fun π ↦ orientedAlong π LB)) /
              (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by
            have h1 : ∀ π : Equiv.Perm (Fin n),
                (ν π).toReal * permProb (randLinePermStep G π r) (fun π' ↦ orientedAlong π' L₀) =
                (((ν π).toReal * (if orientedAlong π LA then (1 : ℝ) else 0)) *
                    (A.card.choose 2 : ℝ) +
                 ((ν π).toReal * (if blockLeft π A B then (1 : ℝ) else 0)) *
                    ((A.card * B.card : ℕ) : ℝ) +
                 ((ν π).toReal * (if orientedAlong π LB then (1 : ℝ) else 0)) *
                    (B.card.choose 2 : ℝ)) /
                (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by
              intro π
              by_cases hπ : π ∈ ν.support
              · rw [hcond_L₀ π hπ]
                have hmul_ite : ∀ {p : Prop} [Decidable p] (c : ℕ) (w : ℝ),
                    w * ((if p then c else 0 : ℕ) : ℝ) =
                      (w * if p then (1 : ℝ) else 0) * (c : ℝ) := by
                  intro p _ c w
                  by_cases h : p
                  · rw [ite_eq_left h, ite_eq_left h, mul_one]
                  · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, mul_zero, zero_mul]
                rw [mul_div_assoc', mul_add, mul_add, hmul_ite, hmul_ite, hmul_ite]
              · have hz : (ν π).toReal = 0 := by rw [(PMF.apply_eq_zero_iff ν π).mpr hπ]; simp
                simp [hz]
            simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul]
            rw [permProb_eq_sum_indicator, permProb_eq_sum_indicator, permProb_eq_sum_indicator]
            have hconv : ∀ (P : Equiv.Perm (Fin n) → Prop) (d₁ d₂ : ∀ π, Decidable (P π)),
                (∑ π : Equiv.Perm (Fin n), (ν π).toReal * @ite ℝ (P π) (d₁ π) 1 0) =
                  ∑ π : Equiv.Perm (Fin n), (ν π).toReal * @ite ℝ (P π) (d₂ π) 1 0 :=
              fun _ _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by congr!
            congr 1
            rw [mul_comm (A.card.choose 2 : ℝ), mul_comm ((A.card * B.card : ℕ) : ℝ),
              mul_comm (B.card.choose 2 : ℝ)]
            have h1' : (∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                (if orientedAlong π LA then (1 : ℝ) else 0)) =
                ∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                  (@ite ℝ (orientedAlong π LA) (Classical.propDecidable _) 1 0) := hconv _ _ _
            have h2' : (∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                (if blockLeft π A B then (1 : ℝ) else 0)) =
                ∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                  (@ite ℝ (blockLeft π A B) (Classical.propDecidable _) 1 0) := hconv _ _ _
            have h3' : (∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                (if orientedAlong π LB then (1 : ℝ) else 0)) =
                ∑ π : Equiv.Perm (Fin n), (ν π).toReal *
                  (@ite ℝ (orientedAlong π LB) (Classical.propDecidable _) 1 0) := hconv _ _ _
            congr!
          rw [hsum_eq]
          have htermA : (A.card.choose 2 : ℝ) * permProb ν (fun π ↦ orientedAlong π LA) =
              ((pathPairs LA ∩ leftOfSet s₀.2).card : ℝ) := by
            by_cases hA2 : 2 ≤ A.card
            · rw [ih hA_mem hA2 hLA]
              have hposA : ((A.card.choose 2 : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos hA2).ne'
              exact mul_div_cancel₀ _ hposA
            · have hA1 : A.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hcardA : (pathPairs LA ∩ leftOfSet s₀.2).card = 0 := by
                have hle : (pathPairs LA ∩ leftOfSet s₀.2).card ≤ (pathPairs LA).card :=
                  Finset.card_le_card Finset.inter_subset_left
                rw [card_pathPairs hLA_nd hLA_mem, hA1] at hle; omega
              simp [hA1, hcardA]
          have htermB : (B.card.choose 2 : ℝ) * permProb ν (fun π ↦ orientedAlong π LB) =
              ((pathPairs LB ∩ leftOfSet s₀.2).card : ℝ) := by
            by_cases hB2 : 2 ≤ B.card
            · rw [ih hB_mem hB2 hLB]
              have hposB : ((B.card.choose 2 : ℕ) : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.choose_pos hB2).ne'
              exact mul_div_cancel₀ _ hposB
            · have hB1 : B.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hcardB : (pathPairs LB ∩ leftOfSet s₀.2).card = 0 := by
                have hle : (pathPairs LB ∩ leftOfSet s₀.2).card ≤ (pathPairs LB).card :=
                  Finset.card_le_card Finset.inter_subset_left
                rw [card_pathPairs hLB_nd hLB_mem, hB1] at hle; omega
              simp [hB1, hcardB]
          have htermAB : ((A.card * B.card : ℕ) : ℝ) * permProb ν (fun π ↦ blockLeft π A B) =
              (((A ×ˢ B) ∩ leftOfSet s₀.2).card : ℝ) := by
            rw [proba_left_or_right_line hs₀ rs hA_mem hB_mem hAB_ne]
            have hposAB : ((A.card * B.card : ℕ) : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.mul_pos (Finset.card_pos.mpr hneA)
                (Finset.card_pos.mpr hneB)).ne'
            exact mul_div_cancel₀ _ hposAB
          rw [htermA, htermB, htermAB]
          congr 1
          have hpp : pathPairs L₀ = pathPairs LA ∪ (A ×ˢ B) ∪ pathPairs LB := by
            rw [show L₀ = LA ++ LB from mergedPathOrder_eq hG_line r]
            exact pathPairs_append hLA_nd hLB_nd hLA_mem hLB_mem hAB_disj
          have hdisj1 : Disjoint (pathPairs LA) (A ×ˢ B) := by
            rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
            rw [mem_pathPairs] at h1; rw [Finset.mem_product] at h2
            exact Finset.disjoint_left.mp hAB_disj ((hLA_mem v).mp h1.2.1) h2.2
          have hdisj2 : Disjoint (pathPairs LA ∪ (A ×ˢ B)) (pathPairs LB) := by
            rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
            rw [mem_pathPairs] at h2
            rcases Finset.mem_union.mp h1 with h | h
            · rw [mem_pathPairs] at h
              exact Finset.disjoint_left.mp hAB_disj ((hLA_mem u).mp h.1) ((hLB_mem u).mp h2.1)
            · rw [Finset.mem_product] at h
              exact Finset.disjoint_left.mp hAB_disj h.1 ((hLB_mem u).mp h2.1)
          have hcard_all : (pathPairs L₀ ∩ leftOfSet s₀.2).card =
              (pathPairs LA ∩ leftOfSet s₀.2).card + ((A ×ˢ B) ∩ leftOfSet s₀.2).card +
              (pathPairs LB ∩ leftOfSet s₀.2).card := by
            rw [hpp, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.card_union_of_disjoint (hdisj2.mono
                (by rw [← Finset.union_inter_distrib_right]; exact Finset.inter_subset_left)
                Finset.inter_subset_left),
              Finset.card_union_of_disjoint (hdisj1.mono Finset.inter_subset_left
                Finset.inter_subset_left)]
          rw [hcard_all]; push_cast; rfl
        -- Conclude for arbitrary `L` (either `L = L₀` or `L = L₀.reverse`):
        have hC_mem' : A ∪ B ∈ components (lineMergeStep G r) := by
          rw [hcomps]; exact Finset.mem_insert_self ..
        rcases isPathOrder_eq_or_reverse hC_mem' hL₀ hL with rfl | rfl
        · exact hprob_L₀
        · have hsupp_next : ∀ π ∈ (ν.bind fun π ↦ randLinePermStep G π r).support,
              IsMinLA (lineMergeStep G r) π := by
            intro π hπ
            rw [← randLinePermDist_append_singleton hs₀ rs r, randLinePermDist,
              PMF.mem_support_map_iff] at hπ
            obtain ⟨s, hs, rfl⟩ := hπ
            obtain ⟨hsG, _, hs_min⟩ := randLine_runMemDist_support hs₀ (rs ++ [r]) s hs
            rw [hG_app] at hsG; rwa [← hsG]
          have hcongr : permProb (ν.bind fun π ↦ randLinePermStep G π r)
              (fun π ↦ orientedAlong π L₀.reverse) =
              permProb (ν.bind fun π ↦ randLinePermStep G π r)
                (fun π ↦ ¬ orientedAlong π L₀) :=
            permProb_congr_on_support fun π hπ ↦
              orientedAlong_reverse_iff (isLineGraph_lineMergeStep hG_line r)
                (hsupp_next π hπ) hL₀ hlen_L₀
          rw [hcongr, permProb_not, hprob_L₀]
          have hsum_card : (pathPairs L₀ ∩ leftOfSet s₀.2).card +
              (pathPairs L₀.reverse ∩ leftOfSet s₀.2).card = (A ∪ B).card.choose 2 := by
            have hL₀_mem' : ∀ x, x ∈ L₀ ↔ x ∈ A ∪ B := hL₀_mem
            have hdisj : Disjoint (pathPairs L₀ ∩ leftOfSet s₀.2)
                (pathPairs L₀.reverse ∩ leftOfSet s₀.2) :=
              (disjoint_pathPairs_reverse hL₀_nd).mono Finset.inter_subset_left
                Finset.inter_subset_left
            rw [← Finset.card_union_of_disjoint hdisj, ← Finset.union_inter_distrib_right,
              pathPairs_union_reverse hL₀_nd hL₀_mem']
            have h2 : 2 * (((A ∪ B) ×ˢ (A ∪ B)).filter (fun p ↦ p.1 ≠ p.2) ∩
                leftOfSet s₀.2).card =
                (((A ∪ B) ×ˢ (A ∪ B)).filter fun p ↦ p.1 ≠ p.2).card := by
              set Q := (((A ∪ B) ×ˢ (A ∪ B)).filter fun p ↦ p.1 ≠ p.2) ∩ leftOfSet s₀.2
              have hdQ : Disjoint Q (Q.image Prod.swap) := by
                rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h1 h2
                rw [Finset.mem_image] at h2; obtain ⟨⟨a, b⟩, hab, heq⟩ := h2
                rw [Prod.swap_prod_mk, Prod.mk.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
                exact lt_irrefl _ (lt_trans (mem_leftOfSet.mp (Finset.mem_inter.mp h1).2)
                  (mem_leftOfSet.mp (Finset.mem_inter.mp hab).2))
              have huQ : Q ∪ Q.image Prod.swap = ((A ∪ B) ×ˢ (A ∪ B)).filter fun p ↦ p.1 ≠ p.2 := by
                ext ⟨u, v⟩
                simp only [Q, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
                  Finset.mem_product, mem_leftOfSet, Finset.mem_image, Prod.exists,
                  Prod.swap_prod_mk, Prod.mk.injEq]
                constructor
                · rintro (⟨h, _⟩ | ⟨a, b, ⟨⟨⟨ha, hb⟩, hne⟩, _⟩, rfl, rfl⟩)
                  · exact h
                  · exact ⟨⟨hb, ha⟩, hne.symm⟩
                · rintro ⟨⟨hu, hv⟩, hne⟩
                  rcases lt_or_gt_of_ne (fun h ↦ hne (s₀.2.injective h)) with hlt | hgt
                  · exact Or.inl ⟨⟨⟨hu, hv⟩, hne⟩, hlt⟩
                  · exact Or.inr ⟨v, u, ⟨⟨⟨hv, hu⟩, hne.symm⟩, hgt⟩, rfl, rfl⟩
              rw [← huQ, Finset.card_union_of_disjoint hdQ,
                Finset.card_image_of_injective _ Prod.swap_injective, two_mul]
            have h3 : 2 * (A ∪ B).card.choose 2 =
                (((A ∪ B) ×ˢ (A ∪ B)).filter fun p ↦ p.1 ≠ p.2).card := by
              rw [← pathPairs_union_reverse hL₀_nd hL₀_mem',
                Finset.card_union_of_disjoint (disjoint_pathPairs_reverse hL₀_nd),
                card_pathPairs hL₀_nd hL₀_mem',
                card_pathPairs (List.nodup_reverse.mpr hL₀_nd) (C := A ∪ B)
                  (fun x ↦ by simp [hL₀_mem']), two_mul]
            omega
          have hpos_ch : (((A ∪ B).card.choose 2 : ℕ) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos hcard).ne'
          have hsum_r : ((pathPairs L₀ ∩ leftOfSet s₀.2).card : ℝ) +
              ((pathPairs L₀.reverse ∩ leftOfSet s₀.2).card : ℝ) =
              (((A ∪ B).card.choose 2 : ℕ) : ℝ) := by exact_mod_cast hsum_card
          rw [eq_div_iff hpos_ch, sub_mul, one_mul, div_mul_cancel₀ _ hpos_ch]
          linarith
      · -- Untouched component `C ∈ components G \ {A, B}`: orientation preserved!
        have hCA_disj : Disjoint C A := disjoint_of_mem_components hCG hA_mem hCA
        have hCB_disj : Disjoint C B := disjoint_of_mem_components hCG hB_mem hCB
        have hL_G : IsPathOrder G C L := by
          obtain ⟨hnd, hmem, hadj, honly⟩ := isPathOrder_iff.mp hL
          rw [isPathOrder_iff]
          refine ⟨hnd, hmem, fun i hi ↦ ?_,
            fun u hu v hv huv ↦ honly u hu v hv (le_lineMergeStep G r huv)⟩
          have hstep := hadj i hi
          rw [adj_lineMergeStep_iff hval] at hstep
          rcases hstep with h | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h
          · exact absurd (self_mem_compFinset G r.1) (Finset.disjoint_left.mp hCA_disj
              (h1 ▸ (hmem _).mp (List.getElem_mem (by omega))))
          · exact absurd (self_mem_compFinset G r.2) (Finset.disjoint_left.mp hCB_disj
              (h1 ▸ (hmem _).mp (List.getElem_mem (by omega))))
        have hL₀ := mergedPathOrder_isPathOrder hG_line hval
        obtain ⟨hL₀_nd, hL₀_mem, _, _⟩ := isPathOrder_iff.mp hL₀
        set L₀ := mergedPathOrder hG_line r
        have hL₀_fin : L₀.toFinset = A ∪ B := by ext x; simp [L₀, A, B, hL₀_mem]
        have hL₀_ne : L₀.toFinset.Nonempty :=
          hL₀_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hL₀_rev_fin : L₀.reverse.toFinset = A ∪ B := by ext x; simp [L₀, A, B, hL₀_mem]
        have hL₀_rev_ne : L₀.reverse.toFinset.Nonempty :=
          hL₀_rev_fin ▸ ⟨r.1, Finset.mem_union_left _ (self_mem_compFinset G r.1)⟩
        have hrearr_C : ∀ π_mid : Equiv.Perm (Fin n), IsContiguous π_mid (A ∪ B) →
            permProb (randLineRearrStep G π_mid r) (fun π' ↦ orientedAlong π' L) =
              if orientedAlong π_mid L then (1 : ℝ) else 0 := by
          intro π_mid hmid_c
          obtain ⟨hpos_r, hrearr_eq⟩ := randLineRearrStep_of_valid hG_line hval hmid_c
          have hC_notL : ∀ x ∈ L, x ∉ L₀ := fun x hx hx0 ↦ by
            have hxC : x ∈ C := ((isPathOrder_iff.mp hL_G).2.1 x).mp hx
            rcases Finset.mem_union.mp ((hL₀_mem x).mp hx0) with h | h
            · exact Finset.disjoint_left.mp hCA_disj hxC h
            · exact Finset.disjoint_left.mp hCB_disj hxC h
          have hfwd : orientedAlong (rearrangeBlock π_mid L₀) L ↔ orientedAlong π_mid L := by
            constructor <;> intro h i j hi hj hij
            · exact (rearrangeBlock_lt_outside hL₀_nd hL₀_ne (hC_notL _ (List.getElem_mem hi))
                (hC_notL _ (List.getElem_mem hj))).mp (h i j hi hj hij)
            · exact (rearrangeBlock_lt_outside hL₀_nd hL₀_ne (hC_notL _ (List.getElem_mem hi))
                (hC_notL _ (List.getElem_mem hj))).mpr (h i j hi hj hij)
          have hbwd :
              orientedAlong (rearrangeBlock π_mid L₀.reverse) L ↔ orientedAlong π_mid L := by
            constructor <;> intro h i j hi hj hij
            · exact (rearrangeBlock_lt_outside (List.nodup_reverse.mpr hL₀_nd) hL₀_rev_ne
                (by simpa using hC_notL _ (List.getElem_mem hi))
                (by simpa using hC_notL _ (List.getElem_mem hj))).mp (h i j hi hj hij)
            · exact (rearrangeBlock_lt_outside (List.nodup_reverse.mpr hL₀_nd) hL₀_rev_ne
                (by simpa using hC_notL _ (List.getElem_mem hi))
                (by simpa using hC_notL _ (List.getElem_mem hj))).mpr (h i j hi hj hij)
          rw [hrearr_eq, permProb_eq_sum_indicator, Cslib.Probability.PMF.sum_map_mul,
            Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
          rw [show mergedPathOrder hG_line r = L₀ from rfl]
          simp only [hfwd, hbwd]
          have hposR : (((kendallDist π_mid (rearrangeBlock π_mid L₀.reverse) +
              kendallDist π_mid (rearrangeBlock π_mid L₀) : ℕ) : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_r)
          by_cases hor : orientedAlong π_mid L
          · rw [ite_eq_left hor, mul_one, mul_one, ← add_div, ← Nat.cast_add, div_self hposR]
          · rw [ite_eq_right hor]; ring
        have hstep_C : ∀ π ∈ ν.support,
            permProb (randLinePermStep G π r) (fun π' ↦ orientedAlong π' L) =
              if orientedAlong π L then (1 : ℝ) else 0 := by
          intro π hπ
          have hπ_min := hsupp_min π hπ
          have hA_c := isMinLA_lineGraph_contiguous hG_line hπ_min hA_mem
          have hB_c := isMinLA_lineGraph_contiguous hG_line hπ_min hB_mem
          have hc_BA : IsContiguous (moveBlockTo π B A) (A ∪ B) := by
            rw [Finset.union_comm]
            exact moveBlockTo_isContiguous_union hB_c hA_c hAB_disj.symm hneB hneA
          have hc_AB : IsContiguous (moveBlockTo π A B) (A ∪ B) :=
            moveBlockTo_isContiguous_union hA_c hB_c hAB_disj hneA hneB
          rw [randLinePermStep, permProb_bind, randLineMoveStep_of_valid hval,
            Cslib.Probability.PMF.sum_map_mul, Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true, coinPMF_true_toReal, coinPMF_false_toReal]
          rw [show compFinset G r.1 = A from rfl, show compFinset G r.2 = B from rfl,
            hrearr_C _ hc_BA, hrearr_C _ hc_AB]
          simp only [
            moveBlockTo_orientedAlong_iff hG_line hπ_min hB_mem hA_mem hAB_ne.symm hCG hL_G,
            moveBlockTo_orientedAlong_iff hG_line hπ_min hA_mem hB_mem hAB_ne hCG hL_G]
          have hposR : ((A.card + B.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
          by_cases hor : orientedAlong π L
          · rw [ite_eq_left hor, mul_one, mul_one, ← add_div, ← Nat.cast_add, div_self hposR]
          · rw [ite_eq_right hor]; ring
        rw [permProb_bind]
        have hsame : (∑ π : Equiv.Perm (Fin n),
              (ν π).toReal * permProb (randLinePermStep G π r) (fun π' ↦ orientedAlong π' L)) =
            permProb ν (fun π ↦ orientedAlong π L) := by
          rw [permProb_eq_sum_indicator]
          refine Finset.sum_congr rfl fun π _ ↦ ?_
          by_cases hπ : π ∈ ν.support
          · rw [hstep_C π hπ]
          · have hz : (ν π).toReal = 0 := by rw [(PMF.apply_eq_zero_iff ν π).mpr hπ]; simp
            simp [hz]
        rw [hsame]
        exact ih hCG hcard hL_G
    · have hnoop : lineMergeStep G r = G := lineMergeStep_of_not_valid hval
      rw [hnoop] at hC hL
      have hbind : ν.bind (fun π ↦ randLinePermStep G π r) = ν := by
        have hstep : ∀ π, randLinePermStep G π r = PMF.pure π := fun π ↦ by
          rw [randLinePermStep, randLineMoveStep_of_not_valid hval, PMF.pure_bind,
            randLineRearrStep_of_not_valid hval]
        simp_rw [hstep, PMF.bind_pure]
      rw [hbind]
      exact ih hC hcard hL

end Papers.arxiv_2405_15963
