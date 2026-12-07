module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Grace Wisdom, "Leaky
   forcing and resilience of Cartesian products of $K_n$", arXiv:2411.03178v1,
   https://arxiv.org/abs/2411.03178v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LeakyForcing.DirectProduct
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge

import Papers.arxiv_2411_03178.CompleteProducts
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Resilience of Products $K_n \mathbin{\square} H$ and $K_n \times H$

Negative resolution of universal $1$-resilience for products with $K_n$ (`3 ≤ n`) under both
the Cartesian box product ($K_3 \mathbin{\square} P_3$) and the direct product
($K_3 \times \mathrm{paw}$ using `SimpleGraph.pawGraph`), formalized under standard Lean axioms
from Rebekah Herrman and Grace Wisdom, *Leaky forcing and resilience of Cartesian products of $K_n$*
(`arXiv:2411.03178v1`).

## Main declarations

- **Cartesian box product $K_3 \mathbin{\square} P_3$**:
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_three_boxProd_path_three`,
  `Papers.arxiv_2411_03178.four_le_leakyForcingNumber_one_complete_three_boxProd_path_three`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_three_boxProd_path_three_gt`, and
  `Papers.arxiv_2411_03178.not_isLeakyResilient_one_complete_three_boxProd_path_three`.
- **Direct product $K_3 \times \mathrm{paw}$**:
  `Papers.arxiv_2411_03178.DirectProductCompleteOneResilientQuestion`,
  `Papers.arxiv_2411_03178.not_directProductCompleteOneResilientQuestion_iff`,
  `Papers.arxiv_2411_03178.zeroForcingNumber_complete_three_tensor_pawGraph`,
  `Papers.arxiv_2411_03178.six_le_leakyForcingNumber_one_complete_three_tensor_pawGraph`,
  `Papers.arxiv_2411_03178.leakyForcingNumber_one_complete_three_tensor_pawGraph`,
  `Papers.arxiv_2411_03178.not_isLeakyResilient_one_complete_three_tensor_pawGraph`,
  `Papers.arxiv_2411_03178.not_directProductCompleteOneResilientQuestion`, and
  `Papers.arxiv_2411_03178.exists_connected_complete_three_tensor_not_isLeakyResilient_one`.

## Source correspondence

Corresponds to `LeakyForcing.tex`:
- Section 3 (Conclusion): Universal $1$-resilience question for products $K_n \times H$ (`3 ≤ n`).

## Formalization Notes

None in the universal $1$-resilience counterexamples formalized in this module.
-/

public section

namespace Papers.arxiv_2411_03178

open PaperLib.SimpleGraph

/-! ### 1. Shared Finite Helpers -/

section Helpers

private def checkForcingSeqAux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : List (V × V) → Bool
  | [] => true
  | (u, v) :: M =>
    decide (u ∈ C ∧ v ∉ C ∧ G.Adj u v ∧
      (Finset.univ.filter fun w ↦ G.Adj u w ∧ w ∉ C) = {v}) &&
    checkForcingSeqAux G (insert v C) M

private lemma isForcingSeq_of_checkForcingSeqAux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    ∀ (M : List (V × V)) (C : Finset V),
      checkForcingSeqAux G C M = true → G.IsForcingSeq (C : Set V) M
  | [], C, _ => G.isForcingSeq_nil (C : Set V)
  | (u, v) :: M, C, h => by
    simp only [checkForcingSeqAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨huC, hvC, hadj, hfilt⟩, htail⟩
    have ih := isForcingSeq_of_checkForcingSeqAux M (insert v C) htail
    rw [SimpleGraph.isForcingSeq_iff]; intro i
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, SimpleGraph.forcingPrefix_zero]
      refine (G.zeroForces_iff _ _ _).mpr ⟨huC, hvC, hadj, fun w haw hwC ↦ ?_⟩
      have hwmem : w ∈ Finset.univ.filter fun z ↦ G.Adj u z ∧ z ∉ C :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, haw, hwC⟩
      rw [hfilt, Finset.mem_singleton] at hwmem
      exact hwmem
    | succ j =>
      have hpref : SimpleGraph.forcingPrefix (C : Set V) ((u, v) :: M) (j.1 + 1) =
          SimpleGraph.forcingPrefix (↑(insert v C) : Set V) M j.1 := by
        ext x
        simp only [SimpleGraph.mem_forcingPrefix, List.take_succ_cons, List.map_cons,
          List.mem_cons, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]; tauto
      change G.ZeroForces (SimpleGraph.forcingPrefix (C : Set V) ((u, v) :: M) (j.1 + 1))
        M[j.1].1 M[j.1].2
      rw [hpref]; exact (G.isForcingSeq_iff _ _).mp ih j

private lemma checkForcingSeqAux_isOriginatingForce {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (C : Finset V) (M : List (V × V))
    (hchk : checkForcingSeqAux G C M = true) {u v : V} (hmem : (u, v) ∈ M) :
    IsOriginatingForce G (C : Set V) u v :=
  ⟨M, isForcingSeq_of_checkForcingSeqAux M C hchk, hmem⟩

private def stepFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L C : Finset V) : Finset V :=
  C ∪ Finset.univ.filter fun v ↦
    ∃ u ∈ C, u ∉ L ∧ v ∉ C ∧ G.Adj u v ∧ ∀ w : V, G.Adj u w → w ∉ C → w = v

private lemma coe_stepFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L C : Finset V) :
    (stepFinset G L C : Set V) = leakyForcingStep G (L : Set V) (C : Set V) := by
  ext v
  simp only [stepFinset, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, mem_leakyForcingStep,
    leakyForces_iff, SimpleGraph.zeroForces_iff]
  tauto

private lemma not_isLeakyForcingSet_of_stepFinset_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} {L B : Finset V} (hL : L.card ≤ ℓ)
    (hfix : stepFinset G L ((stepFinset G L)^[2] B) = (stepFinset G L)^[2] B)
    (hne : (stepFinset G L)^[2] B ≠ Finset.univ) :
    ¬ IsLeakyForcingSet G ℓ (B : Set V) := by
  intro hB
  let C := (stepFinset G L)^[2] B
  have hsub : (B : Set V) ⊆ (C : Set V) :=
    Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left)
  have hfix' : leakyForcingStep G (L : Set V) (C : Set V) = (C : Set V) := by
    rw [← coe_stepFinset, hfix]
  have hne' : (C : Set V) ≠ Set.univ := fun hu ↦
    hne (Finset.coe_injective (by dsimp [C] at hu; simpa using hu))
  exact hne' (Set.eq_univ_of_univ_subset
    (hB (L : Set V) L.finite_toSet (by simpa [Set.ncard_coe_finset] using hL) ▸
      leakyForcingClosure_le_of_leakyForcingStep_eq hsub hfix'))

end Helpers

/-! ### 2. Resilience of Products $K_n \mathbin{\square} H$ and $K_n \times H$ -/

section ProductResilienceQuestions

private def boxK3P3AdjBool (x y : Fin 3 × Fin 3) : Bool :=
  (x.1 == y.1 && (x.2.val + 1 == y.2.val || y.2.val + 1 == x.2.val)) ||
  (x.1 != y.1 && x.2 == y.2)

private lemma boxK3P3AdjBool_eq (x y : Fin 3 × Fin 3) :
    boxK3P3AdjBool x y = true ↔
      ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3).Adj x y := by
  simp only [boxK3P3AdjBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    SimpleGraph.boxProd_adj, SimpleGraph.top_adj, SimpleGraph.pathGraph_adj]; tauto

private lemma path3_swap_adj (a b : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj (Equiv.swap (0 : Fin 3) 2 a) (Equiv.swap (0 : Fin 3) 2 b) ↔
      (SimpleGraph.pathGraph 3).Adj a b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma k3p3_normalize_has_zero_col {B : Set (Fin 3 × Fin 3)} (hB : B.Nonempty) :
    ∃ (e : ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3) ≃g
      ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3)) (c : Bool),
      (0, if c then (0 : Fin 3) else 1) ∈ e '' B := by
  let G := (⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3
  obtain ⟨⟨r, c⟩, hrc⟩ := hB
  let e1 : G ≃g G :=
    { toEquiv := Equiv.prodCongr (Equiv.swap r 0) (Equiv.refl _)
      map_rel_iff' := by
        intro ⟨a1, a2⟩ ⟨b1, b2⟩
        simp [G, SimpleGraph.boxProd_adj, (Equiv.swap r 0).injective.eq_iff] }
  have he1 : (0, c) ∈ e1 '' B := ⟨(r, c), hrc, Prod.ext (by simp [e1]) rfl⟩
  fin_cases c
  · exact ⟨e1, true, he1⟩
  · exact ⟨e1, false, he1⟩
  · let e2 : G ≃g G :=
      { toEquiv := Equiv.prodCongr (Equiv.refl _) (Equiv.swap (0 : Fin 3) 2)
        map_rel_iff' := by
          intro ⟨a1, a2⟩ ⟨b1, b2⟩
          simp [G, SimpleGraph.boxProd_adj, path3_swap_adj] }
    refine ⟨e1.trans e2, true, ⟨(r, 2), hrc, Prod.ext (by simp [e1, e2]) (by simp [e1, e2])⟩⟩

private lemma k3p3_subset_pair_of_ncard_le_two {e : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3)}
    {B : Set (Fin 3 × Fin 3)} (hcard : B.ncard ≤ 2) {a₀ : Fin 3 × Fin 3} (ha₀ : a₀ ∈ e '' B) :
    ∃ b : Fin 3 × Fin 3, e '' B ⊆ ({a₀, b} : Finset (Fin 3 × Fin 3)) := by
  by_cases h2 : ∃ b ∈ e '' B, b ≠ a₀
  · obtain ⟨b, hb, hba⟩ := h2
    refine ⟨b, fun z hz ↦ by_contra fun hnz ↦ ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hnz
    have h3 : ({a₀, b, z} : Set (Fin 3 × Fin 3)) ⊆ e '' B :=
      Set.insert_subset ha₀ (Set.insert_subset hb (Set.singleton_subset_iff.mpr hz))
    have hnc : ({a₀, b, z} : Set (Fin 3 × Fin 3)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem
          (by rintro (rfl | rfl) <;> first | exact hba rfl | exact hnz.1 rfl) (Set.toFinite _),
        Set.ncard_pair (ne_comm.mp hnz.2)]
    have hle := Set.ncard_le_ncard h3 (Set.toFinite (e '' B))
    rw [Set.ncard_image_of_injective _ e.injective] at hle; omega
  · push Not at h2; exact ⟨a₀, fun z hz ↦ by simp [h2 z hz]⟩

private lemma k3p3_subset_triple_of_ncard_le_three {e : (Fin 3 × Fin 3) ≃ (Fin 3 × Fin 3)}
    {B : Set (Fin 3 × Fin 3)} (hcard : B.ncard ≤ 3) {a₀ : Fin 3 × Fin 3} (ha₀ : a₀ ∈ e '' B) :
    ∃ b d : Fin 3 × Fin 3, e '' B ⊆ ({a₀, b, d} : Finset (Fin 3 × Fin 3)) := by
  by_cases h2 : ∃ b ∈ e '' B, b ≠ a₀
  · obtain ⟨b, hb, hba⟩ := h2
    by_cases h3 : ∃ d ∈ e '' B, d ≠ a₀ ∧ d ≠ b
    · obtain ⟨d, hd, hda, hdb⟩ := h3
      refine ⟨b, d, fun z hz ↦ by_contra fun hnz ↦ ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at hnz
      have h4 : ({a₀, b, d, z} : Set (Fin 3 × Fin 3)) ⊆ e '' B :=
        Set.insert_subset ha₀ (Set.insert_subset hb (Set.insert_subset hd
          (Set.singleton_subset_iff.mpr hz)))
      have hnc : ({a₀, b, d, z} : Set (Fin 3 × Fin 3)).ncard = 4 := by
        rw [Set.ncard_insert_of_notMem
            (by rintro (rfl | rfl | rfl) <;> first | exact hba rfl | exact hda rfl |
              exact hnz.1 rfl) (Set.toFinite _),
          Set.ncard_insert_of_notMem
            (by rintro (rfl | rfl) <;> first | exact hdb rfl | exact hnz.2.1 rfl)
            (Set.toFinite _),
          Set.ncard_pair (ne_comm.mp hnz.2.2)]
      have hle := Set.ncard_le_ncard h4 (Set.toFinite (e '' B))
      rw [Set.ncard_image_of_injective _ e.injective] at hle; omega
    · push Not at h3; refine ⟨b, b, fun z hz ↦ ?_⟩
      by_cases hza : z = a₀
      · simp [hza]
      · simp [h3 z hz hza]
  · push Not at h2; exact ⟨a₀, a₀, fun z hz ↦ by simp [h2 z hz]⟩

/-- Exact zero forcing number of the Cartesian box product $K_3 \mathbin{\square} P_3$:
$Z_{(0)}(K_3 \mathbin{\square} P_3) = 3$. -/
theorem zeroForcingNumber_complete_three_boxProd_path_three :
    ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3).zeroForcingNumber = 3 := by
  let G := (⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3
  let dec : DecidableRel G.Adj := fun a b ↦ decidable_of_iff (boxK3P3AdjBool a b = true)
    (boxK3P3AdjBool_eq a b)
  let C : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 0), (2, 0)}
  let M : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
    [((0, 0), (0, 1)), ((1, 0), (1, 1)), ((2, 0), (2, 1)),
      ((0, 1), (0, 2)), ((1, 1), (1, 2)), ((2, 1), (2, 2))]
  have hM : @checkForcingSeqAux _ _ _ G dec C M = true := by decide
  have hzf : G.IsZeroForcingSet (C : Set (Fin 3 × Fin 3)) := by
    refine SimpleGraph.isZeroForcingSet_of_isForcingSeq
      (@isForcingSeq_of_checkForcingSeqAux _ _ _ G dec M C hM) ?_
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [C, M]
  refine le_antisymm ?_ (G.le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_)
  · have h := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
    rw [Set.ncard_coe_finset] at h; exact h.trans_eq (by decide)
  · by_contra hlt; have hB2 : B.ncard ≤ 2 := by omega
    have hdec : ∀ (c : Bool) (b : Fin 3 × Fin 3),
        let S : Finset (Fin 3 × Fin 3) := {(0, if c then 0 else 1), b}
        @stepFinset _ _ _ G dec ∅ ((@stepFinset _ _ _ G dec ∅)^[2] S) =
          (@stepFinset _ _ _ G dec ∅)^[2] S ∧
          (@stepFinset _ _ _ G dec ∅)^[2] S ≠ Finset.univ := by decide
    have hB0 : IsLeakyForcingSet G 0 B := isLeakyForcingSet_zero_iff.mpr hB
    by_cases hemp : B.Nonempty
    · obtain ⟨e, c, hc⟩ := k3p3_normalize_has_zero_col hemp
      have hBe : IsLeakyForcingSet G 0 (e '' B) := (Iso.isLeakyForcingSet_image_iff e 0 B).mpr hB0
      obtain ⟨b, hsub⟩ := k3p3_subset_pair_of_ncard_le_two (e := e.toEquiv) hB2 hc
      obtain ⟨hfix, hne⟩ := hdec c b
      exact @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G dec 0 _ _ le_rfl hfix hne
        (hBe.mono hsub)
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨hfix, hne⟩ := hdec true (0, 0)
      exact @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G dec 0 _ _ le_rfl hfix hne
        (hB0.mono (by simp [hemp]))

/-- Strict lower bound `4 ≤ Z_{(1)}(K_3 \mathbin{\square} P_3)`. -/
theorem four_le_leakyForcingNumber_one_complete_three_boxProd_path_three :
    4 ≤ leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3) 1 := by
  let G := (⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3
  let dec : DecidableRel G.Adj := fun a b ↦ decidable_of_iff (boxK3P3AdjBool a b = true)
    (boxK3P3AdjBool_eq a b)
  refine le_leakyForcingNumber_iff.mpr fun B hB ↦ by_contra fun hlt ↦ ?_
  have hB3 : B.ncard ≤ 3 := by omega
  have hdec : ∀ (c : Bool) (b d : Fin 3 × Fin 3),
      let S : Finset (Fin 3 × Fin 3) := {(0, if c then 0 else 1), b, d}
      ∃ u ∈ S, @stepFinset _ _ _ G dec {u} ((@stepFinset _ _ _ G dec {u})^[2] S) =
        (@stepFinset _ _ _ G dec {u})^[2] S ∧
        (@stepFinset _ _ _ G dec {u})^[2] S ≠ Finset.univ := by decide
  by_cases hemp : B.Nonempty
  · obtain ⟨e, c, hc⟩ := k3p3_normalize_has_zero_col hemp
    have hBe : IsLeakyForcingSet G 1 (e '' B) := (Iso.isLeakyForcingSet_image_iff e 1 B).mpr hB
    obtain ⟨b, d, hsub⟩ := k3p3_subset_triple_of_ncard_le_three (e := e.toEquiv) hB3 hc
    obtain ⟨u, _, hfix, hne⟩ := hdec c b d
    exact @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G dec 1 _ _ (by simp) hfix hne
      (hBe.mono hsub)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨u, _, hfix, hne⟩ := hdec true (0, 0) (0, 0)
    exact @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G dec 1 _ _ (by simp) hfix hne
      (hB.mono (by simp [hemp]))

/-- For the Cartesian box product $K_3 \mathbin{\square} P_3$,
$Z_{(0)}(K_3 \mathbin{\square} P_3) < Z_{(1)}(K_3 \mathbin{\square} P_3)$. -/
theorem leakyForcingNumber_one_complete_three_boxProd_path_three_gt :
    ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3).zeroForcingNumber <
      leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3) 1 := by
  rw [zeroForcingNumber_complete_three_boxProd_path_three]
  exact lt_of_lt_of_le (by decide) four_le_leakyForcingNumber_one_complete_three_boxProd_path_three

/-- Under the Cartesian box product, $K_3 \mathbin{\square} P_3$ is not $1$-resilient, refuting the
box-product interpretation of universal $1$-resilience for $K_n \mathbin{\square} H$ (`3 ≤ n`). -/
theorem not_isLeakyResilient_one_complete_three_boxProd_path_three :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 3)) □ SimpleGraph.pathGraph 3) 1 := by
  rw [isLeakyResilient_iff]
  exact Nat.ne_of_gt leakyForcingNumber_one_complete_three_boxProd_path_three_gt

/-- Direct-product $1$-resilience question for complete graphs: whether every direct product
$K_n \times H$ (`3 ≤ n`) is $1$-resilient. -/
def DirectProductCompleteOneResilientQuestion : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) {n : ℕ}, 3 ≤ n →
    IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd H) 1

lemma directProductCompleteOneResilientQuestion_def :
    DirectProductCompleteOneResilientQuestion =
      (∀ (m : ℕ) (H : SimpleGraph (Fin m)) {n : ℕ}, 3 ≤ n →
        IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd H) 1) := by rfl

@[simp, grind =]
lemma directProductCompleteOneResilientQuestion_iff :
    DirectProductCompleteOneResilientQuestion ↔
      ∀ (m : ℕ) (H : SimpleGraph (Fin m)) {n : ℕ}, 3 ≤ n →
        IsLeakyResilient ((⊤ : SimpleGraph (Fin n)).tensorProd H) 1 := by rfl

/-- Negation equivalence for `DirectProductCompleteOneResilientQuestion`: to refute it, it suffices
to exhibit `m, n` with `3 ≤ n` and a graph `H` on `Fin m` with
$Z_{(0)}(K_n \times H) < Z_{(1)}(K_n \times H)$. -/
theorem not_directProductCompleteOneResilientQuestion_iff :
    ¬ DirectProductCompleteOneResilientQuestion ↔
      ∃ (m n : ℕ) (H : SimpleGraph (Fin m)), 3 ≤ n ∧
        ((⊤ : SimpleGraph (Fin n)).tensorProd H).zeroForcingNumber <
          leakyForcingNumber ((⊤ : SimpleGraph (Fin n)).tensorProd H) 1 := by
  simp only [directProductCompleteOneResilientQuestion_iff, not_forall,
    isLeakyResilient_iff]
  refine ⟨fun ⟨m, H, n, hn, hne⟩ ↦ ⟨m, n, H, hn, ?_⟩, fun ⟨m, n, H, hn, hlt⟩ ↦ ?_⟩
  · have hle := zeroForcingNumber_le_leakyForcingNumber
      ((⊤ : SimpleGraph (Fin n)).tensorProd H) 1
    omega
  · exact ⟨m, H, n, hn, Nat.ne_of_gt hlt⟩

private lemma fin3_four_fibers_sum (B : Set (Fin 3 × Fin 4)) :
    {i : Fin 3 | (i, 0) ∈ B}.ncard + {i : Fin 3 | (i, 1) ∈ B}.ncard +
      {i : Fin 3 | (i, 2) ∈ B}.ncard + {i : Fin 3 | (i, 3) ∈ B}.ncard = B.ncard := by
  classical
  have hcard : ∀ S : Set (Fin 3), S.ncard = ∑ i : Fin 3, if i ∈ S then 1 else 0 := fun S ↦ by
    rw [Set.ncard_eq_toFinset_card',
      show S.toFinset = Finset.univ.filter (· ∈ S) by ext; simp, Finset.card_filter]
  have hB : B.ncard = ∑ p : Fin 3 × Fin 4, if p ∈ B then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card',
      show B.toFinset = Finset.univ.filter (· ∈ B) by ext; simp, Finset.card_filter]
  rw [hB, Fintype.sum_prod_type_right, Fin.sum_univ_four]
  simp only [hcard, Set.mem_ofPred_eq, add_assoc]

private lemma fin3_fiber_two_eq_erase {S : Set (Fin 3)} (h : S.ncard = 2) :
    ∃ x : Fin 3, S = ({x}ᶜ : Set (Fin 3)) := by
  have hsum := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, h] at hsum
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (by omega : Sᶜ.ncard = 1)
  exact ⟨x, by rw [← compl_compl S, hx]⟩

private def pawProdAdjBool (x y : Fin 3 × Fin 4) : Bool :=
  x.1 != y.1 && x.2 != y.2 &&
    ((x.2.val < 3 && y.2.val < 3) || (x.2.val == 2 && y.2.val == 3) ||
      (x.2.val == 3 && y.2.val == 2))

private lemma pawProdAdjBool_eq (x y : Fin 3 × Fin 4) :
    pawProdAdjBool x y = true ↔
      ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph).Adj x y := by
  simp only [pawProdAdjBool, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    decide_eq_true_eq, SimpleGraph.tensorProd_adj, SimpleGraph.top_adj, SimpleGraph.pawGraph_adj]
  rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
  fin_cases x2 <;> fin_cases y2 <;> simp

private abbrev pawProdDec :
    DecidableRel ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph).Adj :=
  fun a b ↦ decidable_of_iff (pawProdAdjBool a b = true) (pawProdAdjBool_eq a b)

/-- Exact zero forcing number of $K_3 \times \mathrm{paw}$:
$Z_{(0)}(K_3 \times \mathrm{paw}) = 5$. -/
theorem zeroForcingNumber_complete_three_tensor_pawGraph :
    ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph).zeroForcingNumber = 5 := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph
  let C : Finset (Fin 3 × Fin 4) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 3)}
  let M : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((1, 3), (2, 2)), ((1, 0), (2, 1)), ((2, 1), (1, 2)), ((0, 1), (2, 0)),
      ((2, 0), (1, 1)), ((0, 2), (2, 3)), ((2, 2), (0, 3))]
  have hM : @checkForcingSeqAux _ _ _ G pawProdDec C M = true := by decide
  have hzf : G.IsZeroForcingSet (C : Set (Fin 3 × Fin 4)) := by
    refine SimpleGraph.isZeroForcingSet_of_isForcingSeq
      (@isForcingSeq_of_checkForcingSeqAux _ _ _ G pawProdDec M C hM) ?_
    ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [C, M]
  refine le_antisymm ?_ (G.le_zeroForcingNumber_iff.mpr fun B hB ↦ ?_)
  · have h := G.zeroForcingNumber_le_of_isZeroForcingSet hzf
    rw [Set.ncard_coe_finset] at h; exact h.trans_eq (by decide)
  · by_contra hlt; have h4 : B.ncard ≤ 4 := by omega
    have hfib : ∀ d : Fin 4, 1 ≤ {i : Fin 3 | (i, d) ∈ B}.ncard := fun d ↦ by
      have hcap := ncard_uncolored_fiber_le_two 3 SimpleGraph.pawGraph hB d
      have hsum := Set.ncard_add_ncard_compl {i : Fin 3 | (i, d) ∈ B}
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
      have heq : {i : Fin 3 | (i, d) ∈ B}ᶜ = {i : Fin 3 | (i, d) ∉ B} := rfl
      rw [heq] at hsum; omega
    have hsumB := fin3_four_fibers_sum B
    have hs0 := hfib 0; have hs1 := hfib 1; have hs2 := hfib 2; have hs3 := hfib 3
    obtain ⟨i₀, hi₀⟩ := Set.ncard_eq_one.mp (by omega : {i : Fin 3 | (i, 0) ∈ B}.ncard = 1)
    obtain ⟨i₁, hi₁⟩ := Set.ncard_eq_one.mp (by omega : {i : Fin 3 | (i, 1) ∈ B}.ncard = 1)
    obtain ⟨i₂, hi₂⟩ := Set.ncard_eq_one.mp (by omega : {i : Fin 3 | (i, 2) ∈ B}.ncard = 1)
    obtain ⟨i₃, hi₃⟩ := Set.ncard_eq_one.mp (by omega : {i : Fin 3 | (i, 3) ∈ B}.ncard = 1)
    let B' : Finset (Fin 3 × Fin 4) := {(i₀, 0), (i₁, 1), (i₂, 2), (i₃, 3)}
    have hBB' : (B' : Set (Fin 3 × Fin 4)) = B := by
      ext ⟨i, d⟩; fin_cases d
      · have h : i ∈ {i : Fin 3 | (i, 0) ∈ B} ↔ i = i₀ := by rw [hi₀]; rfl
        simpa [B'] using h.symm
      · have h : i ∈ {i : Fin 3 | (i, 1) ∈ B} ↔ i = i₁ := by rw [hi₁]; rfl
        simpa [B'] using h.symm
      · have h : i ∈ {i : Fin 3 | (i, 2) ∈ B} ↔ i = i₂ := by rw [hi₂]; rfl
        simpa [B'] using h.symm
      · have h : i ∈ {i : Fin 3 | (i, 3) ∈ B} ↔ i = i₃ := by rw [hi₃]; rfl
        simpa [B'] using h.symm
    have hdec : ∀ a b c d : Fin 3,
        let S : Finset (Fin 3 × Fin 4) := {(a, 0), (b, 1), (c, 2), (d, 3)}
        @stepFinset _ _ _ G pawProdDec ∅ ((@stepFinset _ _ _ G pawProdDec ∅)^[2] S) =
          (@stepFinset _ _ _ G pawProdDec ∅)^[2] S ∧
          (@stepFinset _ _ _ G pawProdDec ∅)^[2] S ≠ Finset.univ := by decide
    have hfail := @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G pawProdDec 0 ∅ B'
      (by simp) (hdec i₀ i₁ i₂ i₃).1 (hdec i₀ i₁ i₂ i₃).2
    rw [isLeakyForcingSet_zero_iff, hBB'] at hfail; exact hfail hB

private abbrev pawProdStepProp (d₂ d₀ d₁ d₃ : Fin 4) (u : Fin 3 → Fin 3 × Fin 4) : Prop :=
  ∀ a b x : Fin 3,
    let F : Finset (Fin 3 × Fin 4) :=
      ((Finset.univ.erase x).map ⟨fun i ↦ (i, d₂), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ∪
        {(a, d₀), (b, d₁), (0, d₃)}
    @stepFinset _ _ _ ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) pawProdDec
      {u x} ((@stepFinset _ _ _ ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph)
        pawProdDec {u x})^[2] F) =
        (@stepFinset _ _ _ ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) pawProdDec
          {u x})^[2] F ∧
      (@stepFinset _ _ _ ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) pawProdDec
        {u x})^[2] F ≠ Finset.univ

private lemma pawProd_stall_case {S : Set (Fin 3 × Fin 4)} (d₂ d₀ d₁ d₃ : Fin 4)
    (hS : IsLeakyForcingSet ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) 1 S)
    (hd₂ : {i : Fin 3 | (i, d₂) ∈ S}.ncard = 2)
    (hd₀ : {i : Fin 3 | (i, d₀) ∈ S}.ncard = 1)
    (hd₁ : {i : Fin 3 | (i, d₁) ∈ S}.ncard = 1)
    (hd₃ : {i : Fin 3 | (i, d₃) ∈ S}.ncard = 1)
    (hdisj_d : d₂ ≠ d₀ ∧ d₂ ≠ d₁ ∧ d₂ ≠ d₃ ∧ d₀ ≠ d₁ ∧ d₀ ≠ d₃ ∧ d₁ ≠ d₃)
    (hpart : ∀ d : Fin 4, d = d₂ ∨ d = d₀ ∨ d = d₁ ∨ d = d₃)
    (u : Fin 3 → Fin 3 × Fin 4) (hdec : pawProdStepProp d₂ d₀ d₁ d₃ u) : False := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph
  obtain ⟨m₀, hm₀⟩ := Set.ncard_eq_one.mp hd₃
  let e : G ≃g G :=
    { toEquiv := Equiv.prodCongr (Equiv.swap m₀ 0) (Equiv.refl _)
      map_rel_iff' := by
        intro ⟨a1, a2⟩ ⟨b1, b2⟩
        simp [G, SimpleGraph.tensorProd_adj, (Equiv.swap m₀ 0).injective.eq_iff] }
  let S' := e '' S
  have hS' : IsLeakyForcingSet G 1 S' := (Iso.isLeakyForcingSet_image_iff e 1 S).mpr hS
  have he_app : ∀ (i : Fin 3) (d : Fin 4), e (i, d) = (Equiv.swap m₀ 0 i, d) := fun _ _ ↦ rfl
  have hcount : ∀ d : Fin 4, {i : Fin 3 | (i, d) ∈ S'}.ncard =
      {i : Fin 3 | (i, d) ∈ S}.ncard := fun d ↦ by
    have heq : {i : Fin 3 | (i, d) ∈ S'} = (Equiv.swap m₀ 0) '' {i : Fin 3 | (i, d) ∈ S} := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_image, S']
      refine ⟨fun ⟨⟨p1, p2⟩, hp, hpe⟩ ↦ ?_, fun ⟨j, hj, hji⟩ ↦ ⟨(j, d), hj, ?_⟩⟩
      · rw [he_app] at hpe; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe; exact ⟨p1, hp, rfl⟩
      · rw [he_app, hji]
    rw [heq, Set.ncard_image_of_injective _ (Equiv.swap m₀ 0).injective]
  obtain ⟨x, hx⟩ := fin3_fiber_two_eq_erase (hcount d₂ ▸ hd₂)
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (hcount d₀ ▸ hd₀)
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp (hcount d₁ ▸ hd₁)
  have hd₃' : {i : Fin 3 | (i, d₃) ∈ S'} = {0} := by
    ext i; simp only [Set.mem_ofPred_eq, S', Set.mem_image, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨p1, p2⟩, hp, hpe⟩ ↦ ?_, fun hi ↦ ⟨(m₀, d₃), ?_, ?_⟩⟩
    · rw [he_app] at hpe; obtain ⟨h1, h2⟩ := Prod.mk.inj hpe
      have hp1 : p1 ∈ {i : Fin 3 | (i, d₃) ∈ S} := h2 ▸ hp
      rw [hm₀, Set.mem_singleton_iff] at hp1; rw [← h1, hp1]; simp
    · change m₀ ∈ {i : Fin 3 | (i, d₃) ∈ S}; rw [hm₀]; exact Set.mem_singleton m₀
    · rw [he_app, hi]; simp
  let fn : Fin 3 ↪ Fin 3 × Fin 4 := ⟨fun i ↦ (i, d₂), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hfn : ∀ y, fn y = (y, d₂) := fun _ ↦ rfl
  let F : Finset (Fin 3 × Fin 4) := ((Finset.univ.erase x).map fn) ∪ {(a, d₀), (b, d₁), (0, d₃)}
  have hFS' : (F : Set (Fin 3 × Fin 4)) = S' := by
    ext ⟨i, d⟩; rcases hpart d with hd | hd | hd | hd <;> rw [hd]
    · have h : i ∈ {i : Fin 3 | (i, d₂) ∈ S'} ↔ i ≠ x := by rw [hx]; rfl
      simpa [F, hfn, hdisj_d.1, hdisj_d.2.1, hdisj_d.2.2.1, eq_comm] using h.symm
    · have h : i ∈ {i : Fin 3 | (i, d₀) ∈ S'} ↔ i = a := by rw [ha]; rfl
      simpa [F, hfn, hdisj_d.1, hdisj_d.2.2.2.1, hdisj_d.2.2.2.2.1] using h.symm
    · have h : i ∈ {i : Fin 3 | (i, d₁) ∈ S'} ↔ i = b := by rw [hb]; rfl
      simpa [F, hfn, hdisj_d.2.1, hdisj_d.2.2.2.1.symm, hdisj_d.2.2.2.2.2] using h.symm
    · have h : i ∈ {i : Fin 3 | (i, d₃) ∈ S'} ↔ i = 0 := by rw [hd₃']; rfl
      simpa [F, hfn, hdisj_d.2.2.1, hdisj_d.2.2.2.2.1.symm,
        hdisj_d.2.2.2.2.2.symm] using h.symm
  exact @not_isLeakyForcingSet_of_stepFinset_two_eq _ _ _ G pawProdDec 1 {u x} F
    (by simp) (hdec a b x).1 (hdec a b x).2 (hFS' ▸ hS')

private lemma pawProd_dec_0 : pawProdStepProp 0 1 2 3 (fun _ ↦ (0, 3)) := by decide
private lemma pawProd_dec_1 : pawProdStepProp 1 0 2 3 (fun _ ↦ (0, 3)) := by decide
private lemma pawProd_dec_2 : pawProdStepProp 2 0 1 3 (fun _ ↦ (0, 3)) := by decide
private lemma pawProd_dec_3 :
    pawProdStepProp 3 0 1 2 (fun x ↦ (if x = 0 then 1 else 0, 3)) := by decide

/-- Lower bound `6 ≤ Z_{(1)}(K_3 \times \mathrm{paw})`. -/
theorem six_le_leakyForcingNumber_one_complete_three_tensor_pawGraph :
    6 ≤ leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) 1 := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph
  refine le_leakyForcingNumber_iff.mpr fun B hB ↦ ?_
  by_contra hlt; have hle5 : B.ncard ≤ 5 := by omega
  obtain ⟨B', hBB', _, hB'card⟩ := Set.exists_subsuperset_card_eq (Set.subset_univ B) hle5
    (by simp [Nat.card_eq_fintype_card])
  have hB' : IsLeakyForcingSet G 1 B' := hB.mono hBB'
  have hzf' := isLeakyForcingSet_zero_iff.mp (hB'.anti_leaks (Nat.zero_le 1))
  have hfib : ∀ d : Fin 4, 1 ≤ {i : Fin 3 | (i, d) ∈ B'}.ncard := fun d ↦ by
    have hcap := ncard_uncolored_fiber_le_two 3 SimpleGraph.pawGraph hzf' d
    have hsum := Set.ncard_add_ncard_compl {i : Fin 3 | (i, d) ∈ B'}
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
    have heq : {i : Fin 3 | (i, d) ∈ B'}ᶜ = {i : Fin 3 | (i, d) ∉ B'} := rfl
    rw [heq] at hsum; omega
  have hsumB := fin3_four_fibers_sum B'; rw [hB'card] at hsumB
  have hs0 := hfib 0; have hs1 := hfib 1; have hs2 := hfib 2; have hs3 := hfib 3
  rcases (by omega : {i : Fin 3 | (i, 0) ∈ B'}.ncard = 2 ∨
      {i : Fin 3 | (i, 1) ∈ B'}.ncard = 2 ∨ {i : Fin 3 | (i, 2) ∈ B'}.ncard = 2 ∨
      {i : Fin 3 | (i, 3) ∈ B'}.ncard = 2) with hc0 | hc1 | hc2 | hc3
  · exact pawProd_stall_case 0 1 2 3 hB' hc0 (by omega) (by omega) (by omega) (by decide)
      (fun d ↦ by fin_cases d <;> tauto) (fun _ ↦ (0, 3)) pawProd_dec_0
  · exact pawProd_stall_case 1 0 2 3 hB' hc1 (by omega) (by omega) (by omega) (by decide)
      (fun d ↦ by fin_cases d <;> tauto) (fun _ ↦ (0, 3)) pawProd_dec_1
  · exact pawProd_stall_case 2 0 1 3 hB' hc2 (by omega) (by omega) (by omega) (by decide)
      (fun d ↦ by fin_cases d <;> tauto) (fun _ ↦ (0, 3)) pawProd_dec_2
  · exact pawProd_stall_case 3 0 1 2 hB' hc3 (by omega) (by omega) (by omega) (by decide)
      (fun d ↦ by fin_cases d <;> tauto) (fun x ↦ (if x = 0 then 1 else 0, 3)) pawProd_dec_3

/-- Exact $1$-leaky forcing number of $K_3 \times \mathrm{paw}$:
$Z_{(1)}(K_3 \times \mathrm{paw}) = 6$. -/
theorem leakyForcingNumber_one_complete_three_tensor_pawGraph :
    leakyForcingNumber ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) 1 = 6 := by
  let G := (⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph
  let C : Finset (Fin 3 × Fin 4) := {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 1)}
  let M₀ : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3))]
  let M₁ : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((2, 1), (1, 2)), ((0, 3), (2, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3))]
  let M₂ : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 1), (2, 0)), ((1, 2), (2, 3)),
      ((2, 0), (1, 1)), ((0, 2), (1, 3))]
  let M₃ : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((1, 1), (2, 0)),
      ((1, 2), (2, 3)), ((0, 2), (1, 3))]
  let M₄ : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4)) :=
    [((1, 0), (2, 2)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (2, 0)),
      ((2, 2), (1, 3)), ((0, 2), (2, 3))]
  let f (M : List ((Fin 3 × Fin 4) × (Fin 3 × Fin 4))) (h : checkForcingSeqAux G C M = true)
      {u v : Fin 3 × Fin 4} (hm : (u, v) ∈ M) := checkForcingSeqAux_isOriginatingForce C M h hm
  have hM₀ : checkForcingSeqAux G C M₀ = true := by decide
  have hM₁ : checkForcingSeqAux G C M₁ = true := by decide
  have hM₂ : checkForcingSeqAux G C M₂ = true := by decide
  have hM₃ : checkForcingSeqAux G C M₃ = true := by decide
  have hM₄ : checkForcingSeqAux G C M₄ = true := by decide
  have hzf : IsLeakyForcingSet G 1 (C : Set (Fin 3 × Fin 4)) := by
    refine isLeakyForcingSet_one_iff_two_originatingForces.mpr fun ⟨i, j⟩ hv ↦ ?_
    change (i, j) ∉ C at hv; fin_cases i <;> fin_cases j <;> (try exact absurd (by decide) hv)
    · exact ⟨(0, 0), (2, 0), by decide, f M₀ hM₀ (by decide), f M₂ hM₂ (by decide)⟩
    · exact ⟨(0, 3), (2, 1), by decide, f M₀ hM₀ (by decide), f M₁ hM₁ (by decide)⟩
    · exact ⟨(0, 2), (2, 2), by decide, f M₀ hM₀ (by decide), f M₄ hM₄ (by decide)⟩
    · exact ⟨(0, 1), (1, 1), by decide, f M₀ hM₀ (by decide), f M₃ hM₃ (by decide)⟩
    · exact ⟨(1, 0), (0, 3), by decide, f M₀ hM₀ (by decide), f M₁ hM₁ (by decide)⟩
    · exact ⟨(1, 2), (0, 2), by decide, f M₀ hM₀ (by decide), f M₄ hM₄ (by decide)⟩
  refine le_antisymm ?_ six_le_leakyForcingNumber_one_complete_three_tensor_pawGraph
  have h := leakyForcingNumber_le_of_isLeakyForcingSet hzf
  rw [Set.ncard_coe_finset] at h; exact h.trans_eq (by decide)

/-- Under the direct product, $K_3 \times \mathrm{paw}$ is not $1$-resilient:
$Z_{(0)}(K_3 \times \mathrm{paw}) = 5 < 6 = Z_{(1)}(K_3 \times \mathrm{paw})$. -/
theorem not_isLeakyResilient_one_complete_three_tensor_pawGraph :
    ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 3)).tensorProd SimpleGraph.pawGraph) 1 := by
  rw [isLeakyResilient_iff, zeroForcingNumber_complete_three_tensor_pawGraph,
    leakyForcingNumber_one_complete_three_tensor_pawGraph]; omega

/-- Unconditional disproof of `DirectProductCompleteOneResilientQuestion` via
$K_3 \times \mathrm{paw}$. -/
theorem not_directProductCompleteOneResilientQuestion :
    ¬ DirectProductCompleteOneResilientQuestion :=
  not_directProductCompleteOneResilientQuestion_iff.mpr
    ⟨4, 3, SimpleGraph.pawGraph, le_rfl, by
      rw [zeroForcingNumber_complete_three_tensor_pawGraph,
        leakyForcingNumber_one_complete_three_tensor_pawGraph]; omega⟩

/-- Strengthened disproof with a connected graph factor: there exists a connected finite graph
`H` (`SimpleGraph.pawGraph`) such that $K_3 \times H$ is not $1$-resilient. -/
theorem exists_connected_complete_three_tensor_not_isLeakyResilient_one :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)), H.Connected ∧
      ¬ IsLeakyResilient ((⊤ : SimpleGraph (Fin 3)).tensorProd H) 1 :=
  ⟨4, SimpleGraph.pawGraph, connected_pawGraph,
    not_isLeakyResilient_one_complete_three_tensor_pawGraph⟩

end ProductResilienceQuestions

end Papers.arxiv_2411_03178
