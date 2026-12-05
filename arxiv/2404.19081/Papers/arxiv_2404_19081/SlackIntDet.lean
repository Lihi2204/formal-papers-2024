module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
import Papers.arxiv_2404_19081.Prelims
import CslibFrontier.Computability.Communication.BinarySearch
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deterministic $k$-Slack-Int Search and Subset Sampling (Lemmas 4.3, 4.5, Remark 4.4)

This module formalizes the deterministic binary-search and random subset-sampling building blocks
of Section 4.2 (`main.tex:997-1106`) of Flin and Mittal (2024):

* **Lemma 4.3 (`lem:set-int-k1`, `main.tex:997-1014`)**: `sizeTestProtocol`,
  `subsetSearchProtocol`, `detSetIntProtocol`, and `lem_set_int_k1`, solving `KSlackIntRel m`
  deterministically in `O(log² m)` bits via `Cslib.Communication.Protocol.exists_search_lt`.
* **Remark 4.4 (`rem:det`, `main.tex:1016-1021`)**: `detColoringProtocol` and `rem_det`, giving a
  deterministic `O(n log² Δ)`-bit protocol for $(\Delta + 1)$-coloring.
* **Lemma 4.5 (`lem:sampleS`, `main.tex:1049-1106`)**: `sampleProb`, `sampleSubsetPMF`,
  `expected_card_sampleSubset`, and `lem_sampleS`.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped ENNReal unitInterval

/-! ### Deterministic Subset Size Test and Binary Search (Lemma 4.3 & Remark 4.4) -/

/-- Canonical injection from `Fin (L + 1)` into `BitString (Nat.clog 2 (L + 1))`. -/
private noncomputable def encodeFin (L : ℕ) :
    Fin (L + 1) ↪ BitString (Nat.clog 2 (L + 1)) := by
  have hle : Fintype.card (Fin (L + 1)) ≤ Fintype.card (BitString (Nat.clog 2 (L + 1))) := by
    rw [Fintype.card_fin, BitString.card]
    exact Nat.le_pow_clog one_lt_two (L + 1)
  exact Classical.choice (Function.Embedding.nonempty_of_card_le hle)

/-- Deterministic comparison protocol deciding `l.countP (· ∈ X) + l.countP (· ∈ Y) < l.length`
in `⌈log₂(L + 1)⌉ + 1` bits, for any list `l` of length at most `L`. -/
private noncomputable def listCmpProtocol {m : ℕ} (l : List (Fin m)) (L : ℕ) (hl : l.length ≤ L) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) Bool := by
  classical
  let e := encodeFin L
  let decode : BitString (Nat.clog 2 (L + 1)) → Fin (L + 1) := Function.invFun e
  exact Protocol.aliceSend (Nat.clog 2 (L + 1))
    (fun X => e ⟨l.countP (fun i => decide (i ∈ X)),
      Nat.lt_succ_of_le (List.countP_le_length.trans hl)⟩)
    (fun bits => Protocol.bob
      (fun Y => decide ((decode bits).1 + l.countP (fun i => decide (i ∈ Y)) < l.length))
      (Protocol.output false) (Protocol.output true))

private theorem depth_listCmpProtocol {m : ℕ} (l : List (Fin m)) (L : ℕ) (hl : l.length ≤ L) :
    (listCmpProtocol l L hl).depth ≤ Nat.clog 2 (L + 1) + 1 := by
  unfold listCmpProtocol
  exact Protocol.depth_aliceSend_le fun _ => by simp

private theorem run_listCmpProtocol {m : ℕ} (l : List (Fin m)) (L : ℕ) (hl : l.length ≤ L)
    (X Y : Finset (Fin m)) :
    (listCmpProtocol l L hl).run X Y =
      decide (l.countP (fun i => decide (i ∈ X)) +
        l.countP (fun i => decide (i ∈ Y)) < l.length) := by
  classical
  simp only [listCmpProtocol, Protocol.run_aliceSend, Protocol.run_bob]
  rw [Function.leftInverse_invFun (encodeFin L).injective]
  cases decide (l.countP (fun i => decide (i ∈ X)) +
    l.countP (fun i => decide (i ∈ Y)) < l.length) <;> rfl

private theorem list_countP_toList_inter {m : ℕ} (S A : Finset (Fin m)) :
    S.toList.countP (fun i => decide (i ∈ A)) = (S ∩ A).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : (S.toList.filter fun i => decide (i ∈ A)).Nodup :=
    (Finset.nodup_toList S).filter _
  have htoFinset : (S.toList.filter fun i => decide (i ∈ A)).toFinset = S ∩ A := by
    ext x; simp
  rw [← htoFinset, List.toFinset_card_of_nodup hnodup]

private theorem list_sum_lt_iff_countP {m : ℕ} (l : List (Fin m)) (X Y : Finset (Fin m)) :
    (l.map fun i => if i ∈ Y then (1 : ℤ) else 0).sum <
        (l.map fun i => if i ∈ X then (0 : ℤ) else 1).sum ↔
      l.countP (fun i => decide (i ∈ X)) + l.countP (fun i => decide (i ∈ Y)) < l.length := by
  have hY : (l.map fun i => if i ∈ Y then (1 : ℤ) else 0).sum =
      (l.countP (fun i => decide (i ∈ Y)) : ℤ) := by
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases ha : a ∈ Y <;> simp [ha]; ring
  have hX : (l.map fun i => if i ∈ X then (0 : ℤ) else 1).sum +
      (l.countP (fun i => decide (i ∈ X)) : ℤ) = (l.length : ℤ) := by
    clear hY
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, List.length_cons]
        by_cases ha : a ∈ X
        · simp only [ha, ↓reduceIte, decide_true, Nat.cast_add, Nat.cast_one]
          linarith
        · simp only [ha, ↓reduceIte, decide_false, Bool.false_eq_true, Nat.cast_add, add_zero,
            Nat.cast_one]
          linarith
  omega

/-- Deterministic test deciding whether `|S ∩ X| + |S ∩ Y| < |S|` (`step:size-test`,
`main.tex:1136-1138`), sending `0` bits when `S = ∅` and `⌈log₂(|S| + 1)⌉ + 1` bits otherwise. -/
noncomputable def sizeTestProtocol {m : ℕ} (S : Finset (Fin m)) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) Bool :=
  if S.card = 0 then Protocol.output false
  else listCmpProtocol S.toList S.card (by simp)

/-- Worst-case depth of `sizeTestProtocol S` is at most `⌈log₂(|S| + 1)⌉ + 1`. -/
theorem depth_sizeTestProtocol_le {m : ℕ} (S : Finset (Fin m)) :
    (sizeTestProtocol S).depth ≤ Nat.clog 2 (S.card + 1) + 1 := by
  unfold sizeTestProtocol
  split_ifs
  · simp
  · exact depth_listCmpProtocol S.toList S.card (by simp)

/-- Exact output of `sizeTestProtocol S` on `(X, Y)`. -/
theorem run_sizeTestProtocol {m : ℕ} (S X Y : Finset (Fin m)) :
    (sizeTestProtocol S).run X Y = decide ((S ∩ X).card + (S ∩ Y).card < S.card) := by
  unfold sizeTestProtocol
  split_ifs with h0
  · simp [h0]
  · rw [run_listCmpProtocol, list_countP_toList_inter, list_countP_toList_inter,
      Finset.length_toList]

private theorem exists_subsetSearch {m : ℕ} (S : Finset (Fin m)) :
    ∃ p : Protocol (Finset (Fin m)) (Finset (Fin m)) (Option (Fin m)),
      p.depth ≤ Nat.clog 2 S.card * (Nat.clog 2 (S.card + 1) + 1) ∧
      ∀ X Y : Finset (Fin m), (S ∩ X).card + (S ∩ Y).card < S.card →
        ∃ c ∈ p.run X Y, c ∉ X ∧ c ∉ Y := by
  let f : Finset (Fin m) → Fin m → ℤ := fun X i => if i ∈ X then 0 else 1
  let g : Finset (Fin m) → Fin m → ℤ := fun Y i => if i ∈ Y then 1 else 0
  have hcmp : ∀ l : List (Fin m), l.length ≤ S.card →
      ∃ q : Protocol (Finset (Fin m)) (Finset (Fin m)) Bool,
        q.depth ≤ Nat.clog 2 (S.card + 1) + 1 ∧
        ∀ X Y, q.run X Y = true ↔ (l.map (g Y)).sum < (l.map (f X)).sum := by
    intro l hl
    refine ⟨listCmpProtocol l S.card hl, depth_listCmpProtocol l S.card hl, fun X Y => ?_⟩
    rw [run_listCmpProtocol, decide_eq_true_eq, list_sum_lt_iff_countP]
  obtain ⟨p, hp_depth, hp_run⟩ := Protocol.exists_search_lt f g S.card (Nat.clog 2 (S.card + 1) + 1)
    hcmp S.toList (by simp)
  rw [Finset.length_toList] at hp_depth
  refine ⟨p, hp_depth, fun X Y hlt => ?_⟩
  have hsum : (S.toList.map (g Y)).sum < (S.toList.map (f X)).sum := by
    rw [list_sum_lt_iff_countP, list_countP_toList_inter, list_countP_toList_inter,
      Finset.length_toList]
    exact hlt
  obtain ⟨c, hc_mem, hc_lt⟩ := hp_run X Y hsum
  refine ⟨c, hc_mem, ?_, ?_⟩
  · intro hcX
    simp only [f, g, hcX, ↓reduceIte] at hc_lt
    split_ifs at hc_lt <;> omega
  · intro hcY
    simp only [f, g, hcY, ↓reduceIte] at hc_lt
    split_ifs at hc_lt <;> omega

/-- Deterministic binary search protocol on a public subset `S ⊆ Fin m` finding an element outside
`X ∪ Y` whenever `|S ∩ X| + |S ∩ Y| < |S|` (`lem:set-int-k1`, `main.tex:997-1014`). -/
noncomputable def subsetSearchProtocol (m : ℕ) (hm : 1 ≤ m) (S : Finset (Fin m)) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) (Fin m) :=
  (Classical.choose (exists_subsetSearch S)).map (fun o => o.getD ⟨0, hm⟩)

/-- Worst-case depth of `subsetSearchProtocol m hm S` is at most
`⌈log₂ |S|⌉ * (⌈log₂(|S| + 1)⌉ + 1)`. -/
theorem depth_subsetSearchProtocol_le (m : ℕ) (hm : 1 ≤ m) (S : Finset (Fin m)) :
    (subsetSearchProtocol m hm S).depth ≤
      Nat.clog 2 S.card * (Nat.clog 2 (S.card + 1) + 1) := by
  simpa [subsetSearchProtocol] using (Classical.choose_spec (exists_subsetSearch S)).1

/-- Whenever `|S ∩ X| + |S ∩ Y| < |S|`, `subsetSearchProtocol m hm S` outputs an element outside
both `X` and `Y`. -/
theorem run_subsetSearchProtocol_spec (m : ℕ) (hm : 1 ≤ m) (S X Y : Finset (Fin m))
    (hlt : (S ∩ X).card + (S ∩ Y).card < S.card) :
    (subsetSearchProtocol m hm S).run X Y ∉ X ∧
      (subsetSearchProtocol m hm S).run X Y ∉ Y := by
  obtain ⟨c, hc_mem, hcX, hcY⟩ := (Classical.choose_spec (exists_subsetSearch S)).2 X Y hlt
  have hrun : (subsetSearchProtocol m hm S).run X Y = c := by
    simp only [subsetSearchProtocol, Protocol.run_map, Option.mem_def.mp hc_mem,
      Option.getD_some]
  rw [hrun]
  exact ⟨hcX, hcY⟩

/-- Deterministic `O(log² m)`-bit protocol for `k`-Slack-Int (`lem:set-int-k1`,
`main.tex:997-1014`). -/
noncomputable def detSetIntProtocol (m : ℕ) (hm : 1 ≤ m) :
    Protocol (Finset (Fin m)) (Finset (Fin m)) (Fin m) :=
  subsetSearchProtocol m hm univ

/-- **Lemma 4.3 (`lem:set-int-k1`, `main.tex:997-1014`)**: `detSetIntProtocol m hm` solves
`KSlackIntRel m` deterministically (hence for every `k ≥ 1`) using at most
`⌈log₂ m⌉ * (⌈log₂(m + 1)⌉ + 1)` bits (`O(log² m)`). -/
theorem lem_set_int_k1 (m : ℕ) (hm : 1 ≤ m) :
    (detSetIntProtocol m hm).depth ≤ Nat.clog 2 m * (Nat.clog 2 (m + 1) + 1) ∧
    (detSetIntProtocol m hm).Solves (KSlackIntRel m) Set.univ Set.univ := by
  refine ⟨?_, fun X _ Y _ => KSlackIntRel.mk fun hlt => ?_⟩
  · simpa [detSetIntProtocol] using depth_subsetSearchProtocol_le m hm univ
  · have hlt' : (univ ∩ X).card + (univ ∩ Y).card < (univ : Finset (Fin m)).card := by
      simpa only [univ_inter, card_univ, Fintype.card_fin] using hlt
    exact run_subsetSearchProtocol_spec m hm univ X Y hlt'

/-- Prefix of the deterministic `O(n log² Δ)`-bit coloring protocol (`rem:det`,
`main.tex:1016-1021`). -/
private noncomputable def detColoringPrefix (n Δ : ℕ) :
    (k : ℕ) → k ≤ n →
      Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1))
  | 0, _ => Protocol.output fun _ => ⟨0, Nat.zero_lt_succ Δ⟩
  | k + 1, hk =>
      (detColoringPrefix n Δ k (Nat.le_of_succ_le hk)).bind fun col =>
        let v : Fin n := ⟨k, hk⟩
        let stepP := (detSetIntProtocol (Δ + 1) (Nat.succ_pos Δ)).comap
          (fun G_A : SimpleGraph (Fin n) => by
            classical exact ((G_A.neighborFinset v).filter fun u => u.1 < k).image col)
          (fun G_B : SimpleGraph (Fin n) => by
            classical exact ((G_B.neighborFinset v).filter fun u => u.1 < k).image col)
        stepP.map fun c => Function.update col v c

/-- Deterministic `O(n log² Δ)`-bit protocol for $(\Delta + 1)$-coloring (`rem:det`,
`main.tex:1016-1021`). -/
noncomputable def detColoringProtocol (n Δ : ℕ) :
    Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) :=
  detColoringPrefix n Δ n le_rfl

private theorem depth_detColoringPrefix_le (n Δ : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (detColoringPrefix n Δ k hk).depth ≤
        k * (Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1))
  | 0, _ => by simp [detColoringPrefix]
  | k + 1, hk => by
      simp only [detColoringPrefix]
      refine (Protocol.depth_bind_le (d := Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1))
        fun col => ?_).trans ?_
      · rw [Protocol.depth_map, Protocol.depth_comap]
        exact (lem_set_int_k1 (Δ + 1) (Nat.succ_pos Δ)).1
      · have ih := depth_detColoringPrefix_le n Δ k (Nat.le_of_succ_le hk)
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right ih _

private theorem detColoringPrefix_proper {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (hvalid : ValidGraphPartition Δ G_A G_B) :
    ∀ (k : ℕ) (hk : k ≤ n) (u w : Fin n), u.1 < k → w.1 < k → (G_A ⊔ G_B).Adj u w →
      (detColoringPrefix n Δ k hk).run G_A G_B u ≠
        (detColoringPrefix n Δ k hk).run G_A G_B w
  | 0, _, _, _, hu, _, _ => absurd hu (Nat.not_lt_zero _)
  | k + 1, hk, u, w, hu, hw, hadj => by
      classical
      simp only [detColoringPrefix, Protocol.run_bind, Protocol.run_map, Protocol.run_comap]
      set col := (detColoringPrefix n Δ k (Nat.le_of_succ_le hk)).run G_A G_B
      set v : Fin n := ⟨k, hk⟩
      let X : Finset (Fin (Δ + 1)) := ((G_A.neighborFinset v).filter fun z => z.1 < k).image col
      let Y : Finset (Fin (Δ + 1)) := ((G_B.neighborFinset v).filter fun z => z.1 < k).image col
      have hX_le : X.card ≤ predDegree G_A (Equiv.refl (Fin n)) v := by
        rw [predDegree_eq_card_filter]
        exact card_image_le.trans (le_of_eq (by congr 1))
      have hY_le : Y.card ≤ predDegree G_B (Equiv.refl (Fin n)) v := by
        rw [predDegree_eq_card_filter]
        exact card_image_le.trans (le_of_eq (by congr 1))
      have hlt : X.card + Y.card < Δ + 1 := by
        have hsup := predDegree_sup_of_disjoint hvalid.disjoint (Equiv.refl (Fin n)) v
        have hdeg := (predDegree_le_vertexDegree (G_A ⊔ G_B) (Equiv.refl (Fin n)) v).trans
          (hvalid.degree_le v)
        omega
      have hspec := ((lem_set_int_k1 (Δ + 1) (Nat.succ_pos Δ)).2 X trivial Y trivial).mem_compl hlt
      set c := (detSetIntProtocol (Δ + 1) (Nat.succ_pos Δ)).run X Y
      have hcX : c ∉ X := hspec.1
      have hcY : c ∉ Y := hspec.2
      have hih := detColoringPrefix_proper G_A G_B hvalid k (Nat.le_of_succ_le hk)
      change Function.update col v c u ≠ Function.update col v c w
      by_cases hu' : u.1 < k <;> by_cases hw' : w.1 < k
      · have huv : u ≠ v := fun h => by subst h; simp [v] at hu'
        have hwv : w ≠ v := fun h => by subst h; simp [v] at hw'
        rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hih u w hu' hw' hadj
      · have hwv : w = v := Fin.ext (by simp [v]; omega)
        have huv : u ≠ v := fun h => by subst h; simp [v] at hu'
        subst hwv
        rw [Function.update_of_ne huv, Function.update_self]
        intro heq
        rcases hadj with hG_A | hG_B
        · exact hcX (mem_image.mpr ⟨u, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_A.symm, hu'⟩, heq⟩)
        · exact hcY (mem_image.mpr ⟨u, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_B.symm, hu'⟩, heq⟩)
      · have huv : u = v := Fin.ext (by simp [v]; omega)
        have hwv : w ≠ v := fun h => by subst h; simp [v] at hw'
        subst huv
        rw [Function.update_self, Function.update_of_ne hwv]
        intro heq
        rcases hadj with hG_A | hG_B
        · exact hcX (mem_image.mpr ⟨w, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_A, hw'⟩, heq.symm⟩)
        · exact hcY (mem_image.mpr ⟨w, mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hG_B, hw'⟩, heq.symm⟩)
      · have huv : u = v := Fin.ext (by simp [v]; omega)
        have hwv : w = v := Fin.ext (by simp [v]; omega)
        subst huv; subst hwv
        exact absurd hadj ((G_A ⊔ G_B).loopless.irrefl _)

/-- **Remark 4.4 (`rem:det`, `main.tex:1016-1021`)**: there is a deterministic protocol solving
$(\Delta + 1)$-coloring on edge-partitioned graphs in at most
`n * ⌈log₂(Δ + 1)⌉ * (⌈log₂(Δ + 2)⌉ + 1)` bits (`O(n log² Δ)`). -/
theorem rem_det (n Δ : ℕ) :
    (detColoringProtocol n Δ).Solves (ColoringRel n Δ) Set.univ Set.univ ∧
    (detColoringProtocol n Δ).depth ≤
      n * (Nat.clog 2 (Δ + 1) * (Nat.clog 2 (Δ + 2) + 1)) := by
  refine ⟨fun G_A _ G_B _ => ColoringRel.mk fun hvalid => IsProperColoring.mk fun u w hadj => ?_,
    depth_detColoringPrefix_le n Δ n le_rfl⟩
  exact detColoringPrefix_proper G_A G_B hvalid n le_rfl u w u.2 w.2 hadj

/-! ### Lemma 4.5: Random Subset Sampling (`lem:sampleS`, `main.tex:1049-1106`) -/

/-- Sampling probability $p = \min\{150 m / \tilde{k}^2, 1\} \in [0, 1]$ (`lem:sampleS`,
`main.tex:1051`). -/
noncomputable def sampleProb (m kEst : ℕ) : I :=
  ⟨min (150 * (m : ℝ) / ((kEst : ℝ) ^ 2)) 1,
    ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩⟩

/-- Real value of `sampleProb m kEst`. -/
theorem sampleProb_val (m kEst : ℕ) :
    (sampleProb m kEst : ℝ) = min (150 * (m : ℝ) / ((kEst : ℝ) ^ 2)) 1 := by rfl

/-- Random subset `S ⊆ Fin m` formed by including each element independently with prob `p`. -/
noncomputable def sampleSubsetPMF (m : ℕ) (p : I) : PMF (Finset (Fin m)) :=
  (Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.coin p)).map fun f =>
    univ.filter fun i => f i = true

/-- Expected cardinality of a subset sampled from `sampleSubsetPMF m p` is `m * p`. -/
theorem expected_card_sampleSubset (m : ℕ) (p : I) :
    ∑ S : Finset (Fin m), (sampleSubsetPMF m p S).toReal * (S.card : ℝ) =
      (m : ℝ) * (p : ℝ) := by
  let μ := Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.coin p)
  let g : (Fin m → Bool) → Finset (Fin m) := fun f => univ.filter fun i => f i = true
  have hmap :
      ∑ S : Finset (Fin m), (sampleSubsetPMF m p S).toReal * (S.card : ℝ) =
        ∑ f : Fin m → Bool, (μ f).toReal * ((g f).card : ℝ) := by
    have h1 (S : Finset (Fin m)) :
        (sampleSubsetPMF m p S).toReal * (S.card : ℝ) =
          ∑ f : Fin m → Bool, if S = g f then (μ f).toReal * ((g f).card : ℝ) else 0 := by
      change (μ.map g S).toReal * (S.card : ℝ) = _
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun f _ => by
          split_ifs
          · exact PMF.apply_ne_top μ f
          · exact ENNReal.zero_ne_top), sum_mul]
      refine sum_congr rfl fun f _ => ?_
      split_ifs with h
      · subst h; rfl
      · simp
    simp_rw [h1]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => by simp
  rw [hmap]
  have hcard (f : Fin m → Bool) :
      ((g f).card : ℝ) = ∑ i : Fin m, if f i = true then (1 : ℝ) else 0 := by
    simp [g, Finset.sum_boole]
  simp_rw [hcard, mul_sum]
  rw [sum_comm]
  have hcoord (i : Fin m) :
      ∑ f : Fin m → Bool, (μ f).toReal * (if f i = true then (1 : ℝ) else 0) = (p : ℝ) := by
    have hev : (μ.toOuterMeasure {f | f i = true}).toReal =
        ∑ f : Fin m → Bool, (μ f).toReal * (if f i = true then (1 : ℝ) else 0) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      refine sum_congr rfl fun f _ => by by_cases h : f i = true <;> simp [h]
    rw [← hev]
    have hproj : μ.toOuterMeasure {f | f i = true} =
        (Cslib.Probability.PMF.coin p).toOuterMeasure {b | b = true} := by
      have hpre : (fun f : Fin m → Bool => f i) ⁻¹' {b | b = true} = {f | f i = true} := rfl
      rw [← hpre, ← PMF.toOuterMeasure_map_apply, Cslib.Probability.PMF.pi_map_eval]
    rw [hproj, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Fintype.sum_bool]
    simp [Cslib.Probability.PMF.coin_apply_toReal]
  simp_rw [hcoord, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem sample_subset_upper_tail {m k kEst : ℕ} {A : Finset (Fin m)}
    (hkEst_pos : 1 ≤ kEst) (hkEst_le : kEst ≤ k) (hkm : k ≤ m)
    (hp_lt : 150 * (m : ℝ) / ((kEst : ℝ) ^ 2) < 1) :
    let p := sampleProb m kEst
    let μ := Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.coin p)
    (μ.toOuterMeasure {f | (A.card : ℝ) * (p : ℝ) + (k : ℝ) * (p : ℝ) / 5 ≤
        ∑ i : Fin m, if i ∈ A ∧ f i = true then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-2) := by
  intro p μ
  have hp_eq : (p : ℝ) = 150 * (m : ℝ) / ((kEst : ℝ) ^ 2) := min_eq_left hp_lt.le
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hkEst_R : (0 : ℝ) < kEst := Nat.cast_pos.mpr (by omega)
  have hk_R : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by rw [hp_eq]; positivity
  let score : Fin m → Bool → ℝ := fun i b => if i ∈ A ∧ b = true then 1 else 0
  have hscore : ∀ i b, b ∈ (Cslib.Probability.PMF.coin p).support → score i b ∈ Set.Icc 0 1 := by
    intro i b _; dsimp only [score]; split_ifs <;> norm_num
  have hmean : ∑ i : Fin m, ∑ b : Bool,
      (Cslib.Probability.PMF.coin p b).toReal * score i b = (A.card : ℝ) * (p : ℝ) := by
    have hterm (i : Fin m) :
        ∑ b : Bool, (Cslib.Probability.PMF.coin p b).toReal * score i b =
          if i ∈ A then (p : ℝ) else 0 := by
      rw [Fintype.sum_bool]
      by_cases hi : i ∈ A <;> simp [score, hi, Cslib.Probability.PMF.coin_apply_toReal]
    simp_rw [hterm, Finset.sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
  · have hAempty : A = ∅ := card_eq_zero.mp hA0
    have hempty : {f : Fin m → Bool | (A.card : ℝ) * (p : ℝ) + (k : ℝ) * (p : ℝ) / 5 ≤
        ∑ i : Fin m, if i ∈ A ∧ f i = true then (1 : ℝ) else 0} = ∅ := by
      ext f
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, hAempty, card_empty,
        Nat.cast_zero, zero_mul, zero_add, notMem_empty, false_and, ↓reduceIte, sum_const_zero,
        not_le]
      positivity
    rw [hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · have hμA_pos : (0 : ℝ) < (A.card : ℝ) * (p : ℝ) := by positivity
    let μA : ℝ := (A.card : ℝ) * (p : ℝ)
    let ε : ℝ := (k : ℝ) * (p : ℝ) / (5 * μA)
    have hε_pos : 0 < ε := by positivity
    have hμA_ne : μA ≠ 0 := hμA_pos.ne'
    have htarget : (1 + ε) * μA = μA + (k : ℝ) * (p : ℝ) / 5 := by
      dsimp only [ε]; field_simp
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (fun _ : Fin m => Cslib.Probability.PMF.coin p) score hscore hmean.le hε_pos.le
    rw [htarget] at hch
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    have hkEst_le_k : (kEst : ℝ) ≤ k := Nat.cast_le.mpr hkEst_le
    have hA_le_m : (A.card : ℝ) ≤ m := Nat.cast_le.mpr (by
      calc A.card ≤ (univ : Finset (Fin m)).card := card_le_univ A
        _ = m := by simp)
    have hkp_eq : (kEst : ℝ) ^ 2 * (p : ℝ) = 150 * (m : ℝ) := by
      rw [hp_eq]; field_simp
    by_cases hε1 : ε ≤ 1
    · have h2add : 2 + ε ≤ 3 := by linarith
      have hge1 : ε ^ 2 * μA / 3 ≤ ε ^ 2 * μA / (2 + ε) :=
        div_le_div_of_nonneg_left (by positivity) (by linarith) h2add
      have hge2 : (2 : ℝ) ≤ ε ^ 2 * μA / 3 := by
        have hsim : ε ^ 2 * μA / 3 = ((k : ℝ) * (p : ℝ)) ^ 2 / (75 * μA) := by
          dsimp only [ε]; field_simp; ring
        rw [hsim, le_div_iff₀ (by positivity)]
        have hμA_le : μA ≤ (m : ℝ) * (p : ℝ) := mul_le_mul_of_nonneg_right hA_le_m hp_pos.le
        have hsq : (kEst : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
        have hkp2 : (kEst : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ ((k : ℝ) * (p : ℝ)) ^ 2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hkp_p : (kEst : ℝ) ^ 2 * (p : ℝ) ^ 2 = 150 * (m : ℝ) * (p : ℝ) := by
          linear_combination (p : ℝ) * hkp_eq
        nlinarith
      linarith
    · push Not at hε1
      have h2add : 2 + ε ≤ 3 * ε := by linarith
      have hge1 : ε * μA / 3 ≤ ε ^ 2 * μA / (2 + ε) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]
        have hpos3 : 0 < ε * μA := by positivity
        nlinarith
      have hge2 : (2 : ℝ) ≤ ε * μA / 3 := by
        have hsim : ε * μA / 3 = (k : ℝ) * (p : ℝ) / 15 := by
          dsimp only [ε]; field_simp; norm_num
        rw [hsim, le_div_iff₀ (by norm_num)]
        have hkEst_le_m : (kEst : ℝ) ≤ m := Nat.cast_le.mpr (hkEst_le.trans hkm)
        have hkp_ge : 150 * (m : ℝ) / (kEst : ℝ) ≤ (k : ℝ) * (p : ℝ) := by
          rw [div_le_iff₀ hkEst_R, hp_eq]
          have : 150 * (m : ℝ) = (kEst : ℝ) * (150 * (m : ℝ) / ((kEst : ℝ) ^ 2)) * (kEst : ℝ) := by
            field_simp
          nlinarith [mul_le_mul_of_nonneg_right hkEst_le_k hp_pos.le]
        have h150 : (30 : ℝ) ≤ 150 * (m : ℝ) / (kEst : ℝ) := by
          rw [le_div_iff₀ hkEst_R]; linarith
        linarith
      linarith

/-- **Lemma 4.5 (`lem:sampleS`, `main.tex:1049-1106`)**: on a `k`-Slack-Int instance `(X, Y)` with
`1 ≤ kEst ≤ k ≤ m`, sampling each element of `Fin m` independently with probability
`p = min(150 m / kEst², 1)` yields `|S ∩ X| + |S ∩ Y| ≥ |S|` with probability at most `1/2`. -/
theorem lem_sampleS {m k kEst : ℕ} {X Y : Finset (Fin m)}
    (hinst : IsKSlackIntInstance m k X Y) (hkEst_pos : 1 ≤ kEst) (hkEst_le : kEst ≤ k) :
    ((sampleSubsetPMF m (sampleProb m kEst)).toOuterMeasure
      {S : Finset (Fin m) | S.card ≤ (S ∩ X).card + (S ∩ Y).card}).toReal ≤ 1 / 2 := by
  let p := sampleProb m kEst
  let μ := Cslib.Probability.PMF.pi (fun _ : Fin m => Cslib.Probability.PMF.coin p)
  have hXYk : X.card + Y.card + k ≤ m := hinst.card_add_add_le
  have hkm : k ≤ m := by omega
  by_cases hp1 : 1 ≤ 150 * (m : ℝ) / ((kEst : ℝ) ^ 2)
  · have hp_eq : (p : ℝ) = 1 := min_eq_right hp1
    have hzero : (sampleSubsetPMF m p).toOuterMeasure
        {S : Finset (Fin m) | S.card ≤ (S ∩ X).card + (S ∩ Y).card} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro S hS hbad
      simp only [sampleSubsetPMF, PMF.mem_support_map_iff] at hS
      obtain ⟨f, hf, rfl⟩ := hS
      have hall : ∀ i : Fin m, f i = true := by
        intro i
        have hfi := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hf i
        by_contra hfalse
        have hf_eq : f i = false := Bool.eq_false_iff.mpr hfalse
        have h0 : (Cslib.Probability.PMF.coin p) (f i) = 0 := by
          rw [hf_eq, Cslib.Probability.PMF.coin_apply]
          simp [hp_eq]
        exact hfi h0
      have hSuniv : (univ.filter fun i : Fin m => f i = true) = univ := by
        ext i; simp [hall i]
      rw [Set.mem_ofPred_eq, hSuniv, univ_inter, univ_inter, card_univ, Fintype.card_fin] at hbad
      omega
    change ((sampleSubsetPMF m p).toOuterMeasure _).toReal ≤ 1 / 2
    rw [hzero, ENNReal.toReal_zero]
    norm_num
  · push Not at hp1
    have hp_eq : (p : ℝ) = 150 * (m : ℝ) / ((kEst : ℝ) ^ 2) := min_eq_left hp1.le
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hkEst_R : (0 : ℝ) < kEst := Nat.cast_pos.mpr (by omega)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by rw [hp_eq]; positivity
    let g : (Fin m → Bool) → Finset (Fin m) := fun f => univ.filter fun i => f i = true
    have hpre : (sampleSubsetPMF m p).toOuterMeasure
        {S : Finset (Fin m) | S.card ≤ (S ∩ X).card + (S ∩ Y).card} =
        μ.toOuterMeasure (g ⁻¹' {S | S.card ≤ (S ∩ X).card + (S ∩ Y).card}) :=
      PMF.toOuterMeasure_map_apply g μ _
    change ((sampleSubsetPMF m p).toOuterMeasure _).toReal ≤ 1 / 2
    rw [hpre]
    let E1 : Set (Fin m → Bool) := {f | (X.card : ℝ) * (p : ℝ) + (k : ℝ) * (p : ℝ) / 5 ≤
      ∑ i : Fin m, if i ∈ X ∧ f i = true then (1 : ℝ) else 0}
    let E2 : Set (Fin m → Bool) := {f | (Y.card : ℝ) * (p : ℝ) + (k : ℝ) * (p : ℝ) / 5 ≤
      ∑ i : Fin m, if i ∈ Y ∧ f i = true then (1 : ℝ) else 0}
    let E3 : Set (Fin m → Bool) := {f | (∑ i : Fin m, if f i = true then (1 : ℝ) else 0) ≤
      (m : ℝ) * (p : ℝ) - (k : ℝ) * (p : ℝ) / 5}
    have hsub : g ⁻¹' {S | S.card ≤ (S ∩ X).card + (S ∩ Y).card} ⊆ E1 ∪ (E2 ∪ E3) := by
      intro f hf
      by_contra hnot
      simp only [Set.mem_union, not_or, E1, E2, E3, Set.mem_ofPred_eq, not_le] at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      have hs : ((g f).card : ℝ) = ∑ i : Fin m, if f i = true then (1 : ℝ) else 0 := by
        simp [g, Finset.sum_boole]
      have hsX : (((g f) ∩ X).card : ℝ) =
          ∑ i : Fin m, if i ∈ X ∧ f i = true then (1 : ℝ) else 0 := by
        have heq : (g f) ∩ X = univ.filter fun i => i ∈ X ∧ f i = true := by
          ext i; simp [g, and_comm]
        rw [heq]; simp [Finset.sum_boole]
      have hsY : (((g f) ∩ Y).card : ℝ) =
          ∑ i : Fin m, if i ∈ Y ∧ f i = true then (1 : ℝ) else 0 := by
        have heq : (g f) ∩ Y = univ.filter fun i => i ∈ Y ∧ f i = true := by
          ext i; simp [g, and_comm]
        rw [heq]; simp [Finset.sum_boole]
      have hbadR : ((g f).card : ℝ) ≤ (((g f) ∩ X).card : ℝ) + (((g f) ∩ Y).card : ℝ) := by
        exact_mod_cast hf
      have hXYR : (X.card : ℝ) + (Y.card : ℝ) + (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hXYk
      have hkp_pos : (0 : ℝ) < (k : ℝ) * (p : ℝ) := by
        have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        positivity
      nlinarith
    have hE1 : (μ.toOuterMeasure E1).toReal ≤ Real.exp (-2) :=
      sample_subset_upper_tail hkEst_pos hkEst_le hkm hp1
    have hE2 : (μ.toOuterMeasure E2).toReal ≤ Real.exp (-2) :=
      sample_subset_upper_tail hkEst_pos hkEst_le hkm hp1
    have hE3 : (μ.toOuterMeasure E3).toReal ≤ Real.exp (-2) := by
      let score : Fin m → Bool → ℝ := fun _ b => if b = true then 1 else 0
      have hscore : ∀ i b, b ∈ (Cslib.Probability.PMF.coin p).support →
          score i b ∈ Set.Icc 0 1 := by
        intro _ b _; dsimp only [score]; split_ifs <;> norm_num
      have hmean : ∑ i : Fin m, ∑ b : Bool,
          (Cslib.Probability.PMF.coin p b).toReal * score i b = (m : ℝ) * (p : ℝ) := by
        have hterm (i : Fin m) :
            ∑ b : Bool, (Cslib.Probability.PMF.coin p b).toReal * score i b = (p : ℝ) := by
          rw [Fintype.sum_bool]
          simp [score, Cslib.Probability.PMF.coin_apply_toReal]
        simp_rw [hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      let δ : ℝ := (k : ℝ) / (5 * (m : ℝ))
      have hδ_pos : 0 ≤ δ := by positivity
      have htarget : (1 - δ) * ((m : ℝ) * (p : ℝ)) =
          (m : ℝ) * (p : ℝ) - (k : ℝ) * (p : ℝ) / 5 := by
        dsimp only [δ]; field_simp
      have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
        (fun _ : Fin m => Cslib.Probability.PMF.coin p) score hscore hmean.ge hδ_pos
      rw [htarget] at hch
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hkp_eq : (kEst : ℝ) ^ 2 * (p : ℝ) = 150 * (m : ℝ) := by rw [hp_eq]; field_simp
      have hsq : (kEst : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
        have : (kEst : ℝ) ≤ k := Nat.cast_le.mpr hkEst_le
        nlinarith
      have hsim : δ ^ 2 * ((m : ℝ) * (p : ℝ)) / 2 = (k : ℝ) ^ 2 * (p : ℝ) / (50 * (m : ℝ)) := by
        dsimp only [δ]; field_simp; ring
      rw [hsim]
      have hge3 : (3 : ℝ) ≤ (k : ℝ) ^ 2 * (p : ℝ) / (50 * (m : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hkp_eq, hsq]
      linarith
    have hunion : (μ.toOuterMeasure (E1 ∪ (E2 ∪ E3))).toReal ≤
        (μ.toOuterMeasure E1).toReal + (μ.toOuterMeasure E2).toReal +
          (μ.toOuterMeasure E3).toReal := by
      have h1 : μ.toOuterMeasure (E1 ∪ (E2 ∪ E3)) ≤
          μ.toOuterMeasure E1 + (μ.toOuterMeasure E2 + μ.toOuterMeasure E3) :=
        (MeasureTheory.measure_union_le E1 (E2 ∪ E3)).trans
          (add_le_add le_rfl (MeasureTheory.measure_union_le E2 E3))
      have hne1 := Cslib.Probability.PMF.toOuterMeasure_ne_top μ E1
      have hne2 := Cslib.Probability.PMF.toOuterMeasure_ne_top μ E2
      have hne3 := Cslib.Probability.PMF.toOuterMeasure_ne_top μ E3
      have hle := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hne1, ENNReal.add_ne_top.mpr ⟨hne2, hne3⟩⟩) h1
      rw [ENNReal.toReal_add hne1 (ENNReal.add_ne_top.mpr ⟨hne2, hne3⟩),
        ENNReal.toReal_add hne2 hne3] at hle
      linarith
    have hexp2 : 3 * Real.exp (-2) ≤ 1 / 2 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have he2 : (6 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [hsq]
        nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 2)]
      linarith
    have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
    linarith

end Papers.arxiv_2404_19081
