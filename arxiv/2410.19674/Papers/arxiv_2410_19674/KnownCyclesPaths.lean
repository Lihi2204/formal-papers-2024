module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Genevieva Almeida, Tarkeshwar
   Singh, "Some Results on Local Distance Antimagic Chromatic Number of Graphs",
   arXiv:2410.19674, https://arxiv.org/abs/2410.19674. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.LocalDistanceAntimagic
public import PaperLib.Combinatorics.SimpleGraph.WheelCriticalGroup
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Data.ZMod.Defs
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Known Local Distance Antimagic Results for Cycles, Paths, and Wheels

Formalizes Section 2 results of Almeida--Singh (`arXiv:2410.19674`, `work1.tex` L58--60,
L68--99, L105--107) on symmetric-difference weight separation (`handaprop`) and the local
distance antimagic chromatic numbers of cycles $C_n$, paths $P_n$, and wheels $W_n$ under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_19674

open SimpleGraph

/-! ### 1. Symmetric-Difference Separation (`handaprop`) -/

/-- **Symmetric-difference separation** (`work1.tex:58-60`): if two vertices
`u, v` of a local distance antimagic labeling `f` satisfy `|N(u) \triangle N(v)| ∈ {1, 2}`, then
`G.neighborSum f u ≠ G.neighborSum f v`. -/
theorem handaprop {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {f : V → ℕ} (hf : G.IsLocalDistanceAntimagicLabeling f) {u v : V}
    (hcard : (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 1 ∨
      (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card = 2) :
    G.neighborSum f u ≠ G.neighborSum f v :=
  hf.neighborSum_ne_of_card_symmDiff_mem hcard

/-! ### 2. Reusable Combinatorial and Cycle/Path Neighbor-Sum Helpers -/

private lemma bijOn_Icc_of_inj_bnd {V : Type*} [Fintype V] {f : V → ℕ}
    (hbnd : ∀ v : V, 1 ≤ f v ∧ f v ≤ Fintype.card V) (hinj : Function.Injective f) :
    Set.BijOn f Set.univ (Set.Icc 1 (Fintype.card V)) := by
  refine ⟨fun v _ ↦ hbnd v, hinj.injOn, fun c hc ↦ ?_⟩
  have himg : (Finset.univ : Finset V).image f = Finset.Icc 1 (Fintype.card V) := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.mem_Icc.mpr (hbnd v)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_Icc]; omega
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_Icc.mpr hc)
  exact ⟨v, Set.mem_univ v, hv⟩

private lemma ncard_weightSet_eq_card_image {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (f : V → ℕ) :
    (G.localDistanceWeightSet f).ncard = (Finset.univ.image (G.neighborSum f)).card := by
  have hset : G.localDistanceWeightSet f = ↑(Finset.univ.image (G.neighborSum f)) := by
    ext c; simp
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_le_of_mem_list {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} {L : List ℕ} (hL : ∀ v : V, G.neighborSum f v ∈ L) :
    (G.localDistanceWeightSet f).ncard ≤ L.length := by
  have hsub : G.localDistanceWeightSet f ⊆ (L.toFinset : Set ℕ) := fun c hc ↦ by
    obtain ⟨v, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc; exact List.mem_toFinset.mpr (hL v)
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
    (by rw [Set.ncard_coe_finset]; exact List.toFinset_card_le L)

private lemma ncard_le_of_ncard_three_distinct {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} {a b c : ℕ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : a ∈ G.localDistanceWeightSet f) (hb : b ∈ G.localDistanceWeightSet f)
    (hc : c ∈ G.localDistanceWeightSet f) :
    3 ≤ (G.localDistanceWeightSet f).ncard := by
  have hsub : ({a, b, c} : Set ℕ) ⊆ G.localDistanceWeightSet f := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have h3 : ({a, b, c} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  exact h3.symm.trans_le (Set.ncard_le_ncard hsub hfin)

private lemma two_le_of_adj {V : Type*} {G : SimpleGraph V} [Finite V] {u v : V}
    (huv : G.Adj u v) : 2 ≤ G.localDistanceAntimagicChromaticNumber := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf
  have hsub : ({G.neighborSum f u, G.neighborSum f v} : Set ℕ) ⊆ G.localDistanceWeightSet f := by
    rintro c (rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨_, rfl⟩
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  exact Nat.cast_le.mpr ((Set.ncard_pair (hf.neighborSum_ne huv)).symm.trans_le
    (Set.ncard_le_ncard hsub hfin))

private lemma three_le_of_three_weights {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (h : ∀ f : V → ℕ, G.IsLocalDistanceAntimagicLabeling f →
      ∃ a b c : V, G.neighborSum f a ≠ G.neighborSum f b ∧
        G.neighborSum f b ≠ G.neighborSum f c ∧ G.neighborSum f a ≠ G.neighborSum f c) :
    3 ≤ G.localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf
  obtain ⟨a, b, c, hab, hbc, hac⟩ := h f hf
  exact Nat.cast_le.mpr (ncard_le_of_ncard_three_distinct hab hbc hac
    (mem_localDistanceWeightSet_iff.mpr ⟨a, rfl⟩)
    (mem_localDistanceWeightSet_iff.mpr ⟨b, rfl⟩)
    (mem_localDistanceWeightSet_iff.mpr ⟨c, rfl⟩))

private lemma weight_eq_of_ncard_le_three {V : Type*} {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {f : V → ℕ} (hnc : (G.localDistanceWeightSet f).ncard ≤ 3)
    {a b c d : V} (hab : G.neighborSum f a ≠ G.neighborSum f b)
    (hbc : G.neighborSum f b ≠ G.neighborSum f c)
    (hac : G.neighborSum f a ≠ G.neighborSum f c)
    (hdb : G.neighborSum f d ≠ G.neighborSum f b)
    (hdc : G.neighborSum f d ≠ G.neighborSum f c) :
    G.neighborSum f d = G.neighborSum f a := by
  let w := G.neighborSum f
  have hsub : ({w a, w b, w c} : Set ℕ) ⊆ G.localDistanceWeightSet f := by
    rintro x (rfl | rfl | rfl) <;> exact mem_localDistanceWeightSet_iff.mpr ⟨_, rfl⟩
  have hfin : (G.localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have h3 : ({w a, w b, w c} : Set ℕ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [w, hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
  have heq : ({w a, w b, w c} : Set ℕ) = G.localDistanceWeightSet f :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [h3]; exact hnc) hfin
  rcases (heq ▸ mem_localDistanceWeightSet_iff.mpr ⟨d, rfl⟩ :
      w d ∈ ({w a, w b, w c} : Set ℕ)) with h | h | h
  · exact h
  · exact absurd h hdb
  · exact absurd h hdc

open scoped Fin.CommRing in
private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v : Fin n) :
    (v - 1 : Fin n) ≠ v + 1 := by
  intro h
  have h2 : (2 : Fin n) = 0 := by
    calc (2 : Fin n) = (v + 1) - (v - 1) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  have hval : (2 : Fin n).val = 0 := congrArg Fin.val h2
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at hval; omega

open scoped Fin.CommRing in
private lemma cycleGraph_neighborSum_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n) (f : Fin n → ℕ)
    (v : Fin n) : (cycleGraph n).neighborSum f v = f (v - 1) + f (v + 1) := by
  have hN : (cycleGraph n).neighborFinset v = {v - 1, v + 1} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (eq_sub_of_add_eq (by rw [add_comm]))
    · rintro (rfl | rfl)
      · have h' := TauCeti.cycleGraph_adj_add_one hn (v - 1)
        rw [sub_add_cancel] at h'; exact h'.symm
      · exact TauCeti.cycleGraph_adj_add_one hn v
  rw [neighborSum_def, hN, Finset.sum_pair (fin_sub_one_ne_add_one hn v)]

private lemma cycleGraph_isProper_of_succ {n : ℕ} [NeZero n] {f : Fin n → ℕ}
    (hw : ∀ v : Fin n, (cycleGraph n).neighborSum f v ≠ (cycleGraph n).neighborSum f (v + 1)) :
    (cycleGraph n).IsProperNeighborSum f := by
  intro u v huv
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · exact hw u
  · exact (hw v).symm

private lemma cycleGraph_le_of_inj {n k : ℕ} [NeZero n] (f : Fin n → ℕ)
    (hbnd : ∀ v : Fin n, 1 ≤ f v ∧ f v ≤ n) (hinj : Function.Injective f)
    (hadj : ∀ v : Fin n,
      (cycleGraph n).neighborSum f v ≠ (cycleGraph n).neighborSum f (v + 1))
    {L : List ℕ} (hL : ∀ v : Fin n, (cycleGraph n).neighborSum f v ∈ L) (hlen : L.length ≤ k) :
    (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ k := by
  have hf : (cycleGraph n).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr
      ⟨bijOn_Icc_of_inj_bnd (fun v ↦ by simpa using hbnd v) hinj,
        cycleGraph_isProper_of_succ hadj⟩
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
    (Nat.cast_le.mpr ((ncard_le_of_mem_list hL).trans hlen))

open scoped Fin.CommRing in
private lemma cycleGraph_witness_list {n : ℕ} [NeZero n] (k : ℕ) (f : Fin n → ℕ) (L : List ℕ)
    (hn : 3 ≤ n := by decide) (hbnd : ∀ v : Fin n, 1 ≤ f v ∧ f v ≤ n := by decide)
    (hnodup : (List.ofFn f).Nodup := by decide)
    (hadj : ∀ v : Fin n, f (v - 1) + f (v + 1) ≠ f v + f (v + 2) := by decide)
    (hL : ∀ v : Fin n, f (v - 1) + f (v + 1) ∈ L := by decide) (hlen : L.length ≤ k := by decide) :
    (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ k := by
  have hsum : ∀ v : Fin n, (cycleGraph n).neighborSum f v = f (v - 1) + f (v + 1) :=
    cycleGraph_neighborSum_eq hn f
  refine cycleGraph_le_of_inj f hbnd (List.nodup_ofFn.mp hnodup) (fun v ↦ ?_)
    (fun v ↦ by rw [hsum v]; exact hL v) hlen
  rw [hsum v, hsum (v + 1), show (v + 1 : Fin n) - 1 = v by ring,
    show (v + 1 : Fin n) + 1 = v + 2 by ring]
  exact hadj v

private def pathWeight {n : ℕ} (f : Fin n → ℕ) (v : Fin n) : ℕ :=
  (if h0 : 0 < v.val then f ⟨v.val - 1, by omega⟩ else 0) +
    (if hn : v.val + 1 < n then f ⟨v.val + 1, hn⟩ else 0)

private lemma pathGraph_neighborSum_eq {n : ℕ} (f : Fin n → ℕ) (v : Fin n) :
    (pathGraph n).neighborSum f v = pathWeight f v := by
  have hN : (pathGraph n).neighborFinset v =
      (if h0 : 0 < v.val then {⟨v.val - 1, by omega⟩} else ∅) ∪
        (if hn : v.val + 1 < n then {⟨v.val + 1, hn⟩} else ∅) := by
    ext w; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_union]
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  have hdisj : Disjoint (if h0 : 0 < v.val then {⟨v.val - 1, by omega⟩} else (∅ : Finset (Fin n)))
      (if hn : v.val + 1 < n then {⟨v.val + 1, hn⟩} else ∅) := by
    split_ifs <;> simp [Fin.ext_iff]
  rw [neighborSum_def, hN, Finset.sum_union hdisj]
  dsimp [pathWeight]; congr 1 <;> split_ifs <;> simp

private lemma pathGraph_isProper_of_succ {n : ℕ} {f : Fin n → ℕ}
    (hw : ∀ i : ℕ, (hi : i + 1 < n) →
      (pathGraph n).neighborSum f ⟨i, by omega⟩ ≠ (pathGraph n).neighborSum f ⟨i + 1, hi⟩) :
    (pathGraph n).IsProperNeighborSum f := by
  intro u v huv; rw [pathGraph_adj] at huv
  rcases huv with h | h
  · have hv : v = ⟨u.val + 1, by omega⟩ := Fin.ext h.symm; rw [hv]; exact hw u.val (by omega)
  · have hu : u = ⟨v.val + 1, by omega⟩ := Fin.ext h.symm
    rw [hu]; exact (hw v.val (by omega)).symm

private lemma pathGraph_le_of_inj {n k : ℕ} (f : Fin n → ℕ)
    (hbnd : ∀ v : Fin n, 1 ≤ f v ∧ f v ≤ n) (hinj : Function.Injective f)
    (hadj : ∀ i : ℕ, (hi : i + 1 < n) → pathWeight f ⟨i, by omega⟩ ≠ pathWeight f ⟨i + 1, hi⟩)
    {L : List ℕ} (hL : ∀ v : Fin n, pathWeight f v ∈ L) (hlen : L.length ≤ k) :
    (pathGraph n).localDistanceAntimagicChromaticNumber ≤ k := by
  have hsum := pathGraph_neighborSum_eq f
  have hf : (pathGraph n).IsLocalDistanceAntimagicLabeling f :=
    isLocalDistanceAntimagicLabeling_iff.mpr
      ⟨bijOn_Icc_of_inj_bnd (fun v ↦ by simpa using hbnd v) hinj,
        pathGraph_isProper_of_succ fun i hi ↦ by rw [hsum, hsum]; exact hadj i hi⟩
  exact (localDistanceAntimagicChromaticNumber_le_of_labeling hf).trans
    (Nat.cast_le.mpr ((ncard_le_of_mem_list fun v ↦ by rw [hsum]; exact hL v).trans hlen))

private lemma pathGraph_witness_list {n : ℕ} (k : ℕ) (f : Fin n → ℕ) (L : List ℕ)
    (hbnd : ∀ v : Fin n, 1 ≤ f v ∧ f v ≤ n := by decide)
    (hnodup : (List.ofFn f).Nodup := by decide)
    (hadj : ∀ v : Fin n, (hv : v.val + 1 < n) →
      pathWeight f v ≠ pathWeight f ⟨v.val + 1, hv⟩ := by decide)
    (hL : ∀ v : Fin n, pathWeight f v ∈ L := by decide) (hlen : L.length ≤ k := by decide) :
    (pathGraph n).localDistanceAntimagicChromaticNumber ≤ k :=
  pathGraph_le_of_inj f hbnd (List.nodup_ofFn.mp hnodup) (fun i hi ↦ hadj ⟨i, by omega⟩ hi) hL hlen

/-! ### 3. Cycle Lower Bounds -/

open scoped Fin.CommRing in
private lemma cycleGraph_weight_ne_add_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) {f : Fin n → ℕ}
    (hf : (cycleGraph n).IsLocalDistanceAntimagicLabeling f) (i : Fin n) :
    (cycleGraph n).neighborSum f i ≠ (cycleGraph n).neighborSum f (i + 2) := by
  have hn3 : 3 ≤ n := by omega
  rw [cycleGraph_neighborSum_eq hn3 f i, cycleGraph_neighborSum_eq hn3 f (i + 2),
    show (i + 2 : Fin n) - 1 = i + 1 by ring, show (i + 2 : Fin n) + 1 = i + 3 by ring]
  intro heq
  have h4 : (4 : Fin n) = 0 := by
    calc (4 : Fin n) = (i + 3) - (i - 1) := by ring
      _ = 0 := sub_eq_zero.mpr (hf.injective (by omega : f (i - 1) = f (i + 3))).symm
  have hval : (4 : Fin n).val = 0 := congrArg Fin.val h4
  rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at hval; omega

open scoped Fin.CommRing in
/-- Lower bound `3 ≤ χ_ld(C_n)` for `n = 3` or `n ≥ 5`. -/
theorem three_le_localDistanceAntimagicChromaticNumber_cycleGraph {n : ℕ}
    (hn : n = 3 ∨ 5 ≤ n) :
    3 ≤ (cycleGraph n).localDistanceAntimagicChromaticNumber := by
  rcases hn with rfl | hn5
  · rw [cycleGraph_three_eq_top, localDistanceAntimagicChromaticNumber_top, Fintype.card_fin]
    norm_num
  · let _ : NeZero n := ⟨by omega⟩
    refine three_le_of_three_weights fun _ hf ↦ ⟨0, 1, 2, ?_, ?_, ?_⟩
    · simpa using hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by omega) 0)
    · rw [show (2 : Fin n) = 1 + 1 by ring]
      exact hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by omega) 1)
    · rw [show (2 : Fin n) = 0 + 2 by ring]; exact cycleGraph_weight_ne_add_two hn5 hf 0

open scoped Fin.CommRing in
private lemma cycleGraph_three_periodic_of_ncard_le_three {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {f : Fin n → ℕ} (hf : (cycleGraph n).IsLocalDistanceAntimagicLabeling f)
    (hnc : ((cycleGraph n).localDistanceWeightSet f).ncard ≤ 3) (i : Fin n) :
    (cycleGraph n).neighborSum f (i + 3) = (cycleGraph n).neighborSum f i :=
  weight_eq_of_ncard_le_three hnc
    (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by omega) i))
    (by rw [show i + 2 = (i + 1) + 1 by ring]
        exact hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by omega) (i + 1)))
    (cycleGraph_weight_ne_add_two hn hf i)
    (by rw [show i + 3 = (i + 1) + 2 by ring]
        exact (cycleGraph_weight_ne_add_two hn hf (i + 1)).symm)
    (by rw [show i + 3 = (i + 2) + 1 by ring]
        exact (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by omega) (i + 2))).symm)

private lemma cycleGraph_six_not_ncard_le_three {f : Fin 6 → ℕ}
    (hf : (cycleGraph 6).IsLocalDistanceAntimagicLabeling f)
    (hnc : ((cycleGraph 6).localDistanceWeightSet f).ncard ≤ 3) : False := by
  have hper := cycleGraph_three_periodic_of_ncard_le_three (by decide : 5 ≤ 6) hf hnc
  have h03 := (hper 0).symm; have h14 := (hper 1).symm; have h25 := (hper 2).symm
  rw [cycleGraph_neighborSum_eq (by decide) f, cycleGraph_neighborSum_eq (by decide) f]
    at h03 h14 h25
  change f 5 + f 1 = f 2 + f 4 at h03; change f 0 + f 2 = f 3 + f 5 at h14
  change f 1 + f 3 = f 4 + f 0 at h25
  exact absurd (hf.injective (by omega : f 0 = f 3)) (by decide)

open scoped Fin.CommRing in
/-- Lower bound `4 ≤ χ_ld(C_n)` for all `n ≥ 5` with `n ≠ 12`. -/
theorem four_le_localDistanceAntimagicChromaticNumber_cycleGraph {n : ℕ} (hn : 5 ≤ n)
    (hne : n ≠ 12) : 4 ≤ (cycleGraph n).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf; by_contra hlt
  have hnc : ((cycleGraph n).localDistanceWeightSet f).ncard ≤ 3 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  let _ : NeZero n := ⟨by omega⟩
  have hper := cycleGraph_three_periodic_of_ncard_le_three hn hf hnc
  have h12 : ∀ i : Fin n, f i = f (i + 12) := fun i ↦ by
    let w := (cycleGraph n).neighborSum f
    have hper6 : ∀ j : Fin n, w (j + 6) = w j := fun j ↦ by
      dsimp [w]; rw [show j + 6 = (j + 3) + 3 by ring, hper, hper]
    have hw : ∀ k : Fin n, w k = f (k - 1) + f (k + 1) := cycleGraph_neighborSum_eq (by omega) f
    have hL : f i + f (i + 6) + w (i + 3) = w (i + 1) + w (i + 5) := by
      rw [hw (i + 3), hw (i + 1), hw (i + 5)]; ring_nf
    have hR : f (i + 6) + f (i + 12) + w (i + 9) = w (i + 7) + w (i + 11) := by
      rw [hw (i + 9), hw (i + 7), hw (i + 11)]; ring_nf
    rw [show (i + 7 : Fin n) = (i + 1) + 6 by ring, hper6,
      show (i + 11 : Fin n) = (i + 5) + 6 by ring, hper6,
      show (i + 9 : Fin n) = (i + 3) + 6 by ring, hper6] at hR
    omega
  have hdvd : n ∣ 12 := Nat.dvd_of_mod_eq_zero <| by
    have hval : (12 : Fin n).val = 0 :=
      congrArg Fin.val (by simpa using (hf.injective (h12 0)).symm)
    simpa [Fin.coe_ofNat_eq_mod] using hval
  have hn6 : n = 6 := by have hle := Nat.le_of_dvd (by decide) hdvd; interval_cases n <;> simp_all
  subst hn6; exact cycleGraph_six_not_ncard_le_three hf hnc

open scoped Fin.CommRing in
/-- Exact lower bound `5 ≤ χ_ld(C_5)`. -/
theorem five_le_localDistanceAntimagicChromaticNumber_cycleGraph_five :
    5 ≤ (cycleGraph 5).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf
  have hwinj : Function.Injective ((cycleGraph 5).neighborSum f) := by
    intro u v heq; by_contra huv
    have hdiff : v - u = 1 ∨ v - u = 2 ∨ v - u = 3 ∨ v - u = 4 := by
      have hne0 : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      generalize hd : v - u = d; fin_cases d <;> simp_all
    rcases hdiff with h | h | h | h
    · exact hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) u)
        ((show v = u + 1 by rw [← h]; ring) ▸ heq)
    · exact cycleGraph_weight_ne_add_two (by decide) hf u
        ((show v = u + 2 by rw [← h]; ring) ▸ heq)
    · have hu : u = v + 2 :=
        (sub_eq_zero.mp (by rw [show v + 2 - u = (v - u) + 2 by ring, h]; decide)).symm
      exact (cycleGraph_weight_ne_add_two (by decide) hf v).symm (hu ▸ heq)
    · have hu : u = v + 1 :=
        (sub_eq_zero.mp (by rw [show v + 1 - u = (v - u) + 1 by ring, h]; decide)).symm
      exact (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) v)).symm (hu ▸ heq)
  rw [localDistanceWeightSet_def, ← Set.image_univ, Set.ncard_image_of_injective _ hwinj,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]; norm_num

open scoped Fin.CommRing in
private lemma cycleGraph_seven_eq_weight_cases {f : Fin 7 → ℕ}
    (hf : (cycleGraph 7).IsLocalDistanceAntimagicLabeling f) {i j : Fin 7}
    (heq : (cycleGraph 7).neighborSum f i = (cycleGraph 7).neighborSum f j) :
    j = i ∨ j = i + 3 ∨ j = i + 4 := by
  by_cases hij : j = i
  · exact Or.inl hij
  · have hdiff :
        j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
      have hne0 : j - i ≠ 0 := sub_ne_zero.mpr hij
      generalize hd : j - i = d; fin_cases d <;> simp_all
    rcases hdiff with h | h | h | h | h | h
    · exact absurd ((show j = i + 1 by rw [← h]; ring) ▸ heq)
        (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) i))
    · exact absurd ((show j = i + 2 by rw [← h]; ring) ▸ heq)
        (cycleGraph_weight_ne_add_two (by decide) hf i)
    · exact Or.inr (Or.inl (by rw [← h]; ring))
    · exact Or.inr (Or.inr (by rw [← h]; ring))
    · have hi : i = j + 2 :=
        (sub_eq_zero.mp (by rw [show j + 2 - i = (j - i) + 2 by ring, h]; decide)).symm
      exact absurd (hi ▸ heq).symm (cycleGraph_weight_ne_add_two (by decide) hf j)
    · have hi : i = j + 1 :=
        (sub_eq_zero.mp (by rw [show j + 1 - i = (j - i) + 1 by ring, h]; decide)).symm
      exact absurd (hi ▸ heq).symm
        (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) j))

private lemma fin7_no_quad_lt {g : Fin 7 → ℕ}
    (hb : ∀ i : Fin 7, 1 ≤ g i ∧ g i ≤ 7) (hinj : Function.Injective g)
    (hsum : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 = 28)
    (heq1 : g 0 + g 2 = g 3 + g 5) (heq2 : g 1 + g 3 = g 4 + g 6)
    (heq3 : g 2 + g 4 = g 5 + g 0) (hlt : g 3 < g 4) : False := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hb4 := hb 4; have hb5 := hb 5; have hb6 := hb 6
  have hcase : (g 3 = 2 ∧ g 4 = 4) ∨ (g 3 = 4 ∧ g 4 = 6) ∨ (g 3 = 2 ∧ g 4 = 6) := by omega
  rcases hcase with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rcases (by omega : g 2 = 1 ∨ g 2 = 2 ∨ g 2 = 3 ∨ g 2 = 4 ∨ g 2 = 5 ∨ g 2 = 6)
      with h2 | h2 | h2 | h2 | h2 | h2
    · exact hinj.ne (by decide : (5 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 0) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 4) (by omega)
    · exact hinj.ne (by decide : (6 : Fin 7) ≠ 0) (by omega)
    · exact hinj.ne (by decide : (6 : Fin 7) ≠ 3) (by omega)
  · rcases (by omega : g 2 = 1 ∨ g 2 = 2 ∨ g 2 = 3 ∨ g 2 = 4) with h2 | h2 | h2 | h2
    · exact hinj.ne (by decide : (6 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (1 : Fin 7) ≠ 0) (by omega)
    · exact hinj.ne (by decide : (5 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 3) (by omega)
  · rcases (by omega : g 2 = 1 ∨ g 2 = 2 ∨ g 2 = 3 ∨ g 2 = 4) with h2 | h2 | h2 | h2
    · exact hinj.ne (by decide : (6 : Fin 7) ≠ 0) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (6 : Fin 7) ≠ 3) (by omega)
    · exact hinj.ne (by decide : (2 : Fin 7) ≠ 0) (by omega)

private lemma fin7_no_quad_system {g : Fin 7 → ℕ}
    (hb : ∀ i : Fin 7, 1 ≤ g i ∧ g i ≤ 7) (hinj : Function.Injective g)
    (hsum : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 = 28)
    (heq1 : g 0 + g 2 = g 3 + g 5) (heq2 : g 1 + g 3 = g 4 + g 6)
    (heq3 : g 2 + g 4 = g 5 + g 0) : False := by
  rcases Nat.lt_trichotomy (g 3) (g 4) with hlt | heq | hgt
  · exact fin7_no_quad_lt hb hinj hsum heq1 heq2 heq3 hlt
  · exact hinj.ne (by decide : (3 : Fin 7) ≠ 4) heq
  · let g' : Fin 7 → ℕ := ![g 0, g 6, g 5, g 4, g 3, g 2, g 1]
    have hperm : ∀ i : Fin 7, ∃ j : Fin 7, g' i = g j := fun i ↦ by fin_cases i <;> exact ⟨_, rfl⟩
    have hinj' : Function.Injective g' := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [g'] at hij <;>
        first | rfl | exact absurd (hinj hij) (by decide)
    exact fin7_no_quad_lt (fun i ↦ let ⟨j, hj⟩ := hperm i; hj ▸ hb j) hinj'
      (by dsimp [g']; omega) (by dsimp [g']; omega) (by dsimp [g']; omega)
      (by dsimp [g']; omega) hgt

open scoped Fin.CommRing in
/-- Exact lower bound `5 ≤ χ_ld(C_7)`. -/
theorem five_le_localDistanceAntimagicChromaticNumber_cycleGraph_seven :
    5 ≤ (cycleGraph 7).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf; by_contra hlt
  have hnc : ((cycleGraph 7).localDistanceWeightSet f).ncard ≤ 4 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  let w := (cycleGraph 7).neighborSum f
  set S := Finset.univ.image w
  have himg_card : S.card ≤ 4 := by simpa [ncard_weightSet_eq_card_image, S] using hnc
  let fib := fun c : ℕ ↦ (Finset.univ.filter fun i : Fin 7 ↦ w i = c).card
  have hle2 : ∀ c : ℕ, fib c ≤ 2 := fun c ↦ by
    by_contra hgt
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (by omega : 2 < fib c)
    rw [Finset.mem_filter] at ha hb hd
    have hba := (cycleGraph_seven_eq_weight_cases hf (ha.2.trans hb.2.symm)).resolve_left hab.symm
    have hda := (cycleGraph_seven_eq_weight_cases hf (ha.2.trans hd.2.symm)).resolve_left had.symm
    rcases hba with rfl | rfl <;> rcases hda with rfl | rfl
    · exact hbd rfl
    · have hadj := hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) (a + 3))
      rw [show a + 3 + 1 = a + 4 by ring] at hadj; exact hadj (hb.2.trans hd.2.symm)
    · have hadj := hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) (a + 3))
      rw [show a + 3 + 1 = a + 4 by ring] at hadj; exact hadj (hd.2.trans hb.2.symm)
    · exact hbd rfl
  have hex_unique : ∃ s : Fin 7, ∀ j : Fin 7, w j = w s → j = s := by
    by_contra hno; push Not at hno
    have hcard2 : ∀ c ∈ S, fib c = 2 := fun c hc ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hc; obtain ⟨j, hj, hjs⟩ := hno s
      exact le_antisymm (hle2 _) (Finset.one_lt_card.mpr ⟨s, by simp, j, by simp [hj], hjs.symm⟩)
    have hsum : ∑ c ∈ S, fib c = 7 := by rw [Finset.sum_card_fiberwise_eq_card_filter]; simp [S]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul] at hsum; omega
  obtain ⟨s, hs⟩ := hex_unique
  have hadd_ne : ∀ a : Fin 7, a ≠ 0 → s + a ≠ s := fun a ha h ↦
    ha (by simpa using congrArg (· - s) h)
  have hpartner : ∀ j : Fin 7, j ≠ s → ∃ k : Fin 7, k ≠ j ∧ w k = w j := fun j hjs ↦ by
    by_contra huniq; push Not at huniq
    have hws : w s ∈ S := Finset.mem_image_of_mem w (Finset.mem_univ _)
    have hwj_er : w j ∈ S.erase (w s) :=
      Finset.mem_erase.mpr ⟨fun h ↦ hjs (hs j h), Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hfib : ∀ x : Fin 7, (∀ i, w i = w x → i = x) → fib (w x) = 1 := fun x hx ↦
      Finset.card_eq_one.mpr ⟨x, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by simp, fun i hi ↦ hx i (Finset.mem_filter.mp hi).2⟩⟩
    have hfib_s := hfib s hs; have hfib_j := hfib j fun i hi ↦ by_contra fun hij ↦ huniq i hij hi
    have hsum : ∑ c ∈ S, fib c = 7 := by rw [Finset.sum_card_fiberwise_eq_card_filter]; simp [S]
    have h1 := Finset.add_sum_erase S fib hws
    have h2 := Finset.add_sum_erase (S.erase (w s)) fib hwj_er
    have hle_rem : ∑ c ∈ (S.erase (w s)).erase (w j), fib c ≤
        ∑ _ ∈ (S.erase (w s)).erase (w j), 2 := Finset.sum_le_sum fun c _ ↦ hle2 c
    rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hwj_er,
      Finset.card_erase_of_mem hws] at hle_rem; omega
  have h14 : w (s + 1) = w (s + 4) := by
    obtain ⟨k, hkj, hwk⟩ := hpartner (s + 4) (hadd_ne 4 (by decide))
    rcases (cycleGraph_seven_eq_weight_cases hf hwk.symm).resolve_left hkj with rfl | rfl
    · rw [add_assoc, show (4 + 3 : Fin 7) = 0 by decide, add_zero] at hwk
      exact absurd (hs _ hwk.symm) (hadd_ne 4 (by decide))
    · rw [add_assoc, show (4 + 4 : Fin 7) = 1 by decide] at hwk; exact hwk
  have h36 : w (s + 3) = w (s + 6) := by
    obtain ⟨k, hkj, hwk⟩ := hpartner (s + 3) (hadd_ne 3 (by decide))
    rcases (cycleGraph_seven_eq_weight_cases hf hwk.symm).resolve_left hkj with rfl | rfl
    · rw [show s + 3 + 3 = s + 6 by ring] at hwk; exact hwk.symm
    · rw [add_assoc, show (3 + 4 : Fin 7) = 0 by decide, add_zero] at hwk
      exact absurd (hs _ hwk.symm) (hadd_ne 3 (by decide))
  have h25 : w (s + 2) = w (s + 5) := by
    obtain ⟨k, hkj, hwk⟩ := hpartner (s + 2) (hadd_ne 2 (by decide))
    rcases (cycleGraph_seven_eq_weight_cases hf hwk.symm).resolve_left hkj with rfl | rfl
    · rw [show s + 2 + 3 = s + 5 by ring] at hwk; exact hwk.symm
    · rw [show s + 2 + 4 = s + 6 by ring] at hwk
      have hadj := hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) (s + 2))
      rw [show s + 2 + 1 = s + 3 by ring] at hadj; exact absurd (hwk.symm.trans h36.symm) hadj
  let g : Fin 7 → ℕ := fun i ↦ f (s + i)
  have hg_bnd : ∀ i : Fin 7, 1 ≤ g i ∧ g i ≤ 7 := fun i ↦
    ⟨hf.one_le (s + i), by simpa using hf.le_card (s + i)⟩
  have hg_inj : Function.Injective g := fun i j h ↦ add_left_cancel (hf.injective h)
  have hg_sum : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 = 28 := by
    have htot := hf.two_mul_sum_eq; rw [Fintype.card_fin] at htot
    have hsh : ∑ i : Fin 7, g i = ∑ v : Fin 7, f v := Equiv.sum_comp (Equiv.addLeft s) f
    have hsum_exp : ∑ i : Fin 7, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 := by
      simp [Fin.sum_univ_succ, add_assoc]
    omega
  have hw_eq : ∀ i : Fin 7, w (s + i) = g (i - 1) + g (i + 1) := fun i ↦ by
    dsimp [w, g]; rw [cycleGraph_neighborSum_eq (by decide) f (s + i)]; congr 1 <;> ring_nf
  rw [hw_eq 1, hw_eq 4] at h14; rw [hw_eq 2, hw_eq 5] at h25; rw [hw_eq 3, hw_eq 6] at h36
  exact fin7_no_quad_system hg_bnd hg_inj hg_sum h14 h25 h36

open scoped Fin.CommRing in
private lemma cycleGraph_nine_eq_weight_cases {f : Fin 9 → ℕ}
    (hf : (cycleGraph 9).IsLocalDistanceAntimagicLabeling f) {i j : Fin 9}
    (heq : (cycleGraph 9).neighborSum f i = (cycleGraph 9).neighborSum f j) :
    j = i ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 ∨ j = i + 6 := by
  by_cases hij : j = i
  · exact Or.inl hij
  · have hdiff : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨
        j - i = 5 ∨ j - i = 6 ∨ j - i = 7 ∨ j - i = 8 := by
      have hne0 : j - i ≠ 0 := sub_ne_zero.mpr hij
      generalize hd : j - i = d; fin_cases d <;> simp_all
    rcases hdiff with h | h | h | h | h | h | h | h
    · exact absurd ((show j = i + 1 by rw [← h]; ring) ▸ heq)
        (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) i))
    · exact absurd ((show j = i + 2 by rw [← h]; ring) ▸ heq)
        (cycleGraph_weight_ne_add_two (by decide) hf i)
    · exact Or.inr (Or.inl (by rw [← h]; ring))
    · exact Or.inr (Or.inr (Or.inl (by rw [← h]; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h]; ring))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← h]; ring))))
    · have hi : i = j + 2 :=
        (sub_eq_zero.mp (by rw [show j + 2 - i = (j - i) + 2 by ring, h]; decide)).symm
      exact absurd (hi ▸ heq).symm (cycleGraph_weight_ne_add_two (by decide) hf j)
    · have hi : i = j + 1 :=
        (sub_eq_zero.mp (by rw [show j + 1 - i = (j - i) + 1 by ring, h]; decide)).symm
      exact absurd (hi ▸ heq).symm
        (hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) j))

private lemma fin9_triple_diff {x y : Fin 9}
    (hx : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) (hy : y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6)
    (hxy : y - x = 3 ∨ y - x = 4 ∨ y - x = 5 ∨ y - x = 6) :
    (x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 3) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    revert hxy <;> decide

private lemma odd_ap_of_mod3 {a b c : ℕ}
    (ha : 1 ≤ a ∧ a ≤ 9 ∧ a % 2 = 1) (hb : 1 ≤ b ∧ b ≤ 9 ∧ b % 2 = 1)
    (hc : 1 ≤ c ∧ c ≤ 9 ∧ c % 2 = 1) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h3 : (a + b + c) % 3 = 0) : a + b = 2 * c ∨ a + c = 2 * b ∨ b + c = 2 * a := by
  have h5_aux : ∀ x y z : ℕ, 1 ≤ y → y ≤ 9 → y % 2 = 1 → 1 ≤ z → z ≤ 9 → z % 2 = 1 →
      y ≠ z → (x + y + z) % 3 = 0 → x = 5 →
      x + y = 2 * z ∨ x + z = 2 * y ∨ y + z = 2 * x := by
    intro x y z _ _ _ _ _ _ hyz hxyz hx; subst hx
    have hy' : y = 1 ∨ y = 3 ∨ y = 7 ∨ y = 9 := by omega
    have hz' : z = 1 ∨ z = 3 ∨ z = 7 ∨ z = 9 := by omega
    rcases hy' with rfl | rfl | rfl | rfl <;> rcases hz' with rfl | rfl | rfl | rfl <;> omega
  have hmod : a = 5 ∨ b = 5 ∨ c = 5 := by
    by_contra hno
    have hna : a % 3 = 0 ∨ a % 3 = 1 := by omega
    have hnb : b % 3 = 0 ∨ b % 3 = 1 := by omega
    have hnc : c % 3 = 0 ∨ c % 3 = 1 := by omega
    rcases hna with ha0 | ha1 <;> rcases hnb with hb0 | hb1 <;> rcases hnc with hc0 | hc1 <;> omega
  rcases hmod with h5 | h5 | h5
  · exact h5_aux a b c hb.1 hb.2.1 hb.2.2 hc.1 hc.2.1 hc.2.2 hbc h3 h5
  · have := h5_aux b a c ha.1 ha.2.1 ha.2.2 hc.1 hc.2.1 hc.2.2 hac (by omega) h5; omega
  · have := h5_aux c a b ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2 hab (by omega) h5; omega

private lemma fin9_no_system {g : Fin 9 → ℕ}
    (hb : ∀ i : Fin 9, 1 ≤ g i ∧ g i ≤ 9) (hinj : Function.Injective g)
    (hsum : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 = 45)
    (hw03 : g 8 + g 1 = g 2 + g 4) (hw06 : g 8 + g 1 = g 5 + g 7)
    (hw15 : g 0 + g 2 = g 4 + g 6) (hw27 : g 1 + g 3 = g 6 + g 8)
    (hw48 : g 3 + g 5 = g 7 + g 0) : False := by
  have hb0 := hb 0; have hb3 := hb 3; have hb6 := hb 6
  have hap := odd_ap_of_mod3 ⟨hb0.1, hb0.2, by omega⟩ ⟨hb3.1, hb3.2, by omega⟩
    ⟨hb6.1, hb6.2, by omega⟩ (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (by omega)
  rcases hap with h | h | h
  · exact hinj.ne (by decide : (8 : Fin 9) ≠ 2) (by omega)
  · exact hinj.ne (by decide : (8 : Fin 9) ≠ 5) (by omega)
  · exact hinj.ne (by decide : (4 : Fin 9) ≠ 7) (by omega)

open scoped Fin.CommRing in
/-- Exact lower bound `5 ≤ χ_ld(C_9)`. -/
theorem five_le_localDistanceAntimagicChromaticNumber_cycleGraph_nine :
    5 ≤ (cycleGraph 9).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf; by_contra hlt
  have hnc : ((cycleGraph 9).localDistanceWeightSet f).ncard ≤ 4 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  let w := (cycleGraph 9).neighborSum f; set S := Finset.univ.image w
  have hScard : S.card ≤ 4 := by simpa [ncard_weightSet_eq_card_image, S] using hnc
  have hex3 : ∃ c ∈ S, 3 ≤ (Finset.univ.filter fun i : Fin 9 ↦ w i = c).card := by
    by_contra hno; push Not at hno
    have hsum : ∑ c ∈ S, (Finset.univ.filter fun i : Fin 9 ↦ w i = c).card = 9 := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]; simp [S]
    have hle : ∑ c ∈ S, (Finset.univ.filter fun i : Fin 9 ↦ w i = c).card ≤ ∑ _ ∈ S, 2 :=
      Finset.sum_le_sum fun c hc ↦ Nat.lt_succ_iff.mp (hno c hc)
    rw [Finset.sum_const, smul_eq_mul] at hle; omega
  obtain ⟨c, _, hc3⟩ := hex3
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp
    (by omega : 2 < (Finset.univ.filter fun i : Fin 9 ↦ w i = c).card)
  rw [Finset.mem_filter] at ha hb hd
  have hdiff : ∀ {x y : Fin 9}, x ≠ y → w x = w y →
      y - x = 3 ∨ y - x = 4 ∨ y - x = 5 ∨ y - x = 6 := fun hxy heq ↦ by
    rcases (cycleGraph_nine_eq_weight_cases hf heq).resolve_left hxy.symm
      with h | h | h | h <;> rw [h] <;> simp
  have hdb : (d - a) - (b - a) = 3 ∨ (d - a) - (b - a) = 4 ∨
      (d - a) - (b - a) = 5 ∨ (d - a) - (b - a) = 6 := by
    rw [show (d - a) - (b - a) = d - b by ring]; exact hdiff hbd (hb.2.trans hd.2.symm)
  have hpair : w a = w (a + 3) ∧ w a = w (a + 6) := by
    rcases fin9_triple_diff (hdiff hab (ha.2.trans hb.2.symm))
        (hdiff had (ha.2.trans hd.2.symm)) hdb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(by rw [← h1]; ring : b = a + 3) ▸ ha.2.trans hb.2.symm,
        (by rw [← h2]; ring : d = a + 6) ▸ ha.2.trans hd.2.symm⟩
    · exact ⟨(by rw [← h2]; ring : d = a + 3) ▸ ha.2.trans hd.2.symm,
        (by rw [← h1]; ring : b = a + 6) ▸ ha.2.trans hb.2.symm⟩
  let g : Fin 9 → ℕ := fun i ↦ f (a + i)
  have hg_bnd : ∀ i : Fin 9, 1 ≤ g i ∧ g i ≤ 9 := fun i ↦
    ⟨hf.one_le (a + i), by simpa using hf.le_card (a + i)⟩
  have hg_inj : Function.Injective g := fun i j h ↦ add_left_cancel (hf.injective h)
  have hsum_exp : g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 = 45 := by
    have htot := hf.two_mul_sum_eq; rw [Fintype.card_fin] at htot
    have hsh : ∑ i : Fin 9, g i = ∑ v : Fin 9, f v := Equiv.sum_comp (Equiv.addLeft a) f
    have hexp : ∑ i : Fin 9, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 := by
      simp [Fin.sum_univ_succ, add_assoc]
    omega
  let wg : Fin 9 → ℕ := fun i ↦ w (a + i)
  have hwg_eq : ∀ i j k : Fin 9, j = i - 1 → k = i + 1 → wg i = g j + g k := by
    rintro i _ _ rfl rfl
    dsimp [wg, w, g]; rw [cycleGraph_neighborSum_eq (by decide) f (a + i)]; congr 1 <;> ring_nf
  have hw0 := hwg_eq 0 8 1 rfl rfl; have hw1 := hwg_eq 1 0 2 rfl rfl
  have hw2 := hwg_eq 2 1 3 rfl rfl; have hw3 := hwg_eq 3 2 4 rfl rfl
  have hw4 := hwg_eq 4 3 5 rfl rfl; have hw5 := hwg_eq 5 4 6 rfl rfl
  have hw6 := hwg_eq 6 5 7 rfl rfl; have hw7 := hwg_eq 7 6 8 rfl rfl
  have hw8 := hwg_eq 8 7 0 rfl rfl
  have hwg_adj : ∀ i : Fin 9, wg i ≠ wg (i + 1) := fun i h ↦
    hf.neighborSum_ne (TauCeti.cycleGraph_adj_add_one (by decide) (a + i))
      (by simpa [wg, add_assoc] using h)
  have hwg_two : ∀ i : Fin 9, wg i ≠ wg (i + 2) := fun i h ↦
    cycleGraph_weight_ne_add_two (by decide) hf (a + i) (by simpa [wg, add_assoc] using h)
  have hw03 : wg 0 = wg 3 := by simpa [wg] using hpair.1
  have hw06 : wg 0 = wg 6 := by simpa [wg] using hpair.2
  have h01 := hwg_adj 0; have h12 := hwg_adj 1; have h45 := hwg_adj 4
  have h57 := hwg_two 5; have h78 := hwg_adj 7
  have h02 : wg 0 ≠ wg 2 := fun h ↦ hwg_adj 2 (by rw [show (2 + 1 : Fin 9) = 3 by rfl, ← hw03, h])
  have h40 : wg 4 ≠ wg 0 := fun h ↦ hwg_adj 3 (by rw [show (3 + 1 : Fin 9) = 4 by rfl, ← hw03, h])
  have h50 : wg 5 ≠ wg 0 := fun h ↦ hwg_adj 5 (by rw [show (5 + 1 : Fin 9) = 6 by rfl, ← hw06, h])
  have h70 : wg 7 ≠ wg 0 := fun h ↦ hwg_adj 6 (by rw [show (6 + 1 : Fin 9) = 7 by rfl, ← hw06, h])
  have h80 : wg 8 ≠ wg 0 := by simpa using hwg_adj 8
  have h42 : wg 4 ≠ wg 2 := (hwg_two 2).symm
  have h81 : wg 8 ≠ wg 1 := by simpa [show (8 + 2 : Fin 9) = 1 by rfl] using hwg_two 8
  let S' := Finset.univ.image wg
  have hS'_card : S'.card ≤ 4 := by
    refine (Finset.card_le_card fun x hx ↦ ?_).trans hScard
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem w (Finset.mem_univ (a + i))
  let T := ((S'.erase (wg 0)).erase (wg 1)).erase (wg 2)
  have hT_le : T.card ≤ 1 := by
    have h0 : wg 0 ∈ S' := Finset.mem_image_of_mem wg (Finset.mem_univ 0)
    have h1 : wg 1 ∈ S'.erase (wg 0) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_image_of_mem wg (Finset.mem_univ 1)⟩
    have h2 : wg 2 ∈ (S'.erase (wg 0)).erase (wg 1) := Finset.mem_erase.mpr
      ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_image_of_mem wg (Finset.mem_univ 2)⟩⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0]
    omega
  have hT_eq : ∀ {x y : ℕ}, x ∈ T → y ∈ T → x = y := fun hx hy ↦
    Finset.card_le_one.mp hT_le _ hx _ hy
  have hmem_T : ∀ {i : Fin 9}, wg i ≠ wg 0 → wg i ≠ wg 1 → wg i ≠ wg 2 → wg i ∈ T :=
    fun hi0 hi1 hi2 ↦ Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1,
      Finset.mem_erase.mpr ⟨hi0, Finset.mem_image_of_mem wg (Finset.mem_univ _)⟩⟩⟩
  have c4 : wg 4 = wg 1 ∨ wg 4 ∈ T :=
    if h : wg 4 = wg 1 then Or.inl h else Or.inr (hmem_T h40 h h42)
  have c5 : wg 5 = wg 1 ∨ wg 5 = wg 2 ∨ wg 5 ∈ T :=
    if h1 : wg 5 = wg 1 then Or.inl h1
    else if h2 : wg 5 = wg 2 then Or.inr (Or.inl h2) else Or.inr (Or.inr (hmem_T h50 h1 h2))
  have c7 : wg 7 = wg 1 ∨ wg 7 = wg 2 ∨ wg 7 ∈ T :=
    if h1 : wg 7 = wg 1 then Or.inl h1
    else if h2 : wg 7 = wg 2 then Or.inr (Or.inl h2) else Or.inr (Or.inr (hmem_T h70 h1 h2))
  have c8 : wg 8 = wg 2 ∨ wg 8 ∈ T :=
    if h : wg 8 = wg 2 then Or.inl h else Or.inr (hmem_T h80 h81 h)
  have k1 : wg 4 = wg 7 → wg 8 = wg 2 → False := fun _ _ ↦
    hg_inj.ne (by decide : (0 : Fin 9) ≠ 6) (by omega)
  have k2 : wg 4 = wg 7 → wg 5 = wg 2 → False := fun _ _ ↦
    hg_inj.ne (by decide : (4 : Fin 9) ≠ 7) (by omega)
  have k3 : wg 4 = wg 1 → wg 8 = wg 5 → False := fun _ _ ↦
    hg_inj.ne (by decide : (3 : Fin 9) ≠ 6) (by omega)
  have k4 : wg 4 = wg 1 → wg 5 = wg 2 → wg 8 = wg 2 → False := fun _ _ _ ↦
    hg_inj.ne (by decide : (3 : Fin 9) ≠ 6) (by omega)
  have k5 : wg 7 = wg 1 → wg 5 = wg 2 → False := fun _ _ ↦
    hg_inj.ne (by decide : (0 : Fin 9) ≠ 3) (by omega)
  have good : wg 1 = wg 5 ∧ wg 2 = wg 7 ∧ wg 4 = wg 8 := by
    rcases c4 with h41 | h4T <;> rcases c5 with h51 | h52 | h5T <;>
      rcases c7 with h71 | h72 | h7T <;> rcases c8 with h82 | h8T
    all_goals first
      | exact absurd (h41.trans h51.symm) h45 | exact absurd (h51.trans h71.symm) h57
      | exact absurd (h52.trans h72.symm) h57 | exact absurd (h72.trans h82.symm) h78
      | exact absurd (hT_eq h4T h5T) h45 | exact absurd (hT_eq h5T h7T) h57
      | exact absurd (hT_eq h7T h8T) h78 | exact False.elim (k1 (hT_eq h4T h7T) h82)
      | exact False.elim (k1 (h41.trans h71.symm) h82)
      | exact False.elim (k2 (h41.trans h71.symm) h52)
      | exact False.elim (k3 h41 (hT_eq h8T h5T)) | exact False.elim (k4 h41 h52 h82)
      | exact False.elim (k5 h71 h52) | exact ⟨h51.symm, h72.symm, hT_eq h4T h8T⟩
  rw [hw0, hw3] at hw03; rw [hw0, hw6] at hw06
  rw [hw1, hw5, hw2, hw7, hw4, hw8] at good
  exact fin9_no_system hg_bnd hg_inj hsum_exp hw03 hw06 good.1 good.2.1 good.2.2

/-! ### 4. Exact Cycle Results (`C_3` to `C_14`) and General Cycle Upper Bound -/

/-- Exact value `χ_ld(C_3) = 3`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_three :
    (cycleGraph 3).localDistanceAntimagicChromaticNumber = 3 := by
  rw [cycleGraph_three_eq_top, localDistanceAntimagicChromaticNumber_top, Fintype.card_fin]
  norm_num

/-- Exact value `χ_ld(C_4) = 2`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_four :
    (cycleGraph 4).localDistanceAntimagicChromaticNumber = 2 :=
  le_antisymm (cycleGraph_witness_list 2 ![3, 1, 4, 2] [3, 7])
    (two_le_of_adj (TauCeti.cycleGraph_adj_add_one (by decide) 0))

/-- Exact value `χ_ld(C_5) = 5`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_five :
    (cycleGraph 5).localDistanceAntimagicChromaticNumber = 5 :=
  le_antisymm (cycleGraph_witness_list 5 ![1, 2, 3, 4, 5] [4, 5, 6, 7, 8])
    five_le_localDistanceAntimagicChromaticNumber_cycleGraph_five

/-- Exact value `χ_ld(C_6) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_six :
    (cycleGraph 6).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (cycleGraph_witness_list 4 ![6, 4, 2, 3, 1, 5] [3, 7, 8, 9])
    (four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide))

/-- Exact value `χ_ld(C_7) = 5`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_seven :
    (cycleGraph 7).localDistanceAntimagicChromaticNumber = 5 :=
  le_antisymm (cycleGraph_witness_list 5 ![1, 7, 6, 2, 5, 3, 4] [4, 5, 7, 9, 11])
    five_le_localDistanceAntimagicChromaticNumber_cycleGraph_seven

/-- Exact value `χ_ld(C_8) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_eight :
    (cycleGraph 8).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (cycleGraph_witness_list 4 ![7, 3, 6, 8, 1, 5, 4, 2] [5, 7, 11, 13])
    (four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide))

/-- Exact value `χ_ld(C_9) = 5`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_nine :
    (cycleGraph 9).localDistanceAntimagicChromaticNumber = 5 :=
  le_antisymm (cycleGraph_witness_list 5 ![8, 3, 2, 4, 7, 6, 5, 1, 9] [7, 9, 10, 12, 14])
    five_le_localDistanceAntimagicChromaticNumber_cycleGraph_nine

/-- Exact value `χ_ld(C_10) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_ten :
    (cycleGraph 10).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (cycleGraph_witness_list 4 ![6, 5, 1, 7, 9, 8, 3, 2, 4, 10] [7, 10, 12, 15])
    (four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide))

/-- Exact bounds `4 ≤ χ_ld(C_11) ≤ 5`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_eleven :
    4 ≤ (cycleGraph 11).localDistanceAntimagicChromaticNumber ∧
      (cycleGraph 11).localDistanceAntimagicChromaticNumber ≤ 5 :=
  ⟨four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide),
    cycleGraph_witness_list 5 ![1, 2, 6, 9, 7, 5, 4, 8, 3, 10, 11] [7, 11, 13, 14, 18]⟩

/-- Exact value `χ_ld(C_12) = 3`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_twelve :
    (cycleGraph 12).localDistanceAntimagicChromaticNumber = 3 :=
  le_antisymm (cycleGraph_witness_list 3 ![11, 3, 2, 12, 9, 1, 6, 10, 7, 5, 4, 8] [11, 13, 15])
    (three_le_localDistanceAntimagicChromaticNumber_cycleGraph (Or.inr (by decide)))

/-- Exact bounds `4 ≤ χ_ld(C_13) ≤ 5`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_thirteen :
    4 ≤ (cycleGraph 13).localDistanceAntimagicChromaticNumber ∧
      (cycleGraph 13).localDistanceAntimagicChromaticNumber ≤ 5 :=
  ⟨four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide),
    cycleGraph_witness_list 5 ![6, 4, 2, 13, 9, 7, 3, 10, 5, 1, 12, 11, 8] [8, 11, 12, 17, 20]⟩

/-- Exact value `χ_ld(C_14) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_fourteen :
    (cycleGraph 14).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm
    (cycleGraph_witness_list 4 ![3, 4, 13, 14, 1, 2, 11, 12, 5, 6, 7, 8, 9, 10] [12, 14, 16, 18])
    (four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by decide) (by decide))

private def oddSeq (k i : ℕ) : ℕ :=
  if i % 2 = 0 then k - i / 2 else i / 2 + 1

private lemma oddSeq_bnd {k i : ℕ} (hi : i < k) : 1 ≤ oddSeq k i ∧ oddSeq k i ≤ k := by
  dsimp [oddSeq]; split_ifs <;> omega

private lemma oddSeq_inj {k i j : ℕ} (hi : i < k) (hj : j < k) (heq : oddSeq k i = oddSeq k j) :
    i = j := by
  dsimp [oddSeq] at heq; split_ifs at heq <;> omega

private lemma oddSeq_add_succ {k i : ℕ} (hi : i + 1 < k) :
    oddSeq k i + oddSeq k (i + 1) = if i % 2 = 0 then k + 1 else k := by
  dsimp [oddSeq]; split_ifs <;> omega

private lemma oddSeq_pred_bounds {k : ℕ} (hk : 6 ≤ k) :
    3 ≤ oddSeq k (k - 1) ∧ oddSeq k (k - 1) ≤ k - 2 := by
  dsimp [oddSeq]; split_ifs <;> omega

private lemma fin_pred_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n} (hv : v.val = 0) :
    v - 1 = ⟨n - 1, by omega⟩ := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext; dsimp
  rw [Fin.val_sub, h1, hv, add_zero, Nat.mod_eq_of_lt (by omega)]

private lemma fin_pred_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n} (hv : 0 < v.val) :
    v - 1 = ⟨v.val - 1, by omega⟩ := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext; dsimp
  rw [Fin.val_sub, h1, show n - 1 + v.val = n + (v.val - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma fin_succ_last {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n} (hv : v.val + 1 = n) :
    v + 1 = ⟨0, by omega⟩ := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext; dsimp
  rw [Fin.val_add, h1, hv, Nat.mod_self]

private lemma fin_succ_lt {n : ℕ} [NeZero n] (hn : 2 ≤ n) {v : Fin n} (hv : v.val + 1 < n) :
    v + 1 = ⟨v.val + 1, hv⟩ := by
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)]
  apply Fin.ext; dsimp
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hv]

private def zigzagEvenFun (k : ℕ) (v : Fin (2 * k)) : ℕ :=
  if v.val % 2 = 0 then 2 * k + 1 - oddSeq k (v.val / 2) else oddSeq k (v.val / 2)

private lemma zigzagEvenFun_bnd {k : ℕ} (v : Fin (2 * k)) :
    1 ≤ zigzagEvenFun k v ∧ zigzagEvenFun k v ≤ 2 * k := by
  have hb := oddSeq_bnd (k := k) (i := v.val / 2) (by omega)
  dsimp [zigzagEvenFun]; split_ifs <;> omega

private lemma zigzagEvenFun_inj {k : ℕ} : Function.Injective (zigzagEvenFun k) := by
  intro u v heq
  have hu := oddSeq_bnd (k := k) (i := u.val / 2) (by omega)
  have hv := oddSeq_bnd (k := k) (i := v.val / 2) (by omega)
  dsimp [zigzagEvenFun] at heq; split_ifs at heq
  · have hq := oddSeq_inj (k := k) (i := u.val / 2) (j := v.val / 2)
      (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  · omega
  · omega
  · have hq := oddSeq_inj (k := k) (i := u.val / 2) (j := v.val / 2) (by omega) (by omega) heq
    exact Fin.ext (by omega)

private def zigzagEvenMid (k i : ℕ) : ℕ :=
  if i % 2 = 0 then (if (i / 2 - 1) % 2 = 0 then k + 1 else k)
  else (if (i / 2) % 2 = 0 then 3 * k + 1 else 3 * k + 2)

private lemma zigzagEvenMid_adj {k i : ℕ} (hk : 6 ≤ k) :
    zigzagEvenMid k i ≠ zigzagEvenMid k (i + 1) := by
  dsimp [zigzagEvenMid]; split_ifs <;> omega

private lemma zigzagEvenFun_interior {k : ℕ} (v : Fin (2 * k))
    (hgt : 0 < v.val) (hlt : v.val < 2 * k - 1) :
    zigzagEvenFun k ⟨v.val - 1, by omega⟩ + zigzagEvenFun k ⟨v.val + 1, by omega⟩ =
      zigzagEvenMid k v.val := by
  dsimp [zigzagEvenFun, zigzagEvenMid]
  by_cases hev : v.val % 2 = 0
  · have hadd := oddSeq_add_succ (k := k) (i := v.val / 2 - 1) (by omega)
    simp only [hev, ↓reduceIte, show (v.val - 1) % 2 = 1 by omega,
      show (v.val + 1) % 2 = 1 by omega, show (v.val - 1) / 2 = v.val / 2 - 1 by omega,
      show (v.val + 1) / 2 = v.val / 2 by omega, Nat.one_ne_zero]
    simpa [show v.val / 2 - 1 + 1 = v.val / 2 by omega] using hadd
  · have hadd := oddSeq_add_succ (k := k) (i := v.val / 2) (by omega)
    have hb1 := oddSeq_bnd (k := k) (i := v.val / 2) (by omega)
    have hb2 := oddSeq_bnd (k := k) (i := v.val / 2 + 1) (by omega)
    simp only [hev, ↓reduceIte, show (v.val - 1) % 2 = 0 by omega,
      show (v.val + 1) % 2 = 0 by omega, show (v.val - 1) / 2 = v.val / 2 by omega,
      show (v.val + 1) / 2 = v.val / 2 + 1 by omega]
    by_cases hpar : (v.val / 2) % 2 = 0 <;> simp [hpar] at hadd ⊢ <;> omega

private lemma zigzagEvenFun_cycle_le {k : ℕ} (hk : 6 ≤ k) :
    (cycleGraph (2 * k)).localDistanceAntimagicChromaticNumber ≤ 6 := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  let f := zigzagEvenFun k
  let w : Fin (2 * k) → ℕ := fun v ↦
    if v.val = 0 then oddSeq k (k - 1) + k
    else if v.val = 2 * k - 1 then 3 * k + 2 - oddSeq k (k - 1)
    else zigzagEvenMid k v.val
  have ⟨hb3, hbu⟩ := oddSeq_pred_bounds hk
  let L : List ℕ :=
    [k, k + 1, 3 * k + 1, 3 * k + 2, oddSeq k (k - 1) + k, 3 * k + 2 - oddSeq k (k - 1)]
  have hsum : ∀ v : Fin (2 * k), (cycleGraph (2 * k)).neighborSum f v = w v := fun v ↦ by
    rw [cycleGraph_neighborSum_eq (by omega) f v]
    have h0 : oddSeq k 0 = k := by simp [oddSeq]
    dsimp [w]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv', fin_pred_zero (by omega) rfl, fin_succ_lt (by omega) (by omega)]
      dsimp [f, zigzagEvenFun]
      rw [show (2 * k - 1) / 2 = k - 1 by omega, h0]; split_ifs <;> omega
    · by_cases hvl : v.val = 2 * k - 1
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        have hv' : v = ⟨2 * k - 1, by omega⟩ := Fin.ext hvl
        rw [hv', fin_pred_pos (by omega) (by dsimp; omega),
          fin_succ_last (by omega) (by dsimp; omega)]
        have hidx : (⟨(⟨2 * k - 1, by omega⟩ : Fin (2 * k)).val - 1, by omega⟩ : Fin (2 * k)) =
            ⟨2 * k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        dsimp [f]
        rw [hidx]
        dsimp [zigzagEvenFun]
        rw [show (2 * k - 2) / 2 = k - 1 by omega, h0]
        split_ifs <;> omega
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [fin_pred_pos (by omega) (by omega), fin_succ_lt (by omega) (by omega)]
        exact zigzagEvenFun_interior v (by omega) (by omega)
  have hL : ∀ v : Fin (2 * k), (cycleGraph (2 * k)).neighborSum f v ∈ L := fun v ↦ by
    rw [hsum v]; dsimp [w, zigzagEvenMid]; split_ifs <;> simp [L]
  have hadj : ∀ v : Fin (2 * k),
      (cycleGraph (2 * k)).neighborSum f v ≠ (cycleGraph (2 * k)).neighborSum f (v + 1) :=
    fun v ↦ by
      rw [hsum v, hsum (v + 1)]
      by_cases hv0 : v.val = 0
      · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]; split_ifs <;> try omega
        dsimp [zigzagEvenMid]; split_ifs <;> omega
      · by_cases hvl : v.val = 2 * k - 1
        · rw [fin_succ_last (by omega) (by omega)]; dsimp [w]; split_ifs; omega
        · by_cases hvm : v.val = 2 * k - 2
          · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]; split_ifs <;> try omega
            dsimp [zigzagEvenMid]; split_ifs <;> omega
          · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]
            split_ifs <;> first | omega | exact zigzagEvenMid_adj hk
  exact cycleGraph_le_of_inj f zigzagEvenFun_bnd zigzagEvenFun_inj hadj hL (by simp [L])

private def zigzagOddFun (k : ℕ) (v : Fin (2 * k + 1)) : ℕ :=
  if v.val % 2 = 0 then k + 2 - oddSeq (k + 1) (v.val / 2) else k + 1 + oddSeq k (v.val / 2)

private lemma zigzagOddFun_bnd {k : ℕ} (v : Fin (2 * k + 1)) :
    1 ≤ zigzagOddFun k v ∧ zigzagOddFun k v ≤ 2 * k + 1 := by
  dsimp [zigzagOddFun]; split_ifs
  · have hb := oddSeq_bnd (k := k + 1) (i := v.val / 2) (by omega); omega
  · have hb := oddSeq_bnd (k := k) (i := v.val / 2) (by omega); omega

private lemma zigzagOddFun_inj {k : ℕ} : Function.Injective (zigzagOddFun k) := by
  intro u v heq; dsimp [zigzagOddFun] at heq; split_ifs at heq
  · have hu := oddSeq_bnd (k := k + 1) (i := u.val / 2) (by omega)
    have hv := oddSeq_bnd (k := k + 1) (i := v.val / 2) (by omega)
    have hq := oddSeq_inj (k := k + 1) (i := u.val / 2) (j := v.val / 2)
      (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  · have hu := oddSeq_bnd (k := k + 1) (i := u.val / 2) (by omega)
    have hv := oddSeq_bnd (k := k) (i := v.val / 2) (by omega); omega
  · have hu := oddSeq_bnd (k := k) (i := u.val / 2) (by omega)
    have hv := oddSeq_bnd (k := k + 1) (i := v.val / 2) (by omega); omega
  · have hu := oddSeq_bnd (k := k) (i := u.val / 2) (by omega)
    have hv := oddSeq_bnd (k := k) (i := v.val / 2) (by omega)
    have hq := oddSeq_inj (k := k) (i := u.val / 2) (j := v.val / 2)
      (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)

private def zigzagOddMid (k i : ℕ) : ℕ :=
  if i % 2 = 0 then (if (i / 2 - 1) % 2 = 0 then 3 * k + 3 else 3 * k + 2)
  else (if (i / 2) % 2 = 0 then k + 2 else k + 3)

private lemma zigzagOddMid_adj {k i : ℕ} (hk : 6 ≤ k) :
    zigzagOddMid k i ≠ zigzagOddMid k (i + 1) := by
  dsimp [zigzagOddMid]; split_ifs <;> omega

private lemma zigzagOddFun_interior {k : ℕ} (v : Fin (2 * k + 1))
    (hgt : 0 < v.val) (hlt : v.val < 2 * k) :
    zigzagOddFun k ⟨v.val - 1, by omega⟩ + zigzagOddFun k ⟨v.val + 1, by omega⟩ =
      zigzagOddMid k v.val := by
  dsimp [zigzagOddFun, zigzagOddMid]
  by_cases hev : v.val % 2 = 0
  · have hadd := oddSeq_add_succ (k := k) (i := v.val / 2 - 1) (by omega)
    simp only [hev, ↓reduceIte, show (v.val - 1) % 2 = 1 by omega,
      show (v.val + 1) % 2 = 1 by omega, show (v.val - 1) / 2 = v.val / 2 - 1 by omega,
      show (v.val + 1) / 2 = v.val / 2 by omega, Nat.one_ne_zero]
    rw [show v.val / 2 - 1 + 1 = v.val / 2 by omega] at hadd
    by_cases hpar : (v.val / 2 - 1) % 2 = 0 <;> simp [hpar] at hadd ⊢ <;> omega
  · have hadd := oddSeq_add_succ (k := k + 1) (i := v.val / 2) (by omega)
    have hb1 := oddSeq_bnd (k := k + 1) (i := v.val / 2) (by omega)
    have hb2 := oddSeq_bnd (k := k + 1) (i := v.val / 2 + 1) (by omega)
    simp only [hev, ↓reduceIte, show (v.val - 1) % 2 = 0 by omega,
      show (v.val + 1) % 2 = 0 by omega, show (v.val - 1) / 2 = v.val / 2 by omega,
      show (v.val + 1) / 2 = v.val / 2 + 1 by omega]
    by_cases hpar : (v.val / 2) % 2 = 0 <;> simp [hpar] at hadd ⊢ <;> omega

private lemma zigzagOddFun_cycle_le {k : ℕ} (hk : 6 ≤ k) :
    (cycleGraph (2 * k + 1)).localDistanceAntimagicChromaticNumber ≤ 6 := by
  let _ : NeZero (2 * k + 1) := ⟨by omega⟩
  let f := zigzagOddFun k
  let w : Fin (2 * k + 1) → ℕ := fun v ↦
    if v.val = 0 then k + 2 - oddSeq (k + 1) k + (2 * k + 1)
    else if v.val = 2 * k then k + 2 + oddSeq k (k - 1)
    else zigzagOddMid k v.val
  have ⟨hb3, hbu⟩ := oddSeq_pred_bounds hk
  have hbk := oddSeq_bnd (k := k + 1) (i := k) (by omega)
  let L : List ℕ := [k + 2, k + 3, 3 * k + 2, 3 * k + 3,
    k + 2 - oddSeq (k + 1) k + (2 * k + 1), k + 2 + oddSeq k (k - 1)]
  have hsum : ∀ v : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).neighborSum f v = w v := fun v ↦ by
    rw [cycleGraph_neighborSum_eq (by omega) f v]
    have h0a : oddSeq (k + 1) 0 = k + 1 := by simp [oddSeq]
    have h0b : oddSeq k 0 = k := by simp [oddSeq]
    dsimp [w]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv', fin_pred_zero (by omega) rfl, fin_succ_lt (by omega) (by omega)]
      dsimp [f, zigzagOddFun]
      rw [show (2 * k) / 2 = k by omega, h0b]
      split_ifs <;> omega
    · by_cases hvl : v.val = 2 * k
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        have hv' : v = ⟨2 * k, by omega⟩ := Fin.ext hvl
        rw [hv', fin_pred_pos (by omega) (by dsimp; omega),
          fin_succ_last (by omega) rfl]
        dsimp [f, zigzagOddFun]
        rw [show (2 * k - 1) / 2 = k - 1 by omega, h0a]; split_ifs <;> omega
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [fin_pred_pos (by omega) (by omega), fin_succ_lt (by omega) (by omega)]
        exact zigzagOddFun_interior v (by omega) (by omega)
  have hL : ∀ v : Fin (2 * k + 1), (cycleGraph (2 * k + 1)).neighborSum f v ∈ L := fun v ↦ by
    rw [hsum v]; dsimp [w, zigzagOddMid]; split_ifs <;> simp [L]
  have hadj : ∀ v : Fin (2 * k + 1),
      (cycleGraph (2 * k + 1)).neighborSum f v ≠ (cycleGraph (2 * k + 1)).neighborSum f (v + 1) :=
    fun v ↦ by
      rw [hsum v, hsum (v + 1)]
      by_cases hv0 : v.val = 0
      · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]; split_ifs <;> try omega
        dsimp [zigzagOddMid]; split_ifs <;> omega
      · by_cases hvl : v.val = 2 * k
        · rw [fin_succ_last (by omega) (by omega)]; dsimp [w]; split_ifs; omega
        · by_cases hvm : v.val = 2 * k - 1
          · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]; split_ifs <;> try omega
            dsimp [zigzagOddMid]; split_ifs <;> omega
          · rw [fin_succ_lt (by omega) (by omega)]; dsimp [w]
            split_ifs <;> first | omega | exact zigzagOddMid_adj hk
  exact cycleGraph_le_of_inj f zigzagOddFun_bnd zigzagOddFun_inj hadj hL (by simp [L])

private lemma cycleGraph_le_six_of_twelve_le {n : ℕ} (hn : 12 ≤ n) :
    (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ 6 := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h2k : n = 2 * k := by omega
    subst h2k; exact zigzagEvenFun_cycle_le (by omega)
  · subst hk; exact zigzagOddFun_cycle_le (by omega)

/-- General upper bound `χ_ld(C_n) ≤ 6` for `n ≥ 15`. -/
theorem localDistanceAntimagicChromaticNumber_cycleGraph_le_six {n : ℕ} (hn : 15 ≤ n) :
    (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ 6 :=
  cycleGraph_le_six_of_twelve_le (by omega)

private lemma cycleGraph_le_six_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ 6 := by
  by_cases hn12 : 12 ≤ n
  · exact cycleGraph_le_six_of_twelve_le hn12
  · interval_cases n <;> first
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_eleven.2.trans (by norm_num)
      | (simp only [localDistanceAntimagicChromaticNumber_cycleGraph_three,
          localDistanceAntimagicChromaticNumber_cycleGraph_four,
          localDistanceAntimagicChromaticNumber_cycleGraph_five,
          localDistanceAntimagicChromaticNumber_cycleGraph_six,
          localDistanceAntimagicChromaticNumber_cycleGraph_seven,
          localDistanceAntimagicChromaticNumber_cycleGraph_eight,
          localDistanceAntimagicChromaticNumber_cycleGraph_nine,
          localDistanceAntimagicChromaticNumber_cycleGraph_ten]; norm_num)

/-- **Cycles** (`work1.tex:68-81`): known exact values and bounds for the
local distance antimagic chromatic number of cycle graphs `cycleGraph n`. -/
theorem theorem_cycle (n : ℕ) :
    (n = 4 → (cycleGraph n).localDistanceAntimagicChromaticNumber = 2) ∧
    (n = 3 ∨ n = 12 → (cycleGraph n).localDistanceAntimagicChromaticNumber = 3) ∧
    (n ∈ ({6, 8, 10, 14} : Set ℕ) →
      (cycleGraph n).localDistanceAntimagicChromaticNumber = 4) ∧
    (n ∈ ({5, 7, 9} : Set ℕ) →
      (cycleGraph n).localDistanceAntimagicChromaticNumber = 5) ∧
    (n = 11 ∨ n = 13 →
      4 ≤ (cycleGraph n).localDistanceAntimagicChromaticNumber ∧
        (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ 5) ∧
    (15 ≤ n →
      4 ≤ (cycleGraph n).localDistanceAntimagicChromaticNumber ∧
        (cycleGraph n).localDistanceAntimagicChromaticNumber ≤ 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact localDistanceAntimagicChromaticNumber_cycleGraph_four
  · rintro (rfl | rfl) <;> first
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_three
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_twelve
  · intro hn; rcases hn with rfl | rfl | rfl | rfl <;> first
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_six
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_eight
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_ten
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_fourteen
  · intro hn; rcases hn with rfl | rfl | rfl <;> first
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_five
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_seven
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_nine
  · rintro (rfl | rfl) <;> first
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_eleven
      | exact localDistanceAntimagicChromaticNumber_cycleGraph_thirteen
  · exact fun hn ↦ ⟨four_le_localDistanceAntimagicChromaticNumber_cycleGraph (by omega) (by omega),
      localDistanceAntimagicChromaticNumber_cycleGraph_le_six hn⟩

/-! ### 5. Path Lower Bounds -/

private lemma pathWeight_zero {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℕ) :
    pathWeight f ⟨0, by omega⟩ = f ⟨1, by omega⟩ := by
  simp [pathWeight, show (1 : ℕ) < n by omega]

private lemma pathWeight_last {n : ℕ} (hn : 2 ≤ n) (f : Fin n → ℕ) :
    pathWeight f ⟨n - 1, by omega⟩ = f ⟨n - 2, by omega⟩ := by
  simp [pathWeight, show 0 < n - 1 by omega, show ¬(n - 1 + 1 < n) by omega,
    show n - 1 - 1 = n - 2 by omega]

private lemma pathWeight_mid {n i : ℕ} (h0 : 0 < i) (hi : i + 1 < n) (f : Fin n → ℕ) :
    pathWeight f ⟨i, by omega⟩ = f ⟨i - 1, by omega⟩ + f ⟨i + 1, hi⟩ := by
  simp [pathWeight, h0, hi]

/-- Lower bound `2 ≤ χ_ld(P_n)` for `n ≥ 2`. -/
theorem two_le_localDistanceAntimagicChromaticNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ (pathGraph n).localDistanceAntimagicChromaticNumber :=
  two_le_of_adj (by simp [pathGraph_adj] : (pathGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩)

private lemma pathGraph_weight_ne_add_two {n i : ℕ} (hn : 4 ≤ n) (hi : i + 2 < n) {f : Fin n → ℕ}
    (hf : (pathGraph n).IsLocalDistanceAntimagicLabeling f) :
    (pathGraph n).neighborSum f ⟨i, by omega⟩ ≠ (pathGraph n).neighborSum f ⟨i + 2, hi⟩ := by
  rw [pathGraph_neighborSum_eq, pathGraph_neighborSum_eq]
  intro heq
  by_cases h0 : i = 0
  · subst h0
    rw [pathWeight_zero (by omega), pathWeight_mid (by decide) (by omega)] at heq
    simp only [show 0 + 2 - 1 = 1 from rfl, show 0 + 2 + 1 = 3 from rfl] at heq
    have hpos := hf.one_le ⟨3, by omega⟩; omega
  · by_cases h3 : i + 3 < n
    · rw [pathWeight_mid (by omega) (by omega), pathWeight_mid (by omega) h3] at heq
      simp only [show i + 2 - 1 = i + 1 from rfl, show i + 2 + 1 = i + 3 from rfl] at heq
      have he := hf.injective (by omega : f ⟨i - 1, by omega⟩ = f ⟨i + 3, h3⟩)
      simp [Fin.ext_iff] at he; omega
    · have hl : (⟨i + 2, hi⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (show i + 2 = n - 1 by omega)
      have hm2 : (⟨n - 2, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
        Fin.ext (show n - 2 = i + 1 by omega)
      rw [pathWeight_mid (by omega) (by omega), hl, pathWeight_last (by omega), hm2] at heq
      have hpos := hf.one_le ⟨i - 1, by omega⟩; omega

/-- Lower bound `3 ≤ χ_ld(P_n)` for `n ≥ 4`. -/
theorem three_le_localDistanceAntimagicChromaticNumber_pathGraph {n : ℕ} (hn : 4 ≤ n) :
    3 ≤ (pathGraph n).localDistanceAntimagicChromaticNumber :=
  three_le_of_three_weights fun _ hf ↦ ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
    hf.neighborSum_ne (by simp [pathGraph_adj]),
    hf.neighborSum_ne (by simp [pathGraph_adj]),
    pathGraph_weight_ne_add_two hn (by omega) hf⟩

private lemma pathGraph_three_periodic_of_ncard_le_three {n : ℕ} (hn : 4 ≤ n) {f : Fin n → ℕ}
    (hf : (pathGraph n).IsLocalDistanceAntimagicLabeling f)
    (hnc : ((pathGraph n).localDistanceWeightSet f).ncard ≤ 3) {i : ℕ} (hi : i + 3 < n) :
    (pathGraph n).neighborSum f ⟨i + 3, hi⟩ = (pathGraph n).neighborSum f ⟨i, by omega⟩ := by
  have hadj : ∀ (j : ℕ) (hj : j + 1 < n),
      (pathGraph n).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ := fun j hj ↦ by simp [pathGraph_adj]
  exact weight_eq_of_ncard_le_three hnc (hf.neighborSum_ne (hadj i (by omega)))
    (hf.neighborSum_ne (hadj (i + 1) (by omega))) (pathGraph_weight_ne_add_two hn (by omega) hf)
    (pathGraph_weight_ne_add_two hn hi hf).symm (hf.neighborSum_ne (hadj (i + 2) hi)).symm

/-- Lower bound `4 ≤ χ_ld(P_n)` for `n ∈ {4, 6, 7, 8, 9, 10}` or `n ≥ 12`. -/
theorem four_le_localDistanceAntimagicChromaticNumber_pathGraph {n : ℕ}
    (hn : n ∈ ({4, 6, 7, 8, 9, 10} : Set ℕ) ∨ 12 ≤ n) :
    4 ≤ (pathGraph n).localDistanceAntimagicChromaticNumber := by
  rw [le_localDistanceAntimagicChromaticNumber_iff]; intro f hf; by_contra hlt
  have hnc : ((pathGraph n).localDistanceWeightSet f).ncard ≤ 3 :=
    Nat.lt_succ_iff.mp (by simpa using not_le.mp hlt)
  have hn4 : 4 ≤ n := by rcases hn with (rfl | rfl | rfl | rfl | rfl | rfl) | h <;> omega
  have hper : ∀ (i : ℕ) (hi : i + 3 < n),
      pathWeight f ⟨i + 3, hi⟩ = pathWeight f ⟨i, by omega⟩ := fun i hi ↦ by
    simpa [pathGraph_neighborSum_eq] using pathGraph_three_periodic_of_ncard_le_three hn4 hf hnc hi
  rcases hn with h | hn12
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · have h03 := hper 0 (by decide)
      rw [pathWeight_zero (by decide), pathWeight_last (by decide)] at h03
      exact hf.injective.ne (by decide : (2 : Fin 4) ≠ 1) h03
    · have h03 := hper 0 (by decide); have h25 := hper 2 (by decide)
      rw [pathWeight_zero (by decide), pathWeight_mid (by decide) (by decide)] at h03
      rw [pathWeight_last (by decide), pathWeight_mid (by decide) (by decide)] at h25
      simp only [Nat.reduceAdd, Nat.reduceSub] at h03 h25
      have := hf.one_le ⟨2, by decide⟩; omega
    · have h03 := hper 0 (by decide); have h36 := hper 3 (by decide)
      rw [pathWeight_zero (by decide)] at h03; rw [pathWeight_last (by decide)] at h36
      exact hf.injective.ne (by decide : (5 : Fin 7) ≠ 1) (h36.trans h03)
    · have h03 := hper 0 (by decide); have h17 := (hper 4 (by decide)).trans (hper 1 (by decide))
      have h25 := hper 2 (by decide)
      rw [pathWeight_zero (by decide), pathWeight_mid (by decide) (by decide)] at h03
      rw [pathWeight_last (by decide), pathWeight_mid (by decide) (by decide)] at h17
      rw [pathWeight_mid (by decide) (by decide), pathWeight_mid (by decide) (by decide)] at h25
      simp only [Nat.reduceAdd, Nat.reduceSub] at h03 h17 h25
      exact hf.injective.ne (by decide : (⟨0, by decide⟩ : Fin 8) ≠ ⟨3, by decide⟩) (by omega)
    · have h06 := (hper 3 (by decide)).trans (hper 0 (by decide))
      have h28 := (hper 5 (by decide)).trans (hper 2 (by decide))
      rw [pathWeight_zero (by decide), pathWeight_mid (by decide) (by decide)] at h06
      rw [pathWeight_last (by decide), pathWeight_mid (by decide) (by decide)] at h28
      simp only [Nat.reduceAdd, Nat.reduceSub] at h06 h28
      have := hf.one_le ⟨3, by decide⟩; omega
    · have h09 := (hper 6 (by decide)).trans ((hper 3 (by decide)).trans (hper 0 (by decide)))
      rw [pathWeight_zero (by decide), pathWeight_last (by decide)] at h09
      exact hf.injective.ne (by decide : (8 : Fin 10) ≠ 1) h09
  · have h06 := (hper 3 (by omega)).trans (hper 0 (by omega))
    have h410 := (hper 7 (by omega)).trans (hper 4 (by omega))
    have h28 := (hper 5 (by omega)).trans (hper 2 (by omega))
    rw [pathWeight_zero (by omega), pathWeight_mid (by omega) (by omega)] at h06
    rw [pathWeight_mid (by omega) (by omega), pathWeight_mid (by omega) (by omega)] at h410
    rw [pathWeight_mid (by omega) (by omega), pathWeight_mid (by omega) (by omega)] at h28
    simp only [Nat.reduceAdd, Nat.reduceSub] at h06 h410 h28
    have := hf.one_le ⟨11, by omega⟩; omega

/-! ### 6. Exact Path Results (`P_2` to `P_11`) and General Path Upper Bounds -/

/-- Exact value `χ_ld(P_2) = 2`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_two :
    (pathGraph 2).localDistanceAntimagicChromaticNumber = 2 :=
  le_antisymm (pathGraph_witness_list 2 ![2, 1] [1, 2])
    (two_le_localDistanceAntimagicChromaticNumber_pathGraph (by decide))

/-- Exact value `χ_ld(P_3) = 2`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_three :
    (pathGraph 3).localDistanceAntimagicChromaticNumber = 2 :=
  SimpleGraph.localDistanceAntimagicChromaticNumber_pathGraph_three

/-- Exact value `χ_ld(P_4) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_four :
    (pathGraph 4).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![1, 2, 3, 4] [2, 3, 4, 6])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_5) = 3`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_five :
    (pathGraph 5).localDistanceAntimagicChromaticNumber = 3 :=
  le_antisymm (pathGraph_witness_list 3 ![1, 5, 3, 4, 2] [4, 5, 9])
    (three_le_localDistanceAntimagicChromaticNumber_pathGraph (by decide))

/-- Exact value `χ_ld(P_6) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_six :
    (pathGraph 6).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![6, 4, 1, 2, 3, 5] [3, 4, 6, 7])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_7) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_seven :
    (pathGraph 7).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![1, 6, 2, 5, 4, 3, 7] [3, 6, 8, 11])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_8) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_eight :
    (pathGraph 8).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![1, 8, 6, 2, 3, 5, 7, 4] [7, 8, 9, 10])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_9) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_nine :
    (pathGraph 9).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![2, 7, 9, 1, 5, 6, 3, 8, 4] [7, 8, 11, 14])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_10) = 4`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_ten :
    (pathGraph 10).localDistanceAntimagicChromaticNumber = 4 :=
  le_antisymm (pathGraph_witness_list 4 ![10, 6, 2, 4, 7, 8, 3, 1, 9, 5] [6, 9, 10, 12])
    (four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inl (by simp)))

/-- Exact value `χ_ld(P_11) = 3`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_eleven :
    (pathGraph 11).localDistanceAntimagicChromaticNumber = 3 :=
  le_antisymm (pathGraph_witness_list 3 ![8, 11, 1, 2, 10, 7, 3, 4, 6, 9, 5] [9, 11, 13])
    (three_le_localDistanceAntimagicChromaticNumber_pathGraph (by decide))

private lemma zigzagEvenFun_path_le {k : ℕ} (hk : 6 ≤ k) :
    (pathGraph (2 * k)).localDistanceAntimagicChromaticNumber ≤ 5 := by
  let f := zigzagEvenFun k
  have ⟨hb3, hbu⟩ := oddSeq_pred_bounds hk
  let L : List ℕ := [k, k + 1, 3 * k + 1, 3 * k + 2, 2 * k + 1 - oddSeq k (k - 1)]
  let w : Fin (2 * k) → ℕ := fun v ↦
    if v.val = 0 then k
    else if v.val = 2 * k - 1 then 2 * k + 1 - oddSeq k (k - 1)
    else zigzagEvenMid k v.val
  have hsum : ∀ v : Fin (2 * k), pathWeight f v = w v := fun v ↦ by
    dsimp [w]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      rw [show v = ⟨0, by omega⟩ from Fin.ext hv0, pathWeight_zero (by omega)]
      have h0 : oddSeq k 0 = k := by simp [oddSeq]
      dsimp [f, zigzagEvenFun]; exact h0
    · by_cases hvl : v.val = 2 * k - 1
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [show v = ⟨2 * k - 1, by omega⟩ from Fin.ext hvl, pathWeight_last (by omega)]
        dsimp [f, zigzagEvenFun]
        rw [show (2 * k - 2) / 2 = k - 1 by omega]; split_ifs <;> omega
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [show v = ⟨v.val, v.isLt⟩ from rfl, pathWeight_mid (by omega) (by omega)]
        exact zigzagEvenFun_interior v (by omega) (by omega)
  have hL : ∀ v : Fin (2 * k), pathWeight f v ∈ L := fun v ↦ by
    rw [hsum v]; dsimp [w, zigzagEvenMid]; split_ifs <;> simp [L]
  have hadj : ∀ i : ℕ, (hi : i + 1 < 2 * k) →
      pathWeight f ⟨i, by omega⟩ ≠ pathWeight f ⟨i + 1, hi⟩ := fun i hi ↦ by
    rw [hsum, hsum]; dsimp [w]
    by_cases hi0 : i = 0
    · subst hi0; split_ifs <;> try omega
      dsimp [zigzagEvenMid]; omega
    · by_cases him : i = 2 * k - 2
      · subst him; split_ifs <;> try omega
        dsimp [zigzagEvenMid]; split_ifs <;> omega
      · split_ifs <;> first | omega | exact zigzagEvenMid_adj hk
  exact pathGraph_le_of_inj f zigzagEvenFun_bnd zigzagEvenFun_inj hadj hL (by simp [L])

private lemma zigzagOddFun_path_le {k : ℕ} (hk : 6 ≤ k) :
    (pathGraph (2 * k + 1)).localDistanceAntimagicChromaticNumber ≤ 6 := by
  let f := zigzagOddFun k
  have ⟨hb3, hbu⟩ := oddSeq_pred_bounds hk
  let L : List ℕ :=
    [k + 2, k + 3, 3 * k + 2, 3 * k + 3, 2 * k + 1, k + 1 + oddSeq k (k - 1)]
  let w : Fin (2 * k + 1) → ℕ := fun v ↦
    if v.val = 0 then 2 * k + 1
    else if v.val = 2 * k then k + 1 + oddSeq k (k - 1)
    else zigzagOddMid k v.val
  have hsum : ∀ v : Fin (2 * k + 1), pathWeight f v = w v := fun v ↦ by
    dsimp [w]
    by_cases hv0 : v.val = 0
    · simp only [hv0, ↓reduceIte]
      rw [show v = ⟨0, by omega⟩ from Fin.ext hv0, pathWeight_zero (by omega)]
      have h0 : oddSeq k 0 = k := by simp [oddSeq]
      dsimp [f, zigzagOddFun]; rw [h0]; omega
    · by_cases hvl : v.val = 2 * k
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [show v = ⟨2 * k + 1 - 1, by omega⟩ from Fin.ext (by simp [hvl]),
          pathWeight_last (by omega)]
        dsimp [f, zigzagOddFun]
        rw [show (2 * k + 1 - 2) / 2 = k - 1 by omega]; split_ifs <;> omega
      · simp only [hv0, ↓reduceIte]; simp only [hvl, ↓reduceIte]
        rw [show v = ⟨v.val, v.isLt⟩ from rfl, pathWeight_mid (by omega) (by omega)]
        exact zigzagOddFun_interior v (by omega) (by omega)
  have hL : ∀ v : Fin (2 * k + 1), pathWeight f v ∈ L := fun v ↦ by
    rw [hsum v]; dsimp [w, zigzagOddMid]; split_ifs <;> simp [L]
  have hadj : ∀ i : ℕ, (hi : i + 1 < 2 * k + 1) →
      pathWeight f ⟨i, by omega⟩ ≠ pathWeight f ⟨i + 1, hi⟩ := fun i hi ↦ by
    rw [hsum, hsum]; dsimp [w]
    by_cases hi0 : i = 0
    · subst hi0; split_ifs <;> try omega
      dsimp [zigzagOddMid]; omega
    · by_cases him : i = 2 * k - 1
      · subst him; split_ifs <;> try omega
        dsimp [zigzagOddMid]; split_ifs <;> omega
      · split_ifs <;> first | omega | exact zigzagOddMid_adj hk
  exact pathGraph_le_of_inj f zigzagOddFun_bnd zigzagOddFun_inj hadj hL (by simp [L])

/-- General upper bound `χ_ld(P_n) ≤ 5` for even `n ≥ 12`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_even_le_five {n : ℕ} (hn : 12 ≤ n)
    (heven : Even n) : (pathGraph n).localDistanceAntimagicChromaticNumber ≤ 5 := by
  obtain ⟨k, hk⟩ := heven; rw [show n = 2 * k by omega]; exact zigzagEvenFun_path_le (by omega)

/-- General upper bound `χ_ld(P_n) ≤ 6` for odd `n ≥ 13`. -/
theorem localDistanceAntimagicChromaticNumber_pathGraph_odd_le_six {n : ℕ} (hn : 13 ≤ n)
    (hodd : Odd n) : (pathGraph n).localDistanceAntimagicChromaticNumber ≤ 6 := by
  obtain ⟨k, hk⟩ := hodd; subst hk; exact zigzagOddFun_path_le (by omega)

/-- **Paths** (`work1.tex:82-99`): known exact values and bounds for the
local distance antimagic chromatic number of path graphs `pathGraph n`. -/
theorem theorem_path (n : ℕ) :
    (n = 2 ∨ n = 3 → (pathGraph n).localDistanceAntimagicChromaticNumber = 2) ∧
    (n = 5 ∨ n = 11 → (pathGraph n).localDistanceAntimagicChromaticNumber = 3) ∧
    (n ∈ ({4, 6, 7, 8, 9, 10} : Set ℕ) →
      (pathGraph n).localDistanceAntimagicChromaticNumber = 4) ∧
    (12 ≤ n → Even n →
      4 ≤ (pathGraph n).localDistanceAntimagicChromaticNumber ∧
        (pathGraph n).localDistanceAntimagicChromaticNumber ≤ 5) ∧
    (13 ≤ n → Odd n →
      4 ≤ (pathGraph n).localDistanceAntimagicChromaticNumber ∧
        (pathGraph n).localDistanceAntimagicChromaticNumber ≤ 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro (rfl | rfl) <;> first
      | exact localDistanceAntimagicChromaticNumber_pathGraph_two
      | exact localDistanceAntimagicChromaticNumber_pathGraph_three
  · rintro (rfl | rfl) <;> first
      | exact localDistanceAntimagicChromaticNumber_pathGraph_five
      | exact localDistanceAntimagicChromaticNumber_pathGraph_eleven
  · intro hn; rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact localDistanceAntimagicChromaticNumber_pathGraph_four
      | exact localDistanceAntimagicChromaticNumber_pathGraph_six
      | exact localDistanceAntimagicChromaticNumber_pathGraph_seven
      | exact localDistanceAntimagicChromaticNumber_pathGraph_eight
      | exact localDistanceAntimagicChromaticNumber_pathGraph_nine
      | exact localDistanceAntimagicChromaticNumber_pathGraph_ten
  · exact fun hn hev ↦ ⟨four_le_localDistanceAntimagicChromaticNumber_pathGraph (Or.inr hn),
      localDistanceAntimagicChromaticNumber_pathGraph_even_le_five hn hev⟩
  · exact fun hn hodd ↦ ⟨four_le_localDistanceAntimagicChromaticNumber_pathGraph
      (Or.inr (by omega)), localDistanceAntimagicChromaticNumber_pathGraph_odd_le_six hn hodd⟩

/-! ### 7. Wheel Graphs (`work1.tex:105-107`) -/

open scoped Fin.CommRing in
/-- **Wheel graphs** (`work1.tex:105-107`): for every `n ≥ 3`, the wheel graph `wheelGraph n` is
local distance antimagic with `3 ≤ χ_ld(W_n) ≤ 7`. -/
theorem wheel_localDistanceAntimagic_and_bounds {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).IsLocalDistanceAntimagic ∧
      3 ≤ (wheelGraph n).localDistanceAntimagicChromaticNumber ∧
      (wheelGraph n).localDistanceAntimagicChromaticNumber ≤ 7 := by
  let _ : NeZero n := ⟨by omega⟩
  have hlow : 3 ≤ (wheelGraph n).localDistanceAntimagicChromaticNumber :=
    three_le_of_three_weights fun g hg ↦ ⟨none, some 0, some 1,
      hg.neighborSum_ne (wheelGraph_adj_none_some n 0),
      hg.neighborSum_ne ((wheelGraph_adj_some_some n 0 1).mpr
        (by simpa [zero_add] using TauCeti.cycleGraph_adj_add_one hn 0)),
      hg.neighborSum_ne (wheelGraph_adj_none_some n 1)⟩
  have hcy_le := cycleGraph_le_six_of_three_le hn
  have hcy_ant := (localDistanceAntimagicChromaticNumber_lt_top_iff (cycleGraph n)).mp
    (hcy_le.trans_lt (by decide))
  obtain ⟨f, hf, hfc⟩ := hcy_ant.exists_labeling_ncard_eq
  have hf_nc : ((cycleGraph n).localDistanceWeightSet f).ncard ≤ 6 := by
    rw [← Nat.cast_le (α := ℕ∞), hfc]; exact hcy_le
  let g : Option (Fin n) → ℕ := Option.elim' 1 (fun i ↦ f i + 1)
  have hbnd : ∀ x, 1 ≤ g x ∧ g x ≤ Fintype.card (Option (Fin n)) := fun x ↦ by
    rcases x with _ | i <;> [simp [g];
      (have := hf.one_le i; have := hf.le_card i;
        simp only [g, Option.elim'_some, Fintype.card_option, Fintype.card_fin] at *; omega)]
  have hinj : Function.Injective g := fun x y hxy ↦ by
    rcases x with _ | i <;> rcases y with _ | j <;>
      simp only [g, Option.elim'_none, Option.elim'_some] at hxy
    · rfl
    · have := hf.one_le j; omega
    · have := hf.one_le i; omega
    · exact congrArg some (hf.injective (by omega))
  have hw_none : 2 * (wheelGraph n).neighborSum g none = n * (n + 3) := by
    rw [neighborSum_def, wheelGraph_neighborFinset_none, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, g, Option.elim'_some, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    have hsum := hf.two_mul_sum_eq; rw [Fintype.card_fin] at hsum; nlinarith
  have hw_some : ∀ i : Fin n,
      (wheelGraph n).neighborSum g (some i) = (cycleGraph n).neighborSum f i + 3 := fun i ↦ by
    rw [neighborSum_def, wheelGraph_neighborFinset_some, Finset.sum_insert (by simp),
      Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, g, Option.elim'_none, Option.elim'_some,
      Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← neighborSum_def]
    have hcard : ((cycleGraph n).neighborFinset i).card = 2 := by
      simpa [neighborSum_def] using cycleGraph_neighborSum_eq hn (fun _ ↦ 1) i
    omega
  have hw_lt : ∀ i : Fin n,
      (wheelGraph n).neighborSum g (some i) < (wheelGraph n).neighborSum g none := fun i ↦ by
    rw [hw_some i, cycleGraph_neighborSum_eq hn f i]
    have h1 := hf.le_card (i - 1); have h2 := hf.le_card (i + 1)
    rw [Fintype.card_fin] at h1 h2
    have hne' := hf.injective.ne (fin_sub_one_ne_add_one hn i)
    have hle : f (i - 1) + f (i + 1) + 3 ≤ 2 * n + 2 := by omega
    have hsq : 3 * n ≤ n * n := Nat.mul_le_mul_right n hn
    linarith
  have hproper : (wheelGraph n).IsProperNeighborSum g := fun u v huv ↦ by
    rcases u with _ | i <;> rcases v with _ | j
    · exact absurd huv (wheelGraph_adj_none_none n)
    · exact ne_of_gt (hw_lt j)
    · exact ne_of_lt (hw_lt i)
    · rw [wheelGraph_adj_some_some] at huv; rw [hw_some i, hw_some j]
      exact fun h ↦ hf.neighborSum_ne huv (by omega)
  have hg : (wheelGraph n).IsLocalDistanceAntimagicLabeling g :=
    isLocalDistanceAntimagicLabeling_iff.mpr ⟨bijOn_Icc_of_inj_bnd hbnd hinj, hproper⟩
  have hsub : (wheelGraph n).localDistanceWeightSet g ⊆
      insert ((wheelGraph n).neighborSum g none)
        ((· + 3) '' (cycleGraph n).localDistanceWeightSet f) := fun c hc ↦ by
    obtain ⟨x, rfl⟩ := mem_localDistanceWeightSet_iff.mp hc
    rcases x with _ | i
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨_, mem_localDistanceWeightSet_iff.mpr ⟨i, rfl⟩,
        (hw_some i).symm⟩
  have hfin_f : ((cycleGraph n).localDistanceWeightSet f).Finite := by
    rw [localDistanceWeightSet_def]; exact Set.finite_range _
  have hup : ((wheelGraph n).localDistanceWeightSet g).ncard ≤ 7 := by
    have h1 := Set.ncard_le_ncard hsub ((hfin_f.image _).insert _)
    have h2 := Set.ncard_insert_le ((wheelGraph n).neighborSum g none)
      ((· + 3) '' (cycleGraph n).localDistanceWeightSet f)
    have h3 := Set.ncard_image_le hfin_f (f := (· + 3))
    omega
  exact ⟨hg.isLocalDistanceAntimagic, hlow,
    (localDistanceAntimagicChromaticNumber_le_of_labeling hg).trans (Nat.cast_le.mpr hup)⟩

/-- **Wheel graphs** (`work1.tex:105-107`): wheel graph local distance antimagic bounds. -/
theorem theorem_wheel {n : ℕ} (hn : 3 ≤ n) :
    (wheelGraph n).IsLocalDistanceAntimagic ∧
      3 ≤ (wheelGraph n).localDistanceAntimagicChromaticNumber ∧
      (wheelGraph n).localDistanceAntimagicChromaticNumber ≤ 7 :=
  wheel_localDistanceAntimagic_and_bounds hn

end Papers.arxiv_2410_19674
