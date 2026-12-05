module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Samir Datta, Salman Faris, Asif
   Khan, "Revisiting Tree Canonization using polynomials", arXiv:2408.10338,
   https://arxiv.org/abs/2408.10338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_10338.KTreesLogSpace

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Correctness of LogSpace Clique-Tree and Tree-Centre Constructions (§4.2)

This module proves exact mathematical specifications for the deterministic logarithmic-space
constructions in `KTreesLogSpaceBase` and `KTreesLogSpace`:

* **Part 1 (Base-`L` clique codes)**: exact bijection between `m`-cliques of `G.induced` and valid
  base-`L` clique codes (`isValidCliqueCode`, `cliqueCodeSet`, `encodeCliqueCode`,
  `kCliqueDegGeTwo_iff`).
* **Part 2 (Lemma 9 correctness)**: explicit graph isomorphism
  `kTreeCliqueTreeGraphIso : (kTreeCliqueTreeGraph k G).induced ≃g kTreeCliqueTree G.induced k`,
  unconditional identity `kTreeVertIdCap_eq_getD`, and exact bag-membership characterization
  `kTreeNodeContains_iff`.
* **Part 3 (Tree depth and unique centre)**: `treeDepthIdx_eq_dist`, `isTreeCenterIdx_iff`, and
  `treeCenterIdx_spec`.
-/

public section

namespace Papers.arxiv_2408_10338

open SimpleGraph Set Cslib.Complexity

/-! ### Part 1: Base-`L` Tuple Encoding and Clique Code Bijection -/

/-- Encode an `m`-tuple `f : Fin m → ℕ` in base `L` (least significant digit at index `0`). -/
@[expose]
def encodeTuple (L : ℕ) : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => f 0 + L * encodeTuple L m (fun i => f i.succ)

theorem encodeTuple_lt {L : ℕ} :
    ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i, f i < L) → encodeTuple L m f < L ^ m
  | 0, _, _ => by simp [encodeTuple]
  | m + 1, f, hf => by
      have ih := encodeTuple_lt (fun i : Fin m => f i.succ) (fun i => hf i.succ)
      have h0 : f 0 < L := hf 0
      unfold encodeTuple
      have hstep : encodeTuple L m (fun i => f i.succ) + 1 ≤ L ^ m := ih
      have hmul : L * (encodeTuple L m (fun i => f i.succ) + 1) ≤ L * L ^ m :=
        Nat.mul_le_mul_left L hstep
      rw [← pow_succ'] at hmul
      nlinarith

theorem tupleDigit_encodeTuple {L : ℕ} :
    ∀ {m : ℕ} (f : Fin m → ℕ), (∀ i, f i < L) →
      ∀ j : Fin m, tupleDigit L (encodeTuple L m f) j.1 = f j
  | 0, _, _, j => j.elim0
  | m + 1, f, hf, j => by
      have hL : 0 < L := lt_of_le_of_lt (Nat.zero_le _) (hf 0)
      refine Fin.cases ?_ ?_ j
      · simp [tupleDigit_eq, encodeTuple, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      · intro i
        have ih := tupleDigit_encodeTuple (fun t : Fin m => f t.succ) (fun t => hf t.succ) i
        simp only [Fin.val_succ, tupleDigit_eq, encodeTuple] at ih ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hL,
          Nat.div_eq_of_lt (hf 0), Nat.zero_add]
        exact ih

theorem encodeTuple_tupleDigit {L : ℕ} :
    ∀ {m c : ℕ}, c < L ^ m → encodeTuple L m (fun i => tupleDigit L c i.1) = c
  | 0, c, hc => by simp [encodeTuple] at hc ⊢; omega
  | m + 1, c, hc => by
      have hL : 0 < L := by
        by_contra h0
        have hLeq : L = 0 := by omega
        subst hLeq; simp at hc
      have hdiv_lt : c / L < L ^ m := by
        rw [pow_succ] at hc
        exact (Nat.div_lt_iff_lt_mul hL).mpr hc
      have ih := encodeTuple_tupleDigit hdiv_lt
      unfold encodeTuple
      have h0 : tupleDigit L c 0 = c % L := by simp [tupleDigit_eq]
      have hsucc : (fun i : Fin m => tupleDigit L c i.succ.1) =
          (fun i : Fin m => tupleDigit L (c / L) i.1) := by
        funext i
        simp only [Fin.val_succ, tupleDigit_eq, pow_succ', ← Nat.div_div_eq_div_mul]
      dsimp only
      rw [Fin.val_zero, h0, hsucc, ih, Nat.mod_add_div]

theorem tupleAllFirstVert_iff {G : Graph} {c : ℕ} :
    ∀ {m : ℕ}, tupleAllFirstVert m G c = true ↔
      ∀ j < m, graphIsFirstVert G (tupleDigit G.vertices.length c j) = true
  | 0 => by simp [tupleAllFirstVert]
  | m + 1 => by
      simp only [tupleAllFirstVert, Bool.and_eq_true, tupleAllFirstVert_iff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 j hlt
        · exact h2
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩

theorem tupleStrictMono_iff {L c : ℕ} :
    ∀ {m : ℕ}, tupleStrictMono m L c = true ↔
      ∀ i j, i < j → j < m → tupleDigit L c i < tupleDigit L c j
  | 0 => by simp [tupleStrictMono]
  | 1 => by
      simp only [tupleStrictMono, true_iff]
      intro i j hij hj; omega
  | m + 2 => by
      simp only [tupleStrictMono, Bool.and_eq_true, decide_eq_true_eq, tupleStrictMono_iff]
      constructor
      · rintro ⟨h1, h2⟩ i j hij hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 i j hij hlt
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt' | rfl
          · exact lt_trans (h1 i m hlt' (Nat.lt_succ_self m)) h2
          · exact h2
      · intro h
        exact ⟨fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj),
          h m (m + 1) (Nat.lt_succ_self m) (Nat.lt_succ_self _)⟩

theorem allAdjToTuple_iff {G : Graph} {c w : ℕ} :
    ∀ {m : ℕ}, allAdjToTuple m G c w = true ↔
      ∀ j < m, graphAdjIdx G w (tupleDigit G.vertices.length c j) = true
  | 0 => by simp [allAdjToTuple]
  | m + 1 => by
      simp only [allAdjToTuple, Bool.and_eq_true, allAdjToTuple_iff]
      constructor
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 j hlt
        · exact h2
      · intro h
        exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h m (Nat.lt_succ_self m)⟩

theorem tuplePairwiseAdj_iff {G : Graph} {c : ℕ} :
    ∀ {m : ℕ}, tuplePairwiseAdj m G c = true ↔
      ∀ i j, i < j → j < m →
        graphAdjIdx G (tupleDigit G.vertices.length c j) (tupleDigit G.vertices.length c i) = true
  | 0 => by simp [tuplePairwiseAdj]
  | m + 1 => by
      simp only [tuplePairwiseAdj, Bool.and_eq_true, tuplePairwiseAdj_iff, allAdjToTuple_iff]
      constructor
      · rintro ⟨h1, h2⟩ i j hij hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact h1 i j hij hlt
        · exact h2 i hij
      · intro h
        exact ⟨fun i j hij hj => h i j hij (Nat.lt_succ_of_lt hj),
          fun i hi => h i m hi (Nat.lt_succ_self m)⟩

theorem tupleContains_iff {L c v : ℕ} :
    ∀ {m : ℕ}, tupleContains m L c v = true ↔ ∃ j < m, tupleDigit L c j = v
  | 0 => by simp [tupleContains]
  | m + 1 => by
      simp only [tupleContains, Bool.or_eq_true, decide_eq_true_eq, tupleContains_iff]
      constructor
      · rintro (⟨j, hj, hdj⟩ | hdm)
        · exact ⟨j, Nat.lt_succ_of_lt hj, hdj⟩
        · exact ⟨m, Nat.lt_succ_self m, hdm⟩
      · rintro ⟨j, hj, hdj⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact Or.inl ⟨j, hlt, hdj⟩
        · exact Or.inr hdj

theorem tupleSubset_iff {L c₁ c₂ : ℕ} :
    ∀ {m₁ m₂ : ℕ}, tupleSubset m₁ m₂ L c₁ c₂ = true ↔
      ∀ i < m₁, ∃ j < m₂, tupleDigit L c₂ j = tupleDigit L c₁ i
  | 0, _ => by simp [tupleSubset]
  | m₁ + 1, m₂ => by
      simp only [tupleSubset, Bool.and_eq_true, tupleSubset_iff, tupleContains_iff]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact h1 i hlt
        · exact h2
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h m₁ (Nat.lt_succ_self m₁)⟩

theorem tupleDigitPos_spec {L c : ℕ} :
    ∀ {m j : ℕ}, (∀ a b, a < b → b < m → tupleDigit L c a < tupleDigit L c b) →
      j < m → tupleDigitPos m L c (tupleDigit L c j) = j
  | 0, _, _, hj => by omega
  | m + 1, j, hmono, hj => by
      unfold tupleDigitPos
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hne : tupleDigit L c m ≠ tupleDigit L c j :=
          Nat.ne_of_gt (hmono j m hlt (Nat.lt_succ_self m))
        simp only [hne, ↓reduceIte]
        exact tupleDigitPos_spec (fun a b hab hb => hmono a b hab (Nat.lt_succ_of_lt hb)) hlt
      · simp

theorem tupleUniqueDiff_spec {m₂ L c₁ c₂ d : ℕ} :
    ∀ {m₁ : ℕ}, (∃ j < m₁, tupleDigit L c₁ j = d) →
      tupleContains m₂ L c₂ d = false →
      (∀ j < m₁, tupleContains m₂ L c₂ (tupleDigit L c₁ j) = false → tupleDigit L c₁ j = d) →
      tupleUniqueDiff m₁ m₂ L c₁ c₂ = d
  | 0, ⟨_, hj, _⟩, _, _ => by omega
  | m₁ + 1, ⟨j, hj, hdj⟩, hd_false, huniq => by
      unfold tupleUniqueDiff
      dsimp only
      cases hc : tupleContains m₂ L c₂ (tupleDigit L c₁ m₁) with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        exact huniq m₁ (Nat.lt_succ_self m₁) hc
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hlt : j < m₁ := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hlt
          · rw [hdj] at hc; rw [hc] at hd_false; cases hd_false
        exact tupleUniqueDiff_spec ⟨j, hlt, hdj⟩ hd_false
          (fun i hi hif => huniq i (Nat.lt_succ_of_lt hi) hif)

/-- The vertex subset of `G.induced` represented by a valid `m`-clique code `c`. -/
@[expose]
def cliqueCodeSet (m : ℕ) (G : Graph) (c : ℕ) : Set {x // x ∈ G.vertices} :=
  {v | tupleContains m G.vertices.length c (firstVertOf G v) = true}

theorem isValidCliqueCode_spec {m : ℕ} {G : Graph} {c : ℕ}
    (hc : isValidCliqueCode m G c = true) :
    c < G.vertices.length ^ m ∧
    (∀ j < m, graphIsFirstVert G (tupleDigit G.vertices.length c j) = true) ∧
    (∀ i j, i < j → j < m →
      tupleDigit G.vertices.length c i < tupleDigit G.vertices.length c j) ∧
    (∀ i j, i < j → j < m →
      graphAdjIdx G (tupleDigit G.vertices.length c j)
        (tupleDigit G.vertices.length c i) = true) := by
  rw [isValidCliqueCode_eq] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, tupleAllFirstVert_iff, tupleStrictMono_iff,
    tuplePairwiseAdj_iff] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

theorem mem_cliqueCodeSet_iff {m : ℕ} {G : Graph} {c : ℕ} {v : {x // x ∈ G.vertices}} :
    v ∈ cliqueCodeSet m G c ↔ ∃ j < m, tupleDigit G.vertices.length c j = firstVertOf G v :=
  tupleContains_iff

theorem cliqueCodeSet_isClique {m : ℕ} {G : Graph} {c : ℕ}
    (hc : isValidCliqueCode m G c = true) :
    G.induced.IsClique (cliqueCodeSet m G c) := by
  obtain ⟨_, hfirst, hmono, hadj⟩ := isValidCliqueCode_spec hc
  intro u hu v hv huv
  obtain ⟨i, hi, hdi⟩ := mem_cliqueCodeSet_iff.mp hu
  obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp hv
  have hij : i ≠ j := fun h => huv (firstVertOf_injective G (by rw [← hdi, h, hdj]))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have ha := hadj i j hlt hj
    rw [hdi, hdj, graphAdjIdx_firstVertOf] at ha
    exact ha.symm
  · have ha := hadj j i hgt hi
    rw [hdi, hdj, graphAdjIdx_firstVertOf] at ha
    exact ha

theorem cliqueCodeSet_ncard {m : ℕ} {G : Graph} {c : ℕ}
    (hc : isValidCliqueCode m G c = true) :
    (cliqueCodeSet m G c).ncard = m := by
  obtain ⟨_, hfirst, hmono, _⟩ := isValidCliqueCode_spec hc
  let f : Fin m → {x // x ∈ G.vertices} := fun j => vertOfFirstIdx G (hfirst j.1 j.2)
  have hf_inj : Function.Injective f := fun i j hij => by
    have h1 := congrArg (firstVertOf G) hij
    simp only [f, firstVertOf_vertOfFirstIdx] at h1
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact Nat.ne_of_lt (hmono i.1 j.1 hlt j.2) h1
    · exact Nat.ne_of_gt (hmono j.1 i.1 hgt i.2) h1
  have hrange : cliqueCodeSet m G c = f '' Set.univ := by
    ext v
    simp only [mem_cliqueCodeSet_iff, Set.mem_image, Set.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, hdj⟩
      refine ⟨⟨j, hj⟩, firstVertOf_injective G ?_⟩
      simp [f, firstVertOf_vertOfFirstIdx, hdj]
    · rintro ⟨⟨j, hj⟩, rfl⟩
      exact ⟨j, hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
  rw [hrange, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_fin]

theorem tupleSubset_iff_cliqueCodeSet_subset {m₁ m₂ : ℕ} {G : Graph} {c₁ c₂ : ℕ}
    (hc₁ : isValidCliqueCode m₁ G c₁ = true) :
    tupleSubset m₁ m₂ G.vertices.length c₁ c₂ = true ↔
      cliqueCodeSet m₁ G c₁ ⊆ cliqueCodeSet m₂ G c₂ := by
  obtain ⟨_, hfirst₁, _, _⟩ := isValidCliqueCode_spec hc₁
  rw [tupleSubset_iff]
  constructor
  · intro h v hv
    obtain ⟨i, hi, hdi⟩ := mem_cliqueCodeSet_iff.mp hv
    obtain ⟨j, hj, hdj⟩ := h i hi
    exact mem_cliqueCodeSet_iff.mpr ⟨j, hj, hdj.trans hdi⟩
  · intro hsub i hi
    let v : {x // x ∈ G.vertices} := vertOfFirstIdx G (hfirst₁ i hi)
    have hv₁ : v ∈ cliqueCodeSet m₁ G c₁ :=
      mem_cliqueCodeSet_iff.mpr ⟨i, hi, (firstVertOf_vertOfFirstIdx G _).symm⟩
    obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp (hsub hv₁)
    rw [firstVertOf_vertOfFirstIdx] at hdj
    exact ⟨j, hj, hdj⟩

private theorem strictMono_eq_of_range_eq {m : ℕ} {f g : Fin m → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (hrange : Set.range f = Set.range g) :
    f = g := by
  funext j
  have hind : ∀ t (ht : t < m), f ⟨t, ht⟩ = g ⟨t, ht⟩ := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro ht
      have hmem1 : f ⟨t, ht⟩ ∈ Set.range g := hrange ▸ ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨k, hk⟩ := hmem1
      have hge1 : t ≤ k.1 := by
        by_contra hlt
        have hlt' : k.1 < t := by omega
        have hkeq := ih k.1 hlt' k.2
        have hfl : f ⟨k.1, k.2⟩ < f ⟨t, ht⟩ := hf hlt'
        rw [hkeq] at hfl
        exact Nat.ne_of_lt hfl hk
      have hle1 : g ⟨t, ht⟩ ≤ f ⟨t, ht⟩ := by
        rw [← hk]
        rcases eq_or_lt_of_le hge1 with heq | hlt
        · have : (⟨t, ht⟩ : Fin m) = k := Fin.ext heq; rw [this]
        · exact (hg hlt).le
      have hmem2 : g ⟨t, ht⟩ ∈ Set.range f := hrange.symm ▸ ⟨⟨t, ht⟩, rfl⟩
      obtain ⟨l, hl⟩ := hmem2
      have hge2 : t ≤ l.1 := by
        by_contra hlt
        have hlt' : l.1 < t := by omega
        have hleq := ih l.1 hlt' l.2
        have hgl : g ⟨l.1, l.2⟩ < g ⟨t, ht⟩ := hg hlt'
        rw [← hleq] at hgl
        exact Nat.ne_of_lt hgl hl
      have hle2 : f ⟨t, ht⟩ ≤ g ⟨t, ht⟩ := by
        rw [← hl]
        rcases eq_or_lt_of_le hge2 with heq | hlt
        · have : (⟨t, ht⟩ : Fin m) = l := Fin.ext heq; rw [this]
        · exact (hf hlt).le
      omega
  exact hind j.1 j.2

theorem isValidCliqueCode_unique {m : ℕ} {G : Graph} {c₁ c₂ : ℕ}
    (hc₁ : isValidCliqueCode m G c₁ = true) (hc₂ : isValidCliqueCode m G c₂ = true)
    (heq : cliqueCodeSet m G c₁ = cliqueCodeSet m G c₂) : c₁ = c₂ := by
  obtain ⟨hlt₁, hfirst₁, hmono₁, _⟩ := isValidCliqueCode_spec hc₁
  obtain ⟨hlt₂, hfirst₂, hmono₂, _⟩ := isValidCliqueCode_spec hc₂
  have hfun : (fun i : Fin m => tupleDigit G.vertices.length c₁ i.1) =
      (fun i : Fin m => tupleDigit G.vertices.length c₂ i.1) := by
    refine strictMono_eq_of_range_eq (fun a b h => hmono₁ a.1 b.1 h b.2)
      (fun a b h => hmono₂ a.1 b.1 h b.2) ?_
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hv : vertOfFirstIdx G (hfirst₁ i.1 i.2) ∈ cliqueCodeSet m G c₁ :=
        mem_cliqueCodeSet_iff.mpr ⟨i.1, i.2, (firstVertOf_vertOfFirstIdx G _).symm⟩
      rw [heq] at hv
      obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp hv
      rw [firstVertOf_vertOfFirstIdx] at hdj
      exact ⟨⟨j, hj⟩, hdj⟩
    · rintro ⟨j, rfl⟩
      have hv : vertOfFirstIdx G (hfirst₂ j.1 j.2) ∈ cliqueCodeSet m G c₂ :=
        mem_cliqueCodeSet_iff.mpr ⟨j.1, j.2, (firstVertOf_vertOfFirstIdx G _).symm⟩
      rw [← heq] at hv
      obtain ⟨i, hi, hdi⟩ := mem_cliqueCodeSet_iff.mp hv
      rw [firstVertOf_vertOfFirstIdx] at hdi
      exact ⟨⟨i, hi⟩, hdi⟩
  have h1 := encodeTuple_tupleDigit hlt₁
  have h2 := encodeTuple_tupleDigit hlt₂
  rw [← h1, ← h2, hfun]

theorem exists_validCliqueCode_of_isClique {m : ℕ} {G : Graph} {S : Set {x // x ∈ G.vertices}}
    (hcl : G.induced.IsClique S) (hcard : S.ncard = m) :
    ∃ c, isValidCliqueCode m G c = true ∧ cliqueCodeSet m G c = S := by
  classical
  let Sf : Finset {x // x ∈ G.vertices} := (Set.toFinite S).toFinset
  let I : Finset ℕ := Sf.image (firstVertOf G)
  have hIcard : I.card = m := by
    rw [Finset.card_image_of_injective _ (firstVertOf_injective G)]
    rw [← Set.ncard_coe_finset Sf]
    simpa [Sf] using hcard
  let emb : Fin m ↪o ℕ := I.orderEmbOfFin hIcard
  let c : ℕ := encodeTuple G.vertices.length m (fun i => emb i)
  have hemb_mem : ∀ i : Fin m, emb i ∈ I := fun i => Finset.orderEmbOfFin_mem I hIcard i
  have hemb_lt : ∀ i : Fin m, emb i < G.vertices.length := fun i => by
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hemb_mem i)
    rw [← hv]; exact firstVertOf_lt G v
  have hdig : ∀ j (hj : j < m), tupleDigit G.vertices.length c j = emb ⟨j, hj⟩ := fun j hj =>
    tupleDigit_encodeTuple (fun i => emb i) hemb_lt ⟨j, hj⟩
  have hvalid : isValidCliqueCode m G c = true := by
    rw [isValidCliqueCode_eq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, tupleAllFirstVert_iff, tupleStrictMono_iff,
      tuplePairwiseAdj_iff]
    refine ⟨⟨⟨encodeTuple_lt _ hemb_lt, fun j hj => ?_⟩, fun i j hij hj => ?_⟩,
      fun i j hij hj => ?_⟩
    · rw [hdig j hj]
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hemb_mem ⟨j, hj⟩)
      rw [← hv]; exact graphIsFirstVert_firstVertOf G v
    · rw [hdig i (lt_trans hij hj), hdig j hj]
      exact emb.strictMono hij
    · rw [hdig j hj, hdig i (lt_trans hij hj)]
      obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp (hemb_mem ⟨j, hj⟩)
      obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp (hemb_mem ⟨i, lt_trans hij hj⟩)
      rw [← heu, ← hev, graphAdjIdx_firstVertOf]
      have hne : u ≠ v := fun h => by
        have hlt : emb ⟨i, lt_trans hij hj⟩ < emb ⟨j, hj⟩ := emb.strictMono hij
        rw [← heu, ← hev, h] at hlt
        exact lt_irrefl _ hlt
      exact hcl (by simpa [Sf] using hu) (by simpa [Sf] using hv) hne
  refine ⟨c, hvalid, ?_⟩
  ext v
  rw [mem_cliqueCodeSet_iff]
  constructor
  · rintro ⟨j, hj, hdj⟩
    rw [hdig j hj] at hdj
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp (hemb_mem ⟨j, hj⟩)
    have hvw : w = v := firstVertOf_injective G (hweq.trans hdj)
    subst hvw
    simpa [Sf] using hw
  · intro hv
    have hvI : firstVertOf G v ∈ I := Finset.mem_image_of_mem _ (by simpa [Sf] using hv)
    have hmem_range : firstVertOf G v ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hvI
    obtain ⟨⟨j, hj⟩, hjeq⟩ := hmem_range
    exact ⟨j, hj, (hdig j hj).trans hjeq⟩

theorem kCliqueDegGeTwo_iff {k : ℕ} {G : Graph} {c : ℕ}
    (hc : isValidCliqueCode k G c = true) :
    kCliqueDegGeTwo k G c = true ↔ 2 ≤ G.induced.kCliqueDegree (cliqueCodeSet k G c) := by
  classical
  obtain ⟨_, hfirst, _, _⟩ := isValidCliqueCode_spec hc
  rw [kCliqueDegGeTwo_eq]
  rw [decide_eq_true_eq, SimpleGraph.kCliqueDegree_def]
  have hcount : ((List.range G.vertices.length).countP fun w =>
      graphIsFirstVert G w && !tupleContains k G.vertices.length c w &&
        allAdjToTuple k G c w) =
      Nat.card {w : {x // x ∈ G.vertices} //
        w ∉ cliqueCodeSet k G c ∧ G.induced.IsClique (insert w (cliqueCodeSet k G c))} := by
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.range G.vertices.length).filter fun w =>
        graphIsFirstVert G w && !tupleContains k G.vertices.length c w &&
          allAdjToTuple k G c w).Nodup := List.Nodup.filter _ List.nodup_range
    rw [← List.toFinset_card_of_nodup hnodup, Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij
      (fun w hw =>
        let hmem := List.mem_filter.mp (List.mem_toFinset.mp hw)
        let hf : graphIsFirstVert G w = true := by
          simp only [Bool.and_eq_true] at hmem; exact hmem.2.1.1
        ⟨vertOfFirstIdx G hf, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', allAdjToTuple_iff] at hmem
          refine ⟨?_, ?_⟩
          · intro hvin
            rw [cliqueCodeSet, Set.mem_ofPred_eq, firstVertOf_vertOfFirstIdx G hf] at hvin
            rw [hmem.2.1.2] at hvin; cases hvin
          · intro a ha b hb hab
            rcases Set.mem_insert_iff.mp ha with rfl | haS <;>
            rcases Set.mem_insert_iff.mp hb with rfl | hbS
            · exact absurd rfl hab
            · obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp hbS
              have ha' := hmem.2.2 j hj
              rw [← firstVertOf_vertOfFirstIdx G hf, hdj, graphAdjIdx_firstVertOf] at ha'
              exact ha'
            · obtain ⟨j, hj, hdj⟩ := mem_cliqueCodeSet_iff.mp haS
              have ha' := hmem.2.2 j hj
              rw [← firstVertOf_vertOfFirstIdx G hf, hdj, graphAdjIdx_firstVertOf] at ha'
              exact ha'.symm
            · exact cliqueCodeSet_isClique hc haS hbS hab⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun w₁ hw₁ w₂ hw₂ heq => by
        have h1 := congrArg (fun z => firstVertOf G z.1) heq
        dsimp only at h1
        rwa [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at h1)
      (fun ⟨v, hvnot, hvcl⟩ _ => by
        refine ⟨firstVertOf G v, ?_, Subtype.ext (vertOfFirstIdx_firstVertOf G v)⟩
        rw [List.mem_toFinset, List.mem_filter, List.mem_range]
        refine ⟨firstVertOf_lt G v, ?_⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', allAdjToTuple_iff]
        refine ⟨⟨graphIsFirstVert_firstVertOf G v, ?_⟩, fun j hj => ?_⟩
        · cases h : tupleContains k G.vertices.length c (firstVertOf G v) with
          | false => rfl
          | true => exact absurd h hvnot
        · let u : {x // x ∈ G.vertices} := vertOfFirstIdx G (hfirst j hj)
          have huS : u ∈ cliqueCodeSet k G c :=
            mem_cliqueCodeSet_iff.mpr ⟨j, hj, (firstVertOf_vertOfFirstIdx G _).symm⟩
          have huv : v ≠ u := fun h => hvnot (h ▸ huS)
          have hadj : G.induced.Adj v u :=
            hvcl (Set.mem_insert v _) (Set.mem_insert_of_mem v huS) huv
          rw [← firstVertOf_vertOfFirstIdx G (hfirst j hj)]
          exact (graphAdjIdx_firstVertOf G v u).mpr hadj)
  rw [hcount]

/-! ### Part 2: Exact Lemma 9 Isomorphism (`kTreeCliqueTreeGraphIso`) -/

private theorem mem_kTreeCliqueTreeGraph_vertices_iff (k : ℕ) (G : Graph) (x : ℕ) :
    x ∈ (kTreeCliqueTreeGraph k G).vertices ↔
      (∃ c, isValidCliqueCode (k + 1) G c = true ∧ x = 2 * c) ∨
      (∃ c, isValidCliqueCode k G c = true ∧ kCliqueDegGeTwo k G c = true ∧ x = 2 * c + 1) := by
  simp only [kTreeCliqueTreeGraph_vertices_eq, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, hrv⟩
    rw [kTreeVertAt_eq] at hrv
    by_cases hlt : r < G.vertices.length ^ (k + 1)
    · simp only [hlt, ↓reduceIte] at hrv
      split_ifs at hrv with hv
      injection hrv with hx
      exact Or.inl ⟨r, hv, hx.symm⟩
    · simp only [hlt, ↓reduceIte] at hrv
      split_ifs at hrv with hv
      injection hrv with hx
      simp only [Bool.and_eq_true] at hv
      exact Or.inr ⟨r - G.vertices.length ^ (k + 1), hv.1, hv.2, hx.symm⟩
  · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, hdeg, rfl⟩)
    · have hclt := (isValidCliqueCode_spec hc).1
      refine ⟨c, by omega, ?_⟩
      rw [kTreeVertAt_eq]
      simp [hclt, hc]
    · have hclt := (isValidCliqueCode_spec hc).1
      refine ⟨G.vertices.length ^ (k + 1) + c, by omega, ?_⟩
      rw [kTreeVertAt_eq]
      have hge : ¬(G.vertices.length ^ (k + 1) + c < G.vertices.length ^ (k + 1)) := by omega
      simp [hge, hc, hdeg]

private theorem mem_kTreeCliqueTreeGraph_edges_iff (k : ℕ) (G : Graph) (a b : ℕ) :
    (a, b) ∈ (kTreeCliqueTreeGraph k G).edges ↔
      ∃ c₁ c₀, isValidCliqueCode (k + 1) G c₁ = true ∧ isValidCliqueCode k G c₀ = true ∧
        kCliqueDegGeTwo k G c₀ = true ∧ tupleSubset k (k + 1) G.vertices.length c₀ c₁ = true ∧
        a = 2 * c₁ ∧ b = 2 * c₀ + 1 := by
  set L := G.vertices.length
  simp only [kTreeCliqueTreeGraph_edges_eq, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨eidx, _, he⟩
    rw [kTreeEdgeAt_eq] at he
    dsimp only at he
    split_ifs at he with hcond
    injection he with hpair
    simp only [Bool.and_eq_true] at hcond
    exact ⟨eidx / L ^ k, eidx % L ^ k, hcond.1.1.1, hcond.1.1.2, hcond.1.2, hcond.2,
      (congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  · rintro ⟨c₁, c₀, hc₁, hc₀, hdeg, hsub, rfl, rfl⟩
    have h1 := (isValidCliqueCode_spec hc₁).1
    have h0 := (isValidCliqueCode_spec hc₀).1
    have hLkpos : 0 < L ^ k := lt_of_le_of_lt (Nat.zero_le _) h0
    have heidx_lt : c₁ * L ^ k + c₀ < L ^ (k + 1) * L ^ k := by
      have : (c₁ + 1) * L ^ k ≤ L ^ (k + 1) * L ^ k := Nat.mul_le_mul_right _ h1
      nlinarith
    have hdiv : (c₁ * L ^ k + c₀) / L ^ k = c₁ := by
      rw [Nat.mul_comm _ (L ^ k), Nat.mul_add_div hLkpos, Nat.div_eq_of_lt h0, Nat.add_zero]
    have hmod : (c₁ * L ^ k + c₀) % L ^ k = c₀ := by
      rw [Nat.mul_comm _ (L ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    refine ⟨c₁ * L ^ k + c₀, heidx_lt, ?_⟩
    rw [kTreeEdgeAt_eq]
    simp [L, hdiv, hmod, hc₁, hc₀, hdeg, hsub]

/-- Unconditional identity: on `𝒯 = kTreeCliqueTreeGraph k G`, `kTreeVertIdCap` never truncates
any vertex ID. -/
theorem kTreeVertIdCap_eq_getD (k : ℕ) (G : Graph) (u : ℕ) :
    kTreeVertIdCap k G (kTreeCliqueTreeGraph k G) u =
      (kTreeCliqueTreeGraph k G).vertices.getD u 0 := by
  rw [kTreeVertIdCap_eq]
  apply min_eq_left
  by_cases hu : u < (kTreeCliqueTreeGraph k G).vertices.length
  · have hmem : (kTreeCliqueTreeGraph k G).vertices.getD u 0 ∈
        (kTreeCliqueTreeGraph k G).vertices := by
      change ((kTreeCliqueTreeGraph k G).vertices[u]?).getD 0 ∈ _
      rw [List.getElem?_eq_getElem hu, Option.getD_some]
      exact List.getElem_mem hu
    rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G _).mp hmem with
      ⟨c, hc, heq⟩ | ⟨c, hc, _, heq⟩
    · have hclt := (isValidCliqueCode_spec hc).1
      omega
    · have hclt := (isValidCliqueCode_spec hc).1
      rcases Nat.eq_zero_or_pos G.vertices.length with hL0 | hLpos
      · rw [hL0] at hclt ⊢
        cases k with
        | zero => simp at hclt; omega
        | succ k => simp at hclt
      · have hpow : G.vertices.length ^ k ≤ G.vertices.length ^ (k + 1) :=
          Nat.pow_le_pow_right hLpos (Nat.le_succ k)
        omega
  · change ((kTreeCliqueTreeGraph k G).vertices[u]?).getD 0 ≤ _
    rw [List.getElem?_eq_none (by omega), Option.getD_none]
    omega

private noncomputable def kTreeCliqueTreeGraphToNode (k : ℕ) (G : Graph) :
    {x // x ∈ (kTreeCliqueTreeGraph k G).vertices} → KTreeNode G.induced k := fun ⟨x, hx⟩ =>
  if hev : x % 2 = 0 then
    have hc : isValidCliqueCode (k + 1) G (x / 2) = true := by
      rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x).mp hx with
        ⟨c, hc, rfl⟩ | ⟨c, _, _, rfl⟩
      · simpa using hc
      · omega
    ⟨cliqueCodeSet (k + 1) G (x / 2), cliqueCodeSet_isClique hc, Set.toFinite _,
      Or.inl (cliqueCodeSet_ncard hc)⟩
  else
    have hc : isValidCliqueCode k G (x / 2) = true ∧ kCliqueDegGeTwo k G (x / 2) = true := by
      rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x).mp hx with
        ⟨c, _, rfl⟩ | ⟨c, hc, hdeg, rfl⟩
      · omega
      · have hd : (2 * c + 1) / 2 = c := by omega
        simpa [hd] using And.intro hc hdeg
    ⟨cliqueCodeSet k G (x / 2), cliqueCodeSet_isClique hc.1, Set.toFinite _,
      Or.inr ⟨cliqueCodeSet_ncard hc.1, (kCliqueDegGeTwo_iff hc.1).mp hc.2⟩⟩

private theorem kTreeCliqueTreeGraphToNode_bijective (k : ℕ) (G : Graph) :
    Function.Bijective (kTreeCliqueTreeGraphToNode k G) := by
  classical
  let 𝒯 := kTreeCliqueTreeGraph k G
  constructor
  · intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    have hset : (kTreeCliqueTreeGraphToNode k G ⟨x₁, hx₁⟩).1 =
        (kTreeCliqueTreeGraphToNode k G ⟨x₂, hx₂⟩).1 := congrArg Subtype.val heq
    rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x₁).mp hx₁ with
      ⟨c₁, hc₁, rfl⟩ | ⟨c₁, hc₁, hdeg₁, rfl⟩ <;>
    rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x₂).mp hx₂ with
      ⟨c₂, hc₂, rfl⟩ | ⟨c₂, hc₂, hdeg₂, rfl⟩
    · simp only [kTreeCliqueTreeGraphToNode, show (2 * c₁) % 2 = 0 by omega,
        show (2 * c₂) % 2 = 0 by omega, ↓reduceDIte, show (2 * c₁) / 2 = c₁ by omega,
        show (2 * c₂) / 2 = c₂ by omega] at hset
      exact Subtype.ext (show 2 * c₁ = 2 * c₂ by rw [isValidCliqueCode_unique hc₁ hc₂ hset])
    · simp only [kTreeCliqueTreeGraphToNode, show (2 * c₁) % 2 = 0 by omega,
        show ¬((2 * c₂ + 1) % 2 = 0) by omega, ↓reduceDIte, show (2 * c₁) / 2 = c₁ by omega,
        show (2 * c₂ + 1) / 2 = c₂ by omega] at hset
      have h1 := congrArg Set.ncard hset
      rw [cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂] at h1; omega
    · simp only [kTreeCliqueTreeGraphToNode, show ¬((2 * c₁ + 1) % 2 = 0) by omega,
        show (2 * c₂) % 2 = 0 by omega, ↓reduceDIte, show (2 * c₁ + 1) / 2 = c₁ by omega,
        show (2 * c₂) / 2 = c₂ by omega] at hset
      have h1 := congrArg Set.ncard hset
      rw [cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂] at h1; omega
    · simp only [kTreeCliqueTreeGraphToNode, show ¬((2 * c₁ + 1) % 2 = 0) by omega,
        show ¬((2 * c₂ + 1) % 2 = 0) by omega, ↓reduceDIte,
        show (2 * c₁ + 1) / 2 = c₁ by omega, show (2 * c₂ + 1) / 2 = c₂ by omega] at hset
      exact Subtype.ext (show 2 * c₁ + 1 = 2 * c₂ + 1 by rw [isValidCliqueCode_unique hc₁ hc₂ hset])
  · intro ⟨S, hcl, hfin, hcase⟩
    rcases hcase with h1 | ⟨hkS, hdeg⟩
    · obtain ⟨c, hc, hS⟩ := exists_validCliqueCode_of_isClique hcl h1
      have hmem : 2 * c ∈ 𝒯.vertices :=
        (mem_kTreeCliqueTreeGraph_vertices_iff k G _).mpr (Or.inl ⟨c, hc, rfl⟩)
      refine ⟨⟨2 * c, hmem⟩, Subtype.ext ?_⟩
      simp only [kTreeCliqueTreeGraphToNode, show (2 * c) % 2 = 0 by omega, ↓reduceDIte,
        show (2 * c) / 2 = c by omega, hS]
    · obtain ⟨c, hc, hS⟩ := exists_validCliqueCode_of_isClique hcl hkS
      have hdeg' : kCliqueDegGeTwo k G c = true := (kCliqueDegGeTwo_iff hc).mpr (hS.symm ▸ hdeg)
      have hmem : 2 * c + 1 ∈ 𝒯.vertices :=
        (mem_kTreeCliqueTreeGraph_vertices_iff k G _).mpr (Or.inr ⟨c, hc, hdeg', rfl⟩)
      refine ⟨⟨2 * c + 1, hmem⟩, Subtype.ext ?_⟩
      simp only [kTreeCliqueTreeGraphToNode, show ¬((2 * c + 1) % 2 = 0) by omega, ↓reduceDIte,
        show (2 * c + 1) / 2 = c by omega, hS]

/-- **Lemma 9 (`ADKK12`, LogSpace isomorphism)**: the LogSpace-constructed graph
`kTreeCliqueTreeGraph k G` is canonically isomorphic to `kTreeCliqueTree G.induced k`. -/
noncomputable def kTreeCliqueTreeGraphIso (k : ℕ) (G : Graph) :
    (kTreeCliqueTreeGraph k G).induced ≃g kTreeCliqueTree G.induced k :=
  { toEquiv := Equiv.ofBijective (kTreeCliqueTreeGraphToNode k G)
      (kTreeCliqueTreeGraphToNode_bijective k G)
    map_rel_iff' := by
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      change (kTreeCliqueTree G.induced k).Adj (kTreeCliqueTreeGraphToNode k G ⟨x₁, hx₁⟩)
          (kTreeCliqueTreeGraphToNode k G ⟨x₂, hx₂⟩) ↔
        (kTreeCliqueTreeGraph k G).induced.Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
      rw [kTreeCliqueTree_adj, Graph.induced_adj]
      rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x₁).mp hx₁ with
        ⟨c₁, hc₁, rfl⟩ | ⟨c₁, hc₁, hdeg₁, rfl⟩ <;>
      rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x₂).mp hx₂ with
        ⟨c₂, hc₂, rfl⟩ | ⟨c₂, hc₂, hdeg₂, rfl⟩
      · simp only [kTreeCliqueTreeGraphToNode, show (2 * c₁) % 2 = 0 by omega,
          show (2 * c₂) % 2 = 0 by omega, ↓reduceDIte, show (2 * c₁) / 2 = c₁ by omega,
          show (2 * c₂) / 2 = c₂ by omega, cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂]
        constructor
        · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> omega
        · rintro ⟨_, hm | hm⟩ <;>
            (obtain ⟨_, _, _, _, _, _, _, hb⟩ :=
                (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
             omega)
      · simp only [kTreeCliqueTreeGraphToNode, show (2 * c₁) % 2 = 0 by omega,
          show ¬((2 * c₂ + 1) % 2 = 0) by omega, ↓reduceDIte, show (2 * c₁) / 2 = c₁ by omega,
          show (2 * c₂ + 1) / 2 = c₂ by omega, cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂]
        constructor
        · rintro (⟨h, _, _⟩ | ⟨_, _, hsub⟩)
          · omega
          · refine ⟨by omega, Or.inl ((mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mpr
              ⟨c₁, c₂, hc₁, hc₂, hdeg₂,
                (tupleSubset_iff_cliqueCodeSet_subset hc₂).mpr hsub, rfl, rfl⟩)⟩
        · rintro ⟨_, hm | hm⟩
          · obtain ⟨d₁, d₀, _, _, _, hsub, ha, hb⟩ :=
              (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
            have hd1 : d₁ = c₁ := by omega
            have hd0 : d₀ = c₂ := by omega
            subst hd1; subst hd0
            exact Or.inr ⟨trivial, trivial, (tupleSubset_iff_cliqueCodeSet_subset hc₂).mp hsub⟩
          · obtain ⟨_, _, _, _, _, _, ha, _⟩ := (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
            omega
      · simp only [kTreeCliqueTreeGraphToNode,
          show ¬((2 * c₁ + 1) % 2 = 0) by omega, show (2 * c₂) % 2 = 0 by omega, ↓reduceDIte,
          show (2 * c₁ + 1) / 2 = c₁ by omega, show (2 * c₂) / 2 = c₂ by omega,
          cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂]
        constructor
        · rintro (⟨_, _, hsub⟩ | ⟨h, _, _⟩)
          · refine ⟨by omega, Or.inr ((mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mpr
              ⟨c₂, c₁, hc₂, hc₁, hdeg₁,
                (tupleSubset_iff_cliqueCodeSet_subset hc₁).mpr hsub, rfl, rfl⟩)⟩
          · omega
        · rintro ⟨_, hm | hm⟩
          · obtain ⟨_, _, _, _, _, _, ha, _⟩ := (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
            omega
          · obtain ⟨d₁, d₀, _, _, _, hsub, ha, hb⟩ :=
              (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
            have hd1 : d₁ = c₂ := by omega
            have hd0 : d₀ = c₁ := by omega
            subst hd1; subst hd0
            exact Or.inl ⟨trivial, trivial, (tupleSubset_iff_cliqueCodeSet_subset hc₁).mp hsub⟩
      · simp only [kTreeCliqueTreeGraphToNode,
          show ¬((2 * c₁ + 1) % 2 = 0) by omega, show ¬((2 * c₂ + 1) % 2 = 0) by omega,
          ↓reduceDIte, show (2 * c₁ + 1) / 2 = c₁ by omega,
          show (2 * c₂ + 1) / 2 = c₂ by omega, cliqueCodeSet_ncard hc₁, cliqueCodeSet_ncard hc₂]
        constructor
        · rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega
        · rintro ⟨_, hm | hm⟩ <;>
            (obtain ⟨_, _, _, _, _, _, ha, _⟩ :=
                (mem_kTreeCliqueTreeGraph_edges_iff k G _ _).mp hm
             omega) }

theorem kTreeCliqueTreeGraphIso_bag_eq (k : ℕ) (G : Graph)
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) :
    (kTreeCliqueTreeGraphIso k G x).1 =
      if x.1 % 2 = 0 then cliqueCodeSet (k + 1) G (x.1 / 2)
      else cliqueCodeSet k G (x.1 / 2) := by
  rcases x with ⟨x, hx⟩
  simp only [kTreeCliqueTreeGraphIso, kTreeCliqueTreeGraphToNode, RelIso.coe_fn_mk,
    Equiv.ofBijective_apply]
  by_cases h : x % 2 = 0 <;> simp [h]

theorem kTreeCliqueTreeGraphIso_even_iff (k : ℕ) (G : Graph)
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) :
    x.1 % 2 = 0 ↔ (kTreeCliqueTreeGraphIso k G x).1.ncard = k + 1 := by
  rcases x with ⟨x, hx⟩
  rw [kTreeCliqueTreeGraphIso_bag_eq]
  rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x).mp hx with
    ⟨c, hc, rfl⟩ | ⟨c, hc, _, rfl⟩
  · simp [show (2 * c) % 2 = 0 by omega, show (2 * c) / 2 = c by omega, cliqueCodeSet_ncard hc]
  · simp only [show ¬((2 * c + 1) % 2 = 0) by omega, ↓reduceIte,
      show (2 * c + 1) / 2 = c by omega, cliqueCodeSet_ncard hc, false_iff]
    omega

theorem kTreeNodeContains_iff (k : ℕ) (G : Graph)
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) (v : {v // v ∈ G.vertices}) :
    kTreeNodeContains k G (kTreeCliqueTreeGraph k G) (firstVertOf (kTreeCliqueTreeGraph k G) x)
        (firstVertOf G v) = true ↔
      v ∈ (kTreeCliqueTreeGraphIso k G x).1 := by
  rw [kTreeNodeContains_eq]
  dsimp only
  rw [kTreeVertIdCap_eq_getD, kTreeCliqueTreeGraphIso_bag_eq]
  have hget : (kTreeCliqueTreeGraph k G).vertices.getD
      (firstVertOf (kTreeCliqueTreeGraph k G) x) 0 = x.1 := by
    change ((kTreeCliqueTreeGraph k G).vertices[firstVertOf (kTreeCliqueTreeGraph k G) x]?).getD 0
      = x.1
    rw [List.getElem?_eq_getElem (firstVertOf_lt _ x), Option.getD_some, getElem_firstVertOf]
  rw [hget]
  by_cases h : x.1 % 2 = 0 <;> simp [h, cliqueCodeSet]

theorem kTreeCliqueTreeGraph_getD_firstVertOf (k : ℕ) (G : Graph)
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) :
    kTreeVertIdCap k G (kTreeCliqueTreeGraph k G) (firstVertOf (kTreeCliqueTreeGraph k G) x) =
      x.1 := by
  rw [kTreeVertIdCap_eq_getD]
  change ((kTreeCliqueTreeGraph k G).vertices[firstVertOf (kTreeCliqueTreeGraph k G) x]?).getD 0
    = x.1
  rw [List.getElem?_eq_getElem (firstVertOf_lt _ x), Option.getD_some, getElem_firstVertOf]

theorem kTreeCliqueTreeGraph_validCode (k : ℕ) (G : Graph)
    (x : {x // x ∈ (kTreeCliqueTreeGraph k G).vertices}) :
    (x.1 % 2 = 0 → isValidCliqueCode (k + 1) G (x.1 / 2) = true) ∧
    (x.1 % 2 ≠ 0 → isValidCliqueCode k G (x.1 / 2) = true) := by
  rcases (mem_kTreeCliqueTreeGraph_vertices_iff k G x.1).mp x.2 with
    ⟨c, hc, heq⟩ | ⟨c, hc, _, heq⟩
  · constructor
    · intro _
      have hd : x.1 / 2 = c := by omega
      simpa [hd] using hc
    · intro h; omega
  · constructor
    · intro h; omega
    · intro _
      have hd : x.1 / 2 = c := by omega
      simpa [hd] using hc

/-! ### Part 3: Tree Depth and Unique Centre Correctness (`treeDepthIdx`, `treeCenterIdx`) -/

/-- Exact distance characterization on finite trees: `treeDepthIdx 𝒯 r v` equals
`𝒯.induced.dist r v`. -/
theorem treeDepthIdx_eq_dist {𝒯 : Graph} (hT : 𝒯.induced.IsTree)
    (r v : {x // x ∈ 𝒯.vertices}) :
    treeDepthIdx 𝒯 (firstVertOf 𝒯 r) (firstVertOf 𝒯 v) = 𝒯.induced.dist r v := by
  classical
  rw [treeDepthIdx_eq]
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.range 𝒯.vertices.length).filter fun u =>
      graphIsFirstVert 𝒯 u && decide (u ≠ firstVertOf 𝒯 v) &&
        treeIsInSubtreeIdx 𝒯 (firstVertOf 𝒯 r) u (firstVertOf 𝒯 v)).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnodup]
  have hcard_anc : ((hT.ancestorFinset r v).erase v).card = 𝒯.induced.dist r v := by
    rw [Finset.card_erase_of_mem ((hT.mem_ancestorFinset_iff).mpr (hT.isAncestor_refl r v)),
      hT.card_ancestorFinset, SimpleGraph.vertexLength_def]
    omega
  rw [← hcard_anc]
  refine Finset.card_bij
    (fun u hu =>
      let hmem := List.mem_filter.mp (List.mem_toFinset.mp hu)
      let hf : graphIsFirstVert 𝒯 u = true := by
        simp only [Bool.and_eq_true] at hmem; exact hmem.2.1.1
      vertOfFirstIdx 𝒯 hf)
    (fun u hu => by
      have hmem := List.mem_filter.mp (List.mem_toFinset.mp hu)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
      have hf : graphIsFirstVert 𝒯 u = true := hmem.2.1.1
      rw [Finset.mem_erase, hT.mem_ancestorFinset_iff]
      refine ⟨fun heq => hmem.2.1.2 (by
          have := congrArg (firstVertOf 𝒯) heq
          rwa [firstVertOf_vertOfFirstIdx] at this), ?_⟩
      have hsub := hmem.2.2
      rw [← firstVertOf_vertOfFirstIdx 𝒯 hf] at hsub
      obtain ⟨_, hsec⟩ := (treeIsInSubtreeIdx_spec hT r (vertOfFirstIdx 𝒯 hf) _).mp hsub
      rw [vertOfFirstIdx_firstVertOf] at hsec
      exact (hT.mem_sector_iff).mp hsec)
    (fun u₁ hu₁ u₂ hu₂ heq => by
      have h1 := congrArg (firstVertOf 𝒯) heq
      dsimp only at h1
      rwa [firstVertOf_vertOfFirstIdx, firstVertOf_vertOfFirstIdx] at h1)
    (fun a ha => by
      rw [Finset.mem_erase, hT.mem_ancestorFinset_iff] at ha
      refine ⟨firstVertOf 𝒯 a, ?_, vertOfFirstIdx_firstVertOf 𝒯 a⟩
      rw [List.mem_toFinset, List.mem_filter, List.mem_range]
      refine ⟨firstVertOf_lt 𝒯 a, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨graphIsFirstVert_firstVertOf 𝒯 a, (firstVertOf_injective 𝒯).ne ha.1⟩, ?_⟩
      exact (treeIsInSubtreeIdx_spec hT r a (firstVertOf 𝒯 v)).mpr
        ⟨graphIsFirstVert_firstVertOf 𝒯 v, by
          rw [vertOfFirstIdx_firstVertOf]; exact (hT.mem_sector_iff).mpr ha.2⟩)

/-- Exact characterization of `isTreeCenterIdx 𝒯 u`: holds iff `u` is the first-occurrence index of
a centre (`IsGraphCenter 𝒯.induced`). -/
theorem isTreeCenterIdx_iff {𝒯 : Graph} (hT : 𝒯.induced.IsTree) (u : ℕ) :
    isTreeCenterIdx 𝒯 u = true ↔
      ∃ hu : graphIsFirstVert 𝒯 u = true, IsGraphCenter 𝒯.induced (vertOfFirstIdx 𝒯 hu) := by
  classical
  have hne : Nonempty {x // x ∈ 𝒯.vertices} := hT.connected.nonempty
  rw [isTreeCenterIdx_eq]
  dsimp only
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.any_eq_true,
    List.mem_range, decide_eq_false_iff_not, not_exists, not_and, not_not]
  constructor
  · rintro ⟨hu, hno⟩
    refine ⟨hu, fun w => ?_⟩
    set uV := vertOfFirstIdx 𝒯 hu
    rw [graphEccentricity_eq_sup, graphEccentricity_eq_sup]
    refine Finset.sup_le fun v₂ _ => ?_
    have hnot := hno (firstVertOf 𝒯 w) (firstVertOf_lt 𝒯 w)
      (graphIsFirstVert_firstVertOf 𝒯 w) (firstVertOf 𝒯 v₂) (firstVertOf_lt 𝒯 v₂)
      (graphIsFirstVert_firstVertOf 𝒯 v₂)
    by_contra hlt_sup
    have hlt_all : ∀ v₁ : {x // x ∈ 𝒯.vertices}, 𝒯.induced.dist w v₁ < 𝒯.induced.dist uV v₂ := by
      intro v₁
      have h1 : 𝒯.induced.dist w v₁ ≤ Finset.univ.sup (fun x => 𝒯.induced.dist w x) :=
        Finset.le_sup (Finset.mem_univ v₁)
      omega
    refine hnot fun x _ hxf => ?_
    have hv₁eq := treeDepthIdx_eq_dist hT w (vertOfFirstIdx 𝒯 hxf)
    have hu₂eq := treeDepthIdx_eq_dist hT uV v₂
    rw [firstVertOf_vertOfFirstIdx 𝒯 hxf] at hv₁eq
    rw [firstVertOf_vertOfFirstIdx 𝒯 hu] at hu₂eq
    have hlt := hlt_all (vertOfFirstIdx 𝒯 hxf)
    omega
  · rintro ⟨hu, hcen⟩
    refine ⟨hu, fun w _ hwf v₂ _ hv₂f hlt_all => ?_⟩
    set uV := vertOfFirstIdx 𝒯 hu
    set wV := vertOfFirstIdx 𝒯 hwf
    set v₂V := vertOfFirstIdx 𝒯 hv₂f
    have hle : 𝒯.induced.dist uV v₂V ≤ graphEccentricity 𝒯.induced wV :=
      (Finset.le_sup (f := fun x => 𝒯.induced.dist uV x) (Finset.mem_univ v₂V)).trans (hcen wV)
    obtain ⟨v₁V, _, hv₁max⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun x => 𝒯.induced.dist wV x)
    have hlt_depth := hlt_all (firstVertOf 𝒯 v₁V) (firstVertOf_lt 𝒯 v₁V)
      (graphIsFirstVert_firstVertOf 𝒯 v₁V)
    rw [← firstVertOf_vertOfFirstIdx 𝒯 hwf, ← firstVertOf_vertOfFirstIdx 𝒯 hu,
      ← firstVertOf_vertOfFirstIdx 𝒯 hv₂f, treeDepthIdx_eq_dist hT wV v₁V,
      treeDepthIdx_eq_dist hT uV v₂V] at hlt_depth
    change 𝒯.induced.dist uV v₂V ≤ Finset.univ.sup (fun x => 𝒯.induced.dist wV x) at hle
    rw [hv₁max] at hle
    omega

/-- Exact specification of `treeCenterIdx 𝒯`: when a finite tree `𝒯` has a unique centre `R`,
`treeCenterIdx 𝒯 = firstVertOf 𝒯 R`. -/
theorem treeCenterIdx_spec {𝒯 : Graph} (hT : 𝒯.induced.IsTree)
    {R : {x // x ∈ 𝒯.vertices}} (huniq : ∀ u, IsGraphCenter 𝒯.induced u ↔ u = R) :
    treeCenterIdx 𝒯 = firstVertOf 𝒯 R := by
  rw [treeCenterIdx_eq]
  have hmem : firstVertOf 𝒯 R ∈ (List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨firstVertOf_lt 𝒯 R, (isTreeCenterIdx_iff hT _).mpr
      ⟨graphIsFirstVert_firstVertOf 𝒯 R, ?_⟩⟩
    rw [vertOfFirstIdx_firstVertOf]
    exact (huniq R).mpr rfl
  have honly : ∀ x ∈ (List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯),
      x = firstVertOf 𝒯 R := by
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨hf, hcen⟩ := (isTreeCenterIdx_iff hT x).mp hx.2
    have hR := (huniq _).mp hcen
    rw [← firstVertOf_vertOfFirstIdx 𝒯 hf, hR]
  cases hfil : (List.range 𝒯.vertices.length).filter (isTreeCenterIdx 𝒯) with
  | nil => rw [hfil] at hmem; cases hmem
  | cons a rest =>
    have ha : a = firstVertOf 𝒯 R := honly a (by rw [hfil]; exact List.mem_cons_self ..)
    simp [ha]

end Papers.arxiv_2408_10338
