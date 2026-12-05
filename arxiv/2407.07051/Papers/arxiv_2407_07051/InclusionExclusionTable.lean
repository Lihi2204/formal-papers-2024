module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.GridMinorHardness
public import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List
import TauCeti.Computability.Primrec.Bitwise

/-!
# Inclusion-Exclusion Tables and Alternating-Enumerator Identities

This module defines the executable inclusion-exclusion query/sign generators and table-based
alternating-enumerator evaluators used in both the parameterized (`ParamHardness`) and
fine-grained (`FineGrainedHardness`) hardness reductions:

* `canonicalEdges`, `queriesIE`, `signsIE`: executable inclusion-exclusion query and parity lists.
* `foldl_signsIE_eq_altEnum_mul_colSubCount`: exact inclusion-exclusion identity over any
  commutative ring `R`.
* `evalTableZMod`, `altEnumZModFromTable`, `altEnumZModFromTable_correct`: modular alternating
  enumerator evaluator and correctness proof.
* `maskOfEncSimpleGraph`, `maskOfEncSimpleGraph_lt`, `graphOfMask_maskOfEncSimpleGraph`:
  bitmask encoding of `EncSimpleGraph`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 2: Inclusion-Exclusion Reduction `#ParColSub(ℋ) ≤_T #ParIndSub(Φ)` -/

section InclusionExclusionTable

private theorem primrec_getD {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) (d : β) :
    Primrec fun a => (fl a).getD (fi a) d :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const d)
    (show Primrec₂ (fun (_ : α) (x : β) => x) from Primrec.snd)).of_eq
    fun a => by rw [List.getD_eq_getElem?_getD]; cases (fl a)[fi a]? <;> rfl


/-- Canonical nodup list of edges `(i, j)` with `i < j < H.1` present in `H : EncSimpleGraph`. -/
@[expose] def canonicalEdges (H : EncSimpleGraph) : List (ℕ × ℕ) :=
  (pairList H.1).filter fun e => EncColoredGraph.memEdgeList H.2 e.1 e.2

/-- Inclusion-exclusion query list `(k, G_{\setminus X, Y}^\circ)` for `(H, G)`. -/
@[expose] def queriesIE (H : EncSimpleGraph) (G : EncColoredGraph)
  : List (ℕ × Cslib.Complexity.Graph) :=
  let k := H.1
  let eH := canonicalEdges H
  let G' := G.restrictToH k eH
  (List.range (2 ^ k)).flatMap fun maskX =>
    let X := (List.range k).filter fun i => maskX.testBit i
    (List.range (2 ^ eH.length)).map fun maskY =>
      let Y := (List.range eH.length).flatMap fun idx =>
        if maskY.testBit idx then [eH.getD idx (0, 0)] else []
      (k, G'.deleteColorsAndColorEdges X Y)

/-- Parity sign bit (`true` iff `|X| + |Y|` is odd) corresponding 1-to-1 with `queriesIE H G`. -/
@[expose] def signsIE (H : EncSimpleGraph) : List Bool :=
  let k := H.1
  let eH := canonicalEdges H
  (List.range (2 ^ k)).flatMap fun maskX =>
    let pX := popCount k maskX
    (List.range (2 ^ eH.length)).map fun maskY =>
      decide ((pX + popCount eH.length maskY) % 2 = 1)

theorem queriesIE_eq_flatMap (H : EncSimpleGraph) (G : EncColoredGraph) :
    queriesIE H G = (List.range (2 ^ H.1)).flatMap fun maskX =>
      let X := (List.range H.1).filter fun i => maskX.testBit i
      (List.range (2 ^ (canonicalEdges H).length)).map fun maskY =>
        let Y := (List.range (canonicalEdges H).length).flatMap fun idx =>
          if maskY.testBit idx then [(canonicalEdges H).getD idx (0, 0)] else []
        (H.1, (G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges X Y) := by rfl

theorem mem_queriesIE_fst {H : EncSimpleGraph} {G : EncColoredGraph}
    {q : ℕ × Cslib.Complexity.Graph} (hq : q ∈ queriesIE H G) : q.1 = H.1 := by
  simp only [queriesIE, List.mem_flatMap, List.mem_map] at hq
  rcases hq with ⟨_, _, _, _, rfl⟩
  rfl

theorem signsIE_eq_flatMap (H : EncSimpleGraph) :
    signsIE H = (List.range (2 ^ H.1)).flatMap fun maskX =>
      (List.range (2 ^ (canonicalEdges H).length)).map fun maskY =>
        decide ((popCount H.1 maskX + popCount (canonicalEdges H).length maskY) % 2 = 1) := by rfl

private theorem mem_canonicalEdges_iff (H : EncSimpleGraph) {a b : ℕ} :
    (a, b) ∈ canonicalEdges H ↔
      ∃ (ha : a < H.1) (hb : b < H.1), a < b ∧ H.toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  simp only [canonicalEdges, List.mem_filter, mem_pairList_iff, EncSimpleGraph.toSimpleGraph_adj]
  constructor
  · rintro ⟨⟨hab, hb⟩, hadj⟩
    exact ⟨Nat.lt_trans hab hb, hb, hab, hadj⟩
  · rintro ⟨_, hb, hab, hadj⟩
    exact ⟨⟨hab, hb⟩, hadj⟩

private theorem canonicalEdges_restrictToH_eq (H : EncSimpleGraph) (G : EncColoredGraph) :
    G.restrictToH H.1 (canonicalEdges H) = G.restrictToH H.1 (encEdgesOfFin H.toSimpleGraph) := by
  ext : 1
  · rw [EncColoredGraph.restrictToH_coloredVertices, EncColoredGraph.restrictToH_coloredVertices]
  · rw [EncColoredGraph.restrictToH_edges, EncColoredGraph.restrictToH_edges]
    refine List.filter_congr fun e _ => ?_
    by_cases h1 : G.colorOf e.1 < H.1
    · by_cases h2 : G.colorOf e.2 < H.1
      · simp only [h1, h2, decide_true, Bool.true_and]
        rw [Bool.eq_iff_iff, EncColoredGraph.memEdgeList_eq_true_iff,
          EncColoredGraph.memEdgeList_eq_true_iff]
        simp only [mem_canonicalEdges_iff, mem_encEdgesOfFin_iff]
      · simp [h1, h2]
    · simp [h1]

/-- `popCount n mask` equals the number of set bits of `mask` below `n`. -/
theorem popCount_eq_card_filter (n mask : ℕ) :
    popCount n mask = ((Finset.range n).filter fun i => mask.testBit i = true).card := by
  induction n with
  | zero => simp [popCount_zero]
  | succ n ih =>
    rw [popCount_succ, ih, Finset.range_add_one, Finset.filter_insert]
    have hnot : n ∉ (Finset.range n).filter (fun i => mask.testBit i = true) := by simp
    split_ifs with hb
    · rw [Finset.card_insert_of_notMem hnot]
    · simp

private theorem canonicalEdges_nodup (H : EncSimpleGraph) : (canonicalEdges H).Nodup :=
  (pairList_nodup H.1).filter _

/-- Exact inclusion-exclusion identity connecting the executable query/sign lists `queriesIE` and
`signsIE` to `Φ.altEnum H.toSimpleGraph * #Sub(H^{can} → G)` over any commutative ring `R`. -/
theorem foldl_signsIE_eq_altEnum_mul_colSubCount {R : Type*} [CommRing R]
    (Φ : GraphInvariant R) (H : EncSimpleGraph) (G : EncColoredGraph) :
    ((signsIE H).zip ((queriesIE H G).map fun q => (Φ.slice q.1).indSubCount q.2.induced)).foldl
        (fun acc (p : Bool × R) => if p.1 then acc - p.2 else acc + p.2) 0 =
      Φ.altEnum H.toSimpleGraph * (EncColoredGraph.encColSubCount H.toSimpleGraph G : R) := by
  classical
  let k := H.1
  let eH := canonicalEdges H
  let G' := G.restrictToH k eH
  have hG'_eq : G' = G.restrictToH k (encEdgesOfFin H.toSimpleGraph) :=
    canonicalEdges_restrictToH_eq H G
  obtain ⟨hcol_lt, _, hHcol, hcolSub_eq⟩ :=
    EncColoredGraph.restrictToH_props H.toSimpleGraph G
  rw [← hG'_eq] at hcol_lt hHcol hcolSub_eq
  -- First reduce the left-hand `foldl` over `zip` to a double sum over `Fin (2^k)` and
  -- `Fin (2^eH.length)`.
  have hfold_gen : ∀ (l : List (Bool × R)) (init : R),
      l.foldl (fun acc (p : Bool × R) => if p.1 then acc - p.2 else acc + p.2) init =
        init + (l.map fun p => if p.1 then -p.2 else p.2).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      cases a.1 <;> simp [sub_eq_add_neg, add_assoc]
  rw [hfold_gen, zero_add]
  have hzip_flatMap : ∀ (l : List ℕ) (f : ℕ → List Bool) (g : ℕ → List R),
      (∀ a ∈ l, (f a).length = (g a).length) →
      (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
    intro l f g hlen
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [List.zip_append (hlen a List.mem_cons_self),
        ih (fun x hx => hlen x (List.mem_cons_of_mem a hx))]
  have hmap_flatMap : (queriesIE H G).map (fun q => (Φ.slice q.1).indSubCount q.2.induced) =
      (List.range (2 ^ k)).flatMap fun maskX =>
        let X := (List.range k).filter fun i => maskX.testBit i
        (List.range (2 ^ eH.length)).map fun maskY =>
          let Y := (List.range eH.length).flatMap fun idx =>
            if maskY.testBit idx then [eH.getD idx (0, 0)] else []
          (Φ.slice k).indSubCount (G'.deleteColorsAndColorEdges X Y).induced := by
    simp only [queriesIE, List.map_flatMap, List.map_map, Function.comp_def, k, eH, G']
  rw [hmap_flatMap]
  unfold signsIE
  dsimp only [k, eH]
  have hsum_flatMap : ∀ (l : List ℕ) (f : ℕ → List R),
      (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
    intro l f; induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]
  have hzip_map_same : ∀ (l : List ℕ) (f : ℕ → Bool) (g : ℕ → R),
      (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
    intro l f g; induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [hzip_flatMap (List.range (2 ^ H.1)) _ _ (fun _ _ => by simp)]
  simp only [List.map_flatMap, hsum_flatMap, hzip_map_same, List.map_map, Function.comp_def]
  have hlist_sum_range : ∀ (n : ℕ) (f : ℕ → R),
      ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih, Finset.sum_range_succ]
  simp_rw [hlist_sum_range]
  -- Bijection between `maskX < 2^k` and `X : Finset (Fin k)`, and `maskY < 2^eH.length` and
  -- `Y ∈ H.toSimpleGraph.edgeFinset.powerset`.
  have hmaskX (maskX : ℕ) (hmX : maskX < 2 ^ k) :
      let X : List ℕ := (List.range k).filter fun i => maskX.testBit i
      let Xset : Finset (Fin k) := Finset.univ.filter fun c => maskX.testBit c.1 = true
      Xset.card = popCount k maskX ∧ ∀ c : Fin k, c ∈ Xset ↔ c.1 ∈ X := by
    intro X Xset
    refine ⟨?_, fun c => by simp [Xset, X, c.2]⟩
    rw [popCount_eq_card_filter]
    refine Finset.card_bij (fun c _ => c.1) (fun c hc => ?_) (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ?_)
    · simp only [Xset, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr c.2, hc⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
  -- Enumerate `H.toSimpleGraph.edgeFinset` via `eH`.
  let edgeAt (idx : Fin eH.length) : Sym2 (Fin k) :=
    let p := eH[idx.1]'idx.2
    have hm := (mem_canonicalEdges_iff H).mp (List.getElem_mem idx.2)
    s(⟨p.1, hm.choose⟩, ⟨p.2, hm.choose_spec.choose⟩)
  have hedgeAt_mem (idx : Fin eH.length) : edgeAt idx ∈ H.toSimpleGraph.edgeFinset := by
    have hm := (mem_canonicalEdges_iff H).mp (List.getElem_mem idx.2)
    exact SimpleGraph.mem_edgeFinset.mpr hm.choose_spec.choose_spec.2
  have hedgeAt_inj : Function.Injective edgeAt := by
    intro i j hEq
    have hi := (mem_canonicalEdges_iff H).mp (List.getElem_mem i.2)
    have hj := (mem_canonicalEdges_iff H).mp (List.getElem_mem j.2)
    dsimp only [edgeAt] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hp : eH[i.1]'i.2 = eH[j.1]'j.2 :=
        Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (canonicalEdges_nodup H)).mp hp)
    · have h1' : (eH[i.1]'i.2).1 = (eH[j.1]'j.2).2 := congrArg Fin.val h1
      have h2' : (eH[i.1]'i.2).2 = (eH[j.1]'j.2).1 := congrArg Fin.val h2
      have hlti : (eH[i.1]'i.2).1 < (eH[i.1]'i.2).2 := hi.choose_spec.choose_spec.1
      have hltj : (eH[j.1]'j.2).1 < (eH[j.1]'j.2).2 := hj.choose_spec.choose_spec.1
      omega
  have hedgeAt_surj : ∀ e ∈ H.toSimpleGraph.edgeFinset, ∃ idx : Fin eH.length, edgeAt idx = e := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : H.toSimpleGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt | hgt
      · have hm : (u.1, v.1) ∈ eH := (mem_canonicalEdges_iff H).mpr ⟨u.2, v.2, hlt, huv⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hm
        refine ⟨⟨idx, hidx⟩, ?_⟩
        dsimp only [edgeAt]
        exact congrArg₂ (fun a b => s(a, b)) (Fin.ext (congrArg Prod.fst hp))
          (Fin.ext (congrArg Prod.snd hp))
      · have hm : (v.1, u.1) ∈ eH := (mem_canonicalEdges_iff H).mpr ⟨v.2, u.2, hgt, huv.symm⟩
        obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hm
        refine ⟨⟨idx, hidx⟩, ?_⟩
        dsimp only [edgeAt]
        rw [Sym2.eq_swap (a := u) (b := v)]
        exact congrArg₂ (fun a b => s(a, b)) (Fin.ext (congrArg Prod.fst hp))
          (Fin.ext (congrArg Prod.snd hp))
  -- Prove the bitmask bijection helper once for any `n : ℕ`.
  have hbit_bij (n : ℕ) :
      ∃ (toS : ℕ → Finset (Fin n)) (fromS : Finset (Fin n) → ℕ),
        (∀ m ∈ Finset.range (2 ^ n), toS m = Finset.univ.filter fun i => m.testBit i.1 = true) ∧
        (∀ s : Finset (Fin n), fromS s ∈ Finset.range (2 ^ n)) ∧
        (∀ m ∈ Finset.range (2 ^ n), fromS (toS m) = m) ∧
        (∀ s : Finset (Fin n), toS (fromS s) = s) := by
    let toS (m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => m.testBit i.1 = true
    let fromS (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, 2 ^ i.1
    have htest (s : Finset (Fin n)) (idx : ℕ) :
        (fromS s).testBit idx = if h : idx < n then decide (⟨idx, h⟩ ∈ s) else false := by
      dsimp only [fromS]
      induction s using Finset.induction_on generalizing idx with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        have hb : (∑ i ∈ s, 2 ^ i.1).testBit a.1 = false := by rw [ih a.1]; simp [a.2, ha]
        have hadd : ∀ {p q : ℕ}, q.testBit p = false → ∀ j,
            (2 ^ p + q).testBit j = ((p == j) || q.testBit j) := by
          intro p q hq j
          have hq0 : (q / 2 ^ p) % 2 = 0 := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at hq
            have : (q / 2 ^ p) % 2 ≠ 1 := fun h1 => by simp [h1] at hq
            omega
          rcases lt_trichotomy j p with hlt | rfl | hgt
          · have hbeq : (p == j) = false := beq_false_of_ne (by omega)
            rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ p = 2 ^ j * 2 ^ (p - j) := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le]
            have hdiv : (2 ^ p + q) / 2 ^ j = 2 ^ (p - j) + q / 2 ^ j := by
              rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
            have heven : 2 ∣ 2 ^ (p - j) := by
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
              have : p - j = d + 1 := by omega
              rw [this, pow_succ]; exact dvd_mul_left 2 _
            obtain ⟨r, hr⟩ := heven
            rw [hdiv, hr, Nat.mul_add_mod]
          · simp only [beq_self_eq_true, Bool.true_or, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (2 ^ j + q) / 2 ^ j = 1 + q / 2 ^ j := by
              rw [show (2 ^ j + q) / 2 ^ j = (2 ^ j * 1 + q) / 2 ^ j by simp,
                Nat.mul_add_div (Nat.two_pow_pos j)]
            rw [hdiv]; simp [Nat.add_mod, hq0]
          · have hbeq : (p == j) = false := beq_false_of_ne (by omega)
            rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (2 ^ p + q) / 2 ^ (p + 1) = q / 2 ^ (p + 1) := by
              have hdiv0 : (2 ^ p + q) / 2 ^ p = 1 + q / 2 ^ p := by
                rw [show (2 ^ p + q) / 2 ^ p = (2 ^ p * 1 + q) / 2 ^ p by simp,
                  Nat.mul_add_div (Nat.two_pow_pos p)]
              rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv0]; omega
            have hpow : 2 ^ j = 2 ^ (p + 1) * 2 ^ (j - (p + 1)) := by
              rw [← pow_add, Nat.add_sub_cancel' hgt]
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
        rw [hadd hb, ih idx]
        split_ifs with hlt
        · by_cases hEq : a.1 = idx
          · have : a = ⟨idx, hlt⟩ := Fin.ext hEq; subst this; simp
          · have hne : (⟨idx, hlt⟩ : Fin n) ≠ a := fun h => hEq (congrArg Fin.val h).symm
            simp [hEq, hne]
        · have hne : a.1 ≠ idx := fun h => hlt (h ▸ a.2); simp [hne]
    have hlt (s : Finset (Fin n)) : fromS s < 2 ^ n := by
      have h1 : fromS s ≤ ∑ i : Fin n, 2 ^ i.1 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have h2 : ∀ m, (∑ i ∈ Finset.range m, 2 ^ i) + 1 = 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
      have h3 : (∑ i : Fin n, 2 ^ i.1) + 1 = 2 ^ n := by
        rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]; exact h2 n
      omega
    refine ⟨toS, fromS, fun _ _ => rfl, fun s => Finset.mem_range.mpr (hlt s), fun m hm => ?_,
      fun s => ?_⟩
    · apply Nat.eq_of_testBit_eq; intro idx
      rw [htest]
      by_cases hlt' : idx < n
      · simp [hlt', toS]
      · simp only [hlt', ↓reduceDIte]
        exact (Nat.testBit_eq_false_of_lt ((Finset.mem_range.mp hm).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hlt')))).symm
    · ext i; simp [toS, htest]
  obtain ⟨toX, fromX, htoX_eq, hfromX_mem, hX_li, hX_ri⟩ := hbit_bij k
  obtain ⟨toIdx, fromIdx, htoIdx_eq, hfromIdx_mem, hIdx_li, hIdx_ri⟩ := hbit_bij eH.length
  -- Rewrite RHS using `altEnum_mul_colSubCount_eq_sum_indSubCount` and `altEnum_slice_eq`.
  rw [← hcolSub_eq, ← GraphInvariant.altEnum_slice_eq Φ H.toSimpleGraph (k :=
    k) (Fintype.card_fin k)]
  have : Fintype {v : ℕ // v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k} :=
    @Fintype.ofFinset ℕ {v : ℕ | v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k}
      (G'.toGraph.vertices.toFinset.filter fun v => G'.colorOf v < k) fun v => by simp
  have hcolSub_def : EncColoredGraph.encColSubCount H.toSimpleGraph G' =
      ColoredGraph.colSubCount (ColoredGraph.canonColor H.toSimpleGraph)
        (G'.toColoredGraphFin k) := by
    rw [EncColoredGraph.encColSubCount_eq_card_hom,
      ColoredGraph.colSubCount_eq_card_colorPreservingHom]
    exact Nat.card_congr
      { toFun := fun ⟨φ, hφv, hφc, hφadj⟩ =>
          ⟨fun i => ⟨φ i, hφv i, by rw [hφc i]; exact i.2⟩,
           fun i => Fin.ext ((EncColoredGraph.toColoredGraphFin_color G' k _).trans (hφc i)),
           fun i j hij => (EncColoredGraph.toColoredGraphFin_adj G' k _ _).mpr (hφadj i j hij)⟩
        invFun := fun ⟨φ, hφc, hφadj⟩ =>
          ⟨fun i => (φ i).1, fun i => (φ i).2.1,
           fun i => (EncColoredGraph.toColoredGraphFin_color G' k (φ i)).symm.trans
             (congrArg Fin.val (hφc i)),
           fun i j hij => (EncColoredGraph.toColoredGraphFin_adj G' k _ _).mp (hφadj i j hij)⟩
        left_inv := fun ⟨_, _, _, _⟩ => Subtype.ext rfl
        right_inv := fun ⟨_, _, _⟩ => Subtype.ext (funext fun _ => Subtype.ext rfl) }
  rw [hcolSub_def]
  rw [altEnum_mul_colSubCount_eq_sum_indSubCount (Φ.slice_isKVertex k) H.toSimpleGraph
    (G'.toColoredGraphFin k) hHcol]
  -- Match outer sum over `maskX ∈ range (2^k)` with `X : Finset (Fin k)`.
  refine Finset.sum_nbij' toX fromX (fun _ _ => Finset.mem_univ _) (fun X _ => hfromX_mem X)
    hX_li (fun X _ => hX_ri X) fun maskX hmX => ?_
  -- Match inner sum over `maskY ∈ range (2^eH.length)` with `Y ∈
  -- H.toSimpleGraph.edgeFinset.powerset`.
  let toY (m : ℕ) : Finset (Sym2 (Fin k)) := (toIdx m).image edgeAt
  let fromY (Y : Finset (Sym2 (Fin k))) : ℕ :=
    fromIdx (Finset.univ.filter fun idx : Fin eH.length => edgeAt idx ∈ Y)
  refine Finset.sum_nbij' toY fromY ?_ ?_ ?_ ?_ fun maskY hmY => ?_
  · intro m _
    rw [Finset.mem_powerset]
    intro e he
    rcases Finset.mem_image.mp he with ⟨idx, _, rfl⟩
    exact hedgeAt_mem idx
  · intro Y _; exact hfromIdx_mem _
  · intro m hm
    have hfilt : (Finset.univ.filter fun idx : Fin eH.length => edgeAt idx ∈ toY m) = toIdx m := by
      ext idx; simp [toY, hedgeAt_inj.eq_iff]
    rw [show fromY (toY m) = fromIdx _ from rfl, hfilt, hIdx_li m hm]
  · intro Y hY
    rw [show toY (fromY Y) = (toIdx _).image edgeAt from rfl, hIdx_ri]
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨idx, hmem, rfl⟩; exact hmem
    · intro he
      obtain ⟨idx, rfl⟩ := hedgeAt_surj e (Finset.mem_powerset.mp hY he)
      exact ⟨idx, he, rfl⟩
  · -- Compare summand at `(maskX, maskY)` using `deleteColorsAndColorEdges_iso`.
    have hXinfo := hmaskX maskX (Finset.mem_range.mp hmX)
    have hXcard : (toX maskX).card = popCount k maskX := by
      rw [htoX_eq maskX hmX]; exact hXinfo.1
    have hYcard : (toY maskY).card = popCount eH.length maskY := by
      rw [show toY maskY = (toIdx maskY).image edgeAt from rfl,
        Finset.card_image_of_injective _ hedgeAt_inj, htoIdx_eq maskY hmY, popCount_eq_card_filter]
      refine Finset.card_bij (fun idx _ => idx.1) (fun idx hi => ?_)
        (fun _ _ _ _ h => Fin.ext h) (fun i hi => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idx.2, hi⟩
      · simp only [Finset.mem_filter, Finset.mem_range] at hi
        exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2⟩, rfl⟩
    let Xlist := (List.range k).filter fun i => maskX.testBit i
    let Ylist := (List.range eH.length).flatMap fun idx =>
      if maskY.testBit idx then [eH.getD idx (0, 0)] else []
    have hYmem (a b : Fin k) :
        s(a, b) ∈ (toY maskY : Set (Sym2 (Fin k))) ↔
          EncColoredGraph.memEdgeList Ylist a.1 b.1 = true := by
      simp only [Finset.mem_coe, toY, Finset.mem_image, htoIdx_eq maskY hmY, Finset.mem_filter,
        Finset.mem_univ, true_and, EncColoredGraph.memEdgeList_eq_true_iff]
      have hYlist_mem (u v : ℕ) : (u, v) ∈ Ylist ↔
          ∃ (idx : Fin eH.length), maskY.testBit idx.1 = true ∧ eH[idx.1]'idx.2 = (u, v) := by
        simp only [Ylist, List.mem_flatMap, List.mem_range]
        constructor
        · rintro ⟨idx, hidx, hm⟩
          split_ifs at hm with hb
          · simp only [List.mem_singleton] at hm
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] at hm
            exact ⟨⟨idx, hidx⟩, hb, hm.symm⟩
          · simp at hm
        · rintro ⟨idx, hb, hp⟩
          refine ⟨idx.1, idx.2, ?_⟩
          simp only [hb, ↓reduceIte, List.mem_singleton, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem idx.2, Option.getD_some, hp]
      constructor
      · rintro ⟨idx, hb, hEq⟩
        have hm := (mem_canonicalEdges_iff H).mp (List.getElem_mem idx.2)
        have hlt : (eH[idx.1]'idx.2).1 < (eH[idx.1]'idx.2).2 := hm.choose_spec.choose_spec.1
        dsimp only [edgeAt] at hEq
        rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h1' : (eH[idx.1]'idx.2).1 = a.1 := congrArg Fin.val h1
          have h2' : (eH[idx.1]'idx.2).2 = b.1 := congrArg Fin.val h2
          exact ⟨by omega, Or.inl ((hYlist_mem a.1 b.1).mpr ⟨idx, hb, Prod.ext h1' h2'⟩)⟩
        · have h1' : (eH[idx.1]'idx.2).1 = b.1 := congrArg Fin.val h1
          have h2' : (eH[idx.1]'idx.2).2 = a.1 := congrArg Fin.val h2
          exact ⟨by omega, Or.inr ((hYlist_mem b.1 a.1).mpr ⟨idx, hb, Prod.ext h1' h2'⟩)⟩
      · rintro ⟨_, h | h⟩
        · obtain ⟨idx, hb, hp⟩ := (hYlist_mem a.1 b.1).mp h
          refine ⟨idx, hb, ?_⟩
          dsimp only [edgeAt]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
            (Fin.ext (congrArg Prod.snd hp))
        · obtain ⟨idx, hb, hp⟩ := (hYlist_mem b.1 a.1).mp h
          refine ⟨idx, hb, ?_⟩
          dsimp only [edgeAt]
          rw [Sym2.eq_swap (a := a) (b := b)]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
            (Fin.ext (congrArg Prod.snd hp))
    have hiso := EncColoredGraph.deleteColorsAndColorEdges_iso G' hcol_lt Xlist Ylist
      (toX maskX : Set (Fin k)) (toY maskY : Set (Sym2 (Fin k)))
      (fun c => by rw [Finset.mem_coe, htoX_eq maskX hmX]; exact hXinfo.2 c) hYmem
    have hval_eq : (Φ.slice k).indSubCount (G'.deleteColorsAndColorEdges Xlist Ylist).induced =
        (Φ.slice k).indSubCount
          ((G'.toColoredGraphFin k).deleteColors (toX maskX : Set (Fin k))
            (toY maskY : Set (Sym2 (Fin k)))).graph :=
      (Φ.slice k).indSubCount_congr hiso
    rw [hval_eq, hXcard, hYcard]
    set s := popCount k maskX + popCount eH.length maskY
    have hneg_pow : (-1 : R) ^ s = if s % 2 = 1 then -1 else 1 := by
      rcases Nat.even_or_odd' s with ⟨q, hq | hq⟩
      · have hmod : s % 2 = 0 := by omega
        rw [hmod, ite_eq_right Nat.zero_ne_one, hq, pow_mul, neg_one_sq, one_pow]
      · have hmod : s % 2 = 1 := by omega
        rw [hmod, ite_eq_left rfl, hq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    rw [hneg_pow]
    by_cases hodd : s % 2 = 1
    · simp [hodd]
    · simp [hodd]

/-! #### Computability of Inclusion-Exclusion Queries, Signs, and Alternating Enumerator Tables -/

/-- `pairList` is primitive recursive. -/
theorem primrec_pairList : Primrec pairList := by
  have hinner : Primrec₂ fun (i : ℕ) (j : ℕ) => if i < j then [(i, j)] else [] :=
    Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst Primrec.snd) (Primrec.const []))
      (Primrec.const [])
  have hrow : Primrec₂ fun (k : ℕ) (i : ℕ) =>
      (List.range k).flatMap fun j => if i < j then [(i, j)] else [] :=
    Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
      (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_flatMap Primrec.list_range hrow

/-- `edgesOfMask` is primitive recursive. -/
theorem primrec_edgesOfMask : Primrec₂ edgesOfMask := by
  have hps : Primrec fun p : ℕ × ℕ => pairList p.1 := primrec_pairList.comp Primrec.fst
  have hbody : Primrec₂ fun (p : ℕ × ℕ) (idx : ℕ) =>
      if p.2.testBit idx then [((pairList p.1)[idx]?).getD (0, 0)] else [] :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const true))
      (Primrec.list_cons.comp
        ((primrec_getD (primrec_pairList.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
          (0, 0)).of_eq fun _ => List.getD_eq_getElem?_getD)
        (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.list_length.comp hps))
    hbody).of_eq fun _ => rfl

/-- `popCount` is primitive recursive. -/
theorem primrec_popCount : Primrec₂ popCount := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ) (q : ℕ × ℕ) =>
      if p.2.testBit q.2 then q.1 + 1 else q.1 :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_testBit.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const 0) hstep).of_eq
    fun _ => rfl

/-- `altEnumFromTable` is primitive recursive. -/
theorem primrec_altEnumFromTable :
    Primrec fun p : List SRat × (ℕ × ℕ) => altEnumFromTable p.1 p.2.1 p.2.2 := by
  have hmLen : Primrec fun p : List SRat × (ℕ × ℕ) => (pairList p.2.1).length :=
    Primrec.list_length.comp (primrec_pairList.comp (Primrec.fst.comp Primrec.snd))
  have heH : Primrec fun p : List SRat × (ℕ × ℕ) => popCount (pairList p.2.1).length p.2.2 :=
    primrec_popCount.comp hmLen (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (p : List SRat × (ℕ × ℕ)) (q : SRat × ℕ) =>
      if q.2 &&& p.2.2 == q.2 then
        let v := (p.1[q.2]?).getD ((false, 0), 1)
        let eS := popCount (pairList p.2.1).length q.2
        let term := if (popCount (pairList p.2.1).length p.2.2 + eS) % 2 == 1 then sRatNeg v else v
        sRatAdd q.1 term
      else q.1 := by
    have hcond : PrimrecPred fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (pq.2.2 &&& pq.1.2.2 == pq.2.2) = true :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_land.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const true)
    have hv : Primrec fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (pq.1.1[pq.2.2]?).getD ((false, 0), 1) :=
      (primrec_getD (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
        ((false, 0), 1)).of_eq fun _ => List.getD_eq_getElem?_getD
    have heS : Primrec fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        popCount (pairList pq.1.2.1).length pq.2.2 :=
      primrec_popCount.comp (hmLen.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hpar : PrimrecPred fun pq : (List SRat × (ℕ × ℕ)) × (SRat × ℕ) =>
        (((popCount (pairList pq.1.2.1).length pq.1.2.2 +
            popCount (pairList pq.1.2.1).length pq.2.2) % 2 == 1) = true) :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_mod.comp
            (Primrec.nat_add.comp (heH.comp Primrec.fst) heS) (Primrec.const 2))
          (Primrec.const 1))
        (Primrec.const true)
    have hterm := Primrec.ite hpar (primrec_sRatNeg.comp hv) hv
    exact Primrec.ite hcond (primrec_sRatAdd.comp (Primrec.fst.comp Primrec.snd) hterm)
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hmLen))
    (Primrec.const ((false, 0), 1)) hstep).of_eq fun _ => rfl

/-- Executable modular evaluation table over all `2 ^ (pairList k).length` graphs on `Fin k`. -/
@[expose] noncomputable def evalTableZMod (p : ℕ) (Φ : GraphInvariant (ZMod p))
    (k : ℕ) : List ℕ :=
  (List.range (2 ^ (pairList k).length)).map fun mask =>
    (Φ.eval (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k mask)).induced).val

/-- Executable alternating enumerator modulo `p` computed from `table = evalTableZMod p Φ k`. -/
@[expose] def altEnumZModFromTable (p : ℕ) (table : List ℕ) (k maskH : ℕ) : ℕ :=
  let mLen := (pairList k).length
  let eH := popCount mLen maskH
  (List.range (2 ^ mLen)).foldl (fun acc subMask =>
    if subMask &&& maskH == subMask then
      let v := (table.getD subMask 0) % p
      let eS := popCount mLen subMask
      let term := if (eH + eS) % 2 == 1 then (p - v) % p else v
      (acc + term) % p
    else acc) 0

/-- Adjacency in `graphOfMask k m` matches `EncColoredGraph.memEdgeList (edgesOfMask k m)`. -/
theorem graphOfMask_adj_iff_memEdgeList (k m : ℕ) (u v : Fin k) :
    (graphOfMask k m).Adj u v ↔ EncColoredGraph.memEdgeList (edgesOfMask k m) u.1 v.1 = true := by
  rw [EncColoredGraph.memEdgeList_eq_true_iff]
  have hmem_edges (a b : ℕ) : (a, b) ∈ edgesOfMask k m ↔
      ∃ idx : ℕ, ∃ hidx : idx < (pairList k).length,
        m.testBit idx = true ∧ (pairList k)[idx] = (a, b) := mem_edgesOfMask_iff
  by_cases huv : u = v
  · subst huv; simp
  · have hne : u.1 ≠ v.1 := Fin.val_ne_of_ne huv
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (u.1, v.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hlt, v.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      rw [graphOfMask_adj_iff_testBit hidx u v hp]
      constructor
      · intro hb; exact ⟨hne, Or.inl ((hmem_edges u.1 v.1).mpr ⟨idx, hidx, hb, hp⟩)⟩
      · rintro ⟨_, h1 | h2⟩
        · obtain ⟨j, hj, hb, hjp⟩ := (hmem_edges u.1 v.1).mp h1
          have hjeq : j = idx :=
            (List.Nodup.getElem_inj_iff (pairList_nodup k)).mp (hjp.trans hp.symm)
          exact hjeq ▸ hb
        · obtain ⟨j, hj, _, hjp⟩ := (hmem_edges v.1 u.1).mp h2
          have hlt2 := (mem_pairList_iff.mp (hjp ▸ List.getElem_mem hj)).1
          dsimp only at hlt2; omega
    · have hmem : (v.1, u.1) ∈ pairList k := mem_pairList_iff.mpr ⟨hgt, u.2⟩
      obtain ⟨idx, hidx, hp⟩ := List.getElem_of_mem hmem
      rw [SimpleGraph.adj_comm, graphOfMask_adj_iff_testBit hidx v u hp]
      constructor
      · intro hb; exact ⟨hne, Or.inr ((hmem_edges v.1 u.1).mpr ⟨idx, hidx, hb, hp⟩)⟩
      · rintro ⟨_, h1 | h2⟩
        · obtain ⟨j, hj, _, hjp⟩ := (hmem_edges u.1 v.1).mp h1
          have hlt2 := (mem_pairList_iff.mp (hjp ▸ List.getElem_mem hj)).1
          dsimp only at hlt2; omega
        · obtain ⟨j, hj, hb, hjp⟩ := (hmem_edges v.1 u.1).mp h2
          have hjeq : j = idx :=
            (List.Nodup.getElem_inj_iff (pairList_nodup k)).mp (hjp.trans hp.symm)
          exact hjeq ▸ hb

/-- Correctness of `altEnumZModFromTable` against `GraphInvariant.altEnum`. -/
theorem altEnumZModFromTable_correct (p : ℕ) [NeZero p] (Φ : GraphInvariant (ZMod p))
    (k maskH : ℕ) :
    ((altEnumZModFromTable p (evalTableZMod p Φ k) k maskH : ℕ) : ZMod p) =
      Φ.altEnum (graphOfMask k maskH) := by
  classical
  let mLen := (pairList k).length
  let eH := popCount mLen maskH
  let step (acc : ℕ) (subMask : ℕ) : ℕ :=
    if subMask &&& maskH == subMask then
      let v := ((evalTableZMod p Φ k).getD subMask 0) % p
      let eS := popCount mLen subMask
      let term := if (eH + eS) % 2 == 1 then (p - v) % p else v
      (acc + term) % p
    else acc
  have hgraph_iso (m : ℕ) :
      (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k m)).induced ≃g graphOfMask k m :=
    { toFun := fun v => ⟨v.1, List.mem_range.mp v.2⟩
      invFun := fun u => ⟨u.1, List.mem_range.mpr u.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Fin.ext rfl
      map_rel_iff' := by
        rintro ⟨u, hu⟩ ⟨v, hv⟩
        dsimp only
        rw [graphOfMask_adj_iff_memEdgeList, EncColoredGraph.memEdgeList_eq_true_iff]
        change (u ≠ v ∧ ((u, v) ∈ edgesOfMask k m ∨ (v, u) ∈ edgesOfMask k m)) ↔
          (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k m)).toSimpleGraph.Adj u v
        rw [Cslib.Complexity.Graph.toSimpleGraph_adj] }
  have hfold : ∀ N ≤ 2 ^ mLen,
      (((List.range N).foldl step 0 : ℕ) : ZMod p) =
        ∑ subMask ∈ (Finset.range N).filter (fun s => (s &&& maskH) = s),
          (-1 : ZMod p) ^ (eH + popCount mLen subMask) * Φ.eval (graphOfMask k subMask) := by
    intro N hN
    induction N with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.range_add_one, Finset.filter_insert]
      dsimp only [step]
      have hnot : N ∉ (Finset.range N).filter (fun s => (s &&& maskH) = s) := by simp
      by_cases hsub : (N &&& maskH) = N
      · simp only [hsub, beq_self_eq_true, ↓reduceIte, Finset.sum_insert hnot]
        have hNlt : N < (evalTableZMod p Φ k).length := by
          simp only [evalTableZMod, List.length_map, List.length_range]; exact hN
        have hget : (evalTableZMod p Φ k).getD N 0 =
            (Φ.eval (Cslib.Complexity.Graph.mk (List.range k) (edgesOfMask k N)).induced).val := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hNlt, Option.getD_some]
          simp only [evalTableZMod, List.getElem_map]
          have hrg : (List.range (2 ^ (pairList k).length))[N]'(by
              simp only [List.length_range]; exact hN) = N := List.getElem_range _
          rw [hrg]
        have hval_cast : (((evalTableZMod p Φ k).getD N 0 % p : ℕ) : ZMod p) =
            Φ.eval (graphOfMask k N) := by
          rw [hget, Nat.mod_eq_of_lt (ZMod.val_lt _), ZMod.natCast_zmod_val]
          exact Φ.eval_congr (hgraph_iso N)
        have hcast_add : ∀ a b : ℕ, (((a + b) % p : ℕ) : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
          intro a b; rw [ZMod.natCast_mod, Nat.cast_add]
        rw [hcast_add, ih (by omega), add_comm]
        congr 1
        set s := eH + popCount mLen N
        have hneg_pow : (-1 : ZMod p) ^ s = if s % 2 = 1 then -1 else 1 := by
          rcases Nat.even_or_odd' s with ⟨q, hq | hq⟩
          · have hm : s % 2 = 0 := by omega
            simp only [hm, Nat.zero_ne_one, ↓reduceIte]
            rw [hq, pow_mul, neg_one_sq, one_pow]
          · have hm : s % 2 = 1 := by omega
            simp only [hm, ↓reduceIte]
            rw [hq, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
        rw [hneg_pow]
        by_cases hodd : s % 2 = 1
        · simp only [hodd, beq_self_eq_true, ↓reduceIte, neg_one_mul]
          have hltp : (evalTableZMod p Φ k).getD N 0 % p ≤ p := (Nat.mod_lt _ (NeZero.pos p)).le
          rw [ZMod.natCast_mod, Nat.cast_sub hltp, ZMod.natCast_self, zero_sub, hval_cast]
        · have hbeqf : (s % 2 == 1) = false := beq_false_of_ne hodd
          simp only [hodd, hbeqf, Bool.false_eq_true, ↓reduceIte, one_mul, hval_cast]
      · have hbeqf : (N &&& maskH == N) = false := beq_false_of_ne hsub
        simp only [hsub, hbeqf, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega)
  rw [show altEnumZModFromTable p (evalTableZMod p Φ k) k maskH =
      (List.range (2 ^ mLen)).foldl step 0 from rfl, hfold (2 ^ mLen) le_rfl]
  rw [GraphInvariant.altEnum_eq_sum_sub]
  -- Match `subMask ∈ (Finset.range (2^mLen)).filter (fun s => (s &&& maskH) = s)` with
  -- `E ∈ (graphOfMask k maskH).edgeFinset.powerset` via `graphOfMaskEquiv k`.
  have hpop (m : ℕ) : popCount mLen m = (graphOfMask k m).edgeFinset.card := by
    rw [popCount_eq_card_filter]
    refine Finset.card_bij (fun idx hidx =>
        let hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
        let h := mem_pairList_iff.mp (List.getElem_mem hlt)
        s(⟨((pairList k)[idx]'hlt).1, Nat.lt_trans h.1 h.2⟩,
          ⟨((pairList k)[idx]'hlt).2, h.2⟩)) ?_ ?_ ?_
    · intro idx hidx
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
      exact SimpleGraph.mem_edgeFinset.mpr
        ((graphOfMask_adj_iff_testBit hlt _ _ rfl).mpr (Finset.mem_filter.mp hidx).2)
    · intro a ha b hb hEq
      have halt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hblt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hma := mem_pairList_iff.mp (List.getElem_mem halt)
      have hmb := mem_pairList_iff.mp (List.getElem_mem hblt)
      rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (List.Nodup.getElem_inj_iff (pairList_nodup k)).mp
          (Prod.ext (congrArg Fin.val h1) (congrArg Fin.val h2))
      · have h1' := congrArg Fin.val h1; have h2' := congrArg Fin.val h2
        dsimp only at h1' h2'; omega
    · intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv' : (graphOfMask k m).Adj u v := SimpleGraph.mem_edgeFinset.mp he
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv'.ne) with hlt | hgt
        · obtain ⟨idx, hidx, hp⟩ :=
            List.getElem_of_mem ((mem_pairList_iff (e := (u.1, v.1))).mpr ⟨hlt, v.2⟩)
          refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx,
            (graphOfMask_adj_iff_testBit hidx u v hp).mp huv'⟩, ?_⟩
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
            (Fin.ext (congrArg Prod.snd hp))
        · obtain ⟨idx, hidx, hp⟩ :=
            List.getElem_of_mem ((mem_pairList_iff (e := (v.1, u.1))).mpr ⟨hgt, u.2⟩)
          refine ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hidx,
            (graphOfMask_adj_iff_testBit hidx v u hp).mp huv'.symm⟩, ?_⟩
          rw [Sym2.eq_swap (a := u) (b := v)]
          exact congrArg₂ (fun x y => s(x, y)) (Fin.ext (congrArg Prod.fst hp))
            (Fin.ext (congrArg Prod.snd hp))
  have hle_iff (m₁ : ℕ) (hm₁ : m₁ < 2 ^ mLen) :
      graphOfMask k m₁ ≤ graphOfMask k maskH ↔ (m₁ &&& maskH) = m₁ := by
    have hbit : (m₁ &&& maskH) = m₁ ↔ ∀ idx < mLen, m₁.testBit idx = true →
        maskH.testBit idx = true := by
      constructor
      · intro h idx _ h1
        have := congrArg (fun n => n.testBit idx) h
        rwa [Nat.testBit_and, h1, Bool.true_and] at this
      · intro h
        apply Nat.eq_of_testBit_eq; intro idx; rw [Nat.testBit_and]
        by_cases hlt : idx < mLen
        · cases h1 : m₁.testBit idx <;> simp [h1, h idx hlt]
        · have h1 : m₁.testBit idx = false :=
            Nat.testBit_eq_false_of_lt (hm₁.trans_le (Nat.pow_le_pow_right (by decide)
              (Nat.le_of_not_lt hlt)))
          simp [h1]
    rw [hbit]
    constructor
    · intro hle idx hidx h1
      have hmem := mem_pairList_iff.mp (List.getElem_mem hidx)
      let u : Fin k := ⟨(pairList k)[idx].1, Nat.lt_trans hmem.1 hmem.2⟩
      let v : Fin k := ⟨(pairList k)[idx].2, hmem.2⟩
      exact (graphOfMask_adj_iff_testBit hidx u v rfl).mp
        (hle ((graphOfMask_adj_iff_testBit hidx u v rfl).mpr h1))
    · intro h u v huv
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt | hgt
      · obtain ⟨idx, hidx, hp⟩ :=
          List.getElem_of_mem ((mem_pairList_iff (e := (u.1, v.1))).mpr ⟨hlt, v.2⟩)
        exact (graphOfMask_adj_iff_testBit hidx u v hp).mpr
          (h idx hidx ((graphOfMask_adj_iff_testBit hidx u v hp).mp huv))
      · obtain ⟨idx, hidx, hp⟩ :=
          List.getElem_of_mem ((mem_pairList_iff (e := (v.1, u.1))).mpr ⟨hgt, u.2⟩)
        exact ((graphOfMask_adj_iff_testBit hidx v u hp).mpr
          (h idx hidx ((graphOfMask_adj_iff_testBit hidx v u hp).mp huv.symm))).symm
  refine Finset.sum_nbij' (fun m => (graphOfMask k m).edgeFinset)
    (fun E => ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) E)).1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmr, hand⟩
    exact Finset.mem_powerset.mpr (SimpleGraph.edgeFinset_mono
      ((hle_iff m (Finset.mem_range.mp hmr)).mpr hand))
  · intro E hE
    have hlt := ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) E)).2
    have hgm : graphOfMask k ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) E)).1 =
        edgeSubgraph (Fin k) E := by
      rw [← graphOfMaskEquiv_apply, Equiv.apply_symm_apply]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (hle_iff _ hlt).mp ?_⟩
    rw [hgm]
    intro u v huv
    exact SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp hE (edgeSubgraph_adj.mp huv).2)
  · intro m hm
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have heq : edgeSubgraph (Fin k) (graphOfMask k m).edgeFinset = graphOfMaskEquiv k ⟨m, hlt⟩ := by
      rw [graphOfMaskEquiv_apply, edgeSubgraph_edgeFinset]
    rw [heq, Equiv.symm_apply_apply]
  · intro E hE
    have hgm : graphOfMask k ((graphOfMaskEquiv k).symm (edgeSubgraph (Fin k) E)).1 =
        edgeSubgraph (Fin k) E := by
      rw [← graphOfMaskEquiv_apply, Equiv.apply_symm_apply]
    ext e
    rw [SimpleGraph.mem_edgeFinset, hgm, ← SimpleGraph.mem_edgeFinset]
    rw [edgeFinset_edgeSubgraph_of_subset (Finset.mem_powerset.mp hE)]
  · intro m hm
    have hle : graphOfMask k m ≤ graphOfMask k maskH :=
      (hle_iff m (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)).mpr (Finset.mem_filter.mp hm).2
    have hcard_le : (graphOfMask k m).edgeFinset.card ≤ (graphOfMask k maskH).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
    rw [edgeSubgraph_edgeFinset, hpop m]
    dsimp only [eH]
    rw [hpop maskH]
    congr 1
    have hpar : (graphOfMask k maskH).edgeFinset.card + (graphOfMask k m).edgeFinset.card =
        ((graphOfMask k maskH).edgeFinset.card - (graphOfMask k m).edgeFinset.card) +
          2 * (graphOfMask k m).edgeFinset.card := by omega
    rw [hpar, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Computability of the rational evaluation table `evalTable Φ`. -/
theorem computable_evalTable_rat {Φ : GraphInvariant ℚ}
    (hΦ : ComputableGraphInvariantRat Φ) : Computable (evalTable Φ) := by
  have hrat := computable_eval_ratParts hΦ
  have hneg : Primrec fun z : ℤ => decide (z < 0) := by
    have hpar : Primrec fun n : ℕ => decide (n % 2 = 1) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)).decide
    exact (hpar.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n =>
        change decide ((2 * n) % 2 = 1) = _
        have h0 : (2 * n) % 2 = 0 := by omega
        simp [h0]
      | negSucc n =>
        change decide ((2 * n + 1) % 2 = 1) = _
        have h1 : (2 * n + 1) % 2 = 1 := by omega
        have h2 : Int.negSucc n < 0 := Int.negSucc_lt_zero n
        simp [h1, h2]
  have habs : Primrec fun z : ℤ => z.natAbs := by
    have hdiv : Primrec fun n : ℕ => (n + 1) / 2 :=
      Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)
    exact (hdiv.comp Primrec.encode).of_eq fun z => by
      cases z with
      | ofNat n => change (2 * n + 1) / 2 = n; omega
      | negSucc n => change (2 * n + 1 + 1) / 2 = n + 1; omega
  have htoSRat : Primrec fun p : ℤ × ℕ => ((decide (p.1 < 0), p.1.natAbs), p.2) :=
    Primrec.pair (Primrec.pair (hneg.comp Primrec.fst) (habs.comp Primrec.fst)) Primrec.snd
  have heval : Computable (evalRatPartsOf Φ) := (htoSRat.to_comp.comp hrat).of_eq fun _ => rfl
  exact (Computable.list_map
    (Primrec.list_range.comp
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.list_length.comp primrec_pairList))).to_comp
    (heval.comp (Primrec.pair (Primrec.list_range.comp Primrec.fst)
      primrec_edgesOfMask).to_comp).to₂).of_eq fun _ => rfl

/-- Computability of the modular evaluation table `evalTableZMod p Φ`. -/
theorem computable_evalTable_zmod (p : ℕ) [NeZero p] {Φ : GraphInvariant (ZMod p)}
    (hΦ : ComputableGraphInvariantZMod p Φ) : Computable (evalTableZMod p Φ) :=
  (Computable.list_map
    (Primrec.list_range.comp
      (Primrec.nat_pow.comp (Primrec.const 2) (Primrec.list_length.comp primrec_pairList))).to_comp
    ((computable_eval_zmodVal hΦ).comp
      (Primrec.pair (Primrec.list_range.comp Primrec.fst)
        primrec_edgesOfMask).to_comp).to₂).of_eq fun _ => rfl

/-- `altEnumZModFromTable p` is primitive recursive. -/
theorem primrec_altEnumZModFromTable (p : ℕ) :
    Primrec fun q : List ℕ × (ℕ × ℕ) => altEnumZModFromTable p q.1 q.2.1 q.2.2 := by
  have hmLen : Primrec fun q : List ℕ × (ℕ × ℕ) => (pairList q.2.1).length :=
    Primrec.list_length.comp (primrec_pairList.comp (Primrec.fst.comp Primrec.snd))
  have heH : Primrec fun q : List ℕ × (ℕ × ℕ) => popCount (pairList q.2.1).length q.2.2 :=
    primrec_popCount.comp hmLen (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec₂ fun (q : List ℕ × (ℕ × ℕ)) (a : ℕ × ℕ) =>
      if a.2 &&& q.2.2 == a.2 then
        let v := (q.1.getD a.2 0) % p
        let eS := popCount (pairList q.2.1).length a.2
        let term := if (popCount (pairList q.2.1).length q.2.2 +
          eS) % 2 == 1 then (p - v) % p else v
        (a.1 + term) % p
      else a.1 := by
    have hcond : PrimrecPred fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (r.2.2 &&& r.1.2.2 == r.2.2) = true :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_land.comp (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd))
        (Primrec.const true)
    have hv : Primrec fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) => (r.1.1.getD r.2.2 0) % p :=
      Primrec.nat_mod.comp
        (primrec_getD (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd) 0)
        (Primrec.const p)
    have heS : Primrec fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        popCount (pairList r.1.2.1).length r.2.2 :=
      primrec_popCount.comp (hmLen.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
    have hpar : PrimrecPred fun r : (List ℕ × (ℕ × ℕ)) × (ℕ × ℕ) =>
        (((popCount (pairList r.1.2.1).length r.1.2.2 +
            popCount (pairList r.1.2.1).length r.2.2) % 2 == 1) = true) :=
      Primrec.eq.comp
        (Primrec.beq.comp
          (Primrec.nat_mod.comp
            (Primrec.nat_add.comp (heH.comp Primrec.fst) heS) (Primrec.const 2))
          (Primrec.const 1))
        (Primrec.const true)
    have hterm := Primrec.ite hpar
      (Primrec.nat_mod.comp (Primrec.nat_sub.comp (Primrec.const p) hv) (Primrec.const p)) hv
    exact Primrec.ite hcond
      (Primrec.nat_mod.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) hterm)
        (Primrec.const p))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.nat_pow.comp (Primrec.const 2) hmLen))
    (Primrec.const 0) hstep).of_eq fun _ => rfl

/-- Given `H : EncSimpleGraph`, compute its bitmask over `pairList H.1`. -/
@[expose] def maskOfEncSimpleGraph (H : EncSimpleGraph) : ℕ :=
  ((pairList H.1).zipIdx).foldl
    (fun acc p => if EncColoredGraph.memEdgeList H.2 p.1.1 p.1.2 then acc + 2 ^ p.2 else acc) 0

theorem maskOfEncSimpleGraph_eq_foldl (H : EncSimpleGraph) :
    maskOfEncSimpleGraph H = ((pairList H.1).zipIdx).foldl
      (fun acc p => if EncColoredGraph.memEdgeList H.2 p.1.1 p.1.2 then acc +
        2 ^ p.2 else acc) 0 := by
  rfl

/-- `graphOfMask H.1 (maskOfEncSimpleGraph H)` recovers `H.toSimpleGraph`. -/
theorem graphOfMask_maskOfEncSimpleGraph (H : EncSimpleGraph) :
    graphOfMask H.1 (maskOfEncSimpleGraph H) = H.toSimpleGraph := by
  -- Express `maskOfEncSimpleGraph H` as `∑ idx ∈ S, 2 ^ idx.1`.
  have hfold_sum : ∀ (l : List (ℕ × ℕ)) (off init : ℕ),
      (l.zipIdx off).foldl
          (fun acc p => if EncColoredGraph.memEdgeList H.2 p.1.1 p.1.2 then acc + 2 ^ p.2 else acc)
          init =
        init + ∑ i ∈ (Finset.range l.length).filter fun i =>
            EncColoredGraph.memEdgeList H.2 (l.getD i (0, 0)).1 (l.getD i (0, 0)).2 = true,
          2 ^ (off + i) := by
    intro l
    induction l with
    | nil => intro off init; simp
    | cons a l ih =>
      intro off init
      rw [List.zipIdx_cons, List.foldl_cons, ih (off + 1)]
      have hshift :
          ∑ i ∈ (Finset.range (l.length + 1)).filter (fun i =>
              EncColoredGraph.memEdgeList H.2 ((a :: l).getD i (0, 0)).1
                ((a :: l).getD i (0, 0)).2 = true), 2 ^ (off + i) =
            (if EncColoredGraph.memEdgeList H.2 a.1 a.2 = true then 2 ^ off else 0) +
            ∑ i ∈ (Finset.range l.length).filter (fun i =>
              EncColoredGraph.memEdgeList H.2 (l.getD i (0, 0)).1
                (l.getD i (0, 0)).2 = true), 2 ^ (off + 1 + i) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
        simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, add_comm (off + 1)]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have : off + (i + 1) = i + (off + 1) := by omega
        rw [this]
      rw [List.length_cons, hshift]
      dsimp only
      split_ifs <;> omega
  have hmask_eq : maskOfEncSimpleGraph H =
      ∑ idx ∈ (Finset.univ : Finset (Fin (pairList H.1).length)).filter (fun idx =>
          EncColoredGraph.memEdgeList H.2 ((pairList H.1)[idx.1]'idx.2).1
            ((pairList H.1)[idx.1]'idx.2).2 = true), 2 ^ idx.1 := by
    unfold maskOfEncSimpleGraph
    rw [hfold_sum (pairList H.1) 0 0, zero_add]
    by_cases hlen0 : (pairList H.1).length = 0
    · simp [hlen0]
    · have hpos : 0 < (pairList H.1).length := Nat.pos_of_ne_zero hlen0
      refine Finset.sum_nbij'
        (fun i => if hi : i < (pairList H.1).length then ⟨i, hi⟩ else ⟨0, hpos⟩)
        (fun idx => idx.1) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hr, hm⟩
        have hlt := Finset.mem_range.mp hr
        simp only [hlt, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hm
      · intro idx hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr idx.2, ?_⟩
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.2, Option.getD_some]
      · intro i hi
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        simp [hlt]
      · intro idx _; simp [idx.2]
      · intro i hi
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        simp [hlt]
  -- Check `testBit` of `maskOfEncSimpleGraph H` at every `idx < (pairList H.1).length`.
  have htest (idx : ℕ) (hidx : idx < (pairList H.1).length) :
      (maskOfEncSimpleGraph H).testBit idx =
        EncColoredGraph.memEdgeList H.2
          ((pairList H.1)[idx]'hidx).1 ((pairList H.1)[idx]'hidx).2 := by
    rw [hmask_eq]
    -- Use `testBit` of a sum of distinct powers of 2
    let S : Finset (Fin (pairList H.1).length) :=
      Finset.univ.filter fun j =>
        EncColoredGraph.memEdgeList H.2 ((pairList H.1)[j.1]'j.2).1 ((pairList H.1)[j.1]'j.2).2 =
          true
    have htb : ∀ (T : Finset (Fin (pairList H.1).length)) (j : ℕ),
        (∑ i ∈ T, 2 ^ i.1).testBit j = if h : j < (pairList H.1).length then decide (⟨j, h⟩ ∈ T)
          else false := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro j; simp
      | insert a T ha ih =>
        intro j
        rw [Finset.sum_insert ha]
        have hb : (∑ i ∈ T, 2 ^ i.1).testBit a.1 = false := by rw [ih a.1]; simp [a.2, ha]
        have hq0 : ((∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1) % 2 = 0 := by
          rw [Nat.testBit_eq_decide_div_mod_eq] at hb
          have : ((∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1) % 2 ≠ 1 := fun h1 => by simp [h1] at hb
          omega
        have hstep : (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1).testBit j =
            ((a.1 == j) || (∑ i ∈ T, 2 ^ i.1).testBit j) := by
          rcases lt_trichotomy j a.1 with hlt | rfl | hgt
          · have hbeq : (a.1 == j) = false := beq_false_of_ne (by omega)
            rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ a.1 = 2 ^ j * 2 ^ (a.1 - j) := by
              rw [← pow_add, Nat.add_sub_cancel' hlt.le]
            have hdiv : (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ j =
                2 ^ (a.1 - j) + (∑ i ∈ T, 2 ^ i.1) / 2 ^ j := by
              rw [hpow, Nat.mul_add_div (Nat.two_pow_pos j)]
            have heven : 2 ∣ 2 ^ (a.1 - j) := by
              obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
              have : a.1 - j = d + 1 := by omega
              rw [this, pow_succ]; exact dvd_mul_left 2 _
            obtain ⟨r, hr⟩ := heven; rw [hdiv, hr, Nat.mul_add_mod]
          · simp only [beq_self_eq_true, Bool.true_or, Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 =
                1 + (∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 := by
              rw [show (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 =
                (2 ^ a.1 * 1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 by simp,
                Nat.mul_add_div (Nat.two_pow_pos a.1)]
            rw [hdiv]; simp [Nat.add_mod, hq0]
          · have hbeq : (a.1 == j) = false := beq_false_of_ne (by omega)
            rw [hbeq, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ (a.1 + 1) =
                (∑ i ∈ T, 2 ^ i.1) / 2 ^ (a.1 + 1) := by
              have hdiv0 : (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 =
                  1 + (∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 := by
                rw [show (2 ^ a.1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 =
                  (2 ^ a.1 * 1 + ∑ i ∈ T, 2 ^ i.1) / 2 ^ a.1 by simp,
                  Nat.mul_add_div (Nat.two_pow_pos a.1)]
              rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv0]; omega
            have hpow : 2 ^ j = 2 ^ (a.1 + 1) * 2 ^ (j - (a.1 + 1)) := by
              rw [← pow_add, Nat.add_sub_cancel' hgt]
            rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv1]
        rw [hstep, ih j]
        split_ifs with hlt
        · by_cases hEq : a.1 = j
          · have : a = ⟨j, hlt⟩ := Fin.ext hEq; subst this; simp
          · have hne : (⟨j, hlt⟩ : Fin (pairList H.1).length) ≠ a :=
              fun h => hEq (congrArg Fin.val h).symm
            simp [hEq, hne]
        · have hne : a.1 ≠ j := fun h => hlt (h ▸ a.2); simp [hne]
    rw [htb S idx]
    simp [hidx, S]
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hlt | hgt
    · obtain ⟨idx, hidx, hp⟩ :=
        List.getElem_of_mem ((mem_pairList_iff (e := (u.1, v.1))).mpr ⟨hlt, v.2⟩)
      rw [graphOfMask_adj_iff_testBit hidx u v hp, htest idx hidx, hp,
        EncSimpleGraph.toSimpleGraph_adj]
    · obtain ⟨idx, hidx, hp⟩ :=
        List.getElem_of_mem ((mem_pairList_iff (e := (v.1, u.1))).mpr ⟨hgt, u.2⟩)
      rw [SimpleGraph.adj_comm, graphOfMask_adj_iff_testBit hidx v u hp, htest idx hidx, hp,
        SimpleGraph.adj_comm, EncSimpleGraph.toSimpleGraph_adj]


/-- Every encoded simple graph `H` has `maskOfEncSimpleGraph H < 2 ^ (pairList H.1).length`. -/
theorem maskOfEncSimpleGraph_lt (H : EncSimpleGraph) :
    maskOfEncSimpleGraph H < 2 ^ (pairList H.1).length := by
  have hfold_le : ∀ (l : List (ℕ × ℕ)) (off init : ℕ),
      (l.zipIdx off).foldl
          (fun acc p => if EncColoredGraph.memEdgeList H.2 p.1.1 p.1.2 then acc + 2 ^ p.2 else acc)
          init =
        init + ∑ i ∈ (Finset.range l.length).filter (fun i =>
            EncColoredGraph.memEdgeList H.2 (l.getD i (0, 0)).1 (l.getD i (0, 0)).2 = true),
          2 ^ (off + i) := by
    intro l
    induction l with
    | nil => intro off init; simp
    | cons a l ih =>
      intro off init
      rw [List.zipIdx_cons, List.foldl_cons, ih (off + 1)]
      have hshift :
          ∑ i ∈ (Finset.range (l.length + 1)).filter (fun i =>
              EncColoredGraph.memEdgeList H.2 ((a :: l).getD i (0, 0)).1
                ((a :: l).getD i (0, 0)).2 = true), 2 ^ (off + i) =
            (if EncColoredGraph.memEdgeList H.2 a.1 a.2 = true then 2 ^ off else 0) +
            ∑ i ∈ (Finset.range l.length).filter (fun i =>
              EncColoredGraph.memEdgeList H.2 (l.getD i (0, 0)).1
                (l.getD i (0, 0)).2 = true), 2 ^ (off + 1 + i) := by
        rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ']
        simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, add_comm (off + 1)]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have : off + (i + 1) = i + (off + 1) := by omega
        rw [this]
      rw [List.length_cons, hshift]
      dsimp only
      split_ifs <;> omega
  unfold maskOfEncSimpleGraph
  rw [hfold_le (pairList H.1) 0 0, zero_add]
  have hsub : ∑ i ∈ (Finset.range (pairList H.1).length).filter (fun i =>
        EncColoredGraph.memEdgeList H.2 ((pairList H.1).getD i (0, 0)).1
          ((pairList H.1).getD i (0, 0)).2 = true), 2 ^ (0 + i) ≤
      ∑ i ∈ Finset.range (pairList H.1).length, 2 ^ i := by
    have h1 := Finset.sum_le_sum_of_subset (f := fun i => 2 ^ i)
      (Finset.filter_subset (fun i =>
        EncColoredGraph.memEdgeList H.2 ((pairList H.1).getD i (0, 0)).1
          ((pairList H.1).getD i (0, 0)).2 = true) (Finset.range (pairList H.1).length))
    simpa only [zero_add] using h1
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, 2 ^ i < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ']; omega
  exact hsub.trans_lt (hgeom (pairList H.1).length)

/-- Length upper bound on `signsIE H` depending only on `H.1`. -/
theorem signsIE_length_le (H : EncSimpleGraph) :
    (signsIE H).length ≤ 2 ^ (H.1 + (pairList H.1).length) := by
  unfold signsIE
  have hlen : ∀ (n m : ℕ) (f : ℕ → List Bool), (∀ x, (f x).length = m) →
      ((List.range n).flatMap f).length = n * m := by
    intro n m f hf
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hf, Nat.succ_mul]
  rw [hlen (2 ^ H.1) (2 ^ (canonicalEdges H).length) _ (fun _ => by simp), ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (List.length_filter_le _ _) _)

end InclusionExclusionTable

end Papers.arxiv_2407_07051
