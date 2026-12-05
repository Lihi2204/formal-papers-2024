module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph", arXiv:2404.10023,
   https://arxiv.org/abs/2404.10023, DOI: https://doi.org/10.1016/j.tcs.2026.116197. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10023.UCEDFPTExec
public import Papers.arxiv_2404_10023.UCEDFPTLeafSmall
public import Papers.arxiv_2404_10023.UCEDFPTDichotomy
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Leaf Solver for `UCED` (`arXiv:2404.10023`, §5.3)

This module completes the exact leaf solver for `C_4`-free score-`≤ 2` graphs:
- `checkNonUnivColoring` and `canTileSmallNonUniv` for components with `|V(H) \ U(H)| ≤ 5`,
- `compCanTile` dispatching across the trichotomy `connected_c4Free_score2_dichotomy`,
- `solveLeaf` and its exact soundness/completeness theorem `solveLeaf_eq_true_iff`.
-/

public section

namespace Papers.arxiv_2404_10023

open Cslib.Complexity SimpleGraph Finset

/-! ### Section 1: Small Non-Universal Set Tiling Solver -/

/-- Check whether a 5-coloring `cols : List ℕ` (length 5) of `R` witnesses a `c`-clique tiling
of `H` using `U = V(H) \ R` universal vertices (`|R| ≤ 5`). -/
@[expose] def checkNonUnivColoring (H : Graph) (R : List ℕ) (uLen c : ℕ) (cols : List ℕ) : Bool :=
  let idxs := List.range R.length
  let clqOk := idxs.all fun i => idxs.all fun j =>
    (i == j) || (cols.getD i 0 != cols.getD j 0) || H.adjBool (R.getD i 0) (R.getD j 0)
  let sz : ℕ → ℕ := fun col => (idxs.filter fun i => cols.getD i 0 == col).length
  let sizesOk := ([0, 1, 2, 3, 4] : List ℕ).all fun col => decide (sz col ≤ c)
  let defSum := (([0, 1, 2, 3, 4] : List ℕ).map fun col =>
    let s := sz col
    if s == 0 then 0 else c - s).sum
  clqOk && sizesOk && decide (defSum ≤ uLen)

/-- Exact `c`-clique tiling test on a graph `H` with `|V(H) \ U(H)| ≤ 5` (`1 ≤ c`). -/
@[expose] def canTileSmallNonUniv (H : Graph) (c : ℕ) : Bool :=
  let n := H.vertices.length
  let U := H.vertices.filter fun u => degreeNat H u == n - 1
  let R := H.vertices.filter fun u => degreeNat H u != n - 1
  let cs : List ℕ := [0, 1, 2, 3, 4]
  decide (c ∣ n) &&
  cs.any fun c0 => cs.any fun c1 => cs.any fun c2 => cs.any fun c3 => cs.any fun c4 =>
    checkNonUnivColoring H R U.length c [c0, c1, c2, c3, c4]

private theorem canTileSmallNonUniv_eq_true_iff {H : Graph} (hnd : H.vertices.Nodup)
    (hR5 : (Finset.univ \ universalVerts H.induced).card ≤ 5)
    {c : ℕ} (hc : 1 ≤ c) :
    canTileSmallNonUniv H c = true ↔ HasSpanningUniformCluster H.induced c := by
  classical
  have hcard : Fintype.card {w // w ∈ H.vertices} = H.vertices.length :=
    card_vertices_eq_length hnd
  rw [hasSpanningUniformCluster_of_small_nonUniv hc hR5, hcard]
  let n := H.vertices.length
  let Ulist := H.vertices.filter fun u => degreeNat H u == n - 1
  let Rlist := H.vertices.filter fun u => degreeNat H u != n - 1
  have hgetD : ∀ (i : ℕ) (hi : i < Rlist.length), Rlist.getD i 0 = Rlist[i] := fun i hi => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  have hmemU : ∀ x : {w // w ∈ H.vertices},
      x ∈ universalVerts H.induced ↔ degreeNat H x.1 = n - 1 := by
    intro x
    rw [degreeNat_eq_degree H x]
    simp only [universalVerts_def, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : H.induced.neighborFinset x ⊆ Finset.univ.erase x := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨hy.ne.symm, Finset.mem_univ y⟩
    have hcard_er : (Finset.univ.erase x).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard]
    constructor
    · intro hall
      have heq : H.induced.neighborFinset x = Finset.univ.erase x := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
          and_true]
        exact ⟨fun h => h.ne.symm, fun h => hall y h⟩
      rw [heq, hcard_er]
    · intro hdeg y hyx
      have heq : H.induced.neighborFinset x = Finset.univ.erase x :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, hdeg])
      rw [← SimpleGraph.mem_neighborFinset, heq]
      exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩
  have hUlen : Ulist.length = (universalVerts H.induced).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
    · intro x hx
      rw [List.mem_toFinset, List.mem_filter, beq_iff_eq]
      exact ⟨x.2, (hmemU x).mp hx⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv
      rw [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hv
      exact ⟨⟨v, hv.1⟩, (hmemU ⟨v, hv.1⟩).mpr hv.2, rfl⟩
  have hRlen : Rlist.length = (Finset.univ \ universalVerts H.induced).card := by
    rw [← List.toFinset_card_of_nodup (hnd.filter _)]
    refine (Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_).symm
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      rw [List.mem_toFinset, List.mem_filter, bne_iff_ne]
      exact ⟨x.2, fun h => hx.2 ((hmemU x).mpr h)⟩
    · intro a _ b _ h; exact Subtype.ext h
    · intro v hv
      rw [List.mem_toFinset, List.mem_filter, bne_iff_ne] at hv
      exact ⟨⟨v, hv.1⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hv.2 ((hmemU _).mp h)⟩, rfl⟩
  have hRle5 : Rlist.length ≤ 5 := hRlen ▸ hR5
  have hR_nd : Rlist.Nodup := hnd.filter _
  have hR_mem : ∀ v, v ∈ Rlist ↔
      ∃ hv : v ∈ H.vertices, ⟨v, hv⟩ ∈ Finset.univ \ universalVerts H.induced := by
    intro v
    simp only [Rlist, List.mem_filter, bne_iff_ne, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hv, hne⟩ => ⟨hv, fun h => hne ((hmemU ⟨v, hv⟩).mp h)⟩,
      fun ⟨hv, hnot⟩ => ⟨hv, fun h => hnot ((hmemU ⟨v, hv⟩).mpr h)⟩⟩
  unfold canTileSmallNonUniv
  dsimp only
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine and_congr Iff.rfl ?_
  let checkFin : (Fin 5 → Fin 5) → Prop := fun g =>
    (∀ i j : Fin Rlist.length, i ≠ j → g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ =
        g ⟨j.1, lt_of_lt_of_le j.2 hRle5⟩ →
      H.toSimpleGraph.Adj (Rlist.getD i.1 0) (Rlist.getD j.1 0)) ∧
    (∀ col : Fin 5, (Finset.univ.filter fun i : Fin Rlist.length =>
        g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).card ≤ c) ∧
    (∑ col : Fin 5,
      if (Finset.univ.filter fun i : Fin Rlist.length =>
          g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).Nonempty then
        c - (Finset.univ.filter fun i : Fin Rlist.length =>
          g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).card
      else 0) ≤ (universalVerts H.induced).card
  have hstep1 :
      (∃ c0 ∈ ([0, 1, 2, 3, 4] : List ℕ), ∃ c1 ∈ ([0, 1, 2, 3, 4] : List ℕ),
        ∃ c2 ∈ ([0, 1, 2, 3, 4] : List ℕ), ∃ c3 ∈ ([0, 1, 2, 3, 4] : List ℕ),
        ∃ c4 ∈ ([0, 1, 2, 3, 4] : List ℕ),
        checkNonUnivColoring H Rlist Ulist.length c [c0, c1, c2, c3, c4] = true) ↔
      ∃ g : Fin 5 → Fin 5, checkFin g := by
    have hcols_equiv : ∀ (c0 c1 c2 c3 c4 : ℕ) (h0 : c0 < 5) (h1 : c1 < 5) (h2 : c2 < 5)
        (h3 : c3 < 5) (h4 : c4 < 5),
        checkNonUnivColoring H Rlist Ulist.length c [c0, c1, c2, c3, c4] = true ↔
        checkFin (fun k : Fin 5 => match k.1 with
          | 0 => ⟨c0, h0⟩ | 1 => ⟨c1, h1⟩ | 2 => ⟨c2, h2⟩ | 3 => ⟨c3, h3⟩ | _ => ⟨c4, h4⟩) := by
      intro c0 c1 c2 c3 c4 h0 h1 h2 h3 h4
      let cols : List ℕ := [c0, c1, c2, c3, c4]
      let g : Fin 5 → Fin 5 := fun k => match k.1 with
        | 0 => ⟨c0, h0⟩ | 1 => ⟨c1, h1⟩ | 2 => ⟨c2, h2⟩ | 3 => ⟨c3, h3⟩ | _ => ⟨c4, h4⟩
      change checkNonUnivColoring H Rlist Ulist.length c cols = true ↔ checkFin g
      have hget : ∀ k : Fin 5, cols.getD k.1 0 = (g k).1 := by
        intro k; fin_cases k <;> rfl
      have hsz_eq : ∀ col : Fin 5,
          ((List.range Rlist.length).filter fun i => cols.getD i 0 == col.1).length =
          (Finset.univ.filter fun i : Fin Rlist.length =>
            g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).card := by
        intro col
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        refine (Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_).symm
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq,
            hget ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩]
          exact ⟨i.2, congrArg Fin.val hi⟩
        · intro a _ b _ h; exact Fin.ext h
        · intro i hi
          rw [List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq] at hi
          refine ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, rfl⟩
          rw [← hget ⟨i, lt_of_lt_of_le hi.1 hRle5⟩]; exact hi.2
      unfold checkNonUnivColoring
      dsimp only
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
        beq_iff_eq, bne_iff_ne, Graph.adjBool_eq_true_iff, decide_eq_true_eq]
      rw [hUlen]
      have hterm : ∀ k : Fin 5,
          (if (Finset.univ.filter fun i : Fin Rlist.length =>
              g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = k).Nonempty then
            c - (Finset.univ.filter fun i : Fin Rlist.length =>
              g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = k).card else 0) =
          if (((List.range Rlist.length).filter fun i => cols.getD i 0 == k.1).length == 0)
          then 0 else c - ((List.range Rlist.length).filter fun i =>
            cols.getD i 0 == k.1).length := by
        intro k
        rw [hsz_eq k]
        by_cases h0' : (Finset.univ.filter fun i : Fin Rlist.length =>
            g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = k).card = 0
        · have hem : ¬ (Finset.univ.filter fun i : Fin Rlist.length =>
              g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = k).Nonempty := by
            rw [← Finset.card_pos]; omega
          simp [hem, h0']
        · have hne' : (Finset.univ.filter fun i : Fin Rlist.length =>
              g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = k).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero h0')
          simp [hne', h0']
      constructor
      · rintro ⟨⟨hclq, hsz⟩, hdef⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij heq
          have h' := hclq i.1 i.2 j.1 j.2
          rw [hget ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩,
            hget ⟨j.1, lt_of_lt_of_le j.2 hRle5⟩, heq] at h'
          rcases h' with (he | hne) | hadj
          · exact absurd (Fin.ext he) hij
          · exact absurd rfl hne
          · exact hadj
        · intro col
          rw [← hsz_eq col]
          have hmem : col.1 ∈ ([0, 1, 2, 3, 4] : List ℕ) := by fin_cases col <;> decide
          exact hsz col.1 hmem
        · rw [Fin.sum_univ_five]
          simp only [hterm, beq_iff_eq]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdef
          have h5 : ∀ a b d e f : ℕ, (((a + b) + d) + e) + f = a + (b + (d + (e + f))) := by
            intros; omega
          rw [h5]
          exact hdef
      · rintro ⟨hclq, hsz, hdef⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i hi j hj
          by_cases hij : i = j
          · exact Or.inl (Or.inl hij)
          · by_cases hcol : cols.getD i 0 = cols.getD j 0
            · right
              have hg : g ⟨i, lt_of_lt_of_le hi hRle5⟩ = g ⟨j, lt_of_lt_of_le hj hRle5⟩ := by
                apply Fin.ext
                rw [← hget ⟨i, lt_of_lt_of_le hi hRle5⟩, ← hget ⟨j, lt_of_lt_of_le hj hRle5⟩]
                exact hcol
              exact hclq ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e)) hg
            · exact Or.inl (Or.inr hcol)
        · intro col hcol
          have hlt5 : col < 5 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcol; omega
          have := hsz ⟨col, hlt5⟩
          rwa [← hsz_eq ⟨col, hlt5⟩] at this
        · rw [Fin.sum_univ_five] at hdef
          simp only [hterm, beq_iff_eq] at hdef
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have h5 : ∀ a b d e f : ℕ, (((a + b) + d) + e) + f = a + (b + (d + (e + f))) := by
            intros; omega
          rwa [h5] at hdef
    constructor
    · rintro ⟨c0, h0, c1, h1, c2, h2, c3, h3, c4, h4, hok⟩
      have hlt : ∀ x ∈ ([0, 1, 2, 3, 4] : List ℕ), x < 5 := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
      exact ⟨fun k : Fin 5 => match k.1 with
          | 0 => ⟨c0, hlt _ h0⟩ | 1 => ⟨c1, hlt _ h1⟩ | 2 => ⟨c2, hlt _ h2⟩
          | 3 => ⟨c3, hlt _ h3⟩ | _ => ⟨c4, hlt _ h4⟩,
        (hcols_equiv c0 c1 c2 c3 c4 (hlt _ h0) (hlt _ h1) (hlt _ h2)
          (hlt _ h3) (hlt _ h4)).mp hok⟩
    · rintro ⟨g, hg⟩
      have hmem5 : ∀ k : Fin 5, (g k).1 ∈ ([0, 1, 2, 3, 4] : List ℕ) := fun k => by
        have := (g k).2; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      refine ⟨(g 0).1, hmem5 0, (g 1).1, hmem5 1, (g 2).1, hmem5 2, (g 3).1, hmem5 3,
        (g 4).1, hmem5 4, ?_⟩
      rw [hcols_equiv (g 0).1 (g 1).1 (g 2).1 (g 3).1 (g 4).1
        (g 0).2 (g 1).2 (g 2).2 (g 3).2 (g 4).2]
      have hg_eq : (fun k : Fin 5 => match k.1 with
          | 0 => ⟨(g 0).1, (g 0).2⟩ | 1 => ⟨(g 1).1, (g 1).2⟩ | 2 => ⟨(g 2).1, (g 2).2⟩
          | 3 => ⟨(g 3).1, (g 3).2⟩ | _ => ⟨(g 4).1, (g 4).2⟩) = g := by
        ext k; fin_cases k <;> rfl
      rwa [hg_eq]
  rw [hstep1]
  let idxOf : {w // w ∈ H.vertices} → Fin Rlist.length → Prop :=
    fun x i => Rlist.getD i.1 0 = x.1
  have hbij : ∀ x ∈ Finset.univ \ universalVerts H.induced,
      ∃! i : Fin Rlist.length, idxOf x i := by
    intro x hx
    have hxR : x.1 ∈ Rlist := (hR_mem x.1).mpr ⟨x.2, hx⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hxR
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · dsimp only [idxOf]; rw [hgetD i hi]; exact hget
    · intro j hj
      dsimp only [idxOf] at hj
      rw [hgetD j.1 j.2] at hj
      exact Fin.ext ((List.Nodup.getElem_inj_iff hR_nd).mp (hj.trans hget.symm))
  constructor
  · rintro ⟨g, hclq, hsz, hdef⟩
    let f : {w // w ∈ H.vertices} → Fin 5 := fun x =>
      if hx : x ∈ Finset.univ \ universalVerts H.induced then
        g ⟨(hbij x hx).choose.1, lt_of_lt_of_le (hbij x hx).choose.2 hRle5⟩
      else 0
    have hf_card : ∀ col : Fin 5,
        ((Finset.univ \ universalVerts H.induced).filter fun x => f x = col).card =
        (Finset.univ.filter fun i : Fin Rlist.length =>
          g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).card := by
      intro col
      refine Finset.card_bij (fun x hx => (hbij x (Finset.mem_filter.mp hx).1).choose) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
        dsimp only [f] at hfx; simp only [hxR, ↓reduceDIte] at hfx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
      · intro a ha b hb heq
        have haR := (Finset.mem_filter.mp ha).1
        have hbR := (Finset.mem_filter.mp hb).1
        have h1 := (hbij a haR).choose_spec.1
        have h2 := (hbij b hbR).choose_spec.1
        rw [heq] at h1
        exact Subtype.ext (h1.symm.trans h2)
      · intro i hi
        have hgi := (Finset.mem_filter.mp hi).2
        have hvR : Rlist.getD i.1 0 ∈ Rlist := by
          rw [hgetD i.1 i.2]; exact List.getElem_mem i.2
        obtain ⟨hvH, hvS⟩ := (hR_mem _).mp hvR
        let x : {w // w ∈ H.vertices} := ⟨Rlist.getD i.1 0, hvH⟩
        have hch : (hbij x hvS).choose = i := ((hbij x hvS).choose_spec.2 i rfl).symm
        refine ⟨x, Finset.mem_filter.mpr ⟨hvS, ?_⟩, hch⟩
        dsimp only [f]
        split_ifs with hx'
        · rw [hch]; exact hgi
        · exact absurd hvS hx'
    refine ⟨f, ?_, fun col => (hf_card col).symm ▸ hsz col, ?_⟩
    · intro x hx y hy hxy hfeq
      dsimp only [f] at hfeq; simp only [hx, hy, ↓reduceDIte] at hfeq
      have h1 := (hbij x hx).choose_spec.1
      have h2 := (hbij y hy).choose_spec.1
      have hne_i : (hbij x hx).choose ≠ (hbij y hy).choose := fun h =>
        hxy (Subtype.ext (by rw [← h1, ← h2, h]))
      have hadj := hclq _ _ hne_i hfeq
      rwa [h1, h2] at hadj
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun col _ => ?_)) hdef
      have hne_iff :
          ((Finset.univ \ universalVerts H.induced).filter fun x => f x = col).Nonempty ↔
          (Finset.univ.filter fun i : Fin Rlist.length =>
            g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).Nonempty := by
        rw [← Finset.card_pos, ← Finset.card_pos, hf_card col]
      by_cases hne : ((Finset.univ \ universalVerts H.induced).filter fun x => f x = col).Nonempty
      · simp only [hne, ↓reduceIte, hne_iff.mp hne, hf_card col]
      · simp only [hne, ↓reduceIte, mt hne_iff.mpr hne]
  · rintro ⟨f, hclq, hsz, hdef⟩
    let g : Fin 5 → Fin 5 := fun k =>
      if hk : k.1 < Rlist.length then
        let hv := (hR_mem (Rlist.getD k.1 0)).mp (by
          rw [hgetD k.1 hk]; exact List.getElem_mem hk)
        f ⟨Rlist.getD k.1 0, hv.1⟩
      else 0
    have hg_card : ∀ col : Fin 5,
        (Finset.univ.filter fun i : Fin Rlist.length =>
          g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).card =
        ((Finset.univ \ universalVerts H.induced).filter fun x => f x = col).card := by
      intro col
      refine Finset.card_bij (fun i _ => ⟨Rlist.getD i.1 0,
        ((hR_mem _).mp (by rw [hgetD i.1 i.2]; exact List.getElem_mem i.2)).1⟩)
        ?_ ?_ ?_
      · intro i hi
        have hgi := (Finset.mem_filter.mp hi).2
        dsimp only [g] at hgi; simp only [i.2, ↓reduceDIte] at hgi
        have hv := (hR_mem (Rlist.getD i.1 0)).mp (by
          rw [hgetD i.1 i.2]; exact List.getElem_mem i.2)
        exact Finset.mem_filter.mpr ⟨hv.2, hgi⟩
      · intro a _ b _ heq
        have hval : Rlist.getD a.1 0 = Rlist.getD b.1 0 := Subtype.mk.inj heq
        rw [hgetD a.1 a.2, hgetD b.1 b.2] at hval
        exact Fin.ext ((List.Nodup.getElem_inj_iff hR_nd).mp hval)
      · intro x hx
        obtain ⟨hxR, hfx⟩ := Finset.mem_filter.mp hx
        obtain ⟨i, hi_eq, _⟩ := hbij x hxR
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext hi_eq⟩
        dsimp only [g]; simp only [i.2, ↓reduceDIte]
        have hmem_i : Rlist.getD i.1 0 ∈ H.vertices :=
          ((hR_mem _).mp (by rw [hgetD i.1 i.2]; exact List.getElem_mem i.2)).1
        have hsub : (⟨Rlist.getD i.1 0, hmem_i⟩ : {w // w ∈ H.vertices}) = x := Subtype.ext hi_eq
        rw [hsub]; exact hfx
    refine ⟨g, ?_, fun col => (hg_card col).symm ▸ hsz col, ?_⟩
    · intro i j hij heq
      dsimp only [g] at heq; simp only [i.2, j.2, ↓reduceDIte] at heq
      have hvi := (hR_mem (Rlist.getD i.1 0)).mp (by
        rw [hgetD i.1 i.2]; exact List.getElem_mem i.2)
      have hvj := (hR_mem (Rlist.getD j.1 0)).mp (by
        rw [hgetD j.1 j.2]; exact List.getElem_mem j.2)
      have hne :
          (⟨Rlist.getD i.1 0, hvi.1⟩ : {w // w ∈ H.vertices}) ≠ ⟨Rlist.getD j.1 0, hvj.1⟩ := by
        intro h
        have hval : Rlist.getD i.1 0 = Rlist.getD j.1 0 := Subtype.mk.inj h
        rw [hgetD i.1 i.2, hgetD j.1 j.2] at hval
        exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hR_nd).mp hval))
      exact hclq _ hvi.2 _ hvj.2 hne heq
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun col _ => ?_)) hdef
      have hne_iff :
          (Finset.univ.filter fun i : Fin Rlist.length =>
            g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).Nonempty ↔
          ((Finset.univ \ universalVerts H.induced).filter fun x => f x = col).Nonempty := by
        rw [← Finset.card_pos, ← Finset.card_pos, hg_card col]
      by_cases hne :
          (Finset.univ.filter fun i : Fin Rlist.length =>
            g ⟨i.1, lt_of_lt_of_le i.2 hRle5⟩ = col).Nonempty
      · simp only [hne, ↓reduceIte, hne_iff.mp hne, hg_card col]
      · simp only [hne, ↓reduceIte, mt hne_iff.mpr hne]

/-! ### Section 2: Component Dispatcher and Full Leaf Solver -/

/-- Exact `c`-clique tiling test on a connected `C_4`-free score-`≤ 2` component `H` (`1 ≤ c`). -/
@[expose] def compCanTile (H : Graph) (c : ℕ) : Bool :=
  if decide (H.vertices.length ≤ 6) then
    decide (c ∣ H.vertices.length) && canTileSmall6 H c
  else if H.vertices.all fun u => decide (degreeNat H u ≤ 2) then
    canTileMaxDeg2 H c
  else
    canTileSmallNonUniv H c

theorem compCanTile_eq_true_iff {H : Graph} (hnd : H.vertices.Nodup)
    (hconn : H.induced.Connected) (hc4 : IsC4Free H.induced)
    (hsc2 : IsScoreAtMostTwo H.induced) {c : ℕ} (hc : 1 ≤ c) :
    compCanTile H c = true ↔ HasSpanningUniformCluster H.induced c := by
  classical
  have hcard : Fintype.card {w // w ∈ H.vertices} = H.vertices.length :=
    card_vertices_eq_length hnd
  have hne : 0 < H.vertices.length := by
    rw [← hcard]; exact Fintype.card_pos_iff.mpr hconn.nonempty
  unfold compCanTile
  by_cases hle6 : H.vertices.length ≤ 6
  · simp only [hle6, decide_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hdvd, hok⟩
      exact (canTileSmall6_eq_true_iff hnd hne hle6 hc hdvd).mp hok
    · intro h
      have hdvd : c ∣ H.vertices.length := hcard ▸ hasSpanningUniformCluster_dvd h
      exact ⟨hdvd, (canTileSmall6_eq_true_iff hnd hne hle6 hc hdvd).mpr h⟩
  · simp only [hle6, decide_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hdeg2 : (H.vertices.all fun u => decide (degreeNat H u ≤ 2)) = true
    · simp only [hdeg2, ↓reduceIte]
      have hd2 : ∀ v : {w // w ∈ H.vertices}, H.induced.degree v ≤ 2 := by
        intro v
        rw [← degreeNat_eq_degree H v]
        exact decide_eq_true_eq.mp (List.all_eq_true.mp hdeg2 v.1 v.2)
      exact canTileMaxDeg2_eq_true_iff hnd hconn hd2 hc
    · simp only [hdeg2, Bool.false_eq_true, ↓reduceIte]
      have hnot_deg2 : ¬ ∀ v : {w // w ∈ H.vertices}, H.induced.degree v ≤ 2 := by
        intro hall
        apply hdeg2
        rw [List.all_eq_true]
        intro u hu
        rw [decide_eq_true_eq, degreeNat_eq_degree H ⟨u, hu⟩]
        exact hall ⟨u, hu⟩
      have hR5 : (Finset.univ \ universalVerts H.induced).card ≤ 5 := by
        rcases connected_c4Free_score2_dichotomy hconn hc4 hsc2 with h1 | h2 | h3
        · omega
        · exact absurd h2 hnot_deg2
        · exact h3
      exact canTileSmallNonUniv_eq_true_iff hnd hR5 hc

/-- Polynomial-time leaf solver for `UCED` on `C_4`-free score-`≤ 2` graphs. -/
@[expose] def solveLeaf (G : Graph) (k : ℕ) : Bool :=
  let n := G.vertices.length
  if n == 0 then true
  else
    let m := edgeCountNat G
    ((List.range n).map (· + 1)).any fun c =>
      decide (c ∣ n) &&
      decide (m - (n / c) * (c * (c - 1) / 2) ≤ k) &&
      G.vertices.all fun v => compCanTile (inducedSubgraphList G (reachableList G v)) c

private theorem reachableList_nodup (G : Graph) (v : ℕ) : (reachableList G v).Nodup := by
  simp_rw [reachableList_def]
  cases h : G.distinctVertices.length with
  | zero => exact G.nodup_distinctVertices.filter _
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact nodup_reachStep G _

private theorem comp_properties {G : Graph}
    (hc4 : IsC4Free G.induced) (hsc2 : IsScoreAtMostTwo G.induced)
    {v : ℕ} (hv : v ∈ G.vertices) :
    let H := inducedSubgraphList G (reachableList G v)
    H.vertices.Nodup ∧ H.induced.Connected ∧ IsC4Free H.induced ∧ IsScoreAtMostTwo H.induced := by
  classical
  intro H
  have hsubG : ∀ u ∈ H.vertices, u ∈ G.vertices := fun u hu => by
    change u ∈ reachableList G v at hu
    exact ((mem_reachableList_iff G hv u).mp hu).1
  have hmem_reach : ∀ (u : ℕ) (hu : u ∈ G.vertices), u ∈ H.vertices ↔
      G.induced.Reachable ⟨v, hv⟩ ⟨u, hu⟩ := fun u hu => by
    change u ∈ reachableList G v ↔ _
    rw [mem_reachableList_iff G hv u]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hu, h⟩⟩
  have hndH : H.vertices.Nodup := reachableList_nodup G v
  have hvH : v ∈ H.vertices := (hmem_reach v hv).mpr (SimpleGraph.Reachable.refl _)
  have hadjH : ∀ (x y : {w // w ∈ H.vertices}),
      H.induced.Adj x y ↔ G.induced.Adj ⟨x.1, hsubG x.1 x.2⟩ ⟨y.1, hsubG y.1 y.2⟩ := fun x y => by
    change (inducedSubgraphList G (reachableList G v)).toSimpleGraph.Adj x.1 y.1 ↔
      G.toSimpleGraph.Adj x.1 y.1
    exact inducedSubgraphList_adj_iff G (reachableList G v) x.2 y.2
  have hconn : H.induced.Connected := by
    have : Nonempty {w // w ∈ H.vertices} := ⟨⟨v, hvH⟩⟩
    refine ⟨fun x y => ?_⟩
    have hreach : ∀ z : {w // w ∈ H.vertices}, H.induced.Reachable ⟨v, hvH⟩ z := by
      intro z
      have hG : G.induced.Reachable ⟨v, hv⟩ ⟨z.1, hsubG z.1 z.2⟩ :=
        (hmem_reach z.1 (hsubG z.1 z.2)).mp z.2
      obtain ⟨p⟩ := hG
      have hlift : ∀ {a b : {w // w ∈ G.vertices}} (q : G.induced.Walk a b)
          (ha : a.1 ∈ H.vertices), ∃ hb : b.1 ∈ H.vertices,
            H.induced.Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
        intro a b q
        induction q with
        | nil => intro ha; exact ⟨ha, SimpleGraph.Reachable.refl _⟩
        | @cons a₁ a₂ b₁ hstep rest ih =>
          intro ha₁
          have ha₂ : a₂.1 ∈ H.vertices := (hmem_reach a₂.1 a₂.2).mpr
            (((hmem_reach a₁.1 a₁.2).mp ha₁).trans (SimpleGraph.Adj.reachable hstep))
          obtain ⟨hb₁, hrest⟩ := ih ha₂
          have hstepH : H.induced.Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ := (hadjH _ _).mpr hstep
          exact ⟨hb₁, (SimpleGraph.Adj.reachable hstepH).trans hrest⟩
      obtain ⟨_, hrz⟩ := hlift p hvH
      exact hrz
    exact (hreach x).symm.trans (hreach y)
  have hc4H : IsC4Free H.induced := by
    intro a b c d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact hc4 ⟨a.1, hsubG a.1 a.2⟩ ⟨b.1, hsubG b.1 b.2⟩ ⟨c.1, hsubG c.1 c.2⟩
      ⟨d.1, hsubG d.1 d.2⟩
      ⟨fun e => h1 (Subtype.ext (Subtype.mk.inj e)),
       fun e => h2 (Subtype.ext (Subtype.mk.inj e)),
       fun e => h3 (Subtype.ext (Subtype.mk.inj e)),
       fun e => h4 (Subtype.ext (Subtype.mk.inj e)),
       fun e => h5 (Subtype.ext (Subtype.mk.inj e)),
       fun e => h6 (Subtype.ext (Subtype.mk.inj e)),
       (hadjH a b).mp h7, (hadjH b c).mp h8, (hadjH c d).mp h9, (hadjH d a).mp h10,
       fun h => h11 ((hadjH a c).mpr h), fun h => h12 ((hadjH b d).mpr h)⟩
  have hsc2H : IsScoreAtMostTwo H.induced := by
    intro u w huw
    have huwG : G.induced.Adj ⟨u.1, hsubG u.1 u.2⟩ ⟨w.1, hsubG w.1 w.2⟩ := (hadjH u w).mp huw
    have hle : edgeScore H.induced u w ≤
        edgeScore G.induced ⟨u.1, hsubG u.1 u.2⟩ ⟨w.1, hsubG w.1 w.2⟩ := by
      rw [edgeScore_eq_add, edgeScore_eq_add]
      have hpart : ∀ x y : {z // z ∈ H.vertices},
          (Finset.univ.filter fun t : {z // z ∈ H.vertices} =>
            H.induced.Adj x t ∧ t ≠ y ∧ ¬ H.induced.Adj y t).card ≤
          (Finset.univ.filter fun t : {z // z ∈ G.vertices} =>
            G.induced.Adj ⟨x.1, hsubG x.1 x.2⟩ t ∧ t ≠ ⟨y.1, hsubG y.1 y.2⟩ ∧
            ¬ G.induced.Adj ⟨y.1, hsubG y.1 y.2⟩ t).card := by
        intro x y
        refine Finset.card_le_card_of_injOn (fun t => ⟨t.1, hsubG t.1 t.2⟩) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
          exact ⟨(hadjH x t).mp ht.1, fun e => ht.2.1 (Subtype.ext (Subtype.mk.inj e)),
            fun h => ht.2.2 ((hadjH y t).mpr h)⟩
        · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
      exact Nat.add_le_add (hpart u w) (hpart w u)
    exact le_trans hle (hsc2 _ _ huwG)
  exact ⟨hndH, hconn, hc4H, hsc2H⟩

private theorem hasSpanningUniformCluster_iff_components {G : Graph} {c : ℕ} :
    HasSpanningUniformCluster G.induced c ↔
      ∀ v : ℕ, (hv : v ∈ G.vertices) →
        HasSpanningUniformCluster (inducedSubgraphList G (reachableList G v)).induced c := by
  classical
  constructor
  · rintro ⟨K, hKG, _, hpart⟩ v hv
    let H := inducedSubgraphList G (reachableList G v)
    have hsubG : ∀ u ∈ H.vertices, u ∈ G.vertices := fun u hu =>
      ((mem_reachableList_iff G hv u).mp hu).1
    have hmem_reach : ∀ u : {w // w ∈ G.vertices},
        u.1 ∈ H.vertices ↔ G.induced.Reachable ⟨v, hv⟩ u := fun u => by
      change u.1 ∈ reachableList G v ↔ _
      rw [mem_reachableList_iff G hv u.1]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨u.2, h⟩⟩
    have hadjH : ∀ x y : {w // w ∈ H.vertices},
        H.induced.Adj x y ↔ G.induced.Adj ⟨x.1, hsubG x.1 x.2⟩ ⟨y.1, hsubG y.1 y.2⟩ := fun x y => by
      change (inducedSubgraphList G (reachableList G v)).toSimpleGraph.Adj x.1 y.1 ↔
        G.toSimpleGraph.Adj x.1 y.1
      exact inducedSubgraphList_adj_iff G (reachableList G v) x.2 y.2
    let KH : SimpleGraph {w // w ∈ H.vertices} :=
      { Adj := fun x y => K.Adj ⟨x.1, hsubG x.1 x.2⟩ ⟨y.1, hsubG y.1 y.2⟩
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => K.loopless.irrefl _ h⟩ }
    have hKH : KH ≤ H.induced := fun x y h => (hadjH x y).mpr (hKG h)
    have hpartH : ∀ x : {w // w ∈ H.vertices},
        ∃ C : Finset {w // w ∈ H.vertices}, x ∈ C ∧ C.card = c ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → KH.Adj a b) ∧
          (∀ a ∈ C, ∀ b, KH.Adj a b → b ∈ C) := by
      intro x
      obtain ⟨CG, hxCG, hCGcard, hCGclq, hCGcl⟩ := hpart ⟨x.1, hsubG x.1 x.2⟩
      have hCG_in_H : ∀ z ∈ CG, z.1 ∈ H.vertices := by
        intro z hz
        by_cases hzx : z = ⟨x.1, hsubG x.1 x.2⟩
        · rw [hzx]; exact x.2
        · have hadj : G.induced.Adj ⟨x.1, hsubG x.1 x.2⟩ z :=
            hKG (hCGclq _ hxCG z hz (Ne.symm hzx))
          exact (hmem_reach z).mpr (((hmem_reach _).mp x.2).trans hadj.reachable)
      let CH : Finset {w // w ∈ H.vertices} :=
        Finset.univ.filter fun w => ⟨w.1, hsubG w.1 w.2⟩ ∈ CG
      have hCHcard : CH.card = c := by
        rw [← hCGcard]
        refine Finset.card_bij (fun w _ => ⟨w.1, hsubG w.1 w.2⟩) ?_ ?_ ?_
        · intro w hw; exact (Finset.mem_filter.mp hw).2
        · intro a _ b _ h; exact Subtype.ext (Subtype.mk.inj h)
        · intro z hz
          exact ⟨⟨z.1, hCG_in_H z hz⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, Subtype.ext rfl⟩
      refine ⟨CH, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxCG⟩, hCHcard, ?_, ?_⟩
      · intro a ha b hb hab
        exact hCGclq _ (Finset.mem_filter.mp ha).2 _ (Finset.mem_filter.mp hb).2
          (fun e => hab (Subtype.ext (Subtype.mk.inj e)))
      · intro a ha b hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hCGcl _ (Finset.mem_filter.mp ha).2 _ hab⟩
    refine ⟨KH, hKH, ?_, hpartH⟩
    rw [isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun a b d had hab hbd => by
      obtain ⟨C, haC, _, hCclq, hCcl⟩ := hpartH a
      exact hCclq a haC d (hCcl b (hCcl a haC b hab) d hbd) had, ?_⟩
    intro u w
    have hdeg : ∀ x : {z // z ∈ H.vertices}, KH.degree x = c - 1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨C, hxC, hCcard, hCclq, hCcl⟩ := hpartH x
      have heq : C = insert x (KH.neighborFinset x) := by
        ext z; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hz; by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr (hCclq x hxC z hz (Ne.symm hzx))
        · rintro (rfl | hxz)
          · exact hxC
          · exact hCcl x hxC z hxz
      rw [heq, Finset.card_insert_of_notMem (by simp)] at hCcard
      omega
    rw [hdeg u, hdeg w]
  · intro hall
    let compSet : {w // w ∈ G.vertices} → Finset ℕ := fun u =>
      (Finset.univ.filter fun w : {w // w ∈ G.vertices} => G.induced.Reachable u w).image
        Subtype.val
    have hcomp_ne : ∀ u, (compSet u).Nonempty := fun u =>
      ⟨u.1, Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        SimpleGraph.Reachable.refl _⟩, rfl⟩⟩
    let repNat : {w // w ∈ G.vertices} → ℕ := fun u => (compSet u).min' (hcomp_ne u)
    have hrep_mem : ∀ u, repNat u ∈ G.vertices := fun u => by
      have hm := Finset.min'_mem (compSet u) (hcomp_ne u)
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
      have hw' : w.1 = repNat u := hw
      exact hw' ▸ w.2
    have hrep_reach : ∀ u, G.induced.Reachable ⟨repNat u, hrep_mem u⟩ u := fun u => by
      have hm := Finset.min'_mem (compSet u) (hcomp_ne u)
      obtain ⟨w, hw, hwval⟩ := Finset.mem_image.mp hm
      have hruw : G.induced.Reachable u w := (Finset.mem_filter.mp hw).2
      have hweq : w = ⟨repNat u, hrep_mem u⟩ := Subtype.ext hwval
      rw [hweq] at hruw
      exact hruw.symm
    have hrep_eq_of_reach : ∀ u v, G.induced.Reachable u v → repNat u = repNat v := by
      intro u v huv
      have hset : compSet u = compSet v := by
        ext z
        simp only [compSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨w, h, hw⟩ => ⟨w, huv.symm.trans h, hw⟩,
          fun ⟨w, h, hw⟩ => ⟨w, huv.trans h, hw⟩⟩
      simp only [repNat, hset]
    let K_of : (r : ℕ) → (hr : r ∈ G.vertices) →
        SimpleGraph {w // w ∈ (inducedSubgraphList G (reachableList G r)).vertices} :=
      fun r hr => (hall r hr).choose
    have hK_le : ∀ r hr, K_of r hr ≤ (inducedSubgraphList G (reachableList G r)).induced :=
      fun r hr => (hall r hr).choose_spec.1
    have hK_part : ∀ r hr (x : {w // w ∈ (inducedSubgraphList G (reachableList G r)).vertices}),
        ∃ C : Finset {w // w ∈ (inducedSubgraphList G (reachableList G r)).vertices},
          x ∈ C ∧ C.card = c ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (K_of r hr).Adj a b) ∧
          (∀ a ∈ C, ∀ b, (K_of r hr).Adj a b → b ∈ C) :=
      fun r hr => (hall r hr).choose_spec.2.2
    have hmem_rep : ∀ u : {w // w ∈ G.vertices},
        u.1 ∈ (inducedSubgraphList G (reachableList G (repNat u))).vertices := fun u => by
      change u.1 ∈ reachableList G (repNat u)
      exact (mem_reachableList_iff G (hrep_mem u) u.1).mpr ⟨u.2, hrep_reach u⟩
    let KG : SimpleGraph {w // w ∈ G.vertices} :=
      { Adj := fun u v => ∃ heq : repNat u = repNat v,
          (K_of (repNat u) (hrep_mem u)).Adj ⟨u.1, hmem_rep u⟩
            ⟨v.1, heq ▸ hmem_rep v⟩
        symm := ⟨fun u v ⟨heq, hadj⟩ => ⟨heq.symm, by
          have hsym : ∀ (r₁ r₂ : ℕ) (h : r₁ = r₂) (hr₁ : r₁ ∈ G.vertices) (hr₂ : r₂ ∈ G.vertices)
              (hu₁ : u.1 ∈ (inducedSubgraphList G (reachableList G r₁)).vertices)
              (hv₂ : v.1 ∈ (inducedSubgraphList G (reachableList G r₂)).vertices),
              (K_of r₁ hr₁).Adj ⟨u.1, hu₁⟩ ⟨v.1, h ▸ hv₂⟩ →
              (K_of r₂ hr₂).Adj ⟨v.1, hv₂⟩ ⟨u.1, h.symm ▸ hu₁⟩ := by
            rintro r _ rfl _ _ _ _ hadj'; exact hadj'.symm
          exact hsym (repNat u) (repNat v) heq (hrep_mem u) (hrep_mem v)
            (hmem_rep u) (hmem_rep v) hadj⟩⟩
        loopless := ⟨fun u ⟨_, hadj⟩ => (K_of (repNat u) (hrep_mem u)).loopless.irrefl _ hadj⟩ }
    have hKG_le : KG ≤ G.induced := by
      intro u v ⟨heq, hadj⟩
      have h1 := hK_le (repNat u) (hrep_mem u) hadj
      change (inducedSubgraphList G (reachableList G (repNat u))).toSimpleGraph.Adj u.1 v.1 at h1
      exact (inducedSubgraphList_adj_iff G _ (hmem_rep u) (heq ▸ hmem_rep v)).mp h1
    have hpartG : ∀ u : {w // w ∈ G.vertices},
        ∃ C : Finset {w // w ∈ G.vertices}, u ∈ C ∧ C.card = c ∧
          (∀ a ∈ C, ∀ b ∈ C, a ≠ b → KG.Adj a b) ∧
          (∀ a ∈ C, ∀ b, KG.Adj a b → b ∈ C) := by
      intro u
      let r := repNat u
      have hr := hrep_mem u
      obtain ⟨CH, huCH, hCHcard, hCHclq, hCHcl⟩ := hK_part r hr ⟨u.1, hmem_rep u⟩
      have hsubG : ∀ w ∈ (inducedSubgraphList G (reachableList G r)).vertices, w ∈ G.vertices :=
        fun w hw => ((mem_reachableList_iff G hr w).mp hw).1
      have hrep_of_H : ∀ w : {z // z ∈ (inducedSubgraphList G (reachableList G r)).vertices},
          repNat ⟨w.1, hsubG w.1 w.2⟩ = r := by
        intro w
        have hrw : G.induced.Reachable ⟨r, hr⟩ ⟨w.1, hsubG w.1 w.2⟩ :=
          ((mem_reachableList_iff G hr w.1).mp w.2).2
        have := hrep_eq_of_reach u ⟨w.1, hsubG w.1 w.2⟩ ((hrep_reach u).symm.trans hrw)
        exact this.symm
      let emb : {z // z ∈ (inducedSubgraphList G (reachableList G r)).vertices} →
          {w // w ∈ G.vertices} := fun w => ⟨w.1, hsubG w.1 w.2⟩
      have hemb_inj : Function.Injective emb := fun a b h =>
        Subtype.ext (Subtype.mk.inj h)
      have htr : ∀ (r₁ r₂ : ℕ) (_ : r₁ = r₂) (hr₁ : r₁ ∈ G.vertices) (hr₂ : r₂ ∈ G.vertices)
          (x y : ℕ)
          (hx₁ : x ∈ (inducedSubgraphList G (reachableList G r₁)).vertices)
          (hy₁ : y ∈ (inducedSubgraphList G (reachableList G r₁)).vertices)
          (hx₂ : x ∈ (inducedSubgraphList G (reachableList G r₂)).vertices)
          (hy₂ : y ∈ (inducedSubgraphList G (reachableList G r₂)).vertices),
          (K_of r₁ hr₁).Adj ⟨x, hx₁⟩ ⟨y, hy₁⟩ → (K_of r₂ hr₂).Adj ⟨x, hx₂⟩ ⟨y, hy₂⟩ := by
        rintro r _ rfl _ _ _ _ _ _ _ _ h; exact h
      refine ⟨CH.image emb, Finset.mem_image.mpr ⟨⟨u.1, hmem_rep u⟩, huCH, Subtype.ext rfl⟩,
        by rw [Finset.card_image_of_injective _ hemb_inj, hCHcard], ?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        have hra := hrep_of_H a'; have hrb := hrep_of_H b'
        have hadj := hCHclq a' ha' b' hb' (fun e => hab (congrArg emb e))
        refine ⟨hra.trans hrb.symm, ?_⟩
        exact htr r (repNat (emb a')) hra.symm hr (hrep_mem (emb a')) a'.1 b'.1 a'.2 b'.2 _ _ hadj
      · intro a ha b ⟨heq, hadj⟩
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        have hra : repNat (emb a') = r := hrep_of_H a'
        have hrb : repNat b = r := heq.symm.trans hra
        have hbH : b.1 ∈ (inducedSubgraphList G (reachableList G r)).vertices := hrb ▸ hmem_rep b
        have hadj' : (K_of r hr).Adj a' ⟨b.1, hbH⟩ :=
          htr (repNat (emb a')) r hra (hrep_mem (emb a')) hr a'.1 b.1 _ _ a'.2 hbH hadj
        exact Finset.mem_image.mpr ⟨⟨b.1, hbH⟩, hCHcl a' ha' ⟨b.1, hbH⟩ hadj', Subtype.ext rfl⟩
    refine ⟨KG, hKG_le, ?_, hpartG⟩
    rw [isUniformClusterGraph_iff_cluster_and_regular]
    refine ⟨isClusterGraph_iff_adj_trans.mpr fun a b d had hab hbd => by
      obtain ⟨C, haC, _, hCclq, hCcl⟩ := hpartG a
      exact hCclq a haC d (hCcl b (hCcl a haC b hab) d hbd) had, ?_⟩
    intro u w
    have hdeg : ∀ x : {z // z ∈ G.vertices}, KG.degree x = c - 1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨C, hxC, hCcard, hCclq, hCcl⟩ := hpartG x
      have heq : C = insert x (KG.neighborFinset x) := by
        ext z; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hz; by_cases hzx : z = x
          · exact Or.inl hzx
          · exact Or.inr (hCclq x hxC z hz (Ne.symm hzx))
        · rintro (rfl | hxz)
          · exact hxC
          · exact hCcl x hxC z hxz
      rw [heq, Finset.card_insert_of_notMem (by simp)] at hCcard
      omega
    rw [hdeg u, hdeg w]

/-- **Exact Leaf Correctness**: On any `C_4`-free score-`≤ 2` graph `G` with deduplicated vertex
list, `solveLeaf G k = true ↔ HasUCEDSolution G.induced k`. -/
theorem solveLeaf_eq_true_iff {G : Graph} (hnd : G.vertices.Nodup)
    (hc4 : IsC4Free G.induced) (hsc2 : IsScoreAtMostTwo G.induced) (k : ℕ) :
    solveLeaf G k = true ↔ HasUCEDSolution G.induced k := by
  classical
  have hcard : Fintype.card {w // w ∈ G.vertices} = G.vertices.length :=
    card_vertices_eq_length hnd
  have hm : edgeCountNat G = G.induced.edgeFinset.card := edgeCountNat_eq_card_edgeFinset hnd
  unfold solveLeaf
  dsimp only
  by_cases hn0 : G.vertices.length = 0
  · simp only [hn0, beq_self_eq_true, ↓reduceIte, true_iff]
    refine ⟨∅, by simp, by simp, ?_⟩
    rw [isUniformClusterGraph_iff_cluster_and_regular]
    have hemp : IsEmpty {w // w ∈ G.vertices} := Fintype.card_eq_zero_iff.mp (hcard ▸ hn0)
    exact ⟨isClusterGraph_iff_adj_trans.mpr fun u => hemp.elim u, fun u => hemp.elim u⟩
  · have hn_pos : 0 < G.vertices.length := Nat.pos_of_ne_zero hn0
    simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, List.any_eq_true,
      List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    constructor
    · rintro ⟨c, ⟨c', hc', rfl⟩, ⟨hdvd, hcost⟩, hall⟩
      have hc1 : 1 ≤ c' + 1 := by omega
      have hspan : HasSpanningUniformCluster G.induced (c' + 1) := by
        rw [hasSpanningUniformCluster_iff_components]
        intro v hv
        have ⟨hndH, hconnH, hc4H, hsc2H⟩ := comp_properties hc4 hsc2 hv
        exact (compCanTile_eq_true_iff hndH hconnH hc4H hsc2H hc1).mp (hall v hv)
      rcases hspan with ⟨K, hKG, hKuni, hKpart⟩
      let F : Finset (Sym2 {w // w ∈ G.vertices}) := G.induced.edgeFinset \ K.edgeFinset
      have hKsub : K.edgeFinset ⊆ G.induced.edgeFinset := fun e he => by
        induction e using Sym2.ind with
        | _ u v =>
          exact SimpleGraph.mem_edgeFinset.mpr (hKG (SimpleGraph.mem_edgeFinset.mp he))
      have hKdeg : ∀ v : {w // w ∈ G.vertices}, (K.neighborFinset v).card + 1 = c' + 1 := by
        intro v
        obtain ⟨C, hvC, hCcard, hCclq, hCcl⟩ := hKpart v
        have heq : C = insert v (K.neighborFinset v) := by
          ext z; simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          constructor
          · intro hz; by_cases hzv : z = v
            · exact Or.inl hzv
            · exact Or.inr (hCclq v hvC z hz (Ne.symm hzv))
          · rintro (rfl | hvz)
            · exact hvC
            · exact hCcl v hvC z hvz
        rw [heq, Finset.card_insert_of_notMem (by simp)] at hCcard
        omega
      have hKcard := uniformCluster_edgeFinset_card hc1 hKdeg
      rw [hcard] at hKcard
      have hFcard : F.card ≤ k := by
        have hs := Finset.card_sdiff_add_card_eq_card hKsub
        have h1 : 2 * K.edgeFinset.card = G.vertices.length * c' := by simpa using hKcard
        obtain ⟨q, hq⟩ := hdvd
        have hdiv : G.vertices.length / (c' + 1) = q := by
          rw [hq, Nat.mul_div_right _ (by omega)]
        have hKeq : K.edgeFinset.card =
            (G.vertices.length / (c' + 1)) * ((c' + 1) * c' / 2) := by
          rw [hdiv]
          have heven : 2 ∣ (c' + 1) * c' := Nat.even_mul_pred_self (c' + 1) |>.two_dvd
          obtain ⟨t, ht⟩ := heven
          rw [ht, Nat.mul_div_right _ (by omega)]
          have h2 : 2 * K.edgeFinset.card = 2 * (q * t) := by
            have h3 : G.vertices.length * c' = q * ((c' + 1) * c') := by rw [hq]; ring
            rw [h1, h3, ht]; ring
          omega
        rw [hm] at hcost
        have hF_eq : F.card = G.induced.edgeFinset.card - K.edgeFinset.card := by
          dsimp only [F]; omega
        rw [hF_eq, hKeq]
        simpa using hcost
      refine ⟨F, fun e he => SimpleGraph.mem_edgeFinset.mp (Finset.sdiff_subset he), hFcard, ?_⟩
      have hdel_eq : G.induced.deleteEdges (F : Set (Sym2 {w // w ∈ G.vertices})) = K := by
        ext u v
        simp only [SimpleGraph.deleteEdges_adj, F, Finset.coe_sdiff, Set.mem_sdiff,
          Finset.mem_coe, SimpleGraph.mem_edgeFinset]
        exact ⟨fun ⟨hG, hnot⟩ => by by_contra hK; exact hnot ⟨hG, hK⟩,
          fun hK => ⟨hKG hK, fun ⟨_, h⟩ => h hK⟩⟩
      rwa [hdel_eq]
    · rintro ⟨F, hFsub, hFcard, huni⟩
      let K := G.induced.deleteEdges (F : Set (Sym2 {w // w ∈ G.vertices}))
      have hKG : K ≤ G.induced := fun _ _ h => (SimpleGraph.deleteEdges_adj.mp h).1
      obtain ⟨v0⟩ : Nonempty {w // w ∈ G.vertices} := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
      let c := K.degree v0 + 1
      have hcl_reg := isUniformClusterGraph_iff_cluster_and_regular.mp huni
      have hpart : ∀ v : {w // w ∈ G.vertices},
          ∃ C : Finset {w // w ∈ G.vertices}, v ∈ C ∧ C.card = c ∧
          (∀ x ∈ C, ∀ y ∈ C, x ≠ y → K.Adj x y) ∧ (∀ x ∈ C, ∀ y, K.Adj x y → y ∈ C) := by
        intro v
        refine ⟨insert v (K.neighborFinset v), Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree,
            hcl_reg.2 v v0]
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx hy
          rcases hx with rfl | hxv <;> rcases hy with rfl | hyv
          · exact absurd rfl hxy
          · exact hyv
          · exact hxv.symm
          · exact isClusterGraph_iff_adj_trans.mp hcl_reg.1 x v y hxy hxv.symm hyv
        · intro x hx y hxy
          simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hx ⊢
          rcases hx with rfl | hxv
          · exact Or.inr hxy
          · by_cases hyv : y = v
            · exact Or.inl hyv
            · exact Or.inr (isClusterGraph_iff_adj_trans.mp hcl_reg.1 v x y
                (Ne.symm hyv) hxv hxy)
      have hspan : HasSpanningUniformCluster G.induced c := ⟨K, hKG, huni, hpart⟩
      have hdvd : c ∣ G.vertices.length := hcard ▸ hasSpanningUniformCluster_dvd hspan
      have hcle : c ≤ G.vertices.length := Nat.le_of_dvd hn_pos hdvd
      have hc1 : 1 ≤ c := by dsimp only [c]; omega
      refine ⟨c, ⟨c - 1, by omega, by omega⟩, ⟨hdvd, ?_⟩, ?_⟩
      · have hKdeg : ∀ v : {w // w ∈ G.vertices}, (K.neighborFinset v).card + 1 = c := by
          intro v
          rw [SimpleGraph.card_neighborFinset_eq_degree, hcl_reg.2 v v0]
        have hKcard := uniformCluster_edgeFinset_card hc1 hKdeg
        rw [hcard] at hKcard
        obtain ⟨q, hq⟩ := hdvd
        have hdiv : G.vertices.length / c = q := by
          rw [hq, Nat.mul_div_right _ (by omega)]
        have hKeq : K.edgeFinset.card =
            (G.vertices.length / c) * (c * (c - 1) / 2) := by
          rw [hdiv]
          have heven : 2 ∣ c * (c - 1) := Nat.even_mul_pred_self c |>.two_dvd
          obtain ⟨t, ht⟩ := heven
          rw [ht, Nat.mul_div_right _ (by omega)]
          have h2 : 2 * K.edgeFinset.card = 2 * (q * t) := by
            have h3 : G.vertices.length * (c - 1) = q * (c * (c - 1)) := by rw [hq]; ring
            rw [hKcard, h3, ht]; ring
          omega
        have hF_disj : Disjoint F K.edgeFinset := by
          rw [Finset.disjoint_left]; intro e he1 he2
          induction e using Sym2.ind with
          | _ u v =>
            exact (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.mem_edgeFinset.mp he2)).2 he1
        have hF_union : F ∪ K.edgeFinset = G.induced.edgeFinset := by
          ext e
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, K]
            rw [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe]
            constructor
            · rintro (h1 | ⟨h2, _⟩)
              · exact hFsub h1
              · exact h2
            · intro hG
              by_cases hF : s(u, v) ∈ F
              · exact Or.inl hF
              · exact Or.inr ⟨hG, hF⟩
        have htot := Finset.card_union_of_disjoint hF_disj
        rw [hF_union, ← hm, hKeq] at htot
        omega
      · intro v hv
        have ⟨hndH, hconnH, hc4H, hsc2H⟩ := comp_properties hc4 hsc2 hv
        exact (compCanTile_eq_true_iff hndH hconnH hc4H hsc2H hc1).mpr
          (hasSpanningUniformCluster_iff_components.mp hspan v hv)

end Papers.arxiv_2404_10023
