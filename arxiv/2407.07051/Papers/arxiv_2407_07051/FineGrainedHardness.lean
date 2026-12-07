module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ParamHardness
public import Papers.arxiv_2407_07051.DensityHardness
public import Papers.arxiv_2407_07051.SublinearIndSub
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fine-Grained ETH and rETH Lower Bounds: Theorem 3.8 (`thm:hardness-eth`)

This module proves **Theorem 3.8 (`thm:hardness-eth`)** parts (a) and (b) under standard Lean
axioms via fixed-pattern inclusion-exclusion with linear-bit-length rational arithmetic and
Williams–Wang–Williams–Yu random vertex subsampling:

* `hardness_eth_rat`: **Theorem 3.8 (`thm:hardness-eth`)**, part (a), under `ETH`.
* `hardness_eth_mod`: **Theorem 3.8 (`thm:hardness-eth`)**, part (b), under `rETH`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

/-! ### Section 2: Fixed-`H` Inclusion-Exclusion Evaluation with Linear `encRat` Bit-Length -/

section FixedHInclusionExclusion

private def ieTerms (H : EncSimpleGraph) : List (Bool × (List ℕ × List (ℕ × ℕ))) :=
  let k := H.1
  let eH := canonicalEdges H
  (List.range (2 ^ k)).flatMap fun maskX =>
    let pX := popCount k maskX
    let X := (List.range k).filter fun i => maskX.testBit i
    (List.range (2 ^ eH.length)).map fun maskY =>
      let Y := (List.range eH.length).flatMap fun idx =>
        if maskY.testBit idx then [eH.getD idx (0, 0)] else []
      (decide ((pX + popCount eH.length maskY) % 2 = 1), (X, Y))

private def evalIESum {R : Type*} [AddGroup R] (f : Cslib.Complexity.Graph → R)
    (H : EncSimpleGraph) (G : EncColoredGraph) :
    List (Bool × (List ℕ × List (ℕ × ℕ))) → R
  | [] => 0
  | t :: ts =>
    let v := f ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)
    let rest := evalIESum f H G ts
    if t.1 then rest - v else rest + v

private theorem evalIESum_eq_sum {R : Type*} [CommRing R] (f : Cslib.Complexity.Graph → R)
    (H : EncSimpleGraph) (G : EncColoredGraph) (ts : List (Bool × (List ℕ × List (ℕ × ℕ)))) :
    evalIESum f H G ts =
      (ts.map fun t =>
        let v := f ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)
        if t.1 then -v else v).sum := by
  induction ts with
  | nil => simp [evalIESum]
  | cons t ts ih =>
    simp only [evalIESum, List.map_cons, List.sum_cons, ih]
    cases t.1 <;> simp [sub_eq_add_neg, add_comm]

private theorem evalIESum_ieTerms_eq {R : Type*} [CommRing R] {k : ℕ}
    (Φ : GraphInvariant R) (hΦ : Φ.IsKVertex k)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (G : EncColoredGraph) :
    evalIESum (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced)
        (k, encEdgesOfFin H) G (ieTerms (k, encEdgesOfFin H)) =
      Φ.altEnum H * (EncColoredGraph.encColSubCount H G : R) := by
  set Henc : EncSimpleGraph := (k, encEdgesOfFin H)
  have hH_eq : Henc.toSimpleGraph = H := by
    ext u v
    rw [EncSimpleGraph.toSimpleGraph_adj, EncColoredGraph.memEdgeList_eq_true_iff]
    simp only [Henc, mem_encEdgesOfFin_iff]
    constructor
    · rintro ⟨_, ⟨_, _, _, hij⟩ | ⟨_, _, _, hij⟩⟩
      · exact hij
      · exact hij.symm
    · intro huv
      refine ⟨Fin.val_ne_of_ne huv.ne, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt | hgt
      · left; exact ⟨u.2, v.2, hlt, huv⟩
      · right; exact ⟨v.2, u.2, hgt, huv.symm⟩
  have hfold := foldl_signsIE_eq_altEnum_mul_colSubCount Φ Henc G
  rw [hH_eq] at hfold
  have hslice_eq (G₀ : Cslib.Complexity.Graph) :
      (Φ.slice k).indSubCount G₀.induced = Φ.indSubCount G₀.induced := by
    classical
    rw [GraphInvariant.indSubCount_eq_sum_powersetCard (Φ.slice_isKVertex k),
      GraphInvariant.indSubCount_eq_sum_powersetCard hΦ]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcard : Nat.card (S : Set {v : ℕ // v ∈ G₀.vertices}) = k := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact (Finset.mem_powersetCard.mp hS).2
    exact Φ.slice_eval_of_card_eq _ hcard
  have hfold_sum : ∀ (l : List (Bool × R)) (init : R),
      l.foldl (fun acc p => if p.1 then acc - p.2 else acc + p.2) init =
        init + (l.map fun p => if p.1 then -p.2 else p.2).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init; rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      cases a.1 <;> simp [sub_eq_add_neg, add_assoc]
  rw [hfold_sum, zero_add] at hfold
  rw [evalIESum_eq_sum, ← hfold]
  congr 1
  have hzip_flatMap : ∀ (l : List ℕ) (f : ℕ → List Bool) (g : ℕ → List R),
      (∀ a ∈ l, (f a).length = (g a).length) →
      (l.flatMap f).zip (l.flatMap g) = l.flatMap fun a => (f a).zip (g a) := by
    intro l f g hlen; induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons]
      rw [List.zip_append (hlen a List.mem_cons_self),
        ih (fun x hx => hlen x (List.mem_cons_of_mem a hx))]
  have hzip_map_same : ∀ (l : List ℕ) (f : ℕ → Bool) (g : ℕ → R),
      (l.map f).zip (l.map g) = l.map fun a => (f a, g a) := by
    intro l f g; induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  unfold ieTerms
  rw [signsIE_eq_flatMap, queriesIE_eq_flatMap]
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  rw [hzip_flatMap (List.range (2 ^ Henc.1)) _ _ (fun _ _ => by simp)]
  simp only [List.map_flatMap, hzip_map_same, List.map_map, Function.comp_def]
  refine List.flatMap_congr fun a _ => List.map_congr_left fun x _ => ?_
  change (if _ then -Φ.indSubCount _ else Φ.indSubCount _) =
    (if _ then -(Φ.slice k).indSubCount _ else (Φ.slice k).indSubCount _)
  rw [hslice_eq]

private theorem card_subtype_mem_vertices_eq (G₀ : Cslib.Complexity.Graph) :
    Fintype.card {v : ℕ // v ∈ G₀.vertices} = G₀.distinctVertices.length := by
  classical
  rw [Cslib.Complexity.Graph.length_distinctVertices, ← Finset.card_univ]
  refine Finset.card_bij (fun x _ => x.1) (fun x _ => List.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h => Subtype.ext h) (fun y hy => ⟨⟨y, List.mem_toFinset.mp hy⟩,
      Finset.mem_univ _, rfl⟩)

private theorem deleteColorsAndColorEdges_distinctVertices_le (G : EncColoredGraph)
    (k : ℕ) (eH : List (ℕ × ℕ)) (X : List ℕ) (Y : List (ℕ × ℕ)) :
    ((G.restrictToH k eH).deleteColorsAndColorEdges X Y).distinctVertices.length ≤
      G.numVertices := by
  classical
  set G' := G.restrictToH k eH
  have hnd : (G'.coloredVertices.map Prod.fst).Nodup := by
    have hmap : G'.coloredVertices.map Prod.fst =
        G.toGraph.distinctVertices.filter fun v => decide (G.colorOf v < k) := by
      simp [G', EncColoredGraph.restrictToH_coloredVertices, List.map_map, Function.comp_def]
    rw [hmap]
    exact G.toGraph.nodup_distinctVertices.filter _
  have hmem_v (v : ℕ) : v ∈ G'.toGraph.vertices ↔ v ∈ G.toGraph.vertices ∧ G.colorOf v < k := by
    simp [G', EncColoredGraph.toGraph_vertices, EncColoredGraph.restrictToH_coloredVertices,
      List.map_map, Function.comp_def, Cslib.Complexity.Graph.mem_distinctVertices]
  have hcol_lt (v : ℕ) (hv : v ∈ G'.toGraph.vertices) : G'.colorOf v < k := by
    have hv' := (hmem_v v).mp hv
    have hpair : (v, G.colorOf v) ∈ G'.coloredVertices := by
      simp only [G', EncColoredGraph.restrictToH_coloredVertices, List.mem_map, List.mem_filter,
        Cslib.Complexity.Graph.mem_distinctVertices, decide_eq_true_eq]
      exact ⟨v, hv', rfl⟩
    rw [EncColoredGraph.colorOf_eq_of_nodup hnd hpair]
    exact hv'.2
  let Xset : Set (Fin k) := {c | c.1 ∈ X}
  let Yset : Set (Sym2 (Fin k)) :=
    {e | Sym2.lift ⟨fun a b : Fin k => EncColoredGraph.memEdgeList Y a.1 b.1 = true,
      fun a b => by
        simp only [EncColoredGraph.memEdgeList_eq_true_iff, eq_iff_iff]
        exact ⟨fun ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩, fun ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩⟩ e}
  let iso := EncColoredGraph.deleteColorsAndColorEdgesIso G' hcol_lt X Y Xset Yset
    (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)
  let fInj : {v : ℕ // v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k} →
      {v : ℕ // v ∈ G.toGraph.vertices} :=
    fun v => ⟨v.1, ((hmem_v v.1).mp v.2.1).1⟩
  have hfInj : Function.Injective fInj :=
    fun _ _ h => Subtype.ext (by simpa [fInj] using congrArg Subtype.val h)
  let _ : Fintype {v : ℕ // v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k} :=
    Fintype.ofInjective fInj hfInj
  rw [← card_subtype_mem_vertices_eq, EncColoredGraph.numVertices_eq,
    ← card_subtype_mem_vertices_eq]
  calc Fintype.card {v : ℕ // v ∈ (G'.deleteColorsAndColorEdges X Y).vertices}
      = Fintype.card {v : {v : ℕ // v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k} //
          (G'.toColoredGraphFin k).color v ∉ Xset} := Fintype.card_congr iso.toEquiv
    _ ≤ Fintype.card {v : ℕ // v ∈ G'.toGraph.vertices ∧ G'.colorOf v < k} :=
        Fintype.card_subtype_le _
    _ ≤ Fintype.card {v : ℕ // v ∈ G.toGraph.vertices} :=
        Fintype.card_le_of_injective fInj hfInj

private theorem nat_size_le_of_le_mul_two_pow {x A B : ℕ} (hx : x ≤ A * 2 ^ B) :
    x.size ≤ A.size + B := by
  rw [Nat.size_le]
  calc x ≤ A * 2 ^ B := hx
    _ < 2 ^ A.size * 2 ^ B :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self A) (Nat.two_pow_pos B)
    _ = 2 ^ (A.size + B) := (pow_add 2 A.size B).symm

private theorem length_encRat_evalIESum_le {k : ℕ} (Φ : GraphInvariant ℚ) (hΦ : Φ.IsKVertex k) :
    ∃ C_Φ : ℕ, ∀ (H : EncSimpleGraph) (ts : List (Bool × (List ℕ × List (ℕ × ℕ))))
      (G : EncColoredGraph) {A B : ℕ},
      G.numVertices + 1 ≤ A * 2 ^ B →
      (encRat (evalIESum (fun G₀ : Cslib.Complexity.Graph =>
        Φ.indSubCount G₀.induced) H G ts)).length
        ≤ C_Φ * (ts.length.size + A.size + B + 1) := by
  classical
  let D_Φ : ℕ := ∏ F : SimpleGraph (Fin k), (Φ.toFun k F).den
  have hD_pos : 0 < D_Φ := Finset.prod_pos fun F _ => (Φ.toFun k F).pos
  have hD_dvd (F : SimpleGraph (Fin k)) : (Φ.toFun k F).den ∣ D_Φ :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ F)
  let B_Φ : ℕ := ∑ F : SimpleGraph (Fin k),
    (Φ.toFun k F).num.natAbs * (D_Φ / (Φ.toFun k F).den)
  have heval_rep {V : Type} [Fintype V] (G₀ : SimpleGraph V) :
      ∃ z : ℤ, Φ.eval G₀ = (z : ℚ) / D_Φ ∧ z.natAbs ≤ B_Φ := by
    by_cases hV : Fintype.card V = k
    · let e : V ≃ Fin k := Fintype.equivFinOfCardEq hV
      let F : SimpleGraph (Fin k) := G₀.comap e.symm
      have hiso : G₀ ≃g F :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b; change G₀.Adj (e.symm (e a)) (e.symm (e b)) ↔ G₀.Adj a b; simp }
      rw [Φ.eval_congr hiso, Φ.eval_fin]
      set q := Φ.toFun k F
      set m := D_Φ / q.den
      have hqm : q.den * m = D_Φ := Nat.mul_div_cancel' (hD_dvd F)
      refine ⟨q.num * (m : ℤ), ?_, ?_⟩
      · have hm_ne : (m : ℚ) ≠ 0 := by
          have : 0 < m := Nat.div_pos (Nat.le_of_dvd hD_pos (hD_dvd F)) q.pos
          exact Nat.cast_ne_zero.mpr this.ne'
        rw [Int.cast_mul, Int.cast_natCast, ← hqm, Nat.cast_mul, mul_div_mul_right _ _ hm_ne]
        exact (Rat.num_div_den q).symm
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
        dsimp only [B_Φ, m, q]
        exact Finset.single_le_sum
          (f := fun F' : SimpleGraph (Fin k) =>
            (Φ.toFun k F').num.natAbs * (D_Φ / (Φ.toFun k F').den))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ F)
    · let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let F : SimpleGraph (Fin (Fintype.card V)) := G₀.comap e.symm
      have hiso : G₀ ≃g F :=
        { toEquiv := e
          map_rel_iff' := by
            intro a b; change G₀.Adj (e.symm (e a)) (e.symm (e b)) ↔ G₀.Adj a b; simp }
      rw [Φ.eval_congr hiso, Φ.eval_fin, (GraphInvariant.isKVertex_iff.mp hΦ) _ hV F]
      exact ⟨0, by simp, Nat.zero_le _⟩
  have hind_rep (G₀ : Cslib.Complexity.Graph) :
      ∃ z : ℤ, Φ.indSubCount G₀.induced = (z : ℚ) / D_Φ ∧
        z.natAbs ≤ B_Φ * (G₀.distinctVertices.length + 1) ^ k := by
    rw [GraphInvariant.indSubCount_eq_sum_powersetCard hΦ]
    have hVcard : Fintype.card {v : ℕ // v ∈ G₀.vertices} = G₀.distinctVertices.length :=
      card_subtype_mem_vertices_eq G₀
    let zOf (S : Finset {v : ℕ // v ∈ G₀.vertices}) : ℤ :=
      (heval_rep (G₀.induced.induce (S : Set _))).choose
    have hzOf_eq (S : Finset {v : ℕ // v ∈ G₀.vertices}) :
        Φ.eval (G₀.induced.induce (S : Set _)) = (zOf S : ℚ) / D_Φ :=
      (heval_rep (G₀.induced.induce (S : Set _))).choose_spec.1
    have hzOf_le (S : Finset {v : ℕ // v ∈ G₀.vertices}) : (zOf S).natAbs ≤ B_Φ :=
      (heval_rep (G₀.induced.induce (S : Set _))).choose_spec.2
    refine ⟨∑ S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k, zOf S, ?_, ?_⟩
    · rw [Int.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun S _ => hzOf_eq S
    · have h1 : (∑ S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k,
            zOf S).natAbs ≤
          ∑ S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k,
            (zOf S).natAbs :=
        Int.natAbs_sum_le _ _
      have h2 : ∑ S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k,
            (zOf S).natAbs ≤
          ((Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k).card * B_Φ := by
        calc _ ≤ ∑ _S ∈ (Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k, B_Φ :=
              Finset.sum_le_sum fun S _ => hzOf_le S
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      have h3 : ((Finset.univ : Finset {v : ℕ // v ∈ G₀.vertices}).powersetCard k).card ≤
          (G₀.distinctVertices.length + 1) ^ k := by
        rw [Finset.card_powersetCard, Finset.card_univ, hVcard,
          Nat.choose_eq_descFactorial_div_factorial]
        exact (Nat.div_le_self _ _).trans
          ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.le_succ _) k))
      calc _ ≤ _ := h1.trans h2
        _ = B_Φ * _ := Nat.mul_comm _ _
        _ ≤ B_Φ * (G₀.distinctVertices.length + 1) ^ k := Nat.mul_le_mul_left B_Φ h3
  have hsum_rep (H : EncSimpleGraph) (ts : List (Bool × (List ℕ × List (ℕ × ℕ))))
      (G : EncColoredGraph) :
      ∃ z : ℤ, evalIESum (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced) H G ts =
          (z : ℚ) / D_Φ ∧
        z.natAbs ≤ ts.length * (B_Φ * (G.numVertices + 1) ^ k) := by
    induction ts with
    | nil => exact ⟨0, by simp [evalIESum], Nat.zero_le _⟩
    | cons t ts ih =>
      obtain ⟨z1, hz1_eq, hz1_le⟩ :=
        hind_rep ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)
      obtain ⟨z2, hz2_eq, hz2_le⟩ := ih
      have hdv := deleteColorsAndColorEdges_distinctVertices_le G H.1 (canonicalEdges H) t.2.1 t.2.2
      have hz1_le' : z1.natAbs ≤ B_Φ * (G.numVertices + 1) ^ k :=
        hz1_le.trans (Nat.mul_le_mul_left B_Φ (Nat.pow_le_pow_left (by omega) k))
      refine ⟨if t.1 then z2 - z1 else z2 + z1, ?_, ?_⟩
      · simp only [evalIESum, hz1_eq, hz2_eq]
        cases t.1
        · simp [add_div]
        · simp [sub_div]
      · simp only [List.length_cons, Nat.succ_mul]
        cases t.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := Int.natAbs_add_le z2 z1; omega
        · simp only [↓reduceIte]
          have := Int.natAbs_sub_le z2 z1; omega
  refine ⟨2 * (k + 1) + 2 * B_Φ.size + D_Φ.size + 10, fun H ts G {A B} hAB => ?_⟩
  obtain ⟨z, hz_eq, hz_le⟩ := hsum_rep H ts G
  set q := evalIESum (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced) H G ts
  have hdiv : q = Rat.divInt z D_Φ := by
    rw [hz_eq, Rat.divInt_eq_div, Int.cast_natCast]
  have hnum_le : q.num.natAbs ≤ z.natAbs := by
    rw [hdiv]
    exact Rat.natAbs_num_divInt_le z D_Φ (Int.natCast_ne_zero.mpr hD_pos.ne')
  have hden_le : q.den ≤ D_Φ := by
    rw [hdiv]
    simpa only [Int.natAbs_natCast] using
      Rat.den_divInt_le z D_Φ (Int.natCast_ne_zero.mpr hD_pos.ne')
  have hlen := length_encRat_le q (hnum_le.trans hz_le) hden_le
  have hpow_le : (G.numVertices + 1) ^ k ≤ A ^ k * 2 ^ (k * B) := by
    calc (G.numVertices + 1) ^ k ≤ (A * 2 ^ B) ^ k := Nat.pow_le_pow_left hAB k
      _ = A ^ k * 2 ^ (k * B) := by rw [Nat.mul_pow, ← pow_mul, mul_comm B k]
  have hprod_le : ts.length * (B_Φ * (G.numVertices + 1) ^ k) ≤
      (ts.length * B_Φ * A ^ k) * 2 ^ (k * B) := by
    calc ts.length * (B_Φ * (G.numVertices + 1) ^ k)
        ≤ ts.length * (B_Φ * (A ^ k * 2 ^ (k * B))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow_le)
      _ = (ts.length * B_Φ * A ^ k) * 2 ^ (k * B) := by ring
  have hsize_mul (x y : ℕ) : (x * y).size ≤ x.size + y.size := by
    rw [Nat.size_le]
    calc x * y < 2 ^ x.size * 2 ^ y.size := by
          by_cases hx : x = 0
          · subst hx; simp
          · exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)
      _ = 2 ^ (x.size + y.size) := (pow_add 2 _ _).symm
  have hsize_pow (x m : ℕ) : (x ^ m).size ≤ m * x.size + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.succ_mul]
      have := hsize_mul (x ^ m) x
      omega
  have hsize_all : (ts.length * (B_Φ * (G.numVertices + 1) ^ k)).size ≤
      ts.length.size + B_Φ.size + (k * A.size + 1) + k * B := by
    have h1 := nat_size_le_of_le_mul_two_pow hprod_le
    have h2 := hsize_mul (ts.length * B_Φ) (A ^ k)
    have h3 := hsize_mul ts.length B_Φ
    have h4 := hsize_pow A k
    omega
  have h1 : 2 * (ts.length.size + B_Φ.size + (k * A.size + 1) + k * B) + D_Φ.size + 3 ≤
      (2 * (k + 1) + 2 * B_Φ.size + D_Φ.size + 10) * (ts.length.size + A.size + B + 1) := by
    have hB1 : B_Φ.size ≤ B_Φ.size * (ts.length.size + A.size + B + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hD1 : D_Φ.size ≤ D_Φ.size * (ts.length.size + A.size + B + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hkAB : k * (A.size + B) ≤ (k + 1) * (ts.length.size + A.size + B + 1) :=
      Nat.mul_le_mul (Nat.le_succ k) (by omega)
    nlinarith
  omega

/-- Single-query universal-degree composition: for fixed `(H, X, Y)`, mapping `G` to
`(G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges X Y` runs in time
`C * (|enc G| + 1) ^ (d_res * d_del)` where `d_res, d_del ≥ 1` are universal constants. -/
private theorem exists_universal_query_degree :
    ∃ d_q : ℕ, 1 ≤ d_q ∧ ∀ (H : EncSimpleGraph) (X : List ℕ) (Y : List (ℕ × ℕ)),
      ∃ C : ℕ, ComputableInO
        (fun G : EncColoredGraph =>
          (G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges X Y)
        encColoredGraph encGraph
        (fun G => C * ((encColoredGraph G).length + 1) ^ d_q)
        (fun G => C * ((encColoredGraph G).length + 1) ^ d_q) := by
  obtain ⟨dR, _, hRDeg⟩ := EncColoredGraph.computableInPolyTime_restrictToH.exists_degree
  obtain ⟨dD, _, hDDeg⟩ :=
    EncColoredGraph.computableInPolyTime_deleteColorsAndColorEdges.exists_degree
  obtain ⟨lR, hlR⟩ := hRDeg.inO.length_le_time
  set d_q := max (dR * dD) (max dR 1)
  refine ⟨d_q, (le_max_right dR 1).trans (le_max_right _ _), fun H X Y => ?_⟩
  have hconstH := ComputableInO.const (encIn := encColoredGraph)
    (encMid := encPair encNat (encList (encPair encNat encNat))) (H.1, canonicalEdges H)
  have hargR := hconstH.prod (ComputableInO.of_eq fun _ => rfl)
  have hres := hRDeg.inO.comp hargR
  have hconstX := ComputableInO.const (encIn := encColoredGraph) (encMid := encList encNat) X
  have hconstY := ComputableInO.const (encIn := encColoredGraph)
    (encMid := encList (encPair encNat encNat)) Y
  have hdel := hDDeg.inO.comp ((hres.prod hconstX).prod hconstY)
  set cH := (encPair encNat (encList (encPair encNat encNat)) (H.1, canonicalEdges H)).length
  set cX := (encList encNat X).length
  set cY := (encList (encPair encNat encNat) Y).length
  set K1 := 2 * cH + 3
  set K2 := 4 * lR * K1 ^ dR + 4 * lR + 4 * cX + 2 * cY + 10
  set C0 := 20 + K1 ^ dR + K2 ^ dD
  refine ⟨C0, hdel.mono 1 (fun G => ?_) (fun G => ?_)⟩
  all_goals
    dsimp only [Function.comp_apply]
    set L := (encColoredGraph G).length
    have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
    have hLdR : (L + 1) ^ dR ≤ (L + 1) ^ d_q :=
      Nat.pow_le_pow_right hL1 ((le_max_left dR 1).trans (le_max_right _ _))
    have hLdRD : (L + 1) ^ (dR * dD) ≤ (L + 1) ^ d_q :=
      Nat.pow_le_pow_right hL1 (le_max_left _ _)
    have hL_le : L + 1 ≤ (L + 1) ^ d_q :=
      Nat.le_self_pow (by omega : d_q ≠ 0) (L + 1)
    have hargR_len : (encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph
        ((H.1, canonicalEdges H), G)).length + 1 ≤ K1 * (L + 1) := by
      rw [length_encPair]; dsimp only [K1, cH, L]; nlinarith
    have hpowR : ((encPair (encPair encNat (encList (encPair encNat encNat))) encColoredGraph
        ((H.1, canonicalEdges H), G)).length + 1) ^ dR ≤ K1 ^ dR * (L + 1) ^ dR := by
      calc _ ≤ (K1 * (L + 1)) ^ dR := Nat.pow_le_pow_left hargR_len dR
        _ = K1 ^ dR * (L + 1) ^ dR := Nat.mul_pow _ _ _
    have hres_len : (encColoredGraph (G.restrictToH H.1 (canonicalEdges H))).length ≤
        lR * (K1 ^ dR * (L + 1) ^ dR + 1) := by
      have h1 := hlR ((H.1, canonicalEdges H), G)
      exact h1.trans (Nat.mul_le_mul_left lR (by omega))
    have hargD_len : (encPair (encPair encColoredGraph (encList encNat))
        (encList (encPair encNat encNat))
        ((G.restrictToH H.1 (canonicalEdges H), X), Y)).length + 1 ≤ K2 * (L + 1) ^ dR := by
      rw [length_encPair, length_encPair]
      have h1 : 1 ≤ (L + 1) ^ dR := Nat.one_le_pow _ _ hL1
      dsimp only [K2, cX, cY]
      nlinarith
    have hpowD : ((encPair (encPair encColoredGraph (encList encNat))
        (encList (encPair encNat encNat))
        ((G.restrictToH H.1 (canonicalEdges H), X), Y)).length + 1) ^ dD ≤
        K2 ^ dD * (L + 1) ^ (dR * dD) := by
      calc _ ≤ (K2 * (L + 1) ^ dR) ^ dD := Nat.pow_le_pow_left hargD_len dD
        _ = K2 ^ dD * (L + 1) ^ (dR * dD) := by rw [Nat.mul_pow, ← pow_mul]
    have htermR : K1 ^ dR * (L + 1) ^ dR ≤ K1 ^ dR * (L + 1) ^ d_q :=
      Nat.mul_le_mul_left _ hLdR
    have htermD : K2 ^ dD * (L + 1) ^ (dR * dD) ≤ K2 ^ dD * (L + 1) ^ d_q :=
      Nat.mul_le_mul_left _ hLdRD
    rw [one_mul]; dsimp only [C0]
    nlinarith

private theorem computableInO_evalIESum_rat (Φ : GraphInvariant ℚ)
    (H : EncSimpleGraph) {d_q : ℕ} (hdq : 1 ≤ d_q)
    (hq : ∀ (X : List ℕ) (Y : List (ℕ × ℕ)), ∃ C : ℕ, ComputableInO
      (fun G : EncColoredGraph =>
        (G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges X Y)
      encColoredGraph encGraph
      (fun G => C * ((encColoredGraph G).length + 1) ^ d_q)
      (fun G => C * ((encColoredGraph G).length + 1) ^ d_q))
    {tΦ : Cslib.Complexity.Graph → ℕ}
    (hΦO : ComputableInO (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced)
      encGraph encRat tΦ tΦ)
    {C_Φ : ℕ}
    (hC_Φ : ∀ (ts : List (Bool × (List ℕ × List (ℕ × ℕ)))) (G : EncColoredGraph) {A B : ℕ},
      G.numVertices + 1 ≤ A * 2 ^ B →
      (encRat (evalIESum (fun G₀ : Cslib.Complexity.Graph =>
        Φ.indSubCount G₀.induced) H G ts)).length
        ≤ C_Φ * (ts.length.size + A.size + B + 1))
    {dR : ℕ} (hdR_add : ∃ w, ComputableInDegree (fun p : ℚ × ℚ => p.1 + p.2)
      (encPair encRat encRat) encRat dR w)
    (hdR_sub : ∃ w, ComputableInDegree (fun p : ℚ × ℚ => p.1 - p.2)
      (encPair encRat encRat) encRat dR w)
    (ts : List (Bool × (List ℕ × List (ℕ × ℕ)))) :
    ∃ (T S : EncColoredGraph → ℕ) (K : ℕ),
      ComputableInO
        (fun G : EncColoredGraph =>
          evalIESum (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced) H G ts)
        encColoredGraph encRat T S ∧
      ∀ (G : EncColoredGraph) {A B : ℕ}, G.numVertices + 1 ≤ A * 2 ^ B →
        T G ≤ K * (((encColoredGraph G).length + 1) ^ d_q + (A.size + B + 1) ^ dR +
          ∑ t ∈ ts.toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)) := by
  classical
  obtain ⟨_, hAdd⟩ := hdR_add
  obtain ⟨_, hSub⟩ := hdR_sub
  induction ts with
  | nil =>
    refine ⟨fun G => (encColoredGraph G).length, fun G => (encColoredGraph G).length, 1,
      ComputableInO.const (0 : ℚ), fun G {A B} _ => ?_⟩
    dsimp only
    have h1 : (encColoredGraph G).length + 1 ≤ ((encColoredGraph G).length + 1) ^ d_q :=
      Nat.le_self_pow (by omega) _
    omega
  | cons t ts ih =>
    obtain ⟨Tts, Sts, Kts, htsO, hTts⟩ := ih
    obtain ⟨Cq, hqO⟩ := hq t.2.1 t.2.2
    have hvO := hΦO.comp hqO
    set Kbit := 4 * C_Φ * ((ts.length + 1).size + 2) + 4
    set Knew := Kts + Cq + Kbit ^ dR + 4
    have hstep (G : EncColoredGraph) {A B : ℕ} (hAB : G.numVertices + 1 ≤ A * 2 ^ B) :
        Tts G + (Cq * ((encColoredGraph G).length + 1) ^ d_q +
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)) +
        ((encPair encRat encRat
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1) ^ dR ≤
        Knew * (((encColoredGraph G).length + 1) ^ d_q + (A.size + B + 1) ^ dR +
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)) := by
      have hrest_len := hC_Φ ts G hAB
      have hv_len : (encRat (Φ.indSubCount
          ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
          t.2.1 t.2.2).induced)).length ≤ C_Φ * ((1 : ℕ).size + A.size + B + 1) := by
        have h1 := hC_Φ [(false, t.2)] G hAB
        simpa [evalIESum] using h1
      have hpair_len : (encPair encRat encRat
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1 ≤ Kbit * (A.size + B + 1) := by
        rw [length_encPair]
        have h1 : ts.length.size ≤ (ts.length + 1).size := Nat.size_le_size (Nat.le_succ _)
        have h1sz : (1 : ℕ).size = 1 := by decide
        have hle1 : 1 ≤ A.size + B + 1 := Nat.succ_pos _
        have hdist : Kbit * (A.size + B + 1) =
            4 * C_Φ * ((ts.length + 1).size + 2) * (A.size + B + 1) + 4 * (A.size + B + 1) := by
          dsimp only [Kbit]; ring
        have hmul1 : 2 * C_Φ * (ts.length.size + A.size + B + 1) +
            C_Φ * (1 + A.size + B + 1) ≤
            4 * C_Φ * ((ts.length + 1).size + 2) * (A.size + B + 1) := by
          have ha : ts.length.size + A.size + B + 1 ≤
            ((ts.length + 1).size + 2) * (A.size + B + 1) := by
            have : ts.length.size ≤ (ts.length + 1).size * (A.size + B + 1) :=
              h1.trans (Nat.le_mul_of_pos_right _ hle1)
            nlinarith
          have hb : 1 + A.size + B + 1 ≤ ((ts.length + 1).size + 2) * (A.size + B + 1) := by
            nlinarith
          nlinarith
        nlinarith
      have hpow_bit : ((encPair encRat encRat
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1) ^ dR ≤ Kbit ^ dR * (A.size + B + 1) ^ dR := by
        calc _ ≤ (Kbit * (A.size + B + 1)) ^ dR := Nat.pow_le_pow_left hpair_len dR
          _ = Kbit ^ dR * (A.size + B + 1) ^ dR := Nat.mul_pow _ _ _
      have hsum_sub :
          ∑ s ∈ ts.toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) ≤
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) :=
        Finset.sum_le_sum_of_subset (fun x hx => by simp [List.mem_toFinset.mp hx])
      have ht_mem :
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2) ≤
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) :=
        Finset.single_le_sum
          (f := fun s : Bool × (List ℕ × List (ℕ × ℕ)) =>
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2))
          (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr List.mem_cons_self)
      have hTtsG : Tts G ≤
          Kts * (((encColoredGraph G).length + 1) ^ d_q + (A.size + B + 1) ^ dR +
            ∑ s ∈ (t :: ts).toFinset,
              tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)) :=
        (hTts G hAB).trans (Nat.mul_le_mul_left Kts (by omega))
      set S := ((encColoredGraph G).length + 1) ^ d_q + (A.size + B + 1) ^ dR +
        ∑ s ∈ (t :: ts).toFinset,
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)
      have h1 : Cq * ((encColoredGraph G).length + 1) ^ d_q ≤ Cq * S :=
        Nat.mul_le_mul_left Cq (by omega)
      have h2 : Kbit ^ dR * (A.size + B + 1) ^ dR ≤ Kbit ^ dR * S :=
        Nat.mul_le_mul_left (Kbit ^ dR) (by omega)
      dsimp only [Knew]
      simp only [Nat.add_mul]
      omega
    cases ht1 : t.1
    · have hcomb := hAdd.inO.comp (htsO.prod hvO)
      have heq_fn :
          ((fun p : ℚ × ℚ => p.1 + p.2) ∘
            fun G => (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
              Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
                t.2.1 t.2.2).induced)) =
          (fun G => evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G (t :: ts)) := by
        funext G; simp [evalIESum, ht1]
      exact ⟨_, _, Knew, heq_fn ▸ hcomb, fun G {A B} hAB => hstep G hAB⟩
    · have hcomb := hSub.inO.comp (htsO.prod hvO)
      have heq_fn :
          ((fun p : ℚ × ℚ => p.1 - p.2) ∘
            fun G => (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
              Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
                t.2.1 t.2.2).induced)) =
          (fun G => evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G (t :: ts)) := by
        funext G; simp [evalIESum, ht1]
      exact ⟨_, _, Knew, heq_fn ▸ hcomb, fun G {A B} hAB => hstep G hAB⟩

private theorem computableInO_evalIESum_zmod {p : ℕ} [Fact p.Prime]
    (Φ : GraphInvariant (ZMod p)) (H : EncSimpleGraph) {d_q : ℕ} (hdq : 1 ≤ d_q)
    (hq : ∀ (X : List ℕ) (Y : List (ℕ × ℕ)), ∃ C : ℕ, ComputableInO
      (fun G : EncColoredGraph =>
        (G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges X Y)
      encColoredGraph encGraph
      (fun G => C * ((encColoredGraph G).length + 1) ^ d_q)
      (fun G => C * ((encColoredGraph G).length + 1) ^ d_q))
    {tΦ : Cslib.Complexity.Graph → ℕ}
    (hΦO : ComputableInO (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced)
      encGraph (encZMod p) tΦ tΦ)
    {dZ : ℕ} (hdZ_add : ∃ w, ComputableInDegree (fun q : ZMod p × ZMod p => q.1 + q.2)
      (encPair (encZMod p) (encZMod p)) (encZMod p) dZ w)
    (hdZ_sub : ∃ w, ComputableInDegree (fun q : ZMod p × ZMod p => q.1 - q.2)
      (encPair (encZMod p) (encZMod p)) (encZMod p) dZ w)
    (ts : List (Bool × (List ℕ × List (ℕ × ℕ)))) :
    ∃ (T S : EncColoredGraph → ℕ) (K : ℕ),
      ComputableInO
        (fun G : EncColoredGraph =>
          evalIESum (fun G₀ : Cslib.Complexity.Graph => Φ.indSubCount G₀.induced) H G ts)
        encColoredGraph (encZMod p) T S ∧
      ∀ G : EncColoredGraph,
        T G ≤ K * (((encColoredGraph G).length + 1) ^ d_q + 1 +
          ∑ t ∈ ts.toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)) := by
  classical
  obtain ⟨_, hAdd⟩ := hdZ_add
  obtain ⟨_, hSub⟩ := hdZ_sub
  have hz_len (x : ZMod p) : (encZMod p x).length ≤ p + 1 := by
    rw [encZMod_apply, encNat_apply]
    have hlt : x.val < p := x.val_lt
    have hsize : x.val.size ≤ p := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hlt.le
    have hlen := Nat.size_eq_bits_len x.val
    omega
  induction ts with
  | nil =>
    refine ⟨fun G => (encColoredGraph G).length, fun G => (encColoredGraph G).length, 1,
      ComputableInO.const (0 : ZMod p), fun G => ?_⟩
    dsimp only
    have h1 : (encColoredGraph G).length + 1 ≤ ((encColoredGraph G).length + 1) ^ d_q :=
      Nat.le_self_pow (by omega) _
    omega
  | cons t ts ih =>
    obtain ⟨Tts, Sts, Kts, htsO, hTts⟩ := ih
    obtain ⟨Cq, hqO⟩ := hq t.2.1 t.2.2
    have hvO := hΦO.comp hqO
    set Knew := Kts + Cq + (3 * p + 6) ^ dZ + 4
    have hstep (G : EncColoredGraph) :
        Tts G + (Cq * ((encColoredGraph G).length + 1) ^ d_q +
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2)) +
        ((encPair (encZMod p) (encZMod p)
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1) ^ dZ ≤
        Knew * (((encColoredGraph G).length + 1) ^ d_q + 1 +
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)) := by
      have hpair_len : (encPair (encZMod p) (encZMod p)
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1 ≤ 3 * p + 6 := by
        rw [length_encPair]
        dsimp only
        have h1 := hz_len (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts)
        have h2 := hz_len (Φ.indSubCount
          ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
          t.2.1 t.2.2).induced)
        omega
      have hpow : ((encPair (encZMod p) (encZMod p)
          (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
           Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
             t.2.1 t.2.2).induced)).length + 1) ^ dZ ≤ (3 * p + 6) ^ dZ :=
        Nat.pow_le_pow_left hpair_len dZ
      have hsum_sub :
          ∑ s ∈ ts.toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) ≤
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) :=
        Finset.sum_le_sum_of_subset (fun x hx => by simp [List.mem_toFinset.mp hx])
      have ht_mem :
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges t.2.1 t.2.2) ≤
          ∑ s ∈ (t :: ts).toFinset,
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2) :=
        Finset.single_le_sum
          (f := fun s : Bool × (List ℕ × List (ℕ × ℕ)) =>
            tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2))
          (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr List.mem_cons_self)
      have hTtsG : Tts G ≤
          Kts * (((encColoredGraph G).length + 1) ^ d_q + 1 +
            ∑ s ∈ (t :: ts).toFinset,
              tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)) :=
        (hTts G).trans (Nat.mul_le_mul_left Kts (by omega))
      set S := ((encColoredGraph G).length + 1) ^ d_q + 1 +
        ∑ s ∈ (t :: ts).toFinset,
          tΦ ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges s.2.1 s.2.2)
      have h1 : Cq * ((encColoredGraph G).length + 1) ^ d_q ≤ Cq * S :=
        Nat.mul_le_mul_left Cq (by omega)
      have h2 : (3 * p + 6) ^ dZ ≤ (3 * p + 6) ^ dZ * S :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [Knew]
      simp only [Nat.add_mul]
      omega
    cases ht1 : t.1
    · have hcomb := hAdd.inO.comp (htsO.prod hvO)
      have heq_fn :
          ((fun q : ZMod p × ZMod p => q.1 + q.2) ∘
            fun G => (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
              Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
                t.2.1 t.2.2).induced)) =
          (fun G => evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G (t :: ts)) := by
        funext G; simp [evalIESum, ht1]
      exact ⟨_, _, Knew, heq_fn ▸ hcomb, fun G => hstep G⟩
    · have hcomb := hSub.inO.comp (htsO.prod hvO)
      have heq_fn :
          ((fun q : ZMod p × ZMod p => q.1 - q.2) ∘
            fun G => (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G ts,
              Φ.indSubCount ((G.restrictToH H.1 (canonicalEdges H)).deleteColorsAndColorEdges
                t.2.1 t.2.2).induced)) =
          (fun G => evalIESum (fun G₀ => Φ.indSubCount G₀.induced) H G (t :: ts)) := by
        funext G; simp [evalIESum, ht1]
      exact ⟨_, _, Knew, heq_fn ▸ hcomb, fun G => hstep G⟩

end FixedHInclusionExclusion

/-! ### Section 3: Theorem 3.8 (`thm:hardness-eth`), Parts (a) and (b) -/

section Theorem37

private theorem choose_router_of_mul_le {k ℓ : ℕ} (hk : 1 ≤ k)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (hkl : k * ℓ ≤ #H.edgeFinset)
    {α δ : ℝ} {D_prep : ℕ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1 / 200)
    (hα_le2 : α ≤ δ / (1200 * D_prep)) (hD : 1 ≤ D_prep) (hreg2 : 1 / 2 < α * ℓ) :
    ∃ t : ℕ, 3 ≤ t ∧ 33 * t * k < #H.edgeFinset ∧
      ((12 * D_prep : ℝ) / t ≤ δ) ∧ ((12 * (α * ℓ)) / t ≤ δ) := by
  have hℓ_gt : 100 < ℓ := by
    have h1 : (1 / 2 : ℝ) < (1 / 200 : ℝ) * ℓ :=
      lt_of_lt_of_le hreg2 (mul_le_mul_of_nonneg_right hα_le1 (Nat.cast_nonneg ℓ))
    have h2 : (100 : ℝ) < ℓ := by linarith
    exact_mod_cast h2
  have hE_gt : 100 * k < #H.edgeFinset := by
    have : 100 * k < k * ℓ := by nlinarith
    omega
  set t := (#H.edgeFinset - 1) / (33 * k)
  have ht3 : 3 ≤ t := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h33 : 33 * t * k < #H.edgeFinset := by
    have h1 : t * (33 * k) ≤ #H.edgeFinset - 1 := Nat.div_mul_le_self _ _
    have h2 : 33 * t * k = t * (33 * k) := by ring
    omega
  have h44 : #H.edgeFinset ≤ 44 * t * k := by
    have h1 : #H.edgeFinset - 1 < (t + 1) * (33 * k) :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self t)
    have h2 : (t + 1) * (33 * k) ≤ 44 * t * k := by
      have : 33 * (t + 1) ≤ 44 * t := by omega
      calc (t + 1) * (33 * k) = (33 * (t + 1)) * k := by ring
        _ ≤ (44 * t) * k := Nat.mul_le_mul_right k this
        _ = 44 * t * k := by ring
    omega
  have hℓ_le_44t : ℓ ≤ 44 * t := by nlinarith
  have htpos : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hDpos : (0 : ℝ) < D_prep := by exact_mod_cast hD
  have h1200 : 1200 * (D_prep : ℝ) * α ≤ δ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1200 * D_prep)).mp hα_le2
    linarith
  refine ⟨t, ht3, h33, ?_, ?_⟩
  · have ht_gt : (1 : ℝ) / (88 * α) < t := by
      have h1 : (ℓ : ℝ) ≤ 44 * (t : ℝ) := by exact_mod_cast hℓ_le_44t
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h1 : (12 * (D_prep : ℝ)) / t ≤ 12 * (D_prep : ℝ) * (88 * α) := by
      rw [div_le_iff₀ htpos]
      have hm := mul_le_mul_of_nonneg_left ht_gt.le (by positivity : (0 : ℝ) ≤
        12 * D_prep * (88 * α))
      have hsimp : 12 * (D_prep : ℝ) * (88 * α) * (1 / (88 * α)) = 12 * D_prep := by field_simp
      linarith
    linarith [show (0 : ℝ) ≤ 144 * (D_prep : ℝ) * α by positivity]
  · have h1 : (12 * (α * (ℓ : ℝ))) / t ≤ 12 * α * 44 := by
      rw [div_le_iff₀ htpos]
      have hℓR : (ℓ : ℝ) ≤ 44 * (t : ℝ) := by exact_mod_cast hℓ_le_44t
      nlinarith
    have hD1 : (1 : ℝ) ≤ D_prep := by exact_mod_cast hD
    nlinarith

private theorem two_rpow_mul_div_le' {a : ℝ} (ha : 0 ≤ a) {δ : ℝ} {t m : ℕ}
    (hfrac : a / t ≤ δ) :
    (2 : ℝ) ^ (a * (m / t : ℕ)) ≤ (2 : ℝ) ^ (δ * m) := by
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hdiv : ((m / t : ℕ) : ℝ) ≤ (m : ℝ) / t := Nat.cast_div_le
  have h1 := mul_le_mul_of_nonneg_left hdiv ha
  have h2 : a * ((m : ℝ) / t) = (a / t) * (m : ℝ) := by ring
  have h3 := mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg m)
  linarith

private theorem nat_mul_mul_cast_le {a K b c : ℕ} {T1 T2 : ℝ} (h : a ≤ K * b * c)
    (hb : (b : ℝ) ≤ T1) (hc : (c : ℝ) ≤ T2) : (a : ℝ) ≤ (K : ℝ) * (T1 * T2) := by
  have hR : (a : ℝ) ≤ (K : ℝ) * (b : ℝ) * (c : ℝ) := by exact_mod_cast h
  have hm := mul_le_mul_of_nonneg_left
    (mul_le_mul hb hc (Nat.cast_nonneg c) ((Nat.cast_nonneg b).trans hb)) (Nat.cast_nonneg K)
  linarith only [hR, hm, show (K : ℝ) * ((b : ℝ) * (c : ℝ)) = (K : ℝ) * (b : ℝ) * (c : ℝ) by ring]

/-- **Theorem 3.8 (`thm:hardness-eth`), part (a)**: assuming `ETH`, there exist universal constants
`α_ind > 0` and `N₀ ≥ 1` (indeed `N₀ = 1`) such that for all `k, ℓ ≥ 1` with `N₀ ≤ k * ℓ` and every
`k`-vertex graph invariant `Φ : GraphInvariant ℚ` admitting a `k`-vertex graph `H` with
`k * ℓ ≤ |E(H)|` and `Φ↓(H) ≠ 0`, no deterministic multi-tape Turing machine computes
`#IndSub(Φ → G)` in time `O((n + 1)^(α_ind · ℓ))` on `n`-vertex graphs `G`. -/
theorem hardness_eth_rat (hETH : ETH) :
    ∃ α_ind : ℝ, 0 < α_ind ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ → N₀ ≤ k * ℓ →
        ∀ (Φ : GraphInvariant ℚ), Φ.IsKVertex k →
          (∃ H : SimpleGraph (Fin k),
            k * ℓ ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0) →
          ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
              encGraph encRat (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (α_ind * ℓ)) := by
  obtain ⟨d_emb, hd_emb, hemb_all⟩ := exists_degree_embedGraph
  obtain ⟨d_q, hd_q, hq_all⟩ := exists_universal_query_degree
  obtain ⟨δ_det, hδ_pos, hδ_not⟩ := eth_not_decidableInExpTime_threeSATThree hETH
  set D_prep := d_emb * d_q
  have hD_prep : 1 ≤ D_prep := Nat.mul_pos hd_emb hd_q
  set α_ind := min (1 / 200 : ℝ) (δ_det / (1200 * D_prep))
  have hα_pos : 0 < α_ind := lt_min (by norm_num) (by positivity)
  refine ⟨α_ind, hα_pos, 1, le_rfl, fun {k ℓ} hk hℓ _ Φ hΦ ⟨H, hkl, hHne⟩ hComp => ?_⟩
  classical
  by_cases hreg : α_ind * ℓ ≤ 1 / 2
  · exact indSub_not_sublinear_rat hΦ ⟨H, by have : 1 ≤ k * ℓ := Nat.mul_pos hk hℓ; omega, hHne⟩
      hreg hComp
  · push Not at hreg
    obtain ⟨t, ht3, h33, hfrac1, hfrac2⟩ := choose_router_of_mul_le hk H hkl hα_pos
      (min_le_left _ _) (min_le_right _ _) hD_prep hreg
    obtain ⟨r⟩ := exists_linkedRouter (by omega : 1 ≤ t) H h33
    obtain ⟨C_e, e_e, hembO⟩ := hemb_all r
    obtain ⟨l_e, hl_e⟩ := hembO.length_le_time
    obtain ⟨tΦ, cΦ, hΦO, htΦ⟩ := hComp.exists_computableInO
    obtain ⟨C_Φ, hC_Φ⟩ := length_encRat_evalIESum_le Φ hΦ
    obtain ⟨dA, wA, hAddDeg⟩ := ComputableInPolyTime.rat_add.exists_degree
    obtain ⟨dS, wS, hSubDeg⟩ := ComputableInPolyTime.rat_sub.exists_degree
    set dR := max dA dS
    obtain ⟨Tsum, Ssum, Ksum, hsumO, hTsum⟩ :=
      computableInO_evalIESum_rat Φ (k, encEdgesOfFin H) hd_q (hq_all (k, encEdgesOfFin H))
        hΦO (hC_Φ (k, encEdgesOfFin H))
        ⟨wA, hAddDeg.mono (le_max_left _ _) le_rfl⟩ ⟨wS, hSubDeg.mono (le_max_right _ _) le_rfl⟩
        (ieTerms (k, encEdgesOfFin H))
    have hneq_pt : ComputableInPolyTime (fun q : ℚ => !decide (q = 0)) encRat encBool :=
      ComputableInPolyTime.bool_not.comp ComputableInPolyTime.rat_isZero
    obtain ⟨dNz, _, hNzDeg⟩ := hneq_pt.exists_degree
    have hfull := (hNzDeg.inO.comp hsumO).comp hembO
    set Henc : EncSimpleGraph := (k, encEdgesOfFin H)
    have hcorr : ∀ φ : Cslib.Logic.PL.CNF ℕ, φ ∈ ThreeSATThree ↔
        ((fun q : ℚ => !decide (q = 0)) ∘
          (fun G => evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc G (ieTerms Henc)) ∘
          embedGraph r) φ = true := by
      intro φ
      simp only [Function.comp_apply, Bool.not_eq_true', decide_eq_false_iff_not]
      rw [evalIESum_ieTerms_eq Φ hΦ H (embedGraph r φ), embedGraph_correct (by omega : 1 ≤ t) r φ]
      simp only [mul_eq_zero, hHne, false_or, Nat.cast_eq_zero, Nat.pos_iff_ne_zero]
    -- Bound runtime by `O(2^(δ_det * φ.length) * (L + 1)^E)`.
    apply hδ_not
    set E := max (d_q * e_e) (max dR dNz)
    set A0 := k * 2 ^ 16 + 1
    set Msz := (ieTerms Henc).toFinset.card
    set Kq : ℕ := (l_e * C_e + l_e + 1) ^ d_q
    set Kbit : ℕ := C_Φ * ((ieTerms Henc).length.size + A0.size + 13) + 1
    set K0 : ℝ := C_e + Ksum * (Kq + (A0.size + 13) ^ dR +
        Msz * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) + Kbit ^ dNz + 10
    refine ⟨E, ?_⟩
    rw [decidableInTimeO_iff_exists_computableInTimeO]
    refine ⟨_, hcorr, ?_⟩
    refine (ComputableInTimeO.of_computableInO hfull (T := fun φ =>
        K0 * (2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ E)) fun φ => ?_).mono
      ⌈K0⌉₊ (fun φ => ?_) (fun _ => by positivity)
    · set L := (encCNF φ).length
      set m := φ.length
      have hm_le_L : m ≤ L := length_le_length_encList _ φ
      have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
      have hL1R : (1 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hL1
      set Z : ℝ := 2 ^ (δ_det * m) * ((L : ℝ) + 1) ^ E
      have hZ1 : 1 ≤ Z :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
          (one_le_pow₀ hL1R)
      have hPE (a : ℕ) (ha : a ≤ E) : (((L + 1) ^ a : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ E := by
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]; exact pow_le_pow_right₀ hL1R ha
      have hAB : (embedGraph r φ).numVertices + 1 ≤ A0 * 2 ^ (12 * m) := by
        have hnv : (embedGraph r φ).numVertices ≤ k * 2 ^ 16 * 2 ^ (12 * (m / t)) :=
          embedGraph_numVertices_le r φ
        have hdiv : m / t ≤ m := Nat.div_le_self m t
        have h2le : 2 ^ (12 * (m / t)) ≤ 2 ^ (12 * m) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 12 hdiv)
        have h2pos : 1 ≤ 2 ^ (12 * m) := Nat.one_le_two_pow
        have hdist : A0 * 2 ^ (12 * m) = k * 2 ^ 16 * 2 ^ (12 * m) + 2 ^ (12 * m) := by
          dsimp only [A0]; ring
        have hm1 : k * 2 ^ 16 * 2 ^ (12 * (m / t)) ≤ k * 2 ^ 16 * 2 ^ (12 * m) :=
          Nat.mul_le_mul_left _ h2le
        omega
      have h2_demb : ((2 ^ (12 * d_emb * (m / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_det * m) := by
        have hle : (12 * (d_emb : ℝ)) / t ≤ δ_det := by
          have h1 : (d_emb : ℝ) ≤ D_prep := by
            exact_mod_cast Nat.le_mul_of_pos_right d_emb hd_q
          exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hfrac1
        rw [show ((2 ^ (12 * d_emb * (m / t)) : ℕ) : ℝ) =
            (2 : ℝ) ^ ((12 * (d_emb : ℝ)) * ((m / t : ℕ) : ℝ)) by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring]
        exact two_rpow_mul_div_le' (by positivity) hle
      have h2_Dprep : ((2 ^ (12 * D_prep * (m / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_det * m) := by
        rw [show ((2 ^ (12 * D_prep * (m / t)) : ℕ) : ℝ) =
            (2 : ℝ) ^ ((12 * (D_prep : ℝ)) * ((m / t : ℕ) : ℝ)) by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring]
        exact two_rpow_mul_div_le' (by positivity) hfrac1
      have h2_α : (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) ≤ 2 ^ (δ_det * m) :=
        two_rpow_mul_div_le' (by positivity) hfrac2
      -- 1. `embedGraph` time
      have hemb_R : ((C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e : ℕ) : ℝ) ≤ C_e * Z :=
        nat_mul_mul_cast_le le_rfl h2_demb
          (hPE e_e ((Nat.le_mul_of_pos_left e_e hd_q).trans (le_max_left _ _)))
      -- 2. `((encColoredGraph (embedGraph r φ)).length + 1) ^ d_q`
      have hlen_emb : (encColoredGraph (embedGraph r φ)).length + 1 ≤
          (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e := by
        have h1 := hl_e φ
        have hpos : 1 ≤ 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e :=
          Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hL1)
        have hdist : (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e =
            l_e * (C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) +
            (l_e + 1) * (2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) := by ring
        nlinarith
      have hlen_dq_R : ((((encColoredGraph (embedGraph r φ)).length + 1) ^ d_q : ℕ) : ℝ) ≤
          (Kq : ℝ) * Z := by
        have h1 : ((encColoredGraph (embedGraph r φ)).length + 1) ^ d_q ≤
            Kq * 2 ^ (12 * D_prep * (m / t)) * (L + 1) ^ (d_q * e_e) := by
          calc _ ≤ ((l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) ^ d_q :=
                Nat.pow_le_pow_left hlen_emb d_q
            _ = Kq * 2 ^ (12 * D_prep * (m / t)) * (L + 1) ^ (d_q * e_e) := by
                dsimp only [Kq, D_prep]
                rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
                congr 1; · congr 1; · ring
                · rw [mul_comm]
        exact nat_mul_mul_cast_le h1 h2_Dprep (hPE (d_q * e_e) (le_max_left _ _))
      -- 3. `(A0.size + 12 * m + 1) ^ dR`
      have hbit_dR : (((A0.size + 12 * m + 1) ^ dR : ℕ) : ℝ) ≤ ((A0.size + 13) ^ dR : ℕ) * Z := by
        have h1 : (A0.size + 12 * m + 1) ^ dR ≤ (A0.size + 13) ^ dR * (L + 1) ^ dR := by
          have : A0.size + 12 * m + 1 ≤ (A0.size + 13) * (L + 1) := by nlinarith
          calc _ ≤ ((A0.size + 13) * (L + 1)) ^ dR := Nat.pow_le_pow_left this dR
            _ = (A0.size + 13) ^ dR * (L + 1) ^ dR := Nat.mul_pow _ _ _
        have h1R : (((A0.size + 12 * m + 1) ^ dR : ℕ) : ℝ) ≤
            ((A0.size + 13) ^ dR : ℕ) * (((L + 1) ^ dR : ℕ) : ℝ) := by exact_mod_cast h1
        have h2 : (((L + 1) ^ dR : ℕ) : ℝ) ≤ Z :=
          (hPE dR ((le_max_left dR dNz).trans (le_max_right _ _))).trans
            (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
        exact h1R.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
      -- 4. Oracle query sum `∑ s ∈ (ieTerms Henc).toFinset, tΦ (Q_s (embedGraph r φ))`
      have hsum_Φ : ((∑ s ∈ (ieTerms Henc).toFinset,
            tΦ (((embedGraph r φ).restrictToH Henc.1
              (canonicalEdges Henc)).deleteColorsAndColorEdges
              s.2.1 s.2.2) : ℕ) : ℝ) ≤
          (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
        rw [Nat.cast_sum]
        have hterm (s : Bool × (List ℕ × List (ℕ × ℕ))) :
            (tΦ (((embedGraph r φ).restrictToH Henc.1
              (canonicalEdges Henc)).deleteColorsAndColorEdges
              s.2.1 s.2.2) : ℝ) ≤ (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
          set Gq := ((embedGraph r φ).restrictToH Henc.1
            (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2
          have hdv : Gq.distinctVertices.length ≤ (embedGraph r φ).numVertices :=
            deleteColorsAndColorEdges_distinctVertices_le _ _ _ _ _
          have h1 := htΦ Gq
          have h2 : ((Gq.distinctVertices.length : ℝ) + 1) ^ (α_ind * ℓ) ≤
              (((embedGraph r φ).numVertices : ℝ) + 1) ^ (α_ind * ℓ) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hdv 1)
              (by positivity)
          have hnv : (((embedGraph r φ).numVertices : ℝ) + 1) ^ (α_ind * ℓ) ≤
              (A0 : ℝ) ^ (α_ind * ℓ) * (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) := by
            have hA : (embedGraph r φ).numVertices + 1 ≤ A0 * 2 ^ (12 * (m / t)) := by
              have hnv' : (embedGraph r φ).numVertices ≤ k * 2 ^ 16 * 2 ^ (12 * (m / t)) :=
                embedGraph_numVertices_le r φ
              have h2pos : 1 ≤ 2 ^ (12 * (m / t)) := Nat.one_le_two_pow
              have hdist : A0 * 2 ^ (12 * (m / t)) =
                  k * 2 ^ 16 * 2 ^ (12 * (m / t)) + 2 ^ (12 * (m / t)) := by dsimp only [A0]; ring
              omega
            have hAR : ((embedGraph r φ).numVertices : ℝ) + 1 ≤
                (A0 : ℝ) * (2 : ℝ) ^ (12 * (m / t)) := by exact_mod_cast hA
            calc _ ≤ ((A0 : ℝ) * (2 : ℝ) ^ (12 * (m / t))) ^ (α_ind * ℓ) :=
                  Real.rpow_le_rpow (by positivity) hAR (by positivity)
              _ = (A0 : ℝ) ^ (α_ind * ℓ) * ((2 : ℝ) ^ (12 * (m / t))) ^ (α_ind * ℓ) :=
                  Real.mul_rpow (by positivity) (by positivity)
              _ = (A0 : ℝ) ^ (α_ind * ℓ) * (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  congr 2; push_cast; ring
          have h2Z : (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) ≤ Z :=
            h2_α.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1R))
          have hm1 := mul_le_mul_of_nonneg_left (h2.trans (hnv.trans
            (mul_le_mul_of_nonneg_left h2Z (by positivity)))) (Nat.cast_nonneg cΦ)
          have hc1 : (cΦ : ℝ) ≤ cΦ * Z := le_mul_of_one_le_right (Nat.cast_nonneg cΦ) hZ1
          linarith [show (cΦ : ℝ) * ((A0 : ℝ) ^ (α_ind * ℓ) * Z) + (cΦ : ℝ) * Z =
            (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z by ring]
        calc ∑ s ∈ (ieTerms Henc).toFinset, _ ≤
              ∑ _s ∈ (ieTerms Henc).toFinset, (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z :=
            Finset.sum_le_sum fun s _ => hterm s
          _ = (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      -- 5. Final non-zero test `((encRat res).length + 1) ^ dNz`
      have hnz_R : ((((encRat (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
          (embedGraph r φ) (ieTerms Henc))).length + 1) ^ dNz : ℕ) : ℝ) ≤
          (Kbit ^ dNz : ℕ) * Z := by
        have hlen := hC_Φ Henc (ieTerms Henc) (embedGraph r φ) hAB
        have h1 : (encRat (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
            (embedGraph r φ) (ieTerms Henc))).length + 1 ≤ Kbit * (L + 1) := by
          have : (ieTerms Henc).length.size + A0.size + 12 * m + 1 ≤
              ((ieTerms Henc).length.size + A0.size + 13) * (L + 1) := by nlinarith
          dsimp only [Kbit]; nlinarith
        have h2 : ((encRat (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
            (embedGraph r φ) (ieTerms Henc))).length + 1) ^ dNz ≤ Kbit ^ dNz * (L + 1) ^ dNz := by
          calc _ ≤ (Kbit * (L + 1)) ^ dNz := Nat.pow_le_pow_left h1 dNz
            _ = Kbit ^ dNz * (L + 1) ^ dNz := Nat.mul_pow _ _ _
        have h2R : ((((encRat (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
            (embedGraph r φ) (ieTerms Henc))).length + 1) ^ dNz : ℕ) : ℝ) ≤
            (Kbit ^ dNz : ℕ) * (((L + 1) ^ dNz : ℕ) : ℝ) := by exact_mod_cast h2
        have h3 : (((L + 1) ^ dNz : ℕ) : ℝ) ≤ Z :=
          (hPE dNz ((le_max_right dR dNz).trans (le_max_right _ _))).trans
            (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity)))
        exact h2R.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
      have hTsum_R : (Tsum (embedGraph r φ) : ℝ) ≤
          (Ksum : ℝ) * ((Kq : ℝ) + ((A0.size + 13) ^ dR : ℕ) +
            (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z := by
        have h1 : (Tsum (embedGraph r φ) : ℝ) ≤
            (Ksum : ℝ) * (((((encColoredGraph (embedGraph r φ)).length + 1) ^ d_q : ℕ) : ℝ) +
              (((A0.size + 12 * m + 1) ^ dR : ℕ) : ℝ) +
              ((∑ s ∈ (ieTerms Henc).toFinset,
                tΦ (((embedGraph r φ).restrictToH Henc.1
                  (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℕ) : ℝ)) := by
          exact_mod_cast hTsum (embedGraph r φ) hAB
        have h2 := mul_le_mul_of_nonneg_left
          (show (((((encColoredGraph (embedGraph r φ)).length + 1) ^ d_q : ℕ) : ℝ) +
              (((A0.size + 12 * m + 1) ^ dR : ℕ) : ℝ) +
              ((∑ s ∈ (ieTerms Henc).toFinset,
                tΦ (((embedGraph r φ).restrictToH Henc.1
                  (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℕ) : ℝ)) ≤
            ((Kq : ℝ) + ((A0.size + 13) ^ dR : ℕ) +
              (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z by
            linarith only [hlen_dq_R, hbit_dR, hsum_Φ])
          (Nat.cast_nonneg Ksum)
        linarith only [h1, h2]
      rw [Nat.cast_add, Nat.cast_add]
      have hK0_expand : K0 * Z = (C_e : ℝ) * Z +
          (Ksum : ℝ) * ((Kq : ℝ) + ((A0.size + 13) ^ dR : ℕ) +
            (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z +
          ((Kbit ^ dNz : ℕ) : ℝ) * Z + 10 * Z := by
        dsimp only [K0]; push_cast; ring
      have hZ_nn : (0 : ℝ) ≤ 10 * Z := by positivity
      linarith only [hemb_R, hTsum_R, hnz_R, hK0_expand, hZ_nn]
    · have hceil := Nat.le_ceil K0
      have hm := mul_le_mul_of_nonneg_right hceil
        (by positivity : (0 : ℝ) ≤ 2 ^ (δ_det * φ.length) * (((encCNF φ).length : ℝ) + 1) ^ E)
      linarith only [hm, Nat.cast_nonneg (α := ℝ) ⌈K0⌉₊]

/-- **Theorem 3.8 (`thm:hardness-eth`), part (b)**: assuming `rETH`, there exist universal constants
`α_ind > 0` and `N₀ ≥ 1` (indeed `N₀ = 1`) such that for every prime `p`, all `k, ℓ ≥ 1` with
`N₀ ≤ k * ℓ`, and every `k`-vertex graph invariant `Φ : GraphInvariant (ZMod p)` admitting a
`k`-vertex graph `H` with `k * ℓ ≤ |E(H)|` and `Φ↓(H) ≠ 0` in `ZMod p`, no deterministic multi-tape
Turing machine computes `#_p IndSub(Φ → G)` in time `O((n + 1)^(α_ind · ℓ))` on `n`-vertex graphs
`G`. -/
theorem hardness_eth_mod (hRETH : rETH) :
    ∃ α_ind : ℝ, 0 < α_ind ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {p : ℕ} [Fact p.Prime] {k ℓ : ℕ}, 1 ≤ k → 1 ≤ ℓ → N₀ ≤ k * ℓ →
        ∀ (Φ : GraphInvariant (ZMod p)), Φ.IsKVertex k →
          (∃ H : SimpleGraph (Fin k),
            k * ℓ ≤ (by classical exact #H.edgeFinset) ∧ Φ.altEnum H ≠ 0) →
          ¬ ComputableInTimeO (fun G : Cslib.Complexity.Graph => Φ.indSubCount G.induced)
              encGraph (encZMod p)
              (fun G => (G.distinctVertices.length + 1 : ℝ) ^ (α_ind * ℓ)) := by
  obtain ⟨d_emb, hd_emb, hemb_all⟩ := exists_degree_embedGraph
  obtain ⟨d_q, hd_q, hq_all⟩ := exists_universal_query_degree
  obtain ⟨d_iso, _, hisoDeg⟩ := computableInPolyTime_induceByBits.exists_degree
  have hlenV_pt : ComputableInPolyTime (fun G : EncColoredGraph => G.coloredVertices.length)
      encColoredGraph encUnary :=
    (ComputableInPolyTime.length_list (encPair encNat encNat)).comp
      encColoredGraph_coloredVertices_polyTime
  obtain ⟨d_len, _, hlenVDeg⟩ := hlenV_pt.exists_degree
  obtain ⟨δ_rp, hδ_pos, hδ_not⟩ := reth_not_solvesWithErrorInExpTime_threeSATThree hRETH
  set d_iso' := max d_iso 1
  set d_len' := max d_len 1
  set D_prep := d_emb * d_len' * d_iso' * d_q
  have hD_prep : 1 ≤ D_prep :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd_emb (le_max_right d_len 1))
      (le_max_right d_iso 1)) hd_q
  set α_ind := min (1 / 200 : ℝ) (δ_rp / (1200 * D_prep))
  have hα_pos : 0 < α_ind := lt_min (by norm_num) (by positivity)
  refine ⟨α_ind, hα_pos, 1, le_rfl, fun {p} _ {k ℓ} hk hℓ _ Φ hΦ ⟨H, hkl, hHne⟩ hComp => ?_⟩
  classical
  by_cases hreg : α_ind * ℓ ≤ 1 / 2
  · exact modIndSub_not_sublinear hΦ ⟨H, by have : 1 ≤ k * ℓ := Nat.mul_pos hk hℓ; omega, hHne⟩
      hreg hComp
  · push Not at hreg
    obtain ⟨t, ht3, h33, hfrac1, hfrac2⟩ := choose_router_of_mul_le hk H hkl hα_pos
      (min_le_left _ _) (min_le_right _ _) hD_prep hreg
    obtain ⟨r⟩ := exists_linkedRouter (by omega : 1 ≤ t) H h33
    obtain ⟨C_e, e_e, hembO⟩ := hemb_all r
    obtain ⟨l_e, hl_e⟩ := hembO.length_le_time
    obtain ⟨l_iso, hl_iso⟩ := hisoDeg.inO.length_le_time
    obtain ⟨tΦ, cΦ, hΦO, htΦ⟩ := hComp.exists_computableInO
    obtain ⟨dA, wA, hAddDeg⟩ := (computableInPolyTime_zmod_add p).exists_degree
    obtain ⟨dS, wS, hSubDeg⟩ := (computableInPolyTime_zmod_sub p).exists_degree
    set dZ := max dA dS
    set Henc : EncSimpleGraph := (k, encEdgesOfFin H)
    obtain ⟨Tsum, Ssum, Ksum, hsumO, hTsum⟩ :=
      computableInO_evalIESum_zmod Φ Henc hd_q (hq_all Henc) hΦO
        ⟨wA, hAddDeg.mono (le_max_left _ _) le_rfl⟩ ⟨wS, hSubDeg.mono (le_max_right _ _) le_rfl⟩
        (ieTerms Henc)
    have hneq_pt : ComputableInPolyTime (fun x : ZMod p => !decide (x = 0)) (encZMod p) encBool :=
      ComputableInPolyTime.bool_not.comp (computableInPolyTime_zmod_isZero p)
    obtain ⟨dNz, _, hNzDeg⟩ := hneq_pt.exists_degree
    -- Build the one-sided RP solver `(ℓ_rp, V_rp)` for `ThreeSATThree` with yes-error `1 - 2^(-k)`.
    let ℓ_rp (φ : Cslib.Logic.PL.CNF ℕ) : ℕ := (embedGraph r φ).coloredVertices.length
    let V_rp (pw : Cslib.Logic.PL.CNF ℕ × List Bool) : Bool :=
      !decide (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
        (induceByBits (embedGraph r pw.1) pw.2) (ieTerms Henc) = 0)
    have hℓO := hlenVDeg.inO.comp hembO
    have hindO := hisoDeg.inO.comp
      ((hembO.comp (ComputableInO.fst encCNF encBits)).prod (ComputableInO.snd encCNF encBits))
    have hVO := (hNzDeg.inO.comp hsumO).comp hindO
    have hε0 : 0 ≤ (1 - 1 / (2 : ℝ) ^ k) := by
      have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have : 1 / (2 : ℝ) ^ k ≤ 1 := div_le_one_of_le₀ h2k (by positivity)
      linarith
    have hε1 : (1 - 1 / (2 : ℝ) ^ k) < 1 := by
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
      linarith
    have hε_pos : 0 < (1 - 1 / (2 : ℝ) ^ k) := by
      have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have : 1 / (2 : ℝ) ^ k ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2k
      linarith
    have h1RP : SolvesWithErrorInExpTime (PromiseProblem.ofSet ThreeSATThree) encCNF
        (ErrorModel.oneSidedRP (1 - 1 / (2 : ℝ) ^ k) hε0 hε1) List.length δ_rp := by
      set E := max (d_q * d_iso' * e_e) (max (d_len' * e_e) 1)
      set A0 := k * 2 ^ 16 + 1
      set Msz := (ieTerms Henc).toFinset.card
      set Klen := (l_e * C_e + l_e + 1) ^ d_len'
      set Kpair := 2 * (l_e * C_e + l_e) + A0 + 5
      set Kiso := Kpair ^ d_iso'
      set Kq := (l_iso * Kiso + l_iso + 1) ^ d_q
      set K0 : ℝ := 10 + 4 * C_e + 4 * A0 + Klen + Kiso +
        Ksum * (Kq + 1 + Msz * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) + (p + 2) ^ dNz
      refine ⟨E, ℓ_rp, V_rp, _, _, _, _, ⌈K0⌉₊, hℓO, hVO, fun φ w hw => ?_, fun φ hφ => ?_,
        fun φ hφ => ?_⟩
      · -- Runtime bound when `w.length = ℓ_rp φ`.
        set L := (encCNF φ).length
        set m := φ.length
        have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
        have hL1R : (1 : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast hL1
        set Z : ℝ := 2 ^ (δ_rp * m) * ((L : ℝ) + 1) ^ E
        have hZ1 : 1 ≤ Z :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by positivity))
            (one_le_pow₀ hL1R)
        have hPE (a : ℕ) (ha : a ≤ E) : (((L + 1) ^ a : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ E := by
          rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]; exact pow_le_pow_right₀ hL1R ha
        have h2_le (d : ℕ) (hd : d ≤ D_prep) :
            ((2 ^ (12 * d * (m / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_rp * m) := by
          have hfrac : (12 * (d : ℝ)) / t ≤ δ_rp := by
            have hdR : (d : ℝ) ≤ D_prep := by exact_mod_cast hd
            exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans hfrac1
          rw [show ((2 ^ (12 * d * (m / t)) : ℕ) : ℝ) =
              (2 : ℝ) ^ ((12 * (d : ℝ)) * ((m / t : ℕ) : ℝ)) by
            rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]; congr 1; push_cast; ring]
          exact two_rpow_mul_div_le' (by positivity) hfrac
        have h2_α : (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) ≤ 2 ^ (δ_rp * m) :=
          two_rpow_mul_div_le' (by positivity) hfrac2
        have h1_le_D : 1 ≤ D_prep := hD_prep
        have hd_len1 : 1 ≤ d_len' := le_max_right d_len 1
        have hd_iso1 : 1 ≤ d_iso' := le_max_right d_iso 1
        have hd_emb_le : d_emb ≤ D_prep := by
          have h1 : 1 ≤ d_len' * d_iso' * d_q :=
            Nat.mul_pos (Nat.mul_pos hd_len1 hd_iso1) hd_q
          calc d_emb ≤ d_emb * (d_len' * d_iso' * d_q) := Nat.le_mul_of_pos_right _ h1
            _ = D_prep := by dsimp only [D_prep]; ring
        have hd_len_le : d_emb * d_len' ≤ D_prep := by
          have h1 : 1 ≤ d_iso' * d_q := Nat.mul_pos hd_iso1 hd_q
          calc d_emb * d_len' ≤ (d_emb * d_len') * (d_iso' * d_q) := Nat.le_mul_of_pos_right _ h1
            _ = D_prep := by dsimp only [D_prep]; ring
        have hd_iso_le : d_emb * d_iso' ≤ D_prep := by
          have h1 : 1 ≤ d_len' * d_q := Nat.mul_pos hd_len1 hd_q
          calc d_emb * d_iso' ≤ (d_emb * d_iso') * (d_len' * d_q) := Nat.le_mul_of_pos_right _ h1
            _ = D_prep := by dsimp only [D_prep]; ring
        have hd_isoq_le : d_emb * d_iso' * d_q ≤ D_prep := by
          calc d_emb * d_iso' * d_q ≤ (d_emb * d_iso' * d_q) * d_len' :=
                Nat.le_mul_of_pos_right _ hd_len1
            _ = D_prep := by dsimp only [D_prep]; ring
        -- `w.length = ℓ_rp φ = (embedGraph r φ).numVertices ≤ A0 * 2^(12 * (m / t))`
        have hℓ_eq_nv : ℓ_rp φ = (embedGraph r φ).numVertices := by
          rw [EncColoredGraph.numVertices_eq, Cslib.Complexity.Graph.length_distinctVertices,
            EncColoredGraph.toGraph_vertices,
            List.toFinset_card_of_nodup (embedGraph_nodup_vertices r φ), List.length_map]
        have hw_nat : w.length ≤ A0 * 2 ^ (12 * (m / t)) := by
          rw [hw, hℓ_eq_nv]
          calc (embedGraph r φ).numVertices ≤ k * 2 ^ 16 * 2 ^ (12 * (m / t)) :=
                embedGraph_numVertices_le r φ
            _ ≤ A0 * 2 ^ (12 * (m / t)) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        have hw_R : (w.length : ℝ) ≤ (A0 : ℝ) * Z := by
          have h1 : (w.length : ℝ) ≤ (A0 : ℝ) * ((2 ^ (12 * (m / t)) : ℕ) : ℝ) := by
            exact_mod_cast hw_nat
          have h2 : ((2 ^ (12 * (m / t)) : ℕ) : ℝ) ≤ 2 ^ (δ_rp * m) := by
            simpa only [mul_one] using h2_le 1 h1_le_D
          exact h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1R)))
            (Nat.cast_nonneg A0))
        have hL_R : (L : ℝ) ≤ Z := by
          have h1 : (L : ℝ) ≤ (((L + 1) ^ 1 : ℕ) : ℝ) := by push_cast; linarith only
          have h2 : (((L + 1) ^ 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ E :=
            hPE 1 ((le_max_right _ 1).trans (le_max_right _ _))
          have h3 : ((L : ℝ) + 1) ^ E ≤ Z :=
            le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (by positivity))
          exact h1.trans (h2.trans h3)
        have hpair_φw : ((encPair encCNF encBits (φ, w)).length : ℝ) ≤ (3 + A0 : ℕ) * Z := by
          rw [length_encPair, encBits_apply]
          change ((2 * L + 1 + w.length : ℕ) : ℝ) ≤ _
          push_cast; linarith only [hL_R, hw_R, hZ1]
        have hemb_R : ((C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e : ℕ) : ℝ) ≤ C_e * Z :=
          nat_mul_mul_cast_le le_rfl (h2_le d_emb hd_emb_le)
            (hPE e_e ((Nat.le_mul_of_pos_left e_e hd_len1).trans
              ((le_max_left _ _).trans (le_max_right _ _))))
        have hlen_emb : (encColoredGraph (embedGraph r φ)).length + 1 ≤
            (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e := by
          have h1 : (encColoredGraph (embedGraph r φ)).length ≤
              l_e * (C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e + 1) := hl_e φ
          have hpos : 1 ≤ 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hL1)
          have hdist : (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e =
              l_e * (C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) +
              (l_e + 1) * (2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) := by ring
          nlinarith only [h1, hpos, hdist]
        -- `((encColoredGraph (embedGraph r φ)).length + 1) ^ d_len`
        have hdlen_R : ((((encColoredGraph (embedGraph r φ)).length + 1) ^ d_len : ℕ) : ℝ) ≤
            (Klen : ℝ) * Z := by
          have h1 : ((encColoredGraph (embedGraph r φ)).length + 1) ^ d_len ≤
              Klen * 2 ^ (12 * (d_emb * d_len') * (m / t)) * (L + 1) ^ (d_len' * e_e) := by
            calc _ ≤ ((encColoredGraph (embedGraph r φ)).length + 1) ^ d_len' :=
                  Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
              _ ≤ ((l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) ^ d_len' :=
                  Nat.pow_le_pow_left hlen_emb d_len'
              _ = Klen * 2 ^ (12 * (d_emb * d_len') * (m / t)) * (L + 1) ^ (d_len' * e_e) := by
                  dsimp only [Klen]
                  rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
                  congr 1; · congr 1; · ring
                  · rw [mul_comm]
          exact nat_mul_mul_cast_le h1 (h2_le (d_emb * d_len') hd_len_le)
            (hPE (d_len' * e_e) ((le_max_left _ _).trans (le_max_right _ _)))
        -- `((encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1) ^ d_iso`
        have hpair_Gw : (encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1 ≤
            Kpair * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e := by
          rw [length_encPair, encBits_apply]
          dsimp only
          have h2_1 : 2 ^ (12 * (m / t)) ≤ 2 ^ (12 * d_emb * (m / t)) :=
            Nat.pow_le_pow_right (by decide) (by
              have : 12 * (m / t) ≤ 12 * (m / t) * d_emb := Nat.le_mul_of_pos_right _ hd_emb
              linarith only [this, show 12 * (m / t) * d_emb = 12 * d_emb * (m / t) by ring])
          have hw2 : w.length ≤ A0 * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e :=
            hw_nat.trans ((Nat.mul_le_mul_left A0 h2_1).trans
              (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hL1)))
          have hpos : 1 ≤ 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e :=
            Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hL1)
          have hdist : Kpair * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e =
              2 * ((l_e * C_e + l_e) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) +
              A0 * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e +
              5 * (2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) := by dsimp only [Kpair]; ring
          have hle_e : (encColoredGraph (embedGraph r φ)).length ≤
              (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e := by omega
          have hdist2 : (l_e * C_e + l_e + 1) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e =
              (l_e * C_e + l_e) * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e +
              2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e := by ring
          omega
        have hiso_pow_nat : ((encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1) ^
              d_iso ≤
            Kiso * 2 ^ (12 * (d_emb * d_iso') * (m / t)) * (L + 1) ^ (d_iso' * e_e) := by
          calc _ ≤ ((encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1) ^ d_iso' :=
                Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
            _ ≤ (Kpair * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) ^ d_iso' :=
                Nat.pow_le_pow_left hpair_Gw d_iso'
            _ = Kiso * 2 ^ (12 * (d_emb * d_iso') * (m / t)) * (L + 1) ^ (d_iso' * e_e) := by
                dsimp only [Kiso]
                rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
                congr 1; · congr 1; · ring
                · rw [mul_comm]
        have hiso_R : ((((encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1) ^
            d_iso : ℕ) : ℝ) ≤ (Kiso : ℝ) * Z :=
          nat_mul_mul_cast_le hiso_pow_nat (h2_le (d_emb * d_iso') hd_iso_le)
            (hPE _ ((Nat.le_mul_of_pos_left _ hd_q).trans
              (by rw [← mul_assoc]; exact le_max_left _ _)))
        -- `((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^ d_q`
        have hGw_dq_R : ((((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^
            d_q : ℕ) : ℝ) ≤ (Kq : ℝ) * Z := by
          have hlen_Gw : (encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1 ≤
              (l_iso * Kiso + l_iso + 1) * 2 ^ (12 * (d_emb * d_iso') * (m / t)) *
                (L + 1) ^ (d_iso' * e_e) := by
            have h1 := hl_iso (embedGraph r φ, w)
            have hpos : 1 ≤ 2 ^ (12 * (d_emb * d_iso') * (m / t)) * (L + 1) ^ (d_iso' * e_e) :=
              Nat.mul_pos Nat.one_le_two_pow (Nat.one_le_pow _ _ hL1)
            have hdist : (l_iso * Kiso + l_iso + 1) * 2 ^ (12 * (d_emb * d_iso') * (m / t)) *
                (L + 1) ^ (d_iso' * e_e) =
                l_iso * (Kiso * 2 ^ (12 * (d_emb * d_iso') * (m / t)) * (L + 1) ^ (d_iso' * e_e)) +
                (l_iso + 1) * (2 ^ (12 * (d_emb * d_iso') * (m / t)) * (L +
                  1) ^ (d_iso' * e_e)) := by
              ring
            nlinarith only [h1, hiso_pow_nat, hpos, hdist]
          have hpow_Gw : ((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^ d_q ≤
              Kq * 2 ^ (12 * (d_emb * d_iso' * d_q) * (m / t)) * (L +
                1) ^ (d_q * d_iso' * e_e) := by
            calc _ ≤ ((l_iso * Kiso + l_iso + 1) * 2 ^ (12 * (d_emb * d_iso') * (m / t)) *
                  (L + 1) ^ (d_iso' * e_e)) ^ d_q := Nat.pow_le_pow_left hlen_Gw d_q
              _ = Kq * 2 ^ (12 * (d_emb * d_iso' * d_q) * (m / t)) *
                  (L + 1) ^ (d_q * d_iso' * e_e) := by
                  dsimp only [Kq]
                  rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
                  congr 1; · congr 1; · ring
                  · ring
          have h1R : ((((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^
              d_q : ℕ) : ℝ) ≤
              (Kq : ℝ) * ((2 ^ (12 * (d_emb * d_iso' * d_q) * (m / t)) : ℕ) : ℝ) *
                (((L + 1) ^ (d_q * d_iso' * e_e) : ℕ) : ℝ) := by exact_mod_cast hpow_Gw
          have hm := mul_le_mul (h2_le (d_emb * d_iso' * d_q) hd_isoq_le)
            (hPE _ (le_max_left _ _)) (by positivity) (by positivity)
          have hm2 := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg Kq)
          linarith only [h1R, hm2,
            show (Kq : ℝ) * (((2 ^ (12 * (d_emb * d_iso' * d_q) * (m / t)) : ℕ) : ℝ) *
              (((L + 1) ^ (d_q * d_iso' * e_e) : ℕ) : ℝ)) =
              (Kq : ℝ) * ((2 ^ (12 * (d_emb * d_iso' * d_q) * (m / t)) : ℕ) : ℝ) *
                (((L + 1) ^ (d_q * d_iso' * e_e) : ℕ) : ℝ) by ring]
        -- Oracle query sum on `induceByBits (embedGraph r φ) w`
        have hsum_Φ : ((∑ s ∈ (ieTerms Henc).toFinset,
              tΦ (((induceByBits (embedGraph r φ) w).restrictToH Henc.1
                (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℕ) : ℝ) ≤
            (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
          rw [Nat.cast_sum]
          have hterm (s : Bool × (List ℕ × List (ℕ × ℕ))) :
              (tΦ (((induceByBits (embedGraph r φ) w).restrictToH Henc.1
                (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℝ) ≤
              (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
            set Gq := ((induceByBits (embedGraph r φ) w).restrictToH Henc.1
              (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2
            have hdv : Gq.distinctVertices.length ≤ (embedGraph r φ).numVertices :=
              (deleteColorsAndColorEdges_distinctVertices_le _ _ _ _ _).trans
                (induceByBits_numVertices_le _ _)
            have h1 := htΦ Gq
            have h2 : ((Gq.distinctVertices.length : ℝ) + 1) ^ (α_ind * ℓ) ≤
                (((embedGraph r φ).numVertices : ℝ) + 1) ^ (α_ind * ℓ) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.add_le_add_right hdv 1)
                (by positivity)
            have hnv : (((embedGraph r φ).numVertices : ℝ) + 1) ^ (α_ind * ℓ) ≤
                (A0 : ℝ) ^ (α_ind * ℓ) * (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) := by
              have hA : (embedGraph r φ).numVertices + 1 ≤ A0 * 2 ^ (12 * (m / t)) := by
                have hnv' : (embedGraph r φ).numVertices ≤ k * 2 ^ 16 * 2 ^ (12 * (m / t)) :=
                  embedGraph_numVertices_le r φ
                have h2pos : 1 ≤ 2 ^ (12 * (m / t)) := Nat.one_le_two_pow
                have hdist : A0 * 2 ^ (12 * (m / t)) =
                    k * 2 ^ 16 * 2 ^ (12 * (m / t)) + 2 ^ (12 * (m / t)) := by dsimp only [A0]; ring
                omega
              have hAR : ((embedGraph r φ).numVertices : ℝ) + 1 ≤
                  (A0 : ℝ) * (2 : ℝ) ^ (12 * (m / t)) := by exact_mod_cast hA
              calc _ ≤ ((A0 : ℝ) * (2 : ℝ) ^ (12 * (m / t))) ^ (α_ind * ℓ) :=
                    Real.rpow_le_rpow (by positivity) hAR (by positivity)
                _ = (A0 : ℝ) ^ (α_ind * ℓ) * ((2 : ℝ) ^ (12 * (m / t))) ^ (α_ind * ℓ) :=
                    Real.mul_rpow (by positivity) (by positivity)
                _ = (A0 : ℝ) ^ (α_ind * ℓ) * (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                    congr 2; push_cast; ring
            have h2Z : (2 : ℝ) ^ (12 * (α_ind * ℓ) * ((m / t : ℕ) : ℝ)) ≤ Z :=
              h2_α.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL1R))
            have hm1 := mul_le_mul_of_nonneg_left (h2.trans (hnv.trans
              (mul_le_mul_of_nonneg_left h2Z (by positivity)))) (Nat.cast_nonneg cΦ)
            have hc1 : (cΦ : ℝ) ≤ cΦ * Z := le_mul_of_one_le_right (Nat.cast_nonneg cΦ) hZ1
            linarith only [h1, hm1, hc1, show (cΦ : ℝ) * ((A0 : ℝ) ^ (α_ind * ℓ) * Z) +
              (cΦ : ℝ) * Z =
              (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z by ring]
          calc ∑ s ∈ (ieTerms Henc).toFinset, _ ≤
                ∑ _s ∈ (ieTerms Henc).toFinset, (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z :=
              Finset.sum_le_sum fun s _ => hterm s
            _ = (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ) * Z := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have hTsum_R : (Tsum (induceByBits (embedGraph r φ) w) : ℝ) ≤
            (Ksum : ℝ) * ((Kq : ℝ) + 1 +
              (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z := by
          have h1 : (Tsum (induceByBits (embedGraph r φ) w) : ℝ) ≤
              (Ksum : ℝ) * (((((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^
                  d_q : ℕ) : ℝ) + 1 +
                ((∑ s ∈ (ieTerms Henc).toFinset,
                  tΦ (((induceByBits (embedGraph r φ) w).restrictToH Henc.1
                    (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℕ) : ℝ)) := by
            exact_mod_cast hTsum (induceByBits (embedGraph r φ) w)
          have h2 := mul_le_mul_of_nonneg_left
            (show (((((encColoredGraph (induceByBits (embedGraph r φ) w)).length + 1) ^
                  d_q : ℕ) : ℝ) + 1 +
                ((∑ s ∈ (ieTerms Henc).toFinset,
                  tΦ (((induceByBits (embedGraph r φ) w).restrictToH Henc.1
                    (canonicalEdges Henc)).deleteColorsAndColorEdges s.2.1 s.2.2) : ℕ) : ℝ)) ≤
              ((Kq : ℝ) + 1 + (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z by
              linarith only [hGw_dq_R, hZ1, hsum_Φ])
            (Nat.cast_nonneg Ksum)
          linarith only [h1, h2]
        have hnz_R : ((((encZMod p (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
            (induceByBits (embedGraph r φ) w) (ieTerms Henc))).length + 1) ^ dNz : ℕ) : ℝ) ≤
            ((p + 2) ^ dNz : ℕ) * Z := by
          set val := evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
            (induceByBits (embedGraph r φ) w) (ieTerms Henc)
          have hzlen : (encZMod p val).length ≤ p + 1 := by
            rw [encZMod_apply, encNat_apply]
            have hlt := ZMod.val_lt val
            have hsize : val.val.size ≤ p := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hlt.le
            have hlen := Nat.size_eq_bits_len val.val
            omega
          have h1 : (((encZMod p val).length + 1) ^ dNz : ℕ) ≤ (p + 2) ^ dNz :=
            Nat.pow_le_pow_left (by omega) dNz
          have h1R : ((((encZMod p val).length + 1) ^ dNz : ℕ) : ℝ) ≤ ((p + 2) ^ dNz : ℕ) := by
            exact_mod_cast h1
          exact h1R.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hZ1)
        have hceil := mul_le_mul_of_nonneg_right (Nat.le_ceil K0) (by positivity : (0 : ℝ) ≤ Z)
        have hK0_expand : K0 * Z = 10 * Z + 4 * (C_e : ℝ) * Z + 4 * (A0 : ℝ) * Z +
            (Klen : ℝ) * Z + (Kiso : ℝ) * Z +
            (Ksum : ℝ) * ((Kq : ℝ) + 1 +
              (Msz : ℝ) * (cΦ * ((A0 : ℝ) ^ (α_ind * ℓ)) + cΦ)) * Z +
            ((p + 2) ^ dNz : ℕ) * Z := by dsimp only [K0]; push_cast; ring
        have hnn1 : (0 : ℝ) ≤ (C_e : ℝ) * Z := by positivity
        have hnn2 : (0 : ℝ) ≤ (A0 : ℝ) * Z := by positivity
        have hnn3 : (0 : ℝ) ≤ (⌈K0⌉₊ : ℝ) := Nat.cast_nonneg _
        change (L : ℝ) + ((C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e +
              ((encColoredGraph (embedGraph r φ)).length + 1) ^ d_len : ℕ) : ℝ) +
            ((((encPair encCNF encBits (φ, w)).length +
                  C_e * 2 ^ (12 * d_emb * (m / t)) * (L + 1) ^ e_e) +
                (encPair encCNF encBits (φ, w)).length +
                ((encPair encColoredGraph encBits (embedGraph r φ, w)).length + 1) ^ d_iso +
              (Tsum (induceByBits (embedGraph r φ) w) +
                ((encZMod p (evalIESum (fun G₀ => Φ.indSubCount G₀.induced) Henc
                  (induceByBits (embedGraph r φ) w) (ieTerms Henc))).length + 1) ^ dNz) :
              ℕ) : ℝ) ≤ (⌈K0⌉₊ : ℝ) * Z + (⌈K0⌉₊ : ℝ)
        simp only [Nat.cast_add]
        have hpair_φw' : ((encPair encCNF encBits (φ, w)).length : ℝ) ≤ 3 * Z + (A0 : ℝ) * Z := by
          have := hpair_φw; push_cast at this; linarith only [this]
        linarith only [hL_R, hemb_R, hdlen_R, hpair_φw', hiso_R, hTsum_R, hnz_R, hceil, hK0_expand,
          hZ1, hnn1, hnn2, hnn3]
      · -- Yes-instances (`φ ∈ ThreeSATThree`): rejection fraction `≤ 1 - 2^(-k)`.
        have hpos : 0 < EncColoredGraph.encColSubCount H (embedGraph r φ) :=
          (embedGraph_correct (by omega : 1 ≤ t) r φ).mp hφ
        obtain ⟨hk_le, hcard⟩ :=
          card_induceByBits_mod_ne_zero_ge (p := p) H (embedGraph_nodup_vertices r φ) hpos
        have hacc_eq : acceptCount V_rp φ (ℓ_rp φ) =
            (Finset.univ.filter fun x : Fin (ℓ_rp φ) → Bool =>
              (EncColoredGraph.encColSubCount H (induceByBits (embedGraph r φ) (List.ofFn x)) :
                ZMod p) ≠ 0).card := by
          rw [acceptCount]
          refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
          simp only [V_rp, Bool.not_eq_true', decide_eq_false_iff_not]
          rw [evalIESum_ieTerms_eq Φ hΦ H (induceByBits (embedGraph r φ) (List.ofFn x))]
          refine not_congr ⟨fun h => ?_, fun h => by rw [h, mul_zero]⟩
          set c : ZMod p :=
            (EncColoredGraph.encColSubCount H (induceByBits (embedGraph r φ) (List.ofFn x)) :
              ZMod p)
          have hdvd : p ∣ (Φ.altEnum H).val * c.val := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
              ZMod.natCast_zmod_val]
            exact h
          rcases (Fact.out : p.Prime).dvd_mul.mp hdvd with h1 | h2
          · exfalso; apply hHne
            rw [← ZMod.natCast_zmod_val (Φ.altEnum H)]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr h1
          · rw [← ZMod.natCast_zmod_val c]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr h2
        have hsum := acceptCount_add_acceptCount_not V_rp φ (ℓ_rp φ)
        have h2pow : (2 : ℝ) ^ (ℓ_rp φ - k) = (1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (ℓ_rp φ) := by
          have h1 : (2 : ℝ) ^ (ℓ_rp φ - k) * (2 : ℝ) ^ k = (2 : ℝ) ^ (ℓ_rp φ) := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k_ne]
          exact h1
        have hcardR : (2 : ℝ) ^ (ℓ_rp φ - k) ≤ (acceptCount V_rp φ (ℓ_rp φ) : ℝ) := by
          rw [hacc_eq]; exact_mod_cast hcard
        have hsumR : (acceptCount V_rp φ (ℓ_rp φ) : ℝ) +
            (acceptCount (fun q => !V_rp q) φ (ℓ_rp φ) : ℝ) = (2 : ℝ) ^ (ℓ_rp φ) := by
          exact_mod_cast hsum
        simp only [ErrorModel.oneSidedRP]
        linarith only [h2pow, hcardR, hsumR]
      · -- No-instances (`φ ∉ ThreeSATThree`): zero false positives.
        have hzero : EncColoredGraph.encColSubCount H (embedGraph r φ) = 0 := by
          by_contra hne
          exact hφ ((embedGraph_correct (by omega : 1 ≤ t) r φ).mpr (Nat.pos_of_ne_zero hne))
        have hacc0 : acceptCount V_rp φ (ℓ_rp φ) = 0 := by
          rw [acceptCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x _ htrue
          simp only [V_rp, Bool.not_eq_true', decide_eq_false_iff_not] at htrue
          rw [evalIESum_ieTerms_eq Φ hΦ H (induceByBits (embedGraph r φ) (List.ofFn x)),
            encColSubCount_induceByBits_eq_zero_of_zero H
              (embedGraph_nodup_vertices r φ) hzero] at htrue
          simp at htrue
        simp [hacc0, ErrorModel.oneSidedRP]
    -- Amplify `oneSidedRP (1 - 2^(-k))` to `ErrorModel.rp` at the exact same rate `δ_rp`.
    exact hδ_not ((solvesWithErrorInExpTime_oneSidedRP_iff hε_pos hε1 (by norm_num)
      (by norm_num)).mp h1RP)

end Theorem37

end Papers.arxiv_2407_07051
