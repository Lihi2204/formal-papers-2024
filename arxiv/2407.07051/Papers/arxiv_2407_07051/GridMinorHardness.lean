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

public import Papers.arxiv_2407_07051.MinorGadget
import Papers.arxiv_2407_07051.ExcludedGrid.GridMinor
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import TauCeti.Computability.Partrec.List

/-!
# Grid-Minor Parameterized Hardness: Theorem A.5 (`thm:grid-minor`)

This module implements an executable primitive-recursive minor-model verifier and proves
**Theorem A.5 (`thm:grid-minor`)** under standard Lean axioms using the Excluded Grid Theorem
(`ExcludedGrid.GridMinor.exists_treewidth_bound_of_not_isMinor_squareGridGraph`) and the
parsimonious grid-clique and minor gadgets:

* `isMinorModelBool`, `isMinorModelBool_eq_true_iff`: executable minor-model verifier for encoded
  finite simple graphs.
* `parsimonious_gridColSub_to_colSub`: parsimonious parameterized reduction from square-grid
  colored subgraph counting to `#ParColSub(ℋ)` for any recursively enumerable class `ℋ` of
  unbounded treewidth.
* `grid_minor_sharpW1Hard`, `grid_minor_modW1Hard`: **Theorem A.5 (`thm:grid-minor`)**.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Turing.MultiTapeTM SimpleGraph Finset


section MinorModelSearch

private theorem primrec_getD {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fi : α → ℕ} (hl : Primrec fl) (hi : Primrec fi) (d : β) :
    Primrec fun a => (fl a).getD (fi a) d :=
  (Primrec.option_casesOn (Primrec.list_getElem?.comp hl hi) (Primrec.const d)
    (show Primrec₂ (fun (_ : α) (x : β) => x) from Primrec.snd)).of_eq
    fun a => by rw [List.getD_eq_getElem?_getD]; cases (fl a)[fi a]? <;> rfl

private theorem primrec_list_mem {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β]
    {fx : α → β} {fl : α → List β} (hx : Primrec fx) (hl : Primrec fl) :
    Primrec fun a => decide (fx a ∈ fl a) := by
  have hstep : Primrec₂ fun (a : α) (q : Bool × β) => q.1 || decide (q.2 = fx a) :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (hx.comp Primrec.fst)).decide)
  refine (Primrec.list_foldl hl (Primrec.const false) hstep).of_eq fun a => ?_
  have hfold : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc y => acc || decide (y = fx a)) init = (init || decide (fx a ∈ l)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons y l ih =>
      intro init
      rw [List.foldl_cons, ih]
      by_cases h1 : fx a = y
      · subst h1; cases init <;> simp
      · have h2 : y ≠ fx a := fun h => h1 h.symm
        cases init <;> simp [h1, h2]
  simpa using hfold (fl a) false

private theorem primrec_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool} (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec fun a => (fl a).all (fp a) := by
  have hstep : Primrec₂ fun (a : α) (q : Bool × β) => q.1 && fp a q.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_foldl hl (Primrec.const true) hstep).of_eq fun a => ?_
  have hfold : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc y => acc && fp a y) init = (init && l.all (fp a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons y l ih =>
      intro init
      rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]
  simpa using hfold (fl a) true

private theorem primrec_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool} (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec fun a => (fl a).any (fp a) := by
  have hstep : Primrec₂ fun (a : α) (q : Bool × β) => q.1 || fp a q.2 :=
    Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  refine (Primrec.list_foldl hl (Primrec.const false) hstep).of_eq fun a => ?_
  have hfold : ∀ (l : List β) (init : Bool),
      l.foldl (fun acc y => acc || fp a y) init = (init || l.any (fp a)) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons y l ih =>
      intro init
      rw [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]
  simpa using hfold (fl a) false

private theorem primrec_list_filter {α β : Type} [Primcodable α] [Primcodable β]
    {fl : α → List β} {fp : α → β → Bool} (hl : Primrec fl) (hp : Primrec₂ fp) :
    Primrec fun a => (fl a).filter (fp a) := by
  have hbody : Primrec₂ fun (a : α) (x : β) => if fp a x = true then [x] else [] :=
    Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])) (Primrec.const [])
  refine (Primrec.list_flatMap hl hbody).of_eq fun a => ?_
  induction fl a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, List.filter_cons, ih]
    cases fp a x <;> simp

private theorem primrec_memEdgeList :
    Primrec fun p : List (ℕ × ℕ) × (ℕ × ℕ) => EncColoredGraph.memEdgeList p.1 p.2.1 p.2.2 := by
  have hne : Primrec fun p : List (ℕ × ℕ) × (ℕ × ℕ) => decide (p.2.1 ≠ p.2.2) :=
    (PrimrecPred.not (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).decide
  have hpred : Primrec₂ fun (p : List (ℕ × ℕ) × (ℕ × ℕ)) (e : ℕ × ℕ) =>
      decide (e = (p.2.1, p.2.2)) || decide (e = (p.2.2, p.2.1)) :=
    Primrec.or.comp
      ((Primrec.eq.comp Primrec.snd (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).decide)
      ((Primrec.eq.comp Primrec.snd (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))).decide)
  exact (Primrec.and.comp hne (primrec_list_any Primrec.fst hpred)).of_eq fun q => by
    rcases q with ⟨es, u, v⟩
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
      EncColoredGraph.memEdgeList_eq_true_iff]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨e, he, rfl | rfl⟩
      · exact Or.inl he
      · exact Or.inr he
    · rintro (h | h)
      · exact ⟨(u, v), h, Or.inl rfl⟩
      · exact ⟨(v, u), h, Or.inr rfl⟩

/-- Executable Boolean verifier for `IsEncodedMinorModel F H b`: checks length, range,
nonemptiness and BFS connectivity of every branch set `B u`, and adjacency witnessing for every
edge of `F`. -/
def isMinorModelBool (F H : EncSimpleGraph) (b : List ℕ) : Bool :=
  decide (b.length = H.1) &&
  (List.range H.1).all (fun x => decide (b.getD x 0 ≤ F.1)) &&
  (List.range F.1).all (fun u =>
    let Bu := (List.range H.1).filter fun x => decide (b.getD x 0 = u + 1)
    let x0 := Bu.getD 0 0
    let reached := (List.range H.1).foldl (fun S _ =>
      Bu.filter fun y =>
        decide (y ∈ S) || S.any fun x => EncColoredGraph.memEdgeList H.2 x y) [x0]
    decide (0 < Bu.length) && Bu.all fun y => decide (y ∈ reached)) &&
  (List.range F.1).all (fun u =>
    (List.range F.1).all fun v =>
      !(EncColoredGraph.memEdgeList F.2 u v) ||
      (List.range H.1).any fun x =>
        (List.range H.1).any fun y =>
          decide (b.getD x 0 = u + 1) && decide (b.getD y 0 = v + 1) &&
            EncColoredGraph.memEdgeList H.2 x y)

/-- `isMinorModelBool F H b = true` if and only if `IsEncodedMinorModel F H b`. -/
theorem isMinorModelBool_eq_true_iff (F H : EncSimpleGraph) (b : List ℕ) :
    isMinorModelBool F H b = true ↔ IsEncodedMinorModel F H b := by
  unfold isMinorModelBool
  rw [isEncodedMinorModel_iff, SimpleGraph.isMinorModel_iff]
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hdisj : Pairwise fun u v : Fin F.1 =>
      Disjoint {x : Fin H.1 | b.getD x.1 0 = u.1 + 1} {x : Fin H.1 | b.getD x.1 0 = v.1 + 1} := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hu hv
    have hu' : b.getD x.1 0 = u.1 + 1 := hu
    have hv' : b.getD x.1 0 = v.1 + 1 := hv
    exact huv (Fin.ext (by omega))
  -- Analyze branch-set nonemptiness & BFS connectivity for a fixed `u : Fin F.1`.
  have hbranch (u : Fin F.1) :
      let Bu := (List.range H.1).filter fun x => decide (b.getD x 0 = u.1 + 1)
      let x0 := Bu.getD 0 0
      let step (S : List ℕ) : List ℕ :=
        Bu.filter fun y => decide (y ∈ S) || S.any fun x => EncColoredGraph.memEdgeList H.2 x y
      (0 < Bu.length ∧ ∀ y ∈ Bu, y ∈ (List.range H.1).foldl (fun S _ => step S) [x0]) ↔
        ({x : Fin H.1 | b.getD x.1 0 = u.1 + 1}.Nonempty ∧
          (H.toSimpleGraph.induce {x : Fin H.1 | b.getD x.1 0 = u.1 + 1}).Connected) := by
    intro Bu x0 step
    let BuSet : Set (Fin H.1) := {x : Fin H.1 | b.getD x.1 0 = u.1 + 1}
    have hmem_Bu (x : ℕ) : x ∈ Bu ↔ x < H.1 ∧ b.getD x 0 = u.1 + 1 := by
      simp [Bu]
    have hne_iff : 0 < Bu.length ↔ BuSet.Nonempty := by
      constructor
      · intro hpos
        have hm : x0 ∈ Bu := by
          rw [show x0 = Bu[0] from by simp [x0, List.getD_eq_getElem?_getD, hpos]]
          exact List.getElem_mem hpos
        have hm' := (hmem_Bu x0).mp hm
        exact ⟨⟨x0, hm'.1⟩, hm'.2⟩
      · rintro ⟨x, hx⟩
        exact List.length_pos_of_mem ((hmem_Bu x.1).mpr ⟨x.2, hx⟩)
    constructor
    · rintro ⟨hpos, hall⟩
      have hne : BuSet.Nonempty := hne_iff.mp hpos
      have hx0_mem : x0 ∈ Bu := by
        rw [show x0 = Bu[0] from by simp [x0, List.getD_eq_getElem?_getD, hpos]]
        exact List.getElem_mem hpos
      have hx0_lt : x0 < H.1 := ((hmem_Bu x0).mp hx0_mem).1
      have hx0_set : (⟨x0, hx0_lt⟩ : Fin H.1) ∈ BuSet := ((hmem_Bu x0).mp hx0_mem).2
      let r0 : BuSet := ⟨⟨x0, hx0_lt⟩, hx0_set⟩
      have hreach_fold : ∀ (n : ℕ) (y : ℕ),
          y ∈ (List.range n).foldl (fun S _ => step S) [x0] →
            ∃ hy : y < H.1, ∃ hys : (⟨y, hy⟩ : Fin H.1) ∈ BuSet,
              (H.toSimpleGraph.induce BuSet).Reachable r0 ⟨⟨y, hy⟩, hys⟩ := by
        intro n
        induction n with
        | zero =>
          intro y hy
          simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hy
          subst hy
          exact ⟨hx0_lt, hx0_set, SimpleGraph.Reachable.refl r0⟩
        | succ n ih =>
          intro y hy
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hy
          simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
            List.any_eq_true] at hy
          rcases hy with ⟨hyBu, hyS | ⟨x, hxS, hadj⟩⟩
          · exact ih y hyS
          · obtain ⟨hxlt, hxset, hrx⟩ := ih x hxS
            have hylt := ((hmem_Bu y).mp hyBu).1
            have hyset : (⟨y, hylt⟩ : Fin H.1) ∈ BuSet := ((hmem_Bu y).mp hyBu).2
            have hadj' : (H.toSimpleGraph.induce BuSet).Adj ⟨⟨x, hxlt⟩, hxset⟩
                ⟨⟨y, hylt⟩, hyset⟩ := (EncSimpleGraph.toSimpleGraph_adj H _ _).mpr hadj
            exact ⟨hylt, hyset, hrx.trans hadj'.reachable⟩
      refine ⟨hne, (SimpleGraph.connected_iff _).mpr ⟨fun a b => ?_, ⟨r0⟩⟩⟩
      have ha := hreach_fold H.1 a.1.1 (hall a.1.1 ((hmem_Bu a.1.1).mpr ⟨a.1.2, a.2⟩))
      have hb := hreach_fold H.1 b.1.1 (hall b.1.1 ((hmem_Bu b.1.1).mpr ⟨b.1.2, b.2⟩))
      obtain ⟨_, _, hra⟩ := ha
      obtain ⟨_, _, hrb⟩ := hb
      exact hra.symm.trans hrb
    · rintro ⟨hne, hconn⟩
      have hpos : 0 < Bu.length := hne_iff.mpr hne
      have hx0_mem : x0 ∈ Bu := by
        rw [show x0 = Bu[0] from by simp [x0, List.getD_eq_getElem?_getD, hpos]]
        exact List.getElem_mem hpos
      have hx0_lt : x0 < H.1 := ((hmem_Bu x0).mp hx0_mem).1
      have hx0_set : (⟨x0, hx0_lt⟩ : Fin H.1) ∈ BuSet := ((hmem_Bu x0).mp hx0_mem).2
      let r0 : BuSet := ⟨⟨x0, hx0_lt⟩, hx0_set⟩
      have hmono : ∀ (n : ℕ) (S : List ℕ), (∀ z ∈ S, z ∈ Bu) →
          ∀ z ∈ S, z ∈ (List.range n).foldl (fun T _ => step T) S := by
        intro n
        induction n with
        | zero => intro S _ z hz; simpa using hz
        | succ n ih =>
          intro S hS z hz
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hprev := ih S hS z hz
          have hsub : ∀ w ∈ (List.range n).foldl (fun T _ => step T) S, w ∈ Bu := by
            clear ih hprev hz z
            induction n with
            | zero => simpa using hS
            | succ m _ =>
              intro w hw
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] at hw
              exact (List.mem_filter.mp hw).1
          simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨hsub z hprev, Or.inl hprev⟩
      have hwalk_in : ∀ (n : ℕ) (z : BuSet) (w : (H.toSimpleGraph.induce BuSet).Walk z r0),
          w.length ≤ n → z.1.1 ∈ (List.range n).foldl (fun T _ => step T) [x0] := by
        intro n
        induction n with
        | zero =>
          intro z w hw
          cases w with
          | nil => simp [r0]
          | cons _ _ => simp at hw
        | succ n ih =>
          intro z w hw
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          cases w with
          | nil =>
            have h0 : x0 ∈ (List.range n).foldl (fun T _ => step T) [x0] :=
              hmono n [x0] (fun a ha => by
                simp only [List.mem_singleton] at ha; subst ha; exact hx0_mem) x0
                (List.mem_singleton_self x0)
            simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq]
            exact ⟨hx0_mem, Or.inl h0⟩
          | @cons _ mid _ hadj p =>
            have hlen : p.length ≤ n := by
              simp only [SimpleGraph.Walk.length_cons] at hw; omega
            have hmid : mid.1.1 ∈ (List.range n).foldl (fun T _ => step T) [x0] :=
              ih mid p hlen
            simp only [step, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
            refine ⟨(hmem_Bu z.1.1).mpr ⟨z.1.2, z.2⟩, Or.inr ⟨mid.1.1, hmid, ?_⟩⟩
            exact (EncSimpleGraph.toSimpleGraph_adj H mid.1 z.1).mp hadj.symm
      refine ⟨hpos, fun y hy => ?_⟩
      have hylt := ((hmem_Bu y).mp hy).1
      have hyset : (⟨y, hylt⟩ : Fin H.1) ∈ BuSet := ((hmem_Bu y).mp hy).2
      obtain ⟨w⟩ := hconn.preconnected ⟨⟨y, hylt⟩, hyset⟩ r0
      let p := w.toPath
      have hplen : p.1.length ≤ H.1 := by
        have hnd : (p.1.support.map fun z : BuSet => z.1).Nodup :=
          p.2.support_nodup.map (fun a b h => Subtype.ext h)
        have hcard : (p.1.support.map fun z : BuSet => z.1).length ≤ Fintype.card (Fin H.1) := by
          rw [← List.toFinset_card_of_nodup hnd]
          exact Finset.card_le_univ _
        simp only [List.length_map, SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
        omega
      exact hwalk_in H.1 ⟨⟨y, hylt⟩, hyset⟩ p.1 hplen
  constructor
  · rintro ⟨⟨⟨hlen, hle⟩, hbr⟩, hedges⟩
    refine ⟨hlen, hle, fun u => ((hbranch u).mp (hbr u.1 u.2)).1,
      fun u => ((hbranch u).mp (hbr u.1 u.2)).2, hdisj, fun u v huv => ?_⟩
    have hf : EncColoredGraph.memEdgeList F.2 u.1 v.1 = true :=
      (EncSimpleGraph.toSimpleGraph_adj F u v).mp huv
    rcases hedges u.1 u.2 v.1 v.2 with hf0 | ⟨x, hx, y, hy, ⟨hbx, hby⟩, hxy⟩
    · rw [hf] at hf0; exact Bool.noConfusion hf0
    · exact ⟨⟨x, hx⟩, hbx, ⟨y, hy⟩, hby, (EncSimpleGraph.toSimpleGraph_adj H _ _).mpr hxy⟩
  · rintro ⟨hlen, hle, hne, hconn, _, hedges⟩
    refine ⟨⟨⟨hlen, hle⟩, fun u hu => (hbranch ⟨u, hu⟩).mpr ⟨hne ⟨u, hu⟩, hconn ⟨u, hu⟩⟩⟩,
      fun u hu v hv => ?_⟩
    by_cases hf : EncColoredGraph.memEdgeList F.2 u v = true
    · right
      have huv : F.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
        (EncSimpleGraph.toSimpleGraph_adj F ⟨u, hu⟩ ⟨v, hv⟩).mpr hf
      obtain ⟨x, hx, y, hy, hxy⟩ := hedges huv
      exact ⟨x.1, x.2, y.1, y.2, ⟨hx, hy⟩, (EncSimpleGraph.toSimpleGraph_adj H x y).mp hxy⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hf)

private theorem primrec_getD_eq_succ :
    Primrec fun q : (List ℕ × ℕ) × ℕ => decide (q.1.1.getD q.1.2 0 = q.2 + 1) :=
  (Primrec.eq.comp (primrec_getD (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) 0)
    (Primrec.succ.comp Primrec.snd)).decide

private theorem primrec_pairAny_minor :
    Primrec fun z : (EncSimpleGraph × List ℕ) × (ℕ × ℕ) =>
      (List.range z.1.1.1).any fun x =>
        (List.range z.1.1.1).any fun y =>
          decide (z.1.2.getD x 0 = z.2.1 + 1) && decide (z.1.2.getD y 0 = z.2.2 + 1) &&
            EncColoredGraph.memEdgeList z.1.1.2 x y := by
  have hcheck : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
      decide (q.1.2.getD q.2.2.1 0 = q.2.1.1 + 1) &&
      decide (q.1.2.getD q.2.2.2 0 = q.2.1.2 + 1) &&
      EncColoredGraph.memEdgeList q.1.1 q.2.2.1 q.2.2.2 := by
    have hb : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hE : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.1.1 :=
      Primrec.fst.comp Primrec.fst
    have hu : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hv : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hx : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hy : Primrec fun q : (List (ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) => q.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact Primrec.and.comp
      (Primrec.and.comp
        (primrec_getD_eq_succ.comp (Primrec.pair (Primrec.pair hb hx) hu))
        (primrec_getD_eq_succ.comp (Primrec.pair (Primrec.pair hb hy) hv)))
      (primrec_memEdgeList.comp (Primrec.pair hE (Primrec.pair hx hy)))
  have hinnerY : Primrec fun w : ((EncSimpleGraph × List ℕ) × (ℕ × ℕ)) × ℕ =>
      (List.range w.1.1.1.1).any fun y =>
        decide (w.1.1.2.getD w.2 0 = w.1.2.1 + 1) && decide (w.1.1.2.getD y 0 = w.1.2.2 + 1) &&
          EncColoredGraph.memEdgeList w.1.1.1.2 w.2 y :=
    primrec_list_any
      (Primrec.list_range.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      (hcheck.comp (Primrec.pair
        (Primrec.pair
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂
  exact primrec_list_any
    (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    hinnerY.to₂

private theorem primrec_minor_hc3 :
    Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ =>
      (List.range p.1.1.1).all fun u =>
        let Bu := (List.range p.1.2.1).filter fun x => decide (p.2.getD x 0 = u + 1)
        let x0 := Bu.getD 0 0
        let reached := (List.range p.1.2.1).foldl (fun S _ =>
          Bu.filter fun y =>
            decide (y ∈ S) || S.any fun x => EncColoredGraph.memEdgeList p.1.2.2 x y) [x0]
        decide (0 < Bu.length) && Bu.all fun y => decide (y ∈ reached) := by
  let T := (EncSimpleGraph × EncSimpleGraph) × List ℕ
  have hF1 : Primrec fun p : T => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hH1 : Primrec fun p : T => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hH2 : Primrec fun p : T => p.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun p : T => p.2 := Primrec.snd
  have hBu0 : Primrec fun q : (ℕ × List ℕ) × ℕ =>
      (List.range q.1.1).filter fun x => decide (q.1.2.getD x 0 = q.2 + 1) :=
    primrec_list_filter (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (primrec_getD_eq_succ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
        (Primrec.snd.comp Primrec.fst))).to₂
  have hBu : Primrec fun q : T × ℕ =>
      (List.range q.1.1.2.1).filter fun x => decide (q.1.2.getD x 0 = q.2 + 1) :=
    hBu0.comp (Primrec.pair (Primrec.pair (hH1.comp Primrec.fst) (hb.comp Primrec.fst)) Primrec.snd)
  have hany0 : Primrec fun z : (List (ℕ × ℕ) × List ℕ) × ℕ =>
      z.1.2.any fun x => EncColoredGraph.memEdgeList z.1.1 x z.2 :=
    primrec_list_any (Primrec.snd.comp Primrec.fst)
      (primrec_memEdgeList.comp (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair Primrec.snd (Primrec.snd.comp Primrec.fst)))).to₂
  have hstep0 : Primrec fun r : (List (ℕ × ℕ) × List ℕ) × List ℕ =>
      r.1.2.filter fun y =>
        decide (y ∈ r.2) || r.2.any fun x => EncColoredGraph.memEdgeList r.1.1 x y := by
    have hmem : Primrec fun z : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ => decide (z.2 ∈ z.1.2) :=
      primrec_list_mem Primrec.snd (Primrec.snd.comp Primrec.fst)
    have hany : Primrec fun z : ((List (ℕ × ℕ) × List ℕ) × List ℕ) × ℕ =>
        z.1.2.any fun x => EncColoredGraph.memEdgeList z.1.1.1 x z.2 :=
      hany0.comp (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
    exact primrec_list_filter (Primrec.snd.comp Primrec.fst) (Primrec.or.comp hmem hany).to₂
  have hreached0 : Primrec fun z : ℕ × (List (ℕ × ℕ) × List ℕ) =>
      (List.range z.1).foldl (fun S _ =>
        z.2.2.filter fun y =>
          decide (y ∈ S) || S.any fun x => EncColoredGraph.memEdgeList z.2.1 x y)
        [z.2.2.getD 0 0] :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.fst)
      (Primrec.list_cons.comp (primrec_getD (Primrec.snd.comp Primrec.snd) (Primrec.const 0) 0)
        (Primrec.const []))
      (hstep0.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))).to₂
  have hreached : Primrec fun q : T × ℕ =>
      (List.range q.1.1.2.1).foldl (fun S _ =>
        ((List.range q.1.1.2.1).filter fun x => decide (q.1.2.getD x 0 = q.2 + 1)).filter fun y =>
          decide (y ∈ S) || S.any fun x => EncColoredGraph.memEdgeList q.1.1.2.2 x y)
        [((List.range q.1.1.2.1).filter fun x => decide (q.1.2.getD x 0 = q.2 + 1)).getD 0 0] :=
    hreached0.comp (Primrec.pair (hH1.comp Primrec.fst)
      (Primrec.pair (hH2.comp Primrec.fst) hBu))
  exact primrec_list_all (Primrec.list_range.comp hF1)
    (Primrec.and.comp
      ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.list_length.comp hBu)).decide)
      (primrec_list_all hBu (primrec_list_mem Primrec.snd (hreached.comp Primrec.fst)).to₂)).to₂

private theorem primrec_list_all_range_sq {α : Type} [Primcodable α]
    {fn : α → ℕ} {fp : α → ℕ × ℕ → Bool} (hn : Primrec fn) (hp : Primrec₂ fp) :
    Primrec fun a =>
      (List.range (fn a)).all fun u => (List.range (fn a)).all fun v => fp a (u, v) := by
  have hinner : Primrec fun q : α × ℕ => (List.range (fn q.1)).all fun v => fp q.1 (q.2, v) :=
    primrec_list_all (Primrec.list_range.comp (hn.comp Primrec.fst))
      (hp.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
  exact primrec_list_all (Primrec.list_range.comp hn) hinner.to₂

private theorem primrec_minor_hc4 :
    Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ =>
      (List.range p.1.1.1).all fun u =>
        (List.range p.1.1.1).all fun v =>
          !(EncColoredGraph.memEdgeList p.1.1.2 u v) ||
          (List.range p.1.2.1).any fun x =>
            (List.range p.1.2.1).any fun y =>
              decide (p.2.getD x 0 = u + 1) && decide (p.2.getD y 0 = v + 1) &&
                EncColoredGraph.memEdgeList p.1.2.2 x y := by
  have hF1 : Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ => p.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hF2 : Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hH : Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ => p.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hb : Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ => p.2 := Primrec.snd
  have hbody : Primrec fun q : ((EncSimpleGraph × EncSimpleGraph) × List ℕ) × (ℕ × ℕ) =>
      !(EncColoredGraph.memEdgeList q.1.1.1.2 q.2.1 q.2.2) ||
      (List.range q.1.1.2.1).any fun x =>
        (List.range q.1.1.2.1).any fun y =>
          decide (q.1.2.getD x 0 = q.2.1 + 1) && decide (q.1.2.getD y 0 = q.2.2 + 1) &&
            EncColoredGraph.memEdgeList q.1.1.2.2 x y :=
    Primrec.or.comp
      (Primrec.not.comp (primrec_memEdgeList.comp
        (Primrec.pair (hF2.comp Primrec.fst) Primrec.snd)))
      (primrec_pairAny_minor.comp (Primrec.pair
        (Primrec.pair (hH.comp Primrec.fst) (hb.comp Primrec.fst)) Primrec.snd))
  exact primrec_list_all_range_sq hF1 hbody.to₂

private theorem primrec_isMinorModelBool :
    Primrec fun p : (EncSimpleGraph × EncSimpleGraph) × List ℕ =>
      isMinorModelBool p.1.1 p.1.2 p.2 := by
  let T := (EncSimpleGraph × EncSimpleGraph) × List ℕ
  have hF1 : Primrec fun p : T => p.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hH1 : Primrec fun p : T => p.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun p : T => p.2 := Primrec.snd
  have hc1 : Primrec fun p : T => decide (p.2.length = p.1.2.1) :=
    (Primrec.eq.comp (Primrec.list_length.comp hb) hH1).decide
  have hc2 : Primrec fun p : T =>
      (List.range p.1.2.1).all fun x => decide (p.2.getD x 0 ≤ p.1.1.1) :=
    primrec_list_all (Primrec.list_range.comp hH1)
      ((Primrec.nat_le.comp (primrec_getD (hb.comp Primrec.fst) Primrec.snd 0)
        (hF1.comp Primrec.fst)).decide).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) primrec_minor_hc3)
    primrec_minor_hc4).of_eq fun _ => rfl

private theorem exists_minorModel_of_isMinor {F H : EncSimpleGraph}
    (hmin : SimpleGraph.IsMinor F.toSimpleGraph H.toSimpleGraph) :
    ∃ b : List ℕ, IsEncodedMinorModel F H b := by
  classical
  obtain ⟨B, hB⟩ := (SimpleGraph.isMinor_iff _ _).mp hmin
  obtain ⟨hne, hconn, hdisj, hadj⟩ := (SimpleGraph.isMinorModel_iff _ _ _).mp hB
  let b : List ℕ := (List.range H.1).map fun x =>
    if hx : x < H.1 then
      if h : ∃ u : Fin F.1, ⟨x, hx⟩ ∈ B u then h.choose.1 + 1 else 0
    else 0
  have hb_get (x : Fin H.1) :
      b.getD x.1 0 = if h : ∃ u : Fin F.1, x ∈ B u then h.choose.1 + 1 else 0 := by
    have hlt : x.1 < b.length := by simp [b, x.2]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    simp [b, x.2]
  have hb_iff (u : Fin F.1) (x : Fin H.1) : b.getD x.1 0 = u.1 + 1 ↔ x ∈ B u := by
    rw [hb_get x]
    by_cases h : ∃ v : Fin F.1, x ∈ B v
    · simp only [h, ↓reduceDIte, Nat.add_right_cancel_iff]
      constructor
      · intro heq
        have : h.choose = u := Fin.ext heq
        exact this ▸ h.choose_spec
      · intro hxu
        by_contra hne_u
        have hne' : h.choose ≠ u := fun h' => hne_u (congrArg Fin.val h')
        exact Set.disjoint_left.mp (hdisj hne') h.choose_spec hxu
    · simp only [h, ↓reduceDIte, Nat.zero_ne_add_one, false_iff]
      intro hxu; exact h ⟨u, hxu⟩
  refine ⟨b, by simp [b], fun x hx => ?_, ?_⟩
  · rw [hb_get ⟨x, hx⟩]
    split_ifs with h
    · exact h.choose.2
    · exact Nat.zero_le _
  · have hBeq : (fun u : Fin F.1 => {x : Fin H.1 | b.getD x.1 0 = u.1 + 1}) = B := by
      funext u; ext x; exact hb_iff u x
    rw [hBeq]
    exact hB

private theorem computable_of_isComputable_primrec {α : Type} [Primcodable α]
    {e : α ↪ List Bool} (he : Primrec e) {f : ℕ → α} (hf : IsComputable f encNat e) :
    Computable f := by
  have hbits : IsComputable (fun n => e (f n)) encNat encBits := by
    obtain ⟨t, s, k, State, hfin, tm, htm⟩ := hf
    exact ⟨t, s, k, State, hfin, tm, fun n => by simpa [encBits_apply] using htm n⟩
  have hcomp_bits : Computable (fun n => e (f n)) :=
    hbits.computable computable_encNat Computable.id (fun _ => rfl)
  let p : ℕ × ℕ → Bool := fun q =>
    match Encodable.decode (α := α) q.2 with
    | some a => decide (e a = e (f q.1))
    | none => false
  have hp : Computable p := by
    have heq_dec : Primrec fun q : List Bool × List Bool => decide (q.1 = q.2) :=
      Primrec.eq.decide
    have hmatch : Computable fun q : (ℕ × ℕ) × Option α =>
        match q.2 with
        | some a => decide (e a = e (f q.1.1))
        | none => false :=
      (Computable.option_casesOn Computable.snd (Computable.const false)
        (heq_dec.to_comp.comp (Computable.pair
          (he.to_comp.comp Computable.snd)
          (hcomp_bits.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))))).to₂).of_eq
        fun q => by cases q.2 <;> rfl
    exact (hmatch.comp (Computable.pair Computable.id
      (Primrec.decode.to_comp.comp Computable.snd))).of_eq fun _ => rfl
  have hEx (n : ℕ) : ∃ m : ℕ, p (n, m) = true :=
    ⟨Encodable.encode (f n), by simp [p, Encodable.encodek]⟩
  have hrfind : Partrec fun n : ℕ => Nat.rfind (fun m : ℕ => (p (n, m) : Part Bool)) :=
    Partrec.rfind hp.partrec
  have hrfind_eq (n : ℕ) :
      Nat.rfind (fun m : ℕ => (p (n, m) : Part Bool)) = Part.some (Nat.find (hEx n)) := by
    let q : ℕ →. Bool := fun m => Part.some (p (n, m))
    change Nat.rfind q = Part.some (Nat.find (hEx n))
    rw [Part.eq_some_iff, Nat.mem_rfind]
    exact ⟨by simp [q, Nat.find_spec (hEx n)], fun {m} hm => by
      simp [q, Bool.eq_false_iff.mpr (Nat.find_min (hEx n) hm)]⟩
  have hfind_c : Computable fun n => Nat.find (hEx n) := by
    change Partrec fun n => Part.some (Nat.find (hEx n))
    have hfun : (fun n : ℕ => Part.some (Nat.find (hEx n))) =
        fun n => Nat.rfind (fun m : ℕ => (p (n, m) : Part Bool)) :=
      funext fun n => (hrfind_eq n).symm
    rw [hfun]
    exact hrfind
  have hdec_c : Computable fun n => (Encodable.decode (α := α) (Nat.find (hEx n))).getD (f 0) :=
    (Computable.option_casesOn (Primrec.decode.to_comp.comp hfind_c) (Computable.const (f 0))
      (show Computable₂ (fun (_ : ℕ) (a : α) => a) from Computable.snd)).of_eq fun n => by
      cases Encodable.decode (α := α) (Nat.find (hEx n)) <;> simp
  refine hdec_c.of_eq fun n => ?_
  have hspec := Nat.find_spec (hEx n)
  dsimp only [p] at hspec
  cases hdec : Encodable.decode (α := α) (Nat.find (hEx n)) with
  | none => rw [hdec] at hspec; exact Bool.noConfusion hspec
  | some a =>
    rw [hdec] at hspec
    simp only [decide_eq_true_eq] at hspec
    exact e.injective hspec

private theorem exists_computable_gridMinorSearch {ℋ : Set EncSimpleGraph}
    (hREC : IsRECGraphClass ℋ) (hTw : HasUnboundedTreewidth ℋ) :
    ∃ (findH : ℕ → EncSimpleGraph) (findB : ℕ → List ℕ),
      IsComputable (fun k => ((rectGridEnc k, findH k), findB k)) encNat
        (encPair (encPair encSimpleGraph
          (encPair encUnary (encList (encPair encNat encNat)))) (encList encNat)) ∧
      IsComputable findH encNat encSimpleGraph ∧
      IsComputable (fun k => (findH k).1) encNat encNat ∧
      (∀ k, findH k ∈ ℋ) ∧
      ∀ k, IsEncodedMinorModel (rectGridEnc k) (findH k) (findB k) := by
  obtain ⟨enum, henum_tm, henum_range⟩ := hREC
  have henc_sg : Primrec encSimpleGraph :=
    primrec_encPair primrec_encNat (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))
  have henum_c : Computable enum := computable_of_isComputable_primrec henc_sg henum_tm
  have hrect_c : Computable rectGridEnc :=
    computable_of_isComputable_primrec henc_sg isComputable_rectGridEnc
  let decList : ℕ → List ℕ := Denumerable.ofNat (List ℕ)
  have hdecList : Primrec decList := Primrec.ofNat (List ℕ)
  let check : ℕ × ℕ → Bool := fun q =>
    isMinorModelBool (rectGridEnc q.1) (enum q.2.unpair.1) (decList q.2.unpair.2)
  have hcheck : Computable check :=
    (primrec_isMinorModelBool.to_comp.comp
      (Computable.pair
        (Computable.pair (hrect_c.comp Computable.fst)
          (henum_c.comp ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd)))
        ((hdecList.comp (Primrec.snd.comp Primrec.unpair)).to_comp.comp Computable.snd))).of_eq
      fun _ => rfl
  have hEx (k : ℕ) : ∃ m : ℕ, check (k, m) = true := by
    obtain ⟨W, hW⟩ := ExcludedGrid.GridMinor.exists_treewidth_bound_of_not_isMinor_squareGridGraph k
    obtain ⟨H, hH_mem, hH_tw⟩ := hTw (W + 1)
    have hminor_sq : SimpleGraph.IsMinor (squareGridGraph k) H.toSimpleGraph := by
      by_contra hno
      have := hW H.toSimpleGraph hno
      omega
    have hminor : SimpleGraph.IsMinor (rectGridEnc k).toSimpleGraph H.toSimpleGraph :=
      ((rectGridEncIso k).isMinor_congr_left).mpr hminor_sq
    obtain ⟨b, hb⟩ := exists_minorModel_of_isMinor hminor
    have hmem_range : H ∈ Set.range enum := henum_range.symm ▸ hH_mem
    obtain ⟨t, rfl⟩ := hmem_range
    refine ⟨Nat.pair t (Encodable.encode b), ?_⟩
    simp only [check, Nat.unpair_pair, decList, Denumerable.ofNat_encode]
    exact (isMinorModelBool_eq_true_iff _ _ _).mpr hb
  have hrfind : Partrec fun k : ℕ => Nat.rfind (fun m : ℕ => (check (k, m) : Part Bool)) :=
    Partrec.rfind hcheck.partrec
  have hrfind_eq (k : ℕ) :
      Nat.rfind (fun m : ℕ => (check (k, m) : Part Bool)) = Part.some (Nat.find (hEx k)) := by
    let q : ℕ →. Bool := fun m => Part.some (check (k, m))
    change Nat.rfind q = Part.some (Nat.find (hEx k))
    rw [Part.eq_some_iff, Nat.mem_rfind]
    exact ⟨by simp [q, Nat.find_spec (hEx k)], fun {m} hm => by
      simp [q, Bool.eq_false_iff.mpr (Nat.find_min (hEx k) hm)]⟩
  have hfind_c : Computable fun k => Nat.find (hEx k) := by
    change Partrec fun k => Part.some (Nat.find (hEx k))
    have hfun : (fun k : ℕ => Part.some (Nat.find (hEx k))) =
        fun k => Nat.rfind (fun m : ℕ => (check (k, m) : Part Bool)) :=
      funext fun k => (hrfind_eq k).symm
    rw [hfun]
    exact hrfind
  let findH : ℕ → EncSimpleGraph := fun k => enum (Nat.find (hEx k)).unpair.1
  let findB : ℕ → List ℕ := fun k => decList (Nat.find (hEx k)).unpair.2
  have hfindH_c : Computable findH :=
    henum_c.comp ((Primrec.fst.comp Primrec.unpair).to_comp.comp hfind_c)
  have hfindB_c : Computable findB :=
    (hdecList.comp (Primrec.snd.comp Primrec.unpair)).to_comp.comp hfind_c
  have henc_out : Primrec (encPair (encPair encSimpleGraph
      (encPair encUnary (encList (encPair encNat encNat)))) (encList encNat)) :=
    primrec_encPair
      (primrec_encPair henc_sg (primrec_encPair primrec_encUnary
        (primrec_encList (primrec_encPair primrec_encNat primrec_encNat))))
      (primrec_encList primrec_encNat)
  have hpack : Computable (fun k => ((rectGridEnc k, findH k), findB k)) :=
    Computable.pair (Computable.pair hrect_c hfindH_c) hfindB_c
  refine ⟨findH, findB,
    isComputable_of_computable_enc (henc_out.to_comp.comp hpack),
    isComputable_of_computable_enc (henc_sg.to_comp.comp hfindH_c),
    isComputable_of_computable_enc (computable_encNat.comp (Computable.fst.comp hfindH_c)),
    fun k => henum_range ▸ Set.mem_range_self _,
    fun k => (isMinorModelBool_eq_true_iff _ _ _).mp (Nat.find_spec (hEx k))⟩

private theorem isCountingFPT_minorGadget_part
    (findH : ℕ → EncSimpleGraph) (findB : ℕ → List ℕ)
    (hpack_c : IsComputable (fun k => ((rectGridEnc k, findH k), findB k)) encNat
      (encPair (encPair encSimpleGraph
        (encPair encUnary (encList (encPair encNat encNat)))) (encList encNat)))
    (hkOf_c : IsComputable Nat.sqrt encNat encNat)
    (hparam_pt : ComputableInPolyTime (colSubParam (ℋ := gridClass))
      (encColSubInst gridClass) encNat)
    (hG_pt : ComputableInPolyTime (fun p : ColSubInst gridClass => p.1.2)
      (encColSubInst gridClass) encColoredGraph) :
    IsCountingFPT
      (fun p : ColSubInst gridClass =>
        minorGadget (rectGridEnc (Nat.sqrt (colSubParam p))) (findH (Nat.sqrt (colSubParam p)))
          (findB (Nat.sqrt (colSubParam p))) p.1.2)
      (encColSubInst gridClass) encColoredGraph colSubParam := by
  have hpack_fpt := IsCountingFPT.of_computable_on_param hparam_pt (hpack_c.comp hkOf_c)
  have hzero : IsComputable (fun _ : ℕ => (0 : ℕ)) encNat encNat :=
    (ComputableInPolyTime.const (0 : ℕ)).isComputable
  exact ((IsCountingFPT.of_polyTime computableInPolyTime_minorGadget_unary (fun _ => 0)).comp
    (hpack_fpt.prod (IsCountingFPT.of_polyTime hG_pt colSubParam)) hzero (fun _ => le_rfl)).of_eq
    fun _ => rfl

private theorem isCountingFPT_minorRed {ℋ : Set EncSimpleGraph}
    (findH : ℕ → EncSimpleGraph) (findB : ℕ → List ℕ)
    (hpack_c : IsComputable (fun k => ((rectGridEnc k, findH k), findB k)) encNat
      (encPair (encPair encSimpleGraph
        (encPair encUnary (encList (encPair encNat encNat)))) (encList encNat)))
    (hH_c : IsComputable findH encNat encSimpleGraph)
    (hH_mem : ∀ k, findH k ∈ ℋ) :
    IsCountingFPT
      (fun p : ColSubInst gridClass =>
        (⟨(findH (Nat.sqrt (colSubParam p)),
          minorGadget (rectGridEnc (Nat.sqrt (colSubParam p)))
            (findH (Nat.sqrt (colSubParam p)))
            (findB (Nat.sqrt (colSubParam p))) p.1.2),
          hH_mem (Nat.sqrt (colSubParam p))⟩ : ColSubInst ℋ))
      (encColSubInst gridClass) (encColSubInst ℋ) colSubParam := by
  have hkOf_c : IsComputable Nat.sqrt encNat encNat :=
    isComputable_of_computable_enc (computable_encNat.comp Primrec.nat_sqrt.to_comp)
  have hraw : ComputableInPolyTime (fun p : ColSubInst gridClass => p.1)
      (encColSubInst gridClass) (encPair encSimpleGraph encColoredGraph) :=
    (ComputableInPolyTime.id' (encIn := encColSubInst gridClass)).of_enc_eq fun p =>
      (encColSubInst_apply gridClass p).symm
  have hparam_pt : ComputableInPolyTime (colSubParam (ℋ := gridClass))
      (encColSubInst gridClass) encNat :=
    (ComputableInPolyTime.fst encNat (encList (encPair encNat encNat))).comp
      ((ComputableInPolyTime.fst encSimpleGraph encColoredGraph).comp hraw)
  have hG_pt : ComputableInPolyTime (fun p : ColSubInst gridClass => p.1.2)
      (encColSubInst gridClass) encColoredGraph :=
    (ComputableInPolyTime.snd encSimpleGraph encColoredGraph).comp hraw
  have hH_fpt : IsCountingFPT (fun p : ColSubInst gridClass => findH (Nat.sqrt (colSubParam p)))
      (encColSubInst gridClass) encSimpleGraph colSubParam :=
    IsCountingFPT.of_computable_on_param hparam_pt (hH_c.comp hkOf_c)
  have hG'_fpt := isCountingFPT_minorGadget_part findH findB hpack_c hkOf_c hparam_pt hG_pt
  obtain ⟨F, c, hF, hO⟩ := hH_fpt.prod hG'_fpt
  exact ⟨F, c, hF, hO.of_enc_eq fun p => encColSubInst_apply ℋ _⟩

/-- Parsimonious parameterized reduction `#ParColSub(gridClass) ≤_parsim #ParColSub(ℋ)` for every
recursively enumerable graph class `ℋ` of unbounded treewidth (Curticapean 2015, Lemma 5.8 +
Excluded Grid Theorem). -/
theorem parsimonious_gridColSub_to_colSub {ℋ : Set EncSimpleGraph}
    (hREC : IsRECGraphClass ℋ) (hTw : HasUnboundedTreewidth ℋ) :
    ParsimoniousParamReducible (parColSub gridClass) (parColSub ℋ)
      (encColSubInst gridClass) (encColSubInst ℋ) colSubParam colSubParam := by
  obtain ⟨findH, findB, hpack_c, hH_c, hparam_c, hH_mem, hmodel⟩ :=
    exists_computable_gridMinorSearch hREC hTw
  have hkOf_c : IsComputable Nat.sqrt encNat encNat :=
    isComputable_of_computable_enc (computable_encNat.comp Primrec.nat_sqrt.to_comp)
  refine ⟨fun p => ⟨(findH (Nat.sqrt (colSubParam p)),
      minorGadget (rectGridEnc (Nat.sqrt (colSubParam p)))
        (findH (Nat.sqrt (colSubParam p)))
        (findB (Nat.sqrt (colSubParam p))) p.1.2), hH_mem (Nat.sqrt (colSubParam p))⟩,
    fun m => (findH (Nat.sqrt m)).1,
    isCountingFPT_minorRed findH findB hpack_c hH_c hH_mem,
    hparam_c.comp hkOf_c, fun _ => le_rfl, fun p => ?_⟩
  rcases p with ⟨⟨F, G⟩, ⟨k, hk⟩⟩
  dsimp only at hk
  have hsqrt : Nat.sqrt (colSubParam (⟨(F, G), ⟨k, hk⟩⟩ : ColSubInst gridClass)) = k := by
    change Nat.sqrt F.1 = k
    rw [← hk]
    exact Nat.sqrt_eq k
  rw [parColSub_eq, parColSub_eq]
  dsimp only
  rw [hsqrt, ← hk]
  exact (encColSubCount_minorGadget (hmodel k) G).symm

/-- **Theorem A.5 (`thm:grid-minor`), counting part**: if `ℋ` is a recursively enumerable class of
graphs of unbounded treewidth, then `#ParColSub(ℋ)` is `#W[1]`-hard. -/
theorem grid_minor_sharpW1Hard {ℋ : Set EncSimpleGraph}
    (hREC : IsRECGraphClass ℋ) (hTw : HasUnboundedTreewidth ℋ) :
    SharpW1Hard (fun x => (parColSub ℋ x : ℚ)) (encColSubInst ℋ) encRat colSubParam := by
  have hcomp := (parsimonious_parClique_to_gridColSub.trans
    (parsimonious_gridColSub_to_colSub hREC hTw)).map_output (fun n : ℕ => (n : ℚ))
  exact ParamTuringReducible.of_parsimonious hcomp

/-- **Theorem A.5 (`thm:grid-minor`), modular part**: if `ℋ` is a recursively enumerable class of
graphs of unbounded treewidth, then `#_p ParColSub(ℋ)` is `Mod_p W[1]`-hard for every prime `p`. -/
theorem grid_minor_modW1Hard (p : ℕ) [NeZero p] {ℋ : Set EncSimpleGraph}
    (hREC : IsRECGraphClass ℋ) (hTw : HasUnboundedTreewidth ℋ) :
    ModW1Hard p (parModColSub p ℋ) (encColSubInst ℋ) (encZMod p) colSubParam := by
  have hcomp := (parsimonious_parClique_to_gridColSub.trans
    (parsimonious_gridColSub_to_colSub hREC hTw)).map_output (fun n : ℕ => (n : ZMod p))
  have hf1 : (fun x => (parCliqueCount x : ZMod p)) = parModCliqueCount p :=
    funext fun x => (parModCliqueCount_eq p x).symm
  have hf2 : (fun y => (parColSub ℋ y : ZMod p)) = parModColSub p ℋ :=
    funext fun y => (parModColSub_eq p ℋ y).symm
  rw [hf1, hf2] at hcomp
  exact ParamTuringReducible.of_parsimonious hcomp

end MinorModelSearch

end Papers.arxiv_2407_07051
