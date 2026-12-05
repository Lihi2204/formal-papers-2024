module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesna Iršič, Sandi Klavžar, Gregor Rus,
   James Tuite, "General position polynomials", arXiv:2401.05696,
   https://arxiv.org/abs/2401.05696. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_05696.Basic
public import Papers.arxiv_2401_05696.InclusionAndTrees
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# General Position Polynomial of the Petersen Graph

Formalization of the Petersen graph `P = K(5, 2)` example in Section 2 (`sec:basics`, lines
156–201, Table 1 `tab:intersections`) of `arXiv:2401.05696` (*General Position Polynomials* by
Vesna Iršič, Sandi Klavžar, Gregor Rus, and James Tuite) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_05696.petersenGraphIsoKneser`
- `Papers.arxiv_2401_05696.petersenMaxSet`
- `Papers.arxiv_2401_05696.isMaximalGeneralPositionSet_petersenGraph_iff`
- `Papers.arxiv_2401_05696.petersenGraph_intersection_table`
- `Papers.arxiv_2401_05696.generalPositionPoly_petersenGraph`
- `Papers.arxiv_2401_05696.generalPositionPoly_kneserGraph_fin_five_two`
- `Papers.arxiv_2401_05696.generalPositionNum_petersenGraph`

## Source correspondence

- `main.tex` (Section 2, lines 156–201; Table 1 `tab:intersections`,
  lines 175–193).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_05696

open Finset SimpleGraph

section PetersenGraph

private def petKneserPair (x : Fin 5 × Bool) : Finset (Fin 5) :=
  if x.2 then {2 * x.1 + 2, 2 * x.1 + 4} else {2 * x.1, 2 * x.1 + 1}

private lemma petKneserPair_card (x : Fin 5 × Bool) : (petKneserPair x).card = 2 := by
  fin_cases x <;> decide

/-- Explicit graph isomorphism between `SimpleGraph.petersenGraph` and `SimpleGraph.kneserGraph
(Fin 5) 2`. -/
noncomputable def petersenGraphIsoKneser :
    SimpleGraph.petersenGraph ≃g SimpleGraph.kneserGraph (Fin 5) 2 where
  toFun x := ⟨petKneserPair x, petKneserPair_card x⟩
  invFun t := Classical.choose (show ∃ x : Fin 5 × Bool, petKneserPair x = t.1 by
    obtain ⟨s, hs⟩ := t; revert s hs; decide)
  left_inv x := by
    have hinj : Function.Injective petKneserPair := by decide
    exact hinj (Classical.choose_spec (show ∃ y : Fin 5 × Bool,
      petKneserPair y = (⟨petKneserPair x, petKneserPair_card x⟩ :
        {s : Finset (Fin 5) // s.card = 2}).1 from ⟨x, rfl⟩))
  right_inv t := Subtype.ext (Classical.choose_spec (show ∃ x : Fin 5 × Bool,
    petKneserPair x = t.1 by obtain ⟨s, hs⟩ := t; revert s hs; decide))
  map_rel_iff' {x y} := by
    change (⟨petKneserPair x, _⟩ : {s : Finset (Fin 5) // s.card = 2}) ≠
        ⟨petKneserPair y, _⟩ ∧ Disjoint (petKneserPair x) (petKneserPair y) ↔
      petersenGraph.Adj x y
    fin_cases x <;> fin_cases y <;> decide

/-- Enumeration of the `10` maximal general position sets of `SimpleGraph.petersenGraph`:
indices `0..4` have cardinality `6` and indices `5..9` have cardinality `4`. -/
def petersenMaxSet : Fin 10 → Finset (Fin 5 × Bool)
  | 0 => {(0, false), (1, false), (3, false), (2, true), (3, true), (4, true)}
  | 1 => {(1, false), (2, false), (4, false), (3, true), (4, true), (0, true)}
  | 2 => {(2, false), (3, false), (0, false), (4, true), (0, true), (1, true)}
  | 3 => {(3, false), (4, false), (1, false), (0, true), (1, true), (2, true)}
  | 4 => {(4, false), (0, false), (2, false), (1, true), (2, true), (3, true)}
  | 5 => {(0, false), (2, false), (3, true), (4, true)}
  | 6 => {(0, false), (3, false), (1, true), (2, true)}
  | 7 => {(1, false), (3, false), (0, true), (4, true)}
  | 8 => {(1, false), (4, false), (2, true), (3, true)}
  | 9 => {(2, false), (4, false), (0, true), (1, true)}

private lemma petersenGraph_connected : petersenGraph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : petersenGraph.Adj u v
    · exact hadj.reachable
    · obtain ⟨w, h1, h2⟩ : ∃ w, petersenGraph.Adj u w ∧ petersenGraph.Adj w v := by
        revert u v huv hadj; decide
      exact h1.reachable.trans h2.reachable

private lemma petersenGraph_dist_eq (u v : Fin 5 × Bool) :
    petersenGraph.dist u v = if u = v then 0 else if petersenGraph.Adj u v then 1 else 2 := by
  split_ifs with h1 h2
  · subst h1; simp
  · exact dist_eq_one_iff_adj.mpr h2
  · obtain ⟨w, ha, hb⟩ : ∃ w, petersenGraph.Adj u w ∧ petersenGraph.Adj w v := by
      revert u v h1 h2; decide
    have hle : petersenGraph.dist u v ≤ 2 := dist_le (Walk.cons ha (Walk.cons hb Walk.nil))
    have hpos : 0 < petersenGraph.dist u v := petersenGraph_connected.pos_dist_of_ne h1
    have hne1 : petersenGraph.dist u v ≠ 1 := fun h ↦ h2 (dist_eq_one_iff_adj.mp h)
    omega

private lemma isGeneralPositionSet_petersenGraph_iff (S : Finset (Fin 5 × Bool)) :
    IsGeneralPositionSet petersenGraph (S : Set (Fin 5 × Bool)) ↔
      ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u ≠ v → u ≠ w → v ≠ w →
        petersenGraph.Adj u w → petersenGraph.Adj w v → petersenGraph.Adj u v := by
  rw [isGeneralPositionSet_iff_dist]
  constructor
  · intro hgp u hu v hv w hw huv huw hvw huw_a hwv_a; by_contra hnad
    refine hgp hu hv hw huv huw hvw ⟨petersenGraph_connected u v, ?_⟩
    rw [petersenGraph_dist_eq u w, petersenGraph_dist_eq w v, petersenGraph_dist_eq u v,
      ite_eq_right_iff.mpr (fun h ↦ absurd h huw), ite_eq_left huw_a,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvw.symm), ite_eq_left hwv_a,
      ite_eq_right_iff.mpr (fun h ↦ absurd h huv), ite_eq_right_iff.mpr (fun h ↦ absurd h hnad)]
  · intro hp3 u v w hu hv hw huv huw hvw ⟨_, hd⟩
    have h1 := petersenGraph_dist_eq u w
    have h2 := petersenGraph_dist_eq w v
    have h3 := petersenGraph_dist_eq u v
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huw)] at h1
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvw.symm)] at h2
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h huv)] at h3
    split_ifs at h1 h2 h3 with ha1 ha2 ha3
    · rw [h1, h2, h3] at hd; omega
    · exact absurd (hp3 u hu v hv w hw huv huw hvw ha1 ha2) ha3
    all_goals (rw [h1, h2, h3] at hd; omega)

private def petVertList : List (Fin 5 × Bool) :=
  (List.finRange 5).flatMap fun i ↦ [(i, false), (i, true)]

private lemma mem_petVertList (v : Fin 5 × Bool) : v ∈ petVertList := by
  rcases v with ⟨i, b⟩
  simp only [petVertList, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, by cases b <;> simp⟩

private def petMaxMemList : Fin 10 → List (Fin 5 × Bool)
  | 0 => [(0, false), (1, false), (3, false), (2, true), (3, true), (4, true)]
  | 1 => [(1, false), (2, false), (4, false), (3, true), (4, true), (0, true)]
  | 2 => [(2, false), (3, false), (0, false), (4, true), (0, true), (1, true)]
  | 3 => [(3, false), (4, false), (1, false), (0, true), (1, true), (2, true)]
  | 4 => [(4, false), (0, false), (2, false), (1, true), (2, true), (3, true)]
  | 5 => [(0, false), (2, false), (3, true), (4, true)]
  | 6 => [(0, false), (3, false), (1, true), (2, true)]
  | 7 => [(1, false), (3, false), (0, true), (4, true)]
  | 8 => [(1, false), (4, false), (2, true), (3, true)]
  | 9 => [(2, false), (4, false), (0, true), (1, true)]

private lemma mem_petersenMaxSet_iff_mem_list (i : Fin 10) (v : Fin 5 × Bool) :
    v ∈ petersenMaxSet i ↔ v ∈ petMaxMemList i := by
  fin_cases i <;> simp [petersenMaxSet, petMaxMemList]

private lemma petersenMaxSet_gp_all :
    ∀ i : Fin 10, ∀ u ∈ petersenMaxSet i, ∀ v ∈ petersenMaxSet i, ∀ w ∈ petersenMaxSet i,
      u ≠ v → u ≠ w → v ≠ w →
        petersenGraph.Adj u w → petersenGraph.Adj w v → petersenGraph.Adj u v := by
  have hcheck : (List.finRange 10).all (fun i ↦
      (petMaxMemList i).all fun u ↦
      (petMaxMemList i).all fun v ↦
      (petMaxMemList i).all fun w ↦
        !decide (u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ petersenGraph.Adj u w ∧ petersenGraph.Adj w v) ||
          decide (petersenGraph.Adj u v)) = true := by decide
  intro i u hu v hv w hw huv huw hvw huw_a hwv_a
  have hi := List.all_eq_true.mp hcheck i (List.mem_finRange i)
  have h1 := List.all_eq_true.mp hi u ((mem_petersenMaxSet_iff_mem_list i u).mp hu)
  have h2 := List.all_eq_true.mp h1 v ((mem_petersenMaxSet_iff_mem_list i v).mp hv)
  have h3 := List.all_eq_true.mp h2 w ((mem_petersenMaxSet_iff_mem_list i w).mp hw)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    not_and] at h3
  exact h3.resolve_left (fun h ↦ h huv huw hvw huw_a hwv_a)

private lemma petersenMaxSet_gp (i : Fin 10) :
    IsGeneralPositionSet petersenGraph (petersenMaxSet i : Set (Fin 5 × Bool)) :=
  (isGeneralPositionSet_petersenGraph_iff (petersenMaxSet i)).mpr (petersenMaxSet_gp_all i)

private lemma petersenMaxSet_incomp (i j : Fin 10) (h : petersenMaxSet i ⊆ petersenMaxSet j) :
    i = j := by revert i j h; decide

private abbrev PetV := Fin 5 × Bool

private def petNonAdjStruct (u v : PetV) :
    Option (PetV × PetV × PetV × Fin 10 × Fin 10) :=
  let rem := petVertList.filter fun x ↦
    !decide (x = u) && !decide (x = v) &&
      !decide (petersenGraph.Adj u x) && !decide (petersenGraph.Adj v x)
  (rem.find? fun b ↦
    (rem.filter fun y ↦ decide (petersenGraph.Adj b y)).length == 2).bind fun b ↦
  let nbrs := rem.filter fun y ↦ decide (petersenGraph.Adj b y)
  (nbrs[0]?).bind fun a ↦
  (nbrs[1]?).bind fun c ↦
  ((List.finRange 10).find? fun i ↦
    decide (u ∈ petMaxMemList i) && decide (v ∈ petMaxMemList i) &&
      decide (b ∈ petMaxMemList i)).bind fun i ↦
  ((List.finRange 10).find? fun j ↦
    decide (u ∈ petMaxMemList j) && decide (v ∈ petMaxMemList j) &&
      decide (a ∈ petMaxMemList j) && decide (c ∈ petMaxMemList j)).map fun j ↦
  (b, a, c, i, j)

private def petNonAdjOk (u v : PetV) : Bool :=
  decide (u = v) || decide (petersenGraph.Adj u v) ||
    match petNonAdjStruct u v with
    | none => false
    | some (b, a, c, i, j) =>
      decide (petersenGraph.Adj a b) && decide (petersenGraph.Adj b c) &&
        decide (u ∈ petMaxMemList i) && decide (v ∈ petMaxMemList i) &&
        decide (b ∈ petMaxMemList i) &&
        decide (u ∈ petMaxMemList j) && decide (v ∈ petMaxMemList j) &&
        decide (a ∈ petMaxMemList j) && decide (c ∈ petMaxMemList j) &&
        petVertList.all fun x ↦
          !decide (x ≠ u ∧ x ≠ v ∧ ¬ petersenGraph.Adj u x ∧ ¬ petersenGraph.Adj v x) ||
            decide (x = b ∨ x = a ∨ x = c)

private lemma petersenMaxSet_covers {S : Finset (Fin 5 × Bool)}
    (hS : IsGeneralPositionSet petersenGraph (S : Set (Fin 5 × Bool))) :
    ∃ i : Fin 10, S ⊆ petersenMaxSet i := by
  have hp3 := (isGeneralPositionSet_petersenGraph_iff S).mp hS
  by_cases hlt : S.card ≤ 1
  · obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp hlt
    have hex : ∀ v : Fin 5 × Bool, ∃ i : Fin 10, v ∈ petersenMaxSet i := by decide
    obtain ⟨i, hi⟩ := hex x
    exact ⟨i, hx.trans (Finset.singleton_subset_iff.mpr hi)⟩
  · by_cases hadj : ∃ u ∈ S, ∃ v ∈ S, petersenGraph.Adj u v
    · obtain ⟨u, hu, v, hv, huv⟩ := hadj
      have hex : ∀ u v : Fin 5 × Bool, petersenGraph.Adj u v →
          ∃ i : Fin 10, ∀ x : Fin 5 × Bool,
            (x = u ∨ x = v ∨ (¬ petersenGraph.Adj u x ∧ ¬ petersenGraph.Adj v x)) →
              x ∈ petersenMaxSet i := by decide
      obtain ⟨i, hi⟩ := hex u v huv
      refine ⟨i, fun x hx ↦ hi x ?_⟩
      by_cases hxu : x = u; · exact Or.inl hxu
      by_cases hxv : x = v; · exact Or.inr (Or.inl hxv)
      have hnot : ∀ u v x : Fin 5 × Bool, petersenGraph.Adj u v → petersenGraph.Adj u x →
          ¬ petersenGraph.Adj x v := by decide
      refine Or.inr (Or.inr ⟨fun hux ↦ ?_, fun hvx ↦ ?_⟩)
      · exact hnot u v x huv hux
          (hp3 x hx v hv u hu hxv hxu (petersenGraph.ne_of_adj huv).symm hux.symm huv)
      · exact hnot v u x huv.symm hvx
          (hp3 x hx u hu v hv hxu hxv (petersenGraph.ne_of_adj huv) hvx.symm huv.symm)
    · push Not at hadj
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hall : (petVertList.all fun u ↦ petVertList.all fun v ↦ petNonAdjOk u v) = true := by
        decide
      have hok := List.all_eq_true.mp (List.all_eq_true.mp hall u (mem_petVertList u))
        v (mem_petVertList v)
      have hneuv : decide (u = v) = false := decide_eq_false huv
      have hnadj : decide (petersenGraph.Adj u v) = false := decide_eq_false (hadj u hu v hv)
      have hnv : petNonAdjStruct u v ≠ none := fun hn ↦ by
        simp [petNonAdjOk, hneuv, hnadj, hn] at hok
      obtain ⟨⟨b, a, c, i, j⟩, hst⟩ := Option.ne_none_iff_exists'.mp hnv
      simp only [petNonAdjOk, hst, hneuv, hnadj, Bool.false_or,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not, not_and] at hok
      rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hbc⟩, hui⟩, hvi⟩, hbi⟩, huj⟩, hvj⟩, haj⟩, hcj⟩, hR⟩
      rw [← mem_petersenMaxSet_iff_mem_list] at hui hvi hbi huj hvj haj hcj
      by_cases hbS : b ∈ S
      · refine ⟨i, fun x hx ↦ ?_⟩
        by_cases hxu : x = u; · exact hxu ▸ hui
        by_cases hxv : x = v; · exact hxv ▸ hvi
        rcases (hR x (mem_petVertList x)).resolve_left (fun h ↦
          h hxu hxv (hadj u hu x hx) (hadj v hv x hx)) with rfl | rfl | rfl
        · exact hbi
        · exact absurd hab (hadj _ hx _ hbS)
        · exact absurd hbc.symm (hadj _ hx _ hbS)
      · refine ⟨j, fun x hx ↦ ?_⟩
        by_cases hxu : x = u; · exact hxu ▸ huj
        by_cases hxv : x = v; · exact hxv ▸ hvj
        rcases (hR x (mem_petVertList x)).resolve_left (fun h ↦
          h hxu hxv (hadj u hu x hx) (hadj v hv x hx)) with rfl | rfl | rfl
        · exact absurd hx hbS
        · exact haj
        · exact hcj

/-- Classification of the `10` maximal general position sets of `SimpleGraph.petersenGraph`. -/
theorem isMaximalGeneralPositionSet_petersenGraph_iff (S : Finset (Fin 5 × Bool)) :
    IsMaximalGeneralPositionSet petersenGraph (S : Set (Fin 5 × Bool)) ↔
      ∃ i : Fin 10, petersenMaxSet i = S := by
  classical
  rw [isMaximalGeneralPositionSet_iff]
  constructor
  · rintro ⟨hgp, hmax⟩
    obtain ⟨i, hi⟩ := petersenMaxSet_covers hgp
    exact ⟨i, Finset.coe_inj.mp (hmax (petersenMaxSet i) (Finset.coe_subset.mpr hi)
      (petersenMaxSet_gp i))⟩
  · rintro ⟨i, rfl⟩
    refine ⟨petersenMaxSet_gp i, fun T hST hT ↦ ?_⟩
    let _ : Fintype ↑T := Fintype.ofFinite ↑T
    let Tf : Finset (Fin 5 × Bool) := T.toFinset
    have hTf : (Tf : Set (Fin 5 × Bool)) = T := Set.coe_toFinset T
    obtain ⟨j, hj⟩ := petersenMaxSet_covers (hTf ▸ hT)
    have hij : i = j := petersenMaxSet_incomp i j fun x hx ↦
      hj (by rw [← Finset.mem_coe, hTf]; exact hST hx)
    subst hij
    rw [← hTf, Finset.coe_inj]
    exact Finset.Subset.antisymm hj fun x hx ↦ by rw [← Finset.mem_coe, hTf]; exact hST hx

private def petInter (I : Finset (Fin 10)) : Finset PetV :=
  Finset.univ.filter fun v ↦ ∀ i ∈ I, v ∈ petersenMaxSet i

private def petMemSets (v : PetV) : Finset (Fin 10) :=
  Finset.univ.filter fun i ↦ v ∈ petersenMaxSet i

private lemma mem_petInter_iff (I : Finset (Fin 10)) (v : PetV) :
    v ∈ petInter I ↔ I ⊆ petMemSets v := by
  simp [petInter, petMemSets, Finset.subset_iff]

private lemma petMemSets_card (v : PetV) : (petMemSets v).card = 5 := by revert v; decide

private lemma petInter_subset_mem {I : Finset (Fin 10)} {v : PetV}
    (hv : v ∈ petInter I) : I ⊆ petMemSets v := (mem_petInter_iff I v).mp hv

private lemma pet_table1_row_ge6 {k : ℕ} (hk : 6 ≤ k) (s : ℕ) :
    (((Finset.univ : Finset (Fin 10)).powersetCard k).filter fun I ↦
      (petInter I).card = s).card = if s = 0 then (10 : ℕ).choose k else 0 := by
  have hempty : ∀ I : Finset (Fin 10), I.card = k → petInter I = ∅ := fun I hI ↦
    Finset.eq_empty_of_forall_notMem fun v hv ↦ by
      have hle := Finset.card_le_card (petInter_subset_mem hv)
      rw [hI, petMemSets_card v] at hle; omega
  split_ifs with hs0
  · subst hs0
    rw [Finset.filter_true_of_mem (fun I hI ↦ by
      rw [hempty I (Finset.mem_powersetCard.mp hI).2, Finset.card_empty]),
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.filter_eq_empty_iff.mpr (fun I hI ↦ by
      rw [hempty I (Finset.mem_powersetCard.mp hI).2, Finset.card_empty]; exact Ne.symm hs0),
      Finset.card_empty]

private lemma pet_table1_row_4_or_5 {k : ℕ} (hk : k = 4 ∨ k = 5) (s : ℕ) :
    (((Finset.univ : Finset (Fin 10)).powersetCard k).filter fun I ↦
      (petInter I).card = s).card =
      if s = 1 then 10 * ((5 : ℕ).choose k)
      else if s = 0 then (10 : ℕ).choose k - 10 * ((5 : ℕ).choose k) else 0 := by
  classical
  let Pk := (Finset.univ : Finset (Fin 10)).powersetCard k
  have h4 : ∀ a b : PetV, a ≠ b → (petMemSets a ∩ petMemSets b).card ≤ 3 := by decide
  have h1 : ∀ (I : Finset (Fin 10)) (u v : PetV), k ≤ I.card →
      u ∈ petInter I → v ∈ petInter I → u = v := fun I u v hIk hu hv ↦ by
    by_contra hne
    have hle := Finset.card_le_card
      (Finset.subset_inter (petInter_subset_mem hu) (petInter_subset_mem hv))
    have := h4 u v hne; omega
  have hle1 : ∀ I ∈ Pk, (petInter I).card ≤ 1 := fun I hI ↦
    Finset.card_le_one.mpr fun u hu v hv ↦
      h1 I u v (by rw [(Finset.mem_powersetCard.mp hI).2]) hu hv
  have hS1 : (Pk.filter fun I ↦ (petInter I).card = 1).card = 10 * ((5 : ℕ).choose k) := by
    let dom := (Finset.univ : Finset PetV).sigma fun v ↦ (petMemSets v).powersetCard k
    have hdom : dom.card = 10 * ((5 : ℕ).choose k) := by
      simp [dom, Finset.card_sigma, petMemSets_card]
    rw [← hdom]; symm
    refine Finset.card_bij (fun p _ ↦ p.2) (fun ⟨v, I⟩ hp ↦ ?_)
      (fun ⟨v₁, I₁⟩ hp₁ ⟨v₂, I₂⟩ hp₂ h ↦ ?_) (fun I hI ↦ ?_)
    · simp only [dom, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard, true_and] at hp
      simp only [Pk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨hp.2, Finset.card_eq_one.mpr ⟨v, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨(mem_petInter_iff I v).mpr hp.1, fun u hu ↦
          h1 I u v (by rw [hp.2]) hu ((mem_petInter_iff I v).mpr hp.1)⟩⟩⟩
    · dsimp only at h; subst h
      simp only [dom, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powersetCard,
        true_and] at hp₁ hp₂
      have hv : v₁ = v₂ := h1 I₁ v₁ v₂ (by rw [hp₁.2])
        ((mem_petInter_iff I₁ v₁).mpr hp₁.1) ((mem_petInter_iff I₁ v₂).mpr hp₂.1)
      subst hv; rfl
    · simp only [Pk, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hI
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hI.2
      exact ⟨⟨v, I⟩, by simp [dom, petInter_subset_mem (hv ▸ Finset.mem_singleton_self v), hI.1],
        rfl⟩
  split_ifs with hs1 hs0
  · subst hs1; exact hS1
  · subst hs0
    have hpart := Finset.card_filter_add_card_filter_not (s := Pk)
      (p := fun I ↦ (petInter I).card = 1)
    have hnot : Pk.filter (fun I ↦ ¬ (petInter I).card = 1) =
        Pk.filter fun I ↦ (petInter I).card = 0 := by
      ext I; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hI, hne⟩ ↦ ⟨hI, by have := hle1 I hI; omega⟩, fun ⟨hI, h0⟩ ↦ ⟨hI, by omega⟩⟩
    rw [hnot, hS1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hpart
    have h10_4 : (10 : ℕ).choose 4 = 210 := by decide
    have h5_4 : (5 : ℕ).choose 4 = 5 := by decide
    have h10_5 : (10 : ℕ).choose 5 = 252 := by decide
    have h5_5 : (5 : ℕ).choose 5 = 1 := by decide
    rcases hk with rfl | rfl
    · rw [h10_4, h5_4] at hpart ⊢; dsimp only [Pk] at hpart; omega
    · rw [h10_5, h5_5] at hpart ⊢; dsimp only [Pk] at hpart; omega
  · rw [Finset.filter_eq_empty_iff.mpr (fun I hI ↦ by have := hle1 I hI; omega),
      Finset.card_empty]

private lemma petVertList_nodup : petVertList.Nodup := by decide

private def petPairCount (i j : Fin 10) : ℕ :=
  (petVertList.filter fun v ↦ decide (v ∈ petMaxMemList i ∧ v ∈ petMaxMemList j)).length

private lemma petInter_pair_card (i j : Fin 10) :
    (petInter {i, j}).card = petPairCount i j := by
  have hsub : (petVertList.filter fun v ↦
      decide (v ∈ petMaxMemList i ∧ v ∈ petMaxMemList j)).toFinset = petInter {i, j} := by
    ext v
    simp [petInter, mem_petVertList, mem_petersenMaxSet_iff_mem_list]
  rw [← hsub, List.toFinset_card_of_nodup (petVertList_nodup.filter _), petPairCount]

private def petPairs10 : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun i ↦
    ((List.finRange 10).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

private lemma petPairs10_nodup : petPairs10.Nodup := by decide

private lemma mem_petPairs10_iff (q : Fin 10 × Fin 10) : q ∈ petPairs10 ↔ q.1 < q.2 := by
  rcases q with ⟨i, j⟩
  simp only [petPairs10, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact hab
  · intro hij
    exact ⟨i, j, hij, rfl⟩

private def petTripleCount (i j k : Fin 10) : ℕ :=
  (petVertList.filter fun v ↦
    decide (v ∈ petMaxMemList i ∧ v ∈ petMaxMemList j ∧ v ∈ petMaxMemList k)).length

private lemma petInter_triple_card (i j k : Fin 10) :
    (petInter {i, j, k}).card = petTripleCount i j k := by
  have hsub : (petVertList.filter fun v ↦
      decide (v ∈ petMaxMemList i ∧ v ∈ petMaxMemList j ∧ v ∈ petMaxMemList k)).toFinset =
      petInter {i, j, k} := by
    ext v
    simp [petInter, mem_petVertList, mem_petersenMaxSet_iff_mem_list]
  rw [← hsub, List.toFinset_card_of_nodup (petVertList_nodup.filter _), petTripleCount]

private def petTriples10 : List (Fin 10 × Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun i ↦
    ((List.finRange 10).filter fun j ↦ decide (i < j)).flatMap fun j ↦
      ((List.finRange 10).filter fun k ↦ decide (j < k)).map fun k ↦ (i, j, k)

private lemma petTriples10_nodup : petTriples10.Nodup := by decide

private lemma mem_petTriples10_iff (t : Fin 10 × Fin 10 × Fin 10) :
    t ∈ petTriples10 ↔ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  rcases t with ⟨i, j, k⟩
  simp only [petTriples10, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨a, b, hab, c, hbc, h⟩
    rcases Prod.mk.inj h with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact ⟨hab, hbc⟩
  · rintro ⟨hij, hjk⟩
    exact ⟨i, j, hij, k, hjk, rfl⟩

private lemma eq_triple_of_card_three_fin {α : Type*} [LinearOrder α] {S : Finset α}
    (hS : S.card = 3) : ∃ a b c, a < b ∧ b < c ∧ S = {a, b, c} := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h1; have ha : a ∈ S := Finset.min'_mem S h1
  let S₁ := S.erase a
  have h2 : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  let b := S₁.min' h2; have hb₁ : b ∈ S₁ := Finset.min'_mem S₁ h2
  have hb : b ∈ S := Finset.mem_of_mem_erase hb₁
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) (Finset.ne_of_mem_erase hb₁).symm
  have hS₂ : (S₁.erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb₁, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc₂⟩ := Finset.card_eq_one.mp hS₂
  have hc₁ : c ∈ S₁ := Finset.mem_of_mem_erase (hc₂ ▸ Finset.mem_singleton_self c)
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le S₁ c hc₁)
    (Finset.ne_of_mem_erase (hc₂ ▸ Finset.mem_singleton_self c)).symm
  refine ⟨a, b, c, hab, hbc, (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact Finset.mem_of_mem_erase hc₁
  · rw [hS, Finset.card_insert_of_notMem (by simp [ne_of_lt hab, ne_of_lt (hab.trans hbc)]),
      Finset.card_pair (ne_of_lt hbc)]

private lemma pet_table1_row2 (s : ℕ) :
    (((Finset.univ : Finset (Fin 10)).powersetCard 2).filter fun I ↦
      (petInter I).card = s).card =
      if s = 0 then 5 else if s = 1 then 10 else if s = 3 then 30 else 0 := by
  let L := petPairs10.filter fun q ↦ decide (petPairCount q.1 q.2 = s)
  have hbij : L.toFinset.card =
      (((Finset.univ : Finset (Fin 10)).powersetCard 2).filter fun I ↦
        (petInter I).card = s).card := by
    refine Finset.card_bij (fun q _ ↦ ({q.1, q.2} : Finset (Fin 10))) ?_ ?_ ?_
    · intro q hq
      simp only [L, List.mem_toFinset, List.mem_filter, mem_petPairs10_iff,
        decide_eq_true_eq] at hq
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨Finset.card_pair (ne_of_lt hq.1), by rw [petInter_pair_card, hq.2]⟩
    · intro a ha b hb heq
      simp only [L, List.mem_toFinset, List.mem_filter, mem_petPairs10_iff] at ha hb
      have ha1 : a.1 ∈ ({b.1, b.2} : Finset (Fin 10)) := heq ▸ by simp
      have ha2 : a.2 ∈ ({b.1, b.2} : Finset (Fin 10)) := heq ▸ by simp
      have hb1 : b.1 ∈ ({a.1, a.2} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hb2 : b.2 ∈ ({a.1, a.2} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 hb1 hb2
      have ha1lt : a.1.val < a.2.val := ha.1
      have hb1lt : b.1.val < b.2.val := hb.1
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hI.1
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨(a, b), by simp [L, mem_petPairs10_iff, hlt, ← petInter_pair_card, hI.2], rfl⟩
      · refine ⟨(b, a), ?_, Finset.pair_comm b a⟩
        rw [Finset.pair_comm] at hI
        simp [L, mem_petPairs10_iff, hlt, ← petInter_pair_card, hI.2]
  rw [← hbij, List.toFinset_card_of_nodup (petPairs10_nodup.filter _)]
  split_ifs with hs0 hs1 hs3
  · subst hs0
    exact (by decide : (petPairs10.filter fun q ↦ decide (petPairCount q.1 q.2 = 0)).length = 5)
  · subst hs1
    exact (by decide : (petPairs10.filter fun q ↦ decide (petPairCount q.1 q.2 = 1)).length = 10)
  · subst hs3
    exact (by decide : (petPairs10.filter fun q ↦ decide (petPairCount q.1 q.2 = 3)).length = 30)
  · have hall : petPairs10.all (fun q ↦ decide (petPairCount q.1 q.2 = 0 ∨
        petPairCount q.1 q.2 = 1 ∨ petPairCount q.1 q.2 = 3)) = true := by decide
    have hnil : L = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      have hv := List.all_eq_true.mp hall q hq
      simp only [decide_eq_true_eq] at hv ⊢
      rcases hv with h | h | h <;> omega
    change L.length = 0
    rw [hnil]; rfl

private lemma pet_table1_row3 (s : ℕ) :
    (((Finset.univ : Finset (Fin 10)).powersetCard 3).filter fun I ↦
      (petInter I).card = s).card =
      if s = 0 then 50 else if s = 1 then 40 else if s = 2 then 30 else 0 := by
  let L := petTriples10.filter fun t ↦ decide (petTripleCount t.1 t.2.1 t.2.2 = s)
  have hbij : L.toFinset.card =
      (((Finset.univ : Finset (Fin 10)).powersetCard 3).filter fun I ↦
        (petInter I).card = s).card := by
    refine Finset.card_bij (fun t _ ↦ ({t.1, t.2.1, t.2.2} : Finset (Fin 10))) ?_ ?_ ?_
    · intro t ht
      simp only [L, List.mem_toFinset, List.mem_filter, mem_petTriples10_iff,
        decide_eq_true_eq] at ht
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      have hcard : ({t.1, t.2.1, t.2.2} : Finset (Fin 10)).card = 3 := by
        rw [Finset.card_insert_of_notMem
          (by simp [ne_of_lt ht.1.1, ne_of_lt (ht.1.1.trans ht.1.2)]),
          Finset.card_pair (ne_of_lt ht.1.2)]
      exact ⟨hcard, by rw [petInter_triple_card, ht.2]⟩
    · intro a ha b hb heq
      simp only [L, List.mem_toFinset, List.mem_filter, mem_petTriples10_iff] at ha hb
      have ha1 : a.1 ∈ ({b.1, b.2.1, b.2.2} : Finset (Fin 10)) := heq ▸ by simp
      have ha2 : a.2.1 ∈ ({b.1, b.2.1, b.2.2} : Finset (Fin 10)) := heq ▸ by simp
      have ha3 : a.2.2 ∈ ({b.1, b.2.1, b.2.2} : Finset (Fin 10)) := heq ▸ by simp
      have hb1 : b.1 ∈ ({a.1, a.2.1, a.2.2} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hb2 : b.2.1 ∈ ({a.1, a.2.1, a.2.2} : Finset (Fin 10)) := heq.symm ▸ by simp
      have hb3 : b.2.2 ∈ ({a.1, a.2.1, a.2.2} : Finset (Fin 10)) := heq.symm ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2 ha3 hb1 hb2 hb3
      have ha_12 : a.1.val < a.2.1.val := ha.1.1
      have ha_23 : a.2.1.val < a.2.2.val := ha.1.2
      have hb_12 : b.1.val < b.2.1.val := hb.1.1
      have hb_23 : b.2.1.val < b.2.2.val := hb.1.2
      exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hI
      obtain ⟨a, b, c, hab, hbc, rfl⟩ := eq_triple_of_card_three_fin hI.1
      exact ⟨(a, b, c), by
        simp [L, mem_petTriples10_iff, hab, hbc, ← petInter_triple_card, hI.2], rfl⟩
  rw [← hbij, List.toFinset_card_of_nodup (petTriples10_nodup.filter _)]
  split_ifs with hs0 hs1 hs2
  · subst hs0
    exact (by
      decide : (petTriples10.filter fun t ↦ decide (petTripleCount t.1 t.2.1 t.2.2 = 0)).length =
        50)
  · subst hs1
    exact (by
      decide : (petTriples10.filter fun t ↦ decide (petTripleCount t.1 t.2.1 t.2.2 = 1)).length =
        40)
  · subst hs2
    exact (by
      decide : (petTriples10.filter fun t ↦ decide (petTripleCount t.1 t.2.1 t.2.2 = 2)).length =
        30)
  · have hall : petTriples10.all (fun t ↦ decide (petTripleCount t.1 t.2.1 t.2.2 ≤ 2)) = true := by
      decide
    have hnil : L = [] := by
      rw [List.filter_eq_nil_iff]
      intro t ht
      have hv := List.all_eq_true.mp hall t ht
      simp only [decide_eq_true_eq] at hv ⊢
      omega
    change L.length = 0
    rw [hnil]; rfl

/-- Number of `k`-element subfamilies (`2 ≤ k ≤ 10`) of the `10` maximal general position sets
`petersenMaxSet` whose common vertex set has cardinality `s`. -/
theorem petersenGraph_intersection_table (k s : ℕ) (hk : 2 ≤ k) (hk10 : k ≤ 10) :
    (((Finset.univ : Finset (Fin 10)).powersetCard k).filter fun I ↦
      (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i).card = s).card =
      match k, s with
      | 2, 0 => 5  | 2, 1 => 10 | 2, 3 => 30
      | 3, 0 => 50 | 3, 1 => 40 | 3, 2 => 30
      | 4, 0 => 160 | 4, 1 => 50
      | 5, 0 => 242 | 5, 1 => 10
      | 6, 0 => 210 | 7, 0 => 120 | 8, 0 => 45 | 9, 0 => 10 | 10, 0 => 1
      | _, _ => 0 := by
  change (((Finset.univ : Finset (Fin 10)).powersetCard k).filter fun I ↦
      (petInter I).card = s).card = _
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by
    omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [pet_table1_row2 s]; rcases s with _ | _ | _ | _ | s <;> simp
  · rw [pet_table1_row3 s]; rcases s with _ | _ | _ | s <;> simp
  · rw [pet_table1_row_4_or_5 (Or.inl rfl) s]
    have h10 : (10 : ℕ).choose 4 = 210 := by decide
    rcases s with _ | _ | s <;> simp [h10]
  · rw [pet_table1_row_4_or_5 (Or.inr rfl) s]
    have h10 : (10 : ℕ).choose 5 = 252 := by decide
    rcases s with _ | _ | s <;> simp [h10]
  · rw [pet_table1_row_ge6 (by omega) s]
    have h10 : (10 : ℕ).choose 6 = 210 := by decide
    rcases s with _ | s <;> simp [h10]
  · rw [pet_table1_row_ge6 (by omega) s]
    have h10 : (10 : ℕ).choose 7 = 120 := by decide
    rcases s with _ | s <;> simp [h10]
  · rw [pet_table1_row_ge6 (by omega) s]
    have h10 : (10 : ℕ).choose 8 = 45 := by decide
    rcases s with _ | s <;> simp [h10]
  · rw [pet_table1_row_ge6 (by omega) s]
    rcases s with _ | s <;> simp
  · rw [pet_table1_row_ge6 (by omega) s]
    rcases s with _ | s <;> simp

private lemma pet_sum_k (k : ℕ) (hk : 2 ≤ k) (hk10 : k ≤ 10) :
    ∑ I ∈ (Finset.univ : Finset (Fin 10)).powersetCard k,
        (1 + Polynomial.X : Polynomial ℤ) ^
          (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i).card =
      ∑ s ∈ Finset.range 6,
        (((Finset.univ : Finset (Fin 10)).powersetCard k).filter fun I ↦
          (Finset.univ.filter fun v : Fin 5 × Bool ↦
            ∀ i ∈ I, v ∈ petersenMaxSet i).card = s).card •
          (1 + Polynomial.X : Polynomial ℤ) ^ s := by
  classical
  let Pk := (Finset.univ : Finset (Fin 10)).powersetCard k
  let sz : Finset (Fin 10) → ℕ := fun I ↦
    (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i).card
  have hle : ∀ I ∈ Pk, sz I ∈ Finset.range 6 := by
    intro I hI
    obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp
      (by rw [(Finset.mem_powersetCard.mp hI).2]; omega : 1 < I.card)
    have hsub : (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i) ⊆
        petersenMaxSet i₀ ∩ petersenMaxSet i₁ := fun v hv ↦
      Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hv).2 i₀ hi₀, (Finset.mem_filter.mp hv).2 i₁ hi₁⟩
    have h3 : ∀ a b : Fin 10, a ≠ b → (petersenMaxSet a ∩ petersenMaxSet b).card ≤ 3 := by
      decide
    have hcard_le := (Finset.card_le_card hsub).trans (h3 i₀ i₁ hne)
    exact Finset.mem_range.mpr (by dsimp [sz]; omega)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Pk) (t := Finset.range 6) (g := sz)
    (f := fun I ↦ (1 + Polynomial.X : Polynomial ℤ) ^ sz I) hle]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]), Finset.sum_const]

private def petTabVal : ℕ → ℕ → ℕ
  | 2, 0 => 5   | 2, 1 => 10 | 2, 3 => 30
  | 3, 0 => 50  | 3, 1 => 40 | 3, 2 => 30
  | 4, 0 => 160 | 4, 1 => 50
  | 5, 0 => 242 | 5, 1 => 10
  | 6, 0 => 210 | 7, 0 => 120 | 8, 0 => 45 | 9, 0 => 10 | 10, 0 => 1
  | _, _ => 0

/-- The general position polynomial of the Petersen graph:
`ψ(P) = 1 + 10 x + 45 x^2 + 90 x^3 + 80 x^4 + 30 x^5 + 5 x^6`. -/
theorem generalPositionPoly_petersenGraph :
    generalPositionPoly SimpleGraph.petersenGraph =
      1 + (10 : ℤ) • Polynomial.X + (45 : ℤ) • Polynomial.X ^ 2 +
        (90 : ℤ) • Polynomial.X ^ 3 + (80 : ℤ) • Polynomial.X ^ 4 +
        (30 : ℤ) • Polynomial.X ^ 5 + (5 : ℤ) • Polynomial.X ^ 6 := by
  have hie := (generalPositionPoly_eq_inclusionExclusion SimpleGraph.petersenGraph
    petersenMaxSet isMaximalGeneralPositionSet_petersenGraph_iff).2
  rw [hie, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
  have h1 : ∑ I ∈ (Finset.univ : Finset (Fin 10)).powersetCard 1,
      (1 + Polynomial.X : Polynomial ℤ) ^
        (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i).card =
      (5 : ℤ) * (1 + Polynomial.X : Polynomial ℤ) ^ 6 +
        (5 : ℤ) * (1 + Polynomial.X : Polynomial ℤ) ^ 4 := by
    have hbij : ((Finset.univ : Finset (Fin 10)).powersetCard 1) =
        (Finset.univ : Finset (Fin 10)).map
          ⟨fun i ↦ ({i} : Finset (Fin 10)), Finset.singleton_injective⟩ := by
      ext I; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h ↦ let ⟨i, hi⟩ := Finset.card_eq_one.mp h; ⟨i, Finset.mem_univ i, hi.symm⟩,
        fun ⟨i, _, hi⟩ ↦ by rw [← hi]; simp⟩
    rw [hbij, Finset.sum_map]
    have hcard_i : ∀ i : Fin 10,
        (Finset.univ.filter fun v : Fin 5 × Bool ↦ v ∈ petersenMaxSet i).card =
          (petersenMaxSet i).card := fun i ↦ by congr 1; ext v; simp
    simp only [Function.Embedding.coeFn_mk, Finset.mem_singleton, forall_eq, hcard_i]
    have hcard_val : ∀ i : Fin 10,
        (petersenMaxSet i).card = if i.val < 5 then 6 else 4 := by decide
    simp_rw [hcard_val]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 10))
      (fun i ↦ i.val < 5)
      (fun i ↦ (1 + Polynomial.X : Polynomial ℤ) ^ (if i.val < 5 then 6 else 4))
    have hc1 : (Finset.univ.filter fun i : Fin 10 ↦ i.val < 5).card = 5 := by decide
    have hc2 : (Finset.univ.filter fun i : Fin 10 ↦ ¬ i.val < 5).card = 5 := by decide
    have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ i.val < 5),
        (1 + Polynomial.X : Polynomial ℤ) ^ (if i.val < 5 then 6 else 4) =
        (5 : ℤ) * (1 + Polynomial.X : Polynomial ℤ) ^ 6 := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_filter.mp hi).2 h)]),
        Finset.sum_const, hc1, nsmul_eq_mul]; norm_cast
    have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin 10 ↦ ¬ i.val < 5),
        (1 + Polynomial.X : Polynomial ℤ) ^ (if i.val < 5 then 6 else 4) =
        (5 : ℤ) * (1 + Polynomial.X : Polynomial ℤ) ^ 4 := by
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_filter.mp hi).2)]),
        Finset.sum_const, hc2, nsmul_eq_mul]; norm_cast
    rw [← hsplit, hA, hB]
  rw [h1]
  have htab : ∀ k : ℕ, 2 ≤ k → k ≤ 10 →
      ∑ I ∈ (Finset.univ : Finset (Fin 10)).powersetCard k,
          (1 + Polynomial.X : Polynomial ℤ) ^
            (Finset.univ.filter fun v : Fin 5 × Bool ↦ ∀ i ∈ I, v ∈ petersenMaxSet i).card =
        ∑ s ∈ Finset.range 6, petTabVal k s • (1 + Polynomial.X : Polynomial ℤ) ^ s := by
    intro k hk hk10
    rw [pet_sum_k k hk hk10]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [petersenGraph_intersection_table k s hk hk10]
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rcases s with _ | _ | _ | _ | _ | s <;> rfl)
  rw [htab 2 (by omega) (by omega), htab 3 (by omega) (by omega),
    htab 4 (by omega) (by omega), htab 5 (by omega) (by omega),
    htab 6 (by omega) (by omega), htab 7 (by omega) (by omega),
    htab 8 (by omega) (by omega), htab 9 (by omega) (by omega),
    htab 10 (by omega) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, petTabVal, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.cast_zero, zero_mul]
  ring

/-- The general position polynomial of the Kneser graph `K(5, 2)` equals that of `petersenGraph`.
-/
theorem generalPositionPoly_kneserGraph_fin_five_two :
    generalPositionPoly (SimpleGraph.kneserGraph (Fin 5) 2) =
      1 + (10 : ℤ) • Polynomial.X + (45 : ℤ) • Polynomial.X ^ 2 +
        (90 : ℤ) • Polynomial.X ^ 3 + (80 : ℤ) • Polynomial.X ^ 4 +
        (30 : ℤ) • Polynomial.X ^ 5 + (5 : ℤ) • Polynomial.X ^ 6 := by
  rw [← Iso.generalPositionPoly_eq petersenGraphIsoKneser, generalPositionPoly_petersenGraph]

/-- The general position number of `SimpleGraph.petersenGraph` is `6`. -/
theorem generalPositionNum_petersenGraph :
    generalPositionNum SimpleGraph.petersenGraph = 6 := by
  rw [← natDegree_generalPositionPoly, generalPositionPoly_petersenGraph]
  have hdeg : (1 + (10 : ℤ) • Polynomial.X + (45 : ℤ) • Polynomial.X ^ 2 +
      (90 : ℤ) • Polynomial.X ^ 3 + (80 : ℤ) • Polynomial.X ^ 4 +
      (30 : ℤ) • Polynomial.X ^ 5 + (5 : ℤ) • Polynomial.X ^ 6 : Polynomial ℤ) =
      Polynomial.C 1 + Polynomial.C 10 * Polynomial.X + Polynomial.C 45 * Polynomial.X ^ 2 +
        Polynomial.C 90 * Polynomial.X ^ 3 + Polynomial.C 80 * Polynomial.X ^ 4 +
        Polynomial.C 30 * Polynomial.X ^ 5 + Polynomial.C 5 * Polynomial.X ^ 6 := by
    simp only [Polynomial.C_ofNat, map_one, zsmul_eq_mul, Int.cast_ofNat]
  rw [hdeg]; compute_degree!

end PetersenGraph

end Papers.arxiv_2401_05696
