module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10347.Subshifts

import Mathlib.Data.Nat.Pairing

/-!
# Fixed Points and Effective Products and Disjoint Unions of SFTs

Formalizes the decidable fixed-point property (`prop:decidable-fixed-points`), computable direct
product presentations (`lem:products`), and computable disjoint-union presentations
(`lem:disjoint-unions`).

## Main declarations

* `Papers.arxiv_2401_10347.HasFixedPoint`,
  `Papers.arxiv_2401_10347.decidableOnPresentations_hasFixedPoint`: the property of containing a
  shift-invariant configuration and its presentation-level decidability
  (`prop:decidable-fixed-points`).
* `Papers.arxiv_2401_10347.SFTPresentation.prodPresentation`,
  `Papers.arxiv_2401_10347.SFTPresentation.primrec₂_prodPresentation`,
  `Papers.arxiv_2401_10347.SFTPresentation.toSubshift_prodPresentation_equiv`: primitive
  recursive product presentations (`lem:products`).
* `Papers.arxiv_2401_10347.SFTPresentation.sumPresentation`,
  `Papers.arxiv_2401_10347.SFTPresentation.primrec₂_sumPresentation`,
  `Papers.arxiv_2401_10347.SFTPresentation.toSubshift_sumPresentation_equiv`: primitive
  recursive disjoint-union presentations (`lem:disjoint-unions`).

## Source correspondence

* `main.tex` (`arXiv:2401.10347`):
  - `prop:decidable-fixed-points` (lines 156–171),
  - `lem:products` (lines 174–195),
  - `lem:disjoint-unions` (lines 198–204).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Papers.arxiv_2401_10347

/-! ### 1. Fixed points and decidability (`prop:decidable-fixed-points`) -/

/-- A subshift `X : MulSubshift A G` **has a fixed point** if it contains a configuration
invariant under every shift `mulShift g`. -/
def HasFixedPoint {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) : Prop :=
  ∃ x ∈ X, ∀ g : G, mulShift g x = x

theorem hasFixedPoint_def {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) :
    HasFixedPoint X = (∃ x ∈ X, ∀ g : G, mulShift g x = x) := by rfl

@[simp]
theorem hasFixedPoint_iff {A G : Type*} [TopologicalSpace A] [Monoid G] {X : MulSubshift A G} :
    HasFixedPoint X ↔ ∃ x ∈ X, ∀ g : G, mulShift g x = x := Iff.rfl

theorem hasFixedPoint_iff_exists_const {A G : Type*} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} :
    HasFixedPoint X ↔ ∃ a : A, (fun _ : G ↦ a) ∈ X := by
  constructor
  · rintro ⟨x, hx, hfix⟩
    refine ⟨x 1, ?_⟩
    convert hx using 1
    funext g
    simpa [mulShift_apply] using (congrFun (hfix g) 1).symm
  · rintro ⟨a, ha⟩
    exact ⟨fun _ ↦ a, ha, fun _ ↦ rfl⟩

theorem HasFixedPoint.of_isMorphism {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Monoid G] {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y}
    (hΦ : X.IsMorphism Y Φ) (hX : HasFixedPoint X) :
    HasFixedPoint Y := by
  rcases hX with ⟨x, hx, hfix⟩
  refine ⟨(Φ ⟨x, hx⟩).1, (Φ ⟨x, hx⟩).2, fun g ↦ ?_⟩
  have heq : X.restrictShift g ⟨x, hx⟩ = ⟨x, hx⟩ := Subtype.ext (hfix g)
  have hres := congrArg Subtype.val (hΦ.2 g ⟨x, hx⟩)
  rw [heq] at hres
  exact hres.symm

theorem HasFixedPoint.of_isFactorMap {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Monoid G] {X : MulSubshift A G} {Y : MulSubshift B G} {Φ : X → Y}
    (hΦ : X.IsFactorMap Y Φ) (hX : HasFixedPoint X) :
    HasFixedPoint Y :=
  hX.of_isMorphism hΦ.1

theorem isDynamicalProperty_hasFixedPoint (G : Type*) [Monoid G] :
    IsDynamicalProperty G HasFixedPoint := by
  rw [isDynamicalProperty_def]
  intro _ _ _ _ _ _ _ _ _ _ e hX
  exact HasFixedPoint.of_isMorphism e.isMorphism hX

theorem not_hasFixedPoint_bot {A G : Type*} [TopologicalSpace A] [Monoid G] :
    ¬ HasFixedPoint (⊥ : MulSubshift A G) := by
  rintro ⟨_, hx, _⟩
  exact hx

theorem isNontrivialOnSFTs_hasFixedPoint (G : Type*) [Monoid G] [IsLeftCancelMul G] :
    IsNontrivialOnSFTs G HasFixedPoint := by
  rw [isNontrivialOnSFTs_def]
  exact ⟨⟨Bool, inferInstance, inferInstance, inferInstance, ⊤, isSFT_top,
      fun _ ↦ false, trivial, fun _ ↦ rfl⟩,
    ⟨Bool, inferInstance, inferInstance, inferInstance, ⊥, isSFT_bot,
      not_hasFixedPoint_bot⟩⟩

/-- Proposition (`prop:decidable-fixed-points`): for any group `G` and finite generating map `gen`,
the property `HasFixedPoint` is decidable from `G`-SFT presentations. -/
theorem decidableOnPresentations_hasFixedPoint {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) :
    DecidableOnPresentations gen HasFixedPoint := by
  have ha : PrimrecRel (fun (xy : FreeMonoid ι × ℕ) (a : ℕ) ↦ xy.2 = a) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hp : PrimrecRel (fun (p : PatternPresentation ι) (a : ℕ) ↦
      ∀ xy ∈ p.toList, xy.2 = a) :=
    (PrimrecRel.forall_mem_list ha).comp
      (PatternPresentation.primrec_toList.comp Primrec.fst) Primrec.snd
  have hP : PrimrecRel (fun (a : ℕ) (P : SFTPresentation ι) ↦
      ∀ p ∈ P.forbiddenList, ¬ ∀ xy ∈ p.toList, xy.2 = a) :=
    (PrimrecRel.forall_mem_list hp.not).comp
      (SFTPresentation.primrec_forbiddenList.comp Primrec.snd) Primrec.fst
  have hex : PrimrecPred fun P : SFTPresentation ι ↦
      ∃ a ∈ P.alphabetList, ∀ p ∈ P.forbiddenList, ¬ ∀ xy ∈ p.toList, xy.2 = a :=
    (PrimrecRel.exists_mem_list hP).comp SFTPresentation.primrec_alphabetList Primrec.id
  rw [decidableOnPresentations_def]
  refine hex.computablePred.of_eq fun P ↦ ?_
  rw [hasFixedPoint_iff_exists_const]
  constructor
  · rintro ⟨a, haA, hok⟩
    refine ⟨⟨a, SFTPresentation.mem_alphabetList_iff.mp haA⟩,
      SFTPresentation.mem_toSubshift_iff.mpr fun p hp g hoc ↦ ?_⟩
    refine hok p (SFTPresentation.mem_forbiddenList_iff.mpr hp) fun xy hxy ↦ ?_
    rw [PatternPresentation.mem_toList_iff] at hxy
    have hcfg := PatternPresentation.occursIn_iff.mp hoc xy.1 hxy.1
    exact hxy.2.trans hcfg.symm
  · rintro ⟨a, ha⟩
    rw [SFTPresentation.mem_toSubshift_iff] at ha
    refine ⟨a.val, SFTPresentation.mem_alphabetList_iff.mpr a.mem, fun p hp hconst ↦ ?_⟩
    refine ha p (SFTPresentation.mem_forbiddenList_iff.mp hp) 1
      (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
    exact (hconst (w, p.config w) (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩)).symm

namespace SFTPresentation

section SharedHelpers

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

private lemma nodupKeys_toList (p : PatternPresentation ι) :
    (p.toList.map Prod.fst).Nodup := by
  refine (List.nodup_map_iff_inj_on p.nodup_toList).mpr fun x hx y hy hxy ↦ ?_
  rw [PatternPresentation.mem_toList_iff] at hx hy
  exact Prod.ext hxy (hx.2.trans (hxy ▸ hy.2.symm))

private lemma toList_fst_toFinset_eq (p : PatternPresentation ι) :
    (p.toList.map Prod.fst).toFinset = p.support := by
  ext w
  simp only [List.mem_toFinset, List.mem_map, Prod.exists, PatternPresentation.mem_toList_iff]
  exact ⟨fun ⟨_, _, ⟨hw, _⟩, h⟩ ↦ h ▸ hw, fun hw ↦ ⟨w, p.config w, ⟨hw, rfl⟩, rfl⟩⟩

omit [Primcodable ι] in
private lemma ofList_config_of_keyEq {l : List (FreeMonoid ι × ℕ)}
    (hl : (l.map Prod.fst).Nodup) {w : FreeMonoid ι} {a : ℕ} (hmem : (w, a) ∈ l) :
    (PatternPresentation.ofList l).config w = a :=
  PatternPresentation.ofList_config_of_nodupKeys hl hmem

private lemma continuous_discrete_map {A B G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] {f : A → B} {S : Set (G → A)} {T : Set (G → B)}
    (hf : ∀ x ∈ S, (fun g ↦ f (x g)) ∈ T) :
    Continuous (fun x : S ↦ (⟨fun g ↦ f (x.1 g), hf x.1 x.2⟩ : T)) :=
  ((continuous_pi fun g ↦ continuous_of_discreteTopology.comp
    ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _)

end SharedHelpers

/-! ### 2. Effective direct product of SFT presentations (`lem:products`) -/

section ProductPresentation

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

private def liftCoordPatterns (pairCoord : ℕ → ℕ → ℕ) (C : List ℕ)
    (p : PatternPresentation ι) : List (PatternPresentation ι) :=
  p.toList.foldr
    (fun wa acc ↦ acc.flatMap fun s ↦ C.map fun c ↦ s.insert wa.1 (pairCoord wa.2 c))
    [PatternPresentation.empty]

omit [Primcodable ι] in
private lemma mem_foldr_liftCoord_iff (pairCoord : ℕ → ℕ → ℕ) {C : List ℕ}
    {l : List (FreeMonoid ι × ℕ)} (hl : (l.map Prod.fst).Nodup) {r : PatternPresentation ι} :
    r ∈ l.foldr
        (fun wa acc ↦ acc.flatMap fun s ↦ C.map fun c ↦ s.insert wa.1 (pairCoord wa.2 c))
        [PatternPresentation.empty] ↔
      r.support = (l.map Prod.fst).toFinset ∧
        ∀ wa ∈ l, ∃ c ∈ C, r.config wa.1 = pairCoord wa.2 c := by
  induction l generalizing r with
  | nil =>
    simp only [List.foldr_nil, List.mem_singleton, List.map_nil, List.toFinset_nil,
      List.not_mem_nil, false_implies, implies_true, and_true]
    constructor
    · intro h
      rw [h, PatternPresentation.empty_support]
    · intro h
      ext w
      · rw [h, PatternPresentation.empty_support]
      · rw [r.default_outside w (h ▸ Finset.notMem_empty w), PatternPresentation.empty_config]
  | cons wa tl ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    simp only [List.foldr_cons, List.mem_flatMap, List.mem_map] at *
    constructor
    · rintro ⟨s, hs, c, hc, rfl⟩
      obtain ⟨hsupp, hcfg⟩ := (ih hl.2).mp hs
      refine ⟨by simp [hsupp], fun xy hxy ↦ ?_⟩
      rcases List.mem_cons.mp hxy with rfl | htl
      · exact ⟨c, hc, PatternPresentation.insert_config_self _ _ _⟩
      · have hne : xy.1 ≠ wa.1 := fun h ↦ hl.1 ⟨xy, htl, h⟩
        simpa [PatternPresentation.insert_config_of_ne _ _ hne] using hcfg xy htl
    · rintro ⟨hsupp, hcfg⟩
      obtain ⟨c, hcC, hcw⟩ := hcfg wa List.mem_cons_self
      let s := r.erase wa.1
      have hsupp₀ : s.support = (tl.map Prod.fst).toFinset := by
        rw [PatternPresentation.erase_support, hsupp, List.map_cons, List.toFinset_cons]
        exact Finset.erase_insert (mt (fun hm ↦ by simpa [List.mem_toFinset] using hm) hl.1)
      have hs : s ∈ tl.foldr
          (fun xy acc ↦ acc.flatMap fun t ↦ C.map fun d ↦ t.insert xy.1 (pairCoord xy.2 d))
          [PatternPresentation.empty] := (ih hl.2).mpr ⟨hsupp₀, fun xy hxy ↦ by
        have hne : xy.1 ≠ wa.1 := fun h ↦ hl.1 ⟨xy, hxy, h⟩
        rw [PatternPresentation.erase_config_of_ne r hne]
        exact hcfg xy (List.mem_cons_of_mem wa hxy)⟩
      refine ⟨s, hs, c, hcC, ?_⟩
      ext u
      · rw [PatternPresentation.insert_support, hsupp₀, hsupp, List.map_cons, List.toFinset_cons]
      · by_cases hu : u = wa.1
        · subst hu; simp [hcw]
        · rw [PatternPresentation.insert_config_of_ne s _ hu,
            PatternPresentation.erase_config_of_ne r hu]

private lemma mem_liftCoordPatterns_iff {pairCoord : ℕ → ℕ → ℕ} {C : List ℕ}
    {p r : PatternPresentation ι} :
    r ∈ liftCoordPatterns pairCoord C p ↔
      r.support = p.support ∧
        ∀ w ∈ p.support, ∃ c ∈ C, r.config w = pairCoord (p.config w) c := by
  rw [liftCoordPatterns, mem_foldr_liftCoord_iff pairCoord (nodupKeys_toList p),
    toList_fst_toFinset_eq]
  refine and_congr Iff.rfl ⟨fun h w hw ↦ ?_, fun h wa hwa ↦ ?_⟩
  · exact h (w, p.config w) (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩)
  · rw [PatternPresentation.mem_toList_iff] at hwa
    simpa [hwa.2] using h wa.1 hwa.1

private lemma primrec₂_liftCoordPatterns {pairCoord : ℕ → ℕ → ℕ} (hp : Primrec₂ pairCoord) :
    Primrec₂ (liftCoordPatterns (ι := ι) pairCoord) := by
  let hins : Primrec₂
      (fun (q : ((List ℕ × List (FreeMonoid ι × ℕ)) ×
          ((FreeMonoid ι × ℕ) × List (PatternPresentation ι))) × PatternPresentation ι)
          (c : ℕ) ↦
        q.2.insert q.1.2.1.1 (pairCoord q.1.2.1.2 c)) :=
    Primrec₂.mk (PatternPresentation.primrec_insert.comp
      (Primrec.pair (Primrec.snd.comp Primrec.fst)
        (Primrec.pair
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
          (hp.comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
            Primrec.snd))))
  have hinner : Primrec₂
      (fun (r : (List ℕ × List (FreeMonoid ι × ℕ)) ×
          ((FreeMonoid ι × ℕ) × List (PatternPresentation ι))) (s : PatternPresentation ι) ↦
        r.1.1.map fun c ↦ s.insert r.2.1.1 (pairCoord r.2.1.2 c)) :=
    (Primrec.list_map (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) hins).to₂
  have hstep : Primrec₂
      (fun (a : List ℕ × List (FreeMonoid ι × ℕ))
          (bacc : (FreeMonoid ι × ℕ) × List (PatternPresentation ι)) ↦
        bacc.2.flatMap fun s ↦ a.1.map fun c ↦ s.insert bacc.1.1 (pairCoord bacc.1.2 c)) :=
    (Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) hinner).to₂
  have hfold : Primrec (fun a : List ℕ × List (FreeMonoid ι × ℕ) ↦
      a.2.foldr (fun wa acc ↦ acc.flatMap fun s ↦ a.1.map fun c ↦ s.insert wa.1 (pairCoord wa.2 c))
        [PatternPresentation.empty]) :=
    Primrec.list_foldr Primrec.snd (Primrec.const [PatternPresentation.empty]) hstep
  exact (hfold.comp (Primrec.pair Primrec.fst
    (PatternPresentation.primrec_toList.comp Primrec.snd))).to₂.of_eq fun _ _ ↦ rfl

/-- Direct product presentation of two SFT presentations `P` and `Q` (`lem:products`), encoding
symbol pairs `(a, b)` as `Nat.pair a b`. -/
def prodPresentation (P Q : SFTPresentation ι) : SFTPresentation ι :=
  SFTPresentation.ofLists
    (P.alphabetList.flatMap fun a ↦ Q.alphabetList.map fun b ↦ Nat.pair a b)
    ((P.forbiddenList.flatMap (liftCoordPatterns Nat.pair Q.alphabetList)) ++
      (Q.forbiddenList.flatMap (liftCoordPatterns (fun b a ↦ Nat.pair a b) P.alphabetList)))

@[simp]
theorem prodPresentation_alphabet (P Q : SFTPresentation ι) :
    (P.prodPresentation Q).alphabet =
      (P.alphabetList.flatMap fun a ↦ Q.alphabetList.map fun b ↦ Nat.pair a b).toFinset := by
  rw [prodPresentation, ofLists_alphabet]

theorem mem_prodPresentation_alphabet_iff {P Q : SFTPresentation ι} {c : ℕ} :
    c ∈ (P.prodPresentation Q).alphabet ↔
      (Nat.unpair c).1 ∈ P.alphabet ∧ (Nat.unpair c).2 ∈ Q.alphabet := by
  simp only [prodPresentation_alphabet, List.mem_toFinset, List.mem_flatMap, List.mem_map,
    mem_alphabetList_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    simpa [Nat.unpair_pair] using ⟨ha, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(Nat.unpair c).1, h1, (Nat.unpair c).2, h2, Nat.pair_unpair c⟩

theorem primrec₂_prodPresentation : Primrec₂ (prodPresentation (ι := ι)) := by
  have halph : Primrec₂ (fun P Q : SFTPresentation ι ↦
      P.alphabetList.flatMap fun a ↦ Q.alphabetList.map fun b ↦ Nat.pair a b) :=
    (Primrec.list_flatMap (primrec_alphabetList.comp Primrec.fst)
      (Primrec.list_map (primrec_alphabetList.comp (Primrec.snd.comp Primrec.fst))
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂
  have h1 : Primrec₂ (fun P Q : SFTPresentation ι ↦
      P.forbiddenList.flatMap (liftCoordPatterns Nat.pair Q.alphabetList)) :=
    (Primrec.list_flatMap (primrec_forbiddenList.comp Primrec.fst)
      ((primrec₂_liftCoordPatterns Primrec₂.natPair).comp
        (primrec_alphabetList.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).to₂
  have h2 : Primrec₂ (fun P Q : SFTPresentation ι ↦
      Q.forbiddenList.flatMap (liftCoordPatterns (fun b a ↦ Nat.pair a b) P.alphabetList)) :=
    (Primrec.list_flatMap (primrec_forbiddenList.comp Primrec.snd)
      ((primrec₂_liftCoordPatterns Primrec₂.natPair.swap).comp
        (primrec_alphabetList.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd).to₂).to₂
  have hforb := Primrec.list_append.comp₂ h1 h2
  exact primrec_ofLists.comp₂ halph hforb

theorem mem_prodPresentation_toNatSet_iff {G : Type*} [Group G] (gen : ι → G)
    {P Q : SFTPresentation ι} {z : G → ℕ} :
    z ∈ (P.prodPresentation Q).toNatSet gen ↔
      (fun g ↦ (Nat.unpair (z g)).1) ∈ P.toNatSet gen ∧
        (fun g ↦ (Nat.unpair (z g)).2) ∈ Q.toNatSet gen := by
  simp only [mem_toNatSet_iff, mem_prodPresentation_alphabet_iff]
  constructor
  · rintro ⟨hzA, hzF⟩
    refine ⟨⟨fun g ↦ (hzA g).1, fun p hp g hoc ↦ ?_⟩,
        ⟨fun g ↦ (hzA g).2, fun q hq g hoc ↦ ?_⟩⟩
    · let r := PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, z (g * evalWord gen wa.1)))
      have hr_nodup : ((p.toList.map fun wa ↦ (wa.1, z (g * evalWord gen wa.1))).map
          Prod.fst).Nodup := by
        rw [List.map_map]
        have hfst : (Prod.fst ∘ fun wa : FreeMonoid ι × ℕ ↦
            (wa.1, z (g * evalWord gen wa.1))) = Prod.fst := rfl
        rw [hfst]
        exact nodupKeys_toList p
      have hr_lift : r ∈ liftCoordPatterns Nat.pair Q.alphabetList p := by
        refine mem_liftCoordPatterns_iff.mpr ⟨?_, fun w hw ↦ ?_⟩
        · have heq : (p.toList.map fun wa ↦ (wa.1, z (g * evalWord gen wa.1))).map Prod.fst =
              p.toList.map Prod.fst := by rw [List.map_map]; rfl
          rw [PatternPresentation.ofList_support, heq, toList_fst_toFinset_eq]
        · have hwa : (w, p.config w) ∈ p.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩
          have hcfg : r.config w = z (g * evalWord gen w) :=
            ofList_config_of_keyEq hr_nodup (List.mem_map.mpr ⟨(w, p.config w), hwa, rfl⟩)
          have h1 : (Nat.unpair (z (g * evalWord gen w))).1 = p.config w :=
            PatternPresentation.occursIn_iff.mp hoc w hw
          refine ⟨(Nat.unpair (z (g * evalWord gen w))).2,
            mem_alphabetList_iff.mpr (hzA _).2, ?_⟩
          rw [hcfg, ← h1, Nat.pair_unpair]
      have hr_forb : r ∈ (P.prodPresentation Q).forbidden := by
        rw [prodPresentation, mem_ofLists_forbidden_iff]
        refine ⟨List.mem_append_left _ (List.mem_flatMap.mpr
          ⟨p, mem_forbiddenList_iff.mpr hp, hr_lift⟩), fun xy hxy ↦ ?_⟩
        rw [PatternPresentation.mem_toList_iff] at hxy
        obtain ⟨hsupp, hvals⟩ := mem_liftCoordPatterns_iff.mp hr_lift
        obtain ⟨b, hbB, hcfg⟩ := hvals xy.1 (hsupp ▸ hxy.1)
        refine List.mem_flatMap.mpr ⟨p.config xy.1,
          mem_alphabetList_iff.mpr (P.pattern_mem_alphabet p hp xy.1 (hsupp ▸ hxy.1)),
          List.mem_map.mpr ⟨b, hbB, (hxy.2.trans (hcfg.trans rfl)).symm⟩⟩
      refine hzF r hr_forb g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
      obtain ⟨hsupp, _⟩ := mem_liftCoordPatterns_iff.mp hr_lift
      have hw' : w ∈ p.support := hsupp ▸ hw
      have hwa : (w, p.config w) ∈ p.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw', rfl⟩
      exact (ofList_config_of_keyEq hr_nodup
        (List.mem_map.mpr ⟨(w, p.config w), hwa, rfl⟩)).symm
    · let r := PatternPresentation.ofList (q.toList.map fun wb ↦ (wb.1, z (g * evalWord gen wb.1)))
      have hr_nodup : ((q.toList.map fun wb ↦ (wb.1, z (g * evalWord gen wb.1))).map
          Prod.fst).Nodup := by
        rw [List.map_map]
        have hfst : (Prod.fst ∘ fun wb : FreeMonoid ι × ℕ ↦
            (wb.1, z (g * evalWord gen wb.1))) = Prod.fst := rfl
        rw [hfst]
        exact nodupKeys_toList q
      have hr_lift : r ∈ liftCoordPatterns (fun b a ↦ Nat.pair a b) P.alphabetList q := by
        refine mem_liftCoordPatterns_iff.mpr ⟨?_, fun w hw ↦ ?_⟩
        · have heq : (q.toList.map fun wb ↦ (wb.1, z (g * evalWord gen wb.1))).map Prod.fst =
              q.toList.map Prod.fst := by rw [List.map_map]; rfl
          rw [PatternPresentation.ofList_support, heq, toList_fst_toFinset_eq]
        · have hwb : (w, q.config w) ∈ q.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩
          have hcfg : r.config w = z (g * evalWord gen w) :=
            ofList_config_of_keyEq hr_nodup (List.mem_map.mpr ⟨(w, q.config w), hwb, rfl⟩)
          have h2 : (Nat.unpair (z (g * evalWord gen w))).2 = q.config w :=
            PatternPresentation.occursIn_iff.mp hoc w hw
          refine ⟨(Nat.unpair (z (g * evalWord gen w))).1,
            mem_alphabetList_iff.mpr (hzA _).1, ?_⟩
          rw [hcfg, ← h2, Nat.pair_unpair]
      have hr_forb : r ∈ (P.prodPresentation Q).forbidden := by
        rw [prodPresentation, mem_ofLists_forbidden_iff]
        refine ⟨List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨q, mem_forbiddenList_iff.mpr hq, hr_lift⟩), fun xy hxy ↦ ?_⟩
        rw [PatternPresentation.mem_toList_iff] at hxy
        obtain ⟨hsupp, hvals⟩ := mem_liftCoordPatterns_iff.mp hr_lift
        obtain ⟨a, haA, hcfg⟩ := hvals xy.1 (hsupp ▸ hxy.1)
        refine List.mem_flatMap.mpr ⟨a, haA, List.mem_map.mpr ⟨q.config xy.1,
          mem_alphabetList_iff.mpr (Q.pattern_mem_alphabet q hq xy.1 (hsupp ▸ hxy.1)),
          (hxy.2.trans (hcfg.trans rfl)).symm⟩⟩
      refine hzF r hr_forb g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
      obtain ⟨hsupp, _⟩ := mem_liftCoordPatterns_iff.mp hr_lift
      have hw' : w ∈ q.support := hsupp ▸ hw
      have hwb : (w, q.config w) ∈ q.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw', rfl⟩
      exact (ofList_config_of_keyEq hr_nodup
        (List.mem_map.mpr ⟨(w, q.config w), hwb, rfl⟩)).symm
  · rintro ⟨⟨hz1A, hz1F⟩, ⟨hz2A, hz2F⟩⟩
    refine ⟨fun g ↦ ⟨hz1A g, hz2A g⟩, fun r hr g hoc ↦ ?_⟩
    rw [prodPresentation, mem_ofLists_forbidden_iff, List.mem_append] at hr
    rcases hr.1 with hl | hr'
    · rcases List.mem_flatMap.mp hl with ⟨p, hp, hrl⟩
      rw [mem_forbiddenList_iff] at hp
      obtain ⟨hsupp, hvals⟩ := mem_liftCoordPatterns_iff.mp hrl
      refine hz1F p hp g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
      obtain ⟨b, _, hcfg⟩ := hvals w hw
      have hw' := PatternPresentation.occursIn_iff.mp hoc w (hsupp ▸ hw)
      rw [hw', hcfg, Nat.unpair_pair]
    · rcases List.mem_flatMap.mp hr' with ⟨q, hq, hrl⟩
      rw [mem_forbiddenList_iff] at hq
      obtain ⟨hsupp, hvals⟩ := mem_liftCoordPatterns_iff.mp hrl
      refine hz2F q hq g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
      obtain ⟨a, _, hcfg⟩ := hvals w hw
      have hw' := PatternPresentation.occursIn_iff.mp hoc w (hsupp ▸ hw)
      rw [hw', hcfg, Nat.unpair_pair]

/-- Topological conjugacy between `(P.prodPresentation Q).toSubshift gen` and
`(P.toSubshift gen).prod (Q.toSubshift gen)` (`lem:products`). -/
noncomputable def toSubshift_prodPresentation_equiv {G : Type*} [Group G] (gen : ι → G)
    (P Q : SFTPresentation ι) :
    MulSubshiftEquiv ((P.prodPresentation Q).toSubshift gen)
      ((P.toSubshift gen).prod (Q.toSubshift gen)) := by
  let toA (c : Alphabet (P.prodPresentation Q).alphabet) :
      Alphabet P.alphabet × Alphabet Q.alphabet :=
    (⟨(Nat.unpair c.val).1, (mem_prodPresentation_alphabet_iff.mp c.mem).1⟩,
      ⟨(Nat.unpair c.val).2, (mem_prodPresentation_alphabet_iff.mp c.mem).2⟩)
  let ofA (ab : Alphabet P.alphabet × Alphabet Q.alphabet) :
      Alphabet (P.prodPresentation Q).alphabet :=
    ⟨Nat.pair ab.1.val ab.2.val,
      mem_prodPresentation_alphabet_iff.mpr (by simp [Nat.unpair_pair, ab.1.mem, ab.2.mem])⟩
  have hmem_to : ∀ z ∈ (P.prodPresentation Q).toSubshift gen,
      (fun g ↦ toA (z g)) ∈ (P.toSubshift gen).prod (Q.toSubshift gen) := fun z hz ↦ by
    have hnat : (fun g ↦ (z g).val) ∈ (P.prodPresentation Q).toNatSet gen :=
      mem_toNatSet_iff.mpr ⟨fun g ↦ (z g).mem, mem_toSubshift_iff.mp hz⟩
    rw [mem_prodPresentation_toNatSet_iff] at hnat
    exact MulSubshift.mem_prod_iff.mpr
      ⟨mem_toSubshift_iff.mpr (mem_toNatSet_iff.mp hnat.1).2,
       mem_toSubshift_iff.mpr (mem_toNatSet_iff.mp hnat.2).2⟩
  have hmem_of : ∀ w ∈ (P.toSubshift gen).prod (Q.toSubshift gen),
      (fun g ↦ ofA (w g)) ∈ (P.prodPresentation Q).toSubshift gen := fun w hw ↦ by
    rw [MulSubshift.mem_prod_iff] at hw
    have hnat1 : (fun g ↦ (w g).1.val) ∈ P.toNatSet gen :=
      mem_toNatSet_iff.mpr ⟨fun g ↦ (w g).1.mem, mem_toSubshift_iff.mp hw.1⟩
    have hnat2 : (fun g ↦ (w g).2.val) ∈ Q.toNatSet gen :=
      mem_toNatSet_iff.mpr ⟨fun g ↦ (w g).2.mem, mem_toSubshift_iff.mp hw.2⟩
    have hnat : (fun g ↦ (ofA (w g)).val) ∈ (P.prodPresentation Q).toNatSet gen := by
      rw [mem_prodPresentation_toNatSet_iff]
      refine ⟨?_, ?_⟩
      · simpa [ofA, Nat.unpair_pair] using hnat1
      · simpa [ofA, Nat.unpair_pair] using hnat2
    exact mem_toSubshift_iff.mpr (mem_toNatSet_iff.mp hnat).2
  let eqv : (P.prodPresentation Q).toSubshift gen ≃
      (P.toSubshift gen).prod (Q.toSubshift gen) :=
    { toFun := fun z ↦ ⟨fun g ↦ toA (z.1 g), hmem_to z.1 z.2⟩
      invFun := fun w ↦ ⟨fun g ↦ ofA (w.1 g), hmem_of w.1 w.2⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun g ↦ Alphabet.ext (Nat.pair_unpair (z.1 g).val)
      right_inv := fun w ↦ Subtype.ext <| funext fun g ↦ Prod.ext
        (Alphabet.ext (by simp [toA, ofA, Nat.unpair_pair]))
        (Alphabet.ext (by simp [toA, ofA, Nat.unpair_pair])) }
  exact MulSubshiftEquiv.ofEquiv eqv (continuous_discrete_map hmem_to)
    (continuous_discrete_map hmem_of) fun _ _ ↦ rfl

end ProductPresentation

/-! ### 3. Effective disjoint union of SFT presentations (`lem:disjoint-unions`) -/

section SumPresentation

variable {ι : Type} [DecidableEq ι] [Primcodable ι]

private noncomputable def univGenList (ι : Type) [Finite ι] : List ι :=
  Classical.choose (Finite.exists_univ_list ι)

omit [DecidableEq ι] [Primcodable ι] in
private lemma mem_univGenList [Finite ι] (i : ι) : i ∈ univGenList ι :=
  (Classical.choose_spec (Finite.exists_univ_list ι)).2 i

private def mixPair (tag₁ tag₂ : ℕ → ℕ) (l : List ι) (A B : List ℕ) :
    List (PatternPresentation ι) :=
  l.flatMap fun i ↦ A.flatMap fun a ↦ B.map fun b ↦
    PatternPresentation.ofList [(1, tag₁ a), (FreeMonoid.of i, tag₂ b)]

private lemma primrec₂_mixPair {tag₁ tag₂ : ℕ → ℕ} (h1 : Primrec tag₁) (h2 : Primrec tag₂)
    (l : List ι) :
    Primrec₂ fun (A B : List ℕ) ↦ mixPair tag₁ tag₂ l A B := by
  let mkPat : Primrec₂ (fun (ia : ι × ℕ) (b : ℕ) ↦
      PatternPresentation.ofList [(1, tag₁ ia.2), (FreeMonoid.of ia.1, tag₂ b)]) :=
    Primrec₂.mk (PatternPresentation.primrec_ofList.comp
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1) (h1.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.list_cons.comp
          (Primrec.pair (FreeMonoid.primrec_ofList.comp
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const [])))
            (h2.comp Primrec.snd))
          (Primrec.const []))))
  have hB : Primrec₂ (fun (AB : List ℕ × List ℕ) (ia : ι × ℕ) ↦
      AB.2.map fun b ↦ PatternPresentation.ofList [(1, tag₁ ia.2), (FreeMonoid.of ia.1, tag₂ b)]) :=
    (Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (mkPat.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hA : Primrec₂ (fun (AB : List ℕ × List ℕ) (i : ι) ↦
      AB.1.flatMap fun a ↦ AB.2.map fun b ↦
        PatternPresentation.ofList [(1, tag₁ a), (FreeMonoid.of i, tag₂ b)]) :=
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (hB.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).to₂
  exact (Primrec.list_flatMap (Primrec.const l) hA).to₂.of_eq fun _ _ ↦ rfl

private def liftForbidden (tag : ℕ → ℕ) (P : SFTPresentation ι) :
    List (PatternPresentation ι) :=
  P.forbiddenList.flatMap fun p ↦
    if p.toList = [] then
      P.alphabetList.map fun a ↦ PatternPresentation.ofList [(1, tag a)]
    else
      [PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, tag wa.2))]

private lemma primrec_liftForbidden {tag : ℕ → ℕ} (htag : Primrec tag) :
    Primrec (liftForbidden (ι := ι) tag) := by
  have hnil : PrimrecPred fun pq : SFTPresentation ι × PatternPresentation ι ↦
      pq.2.toList = [] :=
    Primrec.eq.comp (PatternPresentation.primrec_toList.comp Primrec.snd) (Primrec.const [])
  have h1 : Primrec fun pq : SFTPresentation ι × PatternPresentation ι ↦
      pq.1.alphabetList.map fun a ↦ PatternPresentation.ofList [(1, tag a)] :=
    Primrec.list_map (primrec_alphabetList.comp Primrec.fst)
      (PatternPresentation.primrec_ofList.comp
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const (1 : FreeMonoid ι)) (htag.comp Primrec.snd))
          (Primrec.const []))).to₂
  have h2 : Primrec fun pq : SFTPresentation ι × PatternPresentation ι ↦
      [PatternPresentation.ofList (pq.2.toList.map fun wa ↦ (wa.1, tag wa.2))] :=
    Primrec.list_cons.comp
      (PatternPresentation.primrec_ofList.comp
        (Primrec.list_map (PatternPresentation.primrec_toList.comp Primrec.snd)
          (Primrec.pair (Primrec.fst.comp Primrec.snd)
            (htag.comp (Primrec.snd.comp Primrec.snd))).to₂))
      (Primrec.const [])
  exact Primrec.list_flatMap primrec_forbiddenList (Primrec.ite hnil h1 h2).to₂

/-- Disjoint-union presentation of two SFT presentations `P` and `Q` (`lem:disjoint-unions`),
encoding `inl a` as `2 * a` and `inr b` as `2 * b + 1`. -/
noncomputable def sumPresentation [Finite ι] (P Q : SFTPresentation ι) : SFTPresentation ι :=
  SFTPresentation.ofLists
    ((P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1))
    ((mixPair (2 * ·) (fun b ↦ 2 * b + 1) (univGenList ι) P.alphabetList Q.alphabetList) ++
      (mixPair (fun b ↦ 2 * b + 1) (2 * ·) (univGenList ι) Q.alphabetList P.alphabetList) ++
      (liftForbidden (2 * ·) P) ++
      (liftForbidden (fun b ↦ 2 * b + 1) Q))

@[simp]
theorem sumPresentation_alphabet [Finite ι] (P Q : SFTPresentation ι) :
    (P.sumPresentation Q).alphabet =
      ((P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1)).toFinset := by
  rw [sumPresentation, ofLists_alphabet]

theorem mem_sumPresentation_alphabet_iff [Finite ι] {P Q : SFTPresentation ι} {c : ℕ} :
    c ∈ (P.sumPresentation Q).alphabet ↔
      (c % 2 = 0 ∧ c / 2 ∈ P.alphabet) ∨ (c % 2 = 1 ∧ c / 2 ∈ Q.alphabet) := by
  simp only [sumPresentation_alphabet, List.mem_toFinset, List.mem_append, List.mem_map,
    mem_alphabetList_iff]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact .inl ⟨by omega, by simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using ha⟩
    · have hdiv : (2 * b + 1) / 2 = b := by omega
      exact .inr ⟨by omega, by rwa [hdiv]⟩
  · rintro (⟨h0, ha⟩ | ⟨h1, hb⟩)
    · exact .inl ⟨c / 2, ha, by omega⟩
    · exact .inr ⟨c / 2, hb, by omega⟩

theorem primrec₂_sumPresentation [Finite ι] : Primrec₂ (sumPresentation (ι := ι)) := by
  have h2 : Primrec (fun n : ℕ ↦ 2 * n) := Primrec.nat_double
  have h21 : Primrec (fun n : ℕ ↦ 2 * n + 1) := Primrec.nat_double_succ
  have halph : Primrec₂ (fun P Q : SFTPresentation ι ↦
      (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1)) :=
    Primrec.list_append.comp₂
      ((Primrec.list_map primrec_alphabetList (h2.comp Primrec.snd).to₂).comp Primrec.fst).to₂
      ((Primrec.list_map primrec_alphabetList (h21.comp Primrec.snd).to₂).comp Primrec.snd).to₂
  have hm1 : Primrec₂ (fun P Q : SFTPresentation ι ↦
      mixPair (2 * ·) (fun b ↦ 2 * b + 1) (univGenList ι) P.alphabetList Q.alphabetList) :=
    (primrec₂_mixPair h2 h21 (univGenList ι)).comp₂
      (primrec_alphabetList.comp Primrec.fst).to₂ (primrec_alphabetList.comp Primrec.snd).to₂
  have hm2 : Primrec₂ (fun P Q : SFTPresentation ι ↦
      mixPair (fun b ↦ 2 * b + 1) (2 * ·) (univGenList ι) Q.alphabetList P.alphabetList) :=
    (primrec₂_mixPair h21 h2 (univGenList ι)).comp₂
      (primrec_alphabetList.comp Primrec.snd).to₂ (primrec_alphabetList.comp Primrec.fst).to₂
  have hl1 : Primrec₂ (fun P (_ : SFTPresentation ι) ↦ liftForbidden (2 * ·) P) :=
    ((primrec_liftForbidden (ι := ι) h2).comp Primrec.fst).to₂
  have hl2 : Primrec₂ (fun (_ : SFTPresentation ι) Q ↦ liftForbidden (fun b ↦ 2 * b + 1) Q) :=
    ((primrec_liftForbidden (ι := ι) h21).comp Primrec.snd).to₂
  have hforb := Primrec.list_append.comp₂
    (Primrec.list_append.comp₂ (Primrec.list_append.comp₂ hm1 hm2) hl1) hl2
  exact primrec_ofLists.comp₂ halph hforb

omit [DecidableEq ι] [Primcodable ι] in
private lemma one_ne_freeMonoid_of (i : ι) : (1 : FreeMonoid ι) ≠ FreeMonoid.of i := by
  intro h
  have hl := congrArg FreeMonoid.toList h
  simp at hl

omit [DecidableEq ι] [Primcodable ι] in
private lemma list_fst_nodup_pair (i : ι) (a b : ℕ) :
    (([(1, a), (FreeMonoid.of i, b)] : List (FreeMonoid ι × ℕ)).map Prod.fst).Nodup := by
  simp [one_ne_freeMonoid_of i]

private lemma mem_mixPair_all_in_sum [Finite ι] {P Q : SFTPresentation ι} {tag₁ tag₂ : ℕ → ℕ}
    {A B : List ℕ}
    (h1 : ∀ a ∈ A, tag₁ a ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1))
    (h2 : ∀ b ∈ B, tag₂ b ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1))
    {r : PatternPresentation ι} (hr : r ∈ mixPair tag₁ tag₂ (univGenList ι) A B) :
    ∀ xy ∈ r.toList,
      xy.2 ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1) := by
  rcases List.mem_flatMap.mp hr with ⟨i, _, ha⟩
  rcases List.mem_flatMap.mp ha with ⟨a, haA, hb⟩
  rcases List.mem_map.mp hb with ⟨b, hbB, rfl⟩
  intro xy hxy
  rw [PatternPresentation.mem_toList_iff, PatternPresentation.ofList_support] at hxy
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    Finset.mem_insert] at hxy
  rcases hxy.1 with h1' | h2' | h3'
  · rw [h1'] at hxy
    rw [hxy.2, ofList_config_of_keyEq (list_fst_nodup_pair i _ _) List.mem_cons_self]
    exact h1 a haA
  · rw [h2'] at hxy
    rw [hxy.2, ofList_config_of_keyEq (list_fst_nodup_pair i _ _)
      (List.mem_cons_of_mem _ List.mem_cons_self)]
    exact h2 b hbB
  · exact False.elim (Finset.notMem_empty _ h3')

private lemma pattern_toList_eq_nil_iff {p : PatternPresentation ι} :
    p.toList = [] ↔ p.support = ∅ := by
  constructor
  · intro h
    ext w
    simp only [Finset.notMem_empty, iff_false]
    intro hw
    have hm : (w, p.config w) ∈ p.toList := PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩
    rw [h] at hm
    simp at hm
  · intro h
    rw [List.eq_nil_iff_forall_not_mem]
    intro xy hxy
    rw [PatternPresentation.mem_toList_iff, h] at hxy
    exact Finset.notMem_empty _ hxy.1

private lemma liftPat_nodupKeys (p : PatternPresentation ι) (tag : ℕ → ℕ) :
    ((p.toList.map fun wa ↦ (wa.1, tag wa.2)).map Prod.fst).Nodup := by
  rw [List.map_map]
  have hfst : (Prod.fst ∘ fun wa : FreeMonoid ι × ℕ ↦ (wa.1, tag wa.2)) = Prod.fst := rfl
  rw [hfst]
  exact nodupKeys_toList p

private lemma liftPat_support (p : PatternPresentation ι) (tag : ℕ → ℕ) :
    (PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, tag wa.2))).support = p.support := by
  have hmapfst : (p.toList.map fun wa ↦ (wa.1, tag wa.2)).map Prod.fst =
      p.toList.map Prod.fst := by
    rw [List.map_map]; rfl
  rw [PatternPresentation.ofList_support, hmapfst, toList_fst_toFinset_eq]

private lemma liftPat_config {p : PatternPresentation ι} (tag : ℕ → ℕ) {w : FreeMonoid ι}
    (hw : w ∈ p.support) :
    (PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, tag wa.2))).config w =
      tag (p.config w) :=
  ofList_config_of_keyEq (liftPat_nodupKeys p tag)
    (List.mem_map.mpr ⟨(w, p.config w), PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩, rfl⟩)

private lemma mem_liftForbidden_all_in_sum {P Q R : SFTPresentation ι} {tag : ℕ → ℕ}
    (htag : ∀ a ∈ R.alphabetList,
      tag a ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1))
    {r : PatternPresentation ι} (hr : r ∈ liftForbidden tag R) :
    ∀ xy ∈ r.toList,
      xy.2 ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1) := by
  rcases List.mem_flatMap.mp hr with ⟨p, hp, hrp⟩
  rw [mem_forbiddenList_iff] at hp
  split_ifs at hrp with hnil
  · rcases List.mem_map.mp hrp with ⟨a, ha, rfl⟩
    intro xy hxy
    rw [PatternPresentation.mem_toList_iff, PatternPresentation.ofList_support] at hxy
    simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_insert] at hxy
    rcases hxy with ⟨h1' | hbot, hcfg⟩
    · have hnodup : (([(1, tag a)] : List (FreeMonoid ι × ℕ)).map Prod.fst).Nodup := by simp
      rw [h1'] at hcfg
      rw [hcfg, ofList_config_of_keyEq hnodup List.mem_cons_self]
      exact htag a ha
    · exact False.elim (Finset.notMem_empty _ hbot)
  · rw [List.mem_singleton] at hrp
    subst hrp
    intro xy hxy
    rw [PatternPresentation.mem_toList_iff, liftPat_support] at hxy
    rw [hxy.2, liftPat_config tag hxy.1]
    exact htag (p.config xy.1)
      (mem_alphabetList_iff.mpr (R.pattern_mem_alphabet p hp xy.1 hxy.1))

omit [Primcodable ι] in
private lemma occursIn_singleton_one {G : Type*} [Group G] (gen : ι → G) (a : ℕ)
    (z : G → ℕ) (g : G) :
    (PatternPresentation.ofList [(1, a)]).occursIn gen z g ↔ z g = a := by
  rw [PatternPresentation.occursIn_iff]
  have hsupp : (PatternPresentation.ofList [(1, a)] : PatternPresentation ι).support = {1} := by
    simp [PatternPresentation.ofList_support]
  have hnodup : (([(1, a)] : List (FreeMonoid ι × ℕ)).map Prod.fst).Nodup := by simp
  have hcfg : (PatternPresentation.ofList [(1, a)] : PatternPresentation ι).config 1 = a :=
    ofList_config_of_keyEq hnodup List.mem_cons_self
  rw [hsupp]
  constructor
  · intro h
    have h1 := h 1 (Finset.mem_singleton_self 1)
    rw [evalWord_one, mul_one, hcfg] at h1
    exact h1
  · intro h w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [evalWord_one, mul_one, hcfg]
    exact h

omit [Primcodable ι] in
private lemma occursIn_mixPairPat {G : Type*} [Group G] (gen : ι → G) (i : ι) (a b : ℕ)
    (z : G → ℕ) (g : G) :
    (PatternPresentation.ofList [(1, a), (FreeMonoid.of i, b)]).occursIn gen z g ↔
      z g = a ∧ z (g * gen i) = b := by
  rw [PatternPresentation.occursIn_iff]
  have hsupp : (PatternPresentation.ofList [(1, a), (FreeMonoid.of i, b)]).support =
      {1, FreeMonoid.of i} := by
    simp [PatternPresentation.ofList_support]
  have hcfg1 : (PatternPresentation.ofList [(1, a), (FreeMonoid.of i, b)]).config 1 = a :=
    ofList_config_of_keyEq (list_fst_nodup_pair i a b) List.mem_cons_self
  have hcfg2 : (PatternPresentation.ofList [(1, a), (FreeMonoid.of i, b)]).config
      (FreeMonoid.of i) = b :=
    ofList_config_of_keyEq (list_fst_nodup_pair i a b) (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hsupp]
  constructor
  · intro h
    have h1 := h 1 (Finset.mem_insert_self _ _)
    have h2 := h (FreeMonoid.of i) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [evalWord_one, mul_one, hcfg1] at h1
    rw [evalWord_of, hcfg2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ w hw
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · rw [evalWord_one, mul_one, hcfg1]
      exact h1
    · rw [Finset.mem_singleton] at hw'
      subst hw'
      rw [evalWord_of, hcfg2]
      exact h2

theorem mem_sumPresentation_toNatSet_iff {G : Type*} [Group G] [Finite ι] {gen : ι → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {P Q : SFTPresentation ι} {z : G → ℕ} :
    z ∈ (P.sumPresentation Q).toNatSet gen ↔
      ((∀ g : G, z g % 2 = 0) ∧ (fun g ↦ z g / 2) ∈ P.toNatSet gen) ∨
        ((∀ g : G, z g % 2 = 1) ∧ (fun g ↦ z g / 2) ∈ Q.toNatSet gen) := by
  have hinP : ∀ a ∈ P.alphabetList,
      2 * a ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1) :=
    fun a ha ↦ List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hinQ : ∀ b ∈ Q.alphabetList,
      2 * b + 1 ∈ (P.alphabetList.map (2 * ·)) ++ (Q.alphabetList.map fun b ↦ 2 * b + 1) :=
    fun b hb ↦ List.mem_append_right _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
  constructor
  · intro hz
    rw [mem_toNatSet_iff] at hz
    rcases hz with ⟨hzA, hzF⟩
    let H : Subgroup G :=
      { carrier := {g : G | ∀ h : G, z (h * g) % 2 = z h % 2}
        one_mem' := fun h ↦ by simp
        mul_mem' := fun hg₁ hg₂ h ↦ by rw [← mul_assoc, hg₂ (h * _), hg₁ h]
        inv_mem' := fun {g} hg h ↦ by have h' := hg (h * g⁻¹); simpa using h'.symm }
    have hrangeH : Set.range gen ⊆ (H : Set G) := by
      rintro _ ⟨i, rfl⟩ h
      have hhA := mem_sumPresentation_alphabet_iff.mp (hzA h)
      have hhiA := mem_sumPresentation_alphabet_iff.mp (hzA (h * gen i))
      rcases hhA with ⟨hh0, hhP⟩ | ⟨hh1, hhQ⟩ <;> rcases hhiA with ⟨hi0, hiP⟩ | ⟨hi1, hiQ⟩
      · exact hi0.trans hh0.symm
      · exfalso
        let r := PatternPresentation.ofList
          [(1, 2 * (z h / 2)), (FreeMonoid.of i, 2 * (z (h * gen i) / 2) + 1)]
        have hrmem : r ∈ mixPair (2 * ·) (fun b ↦ 2 * b + 1) (univGenList ι)
            P.alphabetList Q.alphabetList :=
          List.mem_flatMap.mpr ⟨i, mem_univGenList i, List.mem_flatMap.mpr
            ⟨z h / 2, mem_alphabetList_iff.mpr hhP, List.mem_map.mpr
              ⟨z (h * gen i) / 2, mem_alphabetList_iff.mpr hiQ, rfl⟩⟩⟩
        have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
          rw [sumPresentation, mem_ofLists_forbidden_iff]
          exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hrmem)),
            mem_mixPair_all_in_sum hinP hinQ hrmem⟩
        refine hzF r hrforb h ((occursIn_mixPairPat gen i _ _ z h).mpr ⟨by omega, by omega⟩)
      · exfalso
        let r := PatternPresentation.ofList
          [(1, 2 * (z h / 2) + 1), (FreeMonoid.of i, 2 * (z (h * gen i) / 2))]
        have hrmem : r ∈ mixPair (fun b ↦ 2 * b + 1) (2 * ·) (univGenList ι)
            Q.alphabetList P.alphabetList :=
          List.mem_flatMap.mpr ⟨i, mem_univGenList i, List.mem_flatMap.mpr
            ⟨z h / 2, mem_alphabetList_iff.mpr hhQ, List.mem_map.mpr
              ⟨z (h * gen i) / 2, mem_alphabetList_iff.mpr hiP, rfl⟩⟩⟩
        have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
          rw [sumPresentation, mem_ofLists_forbidden_iff]
          exact ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hrmem)),
            mem_mixPair_all_in_sum hinQ hinP hrmem⟩
        refine hzF r hrforb h ((occursIn_mixPairPat gen i _ _ z h).mpr ⟨by omega, by omega⟩)
      · exact hi1.trans hh1.symm
    have hHtop : H = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      exact hrangeH
    have hconst : ∀ g : G, z g % 2 = z 1 % 2 := fun g ↦ by
      have hg : g ∈ H := hHtop ▸ Subgroup.mem_top g
      simpa using hg 1
    rcases mem_sumPresentation_alphabet_iff.mp (hzA 1) with ⟨h0, _⟩ | ⟨h1, _⟩
    · have hmod : ∀ g : G, z g % 2 = 0 := fun g ↦ (hconst g).trans h0
      refine .inl ⟨hmod, mem_toNatSet_iff.mpr ⟨fun g ↦ ?_, fun p hp g hoc ↦ ?_⟩⟩
      · rcases mem_sumPresentation_alphabet_iff.mp (hzA g) with ⟨_, hgP⟩ | ⟨hg1, _⟩
        · exact hgP
        · exact absurd ((hmod g).symm.trans hg1) (by decide)
      · by_cases hnil : p.toList = []
        · let r : PatternPresentation ι := PatternPresentation.ofList [(1, 2 * (z g / 2))]
          have hrmem : r ∈ liftForbidden (2 * ·) P := by
            refine List.mem_flatMap.mpr ⟨p, mem_forbiddenList_iff.mpr hp, ?_⟩
            simp only [hnil, ↓reduceIte]
            refine List.mem_map.mpr ⟨z g / 2, mem_alphabetList_iff.mpr ?_, rfl⟩
            rcases mem_sumPresentation_alphabet_iff.mp (hzA g) with ⟨_, hgP⟩ | ⟨hg1, _⟩
            · exact hgP
            · exact absurd ((hmod g).symm.trans hg1) (by decide)
          have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
            rw [sumPresentation, mem_ofLists_forbidden_iff]
            exact ⟨List.mem_append_left _ (List.mem_append_right _ hrmem),
              mem_liftForbidden_all_in_sum hinP hrmem⟩
          refine hzF r hrforb g ((occursIn_singleton_one gen _ z g).mpr ?_)
          have := hmod g
          omega
        · let r : PatternPresentation ι :=
            PatternPresentation.ofList (p.toList.map fun wa ↦ (wa.1, 2 * wa.2))
          have hrmem : r ∈ liftForbidden (2 * ·) P := by
            refine List.mem_flatMap.mpr ⟨p, mem_forbiddenList_iff.mpr hp, ?_⟩
            simp only [hnil, ↓reduceIte]
            exact List.mem_singleton_self _
          have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
            rw [sumPresentation, mem_ofLists_forbidden_iff]
            exact ⟨List.mem_append_left _ (List.mem_append_right _ hrmem),
              mem_liftForbidden_all_in_sum hinP hrmem⟩
          refine hzF r hrforb g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
          dsimp only [r] at hw ⊢
          rw [liftPat_support] at hw
          rw [liftPat_config (2 * ·) hw]
          have hocc := PatternPresentation.occursIn_iff.mp hoc w hw
          have := hmod (g * evalWord gen w)
          omega
    · have hmod : ∀ g : G, z g % 2 = 1 := fun g ↦ (hconst g).trans h1
      refine .inr ⟨hmod, mem_toNatSet_iff.mpr ⟨fun g ↦ ?_, fun q hq g hoc ↦ ?_⟩⟩
      · rcases mem_sumPresentation_alphabet_iff.mp (hzA g) with ⟨hg0, _⟩ | ⟨_, hgQ⟩
        · exact absurd ((hmod g).symm.trans hg0) (by decide)
        · exact hgQ
      · by_cases hnil : q.toList = []
        · let r : PatternPresentation ι := PatternPresentation.ofList [(1, 2 * (z g / 2) + 1)]
          have hrmem : r ∈ liftForbidden (fun b ↦ 2 * b + 1) Q := by
            refine List.mem_flatMap.mpr ⟨q, mem_forbiddenList_iff.mpr hq, ?_⟩
            simp only [hnil, ↓reduceIte]
            refine List.mem_map.mpr ⟨z g / 2, mem_alphabetList_iff.mpr ?_, rfl⟩
            rcases mem_sumPresentation_alphabet_iff.mp (hzA g) with ⟨hg0, _⟩ | ⟨_, hgQ⟩
            · exact absurd ((hmod g).symm.trans hg0) (by decide)
            · exact hgQ
          have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
            rw [sumPresentation, mem_ofLists_forbidden_iff]
            exact ⟨List.mem_append_right _ hrmem, mem_liftForbidden_all_in_sum hinQ hrmem⟩
          refine hzF r hrforb g ((occursIn_singleton_one gen _ z g).mpr ?_)
          have := hmod g
          omega
        · let r : PatternPresentation ι :=
            PatternPresentation.ofList (q.toList.map fun wa ↦ (wa.1, 2 * wa.2 + 1))
          have hrmem : r ∈ liftForbidden (fun b ↦ 2 * b + 1) Q := by
            refine List.mem_flatMap.mpr ⟨q, mem_forbiddenList_iff.mpr hq, ?_⟩
            simp only [hnil, ↓reduceIte]
            exact List.mem_singleton_self _
          have hrforb : r ∈ (P.sumPresentation Q).forbidden := by
            rw [sumPresentation, mem_ofLists_forbidden_iff]
            exact ⟨List.mem_append_right _ hrmem, mem_liftForbidden_all_in_sum hinQ hrmem⟩
          refine hzF r hrforb g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
          dsimp only [r] at hw ⊢
          rw [liftPat_support q (fun b ↦ 2 * b + 1)] at hw
          rw [liftPat_config (fun b ↦ 2 * b + 1) hw]
          have hocc := PatternPresentation.occursIn_iff.mp hoc w hw
          have := hmod (g * evalWord gen w)
          omega
  · rintro (⟨hmod, hx⟩ | ⟨hmod, hy⟩)
    · rw [mem_toNatSet_iff] at hx ⊢
      refine ⟨fun g ↦ mem_sumPresentation_alphabet_iff.mpr (.inl ⟨hmod g, hx.1 g⟩),
        fun r hr g hoc ↦ ?_⟩
      rw [sumPresentation, mem_ofLists_forbidden_iff] at hr
      rcases List.mem_append.mp hr.1 with h123 | hQ
      · rcases List.mem_append.mp h123 with h12 | hP
        · rcases List.mem_append.mp h12 with hm1 | hm2
          · rcases List.mem_flatMap.mp hm1 with ⟨i, _, ha⟩
            rcases List.mem_flatMap.mp ha with ⟨a, _, hb⟩
            rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
            have h2 := ((occursIn_mixPairPat gen i (2 * a) (2 * b + 1) z g).mp hoc).2
            have hm := hmod (g * gen i)
            omega
          · rcases List.mem_flatMap.mp hm2 with ⟨i, _, hb⟩
            rcases List.mem_flatMap.mp hb with ⟨b, _, ha⟩
            rcases List.mem_map.mp ha with ⟨a, _, rfl⟩
            have h1 := ((occursIn_mixPairPat gen i (2 * b + 1) (2 * a) z g).mp hoc).1
            have hm := hmod g
            omega
        · rcases List.mem_flatMap.mp hP with ⟨p, hp, hrp⟩
          rw [mem_forbiddenList_iff] at hp
          split_ifs at hrp with hnil
          · rcases List.mem_map.mp hrp with ⟨a, _, rfl⟩
            exact hx.2 p hp g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ by
              rw [pattern_toList_eq_nil_iff.mp hnil] at hw
              exact False.elim (Finset.notMem_empty _ hw))
          · rw [List.mem_singleton] at hrp
            subst hrp
            refine hx.2 p hp g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
            have h1 := PatternPresentation.occursIn_iff.mp hoc w
              (by rw [liftPat_support p (2 * ·)]; exact hw)
            rw [liftPat_config (2 * ·) hw] at h1
            omega
      · rcases List.mem_flatMap.mp hQ with ⟨q, _, hrq⟩
        split_ifs at hrq with hnil
        · rcases List.mem_map.mp hrq with ⟨b, _, rfl⟩
          have h1 := (occursIn_singleton_one gen (2 * b + 1) z g).mp hoc
          have hm := hmod g
          omega
        · rw [List.mem_singleton] at hrq
          subst hrq
          have hsupp_ne : q.support.Nonempty := by
            by_contra hne
            rw [Finset.not_nonempty_iff_eq_empty] at hne
            exact hnil (pattern_toList_eq_nil_iff.mpr hne)
          obtain ⟨w, hw⟩ := hsupp_ne
          have h1 := PatternPresentation.occursIn_iff.mp hoc w
            (by rw [liftPat_support q (fun b ↦ 2 * b + 1)]; exact hw)
          rw [liftPat_config (fun b ↦ 2 * b + 1) hw] at h1
          have hm := hmod (g * evalWord gen w)
          omega
    · rw [mem_toNatSet_iff] at hy ⊢
      refine ⟨fun g ↦ mem_sumPresentation_alphabet_iff.mpr (.inr ⟨hmod g, hy.1 g⟩),
        fun r hr g hoc ↦ ?_⟩
      rw [sumPresentation, mem_ofLists_forbidden_iff] at hr
      rcases List.mem_append.mp hr.1 with h123 | hQ
      · rcases List.mem_append.mp h123 with h12 | hP
        · rcases List.mem_append.mp h12 with hm1 | hm2
          · rcases List.mem_flatMap.mp hm1 with ⟨i, _, ha⟩
            rcases List.mem_flatMap.mp ha with ⟨a, _, hb⟩
            rcases List.mem_map.mp hb with ⟨b, _, rfl⟩
            have h1 := ((occursIn_mixPairPat gen i (2 * a) (2 * b + 1) z g).mp hoc).1
            have hm := hmod g
            omega
          · rcases List.mem_flatMap.mp hm2 with ⟨i, _, hb⟩
            rcases List.mem_flatMap.mp hb with ⟨b, _, ha⟩
            rcases List.mem_map.mp ha with ⟨a, _, rfl⟩
            have h2 := ((occursIn_mixPairPat gen i (2 * b + 1) (2 * a) z g).mp hoc).2
            have hm := hmod (g * gen i)
            omega
        · rcases List.mem_flatMap.mp hP with ⟨p, _, hrp⟩
          split_ifs at hrp with hnil
          · rcases List.mem_map.mp hrp with ⟨a, _, rfl⟩
            have h1 := (occursIn_singleton_one gen (2 * a) z g).mp hoc
            have hm := hmod g
            omega
          · rw [List.mem_singleton] at hrp
            subst hrp
            have hsupp_ne : p.support.Nonempty := by
              by_contra hne
              rw [Finset.not_nonempty_iff_eq_empty] at hne
              exact hnil (pattern_toList_eq_nil_iff.mpr hne)
            obtain ⟨w, hw⟩ := hsupp_ne
            have h1 := PatternPresentation.occursIn_iff.mp hoc w
              (by rw [liftPat_support p (2 * ·)]; exact hw)
            rw [liftPat_config (2 * ·) hw] at h1
            have hm := hmod (g * evalWord gen w)
            omega
      · rcases List.mem_flatMap.mp hQ with ⟨q, hq, hrq⟩
        rw [mem_forbiddenList_iff] at hq
        split_ifs at hrq with hnil
        · rcases List.mem_map.mp hrq with ⟨b, _, rfl⟩
          exact hy.2 q hq g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ by
            rw [pattern_toList_eq_nil_iff.mp hnil] at hw
            exact False.elim (Finset.notMem_empty _ hw))
        · rw [List.mem_singleton] at hrq
          subst hrq
          refine hy.2 q hq g (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
          have h1 := PatternPresentation.occursIn_iff.mp hoc w
            (by rw [liftPat_support q (fun b ↦ 2 * b + 1)]; exact hw)
          rw [liftPat_config (fun b ↦ 2 * b + 1) hw] at h1
          omega

/-- Topological conjugacy between `(P.sumPresentation Q).toSubshift gen` and
`(P.toSubshift gen).sum (Q.toSubshift gen)` (`lem:disjoint-unions`). -/
noncomputable def toSubshift_sumPresentation_equiv {G : Type*} [Group G] [Finite ι]
    {gen : ι → G} (hgen : Subgroup.closure (Set.range gen) = ⊤) (P Q : SFTPresentation ι) :
    MulSubshiftEquiv ((P.sumPresentation Q).toSubshift gen)
      ((P.toSubshift gen).sum (Q.toSubshift gen)) := by
  let toA (c : Alphabet (P.sumPresentation Q).alphabet) :
      Alphabet P.alphabet ⊕ Alphabet Q.alphabet :=
    if h0 : c.val % 2 = 0 then
      .inl ⟨c.val / 2, by
        rcases mem_sumPresentation_alphabet_iff.mp c.mem with ⟨_, ha⟩ | ⟨h1, _⟩
        · exact ha
        · omega⟩
    else
      .inr ⟨c.val / 2, by
        rcases mem_sumPresentation_alphabet_iff.mp c.mem with ⟨h0', _⟩ | ⟨_, hb⟩
        · exact absurd h0' h0
        · exact hb⟩
  let ofA : Alphabet P.alphabet ⊕ Alphabet Q.alphabet → Alphabet (P.sumPresentation Q).alphabet
    | .inl a => ⟨2 * a.val, mem_sumPresentation_alphabet_iff.mpr
        (.inl ⟨by omega, by simpa [Nat.mul_div_right _ (by decide : 0 < 2)] using a.mem⟩)⟩
    | .inr b => ⟨2 * b.val + 1, mem_sumPresentation_alphabet_iff.mpr
        (.inr ⟨by omega, by
          have hdiv : (2 * b.val + 1) / 2 = b.val := by omega
          rw [hdiv]
          exact b.mem⟩)⟩
  have hof_to : ∀ c, ofA (toA c) = c := fun c ↦ by
    dsimp only [toA]
    split_ifs with h0
    · exact Alphabet.ext (by dsimp only [ofA]; omega)
    · rcases mem_sumPresentation_alphabet_iff.mp c.mem with ⟨h0', _⟩ | ⟨h1, _⟩
      · exact absurd h0' h0
      · exact Alphabet.ext (by dsimp only [ofA]; omega)
  have hto_of : ∀ s, toA (ofA s) = s := fun s ↦ by
    cases s with
    | inl a =>
      have h0 : (2 * a.val) % 2 = 0 := by omega
      dsimp only [toA, ofA]
      rw [dite_eq_left_of_eq_true (eq_true h0)]
      refine congrArg Sum.inl (Alphabet.ext ?_)
      change (2 * a.val) / 2 = a.val
      omega
    | inr b =>
      have h1 : (2 * b.val + 1) % 2 ≠ 0 := by omega
      dsimp only [toA, ofA]
      rw [dite_eq_right_of_eq_false (eq_false h1)]
      refine congrArg Sum.inr (Alphabet.ext ?_)
      change (2 * b.val + 1) / 2 = b.val
      omega
  have hmem_to : ∀ z ∈ (P.sumPresentation Q).toSubshift gen,
      (fun g ↦ toA (z g)) ∈ (P.toSubshift gen).sum (Q.toSubshift gen) := fun z hz ↦ by
    have hnat : (fun g ↦ (z g).val) ∈ (P.sumPresentation Q).toNatSet gen :=
      mem_toNatSet_iff.mpr ⟨fun g ↦ (z g).mem, mem_toSubshift_iff.mp hz⟩
    rw [mem_sumPresentation_toNatSet_iff hgen] at hnat
    rw [MulSubshift.mem_sum_iff]
    rcases hnat with ⟨hmod, hx⟩ | ⟨hmod, hy⟩
    · rw [mem_toNatSet_iff] at hx
      let x : G → Alphabet P.alphabet := fun g ↦ ⟨(z g).val / 2, hx.1 g⟩
      have hx_sub : x ∈ P.toSubshift gen := mem_toSubshift_iff.mpr hx.2
      have heq : (fun g ↦ toA (z g)) = Sum.inl ∘ x := funext fun g ↦ by
        dsimp only [toA, Function.comp_apply, x]
        rw [dite_eq_left_of_eq_true (eq_true (hmod g))]
      exact .inl ⟨x, hx_sub, heq⟩
    · rw [mem_toNatSet_iff] at hy
      let y : G → Alphabet Q.alphabet := fun g ↦ ⟨(z g).val / 2, hy.1 g⟩
      have hy_sub : y ∈ Q.toSubshift gen := mem_toSubshift_iff.mpr hy.2
      have heq : (fun g ↦ toA (z g)) = Sum.inr ∘ y := funext fun g ↦ by
        dsimp only [toA, Function.comp_apply, y]
        rw [dite_eq_right_of_eq_false (eq_false (by rw [hmod g]; decide))]
      exact .inr ⟨y, hy_sub, heq⟩
  have hmem_of : ∀ w ∈ (P.toSubshift gen).sum (Q.toSubshift gen),
      (fun g ↦ ofA (w g)) ∈ (P.sumPresentation Q).toSubshift gen := fun w hw ↦ by
    rw [MulSubshift.mem_sum_iff] at hw
    have hnat : (fun g ↦ (ofA (w g)).val) ∈ (P.sumPresentation Q).toNatSet gen := by
      rw [mem_sumPresentation_toNatSet_iff hgen]
      rcases hw with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
      · refine .inl ⟨fun g ↦ by dsimp [ofA]; omega, mem_toNatSet_iff.mpr ⟨fun g ↦ by
          dsimp [ofA]
          have hdiv : (2 * (x g).val) / 2 = (x g).val := by omega
          rw [hdiv]
          exact (x g).mem, ?_⟩⟩
        have hfn : (fun g ↦ (ofA ((Sum.inl ∘ x) g)).val / 2) = fun g ↦ (x g).val :=
          funext fun g ↦ by dsimp [ofA]; omega
        rw [hfn]
        exact mem_toSubshift_iff.mp hx
      · refine .inr ⟨fun g ↦ by dsimp [ofA]; omega, mem_toNatSet_iff.mpr ⟨fun g ↦ by
          dsimp [ofA]
          have hdiv : (2 * (y g).val + 1) / 2 = (y g).val := by omega
          rw [hdiv]
          exact (y g).mem, ?_⟩⟩
        have hfn : (fun g ↦ (ofA ((Sum.inr ∘ y) g)).val / 2) = fun g ↦ (y g).val :=
          funext fun g ↦ by dsimp [ofA]; omega
        rw [hfn]
        exact mem_toSubshift_iff.mp hy
    exact mem_toSubshift_iff.mpr (mem_toNatSet_iff.mp hnat).2
  let eqv : (P.sumPresentation Q).toSubshift gen ≃
      (P.toSubshift gen).sum (Q.toSubshift gen) :=
    { toFun := fun z ↦ ⟨fun g ↦ toA (z.1 g), hmem_to z.1 z.2⟩
      invFun := fun w ↦ ⟨fun g ↦ ofA (w.1 g), hmem_of w.1 w.2⟩
      left_inv := fun z ↦ Subtype.ext <| funext fun g ↦ hof_to (z.1 g)
      right_inv := fun w ↦ Subtype.ext <| funext fun g ↦ hto_of (w.1 g) }
  exact MulSubshiftEquiv.ofEquiv eqv (continuous_discrete_map hmem_to)
    (continuous_discrete_map hmem_of) fun _ _ ↦ rfl

end SumPresentation

end SFTPresentation

end Papers.arxiv_2401_10347
