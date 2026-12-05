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

public import Papers.arxiv_2401_10347.BergerRice

/-!
# Further Remarks: Finite-SFT Embeddings and Kari's Containment Characterization

Formalizes Section 6 of `arXiv:2401.10347` (`main.tex:384-399`, plus the remark at line 298):
1. The property `HasEmbeddingFrom X` (`ℰ(X)`) of admitting an injective subshift morphism from a
   subshift `X`, proving conjugacy invariance, equivalence with `HasFixedPoint` when `X` is a
   singleton SFT, presentation-level decidability whenever `X` is finite, and non-Bergerhood on
   groups with undecidable domino problem.
2. Kari's characterization of the decidability of the set-containment property
   `DecidableContainsSet gen X` (`𝒞(X)`) in terms of decidability of the pattern language
   `patternLanguage gen A X` (`L(X)`).

## Main declarations

* `Papers.arxiv_2401_10347.HasEmbeddingFrom`: the property `ℰ(X)` of admitting an injective
  subshift morphism from `X`.
* `Papers.arxiv_2401_10347.decidableOnPresentations_hasEmbeddingFrom_of_finite`:
  `HasEmbeddingFrom X` is decidable from `G`-SFT presentations whenever `X` is finite
  (`main.tex:387`).
* `Papers.arxiv_2401_10347.not_isBergerProperty_hasEmbeddingFrom_of_finite`: over a group with
  undecidable domino problem, `HasEmbeddingFrom X` is not a Berger property (`main.tex:298`).
* `Papers.arxiv_2401_10347.patternLanguage`,
  `Papers.arxiv_2401_10347.DecidableContainsSet`,
  `Papers.arxiv_2401_10347.decidableContainsSet_iff_computablePred_patternLanguage`: Kari's
  equivalence between decidability of `𝒞(X)` and decidability of `L(X)` (`main.tex:392-399`).

## Source correspondence

* `main.tex` (`arXiv:2401.10347`):
  - Remark after `ex:conjugacy` (lines 297–298),
  - Section 6 discussion of `ℰ(X)` for finite SFTs (line 387),
  - Kari's Proposition on `𝒞(X)` and `L(X)` (lines 391–399).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Papers.arxiv_2401_10347

/-! ### 1. Admitting an embedding from a finite subshift (`ℰ(X)`, `main.tex:387, 298`) -/

section EmbeddingFrom

/-- A subshift `Y` satisfies `HasEmbeddingFrom X Y` (`ℰ(X)`) if there is an injective morphism of
subshifts `φ : X → Y`. -/
def HasEmbeddingFrom {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) :
    ∀ {B : Type*} [TopologicalSpace B], MulSubshift B G → Prop :=
  fun {_} _ Y ↦ ∃ φ : X → Y, X.IsMorphism Y φ ∧ Function.Injective φ

theorem hasEmbeddingFrom_def {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G)
    {B : Type*} [TopologicalSpace B] (Y : MulSubshift B G) :
    HasEmbeddingFrom X Y = (∃ φ : X → Y, X.IsMorphism Y φ ∧ Function.Injective φ) := by rfl

@[simp]
theorem hasEmbeddingFrom_iff {A G : Type*} [TopologicalSpace A] [Monoid G] {X : MulSubshift A G}
    {B : Type*} [TopologicalSpace B] {Y : MulSubshift B G} :
    HasEmbeddingFrom X Y ↔ ∃ φ : X → Y, X.IsMorphism Y φ ∧ Function.Injective φ := by
  exact Iff.rfl

theorem isDynamicalProperty_hasEmbeddingFrom {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    IsDynamicalProperty G (HasEmbeddingFrom X) := by
  rw [isDynamicalProperty_def]
  rintro B C _ _ _ _ _ _ Y Z e ⟨φ, hφ, hinj⟩
  exact ⟨e ∘ φ, e.isMorphism.comp hφ, (EquivLike.injective e).comp hinj⟩

/-- When `X = (⊤ : MulSubshift PUnit G)` (`|X| = 1`), `HasEmbeddingFrom X` coincides with
`HasFixedPoint` (`prop:decidable-fixed-points`). -/
theorem hasEmbeddingFrom_top_pUnit_iff_hasFixedPoint {B G : Type*} [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) :
    HasEmbeddingFrom (⊤ : MulSubshift PUnit G) Y ↔ HasFixedPoint Y := by
  rw [hasEmbeddingFrom_iff, hasFixedPoint_iff]
  constructor
  · rintro ⟨φ, hφ, _⟩
    let x₀ : (⊤ : MulSubshift PUnit G) := ⟨fun _ ↦ PUnit.unit, trivial⟩
    refine ⟨(φ x₀).1, (φ x₀).2, fun g ↦ ?_⟩
    have hres := congrArg Subtype.val (hφ.2 g x₀)
    have hx₀ : (⊤ : MulSubshift PUnit G).restrictShift g x₀ = x₀ := rfl
    rw [hx₀] at hres
    exact hres.symm
  · rintro ⟨y, hy, hfix⟩
    let φ : (⊤ : MulSubshift PUnit G) → Y := fun _ ↦ ⟨y, hy⟩
    refine ⟨φ, ⟨continuous_const, fun g _ ↦ Subtype.ext ?_⟩,
      fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ rfl)⟩
    exact (hfix g).symm

private def allTuples : ℕ → List ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, A => (allTuples n A).flatMap fun l ↦ A.map fun a ↦ a :: l

private lemma primrec_allTuples (m : ℕ) : Primrec (allTuples m) := by
  induction m with
  | zero => exact Primrec.const [[]]
  | succ n ih =>
    have hstep : Primrec₂ (fun (A : List ℕ) (l : List ℕ) ↦ A.map fun a ↦ a :: l) :=
      (Primrec.list_map Primrec.fst (Primrec.list_cons.comp Primrec.snd
        (Primrec.snd.comp Primrec.fst)).to₂).to₂
    exact (Primrec.list_flatMap ih hstep).of_eq fun _ ↦ rfl

private lemma mem_allTuples_iff {m : ℕ} {A : List ℕ} {l : List ℕ} :
    l ∈ allTuples m A ↔ l.length = m ∧ ∀ a ∈ l, a ∈ A := by
  induction m generalizing l with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, fun ⟨h0, _⟩ ↦ h0⟩
  | succ n ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨tl, htl, a, ha, rfl⟩
      obtain ⟨hlen, hmem⟩ := ih.mp htl
      exact ⟨by simp [hlen], fun b hb ↦ by
        rcases List.mem_cons.mp hb with rfl | hbtl
        · exact ha
        · exact hmem b hbtl⟩
    · rintro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons hd tl =>
        refine ⟨tl, ih.mpr ⟨by simpa using hlen, fun b hb ↦ hmem b (List.mem_cons_of_mem _ hb)⟩,
          hd, hmem hd List.mem_cons_self, rfl⟩

private lemma listLookup_eq_some_of_keyConsistent {α β : Type} [DecidableEq α]
    {l : List (α × β)} (hcons : ∀ x ∈ l, ∀ y ∈ l, x.1 = y.1 → x.2 = y.2)
    {k : α} {v : β} (hmem : (k, v) ∈ l) : l.lookup k = some v := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp [List.lookup]
    · by_cases hk : k = hd.1
      · have heq : v = hd.2 := hcons (k, v) (List.mem_cons_of_mem _ htl) hd
          List.mem_cons_self hk
        simp [List.lookup, hk, heq]
      · have hbeq : (k == hd.1) = false := beq_false_of_ne hk
        rw [List.lookup, hbeq]
        exact ih (fun x hx y hy hxy ↦
          hcons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy) htl

private lemma primrec_of_finite {α β : Type} [Finite α] [Primcodable α]
    [Primcodable β] [Inhabited β] (f : α → β) : Primrec f := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let tbl : List (α × β) := (Finset.univ : Finset α).toList.map fun a ↦ (a, f a)
  have hcomp : Primrec fun a : α ↦ (tbl.lookup a).getD default :=
    Primrec.option_getD.comp (Primrec.listLookup.comp Primrec.id (Primrec.const tbl))
      (Primrec.const default)
  refine hcomp.of_eq fun a ↦ ?_
  have hcons : ∀ x ∈ tbl, ∀ y ∈ tbl, x.1 = y.1 → x.2 = y.2 := by
    rintro x hx y hy hxy
    rcases List.mem_map.mp hx with ⟨a₁, _, rfl⟩
    rcases List.mem_map.mp hy with ⟨a₂, _, rfl⟩
    dsimp only at hxy ⊢
    exact congrArg f hxy
  have hmem : (a, f a) ∈ tbl :=
    List.mem_map.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
  rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]

private lemma discreteTopology_of_t1_of_finite {X : Type*} [TopologicalSpace X] [T1Space X]
    [Finite X] : DiscreteTopology X :=
  discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have hfin : ({x}ᶜ : Set X).Finite := Set.toFinite _
    exact isClosed_compl_iff.mp hfin.isClosed

/-- Proposition (`main.tex:387`): for any finite subshift `X` over a discrete alphabet `A`, the
property `HasEmbeddingFrom X` (`ℰ(X)`) is decidable from `G`-SFT presentations. -/
theorem decidableOnPresentations_hasEmbeddingFrom_of_finite {G A : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    [TopologicalSpace A] [DiscreteTopology A] (X : MulSubshift A G) [Finite X] :
    DecidableOnPresentations gen (HasEmbeddingFrom X) := by
  classical
  have _ : DiscreteTopology X := discreteTopology_of_t1_of_finite
  let _ : Fintype X := Fintype.ofFinite X
  let m : ℕ := Fintype.card X
  let e : X ≃ Fin m := Fintype.equivFin X
  let _ : Fintype ι := Fintype.ofFinite ι
  let actTbl : List ((ι × ℕ) × ℕ) :=
    ((Finset.univ : Finset ι).toList.flatMap fun i ↦
      (List.range m).map fun k ↦ (i, k)).map fun ik ↦
        (ik, if hk : ik.2 < m then
          (e (X.restrictShift (gen ik.1) (e.symm ⟨ik.2, hk⟩))).1 else 0)
  let stepAct (i : ι) (k : ℕ) : ℕ := (actTbl.lookup (i, k)).getD 0
  have hstepAct : Primrec₂ stepAct :=
    (Primrec.option_getD.comp
      (Primrec.listLookup.comp Primrec.id (Primrec.const actTbl))
      (Primrec.const 0)).to₂
  have hstepAct_eval : ∀ (i : ι) (k : Fin m),
      stepAct i k.1 = (e (X.restrictShift (gen i) (e.symm k))).1 := fun i k ↦ by
    have hcons : ∀ x ∈ actTbl, ∀ y ∈ actTbl, x.1 = y.1 → x.2 = y.2 := by
      rintro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨ik₁, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨ik₂, _, rfl⟩
      dsimp only at hxy ⊢
      rw [hxy]
    have hmem_ik : (i, k.1) ∈ (Finset.univ : Finset ι).toList.flatMap fun j ↦
        (List.range m).map fun r ↦ (j, r) :=
      List.mem_flatMap.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i),
        List.mem_map.mpr ⟨k.1, List.mem_range.mpr k.isLt, rfl⟩⟩
    have hmem : ((i, k.1), (e (X.restrictShift (gen i) (e.symm k))).1) ∈ actTbl :=
      List.mem_map.mpr ⟨(i, k.1), hmem_ik, by simp [k.isLt]⟩
    dsimp only [stepAct]
    rw [listLookup_eq_some_of_keyConsistent hcons hmem, Option.getD_some]
  let evalAct (w : FreeMonoid ι) (k : ℕ) : ℕ := w.toList.foldl (fun acc i ↦ stepAct i acc) k
  have hevalAct : Primrec₂ evalAct :=
    (Primrec.list_foldl (FreeMonoid.primrec_toList.comp Primrec.fst) Primrec.snd
      (hstepAct.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp Primrec.snd)).to₂).to₂
  have hevalAct_eval : ∀ (w : FreeMonoid ι) (k : Fin m),
      evalAct w k.1 = (e (X.restrictShift (evalWord gen w) (e.symm k))).1 := fun w k ↦ by
    have hlist : ∀ (l : List ι) (k₀ : Fin m),
        l.foldl (fun acc i ↦ stepAct i acc) k₀.1 =
          (e (X.restrictShift (evalWord gen (FreeMonoid.ofList l)) (e.symm k₀))).1 := fun l ↦ by
      induction l with
      | nil => intro k₀; simp [FreeMonoid.ofList_nil]
      | cons i tl ih =>
        intro k₀
        rw [List.foldl_cons, hstepAct_eval i k₀]
        let k₁ := e (X.restrictShift (gen i) (e.symm k₀))
        have ih₁ := ih k₁
        have hsplit : FreeMonoid.ofList (i :: tl) = FreeMonoid.of i * FreeMonoid.ofList tl := rfl
        rw [hsplit, evalWord_mul, evalWord_of, X.restrictShift_mul]
        simpa [k₁] using ih₁
    simpa [evalAct, FreeMonoid.ofList_toList] using hlist w.toList k
  let orbitList (k₁ k₂ : Fin m) : List (ℕ × ℕ) :=
    ((Finset.univ : Finset (Fin m × Fin m)).toList.filter fun uv ↦
      decide (∃ g : G, X.restrictShift g (e.symm k₁) = e.symm uv.1 ∧
        X.restrictShift g (e.symm k₂) = e.symm uv.2)).map fun uv ↦ (uv.1.1, uv.2.1)
  let injSpecs : List (List (ℕ × ℕ)) :=
    ((Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).toList).map fun p ↦
      orbitList p.1 p.2
  have hxy_ok : PrimrecRel (fun (xy : FreeMonoid ι × ℕ) (lk : List ℕ × ℕ) ↦
      lk.1.getD (evalAct xy.1 lk.2) 0 = xy.2) :=
    Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.snd)
        (hevalAct.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.fst)
  have hocc : PrimrecRel (fun (p : PatternPresentation ι) (lk : List ℕ × ℕ) ↦
      ∀ xy ∈ p.toList, lk.1.getD (evalAct xy.1 lk.2) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hxy_ok).comp
      (PatternPresentation.primrec_toList.comp Primrec.fst) Primrec.snd
  have hnot_occ : PrimrecRel (fun (k : ℕ)
      (pPl : PatternPresentation ι × (SFTPresentation ι × List ℕ)) ↦
      ¬ ∀ xy ∈ pPl.1.toList, pPl.2.2.getD (evalAct xy.1 k) 0 = xy.2) :=
    (hocc.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)).not
  have hallk : PrimrecRel (fun (p : PatternPresentation ι) (Pl : SFTPresentation ι × List ℕ) ↦
      ∀ k ∈ List.range m, ¬ ∀ xy ∈ p.toList, Pl.2.getD (evalAct xy.1 k) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hnot_occ).comp (Primrec.const (List.range m)) Primrec.id
  have hallp : PrimrecRel (fun (l : List ℕ) (P : SFTPresentation ι) ↦
      ∀ p ∈ P.forbiddenList, ∀ k ∈ List.range m,
        ¬ ∀ xy ∈ p.toList, l.getD (evalAct xy.1 k) 0 = xy.2) :=
    (PrimrecRel.forall_mem_list hallk).comp
      (SFTPresentation.primrec_forbiddenList.comp Primrec.snd)
      (Primrec.pair Primrec.snd Primrec.fst)
  have hne_pair : PrimrecRel (fun (ab : ℕ × ℕ) (l : List ℕ) ↦
      l.getD ab.1 0 ≠ l.getD ab.2 0) :=
    (Primrec.eq.comp
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.fst.comp Primrec.fst))
      ((Primrec.list_getD 0).comp Primrec.snd (Primrec.snd.comp Primrec.fst))).not
  have horb_ok : PrimrecRel (fun (orb : List (ℕ × ℕ)) (l : List ℕ) ↦
      ∃ ab ∈ orb, l.getD ab.1 0 ≠ l.getD ab.2 0) :=
    (PrimrecRel.exists_mem_list hne_pair).comp Primrec.fst Primrec.snd
  have hinj_ok : PrimrecPred fun l : List ℕ ↦
      ∀ orb ∈ injSpecs, ∃ ab ∈ orb, l.getD ab.1 0 ≠ l.getD ab.2 0 :=
    (PrimrecRel.forall_mem_list horb_ok).comp (Primrec.const injSpecs) Primrec.id
  have hboth : PrimrecRel (fun (l : List ℕ) (P : SFTPresentation ι) ↦
      (∀ p ∈ P.forbiddenList, ∀ k ∈ List.range m,
        ¬ ∀ xy ∈ p.toList, l.getD (evalAct xy.1 k) 0 = xy.2) ∧
      (∀ orb ∈ injSpecs, ∃ ab ∈ orb, l.getD ab.1 0 ≠ l.getD ab.2 0)) :=
    hallp.and (hinj_ok.comp Primrec.fst)
  have hex : PrimrecPred fun P : SFTPresentation ι ↦
      ∃ l ∈ allTuples m P.alphabetList,
        (∀ p ∈ P.forbiddenList, ∀ k ∈ List.range m,
          ¬ ∀ xy ∈ p.toList, l.getD (evalAct xy.1 k) 0 = xy.2) ∧
        (∀ orb ∈ injSpecs, ∃ ab ∈ orb, l.getD ab.1 0 ≠ l.getD ab.2 0) :=
    (PrimrecRel.exists_mem_list hboth).comp
      ((primrec_allTuples m).comp SFTPresentation.primrec_alphabetList) Primrec.id
  rw [decidableOnPresentations_def]
  refine hex.computablePred.of_eq fun P ↦ ?_
  rw [hasEmbeddingFrom_iff]
  constructor
  · rintro ⟨l, hl, hforb, hinj⟩
    obtain ⟨hlen, hmem⟩ := mem_allTuples_iff.mp hl
    let c : X → Alphabet P.alphabet := fun x ↦
      let hlt : (e x).1 < l.length := by rw [hlen]; exact (e x).isLt
      ⟨l[(e x).1], SFTPresentation.mem_alphabetList_iff.mp (hmem _ (List.getElem_mem hlt))⟩
    have hc_val : ∀ x : X, (c x).val = l.getD (e x).1 0 := fun x ↦ by
      have hlt : (e x).1 < l.length := by rw [hlen]; exact (e x).isLt
      dsimp only [c]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hmem_sub : ∀ x : X, (fun g ↦ c (X.restrictShift g x)) ∈ P.toSubshift gen := fun x ↦ by
      rw [SFTPresentation.mem_toSubshift_iff]
      intro p hp g hoc
      let k : Fin m := e (X.restrictShift g x)
      refine hforb p (SFTPresentation.mem_forbiddenList_iff.mpr hp) k.1
        (List.mem_range.mpr k.isLt) fun xy hxy ↦ ?_
      rw [PatternPresentation.mem_toList_iff] at hxy
      have hoc_xy := PatternPresentation.occursIn_iff.mp hoc xy.1 hxy.1
      rw [hxy.2, ← hoc_xy, hc_val, hevalAct_eval xy.1 k]
      congr 2
      simp [k, X.restrictShift_mul]
    let φ : X → P.toSubshift gen := fun x ↦ ⟨fun g ↦ c (X.restrictShift g x), hmem_sub x⟩
    refine ⟨φ, ⟨continuous_of_discreteTopology, fun g x ↦ Subtype.ext <| funext fun h ↦ ?_⟩,
      fun x₁ x₂ hφ ↦ ?_⟩
    · simp [φ, MulSubshift.coe_restrictShift, mulShift_apply, X.restrictShift_mul]
    · by_contra hne
      have hk_ne : e x₁ ≠ e x₂ := fun he ↦ hne (e.injective he)
      have horb_mem : orbitList (e x₁) (e x₂) ∈ injSpecs :=
        List.mem_map.mpr ⟨(e x₁, e x₂),
          Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ne⟩), rfl⟩
      obtain ⟨ab, hab_mem, hab_ne⟩ := hinj _ horb_mem
      rcases List.mem_map.mp hab_mem with ⟨uv, huv, rfl⟩
      rw [List.mem_filter, Finset.mem_toList, decide_eq_true_eq] at huv
      rcases huv.2 with ⟨g, hg₁, hg₂⟩
      rw [e.symm_apply_apply] at hg₁ hg₂
      have heq := congrArg Alphabet.val (congrFun (congrArg Subtype.val hφ) g)
      simp only [φ, hc_val, hg₁, hg₂, e.apply_symm_apply] at heq
      exact hab_ne heq
  · rintro ⟨φ, hφ, hinj⟩
    let l : List ℕ := List.ofFn fun k : Fin m ↦ ((φ (e.symm k)).1 1).val
    have hl_mem : l ∈ allTuples m P.alphabetList := by
      refine mem_allTuples_iff.mpr ⟨by simp [l], fun a ha ↦ ?_⟩
      rcases List.mem_ofFn.mp ha with ⟨k, rfl⟩
      exact SFTPresentation.mem_alphabetList_iff.mpr ((φ (e.symm k)).1 1).mem
    have hl_getD : ∀ k : Fin m, l.getD k.1 0 = ((φ (e.symm k)).1 1).val := fun k ↦ by
      have hlt : k.1 < l.length := by simp [l]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      simp [l]
    have hphi_val : ∀ (x : X) (g : G),
        ((φ x).1 g).val = ((φ (X.restrictShift g x)).1 1).val := fun x g ↦ by
      have hres := congrArg Alphabet.val (congrFun (congrArg Subtype.val (hφ.2 g x)) 1)
      simpa [MulSubshift.coe_restrictShift, mulShift_apply] using hres.symm
    refine ⟨l, hl_mem, fun p hp k hk hoc ↦ ?_, fun orb horb ↦ ?_⟩
    · have hklt : k < m := List.mem_range.mp hk
      let y : X := e.symm ⟨k, hklt⟩
      have hy_sub := SFTPresentation.mem_toSubshift_iff.mp (φ y).2
      refine hy_sub p (SFTPresentation.mem_forbiddenList_iff.mp hp) 1
        (PatternPresentation.occursIn_iff.mpr fun w hw ↦ ?_)
      have hmem := hoc (w, p.config w) (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩)
      dsimp only at hmem
      have hact : evalAct w k = (e (X.restrictShift (evalWord gen w) y)).1 :=
        hevalAct_eval w ⟨k, hklt⟩
      rw [hact] at hmem
      rw [one_mul, hphi_val y (evalWord gen w),
        ← e.symm_apply_apply (X.restrictShift (evalWord gen w) y),
        ← hl_getD (e (X.restrictShift (evalWord gen w) y))]
      exact hmem
    · rcases List.mem_map.mp horb with ⟨p, hp, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter] at hp
      have hne : e.symm p.1 ≠ e.symm p.2 := fun heq ↦ hp.2 (e.symm.injective heq)
      have hphi_ne : (φ (e.symm p.1)).1 ≠ (φ (e.symm p.2)).1 := fun heq ↦
        hne (hinj (Subtype.ext heq))
      have hex_g : ∃ g : G, (φ (e.symm p.1)).1 g ≠ (φ (e.symm p.2)).1 g := by
        by_contra hall
        push Not at hall
        exact hphi_ne (funext hall)
      obtain ⟨g, hg⟩ := hex_g
      let u := e (X.restrictShift g (e.symm p.1))
      let v := e (X.restrictShift g (e.symm p.2))
      have huv_mem : (u.1, v.1) ∈ orbitList p.1 p.2 :=
        List.mem_map.mpr ⟨(u, v), List.mem_filter.mpr ⟨Finset.mem_toList.mpr (Finset.mem_univ _),
          decide_eq_true ⟨g, (e.symm_apply_apply _).symm, (e.symm_apply_apply _).symm⟩⟩, rfl⟩
      refine ⟨(u.1, v.1), huv_mem, fun heq ↦ hg (Alphabet.ext ?_)⟩
      rw [hphi_val (e.symm p.1) g, hphi_val (e.symm p.2) g]
      dsimp only at heq
      rw [hl_getD u, hl_getD v, e.symm_apply_apply, e.symm_apply_apply] at heq
      exact heq

/-- Corollary (`main.tex:298`): over a group with undecidable domino problem, `HasEmbeddingFrom X`
is never a Berger property when `X` is finite. -/
theorem not_isBergerProperty_hasEmbeddingFrom_of_finite {G A : Type*} [Group G]
    (hG : HasUndecidableDominoProblem G) [TopologicalSpace A] [DiscreteTopology A]
    (X : MulSubshift A G) [Finite X] :
    ¬ IsBergerProperty G (HasEmbeddingFrom X) := by
  have _ := hG.fg
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  intro hB
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG hB
    (decidableOnPresentations_hasEmbeddingFrom_of_finite gen X)

end EmbeddingFrom

/-! ### 2. Kari's characterization of set-containment decidability (`main.tex:391-399`) -/

section KariContainment

/-- The finite-pattern language `L(X)` (`main.tex:394`) of a configuration set `X ⊆ G → ℕ`
over alphabet `A ⊂ ℕ`. -/
def patternLanguage {G : Type*} {ι : Type} [Group G] [DecidableEq ι] (gen : ι → G)
    (A : Finset ℕ) (X : Set (G → ℕ)) : Set (PatternPresentation ι) :=
  {p : PatternPresentation ι |
    (∀ w ∈ p.support, p.config w ∈ A) ∧ ∃ x ∈ X, ∃ g : G, p.occursIn gen x g}

theorem patternLanguage_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι] (gen : ι → G)
    (A : Finset ℕ) (X : Set (G → ℕ)) :
    patternLanguage gen A X =
      {p : PatternPresentation ι |
        (∀ w ∈ p.support, p.config w ∈ A) ∧ ∃ x ∈ X, ∃ g : G, p.occursIn gen x g} := by rfl

@[simp]
theorem mem_patternLanguage_iff {G : Type*} {ι : Type} [Group G] [DecidableEq ι] {gen : ι → G}
    {A : Finset ℕ} {X : Set (G → ℕ)} {p : PatternPresentation ι} :
    p ∈ patternLanguage gen A X ↔
      (∀ w ∈ p.support, p.config w ∈ A) ∧ ∃ x ∈ X, ∃ g : G, p.occursIn gen x g := by
  exact Iff.rfl

theorem mem_patternLanguage_toNatSet_iff {G : Type*} {ι : Type} [Group G] [DecidableEq ι]
    {gen : ι → G} {P₀ : SFTPresentation ι} {p : PatternPresentation ι} :
    p ∈ patternLanguage gen P₀.alphabet (P₀.toNatSet gen) ↔
      ∃ x ∈ P₀.toNatSet gen, ∃ g : G, p.occursIn gen x g := by
  refine ⟨fun h ↦ h.2, fun ⟨x, hx, g, hoc⟩ ↦ ⟨fun w hw ↦ ?_, x, hx, g, hoc⟩⟩
  rw [← PatternPresentation.occursIn_iff.mp hoc w hw]
  exact (SFTPresentation.mem_toNatSet_iff.mp hx).1 _

/-- Decidability of the set-containment property `𝒞(X)` (`main.tex:391-393`): given an SFT
presentation `Q`, decide whether `X ⊆ Q.toNatSet gen`. -/
def DecidableContainsSet {G : Type*} {ι : Type} [Group G] [DecidableEq ι] [Primcodable ι]
    (gen : ι → G) (X : Set (G → ℕ)) : Prop :=
  ComputablePred fun Q : SFTPresentation ι ↦ X ⊆ Q.toNatSet gen

theorem decidableContainsSet_def {G : Type*} {ι : Type} [Group G] [DecidableEq ι] [Primcodable ι]
    (gen : ι → G) (X : Set (G → ℕ)) :
    DecidableContainsSet gen X =
      ComputablePred fun Q : SFTPresentation ι ↦ X ⊆ Q.toNatSet gen := by rfl

/-- Kari's Proposition (`main.tex:392-399`): for any configuration set `X ⊆ G → A`, `𝒞(X)` is
decidable from SFT presentations if and only if the pattern language `L(X)` is decidable. -/
theorem decidableContainsSet_iff_computablePred_patternLanguage {G : Type*} {ι : Type} [Group G]
    [DecidableEq ι] [Primcodable ι] (gen : ι → G) (A : Finset ℕ) (X : Set (G → ℕ))
    (hXA : ∀ x ∈ X, ∀ g : G, x g ∈ A) :
    DecidableContainsSet gen X ↔
      ComputablePred fun p : PatternPresentation ι ↦ p ∈ patternLanguage gen A X := by
  classical
  let AList : List ℕ := A.toList
  constructor
  · intro hC
    rw [decidableContainsSet_def] at hC
    let mkQ : PatternPresentation ι → SFTPresentation ι :=
      fun p ↦ SFTPresentation.ofLists AList [p]
    have hmkQ : Computable mkQ :=
      (SFTPresentation.primrec_ofLists.to_comp).comp (Computable.const AList)
        (Primrec.list_cons.to_comp.comp Computable.id (Computable.const []))
    have hred : (fun p : PatternPresentation ι ↦ p ∉ patternLanguage gen A X) ≤₀
        (fun Q : SFTPresentation ι ↦ X ⊆ Q.toNatSet gen) := by
      refine ⟨mkQ, hmkQ, fun p ↦ ?_⟩
      by_cases hpA : ∀ w ∈ p.support, p.config w ∈ A
      · have hforb : (mkQ p).forbidden = {p} := by
          ext q
          simp only [mkQ, SFTPresentation.mem_ofLists_forbidden_iff, List.mem_singleton,
            Finset.mem_singleton]
          refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun xy hxy ↦ ?_⟩⟩
          subst h
          rw [PatternPresentation.mem_toList_iff] at hxy
          exact Finset.mem_toList.mpr (hxy.2 ▸ hpA xy.1 hxy.1)
        simp only [mem_patternLanguage_iff, not_and, not_exists, SFTPresentation.toNatSet_def,
          Set.subset_def, Set.mem_ofPred_eq]
        constructor
        · intro hp x hx
          refine ⟨fun g ↦ ?_, fun q hq g hoc ↦ ?_⟩
          · dsimp only [mkQ]
            rw [SFTPresentation.ofLists_alphabet]
            exact List.mem_toFinset.mpr (Finset.mem_toList.mpr (hXA x hx g))
          · rw [hforb, Finset.mem_singleton] at hq
            subst hq
            exact hp hpA x hx g hoc
        · intro hsub _ x hx g hoc
          have hq := (hsub x hx).2 p (hforb ▸ Finset.mem_singleton_self p) g
          exact hq hoc
      · have hnotL : p ∉ patternLanguage gen A X := fun h ↦ hpA h.1
        have hsub : X ⊆ (mkQ p).toNatSet gen := by
          intro x hx
          rw [SFTPresentation.mem_toNatSet_iff]
          refine ⟨fun g ↦ ?_, fun q hq g hoc ↦ ?_⟩
          · dsimp only [mkQ]
            rw [SFTPresentation.ofLists_alphabet]
            exact List.mem_toFinset.mpr (Finset.mem_toList.mpr (hXA x hx g))
          · dsimp only [mkQ] at hq
            rw [SFTPresentation.mem_ofLists_forbidden_iff, List.mem_singleton] at hq
            rcases hq with ⟨rfl, hqA⟩
            exact hpA fun w hw ↦ Finset.mem_toList.mp
              (hqA (w, q.config w) (PatternPresentation.mem_toList_iff.mpr ⟨hw, rfl⟩))
        exact iff_of_true hnotL hsub
    exact (hC.computable_of_manyOneReducible hred).not.of_eq fun _ ↦ not_not
  · intro hL
    rw [decidableContainsSet_def]
    let usedSymbols : List ℕ :=
      AList.filter fun a ↦ decide (PatternPresentation.singleton 1 a ∈ patternLanguage gen A X)
    have hmem_used : ∀ a : ℕ,
        a ∈ usedSymbols ↔ a ∈ A ∧ PatternPresentation.singleton 1 a ∈ patternLanguage gen A X :=
      fun a ↦ by simp [usedSymbols, AList]
    have hα_rel : PrimrecRel (fun (a : ℕ) (Q : SFTPresentation ι) ↦ a ∈ Q.alphabetList) :=
      ((PrimrecRel.exists_mem_list Primrec.eq).comp
        (SFTPresentation.primrec_alphabetList.comp Primrec.snd) Primrec.fst).of_eq fun _ ↦ by
        simp
    have hα : ComputablePred fun Q : SFTPresentation ι ↦
        ∀ a ∈ usedSymbols, a ∈ Q.alphabetList :=
      ((PrimrecRel.forall_mem_list hα_rel).comp (Primrec.const usedSymbols)
        Primrec.id).computablePred
    have hnotL : ComputablePred fun p : PatternPresentation ι ↦ p ∉ patternLanguage gen A X :=
      hL.not
    have hnotL2 : ComputablePred fun qp : SFTPresentation ι × PatternPresentation ι ↦
        qp.2 ∉ patternLanguage gen A X :=
      hnotL.computable_of_manyOneReducible ⟨Prod.snd, Computable.snd, fun _ ↦ Iff.rfl⟩
    have hF : ComputablePred fun Q : SFTPresentation ι ↦
        ∀ q ∈ Q.forbiddenList, q ∉ patternLanguage gen A X :=
      ComputablePred.forall_mem_list SFTPresentation.primrec_forbiddenList.to_comp hnotL2
    have hboth : ComputablePred fun Q : SFTPresentation ι ↦
        (∀ a ∈ usedSymbols, a ∈ Q.alphabetList) ∧
          (∀ q ∈ Q.forbiddenList, q ∉ patternLanguage gen A X) := by
      rcases hα with ⟨d₁, hc₁⟩
      rcases hF with ⟨d₂, hc₂⟩
      refine ⟨fun Q ↦ @instDecidableAnd _ _ (d₁ Q) (d₂ Q), ?_⟩
      refine (Primrec.and.to_comp.comp hc₁ hc₂).of_eq fun Q ↦ ?_
      by_cases h1 : ∀ a ∈ usedSymbols, a ∈ Q.alphabetList
      · by_cases h2 : ∀ q ∈ Q.forbiddenList, q ∉ patternLanguage gen A X
        · rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true ⟨h1, h2⟩]; rfl
        · rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false (fun h ↦ h2 h.2)]; rfl
      · rw [decide_eq_false h1, Bool.false_and, decide_eq_false (fun h ↦ h1 h.1)]
    refine hboth.of_eq fun Q ↦ ⟨fun ⟨h1, h2⟩ x hx ↦ ?_, fun hsub ↦ ⟨?_, ?_⟩⟩
    · rw [SFTPresentation.mem_toNatSet_iff]
      refine ⟨fun g ↦ SFTPresentation.mem_alphabetList_iff.mp (h1 (x g) ?_),
        fun q hq g hoc ↦ ?_⟩
      · refine (hmem_used (x g)).mpr ⟨hXA x hx g, fun w hw ↦ ?_, x, hx, g, ?_⟩
        · rw [PatternPresentation.singleton_support, Finset.mem_singleton] at hw
          subst hw
          simpa using hXA x hx g
        · exact (PatternPresentation.occursIn_singleton gen 1 (x g) x g).mpr (by simp)
      · refine h2 q (SFTPresentation.mem_forbiddenList_iff.mpr hq) ⟨fun w hw ↦ ?_, x, hx, g, hoc⟩
        rw [← PatternPresentation.occursIn_iff.mp hoc w hw]
        exact hXA x hx _
    · intro a ha
      obtain ⟨_, _, x, hx, g, hoc⟩ := (hmem_used a).mp ha
      rw [PatternPresentation.occursIn_singleton, evalWord_one, mul_one] at hoc
      exact SFTPresentation.mem_alphabetList_iff.mpr
        (hoc ▸ (SFTPresentation.mem_toNatSet_iff.mp (hsub hx)).1 g)
    · intro q hq ⟨_, x, hx, g, hoc⟩
      exact (SFTPresentation.mem_toNatSet_iff.mp (hsub hx)).2 q
        (SFTPresentation.mem_forbiddenList_iff.mp hq) g hoc

/-- Kari's Proposition (`main.tex:392-399`) specialized to a presented SFT `P₀.toNatSet gen`. -/
theorem decidableContainsSet_toNatSet_iff_computablePred_patternLanguage {G : Type*} {ι : Type}
    [Group G] [DecidableEq ι] [Primcodable ι] (gen : ι → G) (P₀ : SFTPresentation ι) :
    DecidableContainsSet gen (P₀.toNatSet gen) ↔
      ComputablePred fun p : PatternPresentation ι ↦
        p ∈ patternLanguage gen P₀.alphabet (P₀.toNatSet gen) :=
  decidableContainsSet_iff_computablePred_patternLanguage gen P₀.alphabet (P₀.toNatSet gen)
    fun _ hx ↦ (SFTPresentation.mem_toNatSet_iff.mp hx).1

end KariContainment

end Papers.arxiv_2401_10347
