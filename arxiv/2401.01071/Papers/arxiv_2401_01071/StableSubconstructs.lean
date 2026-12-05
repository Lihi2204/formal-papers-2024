module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongliang Lai, Qingzhu Luo, "Cartesian
   closed and stable subconstructs of [0,1]-Cat", arXiv:2401.01071,
   https://arxiv.org/abs/2401.01071. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01071.RealEnrichedCat

import Mathlib.Order.CompleteLatticeIntervals

/-!
# Suitable Subsets and Classification of Stable Subconstructs of $[0, 1]\text{-}\mathbf{Cat}$

This module formalizes the two-point fibre isomorphism $[0, 1]\text{-}\mathbf{Cat}(\mathbb{2})
\cong [0, 1]^2$, suitable subsets $S \subseteq [0, 1]^2$, the order isomorphism between stable
subconstructs of $[0, 1]\text{-}\mathbf{Cat}$ and suitable subsets of $[0, 1]^2$, complete
subquantales $(K, T, 1)$ and $K$-categories $K\text{-}\mathbf{Cat}$, the t-norm square-root pair
suitable subset, and the characterization of stable subconstructs containing $\mathbf{POrd}$, in
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_01071.twoPointRealCat`, `Papers.arxiv_2401_01071.fibreTwoPointOrderIso`,
  `Papers.arxiv_2401_01071.IsSuitableSubset`,
  `Papers.arxiv_2401_01071.isSuitableSubset_subconstructTwoPointSet`.
- `Papers.arxiv_2401_01071.realCatSubconstruct`, `Papers.arxiv_2401_01071.RealCatSub`,
  `Papers.arxiv_2401_01071.realCatSubCoreflectObj`,
  `Papers.arxiv_2401_01071.realCatSubReflectObj`,
  `Papers.arxiv_2401_01071.isStableSubconstruct_realCat_iff`,
  `Papers.arxiv_2401_01071.stableSubconstructOrderIso`.
- `Papers.arxiv_2401_01071.CompleteSubquantale`, `Papers.arxiv_2401_01071.KCat`,
  `Papers.arxiv_2401_01071.realCatSubTwoPointEquivPreord`,
  `Papers.arxiv_2401_01071.diagSet`,
  `Papers.arxiv_2401_01071.isSuitableSubset_tnormSqrtPairSet`,
  `Papers.arxiv_2401_01071.stableSubconstruct_contains_preord_iff`,
  `Papers.arxiv_2401_01071.isStableSubconstruct_and_preord_le_iff`.

## Source correspondence

From `main.tex` (`arXiv:2401.01071`, `v1`):

- Proposition 3.3 (`\label{suit-set}`, lines 383–437): `twoPointRealCat`, `fibreTwoPointOrderIso`,
  `IsSuitableSubset`, `subconstructTwoPointSet`, `isSuitableSubset_subconstructTwoPointSet`.
- Example 3.4(1)–(2) (lines 438–462): `CompleteSubquantale`, `KCat`,
  `realCatSubTwoPointEquivPreord`, `diagSet`, `isSuitableSubset_diagSet`,
  `isSuitableSubset_tnormSqrtPairSet`.
- Proposition 3.5 (`\label{stable sub}`, lines 464–531): `realCatSubconstruct`, `RealCatSub`,
  `realCatSubCoreflectObj`, `realCatSubReflectObj`, `isStableSubconstruct_realCatSubconstruct`,
  `isStableSubconstruct_realCat_iff`, `stableSubconstructOrderIso`.
- Corollary 3.6 (lines 533–565): `stableSubconstruct_contains_preord_iff`,
  `isStableSubconstruct_and_preord_le_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01071

open CategoryTheory PaperLib.CategoryTheory unitInterval

@[simp] private lemma unitInterval_bot_eq_zero : (⊥ : I) = 0 := rfl
@[simp] private lemma unitInterval_top_eq_one : (⊤ : I) = 1 := rfl

section SuitableSubsetsAndClassification

universe u

/-- Universe-lifted two-point carrier $\mathbb{2} = \{0, 1\}$ in `Type u`. -/
abbrev TwoPoint : Type u := ULift.{u} (Fin 2)

/-- Two-point $[0, 1]$-category $(\mathbb{2}, a, b)$ on `ULift.{u} (Fin 2)`. -/
def twoPointRealCat (T : TNorm) (a b : I) : RealCat.{u} T where
  carrier := TwoPoint.{u}
  homVal x y := if x.down = y.down then 1 else if x.down = 0 then a else b
  refl' _ := by simp
  trans' x y z := by
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [le_one']

@[simp, grind =] lemma twoPointRealCat_homVal_zero_one (T : TNorm) (a b : I) :
    (twoPointRealCat.{u} T a b).homVal ⟨0⟩ ⟨1⟩ = a := rfl
@[simp, grind =] lemma twoPointRealCat_homVal_one_zero (T : TNorm) (a b : I) :
    (twoPointRealCat.{u} T a b).homVal ⟨1⟩ ⟨0⟩ = b := rfl

/-- Order isomorphism $[0, 1]\text{-}\mathbf{Cat}(\mathbb{2}) \cong [0, 1]^2$. -/
noncomputable def fibreTwoPointOrderIso (T : TNorm) :
    Fibre (realCatForget.{u} T) TwoPoint.{u} ≃o I × I where
  toFun F :=
    let e : TwoPoint.{u} = F.1.carrier := F.2.symm
    (F.1.homVal (cast e ⟨0⟩) (cast e ⟨1⟩), F.1.homVal (cast e ⟨1⟩) (cast e ⟨0⟩))
  invFun p := ⟨twoPointRealCat.{u} T p.1 p.2, rfl⟩
  left_inv F := by
    rcases F with ⟨⟨X, r, hr, ht⟩, hA⟩; change X = TwoPoint.{u} at hA; subst hA
    apply Fibre.ext; refine RealCat.mk_eq_mk fun ⟨x⟩ ⟨y⟩ ↦ ?_
    fin_cases x <;> fin_cases y <;> first | rfl | exact (hr _).symm
  right_inv _ := by ext <;> rfl
  map_rel_iff' {F G} := by
    rw [Fibre.le_iff]
    rcases F with ⟨⟨X, r, hr, ht⟩, hA⟩; rcases G with ⟨⟨Y, s, hs, hu⟩, hB⟩
    change X = TwoPoint.{u} at hA; change Y = TwoPoint.{u} at hB; subst hA; subst hB
    dsimp; constructor
    · rintro ⟨h₁, h₂⟩
      refine ⟨⟨_root_.id, fun ⟨x⟩ ⟨y⟩ ↦ ?_⟩, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩
      fin_cases x <;> fin_cases y <;>
        first | exact h₁ | exact h₂ | (change r _ _ ≤ s _ _; rw [hr, hs])
    · rintro ⟨f, hf⟩
      have hfx : ∀ z : TwoPoint.{u}, f z = z := fun z ↦ ConcreteCategory.congr_hom hf z
      refine ⟨?_, ?_⟩
      · change r ⟨0⟩ ⟨1⟩ ≤ s ⟨0⟩ ⟨1⟩; simpa only [hfx] using RealCat.hom_map_le f ⟨0⟩ ⟨1⟩
      · change r ⟨1⟩ ⟨0⟩ ≤ s ⟨1⟩ ⟨0⟩; simpa only [hfx] using RealCat.hom_map_le f ⟨1⟩ ⟨0⟩

/-- Two-point fibre subset $\mathbf{A}(\mathbb{2}) \subseteq [0, 1]^2$. -/
def subconstructTwoPointSet {T : TNorm} (P : ObjectProperty (RealCat.{u} T)) : Set (I × I) :=
  { p : I × I | P (twoPointRealCat.{u} T p.1 p.2) }
@[simp, grind =] lemma mem_subconstructTwoPointSet_iff {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)} {p : I × I} :
    p ∈ subconstructTwoPointSet P ↔ P (twoPointRealCat.{u} T p.1 p.2) := Iff.rfl

/-- A subset $S \subseteq [0, 1]^2$ is a suitable subset with respect to $T$ ((S1)–(S3)). -/
def IsSuitableSubset (T : TNorm) (S : Set (I × I)) : Prop :=
  (∀ s : Set (I × I), s ⊆ S → sSup s ∈ S) ∧ (∀ s : Set (I × I), s ⊆ S → sInf s ∈ S) ∧
  (∀ a b : I, (a, b) ∈ S → (b, a) ∈ S) ∧
  (∀ a₁ b₁ a₂ b₂ : I, (a₁, b₁) ∈ S → (a₂, b₂) ∈ S → (T a₁ a₂, T b₁ b₂) ∈ S)

namespace IsSuitableSubset

variable {T : TNorm} {S : Set (I × I)}

lemma sSup_mem (hS : IsSuitableSubset T S) {s : Set (I × I)} (hs : s ⊆ S) : sSup s ∈ S := hS.1 s hs
lemma sInf_mem (hS : IsSuitableSubset T S) {s : Set (I × I)} (hs : s ⊆ S) : sInf s ∈ S :=
  hS.2.1 s hs
lemma swap_mem (hS : IsSuitableSubset T S) {a b : I} (h : (a, b) ∈ S) : (b, a) ∈ S :=
  hS.2.2.1 a b h
lemma tnorm_mem (hS : IsSuitableSubset T S) {a₁ b₁ a₂ b₂ : I}
    (h₁ : (a₁, b₁) ∈ S) (h₂ : (a₂, b₂) ∈ S) : (T a₁ a₂, T b₁ b₂) ∈ S := hS.2.2.2 a₁ b₁ a₂ b₂ h₁ h₂
/-- Complete sublattice of $[0, 1]^2$ associated to a suitable subset $S$. -/
noncomputable def toCompleteSublattice (hS : IsSuitableSubset T S) : CompleteSublattice (I × I) :=
  CompleteSublattice.mk' S (fun s hs ↦ hS.1 s hs) (fun s hs ↦ hS.2.1 s hs)
lemma bot_mem (hS : IsSuitableSubset T S) : ((0 : I), (0 : I)) ∈ S :=
  hS.toCompleteSublattice.bot_mem
lemma top_mem (hS : IsSuitableSubset T S) : ((1 : I), (1 : I)) ∈ S :=
  hS.toCompleteSublattice.top_mem
lemma sup_mem (hS : IsSuitableSubset T S) {p q : I × I} (hp : p ∈ S) (hq : q ∈ S) : p ⊔ q ∈ S :=
  hS.toCompleteSublattice.supClosed hp hq
lemma inf_mem (hS : IsSuitableSubset T S) {p q : I × I} (hp : p ∈ S) (hq : q ∈ S) : p ⊓ q ∈ S :=
  hS.toCompleteSublattice.infClosed hp hq
lemma iInf_mem {ι : Sort*} (hS : IsSuitableSubset T S) {f : ι → I × I} (hf : ∀ i, f i ∈ S) :
    (⨅ i, f i) ∈ S := by rw [iInf]; exact hS.sInf_mem (by rintro _ ⟨i, rfl⟩; exact hf i)

end IsSuitableSubset

private def threePointHomVal (T : TNorm) (a₁ b₁ a₂ b₂ : I) (x y : ULift.{u} (Fin 3)) : I :=
  if x = y then 1
  else if x.down = 0 ∧ y.down = 1 then a₁ else if x.down = 0 ∧ y.down = 2 then T a₁ a₂
  else if x.down = 1 ∧ y.down = 0 then b₁ else if x.down = 1 ∧ y.down = 2 then a₂
  else if x.down = 2 ∧ y.down = 0 then T b₁ b₂ else b₂

private def threePointRealCat (T : TNorm) (a₁ b₁ a₂ b₂ : I) : RealCat.{u} T where
  carrier := ULift.{u} (Fin 3)
  homVal := threePointHomVal T a₁ b₁ a₂ b₂
  refl' _ := by simp [threePointHomVal]
  trans' x y z := by
    by_cases hxz : x = z; · subst hxz; simp [threePointHomVal, le_one']
    by_cases hxy : x = y; · subst hxy; simp [threePointHomVal]
    by_cases hyz : y = z; · subst hyz; simp [threePointHomVal]
    rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
    fin_cases x <;> fin_cases y <;> fin_cases z
    all_goals
      first
      | exact False.elim (hxz rfl) | exact False.elim (hxy rfl) | exact False.elim (hyz rfl)
      | (dsimp [threePointHomVal]; first
         | exact le_rfl | exact (T.comm _ _).le
         | exact (T.le_right _ (T _ _)).trans (T.le_left _ _)
         | exact (T.le_right _ (T _ _)).trans (T.le_right _ _)
         | exact (T.le_left (T _ _) _).trans (T.le_left _ _)
         | exact (T.le_left (T _ _) _).trans (T.le_right _ _))

/-- If `P` is a stable subconstruct of `[0, 1]-Cat`, then `P(2)` is a suitable subset. -/
theorem isSuitableSubset_subconstructTwoPointSet {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)}
    (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    IsSuitableSubset T (subconstructTwoPointSet P) := by
  obtain ⟨hInit, hFin⟩ := (isStableSubconstruct_iff (realCatForget.{u} T) P).mp hP
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun a b hab ↦ ?_, fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ ?_⟩
  · let snk : ∀ p : s, twoPointRealCat.{u} T p.1.1 p.1.2 ⟶
        twoPointRealCat.{u} T (sSup s).1 (sSup s).2 := fun p ↦ ⟨_root_.id, fun ⟨x⟩ ⟨y⟩ ↦ by
      fin_cases x <;> fin_cases y <;>
        first | exact le_rfl | exact (le_sSup p.2).1 | exact (le_sSup p.2).2⟩
    refine hFin.mem_of_isFinalSink snk (isFinalSink_realCat_of_le snk fun u hrefl _ hmap ⟨x⟩ ⟨y⟩ ↦
      ?_) (fun p ↦ hs p.2)
    have hle : sSup s ≤ (u ⟨0⟩ ⟨1⟩, u ⟨1⟩ ⟨0⟩) :=
      sSup_le fun p hp ↦ ⟨hmap ⟨p, hp⟩ ⟨0⟩ ⟨1⟩, hmap ⟨p, hp⟩ ⟨1⟩ ⟨0⟩⟩
    fin_cases x <;> fin_cases y <;>
      first | exact le_one'.trans (hrefl _).symm.le | exact hle.1 | exact hle.2
  · let src : ∀ p : s, twoPointRealCat.{u} T (sInf s).1 (sInf s).2 ⟶
        twoPointRealCat.{u} T p.1.1 p.1.2 := fun p ↦ ⟨_root_.id, fun ⟨x⟩ ⟨y⟩ ↦ by
      fin_cases x <;> fin_cases y <;>
        first | exact le_rfl | exact (sInf_le p.2).1 | exact (sInf_le p.2).2⟩
    refine hInit.mem_of_isInitialSource src (isInitialSource_realCat_of_iInf_le src
      fun ⟨x⟩ ⟨y⟩ ↦ ?_) (fun p ↦ hs p.2)
    have h₁ : (⨅ p : s, p.1.1, (0 : I)) ≤ sInf s :=
      le_sInf fun p hp ↦ ⟨iInf_le (fun q : s ↦ q.1.1) ⟨p, hp⟩, nonneg'⟩
    have h₂ : ((0 : I), ⨅ p : s, p.1.2) ≤ sInf s :=
      le_sInf fun p hp ↦ ⟨nonneg', iInf_le (fun q : s ↦ q.1.2) ⟨p, hp⟩⟩
    fin_cases x <;> fin_cases y <;> first | exact le_one' | exact h₁.1 | exact h₂.2
  · let τ : TwoPoint.{u} → TwoPoint.{u} := fun z ↦ if z.down = 0 then ⟨1⟩ else ⟨0⟩
    let eIso : twoPointRealCat.{u} T a b ≅ twoPointRealCat.{u} T b a :=
      { hom := ⟨τ, fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl⟩
        inv := ⟨τ, fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl⟩
        hom_inv_id := RealCat.hom_ext fun ⟨x⟩ ↦ by fin_cases x <;> rfl
        inv_hom_id := RealCat.hom_ext fun ⟨x⟩ ↦ by fin_cases x <;> rfl }
    exact hP.isClosedUnderIsomorphisms.of_iso eIso hab
  · let D := threePointRealCat.{u} T a₁ b₁ a₂ b₂
    let f₁ : twoPointRealCat.{u} T a₁ b₁ ⟶ D := ⟨fun z ↦ if z.down = 0 then ⟨0⟩ else ⟨1⟩,
      fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl⟩
    let f₂ : twoPointRealCat.{u} T a₂ b₂ ⟶ D := ⟨fun z ↦ if z.down = 0 then ⟨1⟩ else ⟨2⟩,
      fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl⟩
    let Bᵢ : Bool → RealCat.{u} T := fun b ↦
      Bool.rec (twoPointRealCat.{u} T a₁ b₁) (twoPointRealCat.{u} T a₂ b₂) b
    let bSnk : ∀ b : Bool, Bᵢ b ⟶ D := fun b ↦ Bool.rec f₁ f₂ b
    have hFinD := isFinalSink_realCat_of_le bSnk fun s hrefl htrans hmap ⟨x⟩ ⟨y⟩ ↦ by
      have ha₁ := hmap false ⟨0⟩ ⟨1⟩; have hb₁ := hmap false ⟨1⟩ ⟨0⟩
      have ha₂ := hmap true ⟨0⟩ ⟨1⟩; have hb₂ := hmap true ⟨1⟩ ⟨0⟩
      fin_cases x <;> fin_cases y
      · exact le_one'.trans (hrefl ⟨0⟩).symm.le
      · exact ha₁
      · exact (T.comm a₁ a₂ ▸ T.mono ha₂ ha₁).trans (htrans ⟨0⟩ ⟨1⟩ ⟨2⟩)
      · exact hb₁
      · exact le_one'.trans (hrefl ⟨1⟩).symm.le
      · exact ha₂
      · exact (T.mono hb₁ hb₂).trans (htrans ⟨2⟩ ⟨1⟩ ⟨0⟩)
      · exact hb₂
      · exact le_one'.trans (hrefl ⟨2⟩).symm.le
    have hPD : P D := hFin.mem_of_isFinalSink bSnk hFinD (fun b ↦ Bool.rec h₁ h₂ b)
    let kSrc : twoPointRealCat.{u} T (T a₁ a₂) (T b₁ b₂) ⟶ D :=
      ⟨fun z ↦ if z.down = 0 then ⟨0⟩ else ⟨2⟩,
        fun ⟨x⟩ ⟨y⟩ ↦ by fin_cases x <;> fin_cases y <;> rfl⟩
    exact hInit.mem_of_isInitialSource (fun _ : PUnit.{1} ↦ kSrc)
      (isInitialSource_realCat_of_iInf_le _ fun ⟨x⟩ ⟨y⟩ ↦ by
        fin_cases x <;> fin_cases y <;> exact iInf_le _ PUnit.unit) (fun _ ↦ hPD)

/-- Full subconstruct $[0, 1]\text{-}\mathbf{Cat}_S$ determined by $S \subseteq [0, 1]^2$. -/
def realCatSubconstruct (T : TNorm) (S : Set (I × I)) : ObjectProperty (RealCat.{u} T) :=
  fun A ↦ ∀ x y : A.carrier, (A.homVal x y, A.homVal y x) ∈ S
/-- Bundled full subcategory $[0, 1]\text{-}\mathbf{Cat}_S$ associated to $S \subseteq [0, 1]^2$. -/
abbrev RealCatSub (T : TNorm) (S : Set (I × I)) : Type (u + 1) :=
  (realCatSubconstruct.{u} T S).FullSubcategory
@[simp, grind =] lemma realCatSubconstruct_iff {T : TNorm} {S : Set (I × I)} {A : RealCat.{u} T} :
    realCatSubconstruct.{u} T S A ↔ ∀ x y : A.carrier, (A.homVal x y, A.homVal y x) ∈ S :=
  Iff.rfl

@[simp] lemma subconstructTwoPointSet_realCatSubconstruct {T : TNorm} {S : Set (I × I)}
    (hS : IsSuitableSubset T S) :
    subconstructTwoPointSet (realCatSubconstruct.{u} T S) = S := by
  ext ⟨a, b⟩; simp only [mem_subconstructTwoPointSet_iff, realCatSubconstruct_iff]
  refine ⟨fun h ↦ h ⟨0⟩ ⟨1⟩, fun hab ⟨x⟩ ⟨y⟩ ↦ ?_⟩
  fin_cases x <;> fin_cases y <;> first | exact hS.top_mem | exact hab | exact hS.swap_mem hab

/-- Largest pair in $S$ dominated by $(r(x, y), r(y, x))$. -/
noncomputable def coreflectPair (S : Set (I × I)) {T : TNorm} (A : RealCat.{u} T)
    (x y : A.carrier) : I × I :=
  sSup { p : I × I | p ∈ S ∧ p ≤ (A.homVal x y, A.homVal y x) }

private lemma coreflectPair_swap_le {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCat.{u} T) (x y : A.carrier) :
    coreflectPair S A y x ≤ ((coreflectPair S A x y).2, (coreflectPair S A x y).1) :=
  sSup_le fun ⟨p, q⟩ ⟨hpqS, hpqle⟩ ↦ by
    have hqp : (q, p) ≤ coreflectPair S A x y := le_sSup ⟨hS.swap_mem hpqS, hpqle.2, hpqle.1⟩
    exact ⟨hqp.2, hqp.1⟩

private lemma coreflectPair_swap {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCat.{u} T) (x y : A.carrier) :
    (coreflectPair S A y x).1 = (coreflectPair S A x y).2 :=
  le_antisymm (coreflectPair_swap_le hS A x y).1 (coreflectPair_swap_le hS A y x).2

/-- Explicit coreflection $(X, C(r))$ of $(X, r)$ in $[0, 1]\text{-}\mathbf{Cat}_S$. -/
noncomputable def realCatSubCoreflectObj {T : TNorm} {S : Set (I × I)}
    (hS : IsSuitableSubset T S) (A : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier
  homVal x y := (coreflectPair S A x y).1
  refl' x := by
    have hmem : ((1 : I), (1 : I)) ≤ coreflectPair S A x x := le_sSup ⟨hS.top_mem, by simp⟩
    exact le_antisymm le_one' hmem.1
  trans' x y z := by
    have hmem (u v : A.carrier) : ((coreflectPair S A u v).1, (coreflectPair S A v u).1) ∈ S := by
      rw [coreflectPair_swap hS A u v]; exact hS.sSup_mem fun _ h ↦ h.1
    have hdom (u v : A.carrier) : (coreflectPair S A u v).1 ≤ A.homVal u v :=
      (sSup_le fun _ h ↦ h.2 : coreflectPair S A u v ≤ _).1
    have h2 : T (coreflectPair S A z y).1 (coreflectPair S A y x).1 ≤ A.homVal z x := by
      rw [T.comm]; exact (T.mono (hdom y x) (hdom z y)).trans (A.trans z y x)
    have hprod : (T (coreflectPair S A y z).1 (coreflectPair S A x y).1,
        T (coreflectPair S A z y).1 (coreflectPair S A y x).1) ≤ coreflectPair S A x z :=
      le_sSup ⟨hS.tnorm_mem (hmem y z) (hmem x y),
        (T.mono (hdom y z) (hdom x y)).trans (A.trans x y z), h2⟩
    exact hprod.1

lemma realCatSubCoreflectObj_homVal {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCat.{u} T) (x y : A.carrier) :
    (realCatSubCoreflectObj hS A).homVal x y =
      sSup { p : I | ∃ q : I, (p, q) ∈ S ∧ (p, q) ≤ (A.homVal x y, A.homVal y x) } := by
  change (coreflectPair S A x y).1 = _; apply le_antisymm
  · have hle : coreflectPair S A x y ≤
        (sSup { p : I | ∃ q : I, (p, q) ∈ S ∧ (p, q) ≤ (A.homVal x y, A.homVal y x) }, 1) :=
      sSup_le fun ⟨p, q⟩ ⟨hpqS, hpqle⟩ ↦ ⟨le_sSup ⟨q, hpqS, hpqle⟩, le_one'⟩
    exact hle.1
  · refine sSup_le ?_; rintro p ⟨q, hpqS, hpqle⟩
    have hle : (p, q) ≤ coreflectPair S A x y := le_sSup ⟨hpqS, hpqle⟩; exact hle.1

lemma realCatSubCoreflectObj_mem {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCat.{u} T) : realCatSubconstruct.{u} T S (realCatSubCoreflectObj hS A) := by
  intro x y; change ((coreflectPair S A x y).1, (coreflectPair S A y x).1) ∈ S
  rw [coreflectPair_swap hS A x y]; exact hS.sSup_mem fun _ h ↦ h.1

/-- Admissibility of a `[0, 1]-Cat_S` structure `s` dominating `A.homVal`. -/
def IsReflectCandidate {T : TNorm} (S : Set (I × I)) (A : RealCat.{u} T)
    (s : A.carrier → A.carrier → I) : Prop :=
  (∀ z, s z z = 1) ∧ (∀ u v w, T (s v w) (s u v) ≤ s u w) ∧
    (∀ u v, (s u v, s v u) ∈ S) ∧ (∀ u v, A.homVal u v ≤ s u v)

/-- Explicit reflection $(X, R(r))$ of $(X, r)$ in $[0, 1]\text{-}\mathbf{Cat}_S$. -/
noncomputable def realCatSubReflectObj {T : TNorm} {S : Set (I × I)}
    (_hS : IsSuitableSubset T S) (A : RealCat.{u} T) : RealCat.{u} T where
  carrier := A.carrier
  homVal x y := sInf { v : I | ∃ s, IsReflectCandidate S A s ∧ v = s x y }
  refl' x := by refine le_antisymm le_one' (le_sInf ?_); rintro _ ⟨s, hs, rfl⟩; rw [hs.1 x]
  trans' x y z := by
    refine le_sInf ?_; rintro _ ⟨s, hs, rfl⟩
    have hyz : sInf { v : I | ∃ s', IsReflectCandidate S A s' ∧ v = s' y z } ≤ s y z :=
      sInf_le ⟨s, hs, rfl⟩
    have hxy : sInf { v : I | ∃ s', IsReflectCandidate S A s' ∧ v = s' x y } ≤ s x y :=
      sInf_le ⟨s, hs, rfl⟩
    exact (T.mono hyz hxy).trans (hs.2.1 x y z)

lemma realCatSubReflectObj_mem {T : TNorm} {S : Set (I × I)} (hS : IsSuitableSubset T S)
    (A : RealCat.{u} T) : realCatSubconstruct.{u} T S (realCatSubReflectObj hS A) := by
  intro x y
  let E := { s : A.carrier → A.carrier → I // IsReflectCandidate S A s }
  have hcoord (a b : A.carrier) : (realCatSubReflectObj hS A).homVal a b = ⨅ e : E, e.1 a b :=
    le_antisymm (le_iInf fun e ↦ sInf_le ⟨e.1, e.2, rfl⟩)
      (le_sInf fun _ ⟨s, hs, hv⟩ ↦ hv ▸ iInf_le (fun e : E ↦ e.1 a b) ⟨s, hs⟩)
  let x' : A.carrier := x; let y' : A.carrier := y
  have heq : ((realCatSubReflectObj hS A).homVal x y, (realCatSubReflectObj hS A).homVal y x) =
      ⨅ e : E, (e.1 x' y', e.1 y' x') :=
    Prod.ext ((hcoord x' y').trans (Prod.fst_iInf (fun e : E ↦ (e.1 x' y', e.1 y' x'))).symm)
      ((hcoord y' x').trans (Prod.snd_iInf (fun e : E ↦ (e.1 x' y', e.1 y' x'))).symm)
  rw [heq]; exact hS.iInf_mem fun e ↦ e.2.2.2.1 x y

/-- Every suitable subset $S \subseteq [0, 1]^2$ defines a stable subconstruct
$[0, 1]\text{-}\mathbf{Cat}_S$. -/
theorem isStableSubconstruct_realCatSubconstruct {T : TNorm} {S : Set (I × I)}
    (hS : IsSuitableSubset T S) :
    IsStableSubconstruct (realCatForget.{u} T) (realCatSubconstruct.{u} T S) := by
  constructor
  · intro A
    refine ⟨realCatSubReflectObj hS A, realCatSubReflectObj_mem hS A,
      ⟨_root_.id, fun x y ↦ le_sInf fun _ ⟨s, hs, hv⟩ ↦ hv ▸ hs.2.2.2 x y⟩, rfl,
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, fun Z hZ f ↦
        ⟨⟨fun x : A.carrier ↦ f x, fun x y ↦ sInf_le ⟨fun u v ↦ Z.homVal (f u) (f v),
          ⟨fun z ↦ Z.refl (f z), fun u v w ↦ Z.trans (f u) (f v) (f w),
            fun u v ↦ hZ (f u) (f v), fun u v ↦ RealCat.hom_map_le f u v⟩, rfl⟩⟩,
          by rfl, fun _ hf'' ↦ RealCat.hom_ext fun x ↦ congrArg (fun k : A ⟶ Z ↦ k x) hf''⟩⟩
  · intro A
    refine ⟨realCatSubCoreflectObj hS A, realCatSubCoreflectObj_mem hS A,
      ⟨_root_.id, fun x y ↦ (sSup_le fun _ h ↦ h.2 : coreflectPair S A x y ≤ _).1⟩, rfl,
      ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, fun Z hZ f ↦
        ⟨⟨fun z : Z.carrier ↦ f z, fun x y ↦ by
          have hle : (Z.homVal x y, Z.homVal y x) ≤ coreflectPair S A (f x) (f y) :=
            le_sSup ⟨hZ x y, RealCat.hom_map_le f x y, RealCat.hom_map_le f y x⟩
          exact hle.1⟩,
          by rfl, fun _ hf'' ↦ RealCat.hom_ext fun x ↦ congrArg (fun k : Z ⟶ A ↦ k x) hf''⟩⟩

theorem eq_realCatSubconstruct_subconstructTwoPointSet {T : TNorm}
    {P : ObjectProperty (RealCat.{u} T)}
    (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    P = realCatSubconstruct.{u} T (subconstructTwoPointSet P) := by
  obtain ⟨hInit, hFin⟩ := (isStableSubconstruct_iff (realCatForget.{u} T) P).mp hP
  ext A
  let fxy (x y : A.carrier) : twoPointRealCat.{u} T (A.homVal x y) (A.homVal y x) ⟶ A :=
    ⟨fun z ↦ if z.down = 0 then x else y, fun ⟨u⟩ ⟨v⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact le_rfl | (change (1 : I) ≤ A.homVal _ _; rw [A.refl])⟩
  refine ⟨fun hPA x y ↦ hInit.mem_of_isInitialSource (fun _ : PUnit.{1} ↦ fxy x y)
    (isInitialSource_realCat_of_iInf_le _ fun ⟨u⟩ ⟨v⟩ ↦ by
      fin_cases u <;> fin_cases v <;>
        first | exact le_one' | exact iInf_le _ PUnit.unit) (fun _ ↦ hPA),
    fun hSub ↦ hFin.mem_of_isFinalSink (fun p : A.carrier × A.carrier ↦ fxy p.1 p.2)
      (isFinalSink_realCat_of_le _ fun s _ _ hmap x y ↦ hmap (x, y) ⟨0⟩ ⟨1⟩)
      (fun p ↦ hSub p.1 p.2)⟩

/-- Classification of stable subconstructs of $[0, 1]\text{-}\mathbf{Cat}$ by suitable subsets. -/
theorem isStableSubconstruct_realCat_iff {T : TNorm} (P : ObjectProperty (RealCat.{u} T)) :
    IsStableSubconstruct (realCatForget.{u} T) P ↔
      ∃ S : Set (I × I), IsSuitableSubset T S ∧ P = realCatSubconstruct.{u} T S :=
  ⟨fun hP ↦ ⟨subconstructTwoPointSet P, isSuitableSubset_subconstructTwoPointSet hP,
    eq_realCatSubconstruct_subconstructTwoPointSet hP⟩,
    fun ⟨_, hS, hPS⟩ ↦ hPS ▸ isStableSubconstruct_realCatSubconstruct hS⟩

/-- Order isomorphism between stable subconstructs of $[0, 1]\text{-}\mathbf{Cat}$ and suitable
subsets $S \subseteq [0, 1]^2$. -/
noncomputable def stableSubconstructOrderIso (T : TNorm) :
    { P : ObjectProperty (RealCat.{u} T) // IsStableSubconstruct (realCatForget.{u} T) P } ≃o
      { S : Set (I × I) // IsSuitableSubset T S } where
  toFun P := ⟨subconstructTwoPointSet P.1, isSuitableSubset_subconstructTwoPointSet P.2⟩
  invFun S := ⟨realCatSubconstruct.{u} T S.1, isStableSubconstruct_realCatSubconstruct S.2⟩
  left_inv P := by exact Subtype.ext (eq_realCatSubconstruct_subconstructTwoPointSet P.2).symm
  right_inv S := by exact Subtype.ext (subconstructTwoPointSet_realCatSubconstruct S.2)
  map_rel_iff' {P Q} := by
    refine ⟨fun hle A hPA ↦ ?_, fun hle _ hp ↦ hle _ hp⟩
    rw [eq_realCatSubconstruct_subconstructTwoPointSet P.2] at hPA
    rw [eq_realCatSubconstruct_subconstructTwoPointSet Q.2]; exact fun x y ↦ hle (hPA x y)

/-- Reflectivity of $[0, 1]\text{-}\mathbf{Cat}_{S_1} \hookrightarrow
[0, 1]\text{-}\mathbf{Cat}_{S_2}$ when $S_1 \subseteq S_2$ are suitable subsets. -/
@[instance_reducible]
noncomputable def reflectiveRealCatSubOfSubset {T : TNorm} {S₁ S₂ : Set (I × I)}
    (hS₁ : IsSuitableSubset T S₁) {hsub : realCatSubconstruct.{u} T S₁ ≤
      realCatSubconstruct.{u} T S₂} : Reflective (ObjectProperty.ιOfLE hsub) :=
  IsConcretelyReflective.reflectiveOfLE (isStableSubconstruct_realCatSubconstruct.{u} hS₁).1 hsub

/-- Coreflectivity of $[0, 1]\text{-}\mathbf{Cat}_{S_1} \hookrightarrow
[0, 1]\text{-}\mathbf{Cat}_{S_2}$ when $S_1 \subseteq S_2$ are suitable subsets. -/
@[instance_reducible]
noncomputable def coreflectiveRealCatSubOfSubset {T : TNorm} {S₁ S₂ : Set (I × I)}
    (hS₁ : IsSuitableSubset T S₁) {hsub : realCatSubconstruct.{u} T S₁ ≤
      realCatSubconstruct.{u} T S₂} : Coreflective (ObjectProperty.ιOfLE hsub) :=
  IsConcretelyCoreflective.coreflectiveOfLE
    (isStableSubconstruct_realCatSubconstruct.{u} hS₁).2 hsub

/-- Bundled complete subquantale $(K, T, 1)$ of $([0, 1], T, 1)$. -/
structure CompleteSubquantale (T : TNorm) extends CompleteSublattice I where
  /-- Closure of the carrier under the t-norm $T$. -/
  tnorm_mem' : ∀ ⦃x y : I⦄, x ∈ carrier → y ∈ carrier → T x y ∈ carrier

namespace CompleteSubquantale
variable {T : TNorm}

instance instSetLike : SetLike (CompleteSubquantale T) I where
  coe K := K.carrier
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr; exact SetLike.coe_injective h

noncomputable instance instCompleteLattice (K : CompleteSubquantale T) : CompleteLattice K :=
  inferInstanceAs (CompleteLattice K.toCompleteSublattice)

noncomputable instance instCommMonoid (K : CompleteSubquantale T) : CommMonoid K where
  mul a b := ⟨T a.1 b.1, K.tnorm_mem' a.2 b.2⟩
  one := ⟨1, K.toCompleteSublattice.top_mem⟩
  mul_assoc a b c := Subtype.ext (T.assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (T.one_left a.1)
  mul_one a := Subtype.ext (T.one_right a.1)
  mul_comm a b := Subtype.ext (T.comm a.1 b.1)

lemma isCompleteSubquantale (K : CompleteSubquantale T) : IsCompleteSubquantale T (K : Set I) :=
  ⟨fun _ hs ↦ K.sSupClosed' hs, fun _ hs ↦ K.sInfClosed' hs, fun _ _ hx hy ↦ K.tnorm_mem' hx hy⟩

private lemma mul_sSup_distrib_aux (hT : IsContinuousTNorm T) (K : CompleteSubquantale T)
    (a : K) (s : Set K) : a * sSup s = ⨆ b ∈ s, a * b := by
  apply Subtype.ext
  have hL : ((a * sSup s : K) : I) = T a.1 (sSup ((↑) '' s)) := rfl
  have hR : ((⨆ b ∈ s, a * b : K) : I) = ⨆ b ∈ s, T a.1 b.1 := by
    change ((⨆ b, ⨆ (_ : b ∈ s), a * b : K.toCompleteSublattice) : I) = _
    rw [CompleteSublattice.coe_iSup]; refine iSup_congr fun b ↦ ?_
    rw [CompleteSublattice.coe_iSup]; rfl
  rw [hL, hR, hT.mul_sSup, iSup_image]

/-- When $T$ is continuous, every `CompleteSubquantale T` carries a Mathlib `IsQuantale` structure.
-/
theorem isQuantale (hT : IsContinuousTNorm T) (K : CompleteSubquantale T) : IsQuantale K where
  mul_sSup_distrib := mul_sSup_distrib_aux hT K
  sSup_mul_distrib s a := by rw [mul_comm, mul_sSup_distrib_aux hT K]; simp_rw [mul_comm a]

end CompleteSubquantale

/-- Full subconstruct $K\text{-}\mathbf{Cat}$ of $[0, 1]$-categories valued in $K$. -/
def KCat (T : TNorm) (K : Set I) : ObjectProperty (RealCat.{u} T) :=
  fun A ↦ ∀ x y : A.carrier, A.homVal x y ∈ K
@[simp, grind =] lemma kCat_iff {T : TNorm} {K : Set I} {A : RealCat.{u} T} :
    KCat.{u} T K A ↔ ∀ x y : A.carrier, A.homVal x y ∈ K := Iff.rfl

lemma isSuitableSubset_prod {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K) :
    IsSuitableSubset T (K ×ˢ K) := by
  refine ⟨fun s hs ↦ ⟨?_, ?_⟩, fun s hs ↦ ⟨?_, ?_⟩,
    fun _ _ h ↦ ⟨h.2, h.1⟩, fun _ _ _ _ h₁ h₂ ↦ ⟨hK.2.2 h₁.1 h₂.1, hK.2.2 h₁.2 h₂.2⟩⟩
  · rw [Prod.fst_sSup]; exact hK.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).1)
  · rw [Prod.snd_sSup]; exact hK.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).2)
  · rw [Prod.fst_sInf]; exact hK.2.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).1)
  · rw [Prod.snd_sInf]; exact hK.2.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).2)

@[simp] lemma realCatSubconstruct_prod (T : TNorm) (K : Set I) :
    realCatSubconstruct.{u} T (K ×ˢ K) = KCat.{u} T K := by
  ext A; exact ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, h y x⟩⟩

lemma isCompleteSubquantale_zero_one (T : TNorm) : IsCompleteSubquantale T ({0, 1} : Set I) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun x y hx hy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp⟩
  · by_cases h1 : (1 : I) ∈ s; · exact Or.inr (le_antisymm le_one' (le_sSup h1))
    refine Or.inl (le_antisymm (sSup_le fun x hx ↦ ?_) nonneg')
    rcases hs hx with rfl | rfl; · exact le_rfl
    · exact False.elim (h1 hx)
  · by_cases h0 : (0 : I) ∈ s; · exact Or.inl (le_antisymm (sInf_le h0) nonneg')
    refine Or.inr (le_antisymm le_one' (le_sInf fun x hx ↦ ?_))
    rcases hs hx with rfl | rfl; · exact False.elim (h0 hx)
    · exact le_rfl

@[simp] lemma kCat_zero_one_eq_preordSubconstruct (T : TNorm) :
    KCat.{u} T ({0, 1} : Set I) = preordSubconstruct.{u} T := by
  ext A; simp [kCat_iff, preordSubconstruct_iff]

/-- `preordSubconstruct T` ($\mathbf{POrd}$) is a stable subconstruct of `RealCat T`. -/
theorem isStableSubconstruct_preordSubconstruct (T : TNorm) :
    IsStableSubconstruct (realCatForget.{u} T) (preordSubconstruct.{u} T) := by
  rw [← kCat_zero_one_eq_preordSubconstruct, ← realCatSubconstruct_prod]
  exact isStableSubconstruct_realCatSubconstruct
    (isSuitableSubset_prod (isCompleteSubquantale_zero_one T))

/-- Equivalence $[0, 1]\text{-}\mathbf{Cat}_{\mathbb{2}^2} = \mathbb{2}\text{-}\mathbf{Cat} \simeq
\mathbf{POrd}$. -/
noncomputable def realCatSubTwoPointEquivPreord (T : TNorm) :
    RealCatSub.{u} T (({0, 1} : Set I) ×ˢ ({0, 1} : Set I)) ≌ Preord.{u} := by
  let S₀ : Set (I × I) := ({0, 1} : Set I) ×ˢ ({0, 1} : Set I)
  let F : RealCatSub.{u} T S₀ ⥤ Preord.{u} :=
    (realCatSubconstruct.{u} T S₀).ι ⋙ realCatCoreflectPreord.{u} T
  let G : Preord.{u} ⥤ RealCatSub.{u} T S₀ :=
    ObjectProperty.lift _ (preordToRealCat.{u} T) fun P x y ↦
      ⟨preorderHomVal_zero_or_one P x y, preorderHomVal_zero_or_one P y x⟩
  have hFG (A : RealCatSub.{u} T S₀) : (G.obj (F.obj A)).obj = A.obj :=
    eq_preordToRealCat_coreflect_of_preordSubconstruct (fun x y ↦ (A.property x y).1)
  exact
    { functor := F, inverse := G
      unitIso := NatIso.ofComponents
        (fun A ↦ (realCatSubconstruct.{u} T S₀).isoMk (eqToIso (hFG A).symm)) fun {A B} f ↦ by
          apply (realCatSubconstruct.{u} T S₀).hom_ext; apply (realCatForget.{u} T).map_injective
          refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
          change ((realCatForget.{u} T).map (f.hom ≫ eqToHom (hFG B).symm)) x =
            ((realCatForget.{u} T).map (eqToHom (hFG A).symm ≫ ((F ⋙ G).map f).hom)) x
          simp only [Functor.map_comp, eqToHom_map]; rfl
      counitIso := NatIso.ofComponents
        (fun P ↦ Preord.Iso.mk
          { toFun := fun x : (G ⋙ F).obj P ↦ (x : P), invFun := fun x : P ↦ (x : (G ⋙ F).obj P)
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {x y} ↦ by
              let x' : P := x; let y' : P := y
              change x' ≤ y' ↔ preorderHomVal P x' y' = 1; exact preorderHomVal_eq_one_iff.symm })
        (fun _ ↦ by ext x; rfl)
      functor_unitIso_comp := fun A ↦ by
        ext x; change ((realCatForget.{u} T).map (eqToHom (hFG A).symm)) x = x
        simp only [eqToHom_map]; rfl }

/-- Diagonal subset $K_\Delta = \{(p, p) \mid p \in K\} \subseteq [0, 1]^2$. -/
def diagSet (K : Set I) : Set (I × I) := { p : I × I | p.1 = p.2 ∧ p.1 ∈ K }
@[simp, grind =] lemma mem_diagSet_iff {K : Set I} {p : I × I} :
    p ∈ diagSet K ↔ p.1 = p.2 ∧ p.1 ∈ K := Iff.rfl

lemma isSuitableSubset_diagSet {T : TNorm} {K : Set I} (hK : IsCompleteSubquantale T K) :
    IsSuitableSubset T (diagSet K) := by
  have himg (s : Set (I × I)) (hs : s ⊆ diagSet K) : Prod.fst '' s = Prod.snd '' s := by
    ext x; constructor <;> rintro ⟨p, hp, rfl⟩
    · exact ⟨p, hp, (hs hp).1.symm⟩
    · exact ⟨p, hp, (hs hp).1⟩
  refine ⟨fun s hs ↦ ⟨by rw [Prod.fst_sSup, Prod.snd_sSup, himg s hs], ?_⟩,
    fun s hs ↦ ⟨by rw [Prod.fst_sInf, Prod.snd_sInf, himg s hs], ?_⟩,
    fun a b ⟨heq, hm⟩ ↦ by dsimp at heq hm ⊢; exact ⟨heq.symm, heq ▸ hm⟩,
    fun a₁ b₁ a₂ b₂ ⟨h₁, hm₁⟩ ⟨h₂, hm₂⟩ ↦ ⟨by dsimp at h₁ h₂ ⊢; rw [h₁, h₂], hK.2.2 hm₁ hm₂⟩⟩
  · rw [Prod.fst_sSup]; exact hK.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).2)
  · rw [Prod.fst_sInf]; exact hK.2.1 (by rintro _ ⟨p, hp, rfl⟩; exact (hs hp).2)

lemma realCatSubconstruct_diagSet_iff {T : TNorm} {K : Set I} (A : RealCat.{u} T) :
    realCatSubconstruct.{u} T (diagSet K) A ↔ KCat.{u} T K A ∧ A.IsSymmetric :=
  ⟨fun h ↦ ⟨fun x y ↦ (h x y).2, fun x y ↦ (h x y).1⟩,
    fun ⟨hK, hSym⟩ x y ↦ ⟨hSym x y, hK x y⟩⟩

/-- For a continuous t-norm $T$, `tnormSqrtPairSet T` is a suitable subset of $[0, 1]^2$. -/
theorem isSuitableSubset_tnormSqrtPairSet {T : TNorm} (hT : IsContinuousTNorm T) :
    IsSuitableSubset T (tnormSqrtPairSet T) :=
  ⟨fun _ hs ↦ sSup_mem_tnormSqrtPairSet hT hs, fun _ hs ↦ sInf_mem_tnormSqrtPairSet hT hs,
    fun _ _ hp ↦ swap_mem_tnormSqrtPairSet hT hp,
    fun _ _ _ _ h₁ h₂ ↦ mul_mem_tnormSqrtPairSet hT h₁ h₂⟩

/-- A stable subconstruct `P` of `[0, 1]-Cat` contains `Preord` iff `P = KCat T K` for some
complete subquantale `K` of `([0, 1], T, 1)`. -/
theorem stableSubconstruct_contains_preord_iff {T : TNorm} {P : ObjectProperty (RealCat.{u} T)}
    (hP : IsStableSubconstruct (realCatForget.{u} T) P) :
    preordSubconstruct.{u} T ≤ P ↔
      ∃ K : Set I, IsCompleteSubquantale T K ∧ P = KCat.{u} T K := by
  constructor
  · intro hOrd
    let S := subconstructTwoPointSet P
    have hS : IsSuitableSubset T S := isSuitableSubset_subconstructTwoPointSet hP
    have hPS : P = realCatSubconstruct.{u} T S := eq_realCatSubconstruct_subconstructTwoPointSet hP
    have h10 : ((1 : I), (0 : I)) ∈ S := hOrd _ fun ⟨x⟩ ⟨y⟩ ↦ by
      fin_cases x <;> fin_cases y <;> first | exact Or.inr rfl | exact Or.inl rfl
    have h01 : ((0 : I), (1 : I)) ∈ S := hS.swap_mem h10
    let K : Set I := { a : I | ∃ b : I, (a, b) ∈ S }
    have hK : IsCompleteSubquantale T K := by
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
      · let u : Set (I × I) := { p ∈ S | p.1 ∈ t }
        have hfst : (sSup u).1 = sSup t := by
          rw [Prod.fst_sSup]; refine le_antisymm (sSup_le fun _ ⟨p, hp, hpt⟩ ↦ hpt ▸ le_sSup hp.2)
            (sSup_le fun a hat ↦ ?_)
          obtain ⟨b, hab⟩ := ht hat; exact le_sSup ⟨(a, b), ⟨hab, hat⟩, rfl⟩
        exact ⟨(sSup u).2, hfst ▸ hS.sSup_mem fun _ h ↦ h.1⟩
      · let u : Set (I × I) := { p ∈ S | p.1 ∈ t }
        have hfst : (sInf u).1 = sInf t := by
          rw [Prod.fst_sInf]; refine le_antisymm (le_sInf fun a hat ↦ ?_)
            (le_sInf fun _ ⟨p, hp, hpt⟩ ↦ hpt ▸ sInf_le hp.2)
          obtain ⟨b, hab⟩ := ht hat; exact sInf_le ⟨(a, b), ⟨hab, hat⟩, rfl⟩
        exact ⟨(sInf u).2, hfst ▸ hS.sInf_mem fun _ h ↦ h.1⟩
      · rintro a₁ a₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩; exact ⟨T b₁ b₂, hS.tnorm_mem h₁ h₂⟩
    have hSK : S = K ×ˢ K := by
      ext ⟨a, b⟩
      refine ⟨fun hab ↦ ⟨⟨b, hab⟩, ⟨a, hS.swap_mem hab⟩⟩, fun ⟨⟨m, ham⟩, ⟨n, hbn⟩⟩ ↦ ?_⟩
      have heq : ((a, m) ⊓ (1, 0)) ⊔ ((n, b) ⊓ (0, 1)) = (a, b) := Prod.ext
        (by change (a ⊓ 1) ⊔ (n ⊓ 0) = a
            rw [inf_eq_left.mpr le_one', inf_eq_right.mpr nonneg', sup_eq_left.mpr nonneg'])
        (by change (m ⊓ 0) ⊔ (b ⊓ 1) = b
            rw [inf_eq_right.mpr nonneg', inf_eq_left.mpr le_one', sup_eq_right.mpr nonneg'])
      exact heq ▸ hS.sup_mem (hS.inf_mem ham h10) (hS.inf_mem (hS.swap_mem hbn) h01)
    exact ⟨K, hK, by rw [hPS, hSK, realCatSubconstruct_prod]⟩
  · rintro ⟨K, hK, rfl⟩ A hA x y; rcases hA x y with h0 | h1
    · rw [h0]; exact hK.toCompleteSublattice.bot_mem
    · rw [h1]; exact hK.toCompleteSublattice.top_mem

/-- Combined characterization: `P` is a stable subconstruct of `[0, 1]-Cat` containing `Preord` iff
`P = KCat T K` for some complete subquantale `K` of `([0, 1], T, 1)`. -/
theorem isStableSubconstruct_and_preord_le_iff {T : TNorm} (P : ObjectProperty (RealCat.{u} T)) :
    (IsStableSubconstruct (realCatForget.{u} T) P ∧ preordSubconstruct.{u} T ≤ P) ↔
      ∃ K : Set I, IsCompleteSubquantale T K ∧ P = KCat.{u} T K :=
  ⟨fun ⟨hP, hOrd⟩ ↦ (stableSubconstruct_contains_preord_iff hP).mp hOrd, fun ⟨K, hK, hPK⟩ ↦ by
    subst hPK
    have hP : IsStableSubconstruct (realCatForget.{u} T) (KCat.{u} T K) :=
      realCatSubconstruct_prod T K ▸
        isStableSubconstruct_realCatSubconstruct (isSuitableSubset_prod hK)
    exact ⟨hP, (stableSubconstruct_contains_preord_iff hP).mpr ⟨K, hK, rfl⟩⟩⟩

end SuitableSubsetsAndClassification

end Papers.arxiv_2401_01071
