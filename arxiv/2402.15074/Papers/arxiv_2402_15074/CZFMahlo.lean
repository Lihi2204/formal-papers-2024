module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuta Takahashi, "Interpretation of
   Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe", arXiv:2402.15074 (v5),
   https://arxiv.org/abs/2402.15074v5, DOI: https://doi.org/10.46298/lmcs-21(4:16)2025. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.CumulativeHierarchy.GrothendieckUniverse
public import PaperLib.SetTheory.InnerModel.Basic
public import PaperLib.SetTheory.InnerModel.HereditarilyCard
public import PaperLib.SetTheory.Combinatorics.SquarePrinciple.Mahlo

/-!
# Constructive Set Theory with Inaccessible Sets of Transfinite Orders and Mahlo Sets

Formalization of Section 3.1 (`\label{sec:czf}`, lines 519–747) of Yuta Takahashi,
*Interpretation of Inaccessible Sets in Martin-Löf Type Theory with One Mahlo Universe*
(`arXiv:2402.15074v5`), together with cumulative-hierarchy witnesses on `ZFSet.{u}`:
1. First-order $\mathrm{CZF}^-$ and $\mathrm{CZF}$ satisfaction on
   $\langle a, \in \upharpoonright (a \times a) \rangle$, Set Induction, and pairing closure.
2. Regular sets, set-inaccessible sets, transfinite $a$-set-inaccessible sets, downward closure
   along transitive closures, and recursive characterization via unboundedness.
3. Multi-valued functions, Mahlo sets, reflection/refinement lemmas, and Rathjen's theorem
   interpreting $\mathrm{CZF}_\pi$ in $\mathrm{CZF}_M$.
4. Cumulative-hierarchy witnesses on `ZFSet.hereditarilyLT μ` and `ZFSet.vonNeumann κ.ord` for
   strongly inaccessible and Mahlo cardinals `κ`.

## Main declarations
* `Papers.arxiv_2402_15074.IsCZFMinusModel`, `Papers.arxiv_2402_15074.IsCZFModel`
* `Papers.arxiv_2402_15074.IsRegularZFSet`, `Papers.arxiv_2402_15074.IsSetInaccessibleZFSet`
* `Papers.arxiv_2402_15074.IsSetInaccessibleOfOrder`,
  `Papers.arxiv_2402_15074.isSetInaccessibleOfOrder_of_mem_transitiveClosure`,
  `Papers.arxiv_2402_15074.isSetInaccessibleOfOrder_iff`
* `Papers.arxiv_2402_15074.IsMahloZFSet`,
  `Papers.arxiv_2402_15074.isUnboundedIn_isSetInaccessibleOfOrder_of_isMahloZFSet`,
  `Papers.arxiv_2402_15074.isCZFModel_and_satisfiesPiNumbers_of_isMahloZFSet`
* `Papers.arxiv_2402_15074.isSetInaccessibleZFSet_vonNeumann_of_isInaccessible`,
  `Papers.arxiv_2402_15074.isMahloZFSet_vonNeumann_of_isMahlo`

## Source correspondence
* `mahlo_czf_final.tex`, Section 3.1 (`\label{sec:czf}`,
  lines 519–747):
  - Lines 520–563, 588, 675, 700: `SatisfiesCZFPairing`–`SatisfiesCZFStrongCollection`,
    `IsCZFMinusModel`, `IsCZFModel`, `satisfiesCZFSetInduction_of_zfSet`.
  - Lines 567–608: `IsRegularZFSet`, `IsSetInaccessibleZFSet`,
    `IsUnboundedIn`, `mem_transitiveClosure_trans`, `IsSetInaccessibleOfOrder`,
    `isSetInaccessibleOfOrder_iff_exists_setFamily`.
  - Lines 610–662:
    `isSetInaccessibleOfOrder_of_mem_transitiveClosure`, `isSetInaccessibleOfOrder_iff`.
  - Lines 664–746: `SatisfiesPiNumbers`,
    `multiValuedFuns`, `IsMahloZFSet`, `exists_regular_czfMinusModel_mem_of_isMahloZFSet`,
    `exists_multiValuedFun_of_forall_exists`,
    `isUnboundedIn_isSetInaccessibleOfOrder_of_isMahloZFSet`,
    `isCZFModel_and_satisfiesPiNumbers_of_isMahloZFSet`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2402_15074

open Cardinal FirstOrder FirstOrder.Language Order Ordinal PaperLib

universe u

/-! ### 1. First-Order $\mathrm{CZF}^-$ and $\mathrm{CZF}$ Satisfaction on `ZFSet` -/

/-- Satisfaction of the $\mathrm{CZF}$ Pairing axiom on `↥a`. -/
def SatisfiesCZFPairing (a : ZFSet.{u}) : Prop :=
  ∀ u v : ↥a, ∃ c : ↥a, ∀ x : ↥a, x.1 ∈ c.1 ↔ x = u ∨ x = v
/-- Satisfaction of the $\mathrm{CZF}$ Union axiom on `↥a`. -/
def SatisfiesCZFUnion (a : ZFSet.{u}) : Prop :=
  ∀ d : ↥a, ∃ b : ↥a, ∀ x : ↥a, x.1 ∈ b.1 ↔ ∃ y : ↥a, y.1 ∈ d.1 ∧ x.1 ∈ y.1
/-- Satisfaction of the $\mathrm{CZF}$ Infinity axiom on `↥a`. -/
def SatisfiesCZFInfinity (a : ZFSet.{u}) : Prop :=
  ∃ w : ↥a, (∃ x : ↥a, x.1 ∈ w.1) ∧ ∀ x : ↥a, x.1 ∈ w.1 → ∃ y : ↥a, y.1 ∈ w.1 ∧ x.1 ∈ y.1
/-- Satisfaction of the $\mathrm{CZF}$ Extensionality axiom on `↥a`. -/
def SatisfiesCZFExtensionality (a : ZFSet.{u}) : Prop :=
  ∀ u v : ↥a, (∀ x : ↥a, x.1 ∈ u.1 ↔ x.1 ∈ v.1) → u = v
/-- Satisfaction of the $\mathrm{CZF}$ Set Induction schema on `↥a`. -/
def SatisfiesCZFSetInduction (a : ZFSet.{u}) : Prop :=
  ∀ φ : Language.set.BoundedFormula ↥a 1,
    (∀ x : ↥a, (∀ y : ↥a, y.1 ∈ x.1 → φ.Realize id ![y]) → φ.Realize id ![x]) →
      ∀ x : ↥a, φ.Realize id ![x]
/-- Satisfaction of the $\mathrm{CZF}$ Restricted ($\Delta_0$) Separation schema on `↥a`. -/
def SatisfiesCZFRestrictedSep (a : ZFSet.{u}) : Prop :=
  ∀ φ : Language.set.BoundedFormula ↥a 1, φ.IsDelta0 →
    ∀ d : ↥a, ∃ b : ↥a, ∀ x : ↥a, x.1 ∈ b.1 ↔ x.1 ∈ d.1 ∧ φ.Realize id ![x]
/-- Satisfaction of the $\mathrm{CZF}$ Subset Collection schema on `↥a`. -/
def SatisfiesCZFSubsetCollection (a : ZFSet.{u}) : Prop :=
  ∀ ψ : Language.set.BoundedFormula ↥a 3, ∀ d₁ d₂ : ↥a, ∃ c : ↥a, ∀ u : ↥a,
    (∀ x : ↥a, x.1 ∈ d₁.1 → ∃ y : ↥a, y.1 ∈ d₂.1 ∧ ψ.Realize id ![x, y, u]) →
      ∃ z : ↥a, z.1 ∈ c.1 ∧
        (∀ x : ↥a, x.1 ∈ d₁.1 → ∃ y : ↥a, y.1 ∈ z.1 ∧ ψ.Realize id ![x, y, u]) ∧
        (∀ y : ↥a, y.1 ∈ z.1 → ∃ x : ↥a, x.1 ∈ d₁.1 ∧ ψ.Realize id ![x, y, u])
/-- Satisfaction of the $\mathrm{CZF}$ Strong Collection schema on `↥a`. -/
def SatisfiesCZFStrongCollection (a : ZFSet.{u}) : Prop :=
  ∀ ψ : Language.set.BoundedFormula ↥a 2, ∀ d : ↥a,
    (∀ x : ↥a, x.1 ∈ d.1 → ∃ y : ↥a, ψ.Realize id ![x, y]) →
      ∃ b : ↥a,
        (∀ x : ↥a, x.1 ∈ d.1 → ∃ y : ↥a, y.1 ∈ b.1 ∧ ψ.Realize id ![x, y]) ∧
        (∀ y : ↥a, y.1 ∈ b.1 → ∃ x : ↥a, x.1 ∈ d.1 ∧ ψ.Realize id ![x, y])

/-- `IsCZFMinusModel a` asserts that $\langle a, \in \upharpoonright (a \times a) \rangle$ models
$\mathrm{CZF}^-$, the fragment of $\mathrm{CZF}$ obtained by omitting Set Induction. -/
def IsCZFMinusModel (a : ZFSet.{u}) : Prop :=
  SatisfiesCZFPairing a ∧ SatisfiesCZFUnion a ∧ SatisfiesCZFInfinity a ∧
    SatisfiesCZFExtensionality a ∧ SatisfiesCZFRestrictedSep a ∧
    SatisfiesCZFSubsetCollection a ∧ SatisfiesCZFStrongCollection a
@[simp] lemma isCZFMinusModel_iff {a : ZFSet.{u}} :
    IsCZFMinusModel a ↔ SatisfiesCZFPairing a ∧ SatisfiesCZFUnion a ∧ SatisfiesCZFInfinity a ∧
      SatisfiesCZFExtensionality a ∧ SatisfiesCZFRestrictedSep a ∧
      SatisfiesCZFSubsetCollection a ∧ SatisfiesCZFStrongCollection a := by rfl
/-- `IsCZFModel a` asserts that $\langle a, \in \upharpoonright (a \times a) \rangle$ models all
eight axioms and schemata of Aczel's constructive set theory $\mathrm{CZF}$. -/
def IsCZFModel (a : ZFSet.{u}) : Prop :=
  IsCZFMinusModel a ∧ SatisfiesCZFSetInduction a
@[simp] lemma isCZFModel_iff {a : ZFSet.{u}} :
    IsCZFModel a ↔ IsCZFMinusModel a ∧ SatisfiesCZFSetInduction a := by rfl

/-- Every transitive set `a` satisfies `SatisfiesCZFExtensionality`. -/
theorem satisfiesCZFExtensionality_of_isTransitive {a : ZFSet.{u}} (ha : a.IsTransitive) :
    SatisfiesCZFExtensionality a := by
  intro u v huv; apply Subtype.ext; ext z
  exact ⟨fun hzu ↦ (huv ⟨z, ha.mem_trans hzu u.2⟩).mp hzu,
    fun hzv ↦ (huv ⟨z, ha.mem_trans hzv v.2⟩).mpr hzv⟩
/-- Every ZFC set `a` satisfies `SatisfiesCZFSetInduction` by well-foundedness of membership. -/
theorem satisfiesCZFSetInduction_of_zfSet (a : ZFSet.{u}) : SatisfiesCZFSetInduction a := by
  intro φ hind x
  have hmain : ∀ (z : ZFSet.{u}) (hz : z ∈ a), φ.Realize id ![⟨z, hz⟩] := fun z ↦
    ZFSet.inductionOn z fun w ih hw ↦ hind ⟨w, hw⟩ fun y hyw ↦ ih y.1 hyw y.2
  exact hmain x.1 x.2
/-- Every $\mathrm{CZF}^-$-model `a : ZFSet.{u}` is automatically a full $\mathrm{CZF}$-model. -/
theorem IsCZFMinusModel.isCZFModel {a : ZFSet.{u}} (ha : IsCZFMinusModel a) : IsCZFModel a := by
  exact ⟨ha, satisfiesCZFSetInduction_of_zfSet a⟩

/-- Transitive sets satisfying `SatisfiesCZFPairing` are closed under unordered pairs `{x, y}`. -/
theorem upair_mem_of_satisfiesCZFPairing {a x y : ZFSet.{u}} (ht : a.IsTransitive)
    (hp : SatisfiesCZFPairing a) (hx : x ∈ a) (hy : y ∈ a) : ({x, y} : ZFSet.{u}) ∈ a := by
  obtain ⟨c, hc⟩ := hp ⟨x, hx⟩ ⟨y, hy⟩
  suffices c.1 = ({x, y} : ZFSet.{u}) from this ▸ c.2
  ext z; rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  exact ⟨fun hzc ↦ ((hc ⟨z, ht.mem_trans hzc c.2⟩).mp hzc).imp (congrArg Subtype.val)
    (congrArg Subtype.val), fun h ↦ h.elim (fun h ↦ h ▸ (hc ⟨x, hx⟩).mpr (.inl rfl))
      (fun h ↦ h ▸ (hc ⟨y, hy⟩).mpr (.inr rfl))⟩
/-- Any transitive set satisfying `SatisfiesCZFPairing` is closed under singletons `{x}`. -/
theorem singleton_mem_of_satisfiesCZFPairing {a x : ZFSet.{u}} (ht : a.IsTransitive)
    (hp : SatisfiesCZFPairing a) (hx : x ∈ a) : ({x} : ZFSet.{u}) ∈ a := by
  have heq : ({x, x} : ZFSet.{u}) = {x} := by ext z; simp
  exact heq ▸ upair_mem_of_satisfiesCZFPairing ht hp hx hx
/-- Transitive sets satisfying `SatisfiesCZFPairing` are closed under Kuratowski ordered pairs. -/
theorem pair_mem_of_satisfiesCZFPairing {a x y : ZFSet.{u}} (ht : a.IsTransitive)
    (hp : SatisfiesCZFPairing a) (hx : x ∈ a) (hy : y ∈ a) : ZFSet.pair x y ∈ a := by
  exact upair_mem_of_satisfiesCZFPairing ht hp (singleton_mem_of_satisfiesCZFPairing ht hp hx)
    (upair_mem_of_satisfiesCZFPairing ht hp hx hy)
private lemma mem_of_pair_mem_of_isTransitive {T u v : ZFSet.{u}} (hT : T.IsTransitive)
    (hp : ZFSet.pair u v ∈ T) : u ∈ T ∧ v ∈ T := by
  have huv_T : ({u, v} : ZFSet.{u}) ∈ T := hT.mem_trans (by simp [ZFSet.pair]) hp
  exact ⟨hT.mem_trans (by simp) huv_T, hT.mem_trans (by simp) huv_T⟩

/-! ### 2. Regular Sets, Set-Inaccessibles, and $a$-Set-Inaccessibles -/

/-- A set `a` is *regular* if `a` is inhabited, transitive, and every total relation
`R ⊆ ZFSet.prod b a` with `b ∈ a` admits a bounding image set `c ∈ a`. -/
def IsRegularZFSet (a : ZFSet.{u}) : Prop :=
  a.Nonempty ∧ a.IsTransitive ∧ ∀ b ∈ a, ∀ R : ZFSet.{u},
    R ⊆ ZFSet.prod b a ∧ (∀ x ∈ b, ∃ y, ZFSet.pair x y ∈ R) →
      ∃ c ∈ a, (∀ x ∈ b, ∃ y ∈ c, ZFSet.pair x y ∈ R) ∧ (∀ y ∈ c, ∃ x ∈ b, ZFSet.pair x y ∈ R)
@[simp] lemma isRegularZFSet_iff {a : ZFSet.{u}} :
    IsRegularZFSet a ↔ a.Nonempty ∧ a.IsTransitive ∧ ∀ b ∈ a, ∀ R : ZFSet.{u},
      R ⊆ ZFSet.prod b a ∧ (∀ x ∈ b, ∃ y, ZFSet.pair x y ∈ R) →
        ∃ c ∈ a, (∀ x ∈ b, ∃ y ∈ c, ZFSet.pair x y ∈ R) ∧
          (∀ y ∈ c, ∃ x ∈ b, ZFSet.pair x y ∈ R) := by rfl
/-- A set `a` is *set-inaccessible* if `a` is regular, every element of `a` is included in a
regular element of `a`, and `a` is a model of $\mathrm{CZF}$. -/
def IsSetInaccessibleZFSet (a : ZFSet.{u}) : Prop :=
  IsRegularZFSet a ∧ (∀ x ∈ a, ∃ y ∈ a, x ⊆ y ∧ IsRegularZFSet y) ∧ IsCZFModel a
@[simp] lemma isSetInaccessibleZFSet_iff {a : ZFSet.{u}} :
    IsSetInaccessibleZFSet a ↔
      IsRegularZFSet a ∧ (∀ x ∈ a, ∃ y ∈ a, x ⊆ y ∧ IsRegularZFSet y) ∧ IsCZFModel a := by rfl
/-- A class `A` is *unbounded in* a class `B` if `∀ x ∈ B, ∃ y ∈ A, x ∈ y ∧ y ∈ B`. -/
def IsUnboundedIn (A B : ZFClass.{u}) : Prop :=
  ∀ x ∈ B, ∃ y ∈ A, x ∈ y ∧ y ∈ B
@[simp] lemma isUnboundedIn_iff {A B : ZFClass.{u}} :
    IsUnboundedIn A B ↔ ∀ x ∈ B, ∃ y ∈ A, x ∈ y ∧ y ∈ B := by rfl
/-- Upward monotonicity of `IsUnboundedIn` in its first class argument. -/
theorem IsUnboundedIn.mono_left {A A' B : ZFClass.{u}} (hAA' : A ⊆ A') (h : IsUnboundedIn A B) :
    IsUnboundedIn A' B := by
  intro x hxB; obtain ⟨y, hyA, hxy, hyB⟩ := h x hxB; exact ⟨y, hAA' hyA, hxy, hyB⟩

/-- Transitivity of transitive-closure membership (`c ∈ TC(a) → y ∈ TC(c) → y ∈ TC(a)`), proved by
induction on `a`. -/
theorem mem_transitiveClosure_trans {a c y : ZFSet.{u}}
    (hc : c ∈ a.transitiveClosure) (hy : y ∈ c.transitiveClosure) :
    y ∈ a.transitiveClosure := by
  revert hc; refine ZFSet.inductionOn a fun a ih hc ↦ ?_
  rcases ZFSet.mem_transitiveClosure_iff_mem_or.mp hc with hca | ⟨x, hxa, hcx⟩
  · exact ZFSet.mem_transitiveClosure_of_mem_of_mem hy hca
  · exact ZFSet.mem_transitiveClosure_of_mem_of_mem (ih x hxa hcx) hxa

/-- `IsOrderInaccessibleWitness a b x` asserts that `x : ↥a.transitiveClosure → ZFSet` witnesses
that `b` is `a`-set-inaccessible. -/
def IsOrderInaccessibleWitness (a b : ZFSet.{u}) (x : ↥a.transitiveClosure → ZFSet.{u}) : Prop :=
  ∀ c : ↥a.transitiveClosure, IsUnboundedIn (x c : ZFClass.{u}) (b : ZFClass.{u}) ∧
    (∀ y ∈ x c, IsSetInaccessibleZFSet y) ∧
    ∀ y ∈ x c, ∀ d : ↥c.1.transitiveClosure,
      IsUnboundedIn (x ⟨d.1, mem_transitiveClosure_trans c.2 d.2⟩ : ZFClass.{u})
        (y : ZFClass.{u})
/-- `IsSetInaccessibleOfOrder a b` asserts that `b` is *$a$-set-inaccessible*. -/
def IsSetInaccessibleOfOrder (a b : ZFSet.{u}) : Prop :=
  IsSetInaccessibleZFSet b ∧
    ∃ x : ↥a.transitiveClosure → ZFSet.{u}, IsOrderInaccessibleWitness a b x
@[simp] lemma isSetInaccessibleOfOrder_iff_def {a b : ZFSet.{u}} :
    IsSetInaccessibleOfOrder a b ↔ IsSetInaccessibleZFSet b ∧
      ∃ x : ↥a.transitiveClosure → ZFSet.{u}, IsOrderInaccessibleWitness a b x := by rfl
/-- Every `a`-set-inaccessible set `b` is set-inaccessible. -/
theorem IsSetInaccessibleOfOrder.isSetInaccessibleZFSet {a b : ZFSet.{u}}
    (h : IsSetInaccessibleOfOrder a b) : IsSetInaccessibleZFSet b := by exact h.1
/-- Every `a`-set-inaccessible set `b` is a regular set. -/
theorem IsSetInaccessibleOfOrder.isRegularZFSet {a b : ZFSet.{u}}
    (h : IsSetInaccessibleOfOrder a b) : IsRegularZFSet b := by exact h.1.1

/-- Set-encoded formulation of an order-inaccessibility witness as a functional set `F : ZFSet` of
ordered pairs `ZFSet.pair c x_c` indexed by `c ∈ a.transitiveClosure`. -/
def IsOrderInaccessibleSetFamily (a b F : ZFSet.{u}) : Prop :=
  (∀ p ∈ F, ∃ c ∈ a.transitiveClosure, ∃ s, p = ZFSet.pair c s) ∧
    (∀ c ∈ a.transitiveClosure, ∃! s, ZFSet.pair c s ∈ F) ∧
    ∀ c ∈ a.transitiveClosure, ∀ s, ZFSet.pair c s ∈ F →
      IsUnboundedIn (s : ZFClass.{u}) (b : ZFClass.{u}) ∧
        (∀ y ∈ s, IsSetInaccessibleZFSet y) ∧
        ∀ y ∈ s, ∀ d ∈ c.transitiveClosure, ∀ t, ZFSet.pair d t ∈ F →
          IsUnboundedIn (t : ZFClass.{u}) (y : ZFClass.{u})

/-- Equivalence between `IsSetInaccessibleOfOrder a b` and the existence of a set-encoded family
`F : ZFSet.{u}` of ordered pairs `⟨c, x_c⟩` indexed by `c ∈ a.transitiveClosure`. -/
theorem isSetInaccessibleOfOrder_iff_exists_setFamily {a b : ZFSet.{u}} :
    IsSetInaccessibleOfOrder a b ↔
      IsSetInaccessibleZFSet b ∧ ∃ F : ZFSet.{u}, IsOrderInaccessibleSetFamily a b F := by
  classical
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    let F : ZFSet.{u} := ZFSet.iUnion fun c : ↥a.transitiveClosure ↦ {ZFSet.pair c.1 (x c)}
    have hmem : ∀ c s, ZFSet.pair c s ∈ F ↔ ∃ hc : c ∈ a.transitiveClosure, s = x ⟨c, hc⟩ := by
      intro c s; simp only [F, ZFSet.mem_iUnion, ZFSet.mem_singleton]
      refine ⟨fun ⟨c', hEq⟩ ↦ ?_, fun ⟨hc, hs⟩ ↦ ⟨⟨c, hc⟩, hs ▸ rfl⟩⟩
      obtain ⟨hc1, hs1⟩ := ZFSet.pair_injective hEq
      exact ⟨hc1.symm ▸ c'.2, hs1.trans (congrArg x (Subtype.ext hc1.symm))⟩
    refine ⟨F, fun p hp ↦ ?_, fun c hc ↦ ?_, fun c hc s hs ↦ ?_⟩
    · simp only [F, ZFSet.mem_iUnion, ZFSet.mem_singleton] at hp
      obtain ⟨c, rfl⟩ := hp; exact ⟨c.1, c.2, x c, rfl⟩
    · exact ⟨x ⟨c, hc⟩, (hmem c _).mpr ⟨hc, rfl⟩, fun s hs ↦ ((hmem c s).mp hs).2⟩
    · obtain ⟨_, rfl⟩ := (hmem c s).mp hs
      refine ⟨(hx ⟨c, hc⟩).1, (hx ⟨c, hc⟩).2.1, fun y hy d hd t ht ↦ ?_⟩
      obtain ⟨_, rfl⟩ := (hmem d t).mp ht; exact (hx ⟨c, hc⟩).2.2 y hy ⟨d, hd⟩
  · rintro ⟨F, _, huniq, hcond⟩
    let x : ↥a.transitiveClosure → ZFSet.{u} := fun c ↦ Classical.choose (huniq c.1 c.2)
    have hxF : ∀ c : ↥a.transitiveClosure, ZFSet.pair c.1 (x c) ∈ F := fun c ↦
      (Classical.choose_spec (huniq c.1 c.2)).1
    refine ⟨x, fun c ↦ ?_⟩
    obtain ⟨hunb, hinacc, hsub⟩ := hcond c.1 c.2 (x c) (hxF c)
    exact ⟨hunb, hinacc, fun y hy d ↦ hsub y hy d.1 d.2 _
      (hxF ⟨d.1, mem_transitiveClosure_trans c.2 d.2⟩)⟩

/-- Downward closure of transfinite set-inaccessibility along transitive closures: if `a` is
`b`-set-inaccessible and `c ∈ b.transitiveClosure`, then `a` is `c`-set-inaccessible. -/
theorem isSetInaccessibleOfOrder_of_mem_transitiveClosure {a b c : ZFSet.{u}}
    (hab : IsSetInaccessibleOfOrder b a) (hc : c ∈ b.transitiveClosure) :
    IsSetInaccessibleOfOrder c a := by
  obtain ⟨ha, x, hx⟩ := hab
  refine ⟨ha, fun d ↦ x ⟨d.1, mem_transitiveClosure_trans hc d.2⟩, fun d ↦ ?_⟩
  let d' : ↥b.transitiveClosure := ⟨d.1, mem_transitiveClosure_trans hc d.2⟩
  exact ⟨(hx d').1, (hx d').2.1, fun z hz e ↦ (hx d').2.2 z hz e⟩

/-- Recursive characterization of `b`-set-inaccessibility: a set-inaccessible set `a` is
`b`-set-inaccessible iff `∀ c ∈ b`, the class of `c`-set-inaccessibles is unbounded in `a`. -/
theorem isSetInaccessibleOfOrder_iff {a b : ZFSet.{u}} (ha : IsSetInaccessibleZFSet a) :
    IsSetInaccessibleOfOrder b a ↔
      ∀ c ∈ b, IsUnboundedIn {z | IsSetInaccessibleOfOrder c z} (a : ZFClass.{u}) := by
  classical
  constructor
  · rintro ⟨_, x, hx⟩ c hcb z hza
    have hxc : ∀ (c : ↥b.transitiveClosure) {w}, w ∈ x c → IsSetInaccessibleOfOrder c.1 w :=
      fun c _ hw ↦ ⟨(hx c).2.1 _ hw, fun d ↦ x ⟨d.1, mem_transitiveClosure_trans c.2 d.2⟩,
        fun d ↦ ⟨(hx c).2.2 _ hw d, (hx ⟨d.1, mem_transitiveClosure_trans c.2 d.2⟩).2.1,
          fun v hv e ↦ (hx ⟨d.1, mem_transitiveClosure_trans c.2 d.2⟩).2.2 v hv e⟩⟩
    let c' : ↥b.transitiveClosure := ⟨c, ZFSet.mem_transitiveClosure_of_mem hcb⟩
    obtain ⟨v, hvx, hzv, hva⟩ := (hx c').1 z hza; exact ⟨v, hxc c' hvx, hzv, hva⟩
  · intro hcb_unb
    have htc_unb : ∀ d : ↥b.transitiveClosure,
        IsUnboundedIn {z | IsSetInaccessibleOfOrder d.1 z} (a : ZFClass.{u}) := fun d z hza ↦ by
      rcases ZFSet.mem_transitiveClosure_iff_mem_or.mp d.2 with hdb | ⟨c, hcb, hdc⟩
      · exact hcb_unb d.1 hdb z hza
      · obtain ⟨v, hvc, hzv, hva⟩ := hcb_unb c hcb z hza
        exact ⟨v, isSetInaccessibleOfOrder_of_mem_transitiveClosure hvc hdc, hzv, hva⟩
    let vC : ↥b.transitiveClosure → ↥a → ZFSet.{u} :=
      fun d z ↦ Classical.choose (htc_unb d z.1 z.2)
    have hvC : ∀ (d : ↥b.transitiveClosure) (z : ↥a),
        IsSetInaccessibleOfOrder d.1 (vC d z) ∧ z.1 ∈ vC d z ∧ vC d z ∈ a :=
      fun d z ↦ Classical.choose_spec (htc_unb d z.1 z.2)
    let S : ZFSet.{u} := ZFSet.iUnion fun d : ↥b.transitiveClosure ↦
      ZFSet.iUnion fun z : ↥a ↦ {ZFSet.pair d.1 (ZFSet.pair (vC d z) z.1)}
    let Sd : ↥b.transitiveClosure → ZFSet.{u} :=
      fun d ↦ a.sep fun v ↦ ∃ z ∈ a, ZFSet.pair d.1 (ZFSet.pair v z) ∈ S
    have hSd_inacc : ∀ (d : ↥b.transitiveClosure) {v},
        v ∈ Sd d → IsSetInaccessibleOfOrder d.1 v := fun d v hv ↦ by
      obtain ⟨_, _, _, hpS⟩ := ZFSet.mem_sep.mp hv
      simp only [S, ZFSet.mem_iUnion, ZFSet.mem_singleton] at hpS
      obtain ⟨d', z', hEq⟩ := hpS; obtain ⟨hdEq, hvzEq⟩ := ZFSet.pair_injective hEq
      obtain ⟨hvEq, _⟩ := ZFSet.pair_injective hvzEq
      have hdSub : d = d' := Subtype.ext hdEq; subst hdSub hvEq; exact (hvC d z').1
    have hSd_unb : ∀ d : ↥b.transitiveClosure,
        IsUnboundedIn (Sd d : ZFClass.{u}) (a : ZFClass.{u}) := fun d z hza ↦ by
      let z' : ↥a := ⟨z, hza⟩
      have hpS : ZFSet.pair d.1 (ZFSet.pair (vC d z') z) ∈ S := by
        simp only [S, ZFSet.mem_iUnion, ZFSet.mem_singleton]; exact ⟨d, z', rfl⟩
      exact ⟨vC d z', ZFSet.mem_sep.mpr ⟨(hvC d z').2.2, z, hza, hpS⟩,
        (hvC d z').2.1, (hvC d z').2.2⟩
    let xFam : ∀ (d : ↥b.transitiveClosure) (v : ↥(Sd d)), ↥d.1.transitiveClosure → ZFSet.{u} :=
      fun d v ↦ Classical.choose (hSd_inacc d v.2).2
    have hxFam : ∀ (d : ↥b.transitiveClosure) (v : ↥(Sd d)),
        IsOrderInaccessibleWitness d.1 v.1 (xFam d v) :=
      fun d v ↦ Classical.choose_spec (hSd_inacc d v.2).2
    let y : ↥b.transitiveClosure → ZFSet.{u} := fun d ↦
      Sd d ∪ ZFSet.iUnion fun d₁ : ↥b.transitiveClosure ↦ ZFSet.iUnion fun v : ↥(Sd d₁) ↦
        ZFSet.iUnion fun hd : ULift.{u} (PLift (d.1 ∈ d₁.1.transitiveClosure)) ↦
          xFam d₁ v ⟨d.1, hd.down.down⟩
    have hxFam_sub : ∀ (d₁ d : ↥b.transitiveClosure) (v : ↥(Sd d₁))
        (hd : d.1 ∈ d₁.1.transitiveClosure),
        (xFam d₁ v ⟨d.1, hd⟩ : ZFClass.{u}) ⊆ (y d : ZFClass.{u}) := fun d₁ _ v hd _ hw ↦
      ZFSet.mem_union.mpr (Or.inr (by simp only [ZFSet.mem_iUnion]; exact ⟨d₁, v, ⟨⟨hd⟩⟩, hw⟩))
    refine ⟨ha, y, fun d ↦ ⟨(hSd_unb d).mono_left fun _ hw ↦ ZFSet.mem_union.mpr (Or.inl hw),
      fun u hu ↦ ?_, fun u hu d' ↦ ?_⟩⟩
    · rcases ZFSet.mem_union.mp hu with huSd | huF
      · exact (hSd_inacc d huSd).isSetInaccessibleZFSet
      · simp only [ZFSet.mem_iUnion] at huF
        obtain ⟨d₁, v, hd, hux⟩ := huF; exact (hxFam d₁ v ⟨d.1, hd.down.down⟩).2.1 u hux
    · let d'' : ↥b.transitiveClosure := ⟨d'.1, mem_transitiveClosure_trans d.2 d'.2⟩
      rcases ZFSet.mem_union.mp hu with huSd | huF
      · exact ((hxFam d ⟨u, huSd⟩ d').1).mono_left (hxFam_sub d d'' ⟨u, huSd⟩ d'.2)
      · simp only [ZFSet.mem_iUnion] at huF; obtain ⟨d₁, v, hd, hux⟩ := huF
        exact ((hxFam d₁ v ⟨d.1, hd.down.down⟩).2.2 u hux d').mono_left
          (hxFam_sub d₁ d'' v (mem_transitiveClosure_trans hd.down.down d'.2))
/-- `SatisfiesPiNumbers M` asserts that `M` satisfies the Pi-Numbers axiom: for all `x ∈ M` and
`a ∈ M`, there exists `b ∈ M` with `x ∈ b` that is `a`-set-inaccessible. -/
def SatisfiesPiNumbers (M : ZFSet.{u}) : Prop :=
  ∀ x ∈ M, ∀ a ∈ M, ∃ b ∈ M, x ∈ b ∧ IsSetInaccessibleOfOrder a b

/-! ### 3. Multi-Valued Functions, Mahlo Sets, and Rathjen's $\mathrm{CZF}_\pi$ Theorem -/

/-- The class $\mathbf{mv}({}^a b)$ of multi-valued functions from `a` to `b`. -/
def multiValuedFuns (a b : ZFSet.{u}) : ZFClass.{u} :=
  {R : ZFSet.{u} | R ⊆ ZFSet.prod a b ∧ ∀ x ∈ a, ∃ y ∈ b, ZFSet.pair x y ∈ R}
@[simp] lemma mem_multiValuedFuns_iff {a b R : ZFSet.{u}} :
    R ∈ multiValuedFuns a b ↔ R ⊆ ZFSet.prod a b ∧ ∀ x ∈ a, ∃ y ∈ b, ZFSet.pair x y ∈ R := by rfl
/-- A set `M` is *Mahlo* if `M` is a regular model of $\mathrm{CZF}^-$ and every
`R ∈ multiValuedFuns M M` admits a regular $\mathrm{CZF}^-$-model `I ∈ M` closed under `R`. -/
def IsMahloZFSet (M : ZFSet.{u}) : Prop :=
  IsRegularZFSet M ∧ IsCZFMinusModel M ∧ ∀ R ∈ multiValuedFuns M M,
    ∃ I ∈ M, IsRegularZFSet I ∧ IsCZFMinusModel I ∧ ∀ x ∈ I, ∃ y ∈ I, ZFSet.pair x y ∈ R
@[simp] lemma isMahloZFSet_iff {M : ZFSet.{u}} :
    IsMahloZFSet M ↔ IsRegularZFSet M ∧ IsCZFMinusModel M ∧ ∀ R ∈ multiValuedFuns M M,
      ∃ I ∈ M, IsRegularZFSet I ∧ IsCZFMinusModel I ∧
        ∀ x ∈ I, ∃ y ∈ I, ZFSet.pair x y ∈ R := by rfl
/-- Every Mahlo set `M` is a model of full $\mathrm{CZF}$. -/
theorem IsMahloZFSet.isCZFModel {M : ZFSet.{u}} (hM : IsMahloZFSet M) : IsCZFModel M := by
  exact hM.2.1.isCZFModel

/-- Element-inclusion reflection: for any Mahlo set `M`, `R ∈ multiValuedFuns M M`, and `a ∈ M`,
some regular $\mathrm{CZF}^-$-model `I ∈ M` contains `a` and is closed under `R`. -/
theorem exists_regular_czfMinusModel_mem_of_isMahloZFSet {M R a : ZFSet.{u}}
    (hM : IsMahloZFSet M) (hR : R ∈ multiValuedFuns M M) (ha : a ∈ M) :
    ∃ I ∈ M, IsRegularZFSet I ∧ IsCZFMinusModel I ∧ a ∈ I ∧
      ∀ x ∈ I, ∃ y ∈ I, ZFSet.pair x y ∈ R := by
  let S : ZFSet.{u} :=
    (ZFSet.prod M M).sep fun p ↦ ∃ x y, p = ZFSet.pair x (ZFSet.pair a y) ∧ ZFSet.pair x y ∈ R
  have hS : S ∈ multiValuedFuns M M := ⟨ZFSet.sep_subset, fun x hx ↦ by
    obtain ⟨y, hyM, hxyR⟩ := hR.2 x hx
    have hayM : ZFSet.pair a y ∈ M := pair_mem_of_satisfiesCZFPairing hM.1.2.1 hM.2.1.1 ha hyM
    exact ⟨ZFSet.pair a y, hayM,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hx, hayM⟩, x, y, rfl, hxyR⟩⟩⟩
  obtain ⟨I, hIM, hIreg, hIczf, hIS⟩ := hM.2.2 S hS
  obtain ⟨x₀, hx₀I⟩ := hIreg.1; obtain ⟨w₀, hw₀I, hw₀S⟩ := hIS x₀ hx₀I
  obtain ⟨_, _, _, hEq₀, _⟩ := ZFSet.mem_sep.mp hw₀S
  refine ⟨I, hIM, hIreg, hIczf,
    (mem_of_pair_mem_of_isTransitive hIreg.2.1 ((ZFSet.pair_injective hEq₀).2 ▸ hw₀I)).1,
    fun x hxI ↦ ?_⟩
  obtain ⟨w, hwI, hwS⟩ := hIS x hxI; obtain ⟨_, _, y', hEq, hxyR⟩ := ZFSet.mem_sep.mp hwS
  obtain ⟨rfl, hwEq⟩ := ZFSet.pair_injective hEq
  exact ⟨y', (mem_of_pair_mem_of_isTransitive hIreg.2.1 (hwEq ▸ hwI)).2, hxyR⟩

/-- Multi-valued refinement for Mahlo sets: if `M` is Mahlo and `∀ x ∈ M, ∃ y ∈ M, φ x y`, then
some `S ∈ multiValuedFuns M M` satisfies `∀ x y, ZFSet.pair x y ∈ S → φ x y`. -/
theorem exists_multiValuedFun_of_forall_exists {M : ZFSet.{u}} (hM : IsMahloZFSet M)
    (φ : ZFSet.{u} → ZFSet.{u} → Prop) (hφ : ∀ x ∈ M, ∃ y ∈ M, φ x y) :
    ∃ S ∈ multiValuedFuns M M, ∀ x y, ZFSet.pair x y ∈ S → φ x y := by
  let S : ZFSet.{u} := M.sep fun z ↦ ∃ x ∈ M, ∃ y ∈ M, z = ZFSet.pair x y ∧ φ x y
  refine ⟨S, ⟨fun z hz ↦ ?_, fun x hxM ↦ ?_⟩, fun x y hxyS ↦ ?_⟩
  · obtain ⟨_, x, hxM, y, hyM, rfl, _⟩ := ZFSet.mem_sep.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hxM, hyM⟩
  · obtain ⟨y, hyM, hxy⟩ := hφ x hxM
    have hpM : ZFSet.pair x y ∈ M := pair_mem_of_satisfiesCZFPairing hM.1.2.1 hM.2.1.1 hxM hyM
    exact ⟨y, hyM, ZFSet.mem_sep.mpr ⟨hpM, x, hxM, y, hyM, rfl, hxy⟩⟩
  · obtain ⟨_, _, _, _, _, hEq, hφ'⟩ := ZFSet.mem_sep.mp hxyS
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact hφ'
/-- `BoundedFormula` specialization of `exists_multiValuedFun_of_forall_exists`. -/
theorem exists_multiValuedFun_of_boundedFormula {M : ZFSet.{u}} (hM : IsMahloZFSet M)
    (φ : Language.set.BoundedFormula ↥M 2) (hφ : ∀ x : ↥M, ∃ y : ↥M, φ.Realize id ![x, y]) :
    ∃ S ∈ multiValuedFuns M M, ∀ x y : ↥M, ZFSet.pair x.1 y.1 ∈ S → φ.Realize id ![x, y] := by
  obtain ⟨S, hS, hSφ⟩ := exists_multiValuedFun_of_forall_exists hM
    (fun x y ↦ ∃ (hx : x ∈ M) (hy : y ∈ M), φ.Realize id ![⟨x, hx⟩, ⟨y, hy⟩])
    (fun x hx ↦ let ⟨y, hy⟩ := hφ ⟨x, hx⟩; ⟨y.1, y.2, hx, y.2, hy⟩)
  exact ⟨S, hS, fun x y hxy ↦ let ⟨_, _, hreal⟩ := hSφ x.1 y.1 hxy; hreal⟩

/-- Rathjen's theorem for Mahlo sets: if `M` is a Mahlo set, then for every set `a ∈ M`, the class
of `a`-set-inaccessible sets is unbounded in `M`. -/
theorem isUnboundedIn_isSetInaccessibleOfOrder_of_isMahloZFSet {M a : ZFSet.{u}}
    (hM : IsMahloZFSet M) (ha : a ∈ M) :
    IsUnboundedIn {z : ZFSet.{u} | IsSetInaccessibleOfOrder a z} (M : ZFClass.{u}) := by
  have hRegUnb : ∀ x ∈ M, ∃ r ∈ M, x ∈ r ∧ IsRegularZFSet r := by
    obtain ⟨m₀, hm₀⟩ := hM.1.1
    have hprod : ZFSet.prod M M ∈ multiValuedFuns M M :=
      ⟨fun _ hz ↦ hz, fun x hx ↦ ⟨m₀, hm₀, ZFSet.pair_mem_prod.mpr ⟨hx, hm₀⟩⟩⟩
    intro x hx
    obtain ⟨r, hrM, hrReg, _, hxr, _⟩ :=
      exists_regular_czfMinusModel_mem_of_isMahloZFSet hM hprod hx
    exact ⟨r, hrM, hxr, hrReg⟩
  revert ha; refine ZFSet.inductionOn a fun a ih ha ↦ ?_
  have hStep : ∀ x ∈ M, ∃ p ∈ M, ∃ r ∈ M, ∃ y ∈ M, p = ZFSet.pair r y ∧ x ∈ r ∧
      IsRegularZFSet r ∧ ∀ b ∈ a, ∃ z ∈ y, x ∈ z ∧ IsSetInaccessibleOfOrder b z := by
    intro x hxM
    let R : ZFSet.{u} := (ZFSet.prod a M).sep fun q ↦
      ∃ b ∈ a, ∃ z ∈ M, q = ZFSet.pair b z ∧ x ∈ z ∧ IsSetInaccessibleOfOrder b z
    have hR_tot : ∀ b ∈ a, ∃ z, ZFSet.pair b z ∈ R := fun b hba ↦ by
      obtain ⟨z, hzb, hxz, hzM⟩ := ih b hba (hM.1.2.1.mem_trans hba ha) x hxM
      exact ⟨z, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hba, hzM⟩, b, hba, z, hzM,
        rfl, hxz, hzb⟩⟩
    obtain ⟨y, hyM, hy_fwd, _⟩ := hM.1.2.2 a ha R ⟨ZFSet.sep_subset, hR_tot⟩
    obtain ⟨r, hrM, hxr, hrReg⟩ := hRegUnb x hxM
    refine ⟨ZFSet.pair r y, pair_mem_of_satisfiesCZFPairing hM.1.2.1 hM.2.1.1 hrM hyM,
      r, hrM, y, hyM, rfl, hxr, hrReg, fun b hba ↦ ?_⟩
    obtain ⟨z, hzy, hbzR⟩ := hy_fwd b hba
    obtain ⟨_, _, _, _, _, hEq, hxz', hzb'⟩ := ZFSet.mem_sep.mp hbzR
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact ⟨z, hzy, hxz', hzb'⟩
  obtain ⟨S, hS_mv, hS_prop⟩ := exists_multiValuedFun_of_forall_exists hM
    (fun x p ↦ ∃ r ∈ M, ∃ y ∈ M, p = ZFSet.pair r y ∧ x ∈ r ∧ IsRegularZFSet r ∧
      ∀ b ∈ a, ∃ z ∈ y, x ∈ z ∧ IsSetInaccessibleOfOrder b z) hStep
  intro w hwM
  obtain ⟨I, hIM, hIreg, hIczf, hwI, hIS⟩ :=
    exists_regular_czfMinusModel_mem_of_isMahloZFSet hM hS_mv hwM
  have hI_inacc : IsSetInaccessibleZFSet I := by
    refine ⟨hIreg, fun x hxI ↦ ?_, hIczf.isCZFModel⟩
    obtain ⟨p, hpI, hxpS⟩ := hIS x hxI
    obtain ⟨r, _, y, _, rfl, hxr, hrReg, _⟩ := hS_prop x p hxpS
    exact ⟨r, (mem_of_pair_mem_of_isTransitive hIreg.2.1 hpI).1,
      fun _ hux ↦ hrReg.2.1.mem_trans hux hxr, hrReg⟩
  refine ⟨I, (isSetInaccessibleOfOrder_iff hI_inacc).mpr fun b hba x hxI ↦ ?_, hwI, hIM⟩
  obtain ⟨p, hpI, hxpS⟩ := hIS x hxI
  obtain ⟨r, _, y, _, rfl, _, _, hb_ex⟩ := hS_prop x p hxpS
  obtain ⟨z, hzy, hxz, hzb⟩ := hb_ex b hba
  exact ⟨z, hzb, hxz, hIreg.2.1.mem_trans hzy (mem_of_pair_mem_of_isTransitive hIreg.2.1 hpI).2⟩
/-- Every Mahlo set `M` satisfies the Pi-Numbers axiom `SatisfiesPiNumbers M`. -/
theorem satisfiesPiNumbers_of_isMahloZFSet {M : ZFSet.{u}} (hM : IsMahloZFSet M) :
    SatisfiesPiNumbers M := by
  intro x hxM a haM
  obtain ⟨b, hba, hxb, hbM⟩ := isUnboundedIn_isSetInaccessibleOfOrder_of_isMahloZFSet hM haM x hxM
  exact ⟨b, hbM, hxb, hba⟩
/-- Interpretation of $\mathrm{CZF}_\pi$ in $\mathrm{CZF}_M$: every Mahlo set `M` models both full
$\mathrm{CZF}$ and `SatisfiesPiNumbers`. -/
theorem isCZFModel_and_satisfiesPiNumbers_of_isMahloZFSet {M : ZFSet.{u}} (hM : IsMahloZFSet M) :
    IsCZFModel M ∧ SatisfiesPiNumbers M := by
  exact ⟨hM.isCZFModel, satisfiesPiNumbers_of_isMahloZFSet hM⟩

/-! ### 4. Cumulative-Hierarchy Witnesses on $H(\mu)$ and $V_{\mathrm{ord}(\kappa)}$ -/

/-- For every regular infinite cardinal `μ`, `ZFSet.hereditarilyLT μ` is a regular set. -/
theorem isRegularZFSet_hereditarilyLT {μ : Cardinal.{u}} (hμ : μ.IsRegular) :
    IsRegularZFSet (ZFSet.hereditarilyLT μ) := by
  classical
  refine ⟨⟨∅, ZFSet.empty_mem_hereditarilyLT_of_isRegular hμ⟩,
    ZFSet.isTransitive_hereditarilyLT μ, fun b hb R ⟨hR_sub, hR_tot⟩ ↦ ?_⟩
  let g : ↥b → ZFSet.{u} := fun x ↦ Classical.choose (hR_tot x.1 x.2)
  have hgR : ∀ x : ↥b, ZFSet.pair x.1 (g x) ∈ R := fun x ↦ Classical.choose_spec (hR_tot x.1 x.2)
  have hgH : ∀ x : ↥b, g x ∈ ZFSet.hereditarilyLT μ := fun x ↦
    (ZFSet.pair_mem_prod.mp (hR_sub (hgR x))).2
  have hb_card : #(Shrink.{u} ↥b) < μ :=
    (rfl : #(Shrink.{u} ↥b) = b.card) ▸ (ZFSet.mem_hereditarilyLT_iff.mp hb).2.card_lt
  refine ⟨ZFSet.range g, ZFSet.range_mem_hereditarilyLT hμ hb_card hgH, fun x hxb ↦ ?_,
    fun y hyc ↦ ?_⟩
  · let xb : ↥b := ⟨x, hxb⟩; exact ⟨g xb, ZFSet.mem_range_self xb, hgR xb⟩
  · obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hyc; exact ⟨x.1, x.2, hgR x⟩
/-- Unconditional witness: `ZFSet.vonNeumann Ordinal.omega0` ($V_\omega$) is a regular set. -/
theorem isRegularZFSet_vonNeumann_omega0 :
    IsRegularZFSet (ZFSet.vonNeumann (Ordinal.omega0 : Ordinal.{u})) := by
  rw [← ZFSet.hereditarilyLT_aleph0]
  exact isRegularZFSet_hereditarilyLT Cardinal.isRegular_aleph0

/-- Every Grothendieck universe `U` containing `ZFSet.omega` models full $\mathrm{CZF}$. -/
theorem isCZFModel_of_isGrothendieckUniverse {U : ZFSet.{u}} [ZFSet.IsGrothendieckUniverse U]
    (hω : ZFSet.omega.{u} ∈ U) : IsCZFModel U := by
  classical
  have htr : U.IsTransitive := ZFSet.IsGrothendieckUniverse.isTransitive
  refine IsCZFMinusModel.isCZFModel ⟨?_, ?_, ?_, satisfiesCZFExtensionality_of_isTransitive htr,
    ?_, ?_, ?_⟩
  · intro u v; refine ⟨⟨{u.1, v.1}, ZFSet.IsGrothendieckUniverse.pair_mem u.2 v.2⟩, fun x ↦ ?_⟩
    change x.1 ∈ ({u.1, v.1} : ZFSet.{u}) ↔ x = u ∨ x = v
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
  · intro d; refine ⟨⟨ZFSet.sUnion d.1, ZFSet.IsGrothendieckUniverse.sUnion_mem d.2⟩, fun x ↦ ?_⟩
    change x.1 ∈ ZFSet.sUnion d.1 ↔ ∃ y : ↥U, y.1 ∈ d.1 ∧ x.1 ∈ y.1; rw [ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hyd, hxy⟩ ↦ ⟨⟨y, htr.mem_trans hyd d.2⟩, hyd, hxy⟩,
      fun ⟨y, hyd, hxy⟩ ↦ ⟨y.1, hyd, hxy⟩⟩
  · have h0ω : (∅ : ZFSet.{u}) ∈ ZFSet.omega.{u} := ZFSet.mem_omega_iff.mpr ⟨0, by simp⟩
    refine ⟨⟨ZFSet.omega.{u}, hω⟩, ⟨⟨∅, htr.mem_trans h0ω hω⟩, h0ω⟩, fun x hxω ↦ ?_⟩
    obtain ⟨n, hn⟩ := ZFSet.mem_omega_iff.mp hxω
    have hsuccω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ ZFSet.omega.{u} :=
      ZFSet.mem_omega_iff.mpr ⟨n + 1, rfl⟩
    refine ⟨⟨((n + 1 : ℕ) : Ordinal.{u}).toZFSet, htr.mem_trans hsuccω hω⟩, hsuccω, ?_⟩
    change x.1 ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    rw [← hn, Ordinal.toZFSet_mem_toZFSet_iff]; exact Nat.cast_lt.mpr (Nat.lt_succ_self n)
  · intro φ _ d
    let s₀ : ZFSet.{u} := d.1.sep fun z ↦ ∃ hz : z ∈ U, φ.Realize id ![⟨z, hz⟩]
    refine ⟨⟨s₀, ZFSet.IsGrothendieckUniverse.sep_mem _ d.2⟩, fun x ↦ ?_⟩
    change x.1 ∈ s₀ ↔ x.1 ∈ d.1 ∧ φ.Realize id ![x]; rw [ZFSet.mem_sep]
    exact ⟨fun ⟨hxd, _, hxφ⟩ ↦ ⟨hxd, hxφ⟩, fun ⟨hxd, hxφ⟩ ↦ ⟨hxd, x.2, hxφ⟩⟩
  · intro ψ d₁ d₂
    refine ⟨⟨d₂.1.powerset, ZFSet.IsGrothendieckUniverse.powerset_mem d₂.2⟩, fun u htot ↦ ?_⟩
    let z₀ : ZFSet.{u} :=
      d₂.1.sep fun y ↦ ∃ hy : y ∈ U, ∃ x : ↥U, x.1 ∈ d₁.1 ∧ ψ.Realize id ![x, ⟨y, hy⟩, u]
    refine ⟨⟨z₀, ZFSet.IsGrothendieckUniverse.sep_mem _ d₂.2⟩,
      show z₀ ∈ d₂.1.powerset from ZFSet.mem_powerset.mpr ZFSet.sep_subset,
      fun x hxd₁ ↦ ?_, fun y hyz₀ ↦ ?_⟩
    · obtain ⟨y, hyd₂, hxyu⟩ := htot x hxd₁
      exact ⟨y, show y.1 ∈ z₀ from ZFSet.mem_sep.mpr ⟨hyd₂, y.2, x, hxd₁, hxyu⟩, hxyu⟩
    · change y.1 ∈ z₀ at hyz₀
      obtain ⟨_, _, x, hxd₁, hxyu⟩ := ZFSet.mem_sep.mp hyz₀; exact ⟨x, hxd₁, hxyu⟩
  · intro ψ d htot
    let g : ↥d.1 → ↥U := fun x ↦ Classical.choose (htot ⟨x.1, htr.mem_trans x.2 d.2⟩ x.2)
    have hg : ∀ x : ↥d.1, ψ.Realize id ![⟨x.1, htr.mem_trans x.2 d.2⟩, g x] := fun x ↦
      Classical.choose_spec (htot ⟨x.1, htr.mem_trans x.2 d.2⟩ x.2)
    let b₀ : ZFSet.{u} := ZFSet.iUnion fun x : ↥d.1 ↦ ({(g x).1} : ZFSet.{u})
    have hb₀U : b₀ ∈ U := ZFSet.IsGrothendieckUniverse.iUnion_subtype_mem d.2
      (fun x ↦ {(g x).1}) fun x ↦ ZFSet.IsGrothendieckUniverse.singleton_mem (g x).2
    refine ⟨⟨b₀, hb₀U⟩, fun x hxd ↦ ⟨g ⟨x.1, hxd⟩, ?_, hg ⟨x.1, hxd⟩⟩, fun y hyb₀ ↦ ?_⟩
    · change (g ⟨x.1, hxd⟩).1 ∈ b₀
      simp only [b₀, ZFSet.mem_iUnion, ZFSet.mem_singleton]; exact ⟨⟨x, hxd⟩, rfl⟩
    · change y.1 ∈ b₀ at hyb₀; simp only [b₀, ZFSet.mem_iUnion, ZFSet.mem_singleton] at hyb₀
      obtain ⟨x, hyEq⟩ := hyb₀; rw [Subtype.ext hyEq]
      exact ⟨⟨x.1, htr.mem_trans x.2 d.2⟩, x.2, hg x⟩

/-- For every strongly inaccessible cardinal `κ`, `ZFSet.vonNeumann κ.ord` is set-inaccessible. -/
theorem isSetInaccessibleZFSet_vonNeumann_of_isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : IsSetInaccessibleZFSet (ZFSet.vonNeumann κ.ord) := by
  have : ZFSet.IsGrothendieckUniverse (ZFSet.vonNeumann κ.ord) :=
    hκ.isGrothendieckUniverse_vonNeumann_ord
  refine ⟨ZFSet.hereditarilyLT_of_isInaccessible hκ ▸ isRegularZFSet_hereditarilyLT hκ.isRegular,
    fun x hx ↦ ?_, isCZFModel_of_isGrothendieckUniverse hκ.omega_mem_vonNeumann_ord⟩
  have hxH : x ∈ ZFSet.hereditarilyLT κ := by rwa [ZFSet.hereditarilyLT_of_isInaccessible hκ]
  have htc_lt : x.transitiveClosure.card < κ :=
    (ZFSet.isHereditarilyLT_iff_card_transitiveClosure_lt hκ.isRegular).mp
      ((ZFSet.mem_hereditarilyLT_iff_of_isRegular hκ.isRegular).mp hxH)
  let c : Cardinal.{u} := max Cardinal.aleph0 x.transitiveClosure.card
  let μ : Cardinal.{u} := Order.succ c
  have hμ_lt : μ < κ := hκ.isStrongLimit.isSuccLimit.succ_lt (max_lt hκ.aleph0_lt htc_lt)
  have hμ_reg : μ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hx_mem_μ : x ∈ ZFSet.hereditarilyLT μ := by
    rw [ZFSet.mem_hereditarilyLT_iff_of_isRegular hμ_reg,
      ZFSet.isHereditarilyLT_iff_card_transitiveClosure_lt hμ_reg]
    exact (le_max_right Cardinal.aleph0 x.transitiveClosure.card).trans_lt (Order.lt_succ c)
  have hHμ_mem : ZFSet.hereditarilyLT μ ∈ ZFSet.vonNeumann κ.ord := by
    rwa [ZFSet.mem_vonNeumann, ZFSet.rank_hereditarilyLT, Cardinal.ord_lt_ord]
  exact ⟨ZFSet.hereditarilyLT μ, hHμ_mem,
    fun _ hzx ↦ ZFSet.mem_hereditarilyLT_of_mem hx_mem_μ hzx,
    isRegularZFSet_hereditarilyLT hμ_reg⟩
/-- Unconditional witness in `ZFSet.{u + 1}`: `ZFSet.vonNeumann Ordinal.univ` is set-inaccessible
and forms a transitive $\mathrm{ZF}$-model class. -/
theorem isSetInaccessibleZFSet_vonNeumann_univ :
    IsSetInaccessibleZFSet (ZFSet.vonNeumann (Ordinal.univ.{u, u + 1})) ∧
      ZFClass.IsZFModel (ZFSet.vonNeumann (Ordinal.univ.{u, u + 1}) : ZFClass.{u + 1}) := by
  have h := Cardinal.IsInaccessible.univ.{u, u + 1}; rw [← Cardinal.ord_univ]
  exact ⟨isSetInaccessibleZFSet_vonNeumann_of_isInaccessible h,
    ZFClass.isZFModel_vonNeumann_of_isInaccessible h⟩
private lemma isClub_Ici_toType {α : Ordinal.{u}} (a : α.ToType) : IsClub (Set.Ici a) := by
  exact ⟨dirSupClosed_iff_of_linearOrder.mpr fun _ hd ⟨_, hb⟩ _ hx ↦ (hd hb).trans (hx.1 hb),
    fun x ↦ ⟨max x a, Set.mem_Ici.mpr (le_max_right x a), le_max_left x a⟩⟩
/-- Intended-domain Mahlo witness: for every Mahlo cardinal `κ` (`Cardinal.IsMahlo κ`), the von
Neumann stage `ZFSet.vonNeumann κ.ord` is a Mahlo set (`IsMahloZFSet`). -/
theorem isMahloZFSet_vonNeumann_of_isMahlo {κ : Cardinal.{u}} (hκ : Cardinal.IsMahlo κ) :
    IsMahloZFSet (ZFSet.vonNeumann κ.ord) := by
  classical
  let M : ZFSet.{u} := ZFSet.vonNeumann κ.ord
  have hMinacc : IsSetInaccessibleZFSet M :=
    isSetInaccessibleZFSet_vonNeumann_of_isInaccessible hκ.isInaccessible
  refine ⟨hMinacc.1, hMinacc.2.2.1, fun R hR ↦ ?_⟩
  let f : ↥M → ↥M := fun x ↦ ⟨Classical.choose (hR.2 x.1 x.2),
    (Classical.choose_spec (hR.2 x.1 x.2)).1⟩
  have hfR : ∀ x : ↥M, ZFSet.pair x.1 (f x).1 ∈ R := fun x ↦
    (Classical.choose_spec (hR.2 x.1 x.2)).2
  have hlim_κ : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  let g : ∀ β : Set.Iio κ.ord, Shrink.{u} ↥(ZFSet.vonNeumann β.1) → Ordinal.{u} := fun β s ↦
    let z := (equivShrink.{u} ↥(ZFSet.vonNeumann β.1)).symm s
    let hzM : z.1 ∈ M := ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp z.2).trans β.2)
    Order.succ (f ⟨z.1, hzM⟩).1.rank
  let bound : Set.Iio κ.ord → Ordinal.{u} := fun β ↦ max (Order.succ β.1) (⨆ s, g β s)
  have hbound_lt : ∀ β : Set.Iio κ.ord, bound β < κ.ord := fun β ↦
    max_lt (hlim_κ.succ_lt β.2) (Ordinal.iSup_lt_of_lt_cof
      (by
        have hcard : #(Shrink.{u} ↥(ZFSet.vonNeumann β.1)) = (ZFSet.vonNeumann β.1).card := rfl
        rw [hκ.isRegular.cof_ord, hcard, ZFSet.card_vonNeumann]
        exact (Cardinal.preBeth_strictMono β.2).trans_eq hκ.isInaccessible.preBeth_ord)
      fun _ ↦ hlim_κ.succ_lt (ZFSet.mem_vonNeumann.mp (f _).2))
  have hcof_ne : Order.cof κ.ord.ToType ≠ ℵ₀ := by
    rw [Ordinal.cof_toType, hκ.isRegular.cof_ord]; exact hκ.aleph0_lt.ne'
  have : IsRegularCardinalOrder κ.ord.ToType :=
    ⟨by rw [Ordinal.type_toType, Ordinal.cof_toType, hκ.isRegular.cof_ord]⟩
  let e := (Ordinal.ToType.mk (o := κ.ord)).symm
  let step : κ.ord.ToType → κ.ord.ToType :=
    fun y ↦ e.symm ⟨bound (e y), Set.mem_Iio.mpr (hbound_lt (e y))⟩
  obtain ⟨x, ⟨hξ_eq, hξ_inacc⟩, hxDiag⟩ := hκ.isStationary_isInaccessible
    (IsClub.diag hcof_ne fun y ↦ isClub_Ici_toType (step y))
  set ξ : Ordinal.{u} := (e x).1
  have hξ_lt : ξ < κ.ord := Set.mem_Iio.mp (e x).2
  have hI_inacc : IsSetInaccessibleZFSet (ZFSet.vonNeumann ξ) :=
    hξ_eq ▸ isSetInaccessibleZFSet_vonNeumann_of_isInaccessible hξ_inacc
  have hIM : ZFSet.vonNeumann ξ ∈ M := by rwa [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  refine ⟨ZFSet.vonNeumann ξ, hIM, hI_inacc.1, hI_inacc.2.2.1, fun w hw ↦ ?_⟩
  have hlim_ξ : Order.IsSuccLimit ξ := hξ_eq ▸ Cardinal.isSuccLimit_ord hξ_inacc.aleph0_lt.le
  have hw_lt_ξ : Order.succ w.rank < ξ := hlim_ξ.succ_lt (ZFSet.mem_vonNeumann.mp hw)
  let y : κ.ord.ToType := e.symm ⟨Order.succ w.rank, Set.mem_Iio.mpr (hw_lt_ξ.trans hξ_lt)⟩
  have hyx : y < x := by
    rw [← e.lt_iff_lt, ← Subtype.coe_lt_coe]; simpa [y, ξ] using hw_lt_ξ
  have hbound_le : bound (e y) ≤ ξ := by
    have hle := Subtype.coe_le_coe.mpr (e.le_iff_le.mpr (hxDiag y hyx)); simpa [step, ξ] using hle
  have hw_β₀ : w ∈ ZFSet.vonNeumann (e y).1 := by
    simpa [y] using ZFSet.mem_vonNeumann_succ w
  let s : Shrink.{u} ↥(ZFSet.vonNeumann (e y).1) := equivShrink _ ⟨w, hw_β₀⟩
  have hwM : w ∈ M := ZFSet.mem_vonNeumann.mpr ((ZFSet.mem_vonNeumann.mp hw).trans hξ_lt)
  have hg_eq : g (e y) s = Order.succ (f ⟨w, hwM⟩).1.rank := by simp [g, s]
  have hrank_le : Order.succ (f ⟨w, hwM⟩).1.rank ≤ ξ :=
    (hg_eq ▸ Ordinal.le_iSup (g (e y)) s).trans ((le_max_right _ _).trans hbound_le)
  exact ⟨(f ⟨w, hwM⟩).1, ZFSet.mem_vonNeumann.mpr ((Order.lt_succ _).trans_le hrank_le),
    hfR ⟨w, hwM⟩⟩

end Papers.arxiv_2402_15074
