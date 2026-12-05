module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Ludwig, "Quotient Modules of Finite
   Length and Their Relation to Fredholm Elements in Semiprime Rings", arXiv:2404.09224 (v1),
   https://arxiv.org/abs/2404.09224v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.SimpleModule.Socle
public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.SimpleModule.Socle
public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.NoncommRing

/-!
# Semiprime Rings, Annihilators, Socle, and Fredholm Elements

Formalizes Section 2 (`Preliminary`) and foundational semiprime socle machinery (Brauer's lemma,
left-right socle coincidence, Barnes's idempotent decomposition Lemma `soc_idmp`, and Barnes 1969
Theorem 2.3) from Niklas Ludwig, *"Quotient Modules of Finite Length and Their Relation to
Fredholm Elements in Semiprime Rings"*, `arXiv:2404.09224v1`.

## Main declarations

- `Papers.arxiv_2404_09224.lan`, `Papers.arxiv_2404_09224.ran`,
  `Papers.arxiv_2404_09224.mem_ideal_span_singleton_iff`: left and right annihilators and
  principal left/right ideal membership API.
- `Papers.arxiv_2404_09224.IsRightAnnihilatorRing`: unital right annihilator ring predicate.
- `Papers.arxiv_2404_09224.socleTwoSided`: `TauCeti.socle A A` bundled as a `TwoSidedIdeal A`.
- `Papers.arxiv_2404_09224.IsFiniteOrder`, `Papers.arxiv_2404_09224.idealOrder`,
  `Papers.arxiv_2404_09224.IsRightFiniteOrder`, `Papers.arxiv_2404_09224.rightIdealOrder`.
- `Papers.arxiv_2404_09224.IsFredholmElem`, `Papers.arxiv_2404_09224.IsSemiPlusFredholm`,
  `Papers.arxiv_2404_09224.IsSemiMinusFredholm`, `Papers.arxiv_2404_09224.IsSemiFredholm`,
  `Papers.arxiv_2404_09224.IsFredholmLeftIdeal`.
- `Papers.arxiv_2404_09224.exists_idempotent_span_eq_of_isFiniteOrder` (`soc_idmp`) and
  `Papers.arxiv_2404_09224.exists_idempotent_span_one_sub_of_isSemiPlusFredholm`.

## Source correspondence

- `article.tex` (`arXiv:2404.09224v1`): Section 2 (`L57-L74`),
  Definition L81, Lemma `soc_idmp` (L87, Barnes 1968 Thm. 2.2), Barnes 1969 Thm. 2.3 (used in L99).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open Module Submodule

public section

section Annihilators

variable {A : Type*} [Ring A]

/-- The left annihilator $\mathrm{Lan}(S) = \{a \in A : \forall s \in S, a s = 0\}$ of a
subset $S \subseteq A$, bundled as a left ideal `Ideal A`. -/
@[expose] def lan (S : Set A) : Ideal A where
  carrier := {a : A | ∀ s ∈ S, a * s = 0}
  add_mem' {a b} ha hb s hs := by rw [add_mul, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := zero_mul s
  smul_mem' r a ha s hs := by rw [smul_eq_mul, mul_assoc, ha s hs, mul_zero]

/-- Membership characterization of `lan`. -/
@[simp, grind =]
theorem mem_lan_iff {S : Set A} {a : A} : a ∈ lan S ↔ ∀ s ∈ S, a * s = 0 := Iff.rfl

/-- Antitonicity of `lan`. -/
theorem lan_anti {S T : Set A} (h : S ⊆ T) : lan T ≤ lan S :=
  fun _ ha s hs ↦ ha s (h hs)

/-- Left annihilator of a union of subsets equals the intersection. -/
theorem lan_union (S T : Set A) : lan (S ∪ T) = lan S ⊓ lan T := by
  ext a; simp only [mem_lan_iff, Set.mem_union, Ideal.mem_inf]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (.inl hs), fun t ht ↦ h t (.inr ht)⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ hs.elim (h₁ s) (h₂ s)⟩

/-- Left annihilator of an indexed union equals the infimum of annihilators. -/
theorem lan_iUnion {ι : Type*} (S : ι → Set A) : lan (⋃ i, S i) = ⨅ i, lan (S i) := by
  ext a
  simp only [mem_lan_iff, Set.mem_iUnion, Ideal.mem_iInf]
  exact ⟨fun h i s hs ↦ h s ⟨i, hs⟩, fun h s ⟨i, hs⟩ ↦ h i s hs⟩

/-- The right annihilator $\mathrm{Ran}(S) = \{a \in A : \forall s \in S, s a = 0\}$ of a
subset $S \subseteq A$, bundled as a right ideal `Submodule Aᵐᵒᵖ A`. -/
@[expose] def ran (S : Set A) : Submodule Aᵐᵒᵖ A where
  carrier := {a : A | ∀ s ∈ S, s * a = 0}
  add_mem' {a b} ha hb s hs := by rw [mul_add, ha s hs, hb s hs, add_zero]
  zero_mem' s _ := mul_zero s
  smul_mem' r a ha s hs := by
    rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, ha s hs, zero_mul]

/-- Membership characterization of `ran`. -/
@[simp, grind =]
theorem mem_ran_iff {S : Set A} {a : A} : a ∈ ran S ↔ ∀ s ∈ S, s * a = 0 := Iff.rfl

/-- Antitonicity of `ran`. -/
theorem ran_anti {S T : Set A} (h : S ⊆ T) : ran T ≤ ran S :=
  fun _ ha s hs ↦ ha s (h hs)

/-- Right annihilator of a union equals the intersection of right annihilators. -/
theorem ran_union (S T : Set A) : ran (S ∪ T) = ran S ⊓ ran T := by
  ext a; simp only [mem_ran_iff, Set.mem_union, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (.inl hs), fun t ht ↦ h t (.inr ht)⟩,
    fun ⟨h₁, h₂⟩ s hs ↦ hs.elim (h₁ s) (h₂ s)⟩

/-- Left ideal contained in the left annihilator of its right annihilator. -/
theorem le_lan_ran (L : Ideal A) : L ≤ lan (ran (L : Set A) : Set A) :=
  fun _ hx _ hy ↦ hy _ hx

/-- Right ideal contained in the right annihilator of its left annihilator. -/
theorem le_ran_lan (R : Submodule Aᵐᵒᵖ A) : R ≤ ran (lan (R : Set A) : Set A) :=
  fun _ hx _ hy ↦ hy _ hx

/-- Right annihilator of `L₁ ⊔ L₂` equals `ran L₁ ⊓ ran L₂`. -/
theorem ran_sup (L₁ L₂ : Ideal A) :
    ran ((L₁ ⊔ L₂ : Ideal A) : Set A) = ran (L₁ : Set A) ⊓ ran (L₂ : Set A) := by
  ext x; simp only [mem_ran_iff, SetLike.mem_coe, Submodule.mem_sup, Submodule.mem_inf]
  refine ⟨fun h ↦ ⟨fun a ha ↦ h a ⟨a, ha, 0, L₂.zero_mem, add_zero a⟩,
      fun b hb ↦ h b ⟨0, L₁.zero_mem, b, hb, zero_add b⟩⟩,
    fun ⟨h₁, h₂⟩ _ ⟨a, ha, b, hb, hab⟩ ↦ by rw [← hab, add_mul, h₁ a ha, h₂ b hb, add_zero]⟩

/-- Right annihilator of an indexed supremum of left ideals equals the infimum of right
annihilators. -/
theorem ran_iSup {ι : Type*} (L : ι → Ideal A) :
    ran ((⨆ i, L i : Ideal A) : Set A) = ⨅ i, ran (L i : Set A) := by
  refine le_antisymm (le_iInf fun i ↦ ran_anti (le_iSup L i)) ?_
  intro x hx s hs
  have hle : (⨆ i, L i : Ideal A) ≤ lan {x} := by
    refine iSup_le fun i a ha ↦ ?_
    rw [mem_lan_iff]
    rintro _ rfl
    exact (Submodule.mem_iInf _).mp hx i a ha
  exact hle hs x rfl

/-- Left annihilator of a right ideal sum equals the infimum of left annihilators. -/
theorem lan_sup_right (R₁ R₂ : Submodule Aᵐᵒᵖ A) :
    lan ((R₁ ⊔ R₂ : Submodule Aᵐᵒᵖ A) : Set A) = lan (R₁ : Set A) ⊓ lan (R₂ : Set A) := by
  ext x; simp only [mem_lan_iff, SetLike.mem_coe, Submodule.mem_sup, Ideal.mem_inf]
  refine ⟨fun h ↦ ⟨fun a ha ↦ h a ⟨a, ha, 0, R₂.zero_mem, add_zero a⟩,
      fun b hb ↦ h b ⟨0, R₁.zero_mem, b, hb, zero_add b⟩⟩,
    fun ⟨h₁, h₂⟩ _ ⟨a, ha, b, hb, hab⟩ ↦ by rw [← hab, mul_add, h₁ a ha, h₂ b hb, add_zero]⟩

/-- `ran (Ideal.span {a})` is the right annihilator of `{a}`. -/
@[simp]
theorem ran_span_singleton (a : A) :
    ran ((Ideal.span {a} : Ideal A) : Set A) = ran {a} := by
  refine le_antisymm (ran_anti Ideal.subset_span) ?_
  intro x hx s hs
  rw [SetLike.mem_coe, Ideal.span, Submodule.mem_span_singleton] at hs
  rcases hs with ⟨r, rfl⟩
  rw [smul_eq_mul, mul_assoc, hx a rfl, mul_zero]

/-- `lan (Submodule.span Aᵐᵒᵖ {a})` is the left annihilator of `{a}`. -/
@[simp]
theorem lan_rightSpan_singleton (a : A) :
    lan ((Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) : Set A) = lan {a} := by
  refine le_antisymm (lan_anti Submodule.subset_span) ?_
  intro x hx s hs
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hs
  rcases hs with ⟨r, rfl⟩
  rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hx a rfl, zero_mul]

/-- Characterization of membership in `Ideal.span {a}` for noncommutative rings. -/
theorem mem_ideal_span_singleton_iff {a x : A} :
    x ∈ (Ideal.span {a} : Ideal A) ↔ ∃ r : A, r * a = x := by
  simp [Ideal.span, Submodule.mem_span_singleton, smul_eq_mul]

/-- Characterization of membership in `Submodule.span Aᵐᵒᵖ {a}`. -/
theorem mem_rightSpan_singleton_iff {a x : A} :
    x ∈ (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) ↔ ∃ r : A, a * r = x := by
  simp only [Submodule.mem_span_singleton, MulOpposite.smul_eq_mul_unop]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨r.unop, hr⟩, fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, hr⟩⟩

/-- For an idempotent `p`, `x ∈ A p` iff `x * p = x`. -/
theorem mem_span_singleton_iff_of_idemp {p x : A} (hp : IsIdempotentElem p) :
    x ∈ (Ideal.span {p} : Ideal A) ↔ x * p = x :=
  ⟨fun h ↦ by rcases mem_ideal_span_singleton_iff.mp h with ⟨r, rfl⟩; rw [mul_assoc, hp.eq],
    fun h ↦ mem_ideal_span_singleton_iff.mpr ⟨x, h⟩⟩

/-- For an idempotent `p`, `x ∈ p A` iff `p * x = x`. -/
theorem mem_rightSpan_singleton_iff_of_idemp {p x : A} (hp : IsIdempotentElem p) :
    x ∈ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) ↔ p * x = x :=
  ⟨fun h ↦ by rcases mem_rightSpan_singleton_iff.mp h with ⟨r, rfl⟩; rw [← mul_assoc, hp.eq],
    fun h ↦ mem_rightSpan_singleton_iff.mpr ⟨x, h⟩⟩

/-- For an idempotent `p`, `ran (Ideal.span {1 - p}) = Submodule.span Aᵐᵒᵖ {p}`. -/
theorem ran_span_one_sub {p : A} (hp : IsIdempotentElem p) :
    ran ((Ideal.span {1 - p} : Ideal A) : Set A) = Submodule.span Aᵐᵒᵖ {p} := by
  rw [ran_span_singleton]
  ext x
  simp only [mem_ran_iff, Set.mem_singleton_iff, forall_eq, sub_mul, one_mul, sub_eq_zero,
    mem_rightSpan_singleton_iff_of_idemp hp, eq_comm]

/-- For an idempotent `p`, `lan (Submodule.span Aᵐᵒᵖ {1 - p}) = Ideal.span {p}`. -/
theorem lan_rightSpan_one_sub {p : A} (hp : IsIdempotentElem p) :
    lan ((Submodule.span Aᵐᵒᵖ {1 - p} : Submodule Aᵐᵒᵖ A) : Set A) = Ideal.span {p} := by
  rw [lan_rightSpan_singleton]
  ext x
  simp only [mem_lan_iff, Set.mem_singleton_iff, forall_eq, mul_sub, mul_one, sub_eq_zero,
    mem_span_singleton_iff_of_idemp hp, eq_comm]

end Annihilators

section PreliminaryDefs

/-- A unital ring `A` is a *right annihilator ring* if every maximal left ideal `m` satisfies
$\mathrm{Ran}(m) \neq 0$ (Barnes 1966). -/
@[expose] def IsRightAnnihilatorRing (A : Type*) [Ring A] : Prop :=
  ∀ m : Ideal A, m.IsMaximal → ran (m : Set A) ≠ ⊥

/-- Unfolding lemma for `IsRightAnnihilatorRing`. -/
theorem isRightAnnihilatorRing_def (A : Type*) [Ring A] :
    IsRightAnnihilatorRing A = ∀ m : Ideal A, m.IsMaximal → ran (m : Set A) ≠ ⊥ := rfl

/-- Characterization of `IsRightAnnihilatorRing`. -/
@[simp, grind =]
theorem isRightAnnihilatorRing_iff (A : Type*) [Ring A] :
    IsRightAnnihilatorRing A ↔ ∀ m : Ideal A, m.IsMaximal → ran (m : Set A) ≠ ⊥ := Iff.rfl

/-- The left socle `TauCeti.socle A A` is automatically two-sided in any unital ring `A`. -/
theorem isTwoSided_socle (A : Type*) [Ring A] : Ideal.IsTwoSided (TauCeti.socle A A) :=
  ⟨fun b ha ↦ TauCeti.isFullyInvariant_socle (R := A) (M := A) (LinearMap.mulRight A b) ha⟩

/-- The socle of a ring `A` bundled as a `TwoSidedIdeal A`. -/
@[expose] def socleTwoSided (A : Type*) [Ring A] : TwoSidedIdeal A :=
  @Ideal.toTwoSided A _ (TauCeti.socle A A) (isTwoSided_socle A)

/-- Definitional unfolding of `socleTwoSided`. -/
theorem socleTwoSided_def (A : Type*) [Ring A] :
    (socleTwoSided A).asIdeal = TauCeti.socle A A :=
  @Ideal.asIdeal_toTwoSided A _ (TauCeti.socle A A) (isTwoSided_socle A)

/-- Canonical `Aᵐᵒᵖ`-linear isomorphism `A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ` mapping `a ↦ op a`. -/
@[expose] def opRightEquiv (A : Type*) [Ring A] : A ≃ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ where
  toFun := MulOpposite.op
  invFun := MulOpposite.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change MulOpposite.op (r • x) = r • MulOpposite.op x
    rw [MulOpposite.smul_eq_mul_unop, MulOpposite.op_mul, smul_eq_mul]
    rfl

/-- Evaluation of `opRightEquiv`. -/
@[simp]
theorem opRightEquiv_apply (A : Type*) [Ring A] (a : A) :
    opRightEquiv A a = MulOpposite.op a := rfl

/-- Inverse evaluation of `opRightEquiv`. -/
@[simp]
theorem opRightEquiv_symm_apply (A : Type*) [Ring A] (a : Aᵐᵒᵖ) :
    (opRightEquiv A).symm a = a.unop := rfl

variable {A : Type*} [Ring A]

/-- Membership in `socleTwoSided A` coincides with membership in `TauCeti.socle A A`. -/
@[simp, grind =]
theorem mem_socleTwoSided_iff {x : A} : x ∈ socleTwoSided A ↔ x ∈ TauCeti.socle A A :=
  @Ideal.mem_toTwoSided A _ (TauCeti.socle A A) (isTwoSided_socle A) x

/-- A left ideal `L : Ideal A` is of *finite order* if it is a finite sum of minimal left ideals.
-/
@[expose] def IsFiniteOrder (L : Ideal A) : Prop :=
  ∃ (k : ℕ) (m : Fin k → Ideal A), (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i

/-- A right ideal `R : Submodule Aᵐᵒᵖ A` is of *finite order* if it is a finite sum of minimal
right ideals. -/
@[expose] def IsRightFiniteOrder (R : Submodule Aᵐᵒᵖ A) : Prop :=
  ∃ (k : ℕ) (m : Fin k → Submodule Aᵐᵒᵖ A),
    (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i

/-- Characterization of `IsFiniteOrder`. -/
theorem isFiniteOrder_iff {L : Ideal A} :
    IsFiniteOrder L ↔
      ∃ (k : ℕ) (m : Fin k → Ideal A), (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i :=
  Iff.rfl

/-- Characterization of `IsRightFiniteOrder`. -/
theorem isRightFiniteOrder_iff {R : Submodule Aᵐᵒᵖ A} :
    IsRightFiniteOrder R ↔
      ∃ (k : ℕ) (m : Fin k → Submodule Aᵐᵒᵖ A),
        (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i :=
  Iff.rfl

/-- The *order* of a left ideal `L : Ideal A` in `ℕ∞` (`⊤` if `L` is not of finite order). -/
noncomputable def idealOrder (L : Ideal A) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (k : ℕ) (m : Fin k → Ideal A),
    n = (k : ℕ∞) ∧ (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i}

/-- The *order* of a right ideal `R : Submodule Aᵐᵒᵖ A` in `ℕ∞`. -/
noncomputable def rightIdealOrder (R : Submodule Aᵐᵒᵖ A) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (k : ℕ) (m : Fin k → Submodule Aᵐᵒᵖ A),
    n = (k : ℕ∞) ∧ (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i}

/-- `idealOrder L < ⊤ ↔ IsFiniteOrder L`. -/
theorem idealOrder_lt_top_iff {L : Ideal A} : idealOrder L < ⊤ ↔ IsFiniteOrder L := by
  unfold idealOrder IsFiniteOrder
  constructor
  · intro h
    by_contra hne
    have hempty : {n : ℕ∞ | ∃ (k : ℕ) (m : Fin k → Ideal A),
        n = (k : ℕ∞) ∧ (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, m, _, hm, hL⟩
      exact hne ⟨k, m, hm, hL⟩
    rw [hempty, sInf_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨k, m, hm, hL⟩
    exact lt_of_le_of_lt (sInf_le ⟨k, m, rfl, hm, hL⟩) (WithTop.coe_lt_top k)

/-- `rightIdealOrder R < ⊤ ↔ IsRightFiniteOrder R`. -/
theorem rightIdealOrder_lt_top_iff {R : Submodule Aᵐᵒᵖ A} :
    rightIdealOrder R < ⊤ ↔ IsRightFiniteOrder R := by
  unfold rightIdealOrder IsRightFiniteOrder
  constructor
  · intro h
    by_contra hne
    have hempty : {n : ℕ∞ | ∃ (k : ℕ) (m : Fin k → Submodule Aᵐᵒᵖ A),
        n = (k : ℕ∞) ∧ (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, m, _, hm, hR⟩
      exact hne ⟨k, m, hm, hR⟩
    rw [hempty, sInf_empty] at h
    exact lt_irrefl _ h
  · rintro ⟨k, m, hm, hR⟩
    exact lt_of_le_of_lt (sInf_le ⟨k, m, rfl, hm, hR⟩) (WithTop.coe_lt_top k)

/-- Characterization of `idealOrder L ≤ (k : ℕ∞)`. -/
theorem idealOrder_le_coe_iff {L : Ideal A} {k : ℕ} :
    idealOrder L ≤ (k : ℕ∞) ↔
      ∃ (j : ℕ) (m : Fin j → Ideal A), j ≤ k ∧ (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i := by
  unfold idealOrder
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ (j : ℕ) (m : Fin j → Ideal A),
    n = (j : ℕ∞) ∧ (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i}
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · have hT : ∃ j : ℕ, (j : ℕ∞) ∈ S := by
        rcases hne with ⟨n, j, m, rfl, hm, hL⟩
        exact ⟨j, j, m, rfl, hm, hL⟩
      classical
      let j₀ : ℕ := Nat.find hT
      have hj₀_mem : (j₀ : ℕ∞) ∈ S := Nat.find_spec hT
      have hj₀_le : (j₀ : ℕ∞) ≤ sInf S := by
        refine le_sInf fun n hn ↦ ?_
        rcases hn with ⟨j, m, rfl, hm, hL⟩
        exact Nat.cast_le.mpr (Nat.find_min' hT ⟨j, m, rfl, hm, hL⟩)
      have hj₀_k : j₀ ≤ k := Nat.cast_le.mp (le_trans hj₀_le h)
      rcases hj₀_mem with ⟨j, m, hjj, hm, hL⟩
      have hjeq : j = j₀ := ENat.natCast_inj.mp hjj.symm
      exact ⟨j, m, hjeq ▸ hj₀_k, hm, hL⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top k))
  · rintro ⟨j, m, hj, hm, hL⟩
    exact le_trans (sInf_le ⟨j, m, rfl, hm, hL⟩) (Nat.cast_le.mpr hj)

/-- Realizing a left ideal of finite order `k` as a sum of `k` minimal left ideals. -/
theorem exists_simple_iSup_of_idealOrder_eq {L : Ideal A} {k : ℕ}
    (hk : idealOrder L = (k : ℕ∞)) :
    ∃ m : Fin k → Ideal A, (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i := by
  unfold idealOrder at hk
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ (j : ℕ) (m : Fin j → Ideal A),
    n = (j : ℕ∞) ∧ (∀ i, IsSimpleModule A (m i)) ∧ L = ⨆ i, m i}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hk
    exact (WithTop.coe_lt_top k).ne' hk
  have hT : ∃ j : ℕ, (j : ℕ∞) ∈ S := by
    rcases hne with ⟨n, j, m, rfl, hm, hL⟩
    exact ⟨j, j, m, rfl, hm, hL⟩
  classical
  let j₀ : ℕ := Nat.find hT
  have hj₀_mem : (j₀ : ℕ∞) ∈ S := Nat.find_spec hT
  have hj₀_eq : (j₀ : ℕ∞) = sInf S := le_antisymm
    (le_sInf fun n ⟨j, m, hnj, hm, hL⟩ ↦
      hnj ▸ Nat.cast_le.mpr (Nat.find_min' hT ⟨j, m, rfl, hm, hL⟩))
    (sInf_le hj₀_mem)
  have hjk : j₀ = k := ENat.natCast_inj.mp (hj₀_eq.trans hk)
  rcases hj₀_mem with ⟨j, m, hjj, hm, hL⟩
  have hj : j = k := (ENat.natCast_inj.mp hjj.symm).trans hjk
  subst hj
  exact ⟨m, hm, hL⟩

/-- Characterization of `rightIdealOrder R ≤ (k : ℕ∞)`. -/
theorem rightIdealOrder_le_coe_iff {R : Submodule Aᵐᵒᵖ A} {k : ℕ} :
    rightIdealOrder R ≤ (k : ℕ∞) ↔
      ∃ (j : ℕ) (m : Fin j → Submodule Aᵐᵒᵖ A),
        j ≤ k ∧ (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i := by
  unfold rightIdealOrder
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ (j : ℕ) (m : Fin j → Submodule Aᵐᵒᵖ A),
    n = (j : ℕ∞) ∧ (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i}
  constructor
  · intro h
    by_cases hne : S.Nonempty
    · have hT : ∃ j : ℕ, (j : ℕ∞) ∈ S := by
        rcases hne with ⟨n, j, m, rfl, hm, hR⟩
        exact ⟨j, j, m, rfl, hm, hR⟩
      classical
      let j₀ : ℕ := Nat.find hT
      have hj₀_mem : (j₀ : ℕ∞) ∈ S := Nat.find_spec hT
      have hj₀_le : (j₀ : ℕ∞) ≤ sInf S := by
        refine le_sInf fun n hn ↦ ?_
        rcases hn with ⟨j, m, rfl, hm, hR⟩
        exact Nat.cast_le.mpr (Nat.find_min' hT ⟨j, m, rfl, hm, hR⟩)
      have hj₀_k : j₀ ≤ k := Nat.cast_le.mp (le_trans hj₀_le h)
      rcases hj₀_mem with ⟨j, m, hjj, hm, hR⟩
      have hjeq : j = j₀ := ENat.natCast_inj.mp hjj.symm
      exact ⟨j, m, hjeq ▸ hj₀_k, hm, hR⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty] at h
      exact absurd h (not_le_of_gt (WithTop.coe_lt_top k))
  · rintro ⟨j, m, hj, hm, hR⟩
    exact le_trans (sInf_le ⟨j, m, rfl, hm, hR⟩) (Nat.cast_le.mpr hj)

/-- Realizing a right ideal of finite order `k` as a sum of `k` minimal right ideals. -/
theorem exists_simple_iSup_of_rightIdealOrder_eq {R : Submodule Aᵐᵒᵖ A} {k : ℕ}
    (hk : rightIdealOrder R = (k : ℕ∞)) :
    ∃ m : Fin k → Submodule Aᵐᵒᵖ A, (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i := by
  unfold rightIdealOrder at hk
  set S : Set ℕ∞ := {n : ℕ∞ | ∃ (j : ℕ) (m : Fin j → Submodule Aᵐᵒᵖ A),
    n = (j : ℕ∞) ∧ (∀ i, IsSimpleModule Aᵐᵒᵖ (m i)) ∧ R = ⨆ i, m i}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hk
    exact (WithTop.coe_lt_top k).ne' hk
  have hT : ∃ j : ℕ, (j : ℕ∞) ∈ S := by
    rcases hne with ⟨n, j, m, rfl, hm, hR⟩
    exact ⟨j, j, m, rfl, hm, hR⟩
  classical
  let j₀ : ℕ := Nat.find hT
  have hj₀_mem : (j₀ : ℕ∞) ∈ S := Nat.find_spec hT
  have hj₀_eq : (j₀ : ℕ∞) = sInf S := le_antisymm
    (le_sInf fun n ⟨j, m, hnj, hm, hR⟩ ↦
      hnj ▸ Nat.cast_le.mpr (Nat.find_min' hT ⟨j, m, rfl, hm, hR⟩))
    (sInf_le hj₀_mem)
  have hjk : j₀ = k := ENat.natCast_inj.mp (hj₀_eq.trans hk)
  rcases hj₀_mem with ⟨j, m, hjj, hm, hR⟩
  have hj : j = k := (ENat.natCast_inj.mp hjj.symm).trans hjk
  subst hj
  exact ⟨m, hm, hR⟩

/-- Every finitely generated left ideal contained in `TauCeti.socle A A` has finite order. -/
theorem isFiniteOrder_of_le_socle_of_fg {L : Ideal A} (hL : L ≤ TauCeti.socle A A)
    (hfg : L.FG) : IsFiniteOrder L := by
  have : IsSemisimpleModule A L := TauCeti.le_socle_iff_isSemisimpleModule.mp hL
  have hfin : Module.Finite A L := Module.Finite.iff_fg.mpr hfg
  obtain ⟨s, hs_fin, _, hs_sup, hs_simp⟩ :=
    ((IsSemisimpleModule.finite_tfae (R := A) (M := L)).out 1 5).mp hfin
  have : Fintype s := hs_fin.fintype
  let f : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i ↦ (f i).1.map L.subtype, fun i ↦ ?_, ?_⟩
  · have hm : IsSimpleModule A (f i).1 := hs_simp _ (f i).2
    exact (LinearEquiv.isSimpleModule_iff (Submodule.equivMapOfInjective L.subtype
      L.injective_subtype (f i).1)).mp hm
  · apply le_antisymm
    · intro x hx
      have hx_top : (⟨x, hx⟩ : L) ∈ (⊤ : Submodule A L) := trivial
      rw [← hs_sup, sSup_eq_iSup'] at hx_top
      change (⟨x, hx⟩ : L) ∈ ⨆ m : s, m.1 at hx_top
      rw [← f.iSup_comp] at hx_top
      have hmap : L.subtype ⟨x, hx⟩ ∈ (⨆ i, (f i).1).map L.subtype :=
        Submodule.mem_map_of_mem hx_top
      rwa [Submodule.map_iSup, Submodule.coe_subtype] at hmap
    · exact iSup_le fun i _ hx ↦ by rcases hx with ⟨y, _, rfl⟩; exact y.2

/-- An element `a : A` is *Fredholm* if its image in `A ⧸ socleTwoSided A` is a unit. -/
@[expose] def IsFredholmElem (a : A) : Prop :=
  IsUnit (TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) a)

/-- Characterization of `IsFredholmElem`. -/
theorem isFredholmElem_iff {a : A} :
    IsFredholmElem a ↔ IsUnit (TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) a) :=
  Iff.rfl

/-- An element `a : A` is *semi⁺-Fredholm* if its image in `A ⧸ socleTwoSided A` is left
invertible. -/
@[expose] def IsSemiPlusFredholm (a : A) : Prop :=
  ∃ b : A, TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) (b * a) = 1

/-- An element `a : A` is *semi⁻-Fredholm* if its image in `A ⧸ socleTwoSided A` is right
invertible. -/
@[expose] def IsSemiMinusFredholm (a : A) : Prop :=
  ∃ b : A, TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) (a * b) = 1

/-- An element `a : A` is *semi-Fredholm* if it is semi⁺-Fredholm or semi⁻-Fredholm. -/
@[expose] def IsSemiFredholm (a : A) : Prop :=
  IsSemiPlusFredholm a ∨ IsSemiMinusFredholm a

/-- Characterization of `IsSemiFredholm`. -/
theorem isSemiFredholm_iff {a : A} :
    IsSemiFredholm a ↔ IsSemiPlusFredholm a ∨ IsSemiMinusFredholm a :=
  Iff.rfl

/-- A left ideal `L : Ideal A` is *Fredholm* if it contains a Fredholm element. -/
@[expose] def IsFredholmLeftIdeal (L : Ideal A) : Prop :=
  ∃ a ∈ L, IsFredholmElem a

/-- Characterization of `IsFredholmLeftIdeal`. -/
theorem isFredholmLeftIdeal_iff {L : Ideal A} :
    IsFredholmLeftIdeal L ↔ ∃ a ∈ L, IsFredholmElem a :=
  Iff.rfl

/-- `IsSemiPlusFredholm a` iff `∃ b, 1 - b * a ∈ TauCeti.socle A A`. -/
@[simp, grind =]
theorem isSemiPlusFredholm_iff {a : A} :
    IsSemiPlusFredholm a ↔ ∃ b : A, 1 - b * a ∈ TauCeti.socle A A := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
  · have hq : TwoSidedIdeal.Quotient.mk (socleTwoSided A) 1 =
        TwoSidedIdeal.Quotient.mk (socleTwoSided A) (b * a) := by
      simpa [TwoSidedIdeal.Quotient.coe_mkRingHom] using hb.symm
    exact (mem_socleTwoSided_iff).mp (TwoSidedIdeal.Quotient.eq.mp hq)
  · rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← TwoSidedIdeal.Quotient.mk_one (socleTwoSided A),
      eq_comm, ← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact mem_socleTwoSided_iff.mpr hb

/-- `IsSemiMinusFredholm a` iff `∃ b, 1 - a * b ∈ TauCeti.socle A A`. -/
@[simp, grind =]
theorem isSemiMinusFredholm_iff {a : A} :
    IsSemiMinusFredholm a ↔ ∃ b : A, 1 - a * b ∈ TauCeti.socle A A := by
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
  · have hq : TwoSidedIdeal.Quotient.mk (socleTwoSided A) 1 =
        TwoSidedIdeal.Quotient.mk (socleTwoSided A) (a * b) := by
      simpa [TwoSidedIdeal.Quotient.coe_mkRingHom] using hb.symm
    exact (mem_socleTwoSided_iff).mp (TwoSidedIdeal.Quotient.eq.mp hq)
  · rw [TwoSidedIdeal.Quotient.coe_mkRingHom, ← TwoSidedIdeal.Quotient.mk_one (socleTwoSided A),
      eq_comm, ← sub_eq_zero, ← map_sub, TwoSidedIdeal.Quotient.eq_zero_iff_mem]
    exact mem_socleTwoSided_iff.mpr hb

/-- An element is Fredholm iff it is both semi⁺-Fredholm and semi⁻-Fredholm. -/
theorem isFredholmElem_iff_semiPlus_and_semiMinus {a : A} :
    IsFredholmElem a ↔ IsSemiPlusFredholm a ∧ IsSemiMinusFredholm a := by
  constructor
  · rintro ⟨⟨u, v, huv, hvu⟩, hua⟩
    obtain ⟨b, hb⟩ := TwoSidedIdeal.Quotient.mk_surjective (socleTwoSided A) v
    have hbu : TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) b = v := by
      simpa [TwoSidedIdeal.Quotient.coe_mkRingHom] using hb
    have hua' : TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) a = u := hua.symm
    refine ⟨⟨b, ?_⟩, ⟨b, ?_⟩⟩
    · rw [map_mul, hua', hbu, hvu]
    · rw [map_mul, hua', hbu, huv]
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    set q := TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A)
    have hbc : q b = q c := calc
      q b = q b * 1 := (mul_one _).symm
      _ = q b * (q a * q c) := by rw [← map_mul, hc]
      _ = (q b * q a) * q c := (mul_assoc _ _ _).symm
      _ = 1 * q c := by rw [← map_mul, hb]
      _ = q c := one_mul _
    refine ⟨⟨q a, q b, ?_, ?_⟩, rfl⟩
    · rw [hbc, ← map_mul]; exact hc
    · rw [← map_mul]; exact hb

/-- An element `1 - p` with `p ∈ socle` is Fredholm. -/
theorem isFredholmElem_one_sub_of_mem_socle {p : A} (hp : p ∈ TauCeti.socle A A) :
    IsFredholmElem (1 - p) := by
  have h1 : TwoSidedIdeal.Quotient.mkRingHom (socleTwoSided A) (1 - p) = 1 := by
    rw [map_sub, map_one, TwoSidedIdeal.Quotient.coe_mkRingHom,
      (TwoSidedIdeal.Quotient.eq_zero_iff_mem).mpr (mem_socleTwoSided_iff.mpr hp), sub_zero]
  rw [IsFredholmElem, h1]
  exact isUnit_one

end PreliminaryDefs

section SemiprimeSocle

/-- Opposite of a semiprime ring is semiprime. -/
theorem isSemiprimeRing_mulOpposite (A : Type*) [Ring A] [IsSemiprimeRing A] :
    IsSemiprimeRing Aᵐᵒᵖ := by
  rw [isSemiprimeRing_iff_forall_mul_mul_eq_zero]
  intro a ha
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_zero]
  refine (isSemiprimeRing_iff_forall_mul_mul_eq_zero).mp ‹_› a.unop fun r ↦ ?_
  have h := congrArg MulOpposite.unop (ha (MulOpposite.op r))
  simpa [mul_assoc] using h

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

/-- **Brauer's Lemma** (semiprime case): every minimal left ideal `m` is generated by a nonzero
idempotent `e`, i.e., `m = Ideal.span {e}`. -/
theorem exists_isIdempotentElem_of_isSimpleModule_ideal {m : Ideal A}
    (hm : IsSimpleModule A m) :
    ∃ e : A, IsIdempotentElem e ∧ e ≠ 0 ∧ m = Ideal.span {e} := by
  have : Nontrivial m := IsSimpleModule.nontrivial A m
  obtain ⟨⟨x, hx_mem⟩, hx0_sub⟩ := exists_ne (0 : m)
  have hx0 : x ≠ 0 := fun h ↦ hx0_sub (Subtype.ext h)
  obtain ⟨r, hr⟩ : ∃ r : A, x * r * x ≠ 0 := by
    by_contra h
    push Not at h
    exact hx0 ((isSemiprimeRing_iff_forall_mul_mul_eq_zero).mp ‹_› x h)
  let y : A := r * x
  have hy_mem : y ∈ m := m.mul_mem_left r hx_mem
  have hy0 : y ≠ 0 := fun h ↦ hr (by rw [mul_assoc, show r * x = y from rfl, h, mul_zero])
  let φ : m →ₗ[A] m :=
    { toFun := fun z ↦ ⟨(z : A) * y, m.mul_mem_left (z : A) hy_mem⟩
      map_add' := fun u v ↦ Subtype.ext (add_mul (u : A) (v : A) y)
      map_smul' := fun c u ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  have hφ0 : φ ≠ 0 := by
    intro h
    have hfx : (φ ⟨x, hx_mem⟩ : A) = 0 := congrArg Subtype.val (DFunLike.congr_fun h ⟨x, hx_mem⟩)
    exact hr (by simpa [φ, y, mul_assoc] using hfx)
  have hbij : Function.Bijective φ := LinearMap.bijective_of_ne_zero hφ0
  obtain ⟨⟨e, he_mem⟩, he_eq⟩ := hbij.2 ⟨y, hy_mem⟩
  have hey : e * y = y := congrArg Subtype.val he_eq
  have hidemp_sub : φ ⟨e * e - e, m.sub_mem (m.mul_mem_left e he_mem) he_mem⟩ = 0 := by
    apply Subtype.ext
    change (e * e - e) * y = 0
    rw [sub_mul, mul_assoc, hey, hey, sub_self]
  have he_sub0 : e * e - e = 0 :=
    congrArg Subtype.val (hbij.1 (hidemp_sub.trans (map_zero φ).symm))
  have hidemp : IsIdempotentElem e := sub_eq_zero.mp he_sub0
  have he0 : e ≠ 0 := fun h ↦ hy0 (by rw [← hey, h, zero_mul])
  have hle : Ideal.span {e} ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)
  have hbot : (Ideal.span {e} : Ideal A) ≠ ⊥ := fun h ↦
    he0 (Ideal.mem_span_singleton_self e |> fun hmem ↦ by rwa [h] at hmem)
  have hEq : Ideal.span {e} = m := by
    have hat := (isSimpleModule_iff_isAtom).mp hm
    exact (hat.le_iff_eq hbot).mp hle
  exact ⟨e, hidemp, he0, hEq.symm⟩

/-- Every minimal left ideal generated by an idempotent `e` gives a minimal right ideal `e A`.
-/
theorem isSimpleModule_rightSpan_of_isSimpleModule_span {e : A} (he : IsIdempotentElem e)
    (hm : IsSimpleModule A (Ideal.span {e} : Ideal A)) :
    IsSimpleModule Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {e} : Submodule Aᵐᵒᵖ A) := by
  have : Nontrivial (Ideal.span {e} : Ideal A) :=
    IsSimpleModule.nontrivial A (Ideal.span {e} : Ideal A)
  have he0 : e ≠ 0 := by
    intro h0
    have hbot : (Ideal.span {e} : Ideal A) = ⊥ := by rw [h0, Ideal.span_singleton_eq_bot]
    exact absurd (by rw [hbot]; infer_instance : Subsingleton (Ideal.span {e} : Ideal A))
      (not_subsingleton (Ideal.span {e} : Ideal A))
  have hleft_inv : ∀ y : he.Corner, y ≠ 0 → ∃ v : he.Corner, v * y = 1 := by
    intro y hy0
    let φ : (Ideal.span {e} : Ideal A) →ₗ[A] (Ideal.span {e} : Ideal A) :=
      { toFun := fun z ↦ ⟨(z : A) * y.1,
          (mem_span_singleton_iff_of_idemp he).mpr (by rw [mul_assoc, he.corner_val_mul y])⟩
        map_add' := fun u v ↦ Subtype.ext (add_mul (u : A) (v : A) y.1)
        map_smul' := fun c u ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
    have hφ0 : φ ≠ 0 := by
      intro h
      have hfe := congrArg Subtype.val
        (DFunLike.congr_fun h ⟨e, Ideal.mem_span_singleton_self e⟩)
      apply hy0; apply Subtype.ext
      simpa [φ, he.mul_corner_val y] using hfe
    have hsurj : Function.Surjective φ := LinearMap.surjective_of_ne_zero hφ0
    obtain ⟨⟨b, _⟩, hby⟩ := hsurj ⟨e, Ideal.mem_span_singleton_self e⟩
    refine ⟨he.compress b, Subtype.ext ?_⟩
    have hby' : b * y.1 = e := congrArg Subtype.val hby
    calc (he.compress b * y).1
        = (he.compress b).1 * y.1 := IsIdempotentElem.Corner.val_mul _ _
      _ = (e * b * e) * y.1 := by rw [IsIdempotentElem.val_compress]
      _ = e * (b * (e * y.1)) := by simp only [mul_assoc]
      _ = e * (b * y.1) := by rw [he.mul_corner_val y]
      _ = e * e := by rw [hby']
      _ = e := he.eq
      _ = (1 : he.Corner).1 := (IsIdempotentElem.Corner.val_one).symm
  have hright_inv : ∀ y : he.Corner, y ≠ 0 → ∃ w : he.Corner, y * w = 1 := by
    intro y hy0
    obtain ⟨v, hvy⟩ := hleft_inv y hy0
    have hv0 : v ≠ 0 := fun hv ↦ by
      rw [hv, zero_mul] at hvy
      have h10 : (1 : he.Corner) ≠ 0 := fun h ↦
        he0 (by simpa [IsIdempotentElem.Corner.val_one] using congrArg Subtype.val h)
      exact h10 hvy.symm
    obtain ⟨u, huv⟩ := hleft_inv v hv0
    refine ⟨v, ?_⟩
    calc y * v = 1 * (y * v) := (one_mul _).symm
      _ = (u * v) * (y * v) := by rw [huv]
      _ = u * (v * y) * v := by simp only [mul_assoc]
      _ = u * 1 * v := by rw [hvy]
      _ = 1 := by rw [mul_one, huv]
  have hnt : Nontrivial (Submodule.span Aᵐᵒᵖ {e} : Submodule Aᵐᵒᵖ A) := by
    refine ⟨⟨⟨e, Submodule.subset_span rfl⟩, ⟨0, Submodule.zero_mem _⟩, ?_⟩⟩
    intro h; exact he0 (congrArg Subtype.val h)
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨hnt, fun ⟨x, hx⟩ hx0 ↦ ?_⟩
  have hx_ne : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
  have hex : e * x = x := (mem_rightSpan_singleton_iff_of_idemp he).mp hx
  obtain ⟨r, hr⟩ : ∃ r : A, x * r * x ≠ 0 := by
    by_contra h; push Not at h
    exact hx_ne ((isSemiprimeRing_iff_forall_mul_mul_eq_zero).mp ‹_› x h)
  have hre_ne : x * r * e ≠ 0 := by
    intro h0
    apply hr
    calc x * r * x = x * r * (e * x) := by rw [hex]
      _ = (x * r * e) * x := by rw [mul_assoc (x * r) e x]
      _ = 0 := by rw [h0, zero_mul]
  let y : he.Corner := he.compress (x * r)
  have hy_val : y.1 = x * r * e := by
    rw [IsIdempotentElem.val_compress, ← mul_assoc e x r, hex]
  have hy_ne : y ≠ 0 := fun hy ↦ hre_ne (by
    have h0 : y.1 = 0 := congrArg Subtype.val hy
    rwa [← hy_val])
  obtain ⟨w, hyw⟩ := hright_inv y hy_ne
  have hxrw : x * (r * e * w.1) = e := by
    have hval := congrArg Subtype.val hyw
    change y.1 * w.1 = e at hval
    rw [hy_val] at hval
    simpa [mul_assoc] using hval
  intro ⟨z, hz⟩
  rcases mem_rightSpan_singleton_iff.mp hz with ⟨s, rfl⟩
  refine ⟨MulOpposite.op (r * e * w.1 * s), Subtype.ext ?_⟩
  change MulOpposite.op (r * e * w.1 * s) • x = e * s
  rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  calc x * (r * e * w.1 * s) = (x * (r * e * w.1)) * s := by simp only [mul_assoc]
    _ = e * s := by rw [hxrw]

private theorem socle_subset_rightSocle (B : Type*) [Ring B] [IsSemiprimeRing B] :
    (TauCeti.socle B B : Set B) ⊆ (TauCeti.socle Bᵐᵒᵖ B : Set B) := by
  let rightSocAsLeft : Ideal B :=
    { carrier := (TauCeti.socle Bᵐᵒᵖ B : Set B)
      add_mem' := (TauCeti.socle Bᵐᵒᵖ B).add_mem
      zero_mem' := (TauCeti.socle Bᵐᵒᵖ B).zero_mem
      smul_mem' := fun r b hb ↦ by
        change r * b ∈ TauCeti.socle Bᵐᵒᵖ B
        have hmap := TauCeti.socle_map_equiv (opRightEquiv B)
        have hb_op : MulOpposite.op b ∈ TauCeti.socle Bᵐᵒᵖ Bᵐᵒᵖ := by
          rw [← hmap]; exact Submodule.mem_map.mpr ⟨b, hb, rfl⟩
        have hmul_op : MulOpposite.op (r * b) ∈ TauCeti.socle Bᵐᵒᵖ Bᵐᵒᵖ := by
          rw [MulOpposite.op_mul]
          exact (isTwoSided_socle Bᵐᵒᵖ).mul_mem_of_left (MulOpposite.op r) hb_op
        rw [← hmap, Submodule.mem_map] at hmul_op
        rcases hmul_op with ⟨y, hy, hy_eq⟩
        rwa [← MulOpposite.op_injective hy_eq] }
  have hsub : TauCeti.socle B B ≤ rightSocAsLeft := by
    refine TauCeti.socle_le fun m hm ↦ ?_
    obtain ⟨e, he, _, rfl⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hm
    have hsimpR : IsSimpleModule Bᵐᵒᵖ (Submodule.span Bᵐᵒᵖ {e} : Submodule Bᵐᵒᵖ B) :=
      isSimpleModule_rightSpan_of_isSimpleModule_span he hm
    have he_mem : e ∈ TauCeti.socle Bᵐᵒᵖ B :=
      TauCeti.le_socle hsimpR (Submodule.subset_span rfl)
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)
  exact hsub

/-- In a semiprime ring, `TauCeti.socle A A` coincides with `TauCeti.socle Aᵐᵒᵖ A` (left and
right socles agree). -/
theorem mem_socle_iff_mem_rightSocle {x : A} :
    x ∈ TauCeti.socle A A ↔ x ∈ TauCeti.socle Aᵐᵒᵖ A := by
  refine ⟨fun hx ↦ socle_subset_rightSocle A hx, fun hx ↦ ?_⟩
  let leftSocAsRight : Submodule Aᵐᵒᵖ A :=
    { carrier := (TauCeti.socle A A : Set A)
      add_mem' := (TauCeti.socle A A).add_mem
      zero_mem' := (TauCeti.socle A A).zero_mem
      smul_mem' := fun r b hb ↦ by
        change r • b ∈ TauCeti.socle A A
        rw [MulOpposite.smul_eq_mul_unop]
        exact (isTwoSided_socle A).mul_mem_of_left r.unop hb }
  have hsub : TauCeti.socle Aᵐᵒᵖ A ≤ leftSocAsRight := by
    refine TauCeti.socle_le fun m hm ↦ ?_
    have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
    let eOp := opRightEquiv A
    let m' : Ideal Aᵐᵒᵖ := m.map eOp.toLinearMap
    have hm' : IsSimpleModule Aᵐᵒᵖ m' :=
      (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap m)).mp hm
    obtain ⟨eop, heop, _, hm'eq⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hm'
    have hsimp_opop :
        IsSimpleModule (Aᵐᵒᵖ)ᵐᵒᵖ
          (Submodule.span (Aᵐᵒᵖ)ᵐᵒᵖ {eop} : Submodule (Aᵐᵒᵖ)ᵐᵒᵖ Aᵐᵒᵖ) :=
      isSimpleModule_rightSpan_of_isSimpleModule_span heop (hm'eq ▸ hm')
    let e := eop.unop
    let σ : (Aᵐᵒᵖ)ᵐᵒᵖ ≃+* A :=
      { toFun := fun z ↦ z.unop.unop
        invFun := fun a ↦ MulOpposite.op (MulOpposite.op a)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let l :
        (Submodule.span (Aᵐᵒᵖ)ᵐᵒᵖ {eop} : Submodule (Aᵐᵒᵖ)ᵐᵒᵖ Aᵐᵒᵖ) →ₛₗ[(σ : (Aᵐᵒᵖ)ᵐᵒᵖ →+* A)]
          (Ideal.span {e} : Ideal A) :=
      { toFun := fun z ↦ ⟨(z : Aᵐᵒᵖ).unop, by
          rcases mem_rightSpan_singleton_iff.mp z.2 with ⟨r, hr⟩
          rw [mem_ideal_span_singleton_iff]
          exact ⟨r.unop, by simpa [e] using congrArg MulOpposite.unop hr⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext rfl
        map_smul' := fun r z ↦ Subtype.ext (by
          change (r • (z : Aᵐᵒᵖ)).unop = σ r • (z : Aᵐᵒᵖ).unop
          rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, smul_eq_mul]
          rfl) }
    have hl_bij : Function.Bijective l := by
      refine ⟨fun u v huv ↦ Subtype.ext (MulOpposite.unop_injective (congrArg Subtype.val huv)),
        fun ⟨y, hy⟩ ↦ ?_⟩
      rcases mem_ideal_span_singleton_iff.mp hy with ⟨r, rfl⟩
      refine ⟨⟨MulOpposite.op (r * e), ?_⟩, Subtype.ext rfl⟩
      rw [mem_rightSpan_singleton_iff]
      refine ⟨MulOpposite.op r, ?_⟩
      simp [e, MulOpposite.op_mul]
    have hsimpL : IsSimpleModule A (Ideal.span {e} : Ideal A) :=
      (LinearMap.isSimpleModule_iff_of_bijective l hl_bij).mp hsimp_opop
    have he_mem : e ∈ leftSocAsRight := TauCeti.le_socle hsimpL (Ideal.mem_span_singleton_self e)
    have hm_eq : m = Submodule.span Aᵐᵒᵖ {e} := by
      ext z
      have hz : z ∈ m ↔ MulOpposite.op z ∈ m' := by simp [m', eOp]
      rw [hz, hm'eq, mem_ideal_span_singleton_iff, mem_rightSpan_singleton_iff]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r.unop, by simpa [e] using congrArg MulOpposite.unop hr⟩
      · rintro ⟨r, rfl⟩
        exact ⟨MulOpposite.op r, by simp [e, MulOpposite.op_mul]⟩
    rw [hm_eq]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_mem)
  exact hsub hx

/-- **Barnes (1968), Theorem 2.2** (`soc_idmp`, inductive step): adjoining a minimal left ideal to
`Ideal.span {q}` with `q` idempotent in the socle yields `Ideal.span {p}` for an idempotent `p` in
the socle. -/
theorem exists_idempotent_sup_simple_of_idempotent {q : A} (hq_soc : q ∈ TauCeti.socle A A)
    (hq : IsIdempotentElem q) {m : Ideal A} (hm : IsSimpleModule A m) :
    ∃ p ∈ TauCeti.socle A A, IsIdempotentElem p ∧ Ideal.span {q} ⊔ m = Ideal.span {p} := by
  by_cases hmq : m ≤ Ideal.span {q}
  · exact ⟨q, hq_soc, hq, sup_of_le_left hmq⟩
  · have hinf : m ⊓ Ideal.span {q} = ⊥ := by
      have hat := (isSimpleModule_iff_isAtom).mp hm
      exact hat.le_iff.mp inf_le_left |>.resolve_right fun h ↦ hmq (h ▸ inf_le_right)
    let ψ : m →ₗ[A] A :=
      { toFun := fun x ↦ (x : A) * (1 - q)
        map_add' := fun u v ↦ add_mul (u : A) (v : A) (1 - q)
        map_smul' := fun r u ↦ by simp [smul_eq_mul, mul_assoc] }
    have hψ_inj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro ⟨x, hx⟩ h0
      have hx1 : x * (1 - q) = 0 := h0
      have hxq : x * q = x := by
        have := sub_eq_zero.mp (by simpa [mul_sub, mul_one] using hx1)
        exact this.symm
      have hx_span : x ∈ (Ideal.span {q} : Ideal A) :=
        (mem_span_singleton_iff_of_idemp hq).mpr hxq
      have hx_bot : x ∈ (m ⊓ Ideal.span {q} : Ideal A) := ⟨hx, hx_span⟩
      rw [hinf, Ideal.mem_bot] at hx_bot
      exact Subtype.ext hx_bot
    let m' : Ideal A := LinearMap.range ψ
    have hm' : IsSimpleModule A m' :=
      (LinearEquiv.isSimpleModule_iff (LinearEquiv.ofInjective ψ hψ_inj)).mp hm
    obtain ⟨e, he, _, hm'eq⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hm'
    have he_soc : e ∈ TauCeti.socle A A :=
      TauCeti.le_socle (hm'eq ▸ hm') (Ideal.mem_span_singleton_self e)
    have heq0 : e * q = 0 := by
      have he_mem : e ∈ m' := by rw [hm'eq]; exact Ideal.mem_span_singleton_self e
      rcases he_mem with ⟨⟨x, _⟩, hx_eq⟩
      change x * (1 - q) = e at hx_eq
      rw [← hx_eq, mul_assoc, sub_mul, one_mul, hq.eq, sub_self, mul_zero]
    let p : A := q + e - q * e
    have hp_soc : p ∈ TauCeti.socle A A := by
      refine (TauCeti.socle A A).sub_mem ((TauCeti.socle A A).add_mem hq_soc he_soc) ?_
      exact (TauCeti.socle A A).smul_mem q he_soc
    have hp_id : IsIdempotentElem p := by
      change p * p = p
      calc p * p = (q + e - q * e) * (q + e - q * e) := rfl
        _ = q * q + q * e - q * q * e + (e * q + e * e - e * q * e) -
              (q * e * q + q * e * e - q * e * q * e) := by noncomm_ring
        _ = q + q * e - q * e + (0 + e - 0) - (0 + q * e - 0) := by
              simp only [hq.eq, he.eq, mul_assoc, heq0, mul_zero, zero_mul]
        _ = q + e - q * e := by abel
    have hqp : q * p = q := by
      calc q * p = q * (q + e - q * e) := rfl
        _ = q * q + q * e - q * q * e := by noncomm_ring
        _ = q := by rw [hq.eq]; abel
    have hep : e * p = e := by
      calc e * p = e * (q + e - q * e) := rfl
        _ = e * q + e * e - (e * q) * e := by noncomm_ring
        _ = e := by rw [heq0, he.eq, zero_mul, zero_add, sub_zero]
    refine ⟨p, hp_soc, hp_id, le_antisymm (sup_le ?_ ?_) ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_span_singleton_iff_of_idemp hp_id]
      exact hqp
    · intro x hx
      have hx1q : x * (1 - q) ∈ m' := ⟨⟨x, hx⟩, rfl⟩
      rw [hm'eq, mem_span_singleton_iff_of_idemp he] at hx1q
      rw [mem_span_singleton_iff_of_idemp hp_id]
      calc x * p = (x * (1 - q) + x * q) * p := by noncomm_ring
        _ = (x * (1 - q)) * p + (x * q) * p := add_mul _ _ p
        _ = ((x * (1 - q)) * e) * p + x * (q * p) := by rw [hx1q, mul_assoc x q p]
        _ = (x * (1 - q)) * (e * p) + x * q := by rw [mul_assoc _ e p, hqp]
        _ = x * (1 - q) + x * q := by rw [hep, hx1q]
        _ = x := by noncomm_ring
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have he_mem : e ∈ (Ideal.span {q} ⊔ m : Ideal A) := by
        have hm'_mem : e ∈ m' := by rw [hm'eq]; exact Ideal.mem_span_singleton_self e
        rcases hm'_mem with ⟨⟨x, hx⟩, hx_eq⟩
        change x * (1 - q) = e at hx_eq
        rw [← hx_eq, mul_sub, mul_one]
        exact Ideal.sub_mem _ (Ideal.mem_sup_right hx)
          (Ideal.mem_sup_left (mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩))
      exact Ideal.sub_mem _
        (Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self q)) he_mem)
        (Ideal.mul_mem_left _ q he_mem)

private theorem iSup_fin_succ {α : Type*} [CompleteLattice α] {k : ℕ} (f : Fin (k + 1) → α) :
    (⨆ i, f i) = (⨆ i : Fin k, f i.castSucc) ⊔ f (Fin.last k) := by
  refine le_antisymm (iSup_le (Fin.lastCases le_sup_right fun i ↦
    le_trans (le_iSup (fun j : Fin k ↦ f j.castSucc) i) le_sup_left)) ?_
  exact sup_le (iSup_le fun i ↦ le_iSup f i.castSucc) (le_iSup f (Fin.last k))

/-- Every left ideal `F` of finite order in a semiprime ring `A` is generated by an idempotent
`p ∈ TauCeti.socle A A` (Barnes 1968, Theorem 2.2). -/
theorem exists_idempotent_span_eq_of_isFiniteOrder {F : Ideal A} (hF : IsFiniteOrder F) :
    ∃ p ∈ TauCeti.socle A A, IsIdempotentElem p ∧ Ideal.span {p} = F := by
  rcases hF with ⟨k, m, hm, rfl⟩
  induction k with
  | zero =>
    refine ⟨0, (TauCeti.socle A A).zero_mem, IsIdempotentElem.zero, ?_⟩
    rw [iSup_of_empty]
    exact Submodule.span_singleton_eq_bot.mpr rfl
  | succ k ih =>
    let m' : Fin k → Ideal A := fun i ↦ m i.castSucc
    have hm' : ∀ i, IsSimpleModule A (m' i) := fun i ↦ hm i.castSucc
    obtain ⟨q, hq_soc, hq_id, hq_eq⟩ := ih m' hm'
    obtain ⟨p, hp_soc, hp_id, hp_eq⟩ :=
      exists_idempotent_sup_simple_of_idempotent hq_soc hq_id (hm (Fin.last k))
    refine ⟨p, hp_soc, hp_id, ?_⟩
    rw [← hp_eq, hq_eq, iSup_fin_succ]

/-- Every right ideal `R` of finite order in a semiprime ring `A` is generated by an idempotent
`p ∈ TauCeti.socle A A` (Barnes 1968, Theorem 2.2). -/
theorem exists_idempotent_rightSpan_eq_of_isRightFiniteOrder {R : Submodule Aᵐᵒᵖ A}
    (hR : IsRightFiniteOrder R) :
    ∃ p ∈ TauCeti.socle A A, IsIdempotentElem p ∧ Submodule.span Aᵐᵒᵖ {p} = R := by
  have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
  rcases hR with ⟨k, m, hm, rfl⟩
  let eOp := opRightEquiv A
  let mOp : Fin k → Ideal Aᵐᵒᵖ := fun i ↦ (m i).map eOp.toLinearMap
  have hmOp : ∀ i, IsSimpleModule Aᵐᵒᵖ (mOp i) := fun i ↦
    (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap (m i))).mp (hm i)
  obtain ⟨pop, hpop_soc, hpop_id, hpop_eq⟩ :=
    exists_idempotent_span_eq_of_isFiniteOrder (A := Aᵐᵒᵖ) ⟨k, mOp, hmOp, rfl⟩
  let p : A := pop.unop
  have hp_id : IsIdempotentElem p := by
    simpa [IsIdempotentElem, p] using congrArg MulOpposite.unop hpop_id.eq
  have hp_soc : p ∈ TauCeti.socle A A := by
    rw [mem_socle_iff_mem_rightSocle]
    have hmap := TauCeti.socle_map_equiv eOp
    rw [← hmap, Submodule.mem_map] at hpop_soc
    rcases hpop_soc with ⟨y, hy, hy_eq⟩
    simpa [p, eOp, ← hy_eq] using hy
  refine ⟨p, hp_soc, hp_id, ?_⟩
  apply Submodule.ext
  intro x
  have h1 : x ∈ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) ↔
      MulOpposite.op x ∈ (Ideal.span {pop} : Ideal Aᵐᵒᵖ) := by
    rw [mem_rightSpan_singleton_iff, mem_ideal_span_singleton_iff]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨MulOpposite.op r, by simp [p, ← hr, MulOpposite.op_mul]⟩,
      fun ⟨r, hr⟩ ↦ ⟨r.unop, by simpa [p] using congrArg MulOpposite.unop hr⟩⟩
  rw [h1, hpop_eq]
  simp only [mOp, ← Submodule.map_iSup]
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.mem_map_of_mem h⟩
  rcases Submodule.mem_map.mp h with ⟨y, hy, hy_eq⟩
  rwa [← MulOpposite.op_injective hy_eq]

/-- Every right ideal contained in `TauCeti.socle A A` that is finitely generated as an
`Aᵐᵒᵖ`-submodule has right finite order. -/
theorem isRightFiniteOrder_of_le_socle_of_fg {R : Submodule Aᵐᵒᵖ A}
    (hR : ∀ x ∈ R, x ∈ TauCeti.socle A A) (hfg : R.FG) : IsRightFiniteOrder R := by
  have hR' : R ≤ TauCeti.socle Aᵐᵒᵖ A := fun x hx ↦
    mem_socle_iff_mem_rightSocle.mp (hR x hx)
  have : IsSemisimpleModule Aᵐᵒᵖ R := TauCeti.le_socle_iff_isSemisimpleModule.mp hR'
  have hfin : Module.Finite Aᵐᵒᵖ R := Module.Finite.iff_fg.mpr hfg
  obtain ⟨s, hs_fin, _, hs_sup, hs_simp⟩ :=
    ((IsSemisimpleModule.finite_tfae (R := Aᵐᵒᵖ) (M := R)).out 1 5).mp hfin
  have : Fintype s := hs_fin.fintype
  let f : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i ↦ (f i).1.map R.subtype, fun i ↦ ?_, ?_⟩
  · exact (LinearEquiv.isSimpleModule_iff (Submodule.equivMapOfInjective R.subtype
      R.injective_subtype (f i).1)).mp (hs_simp _ (f i).2)
  · apply le_antisymm
    · intro x hx
      have hx_top : (⟨x, hx⟩ : R) ∈ (⊤ : Submodule Aᵐᵒᵖ R) := trivial
      rw [← hs_sup, sSup_eq_iSup'] at hx_top
      change (⟨x, hx⟩ : R) ∈ ⨆ m : s, m.1 at hx_top
      rw [← f.iSup_comp] at hx_top
      have hmap : R.subtype ⟨x, hx⟩ ∈ (⨆ i, (f i).1).map R.subtype :=
        Submodule.mem_map_of_mem hx_top
      rwa [Submodule.map_iSup, Submodule.coe_subtype] at hmap
    · exact iSup_le fun i _ hx ↦ by rcases hx with ⟨y, _, rfl⟩; exact y.2

/-- **Barnes (1969), Theorem 2.3**: if `a` is semi⁺-Fredholm in a semiprime ring `A`, there exists
an idempotent `q ∈ TauCeti.socle A A` such that `Ideal.span {a} = Ideal.span {1 - q}`. -/
theorem exists_idempotent_span_one_sub_of_isSemiPlusFredholm {a : A}
    (ha : IsSemiPlusFredholm a) :
    ∃ q ∈ TauCeti.socle A A, IsIdempotentElem q ∧ Ideal.span {a} = Ideal.span {1 - q} := by
  rw [isSemiPlusFredholm_iff] at ha
  rcases ha with ⟨b, hs⟩
  set s : A := 1 - b * a
  have hsR : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {s} : Submodule Aᵐᵒᵖ A) := by
    refine isRightFiniteOrder_of_le_socle_of_fg (fun x hx ↦ ?_) (Submodule.fg_span_singleton s)
    rcases mem_rightSpan_singleton_iff.mp hx with ⟨r, rfl⟩
    exact (isTwoSided_socle A).mul_mem_of_left r hs
  obtain ⟨q₀, hq₀_soc, hq₀_id, hq₀_eq⟩ := exists_idempotent_rightSpan_eq_of_isRightFiniteOrder hsR
  have hq₀s : q₀ * s = s := by
    rw [← mem_rightSpan_singleton_iff_of_idemp hq₀_id, hq₀_eq]
    exact Submodule.subset_span rfl
  have h1q₀_mem : 1 - q₀ ∈ (Ideal.span {a} : Ideal A) := by
    rw [mem_ideal_span_singleton_iff]
    refine ⟨(1 - q₀) * b, ?_⟩
    calc ((1 - q₀) * b) * a = (1 - q₀) * (b * a) := mul_assoc _ _ _
      _ = (1 - q₀) * (1 - s) := by simp [s]
      _ = (1 - q₀) - (1 - q₀) * s := by rw [mul_sub, mul_one]
      _ = 1 - q₀ := by rw [sub_mul, one_mul, hq₀s, sub_self, sub_zero]
  let L' : Ideal A := Ideal.span {a} ⊓ Ideal.span {q₀}
  have hL'_le_soc : L' ≤ TauCeti.socle A A :=
    inf_le_right.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq₀_soc))
  have hq₀_fin : Module.Finite A (Ideal.span {q₀} : Ideal A) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton q₀)
  have : IsSemisimpleModule A (Ideal.span {q₀} : Ideal A) :=
    TauCeti.le_socle_iff_isSemisimpleModule.mp
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq₀_soc))
  have : IsNoetherian A (Ideal.span {q₀} : Ideal A) :=
    ((IsSemisimpleModule.finite_tfae (R := A) (M := (Ideal.span {q₀} : Ideal A))).out 1 2).mp
      hq₀_fin
  have hL'_fg : L'.FG := by
    let Q : Submodule A A := (Ideal.span {q₀} : Ideal A)
    let sub : Submodule A Q := Submodule.comap Q.subtype L'
    have hsub_fg : sub.FG := IsNoetherian.noetherian sub
    have hmap : sub.map Q.subtype = L' := by
      rw [Submodule.map_comap_subtype]
      exact inf_of_le_right inf_le_right
    rw [← hmap]
    exact hsub_fg.map _
  obtain ⟨p'₀, _, hp'₀_id, hp'₀_eq⟩ :=
    exists_idempotent_span_eq_of_isFiniteOrder (isFiniteOrder_of_le_socle_of_fg hL'_le_soc hL'_fg)
  have hp'₀_q₀ : p'₀ * q₀ = p'₀ := by
    rw [← mem_span_singleton_iff_of_idemp hq₀_id]
    exact (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀).2
  let p' : A := q₀ * p'₀
  have hp'_id : IsIdempotentElem p' := by
    change (q₀ * p'₀) * (q₀ * p'₀) = q₀ * p'₀
    calc (q₀ * p'₀) * (q₀ * p'₀) = q₀ * (p'₀ * q₀) * p'₀ := by noncomm_ring
      _ = q₀ * p'₀ * p'₀ := by rw [hp'₀_q₀]
      _ = q₀ * (p'₀ * p'₀) := mul_assoc _ _ _
      _ = q₀ * p'₀ := by rw [hp'₀_id.eq]
  have hqp' : q₀ * p' = p' := by
    change q₀ * (q₀ * p'₀) = q₀ * p'₀; rw [← mul_assoc, hq₀_id.eq]
  have hp'q : p' * q₀ = p' := by
    change (q₀ * p'₀) * q₀ = q₀ * p'₀; rw [mul_assoc, hp'₀_q₀]
  have hp'_eq : (Ideal.span {p'} : Ideal A) = L' := by
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact L'.mul_mem_left q₀ (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀)
    · rw [← hp'₀_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        mem_span_singleton_iff_of_idemp hp'_id]
      change p'₀ * (q₀ * p'₀) = p'₀
      rw [← mul_assoc, hp'₀_q₀, hp'₀_id.eq]
  let q : A := q₀ - p'
  have hq_soc : q ∈ TauCeti.socle A A :=
    (TauCeti.socle A A).sub_mem hq₀_soc ((TauCeti.socle A A).smul_mem q₀
      (hL'_le_soc (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀)))
  have hq_id : IsIdempotentElem q := by
    change (q₀ - p') * (q₀ - p') = q₀ - p'
    calc (q₀ - p') * (q₀ - p') = q₀ * q₀ - q₀ * p' - p' * q₀ + p' * p' := by noncomm_ring
      _ = q₀ - p' := by rw [hq₀_id.eq, hqp', hp'q, hp'_id.eq]; abel
  have hp'q_zero : p' * q = 0 := by
    change p' * (q₀ - p') = 0
    rw [mul_sub, hp'q, hp'_id.eq, sub_self]
  refine ⟨q, hq_soc, hq_id, le_antisymm ?_ ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_span_singleton_iff_of_idemp hq_id.one_sub]
    have haq_mem : a * q₀ ∈ L' := by
      refine ⟨?_, mem_ideal_span_singleton_iff.mpr ⟨a, rfl⟩⟩
      have ha1q : a * (1 - q₀) ∈ (Ideal.span {a} : Ideal A) := Ideal.mul_mem_left _ a h1q₀_mem
      have : a * q₀ = a - a * (1 - q₀) := by noncomm_ring
      rw [this]
      exact Ideal.sub_mem _ (Ideal.mem_span_singleton_self a) ha1q
    rw [← hp'_eq, mem_span_singleton_iff_of_idemp hp'_id] at haq_mem
    have haq : a * q = 0 := by
      calc a * q = a * (1 - q₀) * q + (a * q₀) * q := by noncomm_ring
        _ = a * ((1 - q₀) * (q₀ - p')) + ((a * q₀) * p') * q := by
              conv_lhs => rw [← haq_mem]
              dsimp only [q]; noncomm_ring
        _ = a * (q₀ - q₀ * q₀ - (p' - q₀ * p')) + 0 := by
              rw [mul_assoc (a * q₀) p' q, hp'q_zero, mul_zero]; noncomm_ring
        _ = 0 := by rw [hq₀_id.eq, hqp']; noncomm_ring
    rw [mul_sub, mul_one, haq, sub_zero]
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have hxq : 1 - q = (1 - q₀) + p' := by simp [q]; abel
    rw [hxq]
    exact Ideal.add_mem _ h1q₀_mem ((hp'_eq ▸ Ideal.mem_span_singleton_self p').1)

end SemiprimeSocle

end

end Papers.arxiv_2404_09224
