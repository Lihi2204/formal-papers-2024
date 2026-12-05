module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, William Cocke, Andrew
   Misseldine, Geetha Venkataraman, "Exponent-Critical Groups", arXiv:2401.07834,
   https://arxiv.org/abs/2401.07834, DOI: https://doi.org/10.1515/jgth-2024-0177. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.MinimalNonAbelian
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.CoprimeCritical
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2401_07834.Defs

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Section 3 Converse Lemmas: The Four Two-Prime Exponent-Critical Families

This module defines the four families of two-prime finite groups appearing in Theorem C of
Simon R. Blackburn, William Cocke, Andrew Misseldine, and Geetha Venkataraman,
*Exponent-Critical Groups* (`arXiv:2401.07834`), together with their structural properties and
the converse direction proving that every group in each family has no $p$-witness and is
therefore exponent-critical (Lemmas 3.1–3.4).

## Main declarations

* `Papers.arxiv_2401_07834.autRestrict`,
  `Papers.arxiv_2401_07834.autRestrict_def`,
  `Papers.arxiv_2401_07834.coe_autRestrict_apply`,
  `Papers.arxiv_2401_07834.autRestrict_eq_one_iff`.
* `Papers.arxiv_2401_07834.IsTwoPrimeFamilyI`,
  `Papers.arxiv_2401_07834.IsTwoPrimeFamilyII`,
  `Papers.arxiv_2401_07834.IsTwoPrimeFamilyIII`,
  `Papers.arxiv_2401_07834.IsTwoPrimeFamilyIV` (each with `_def` and `_iff` lemmas).
* `Papers.arxiv_2401_07834.frattini_eq_commutator_and_le_center_of_isSpecialPGroup`,
  `Papers.arxiv_2401_07834.isSpecialPGroup_dichotomy`,
  `Papers.arxiv_2401_07834.generator_action_of_isTwoPrimeFamilyIV`.
* `Papers.arxiv_2401_07834.no_pWitness_of_isTwoPrimeFamilyI`,
  `Papers.arxiv_2401_07834.isExponentCritical_of_isTwoPrimeFamilyI`.
* `Papers.arxiv_2401_07834.no_pWitness_of_isTwoPrimeFamilyII`,
  `Papers.arxiv_2401_07834.isExponentCritical_of_isTwoPrimeFamilyII`.
* `Papers.arxiv_2401_07834.no_pWitness_of_isTwoPrimeFamilyIII`,
  `Papers.arxiv_2401_07834.isExponentCritical_of_isTwoPrimeFamilyIII`.
* `Papers.arxiv_2401_07834.no_pWitness_of_isTwoPrimeFamilyIV`,
  `Papers.arxiv_2401_07834.isExponentCritical_of_isTwoPrimeFamilyIV`.

## Source correspondence

* `main.tex` (`arXiv:2401.07834`):
  * Theorem C families (i)–(iv) (lines 79–84): `IsTwoPrimeFamilyI`, `IsTwoPrimeFamilyII`,
    `IsTwoPrimeFamilyIII`, `IsTwoPrimeFamilyIV`, `isSpecialPGroup_dichotomy`,
    `generator_action_of_isTwoPrimeFamilyIV`.
  * Lemma 3.1 (`\label{lem:2primesconv_a}`, lines 166–170):
    `no_pWitness_of_isTwoPrimeFamilyI`, `isExponentCritical_of_isTwoPrimeFamilyI`.
  * Lemma 3.2 (`\label{lem:2primesconv_ba}`, lines 172–177):
    `no_pWitness_of_isTwoPrimeFamilyII`, `isExponentCritical_of_isTwoPrimeFamilyII`.
  * Lemma 3.3 (`\label{lem:2primesconv_bb}`, lines 179–189):
    `no_pWitness_of_isTwoPrimeFamilyIII`, `isExponentCritical_of_isTwoPrimeFamilyIII`.
  * Lemma 3.4 (`\label{lem:2primesconv_c}`, lines 191–202):
    `no_pWitness_of_isTwoPrimeFamilyIV`, `isExponentCritical_of_isTwoPrimeFamilyIV`.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2401_07834

open PaperLib
open scoped IsMulCommutative

/-! ### 1. Restriction of an Automorphism Action to an Invariant Subgroup -/

section AutRestrict

variable {Q A : Type*} [Group Q] [Group A]

/-- Restriction of an automorphism action `φ : A →* MulAut Q` to a `φ`-invariant subgroup `H`. -/
def autRestrict (φ : A →* MulAut Q) {H : Subgroup Q} (hH : H.IsAutInvariant φ) :
    A →* MulAut H where
  toFun a :=
    { toFun x := ⟨φ a x.1, hH.apply_mem a x.2⟩
      invFun x := ⟨(φ a).symm x.1, hH.symm_apply_mem a x.2⟩
      left_inv x := Subtype.ext ((φ a).symm_apply_apply x.1)
      right_inv x := Subtype.ext ((φ a).apply_symm_apply x.1)
      map_mul' x y := Subtype.ext (map_mul (φ a) x.1 y.1) }
  map_one' := MulEquiv.ext fun x ↦ Subtype.ext (by simp)
  map_mul' a b := MulEquiv.ext fun x ↦ Subtype.ext (by simp)

/-- Definitional formula for `autRestrict`. -/
theorem autRestrict_def (φ : A →* MulAut Q) {H : Subgroup Q} (hH : H.IsAutInvariant φ)
    (a : A) (x : H) :
    ((autRestrict φ hH a x : H) : Q) = φ a x.1 := (rfl)

/-- Coercion of `autRestrict φ hH a x` into the ambient group `Q`. -/
@[simp]
theorem coe_autRestrict_apply (φ : A →* MulAut Q) {H : Subgroup Q} (hH : H.IsAutInvariant φ)
    (a : A) (x : H) :
    ((autRestrict φ hH a x : H) : Q) = φ a x.1 := (rfl)

/-- Coercion of `(autRestrict φ hH a).symm x` into the ambient group `Q`. -/
@[simp]
theorem coe_autRestrict_symm_apply (φ : A →* MulAut Q) {H : Subgroup Q} (hH : H.IsAutInvariant φ)
    (a : A) (x : H) :
    (((autRestrict φ hH a).symm x : H) : Q) = (φ a).symm x.1 := (rfl)

/-- The restricted action `autRestrict φ hH` is trivial iff `H` is centralized by `φ`. -/
theorem autRestrict_eq_one_iff (φ : A →* MulAut Q) {H : Subgroup Q} (hH : H.IsAutInvariant φ) :
    autRestrict φ hH = 1 ↔ H.IsAutCentralized φ := by
  rw [Subgroup.isAutCentralized_iff]
  refine ⟨fun h a x hx ↦ ?_, fun h ↦ MonoidHom.ext fun a ↦ MulEquiv.ext fun x ↦ Subtype.ext ?_⟩
  · have hx' := congrArg Subtype.val (DFunLike.congr_fun (DFunLike.congr_fun h a) ⟨x, hx⟩)
    simpa only [coe_autRestrict_apply, MonoidHom.one_apply, MulAut.one_apply] using hx'
  · simpa only [coe_autRestrict_apply, MonoidHom.one_apply, MulAut.one_apply] using h a x.1 x.2

/-- A subgroup `K ≤ H` is invariant under `autRestrict φ hH` iff `K.map H.subtype` is
`φ`-invariant. -/
theorem isAutInvariant_autRestrict_iff (φ : A →* MulAut Q) {H : Subgroup Q}
    (hH : H.IsAutInvariant φ) {K : Subgroup H} :
    K.IsAutInvariant (autRestrict φ hH) ↔ (K.map H.subtype).IsAutInvariant φ := by
  rw [Subgroup.isAutInvariant_iff_forall_mem, Subgroup.isAutInvariant_iff_forall_mem]
  constructor
  · rintro hK a _ ⟨x, hxK, rfl⟩
    exact ⟨autRestrict φ hH a x, hK a x hxK, rfl⟩
  · intro hmap a x hxK
    obtain ⟨y, hyK, hyx⟩ := hmap a x.1 ⟨x, hxK, rfl⟩
    have hxy : autRestrict φ hH a x = y := Subtype.ext hyx.symm
    exact hxy ▸ hyK

end AutRestrict

/-! ### 2. Definitions of the Four Two-Prime Families -/

section FamilyDefs

/-- **Family (i)** of Theorem C: `G` is a direct product of a normal cyclic Sylow $p$-subgroup `P`
and a normal minimal non-abelian Sylow $q$-subgroup `Q`. -/
def IsTwoPrimeFamilyI (p q : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ (P : Sylow p G) (Q : Sylow q G),
    (P : Subgroup G).Normal ∧ (Q : Subgroup G).Normal ∧
    (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧
    IsCyclic P ∧ Group.IsMinimalNonAbelian Q

/-- Definitional expansion of `IsTwoPrimeFamilyI`. -/
theorem isTwoPrimeFamilyI_def (p q : ℕ) (G : Type*) [Group G] :
    IsTwoPrimeFamilyI p q G =
      (∃ (P : Sylow p G) (Q : Sylow q G),
        (P : Subgroup G).Normal ∧ (Q : Subgroup G).Normal ∧
        (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧
        IsCyclic P ∧ Group.IsMinimalNonAbelian Q) := (rfl)

/-- Unfolding equivalence for `IsTwoPrimeFamilyI`. -/
@[simp]
theorem isTwoPrimeFamilyI_iff {p q : ℕ} {G : Type*} [Group G] :
    IsTwoPrimeFamilyI p q G ↔
      ∃ (P : Sylow p G) (Q : Sylow q G),
        (P : Subgroup G).Normal ∧ (Q : Subgroup G).Normal ∧
        (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧
        IsCyclic P ∧ Group.IsMinimalNonAbelian Q := Iff.rfl

/-- **Family (ii)** of Theorem C: `G` is a non-abelian semidirect product of a normal abelian
Sylow $p$-subgroup `P` by a cyclic Sylow $q$-subgroup `Q`, where `P` is homocyclic of exponent
$p^m$ ($m > 0$, rank $k > 0$), $|G : \mathbf{C}_G(P)| = q$, and `Q` acts nontrivially and
irreducibly on $P / P^p$. -/
def IsTwoPrimeFamilyII (p q : ℕ) (G : Type*) [Group G] : Prop :=
  ¬ IsMulCommutative G ∧
    ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
      IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
      (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Nonempty (P ≃* (Fin k → Multiplicative (ZMod (p ^ m))))) ∧
      (Subgroup.centralizer (P : Set G)).index = q ∧
      (MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
        (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ≠ 1 ∧
      Subgroup.IsIrreducibleAutAction
        ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
          (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)))

/-- Definitional expansion of `IsTwoPrimeFamilyII`. -/
theorem isTwoPrimeFamilyII_def (p q : ℕ) (G : Type*) [Group G] :
    IsTwoPrimeFamilyII p q G =
      (¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
          IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
          (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Nonempty (P ≃* (Fin k → Multiplicative (ZMod (p ^ m))))) ∧
          (Subgroup.centralizer (P : Set G)).index = q ∧
          (MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
            (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ≠ 1 ∧
          Subgroup.IsIrreducibleAutAction
            ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
              (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)))) := (rfl)

/-- Unfolding equivalence for `IsTwoPrimeFamilyII`. -/
@[simp]
theorem isTwoPrimeFamilyII_iff {p q : ℕ} {G : Type*} [Group G] :
    IsTwoPrimeFamilyII p q G ↔
      ¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
          IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
          (∃ m k : ℕ, 0 < m ∧ 0 < k ∧ Nonempty (P ≃* (Fin k → Multiplicative (ZMod (p ^ m))))) ∧
          (Subgroup.centralizer (P : Set G)).index = q ∧
          (MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
            (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ≠ 1 ∧
          Subgroup.IsIrreducibleAutAction
            ((MulAut.mapQuotient ((⊤ : Subgroup P).agemo p 1)).comp
              (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))) := Iff.rfl

/-- **Family (iii)** of Theorem C: `G` is a non-abelian semidirect product of a normal abelian
Sylow $p$-subgroup `P` by a cyclic Sylow $q$-subgroup `Q`, $|G : \mathbf{C}_G(P)| = q$, and
$P = C \times A$ where $C$ is cyclic of order $p^m$ ($m > 1$) centralized by `Q` and $A$ is a
$Q$-invariant elementary abelian $p$-group on which `Q` acts nontrivially and irreducibly. -/
def IsTwoPrimeFamilyIII (p q : ℕ) (G : Type*) [Group G] : Prop :=
  ¬ IsMulCommutative G ∧
    ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
      IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
      (Subgroup.centralizer (P : Set G)).index = q ∧
      ∃ (C A : Subgroup P) (m : ℕ),
        1 < m ∧ C.IsComplement' A ∧ IsCyclic C ∧ Nat.card C = p ^ m ∧ (∀ a : A, a ^ p = 1) ∧
        C.IsAutCentralized (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ∧
        ∃ (hA : A.IsAutInvariant (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))),
          autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA ≠ 1 ∧
          Subgroup.IsIrreducibleAutAction
            (autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA)

/-- Definitional expansion of `IsTwoPrimeFamilyIII`. -/
theorem isTwoPrimeFamilyIII_def (p q : ℕ) (G : Type*) [Group G] :
    IsTwoPrimeFamilyIII p q G =
      (¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
          IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
          (Subgroup.centralizer (P : Set G)).index = q ∧
          ∃ (C A : Subgroup P) (m : ℕ),
            1 < m ∧ C.IsComplement' A ∧ IsCyclic C ∧ Nat.card C = p ^ m ∧ (∀ a : A, a ^ p = 1) ∧
            C.IsAutCentralized (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ∧
            ∃ (hA : A.IsAutInvariant (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))),
              autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA ≠ 1 ∧
              Subgroup.IsIrreducibleAutAction
                (autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA)) :=
  (rfl)

/-- Unfolding equivalence for `IsTwoPrimeFamilyIII`. -/
@[simp]
theorem isTwoPrimeFamilyIII_iff {p q : ℕ} {G : Type*} [Group G] :
    IsTwoPrimeFamilyIII p q G ↔
      ¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (P : Subgroup G).Normal),
          IsMulCommutative P ∧ (P : Subgroup G).IsComplement' (Q : Subgroup G) ∧ IsCyclic Q ∧
          (Subgroup.centralizer (P : Set G)).index = q ∧
          ∃ (C A : Subgroup P) (m : ℕ),
            1 < m ∧ C.IsComplement' A ∧ IsCyclic C ∧ Nat.card C = p ^ m ∧ (∀ a : A, a ^ p = 1) ∧
            C.IsAutCentralized (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) ∧
            ∃ (hA : A.IsAutInvariant (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G))),
              autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA ≠ 1 ∧
              Subgroup.IsIrreducibleAutAction
                (autRestrict (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) hA) :=
  Iff.rfl

/-- **Family (iv)** of Theorem C: `G` is a non-abelian semidirect product of a (unique) normal
Sylow $q$-subgroup `Q` by a non-normal cyclic Sylow $p$-subgroup `P`, where `Q` is a special
$q$-group, `P` centralizes `[Q, Q]`, and `P` acts irreducibly on $Q / [Q, Q]$. -/
def IsTwoPrimeFamilyIV (p q : ℕ) (G : Type*) [Group G] : Prop :=
  ¬ IsMulCommutative G ∧
    ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (Q : Subgroup G).Normal),
      ¬ (P : Subgroup G).Normal ∧ (Q : Subgroup G).IsComplement' (P : Subgroup G) ∧
      IsCyclic P ∧ IsSpecialPGroup q Q ∧
      (_root_.commutator Q).IsAutCentralized
        (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) ∧
      Subgroup.IsIrreducibleAutAction
        ((MulAut.mapQuotient (_root_.commutator Q)).comp
          (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)))

/-- Definitional expansion of `IsTwoPrimeFamilyIV`. -/
theorem isTwoPrimeFamilyIV_def (p q : ℕ) (G : Type*) [Group G] :
    IsTwoPrimeFamilyIV p q G =
      (¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (Q : Subgroup G).Normal),
          ¬ (P : Subgroup G).Normal ∧ (Q : Subgroup G).IsComplement' (P : Subgroup G) ∧
          IsCyclic P ∧ IsSpecialPGroup q Q ∧
          (_root_.commutator Q).IsAutCentralized
            (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) ∧
          Subgroup.IsIrreducibleAutAction
            ((MulAut.mapQuotient (_root_.commutator Q)).comp
              (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)))) := (rfl)

/-- Unfolding equivalence for `IsTwoPrimeFamilyIV`. -/
@[simp]
theorem isTwoPrimeFamilyIV_iff {p q : ℕ} {G : Type*} [Group G] :
    IsTwoPrimeFamilyIV p q G ↔
      ¬ IsMulCommutative G ∧
        ∃ (P : Sylow p G) (Q : Sylow q G) (_ : (Q : Subgroup G).Normal),
          ¬ (P : Subgroup G).Normal ∧ (Q : Subgroup G).IsComplement' (P : Subgroup G) ∧
          IsCyclic P ∧ IsSpecialPGroup q Q ∧
          (_root_.commutator Q).IsAutCentralized
            (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) ∧
          Subgroup.IsIrreducibleAutAction
            ((MulAut.mapQuotient (_root_.commutator Q)).comp
              (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))) := Iff.rfl

end FamilyDefs

/-! ### 3. Special $q$-Group Dichotomy and Generator-Action Characterization for Family (iv) -/

section FamilyIVProperties

/-- Every finite special $q$-group satisfies $\Phi(Q) = [Q, Q]$ and $[Q, Q] \le Z(Q)$. -/
theorem frattini_eq_commutator_and_le_center_of_isSpecialPGroup {q : ℕ} (hq : q.Prime)
    {Q : Type*} [Group Q] [Finite Q] (hQ : IsSpecialPGroup q Q) :
    frattini Q = _root_.commutator Q ∧ _root_.commutator Q ≤ Subgroup.center Q := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hQp, ⟨hcomm, hpow⟩ | ⟨hΦ, hZ⟩⟩ := isSpecialPGroup_iff.mp hQ
  · have hcomm_bot : _root_.commutator Q = ⊥ :=
      le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id Q))
    exact ⟨(hQp.frattini_eq_bot_iff.mpr ⟨hcomm, hpow⟩).trans hcomm_bot.symm,
      hcomm_bot ▸ bot_le⟩
  · exact ⟨hΦ, hZ.le⟩

/-- Structural dichotomy of a finite special $q$-group (`main.tex` Theorem C(iv)): either $Q$ is
elementary abelian, or $Q$ is nilpotent of class $2$ with $Q' = Z(Q) = \Phi(Q)$ and $Q'$ is
elementary abelian. -/
theorem isSpecialPGroup_dichotomy {q : ℕ} (hq : q.Prime) {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsSpecialPGroup q Q) :
    (IsMulCommutative Q ∧ ∀ g : Q, g ^ q = 1) ∨
      (Group.IsNilpotent Q ∧ Group.nilpotencyClass Q = 2 ∧
        _root_.commutator Q = Subgroup.center Q ∧
        Subgroup.center Q = frattini Q ∧
        IsMulCommutative (_root_.commutator Q) ∧
        ∀ z : _root_.commutator Q, z ^ q = 1) := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨hQp, hEA | ⟨hΦ, hZ⟩⟩ := isSpecialPGroup_iff.mp hQ
  · exact Or.inl hEA
  · by_cases hcomm : IsMulCommutative Q
    · left
      have hcomm_bot : _root_.commutator Q = ⊥ :=
        le_bot_iff.mp (Group.Abelianization.commutator_le_ker (MonoidHom.id Q))
      exact hQp.frattini_eq_bot_iff.mp (hΦ.trans hcomm_bot)
    · right
      have hnilp : Group.IsNilpotent Q := Group.isNilpotent_of_commutator_le_center hZ.le
      have hle2 : Group.nilpotencyClass Q ≤ 2 :=
        Group.nilpotencyClass_le_two_of_commutator_le_center hZ.le
      have hnot1 : ¬ Group.nilpotencyClass Q ≤ 1 :=
        mt Group.IsNilpotent.nilpotencyClass_le_one_iff.mp hcomm
      have hclass2 : Group.nilpotencyClass Q = 2 := by omega
      have hcomm_ab : IsMulCommutative (_root_.commutator Q) :=
        ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ.le b.2) a.1)⟩⟩
      have hpow_q : ∀ z : _root_.commutator Q, z ^ q = 1 := fun z ↦
        Subtype.ext (hQp.pow_prime_eq_one_of_mem_center hΦ hZ (hZ.le z.2))
      exact ⟨hnilp, hclass2, hZ, hZ.symm.trans hΦ.symm, hcomm_ab, hpow_q⟩

/-- Generator-action characterization for Family (iv): if `x : P` generates the cyclic group `P`
in a Family (iv) decomposition `G = Q ⋊ P`, then conjugation by `x` acts trivially on `[Q, Q]`
and irreducibly on $Q / [Q, Q]$. -/
theorem generator_action_of_isTwoPrimeFamilyIV {p q : ℕ} {G : Type*} [Group G] [Finite G]
    {P : Sylow p G} {Q : Sylow q G} [hQ_norm : (Q : Subgroup G).Normal]
    (hcomm_cent : (_root_.commutator Q).IsAutCentralized
      (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)))
    (hirr : Subgroup.IsIrreducibleAutAction
      ((MulAut.mapQuotient (_root_.commutator Q)).comp
        (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))))
    {x : P} (hx : ∀ y : P, y ∈ Subgroup.zpowers x) :
    (∀ z ∈ _root_.commutator Q, Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) x z = z) ∧
      Nontrivial (Q ⧸ _root_.commutator Q) ∧
      ∀ K : Subgroup (Q ⧸ _root_.commutator Q),
        K.map ((MulAut.mapQuotient (_root_.commutator Q)
          (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) x) :
            MulAut (Q ⧸ _root_.commutator Q)) :
          (Q ⧸ _root_.commutator Q) →* (Q ⧸ _root_.commutator Q)) ≤ K →
        K = ⊥ ∨ K = ⊤ := by
  refine ⟨fun z hz ↦ Subgroup.isAutCentralized_iff.mp hcomm_cent x z hz,
    hirr.nontrivial, fun K hK ↦ ?_⟩
  let φbar := (MulAut.mapQuotient (_root_.commutator Q)).comp
    (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G))
  have hK_pow : ∀ n : ℕ, K.map ((φbar (x ^ n) : MulAut (Q ⧸ _root_.commutator Q)) :
      (Q ⧸ _root_.commutator Q) →* (Q ⧸ _root_.commutator Q)) ≤ K := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, map_one]
      rintro u ⟨v, hv, rfl⟩
      exact hv
    | succ n ih =>
      rw [pow_succ', map_mul]
      rintro u ⟨v, hv, rfl⟩
      have hv1 : φbar (x ^ n) v ∈ K := ih ⟨v, hv, rfl⟩
      exact hK ⟨φbar (x ^ n) v, hv1, rfl⟩
  have hK_inv : K.IsAutInvariant φbar := Subgroup.isAutInvariant_iff.mpr fun y ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hx y)
    have hord_pos : 0 < orderOf x := orderOf_pos x
    have hnn : 0 ≤ k % (orderOf x : ℤ) := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hord_pos.ne')
    have hmod : x ^ k = x ^ (k % (orderOf x : ℤ)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      exact zpow_eq_zpow_emod' k (pow_orderOf_eq_one x)
    rw [hmod]
    exact hK_pow (k % (orderOf x : ℤ)).toNat
  exact hirr.eq_bot_or_eq_top hK_inv

end FamilyIVProperties

/-! ### 4. Shared Private Helpers for Lemmas 3.1–3.4 -/

section GeneralHelpers

variable {G : Type*} [Group G]

private lemma isMulCommutative_of_sup_of_centralize {A B : Subgroup G}
    (hA : IsMulCommutative A) (hB : IsMulCommutative B)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsMulCommutative ↥(A ⊔ B) := by
  have hle_cent : A ⊔ B ≤ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) := by
    refine sup_le (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
      (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_)
    · have hle : A ⊔ B ≤ Subgroup.centralizer {a} := sup_le
        (fun a' ha' ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ congrArg Subtype.val (hA.is_comm.comm ⟨a, ha⟩ ⟨a', ha'⟩))
        (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ hAB a ha b hb)
      exact (Subgroup.mem_centralizer_iff.mp (hle hy) a rfl).symm
    · have hle : A ⊔ B ≤ Subgroup.centralizer {b} := sup_le
        (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦ h ▸ (hAB a ha b hb).symm)
        (fun b' hb' ↦ Subgroup.mem_centralizer_iff.mpr fun _ h ↦
          h ▸ congrArg Subtype.val (hB.is_comm.comm ⟨b, hb⟩ ⟨b', hb'⟩))
      exact (Subgroup.mem_centralizer_iff.mp (hle hy) b rfl).symm
  exact ⟨⟨fun x y ↦ Subtype.ext (Subgroup.mem_centralizer_iff.mp (hle_cent y.2) x.1 x.2)⟩⟩

private lemma sup_eq_top_of_isComplement' {A B : Subgroup G} (hcomp : A.IsComplement' B) :
    A ⊔ B = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique g
  exact hab ▸ Subgroup.mul_mem_sup ha hb

private lemma dedekind_sup_inf_of_isComplement' {A B H : Subgroup G}
    (hcomp : A.IsComplement' B) (hAH : A ≤ H) :
    A ⊔ (H ⊓ B) = H := by
  refine le_antisymm (sup_le hAH inf_le_left) fun h hh ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique h
  have hab' : a * b = h := hab
  have hbH : b ∈ H := eq_inv_mul_of_mul_eq hab' ▸ H.mul_mem (H.inv_mem (hAH ha)) hh
  exact hab' ▸ Subgroup.mul_mem_sup ha ⟨hbH, hb⟩

private lemma dedekind_inf_sup_of_isComplement' {A B H : Subgroup G}
    (hcomp : A.IsComplement' B) (hBH : B ≤ H) :
    (A ⊓ H) ⊔ B = H := by
  refine le_antisymm (sup_le inf_le_right hBH) fun h hh ↦ ?_
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique h
  have hab' : a * b = h := hab
  have haH : a ∈ H := eq_mul_inv_of_mul_eq hab' ▸ H.mul_mem hh (H.inv_mem (hBH hb))
  exact hab' ▸ Subgroup.mul_mem_sup ⟨ha, haH⟩ hb

end GeneralHelpers

section FiniteHelpers

variable {G : Type*} [Group G] [Finite G]

private lemma ordProj_exponent_eq_exponent_sylow {p : ℕ} (hp : p.Prime) (P : Sylow p G) :
    ordProj[p] (Monoid.exponent G) = Monoid.exponent (P : Subgroup G) := by
  have : Fact p.Prime := ⟨hp⟩
  have hP_exp :
      ordProj[p] (Monoid.exponent (P : Subgroup G)) = Monoid.exponent (P : Subgroup G) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hk ▸ Group.exponent_dvd_nat_card)
    rw [hm, Nat.ordProj_self_pow hp]
  refine Nat.dvd_antisymm (ordProj_exponent_dvd_exponent_sylow P) ?_
  rw [← hP_exp]
  exact ordProj_exponent_subgroup_dvd p (P : Subgroup G)

private lemma exponent_eq_natCard_of_isCyclic {H : Type*} [Group H] [IsCyclic H] :
    Monoid.exponent H = Nat.card H := by
  obtain ⟨g, hg⟩ := (inferInstance : IsCyclic H)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : orderOf g = Nat.card H := by
    rw [← Nat.card_zpowers, htop, Subgroup.card_top]
  exact Nat.dvd_antisymm Group.exponent_dvd_nat_card (hord ▸ Monoid.order_dvd_exponent g)

private lemma le_of_isPGroup_of_normal_sylow {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    [(P : Subgroup G).Normal] {K : Subgroup G} (hK : IsPGroup p K) :
    K ≤ (P : Subgroup G) := by
  obtain ⟨P', hKP'⟩ := hK.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have hP'_eq : (P' : Subgroup G) = (P : Subgroup G) := by
    rw [← hg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (inferInstance : (P : Subgroup G).Normal).conj_mem y hy g
    · intro hx
      refine ⟨g⁻¹ * x * g, ?_, ?_⟩
      · have hconj : g⁻¹ * x * g⁻¹⁻¹ ∈ (P : Subgroup G) :=
          (inferInstance : (P : Subgroup G).Normal).conj_mem x hx g⁻¹
        rwa [inv_inv] at hconj
      · change g * (g⁻¹ * x * g) * g⁻¹ = x
        group
  exact hP'_eq ▸ hKP'

private lemma le_of_lt_top_of_index_eq_prime_of_isCyclic_isPGroup {q : ℕ} (hq : q.Prime)
    {Q : Type*} [Group Q] [Finite Q] [IsCyclic Q] (hQ : IsPGroup q Q)
    {M K : Subgroup Q} (hM : M.index = q) (hK : K < ⊤) :
    K ≤ M := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨y, hy⟩ := (inferInstance : IsCyclic Q)
  have hM_norm : M.Normal := ⟨fun n hn g ↦ by rw [mul_comm' g n, mul_inv_cancel_right]; exact hn⟩
  have hyq_mem : y ^ q ∈ M := by
    have hpow : (y : Q ⧸ M) ^ q = 1 := hM ▸ pow_card_eq_one' (x := (y : Q ⧸ M))
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
    exact hpow
  intro x hxK
  obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hy x)
  have hqt : (q : ℤ) ∣ t := by
    by_contra hndvd
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hQ
    have hcop_nat : Nat.Coprime t.natAbs (Nat.card Q) := by
      rw [hr]
      refine Nat.Coprime.pow_right r ?_
      rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
      exact fun hdiv ↦ hndvd (Int.natCast_dvd.mpr hdiv)
    have hcop : IsCoprime t (Nat.card Q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa only [Int.gcd, Int.natAbs_natCast] using hcop_nat
    obtain ⟨u, v, huv⟩ := hcop
    have hyK : y ∈ K := by
      have hcard_one : y ^ (Nat.card Q : ℤ) = 1 := by
        rw [zpow_natCast]
        exact pow_card_eq_one'
      have hyeq : y = (y ^ t) ^ u * (y ^ (Nat.card Q : ℤ)) ^ v := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm t u, mul_comm (Nat.card Q : ℤ) v, huv,
          zpow_one]
      rw [hyeq, hcard_one, one_zpow, mul_one]
      exact K.zpow_mem hxK u
    exact hK.ne (eq_top_iff.mpr fun z _ ↦ by
      obtain ⟨s, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hy z)
      exact K.zpow_mem hyK s)
  obtain ⟨s, rfl⟩ := hqt
  rw [zpow_mul, zpow_natCast]
  exact M.zpow_mem hyq_mem s

private lemma exists_conj_pWitness_with_sylow_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {P : Sylow p G} {Q : Sylow q G} [hP_norm : (P : Subgroup G).Normal]
    (hP_comm : IsMulCommutative P) (hcomp : (P : Subgroup G).IsComplement' (Q : Subgroup G))
    (hQ_cyc : IsCyclic Q) (hidx_q : (Subgroup.centralizer (P : Set G)).index = q)
    {H : Subgroup G} (hW : IsPWitness G p H) :
    ∃ H' : Subgroup G,
      IsPWitness G p H' ∧ (Q : Subgroup G) ≤ H' ∧
      ((P : Subgroup G) ⊓ H') ⊔ (Q : Subgroup G) = H' ∧
      (((P : Subgroup G) ⊓ H').subgroupOf (P : Subgroup G)).IsAutInvariant
        (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hdisj_PQ : Disjoint (P : Subgroup G) (Q : Subgroup G) :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hcomp).2
  obtain ⟨Q₁⟩ := (inferInstance : Nonempty (Sylow q H))
  obtain ⟨Q', hQ₁_le_Q'⟩ := (Q₁.isPGroup.map H.subtype).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Q' Q
  let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
  have hW' : IsPWitness G p H' := hW.conj g
  let Q₂ : Subgroup G := ((Q₁ : Subgroup H).map H.subtype).map (MulAut.conj g).toMonoidHom
  have hQ₂_le_H' : Q₂ ≤ H' := Subgroup.map_mono (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have hQ₂_le_Q : Q₂ ≤ (Q : Subgroup G) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hg ▸ (⟨y, hQ₁_le_Q' hy, rfl⟩ : (MulAut.conj g) y ∈ ((g • Q' : Sylow q G) : Subgroup G))
  have hcard_H' : Nat.card H' = Nat.card H :=
    Nat.card_congr (Subgroup.equivMapOfInjective H (MulAut.conj g).toMonoidHom
      (MulAut.conj g).injective).symm.toEquiv
  have hcard_Q₂ : Nat.card Q₂ = ordProj[q] (Nat.card H') := by
    have he1 : Nat.card Q₂ = Nat.card ↥((Q₁ : Subgroup H).map H.subtype) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ (MulAut.conj g).toMonoidHom
        (MulAut.conj g).injective).symm.toEquiv
    have he2 : Nat.card ↥((Q₁ : Subgroup H).map H.subtype) = Nat.card Q₁ :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype H.subtype_injective).symm.toEquiv
    rw [he1, he2, Q₁.card_eq_multiplicity, hcard_H']
  let P₁ : Subgroup G := (P : Subgroup G) ⊓ H'
  have hcard_P₁ : Nat.card P₁ = ordProj[p] (Nat.card H') := by
    obtain ⟨P_H⟩ := (inferInstance : Nonempty (Sylow p H'))
    have hPH_le_P₁ : (P_H : Subgroup H').map H'.subtype ≤ P₁ :=
      le_inf (le_of_isPGroup_of_normal_sylow P (P_H.isPGroup.map H'.subtype))
        (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    have hdvd1 : ordProj[p] (Nat.card H') ∣ Nat.card P₁ := by
      have heq : Nat.card ↥((P_H : Subgroup H').map H'.subtype) = Nat.card P_H :=
        Nat.card_congr (Subgroup.equivMapOfInjective _ H'.subtype
          H'.subtype_injective).symm.toEquiv
      rw [← P_H.card_eq_multiplicity, ← heq]
      exact Subgroup.card_dvd_of_le hPH_le_P₁
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (P.isPGroup.to_le inf_le_left : IsPGroup p P₁)
    have hdvd2 : Nat.card P₁ ∣ ordProj[p] (Nat.card H') := by
      rw [ha]
      exact (hp.pow_dvd_iff_dvd_ordProj Nat.card_pos.ne').mp
        (ha ▸ Subgroup.card_dvd_of_le (inf_le_right : P₁ ≤ H'))
    exact Nat.dvd_antisymm hdvd2 hdvd1
  have hcard_H'_eq : Nat.card H' = Nat.card P₁ * Nat.card Q₂ := by
    rw [hcard_P₁, hcard_Q₂]
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Q.isPGroup
    have hH'_dvd : Nat.card H' ∣ p ^ a * q ^ b := by
      rw [← ha, ← hb, hcomp.card_mul_card]
      exact Subgroup.card_subgroup_dvd_card H'
    have hsub : (Nat.card H').primeFactors ⊆ {p, q} := by
      intro r hr
      rw [Nat.mem_primeFactors] at hr
      rcases hr.1.dvd_mul.mp (hr.2.1.trans hH'_dvd) with hrp | hrq
      · exact Finset.mem_insert.mpr (Or.inl
          ((Nat.prime_dvd_prime_iff_eq hr.1 hp).mp (hr.1.dvd_of_dvd_pow hrp)))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq hr.1 hq).mp (hr.1.dvd_of_dvd_pow hrq))))
    have hprod := Nat.prod_primeFactors_pow_factorization (Nat.card_pos (α := H')).ne'
    have hprod' : ∏ r ∈ ({p, q} : Finset ℕ), r ^ (Nat.card H').factorization r = Nat.card H' := by
      calc ∏ r ∈ ({p, q} : Finset ℕ), r ^ (Nat.card H').factorization r
          = ∏ r ∈ (Nat.card H').primeFactors, r ^ (Nat.card H').factorization r := by
            refine (Finset.prod_subset hsub fun r _ hrmem ↦ ?_).symm
            have hfac0 : (Nat.card H').factorization r = 0 := by
              by_contra hne; exact hrmem (Finsupp.mem_support_iff.mpr hne)
            rw [hfac0, pow_zero]
        _ = Nat.card H' := hprod.symm
    rw [Finset.prod_pair hpq] at hprod'
    exact hprod'.symm
  have hP₁_sup_Q₂ : P₁ ⊔ Q₂ = H' := by
    have hP₁_sub : (P₁.subgroupOf H').IsComplement' (Q₂.subgroupOf H') := by
      refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
      · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : P₁ ≤ H')).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ₂_le_H').toEquiv, hcard_H'_eq]
      · rw [Subgroup.disjoint_def]
        intro x hx1 hx2
        have hbot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := disjoint_iff.mp hdisj_PQ
        exact Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ ⟨hx1.1, hQ₂_le_Q hx2⟩))
    refine le_antisymm (sup_le inf_le_right hQ₂_le_H') fun x hx ↦ ?_
    have hmem : (⟨x, hx⟩ : H') ∈ P₁.subgroupOf H' ⊔ Q₂.subgroupOf H' :=
      sup_eq_top_of_isComplement' hP₁_sub ▸ Subgroup.mem_top _
    have hmap : (P₁.subgroupOf H' ⊔ Q₂.subgroupOf H').map H'.subtype = P₁ ⊔ Q₂ := by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le inf_le_right,
        Subgroup.map_subgroupOf_eq_of_le hQ₂_le_H']
    exact hmap ▸ ⟨⟨x, hx⟩, hmem, rfl⟩
  have hQ₂_eq_Q : Q₂ = (Q : Subgroup G) := by
    by_contra hne
    have hQ₂_lt : Q₂.subgroupOf (Q : Subgroup G) < ⊤ :=
      lt_of_le_of_ne le_top fun htop ↦ hne (le_antisymm hQ₂_le_Q fun x hxQ ↦
        show (⟨x, hxQ⟩ : Q) ∈ Q₂.subgroupOf Q from htop ▸ Subgroup.mem_top _)
    let C : Subgroup G := Subgroup.centralizer (P : Set G)
    have hP_le_C : (P : Subgroup G) ≤ C := fun x hx ↦
      Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        congrArg Subtype.val (hP_comm.is_comm.comm ⟨y, hy⟩ ⟨x, hx⟩)
    let M : Subgroup Q := (C ⊓ (Q : Subgroup G)).subgroupOf (Q : Subgroup G)
    have hM_idx : M.index = q := by
      have hC_comp : ((P : Subgroup G).subgroupOf C).IsComplement'
          ((C ⊓ (Q : Subgroup G)).subgroupOf C) := by
        refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
        · rw [Subgroup.disjoint_def]
          intro x hx1 hx2
          have hbot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := disjoint_iff.mp hdisj_PQ
          exact Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ ⟨hx1, hx2.2⟩))
        · ext ⟨x, hxC⟩
          simp only [Set.mem_univ, iff_true, Set.mem_mul, SetLike.mem_coe]
          obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, _⟩ := hcomp.existsUnique x
          have hab' : a * b = x := hab
          have hbC : b ∈ C := eq_inv_mul_of_mul_eq hab' ▸ C.mul_mem (C.inv_mem (hP_le_C ha)) hxC
          exact ⟨⟨a, hP_le_C ha⟩, ha, ⟨b, hbC⟩, ⟨hbC, hb⟩, Subtype.ext hab'⟩
      have hcard_C : Nat.card C = Nat.card P * Nat.card ↥(C ⊓ (Q : Subgroup G)) := by
        have h1 := hC_comp.card_mul_card
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_C).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : C ⊓ Q ≤ C)).toEquiv] at h1
        exact h1.symm
      have hcard_M : Nat.card M = Nat.card ↥(C ⊓ (Q : Subgroup G)) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : C ⊓ Q ≤ Q)).toEquiv
      have hlagG : Nat.card C * C.index = Nat.card G := Subgroup.card_mul_index C
      have hlagQ : Nat.card M * M.index = Nat.card Q := Subgroup.card_mul_index M
      rw [hcard_C, hidx_q, ← hcomp.card_mul_card, mul_assoc] at hlagG
      have hQ_eq := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) hlagG
      rw [hcard_M] at hlagQ
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (hlagQ.trans hQ_eq.symm)
    have hQ₂_le_M : Q₂.subgroupOf (Q : Subgroup G) ≤ M :=
      le_of_lt_top_of_index_eq_prime_of_isCyclic_isPGroup hq Q.isPGroup hM_idx hQ₂_lt
    have hP₁_ab : IsMulCommutative P₁ :=
      ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : P → G)
        (hP_comm.is_comm.comm ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩))⟩⟩
    have hQ₂_ab : IsMulCommutative Q₂ :=
      ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : Q → G)
        (mul_comm' (⟨a.1, hQ₂_le_Q a.2⟩ : Q) ⟨b.1, hQ₂_le_Q b.2⟩))⟩⟩
    have hcent : ∀ a ∈ P₁, ∀ b ∈ Q₂, a * b = b * a := fun a ha b hb ↦
      Subgroup.mem_centralizer_iff.mp
        (hQ₂_le_M (show (⟨b, hQ₂_le_Q hb⟩ : Q) ∈ Q₂.subgroupOf Q from hb)).1 a ha.1
    exact (isPWitness_iff.mp hW').1 (hP₁_sup_Q₂ ▸ isMulCommutative_of_sup_of_centralize
      hP₁_ab hQ₂_ab hcent)
  have hQ_le_H' : (Q : Subgroup G) ≤ H' := hQ₂_eq_Q ▸ hQ₂_le_H'
  have hinv : (P₁.subgroupOf (P : Subgroup G)).IsAutInvariant
      (Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)) :=
    Subgroup.isAutInvariant_iff_forall_mem.mpr fun y x hx ↦ by
      change ((Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G) y x : P) : G) ∈ P₁
      rw [Subgroup.coe_conjNormalHom_apply]
      exact ⟨hP_norm.conj_mem x.1 x.2 y.1,
        H'.mul_mem (H'.mul_mem (hQ_le_H' y.2) hx.2) (H'.inv_mem (hQ_le_H' y.2))⟩
  exact ⟨H', hW', hQ_le_H', hQ₂_eq_Q ▸ hP₁_sup_Q₂, hinv⟩

end FiniteHelpers

/-! ### 5. Converse Lemmas 3.1–3.4 -/

section ConverseLemmas

variable {G : Type*} [Group G] [Finite G]

/-- **Lemma 3.1** (`\label{lem:2primesconv_a}`, no-$p$-witness form): no group in Family (i)
admits a $p$-witness. -/
theorem no_pWitness_of_isTwoPrimeFamilyI {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (_hpq : p ≠ q)
    (hFam : IsTwoPrimeFamilyI p q G) :
    ∀ H : Subgroup G, ¬ IsPWitness G p H := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨P, Q, hP_norm, hQ_norm, hcomp, hP_cyc, hQ_mna⟩ := isTwoPrimeFamilyI_iff.mp hFam
  intro H hW
  obtain ⟨hH_nc, hH_lt, hH_ord⟩ := isPWitness_iff.mp hW
  have hordG : ordProj[p] (Monoid.exponent G) = Nat.card P := by
    rw [ordProj_exponent_eq_exponent_sylow hp P, exponent_eq_natCard_of_isCyclic]
  obtain ⟨x, hx_ord⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := H)
  have hx_ordG : orderOf (x : G) = Nat.card P := by
    rw [Subgroup.orderOf_coe x, hx_ord, hH_ord, hordG]
  have hzx_p : IsPGroup p (Subgroup.zpowers (x : G)) := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    exact IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hx_ordG, ha])
  have hzx_eq_P : Subgroup.zpowers (x : G) = (P : Subgroup G) :=
    Subgroup.eq_of_le_of_card_ge (le_of_isPGroup_of_normal_sylow P hzx_p)
      (by rw [Nat.card_zpowers, hx_ordG])
  have hP_le_H : (P : Subgroup G) ≤ H := by
    rw [← hzx_eq_P, Subgroup.zpowers_le]; exact x.2
  have hH_eq : (P : Subgroup G) ⊔ (H ⊓ (Q : Subgroup G)) = H :=
    dedekind_sup_inf_of_isComplement' hcomp hP_le_H
  have hHQ_lt : (H ⊓ (Q : Subgroup G)).subgroupOf (Q : Subgroup G) < ⊤ :=
    lt_of_le_of_ne le_top fun htop ↦ hH_lt.ne <|
      top_le_iff.mp (sup_eq_top_of_isComplement' hcomp ▸ sup_le hP_le_H fun y hyQ ↦
        (show (⟨y, hyQ⟩ : Q) ∈ (H ⊓ (Q : Subgroup G)).subgroupOf Q from
          htop ▸ Subgroup.mem_top _).1)
  have hHQ_ab_sub := hQ_mna.isMulCommutative_of_lt_top hHQ_lt
  have hHQ_ab : IsMulCommutative ↥(H ⊓ (Q : Subgroup G)) := by
    let e := Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ (Q : Subgroup G) ≤ Q)
    exact ⟨⟨fun a b ↦ e.symm.injective (by
      rw [map_mul, map_mul]; exact hHQ_ab_sub.is_comm.comm (e.symm a) (e.symm b))⟩⟩
  have hPQ_comm : ∀ a ∈ (P : Subgroup G), ∀ b ∈ H ⊓ (Q : Subgroup G), a * b = b * a := by
    intro a ha b hb
    have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) := by
      refine ⟨?_, Q.mul_mem (hQ_norm.conj_mem b hb.2 a) (Q.inv_mem hb.2)⟩
      have h1 : b * a⁻¹ * b⁻¹ ∈ (P : Subgroup G) := hP_norm.conj_mem a⁻¹ (P.inv_mem ha) b
      have h2 : a * (b * a⁻¹ * b⁻¹) ∈ (P : Subgroup G) := (P : Subgroup G).mul_mem ha h1
      rwa [← mul_assoc, ← mul_assoc] at h2
    have hbot : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ :=
      disjoint_iff.mp (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hcomp).2
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subgroup.mem_bot.mp (hbot ▸ hcomm_mem)
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = b * a := by rw [h1, one_mul]
  exact hH_nc (hH_eq ▸ isMulCommutative_of_sup_of_centralize inferInstance hHQ_ab hPQ_comm)

/-- **Lemma 3.1**: every finite group in Family (i) is
exponent-critical. -/
theorem isExponentCritical_of_isTwoPrimeFamilyI {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hFam : IsTwoPrimeFamilyI p q G) :
    IsExponentCritical G := by
  by_cases hpdvd : p ∣ Nat.card G
  · exact isExponentCritical_of_no_pWitness hp hpdvd
      (no_pWitness_of_isTwoPrimeFamilyI hp hq hpq hFam)
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P, Q, -, -, hcomp, -, hQ_mna⟩ := isTwoPrimeFamilyI_iff.mp hFam
    have hP_card : Nat.card P = 1 := by
      rw [P.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hpdvd, pow_zero]
    have hP_bot : (P : Subgroup G) = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hP_card).1
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1))
    have hQ_top : (Q : Subgroup G) = ⊤ := Subgroup.isComplement'_bot_left.mp (hP_bot ▸ hcomp)
    let e : (Q : Subgroup G) ≃* G := (MulEquiv.subgroupCongr hQ_top).trans Subgroup.topEquiv
    exact isExponentCritical_of_isMinimalNonAbelian (hQ_mna.of_mulEquiv e)

private lemma exponent_pi_zmod_pow {p m k : ℕ} (hp : p.Prime) (hm : 0 < m) (hk : 0 < k) :
    Monoid.exponent (Fin k → Multiplicative (ZMod (p ^ m))) = p ^ m := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hexp_dvd : Monoid.exponent (Fin k → Multiplicative (ZMod (p ^ m))) ∣ p ^ m := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun f ↦ ?_
    ext i
    change (f i) ^ (p ^ m) = 1
    rw [← ofAdd_toAdd (f i), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  refine Nat.dvd_antisymm hexp_dvd ?_
  let g : Fin k → Multiplicative (ZMod (p ^ m)) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod (p ^ m))
  obtain ⟨r, hr_le, hr⟩ := (Nat.dvd_prime_pow hp).mp
    ((Monoid.order_dvd_exponent g).trans hexp_dvd)
  have hrm : r = m := by
    by_contra hne
    have hr_le' : r ≤ m - 1 := by omega
    have hg_pow : g ^ (p ^ (m - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hr ▸ pow_dvd_pow p hr_le')
    have h0 := congrFun hg_pow ⟨0, hk⟩
    change (Multiplicative.ofAdd (1 : ZMod (p ^ m))) ^ (p ^ (m - 1)) = 1 at h0
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ← ofAdd_zero] at h0
    have hdvd := (ZMod.natCast_eq_zero_iff (p ^ (m - 1)) (p ^ m)).mp
      (Multiplicative.ofAdd.injective h0)
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hord : orderOf g = p ^ m := hr.trans (by rw [hrm])
  have hdvd := Monoid.order_dvd_exponent g
  rwa [hord] at hdvd

/-- **Lemma 3.2** (`\label{lem:2primesconv_ba}`, no-$p$-witness form): no group in Family (ii)
admits a $p$-witness. -/
theorem no_pWitness_of_isTwoPrimeFamilyII {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hFam : IsTwoPrimeFamilyII p q G) :
    ∀ H : Subgroup G, ¬ IsPWitness G p H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc, ⟨m, k, hm_pos, hk_pos, ⟨eP⟩⟩,
    hidx_q, _, hirr⟩ := isTwoPrimeFamilyII_iff.mp hFam
  have hP_exp : Monoid.exponent (P : Subgroup G) = p ^ m := by
    rw [Monoid.exponent_eq_of_mulEquiv eP, exponent_pi_zmod_pow hp hm_pos hk_pos]
  have hordG : ordProj[p] (Monoid.exponent G) = p ^ m := by
    rw [ordProj_exponent_eq_exponent_sylow hp P, hP_exp]
  intro H hW
  obtain ⟨H', hW', hQ_le_H', _, hK_inv⟩ :=
    exists_conj_pWitness_with_sylow_le hp hq hpq hP_comm hcomp hQ_cyc hidx_q hW
  obtain ⟨_, hH'_lt, hH'_ord⟩ := isPWitness_iff.mp hW'
  let K : Subgroup P := ((P : Subgroup G) ⊓ H').subgroupOf (P : Subgroup G)
  let N : Subgroup P := (⊤ : Subgroup P).agemo p 1
  have hK_not_le : ¬ K ≤ N := by
    intro hle
    obtain ⟨x, hx_ord⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := H')
    have hx_ordG : orderOf (x : G) = p ^ m := by
      rw [Subgroup.orderOf_coe x, hx_ord, hH'_ord, hordG]
    have hxP : (x : G) ∈ (P : Subgroup G) :=
      le_of_isPGroup_of_normal_sylow P
        (IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hx_ordG]))
        (Subgroup.mem_zpowers (x : G))
    have hxK : (⟨(x : G), hxP⟩ : P) ∈ K := ⟨hxP, x.2⟩
    obtain ⟨y, hy⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp (hle hxK)
    have hpow_one : (⟨(x : G), hxP⟩ : P) ^ (p ^ (m - 1)) = 1 := by
      rw [← hy, pow_one, ← pow_mul, show p * p ^ (m - 1) = p ^ m by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos], ← hP_exp]
      exact Monoid.pow_exponent_eq_one y
    have hdvd : p ^ m ∣ p ^ (m - 1) :=
      hx_ordG ▸ orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hpow_one)
    have hle_m : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hK_map_ne_bot : K.map (QuotientGroup.mk' N) ≠ ⊥ := fun hbot ↦
    hK_not_le (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot)
  have hK_map_top : K.map (QuotientGroup.mk' N) = ⊤ :=
    (hirr.eq_bot_or_eq_top (hK_inv.map_mk' N)).resolve_left hK_map_ne_bot
  have hK_sup_N : K ⊔ N = ⊤ := by
    have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hK_map_top
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
  have hK_top : K = ⊤ := frattini_nongenerating (P.isPGroup.frattini_eq_top_agemo_one ▸ hK_sup_N)
  have hP_le_H' : (P : Subgroup G) ≤ H' := fun x hxP ↦
    (show (⟨x, hxP⟩ : P) ∈ K from hK_top ▸ Subgroup.mem_top _).2
  exact hH'_lt.ne (top_le_iff.mp (sup_eq_top_of_isComplement' hcomp ▸ sup_le hP_le_H' hQ_le_H'))

/-- **Lemma 3.2**: every finite group in Family (ii) is
exponent-critical. -/
theorem isExponentCritical_of_isTwoPrimeFamilyII {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hFam : IsTwoPrimeFamilyII p q G) :
    IsExponentCritical G := by
  have ⟨_, P, _, _, _, _, _, ⟨m, k, hm_pos, hk_pos, ⟨eP⟩⟩, _, _, _⟩ :=
    isTwoPrimeFamilyII_iff.mp hFam
  have hpdvd_P : p ∣ Nat.card P := by
    rw [Nat.card_congr eP.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_pos hm_pos hk_pos).ne'
  exact isExponentCritical_of_no_pWitness hp (hpdvd_P.trans (Subgroup.card_subgroup_dvd_card _))
    (no_pWitness_of_isTwoPrimeFamilyII hp hq hpq hFam)

/-- **Lemma 3.3** (`\label{lem:2primesconv_bb}`, no-$p$-witness form): no group in Family (iii)
admits a $p$-witness. -/
theorem no_pWitness_of_isTwoPrimeFamilyIII {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hFam : IsTwoPrimeFamilyIII p q G) :
    ∀ H : Subgroup G, ¬ IsPWitness G p H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, P, Q, hP_norm, hP_comm, hcomp, hQ_cyc, hidx_q,
    C, A, m, hm_gt1, hCA_comp, hC_cyc, hC_card, hA_exp, hC_cent, hA_inv, _, hA_irr⟩ :=
    isTwoPrimeFamilyIII_iff.mp hFam
  have hm_pos : 0 < m := by omega
  have hP_exp : Monoid.exponent (P : Subgroup G) = p ^ m := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ ?_
      obtain ⟨⟨⟨c, hc⟩, ⟨a, ha⟩⟩, hca, _⟩ := hCA_comp.existsUnique x
      rw [← hca, mul_pow]
      have hc_pow : c ^ (p ^ m) = 1 :=
        congrArg Subtype.val (hC_card ▸ pow_card_eq_one' (x := (⟨c, hc⟩ : C)))
      have ha_pow : a ^ (p ^ m) = 1 := by
        have h1 : a ^ p = 1 := congrArg Subtype.val (hA_exp ⟨a, ha⟩)
        rw [show p ^ m = p * p ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm_pos],
          pow_mul, h1, one_pow]
      rw [hc_pow, ha_pow, one_mul]
    · exact (by rw [exponent_eq_natCard_of_isCyclic, hC_card] : Monoid.exponent C = p ^ m) ▸
        exponent_subgroup_dvd C
  have hordG : ordProj[p] (Monoid.exponent G) = p ^ m := by
    rw [ordProj_exponent_eq_exponent_sylow hp P, hP_exp]
  intro H hW
  obtain ⟨H', hW', hQ_le_H', hsup, hK_inv⟩ :=
    exists_conj_pWitness_with_sylow_le hp hq hpq hP_comm hcomp hQ_cyc hidx_q hW
  obtain ⟨hH'_nc, hH'_lt, hH'_ord⟩ := isPWitness_iff.mp hW'
  let φ := Subgroup.conjNormalHom (P : Subgroup G) (Q : Subgroup G)
  let K : Subgroup P := ((P : Subgroup G) ⊓ H').subgroupOf (P : Subgroup G)
  have hK_not_cent : ¬ K.IsAutCentralized φ := by
    intro hK_cent
    have hP₁_ab : IsMulCommutative ↥((P : Subgroup G) ⊓ H') :=
      ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : P → G)
        (hP_comm.is_comm.comm ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩))⟩⟩
    have hcent : ∀ a ∈ (P : Subgroup G) ⊓ H', ∀ b ∈ (Q : Subgroup G), a * b = b * a :=
      fun a ha b hb ↦ by
      have hfix := congrArg Subtype.val
        (Subgroup.isAutCentralized_iff.mp hK_cent ⟨b, hb⟩ ⟨a, ha.1⟩ ha)
      simp only [φ, Subgroup.coe_conjNormalHom_apply] at hfix
      exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
    exact hH'_nc (hsup ▸ isMulCommutative_of_sup_of_centralize hP₁_ab inferInstance hcent)
  have hKA_ne_bot : K ⊓ A ≠ ⊥ := by
    have hex : ∃ (y : Q) (g : P), g ∈ K ∧ φ y g ≠ g := by
      by_contra hall; push Not at hall
      exact hK_not_cent (Subgroup.isAutCentralized_iff.mpr hall)
    obtain ⟨y, g, hgK, hgy⟩ := hex
    obtain ⟨⟨⟨c, hc⟩, ⟨a, ha⟩⟩, hca, _⟩ := hCA_comp.existsUnique g
    have hca' : c * a = g := hca
    have hcomm_el : φ y g * g⁻¹ ∈ K ⊓ A := by
      refine ⟨K.mul_mem (hK_inv.apply_mem y hgK) (K.inv_mem hgK), ?_⟩
      have hcalc : φ y g * g⁻¹ = φ y a * a⁻¹ := by
        rw [← hca', map_mul, Subgroup.isAutCentralized_iff.mp hC_cent y c hc, mul_inv_rev,
          mul_comm' c (φ y a), mul_assoc (φ y a), mul_comm' a⁻¹ c⁻¹, ← mul_assoc c,
          mul_inv_cancel, one_mul]
      rw [hcalc]
      exact A.mul_mem (hA_inv.apply_mem y ha) (A.inv_mem ha)
    intro hbot
    exact hgy (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hbot ▸ hcomm_el)))
  have hA_le_K : A ≤ K := by
    let L : Subgroup A := (K ⊓ A).subgroupOf A
    have hL_inv : L.IsAutInvariant (autRestrict φ hA_inv) :=
      (isAutInvariant_autRestrict_iff φ hA_inv).mpr <| by
        rw [Subgroup.map_subgroupOf_eq_of_le inf_le_right]
        exact hK_inv.inf hA_inv
    have hL_ne_bot : L ≠ ⊥ := fun hbot ↦ hKA_ne_bot <| by
      have hmap : L.map A.subtype = K ⊓ A := Subgroup.map_subgroupOf_eq_of_le inf_le_right
      rw [← hmap, hbot, Subgroup.map_bot]
    have hL_top : L = ⊤ := (hA_irr.eq_bot_or_eq_top hL_inv).resolve_left hL_ne_bot
    exact fun a ha ↦ (show (⟨a, ha⟩ : A) ∈ L from hL_top ▸ Subgroup.mem_top _).1
  let N : Subgroup P := (⊤ : Subgroup P).agemo p 1
  let M : Subgroup P := A ⊔ N
  have hM_norm : M.Normal := ⟨fun n hn g ↦ by rw [mul_comm' g n, mul_inv_cancel_right]; exact hn⟩
  have hM_pow : ∀ z ∈ M, z ^ (p ^ (m - 1)) = 1 := by
    have hle : M ≤ (⊤ : Subgroup P).ohm p (m - 1) := sup_le
      (fun a ha ↦ Subgroup.mem_top_ohm_iff_pow_eq_one.mpr <| by
        have ha1 : a ^ p = 1 := congrArg Subtype.val (hA_exp ⟨a, ha⟩)
        have hm2 : 1 ≤ m - 1 := by omega
        rw [show p ^ (m - 1) = p * p ^ (m - 1 - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hm2], pow_mul, ha1, one_pow])
      (fun w hw ↦ Subgroup.mem_top_ohm_iff_pow_eq_one.mpr <| by
        obtain ⟨u, rfl⟩ := Subgroup.mem_top_agemo_iff_exists_pow.mp hw
        rw [pow_one, ← pow_mul, show p * p ^ (m - 1) = p ^ m by
          rw [← pow_succ', Nat.sub_add_cancel hm_pos], ← hP_exp]
        exact Monoid.pow_exponent_eq_one u)
    exact fun z hz ↦ Subgroup.mem_top_ohm_iff_pow_eq_one.mp (hle hz)
  obtain ⟨x, hx_ord⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := H')
  have hx_ordG : orderOf (x : G) = p ^ m := by
    rw [Subgroup.orderOf_coe x, hx_ord, hH'_ord, hordG]
  have hxP : (x : G) ∈ (P : Subgroup G) :=
    le_of_isPGroup_of_normal_sylow P
      (IsPGroup.of_card (n := m) (by rw [Nat.card_zpowers, hx_ordG]))
      (Subgroup.mem_zpowers (x : G))
  have hxK : (⟨(x : G), hxP⟩ : P) ∈ K := ⟨hxP, x.2⟩
  have hx_not_M : (⟨(x : G), hxP⟩ : P) ∉ M := fun hxM ↦ by
    have hdvd : p ^ m ∣ p ^ (m - 1) :=
      hx_ordG ▸ orderOf_dvd_of_pow_eq_one (congrArg Subtype.val (hM_pow _ hxM))
    have hle_m : m ≤ m - 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hM_idx : M.index = p := by
    obtain ⟨c₀, hc₀⟩ := hC_cyc
    have hquot_gen : ∀ u : P ⧸ M, u ∈ Subgroup.zpowers ((c₀ : P) : P ⧸ M) := by
      intro u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨⟨⟨c, hc⟩, ⟨a, ha⟩⟩, hca, _⟩ := hCA_comp.existsUnique g
      have hca' : c * a = g := hca
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp (hc₀ ⟨c, hc⟩)
      have hc_eq : c = (c₀ : P) ^ t := (congrArg Subtype.val ht).symm
      have hg_eq : g = (c₀ : P) ^ t * a := by rw [← hca', hc_eq]
      have ha1 : (a : P ⧸ M) = 1 := (QuotientGroup.eq_one_iff a).mpr ((le_sup_left : A ≤ M) ha)
      rw [hg_eq, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, ha1, mul_one]
      exact Subgroup.mem_zpowers_iff.mpr ⟨t, rfl⟩
    have hpow_c₀ : ((c₀ : P) : P ⧸ M) ^ p = 1 := by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      have hmemN : (c₀ : P) ^ p ∈ N := by
        simpa only [pow_one] using
          Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top (c₀ : P))
      exact (le_sup_right : N ≤ M) hmemN
    have hdvd_p : M.index ∣ p := by
      have hcard_q : M.index = orderOf ((c₀ : P) : P ⧸ M) := by
        change Nat.card (P ⧸ M) = _
        rw [← Nat.card_zpowers, show Subgroup.zpowers ((c₀ : P) : P ⧸ M) = ⊤ from
          eq_top_iff.mpr fun u _ ↦ hquot_gen u, Subgroup.card_top]
      exact hcard_q ▸ orderOf_dvd_of_pow_eq_one hpow_c₀
    exact (hp.eq_one_or_self_of_dvd M.index hdvd_p).resolve_left fun h1 ↦ by
      have htop : M = ⊤ := Subgroup.index_eq_one.mp h1
      exact hx_not_M (htop ▸ Subgroup.mem_top _)
  have hK_sup_N : K ⊔ N = ⊤ := by
    have hle_KN : M ≤ K ⊔ N := sup_le (hA_le_K.trans le_sup_left) le_sup_right
    have hlt : M < K ⊔ N := lt_of_le_of_ne hle_KN fun heq ↦ by
      have hmem : (⟨(x : G), hxP⟩ : P) ∈ K ⊔ N := Subgroup.mem_sup_left hxK
      exact hx_not_M (heq ▸ hmem)
    have hdvd_idx : (K ⊔ N).index ∣ p :=
      (Subgroup.index_dvd_of_le hle_KN).trans (dvd_of_eq hM_idx)
    rcases hp.eq_one_or_self_of_dvd _ hdvd_idx with h1 | hp_eq
    · exact Subgroup.index_eq_one.mp h1
    · exfalso
      have h1 := Subgroup.card_mul_index M
      have h2 := Subgroup.card_mul_index (K ⊔ N)
      rw [hM_idx] at h1; rw [hp_eq] at h2
      exact hlt.ne (Subgroup.eq_of_le_of_card_ge hle_KN
        (Nat.eq_of_mul_eq_mul_right hp.pos (h1.trans h2.symm)).ge)
  have hK_top : K = ⊤ := frattini_nongenerating (P.isPGroup.frattini_eq_top_agemo_one ▸ hK_sup_N)
  have hP_le_H' : (P : Subgroup G) ≤ H' := fun y hyP ↦
    (show (⟨y, hyP⟩ : P) ∈ K from hK_top ▸ Subgroup.mem_top _).2
  exact hH'_lt.ne (top_le_iff.mp (sup_eq_top_of_isComplement' hcomp ▸ sup_le hP_le_H' hQ_le_H'))

/-- **Lemma 3.3**: every finite group in Family (iii) is
exponent-critical. -/
theorem isExponentCritical_of_isTwoPrimeFamilyIII {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hFam : IsTwoPrimeFamilyIII p q G) :
    IsExponentCritical G := by
  have ⟨_, _, _, _, _, _, _, _, C, _, m, hm_gt1, _, _, hC_card, _, _, _, _, _⟩ :=
    isTwoPrimeFamilyIII_iff.mp hFam
  have hpdvd_C : p ∣ Nat.card C := hC_card ▸ dvd_pow_self p (by omega)
  have hpdvd_G : p ∣ Nat.card G :=
    hpdvd_C.trans ((Subgroup.card_subgroup_dvd_card C).trans (Subgroup.card_subgroup_dvd_card _))
  exact isExponentCritical_of_no_pWitness hp hpdvd_G
    (no_pWitness_of_isTwoPrimeFamilyIII hp hq hpq hFam)

/-- **Lemma 3.4** (`\label{lem:2primesconv_c}`, no-$p$-witness form): no group in Family (iv)
admits a $p$-witness. -/
theorem no_pWitness_of_isTwoPrimeFamilyIV {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (_hpq : p ≠ q)
    (hFam : IsTwoPrimeFamilyIV p q G) :
    ∀ H : Subgroup G, ¬ IsPWitness G p H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨_, P, Q, hQ_norm, _, hcomp, hP_cyc, hQ_spec, hcomm_cent, hirr⟩ :=
    isTwoPrimeFamilyIV_iff.mp hFam
  obtain ⟨hQ_frat, hQ_comm_le_Z⟩ :=
    frattini_eq_commutator_and_le_center_of_isSpecialPGroup hq hQ_spec
  have hordG : ordProj[p] (Monoid.exponent G) = Nat.card P := by
    rw [ordProj_exponent_eq_exponent_sylow hp P, exponent_eq_natCard_of_isCyclic]
  intro H hW
  obtain ⟨_, _, hH_ord⟩ := isPWitness_iff.mp hW
  obtain ⟨x, hx_ord⟩ := hp.exists_orderOf_eq_pow_factorization_exponent (G := H)
  have hx_ordG : orderOf (x : G) = Nat.card P := by
    rw [Subgroup.orderOf_coe x, hx_ord, hH_ord, hordG]
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have hzx_p : IsPGroup p (Subgroup.zpowers (x : G)) :=
    IsPGroup.of_card (n := a) (by rw [Nat.card_zpowers, hx_ordG, ha])
  obtain ⟨P', hzx_le_P'⟩ := hzx_p.exists_le_sylow
  have hcard_P' : Nat.card P' = Nat.card P := by
    rw [P'.card_eq_multiplicity, P.card_eq_multiplicity]
  have hP'_le_H : (P' : Subgroup G) ≤ H := by
    have hzx_eq_P' : Subgroup.zpowers (x : G) = (P' : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hzx_le_P' (by rw [Nat.card_zpowers, hx_ordG, hcard_P'])
    rw [← hzx_eq_P', Subgroup.zpowers_le]; exact x.2
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P' P
  let H' : Subgroup G := H.map (MulAut.conj g).toMonoidHom
  obtain ⟨hH'_nc, hH'_lt, _⟩ := isPWitness_iff.mp (hW.conj g)
  have hP_le_H' : (P : Subgroup G) ≤ H' := fun y hyP ↦ by
    rcases (hg.symm ▸ hyP : y ∈ ((g • P' : Sylow p G) : Subgroup G)) with ⟨z, hzP', rfl⟩
    exact ⟨z, hP'_le_H hzP', rfl⟩
  let Q₁ : Subgroup G := (Q : Subgroup G) ⊓ H'
  have hH'_eq : Q₁ ⊔ (P : Subgroup G) = H' :=
    dedekind_inf_sup_of_isComplement' hcomp hP_le_H'
  let K : Subgroup Q := Q₁.subgroupOf (Q : Subgroup G)
  have hK_inv : K.IsAutInvariant (Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G)) :=
    Subgroup.isAutInvariant_iff_forall_mem.mpr fun y z hz ↦ by
      change ((Subgroup.conjNormalHom (Q : Subgroup G) (P : Subgroup G) y z : Q) : G) ∈ Q₁
      rw [Subgroup.coe_conjNormalHom_apply]
      exact ⟨hQ_norm.conj_mem z.1 z.2 y.1,
        H'.mul_mem (H'.mul_mem (hP_le_H' y.2) hz.2) (H'.inv_mem (hP_le_H' y.2))⟩
  have hK_not_le : ¬ K ≤ _root_.commutator Q := by
    intro hle
    have hQ₁_ab : IsMulCommutative Q₁ :=
      ⟨⟨fun a b ↦ Subtype.ext (congrArg (Subtype.val : Q → G)
        (Subgroup.mem_center_iff.mp
          (hQ_comm_le_Z (hle (show (⟨b.1, b.2.1⟩ : Q) ∈ K from b.2))) ⟨a.1, a.2.1⟩))⟩⟩
    have hcent : ∀ a ∈ Q₁, ∀ b ∈ (P : Subgroup G), a * b = b * a := fun a ha b hb ↦ by
      have hfix := congrArg Subtype.val
        (Subgroup.isAutCentralized_iff.mp hcomm_cent ⟨b, hb⟩ ⟨a, ha.1⟩ (hle ha))
      simp only [Subgroup.coe_conjNormalHom_apply] at hfix
      exact (mul_inv_eq_iff_eq_mul.mp hfix).symm
    have hH'_ab : IsMulCommutative H' := by
      rw [← hH'_eq]
      exact isMulCommutative_of_sup_of_centralize hQ₁_ab inferInstance hcent
    exact hH'_nc hH'_ab
  have hK_map_ne_bot : K.map (QuotientGroup.mk' (_root_.commutator Q)) ≠ ⊥ := fun hbot ↦
    hK_not_le (by rwa [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hbot)
  have hK_map_top : K.map (QuotientGroup.mk' (_root_.commutator Q)) = ⊤ :=
    (hirr.eq_bot_or_eq_top (hK_inv.map_mk' (_root_.commutator Q))).resolve_left hK_map_ne_bot
  have hK_sup : K ⊔ _root_.commutator Q = ⊤ := by
    have hcomap := congrArg (Subgroup.comap (QuotientGroup.mk' (_root_.commutator Q))) hK_map_top
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
  have hK_top : K = ⊤ := frattini_nongenerating (hQ_frat.symm ▸ hK_sup)
  have hQ_le_H' : (Q : Subgroup G) ≤ H' := fun y hyQ ↦
    (show (⟨y, hyQ⟩ : Q) ∈ K from hK_top ▸ Subgroup.mem_top _).2
  exact hH'_lt.ne (top_le_iff.mp (sup_eq_top_of_isComplement' hcomp ▸ sup_le hQ_le_H' hP_le_H'))

/-- **Lemma 3.4**: every finite group in Family (iv) is
exponent-critical. -/
theorem isExponentCritical_of_isTwoPrimeFamilyIV {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hFam : IsTwoPrimeFamilyIV p q G) :
    IsExponentCritical G := by
  have : Fact p.Prime := ⟨hp⟩
  have ⟨_, P, _, _, hP_not_norm, _, _, _, _, _⟩ := isTwoPrimeFamilyIV_iff.mp hFam
  have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := fun hbot ↦ hP_not_norm (hbot ▸ Subgroup.normal_bot)
  have hP_gt1 : 1 < Nat.card P := by
    have : Nontrivial P := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hP_ne_bot (eq_bot_iff.mpr fun x hx ↦
        Subgroup.mem_bot.mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : P) 1)))
    exact Finite.one_lt_card
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    omega
  have hpdvd_G : p ∣ Nat.card G :=
    (ha ▸ dvd_pow_self p ha_pos.ne').trans (Subgroup.card_subgroup_dvd_card _)
  exact isExponentCritical_of_no_pWitness hp hpdvd_G
    (no_pWitness_of_isTwoPrimeFamilyIV hp hq hpq hFam)

end ConverseLemmas

end Papers.arxiv_2401_07834
