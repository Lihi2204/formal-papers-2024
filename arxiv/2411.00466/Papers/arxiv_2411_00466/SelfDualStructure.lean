module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Dolinka, D. G. FitzGerald, James D.
   Mitchell, "Semirigidity and the enumeration of nilpotent semigroups of index three",
   arXiv:2411.00466v2, https://arxiv.org/abs/2411.00466, DOI:
   https://doi.org/10.1007/s00233-025-10608-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00466.ActionsSemirigidity
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Basic
public import PaperLib.Combinatorics.Enumerative.FriezePartition.Stabilized
public import PaperLib.Combinatorics.Enumerative.PartialPartition

import Mathlib.GroupTheory.Perm.Fin

/-!
# Self-Dual Partition Structure, Singular Cycles, and Parameter Counts

Formalization of Section 8a (`Semirigid_rev1.tex`, lines 806–903) from Igor Dolinka,
D. G. FitzGerald, and James D. Mitchell, *Semirigidity and the enumeration of nilpotent
semigroups of index three* (`arXiv:2411.00466v2`).

## Main declarations

- **$\pi\tau$-action and Lemma `\label{folk}`**: `piTauAct`, `piTauAct_sq`, `piTauAct_conj_smul`,
  `isSemirigidPart_twistPartition_iff`, `IsSemirigidPart.isBlockFixed_sq_of_piTauAct`,
  `card_quotient_involution`, `card_quotient_involution_subset`, `two_mul_tBarBar_eq`,
  `two_mul_sBarBar_eq`, `two_mul_equivClass_restrict_eq`.
- **Induced cycle involution & singular/regular dichotomy**: `piTauPerm`, `piTauPerm_sq`,
  `piTauPerm_smul`, `cycleTauInv`, `IsSingularCycle`, `IsRegularCycle`, `associatePairSetoid`,
  `associateMk`.
- **Singular cycle classification (`\label{sing}`)**: `panelOf`, `isSingularCycle_mk_iff`,
  `isSingularCycle_iff`, `singularCycles_panel_classification`, `card_singularCycles_in_panel`.
- **Repaired Theorem `\label{thm:C}` & counterexample**: `coveredCycles`,
  `IsSelfDualCyclePartition`, `selfDualCyclePartitionEquivSDO`, `CollapsedCycles`,
  `thmC_cycleEquiv`, `thmC_equiv`, `card_parts_thmC_equiv`, `even_card_parts_thmC_equiv_Q`,
  `card_parts_thmC_equiv_two_mul`, `thmC_semirigid_existsUnique`,
  `thmC_counterexample_omitting_selfDual`.
- **Cycle-type counts (`\label{thm:sap}`)**: `card_cycles_in_piPanel`,
  `card_singularCycles_eq_eta`, `card_associatePairs_eq_zeta`, `card_associatePairs_eq_sum_sort`,
  `card_collapsedCycles_eq`, `card_cycleQuotient_cAction_sq`.
-/

public section

namespace Papers.arxiv_2411_00466

open scoped Finset Nat Equiv.Perm
open Semigroup

/-! ### 1. The `πτ`-Action, Twist-Semirigidity, and Lemma `\label{folk}` -/

section PiTauAndFolk

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The twisted permutation action `(π, P) ↦ cAction X π • twistPartition P` corresponding to
`Pπτ` in right-action notation. -/
@[expose] def piTauAct (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    PartialFinpartition (Finset.univ : Finset (X × X)) :=
  cAction X π • twistPartition P
theorem piTauAct_def (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct π P = cAction X π • twistPartition P := rfl

/-- `piTauAct π` commutes with `twistPartition` via `cAction X π`. -/
theorem piTauAct_eq_twist_smul (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct π P = twistPartition (cAction X π • P) := by
  rw [piTauAct_def, smul_cAction_twistPartition]

/-- `piTauAct π` preserves the block count of `P`. -/
theorem card_parts_piTauAct (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    #(piTauAct π P).parts = #P.parts := by
  rw [piTauAct_def, smul_cAction_card_parts, card_parts_twistPartition]

/-- Applying `piTauAct π` twice agrees with the cartesian p-action of `π ^ 2`. -/
theorem piTauAct_sq (π : Equiv.Perm X) (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct π (piTauAct π P) = cAction X (π ^ 2) • P := by
  rw [piTauAct_def, piTauAct_def, ← smul_cAction_twistPartition, twistPartition_twistPartition,
    ← mul_smul, ← map_mul, sq]

/-- Conjugation equivariance of `piTauAct` along p-orbits. -/
theorem piTauAct_conj_smul (σ π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct (σ * π * σ⁻¹) (cAction X σ • P) = cAction X σ • piTauAct π P := by
  rw [piTauAct_def, piTauAct_def, ← smul_cAction_twistPartition, mul_assoc, map_mul, mul_smul,
    map_mul, mul_smul, ← mul_smul (cAction X σ⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- Invariance under `piTauAct` transfers along p-orbits via conjugation of `π`. -/
theorem piTauAct_conj_smul_eq_self_iff (σ π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct (σ * π * σ⁻¹) (cAction X σ • P) = cAction X σ • P ↔ piTauAct π P = P := by
  rw [piTauAct_conj_smul]
  exact ⟨fun h ↦ by simpa [← mul_smul, ← map_mul] using congrArg (cAction X σ⁻¹ • ·) h,
    congrArg (cAction X σ • ·)⟩

/-- `σ` acts semirigidly on `twistPartition P` iff `σ` acts semirigidly on `P`. -/
theorem isActSemirigid_twistPartition_iff (σ : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsActSemirigid σ (twistPartition P) ↔ IsActSemirigid σ P := by
  simp only [isActSemirigid_iff, twistPartition_parts, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun A _ ↦ ?_
  rw [show (A.image Prod.swap).image (cAction X σ) = (A.image (cAction X σ)).image Prod.swap by
    rw [Finset.image_image, Finset.image_image]; rfl]
  exact (Finset.image_injective Prod.swap_injective).eq_iff

private lemma smul_twistPartition_eq_iff (σ : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    cAction X σ • twistPartition P = twistPartition P ↔ cAction X σ • P = P := by
  rw [smul_cAction_twistPartition]
  exact ⟨fun h ↦ by simpa using congrArg twistPartition h, congrArg twistPartition⟩

/-- `twistPartition P` is semirigid iff `P` is semirigid. -/
theorem isSemirigidPart_twistPartition_iff
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsSemirigidPart (twistPartition P) ↔ IsSemirigidPart P := by
  simp only [isSemirigidPart_iff, smul_twistPartition_eq_iff, isActSemirigid_twistPartition_iff]

/-- `twistPartition P` is rigid iff `P` is rigid. -/
theorem isRigidPart_twistPartition_iff (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    IsRigidPart (twistPartition P) ↔ IsRigidPart P := by
  simp only [isRigidPart_iff, smul_twistPartition_eq_iff]

/-- Every semirigid partial partition fixed by `piTauAct π` is block-fixed under `π ^ 2`. -/
theorem IsSemirigidPart.isBlockFixed_sq_of_piTauAct {π : Equiv.Perm X}
    {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hSemi : IsSemirigidPart P) (hFix : piTauAct π P = P) :
    P.IsBlockFixed (cAction X (π ^ 2)) := hSemi (π ^ 2) (by rw [← piTauAct_sq, hFix, hFix])

end

/-- **Lemma (`\label{folk}`, general finite involution)**: Twice the number of involutive
orbits equals `Fintype.card α` plus the number of fixed points. -/
theorem card_quotient_involution {α : Type*} [Fintype α] {f : α → α}
    (hf : Function.Involutive f) :
    2 * Nat.card hf.OrbitQuotient = Fintype.card α + Nat.card {a : α // f a = a} := by
  have h := hf.two_mul_totalOrbitCount_eq_card_add_achiralCount
  rwa [hf.totalOrbitCount_def, hf.achiralCount_def, Nat.card_eq_fintype_card (α := α),
    Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Function.isAchiral_iff)] at h

/-- **Lemma (`\label{folk}`, invariant-subset form)**: Restriction of `card_quotient_involution`
to any `f`-invariant predicate `P`. -/
theorem card_quotient_involution_subset {α : Type*} [Finite α] {f : α → α}
    (hf : Function.Involutive f) {P : α → Prop} (hP : ∀ a, P (f a) ↔ P a) :
    2 * Nat.card (hf.involutive_restrict hP).OrbitQuotient =
      Nat.card {a : α // P a} + Nat.card {a : α // P a ∧ f a = a} := by
  have hid := (hf.involutive_restrict hP).two_mul_totalOrbitCount_eq_card_add_achiralCount
  have heq : {u : {a : α // P a} // Function.IsAchiral (hf.restrict hP) u} ≃
      {a : α // P a ∧ f a = a} :=
    ⟨fun u ↦ ⟨u.1.1, u.1.2, Function.isAchiral_iff.1 ((hf.isAchiral_restrict_iff hP).1 u.2)⟩,
     fun v ↦ ⟨⟨v.1, v.2.1⟩, (hf.isAchiral_restrict_iff hP).2 (Function.isAchiral_iff.2 v.2.2)⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rwa [Function.Involutive.totalOrbitCount_def, Function.Involutive.achiralCount_def,
    Nat.card_congr heq] at hid

/-- **Lemma (`\label{folk}`, all classes)**: `2 * tBarBar n = tBar n + tBarSD n`. -/
theorem two_mul_tBarBar_eq (n : ℕ) :
    2 * ThreeNilpSemigroup.tBarBar n = ThreeNilpSemigroup.tBar n + ThreeNilpSemigroup.tBarSD n :=
  ThreeNilpSemigroup.two_mul_tBarBar_eq_tBar_add_tBarSD n

/-- **Lemma (`\label{folk}`, semirigid classes)**: `2 * sBarBar n = sBar n + sBarSD n`. -/
theorem two_mul_sBarBar_eq (n : ℕ) :
    2 * ThreeNilpSemigroup.sBarBar n = ThreeNilpSemigroup.sBar n + ThreeNilpSemigroup.sBarSD n :=
  ThreeNilpSemigroup.two_mul_sBarBar_eq_sBar_add_sBarSD n

/-- **Lemma (`\label{folk}`, duality-closed class subset)**: Equivalence-class count identity on
any duality-closed subset `P` of `ThreeNilpSemigroup.IsoClass n`. -/
theorem two_mul_equivClass_restrict_eq {n : ℕ} (P : ThreeNilpSemigroup.IsoClass n → Prop)
    (hP : ∀ c, P (ThreeNilpSemigroup.IsoClass.dual n c) ↔ P c) :
    2 * Nat.card
        ((ThreeNilpSemigroup.IsoClass.dual_involutive n).involutive_restrict hP).OrbitQuotient =
      Nat.card {c : ThreeNilpSemigroup.IsoClass n // P c} +
        Nat.card {c : ThreeNilpSemigroup.IsoClass n //
          P c ∧ ThreeNilpSemigroup.IsSelfDualClass c} := by
  have h := card_quotient_involution_subset (ThreeNilpSemigroup.IsoClass.dual_involutive n) hP
  rwa [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    and_congr_right fun _ ↦ ThreeNilpSemigroup.isSelfDualClass_iff.symm)] at h

end PiTauAndFolk

/-! ### 2. The `πτ`-Permutation on `X × X` and Induced Cycle Involution -/

section CycleTauInvolution

open Equiv.Perm (CycleQuotient SameCycle cycleFinset cycleLen mem_cycleFinset)

/-- The permutation `Equiv.prodComm X X * cAction X π` on `X × X`,
sending `(x, y) ↦ (π y, π x)`. -/
@[expose] def piTauPerm {X : Type*} (π : Equiv.Perm X) : Equiv.Perm (X × X) :=
  Equiv.prodComm X X * cAction X π
theorem piTauPerm_def {X : Type*} (π : Equiv.Perm X) :
    piTauPerm π = Equiv.prodComm X X * cAction X π := rfl
@[simp, grind =] theorem piTauPerm_apply {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    piTauPerm π p = (π p.2, π p.1) := rfl
@[simp] theorem piTauPerm_symm_apply {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    (piTauPerm π).symm p = (π⁻¹ p.2, π⁻¹ p.1) := rfl

/-- The square of `piTauPerm π` equals `cAction X (π ^ 2)`. -/
theorem piTauPerm_sq {X : Type*} (π : Equiv.Perm X) :
    (piTauPerm π) ^ 2 = cAction X (π ^ 2) := by ext ⟨x, y⟩ <;> simp [sq]

/-- `piTauPerm π` commutes with `cAction X (π ^ 2)`. -/
theorem piTauPerm_comm_cAction_sq {X : Type*} (π : Equiv.Perm X) :
    Commute (piTauPerm π) (cAction X (π ^ 2)) := by
  rw [← piTauPerm_sq]; exact Commute.pow_right (Commute.refl _) 2

/-- `piTauPerm π` preserves and reflects `SameCycle` for `cAction X (π ^ 2)`. -/
theorem sameCycle_cAction_sq_piTauPerm_iff {X : Type*} (π : Equiv.Perm X) {p q : X × X} :
    (cAction X (π ^ 2)).SameCycle (piTauPerm π p) (piTauPerm π q) ↔
      (cAction X (π ^ 2)).SameCycle p q :=
  have hzk : ∀ (k : ℤ) (a : X × X), ((cAction X (π ^ 2) : Equiv.Perm (X × X)) ^ k)
      (piTauPerm π a) = piTauPerm π (((cAction X (π ^ 2) : Equiv.Perm (X × X)) ^ k) a) :=
    fun k a ↦ (DFunLike.congr_fun ((piTauPerm_comm_cAction_sq π).zpow_right k) a).symm
  ⟨fun ⟨k, hk⟩ ↦ ⟨k, (piTauPerm π).injective ((hzk k p).symm.trans hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, (hzk k p).trans (congrArg (piTauPerm π) hk)⟩⟩

/-- The involutive permutation induced by `piTauPerm π` on
`CycleQuotient (cAction X (π ^ 2))`. -/
@[expose] def cycleTauInv {X : Type*} (π : Equiv.Perm X) :
    Equiv.Perm (CycleQuotient (cAction X (π ^ 2))) :=
  let f := Quotient.map' (piTauPerm π) fun _ _ h ↦ (sameCycle_cAction_sq_piTauPerm_iff π).2 h
  let hinv : ∀ Γ, f (f Γ) = Γ := fun Γ ↦ Quotient.inductionOn Γ fun _ ↦ Quotient.sound <|
    Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, ← piTauPerm_sq, sq, Equiv.Perm.mul_apply]⟩
  ⟨f, f, hinv, hinv⟩
@[simp, grind =] theorem cycleTauInv_mk {X : Type*} (π : Equiv.Perm X) (p : X × X) :
    cycleTauInv π (Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) p) =
      Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (piTauPerm π p) := rfl

/-- `cycleTauInv π` is an involution on `CycleQuotient (cAction X (π ^ 2))`. -/
theorem cycleTauInv_involutive {X : Type*} (π : Equiv.Perm X) :
    Function.Involutive (cycleTauInv π) := (cycleTauInv π).left_inv
@[simp] theorem cycleTauInv_cycleTauInv {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) : cycleTauInv π (cycleTauInv π Γ) = Γ :=
  cycleTauInv_involutive π Γ
@[simp] theorem cycleTauInv_sq {X : Type*} (π : Equiv.Perm X) : (cycleTauInv π) ^ 2 = 1 :=
  Equiv.Perm.ext fun _ ↦ by simp [sq]
@[simp] theorem cycleTauInv_symm {X : Type*} (π : Equiv.Perm X) :
    (cycleTauInv π).symm = cycleTauInv π := rfl

/-- A `π ^ 2`-cycle `Γ` is *singular* if `cycleTauInv π Γ = Γ`. -/
@[expose] def IsSingularCycle {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) : Prop := cycleTauInv π Γ = Γ
theorem isSingularCycle_def {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) :
    IsSingularCycle π Γ = (cycleTauInv π Γ = Γ) := rfl
@[simp, grind =] theorem isSingularCycle_iff_eq {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} : IsSingularCycle π Γ ↔ cycleTauInv π Γ = Γ := Iff.rfl

/-- A `π ^ 2`-cycle `Γ` is *regular* if `cycleTauInv π Γ ≠ Γ`. -/
@[expose] def IsRegularCycle {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) : Prop := cycleTauInv π Γ ≠ Γ
theorem isRegularCycle_def {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) :
    IsRegularCycle π Γ = (cycleTauInv π Γ ≠ Γ) := rfl
@[simp, grind =] theorem isRegularCycle_iff_ne {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} : IsRegularCycle π Γ ↔ cycleTauInv π Γ ≠ Γ := Iff.rfl
theorem isRegularCycle_iff_not_isSingularCycle {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} :
    IsRegularCycle π Γ ↔ ¬ IsSingularCycle π Γ := Iff.rfl
theorem isSingularCycle_cycleTauInv_iff {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} :
    IsSingularCycle π (cycleTauInv π Γ) ↔ IsSingularCycle π Γ := by
  simp [isSingularCycle_iff_eq, eq_comm]
theorem isRegularCycle_cycleTauInv_iff {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} :
    IsRegularCycle π (cycleTauInv π Γ) ↔ IsRegularCycle π Γ := isSingularCycle_cycleTauInv_iff.not

/-- The setoid pairing regular `π ^ 2`-cycles `{Γ, cycleTauInv π Γ}` into associate pairs. -/
@[expose] def associatePairSetoid {X : Type*} (π : Equiv.Perm X) :
    Setoid {Γ : CycleQuotient (cAction X (π ^ 2)) // IsRegularCycle π Γ} where
  r Γ₁ Γ₂ := Γ₁.1 = Γ₂.1 ∨ Γ₂.1 = cycleTauInv π Γ₁.1
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (Or.inl ·.symm) fun h ↦ Or.inr (by rw [h, cycleTauInv_cycleTauInv]),
    fun h₁ h₂ ↦ by rcases h₁ with _ | _ <;> rcases h₂ with _ | _ <;>
      simp_all [cycleTauInv_cycleTauInv]⟩
theorem associatePairSetoid_rel_iff {X : Type*} {π : Equiv.Perm X}
    {Γ₁ Γ₂ : {Γ : CycleQuotient (cAction X (π ^ 2)) // IsRegularCycle π Γ}} :
    (associatePairSetoid π).r Γ₁ Γ₂ ↔ Γ₁.1 = Γ₂.1 ∨ Γ₂.1 = cycleTauInv π Γ₁.1 := Iff.rfl

/-- Canonical projection from regular `π ^ 2`-cycles to associate pairs. -/
@[expose] def associateMk {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) (h : IsRegularCycle π Γ) :
    Quotient (associatePairSetoid π) := Quotient.mk (associatePairSetoid π) ⟨Γ, h⟩
theorem associateMk_cycleTauInv {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) (h : IsRegularCycle π Γ) :
    associateMk π (cycleTauInv π Γ) (isRegularCycle_cycleTauInv_iff.2 h) = associateMk π Γ h :=
  Quotient.sound (Or.inr (cycleTauInv_cycleTauInv π Γ).symm)
theorem associateMk_eq_iff {X : Type*} {π : Equiv.Perm X}
    {Γ₁ Γ₂ : CycleQuotient (cAction X (π ^ 2))}
    {h₁ : IsRegularCycle π Γ₁} {h₂ : IsRegularCycle π Γ₂} :
    associateMk π Γ₁ h₁ = associateMk π Γ₂ h₂ ↔ Γ₁ = Γ₂ ∨ Γ₂ = cycleTauInv π Γ₁ := Quotient.eq

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The p-action of `piTauPerm π` coincides with `piTauAct π`. -/
theorem piTauPerm_smul (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauPerm π • P = piTauAct π P :=
  PartialFinpartition.ext_parts fun _ ↦ by
    simp only [piTauAct_def, PartialFinpartition.smul_parts, twistPartition_parts,
      Finset.image_image, Finset.mem_image]
    simp only [Function.comp_apply, Finset.image_image]; rfl
@[simp] theorem piTauAct_parts (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    (piTauAct π P).parts = P.parts.image (Finset.image (piTauPerm π)) := by
  rw [← piTauPerm_smul, PartialFinpartition.smul_parts]

/-- `piTauAct π P = P` iff every block of `P` maps to a block of `P` under `piTauPerm π`. -/
theorem piTauAct_eq_self_iff (π : Equiv.Perm X)
    (P : PartialFinpartition (Finset.univ : Finset (X × X))) :
    piTauAct π P = P ↔ ∀ B ∈ P.parts, B.image (piTauPerm π) ∈ P.parts :=
  ⟨fun h B hB ↦ h ▸ piTauAct_parts π P ▸ Finset.mem_image_of_mem _ hB, fun h ↦
    PartialFinpartition.parts_injective <| Finset.eq_of_subset_of_card_le (fun _ hC ↦ by
      rw [piTauAct_parts, Finset.mem_image] at hC; rcases hC with ⟨B, hB, rfl⟩; exact h B hB)
      (card_parts_piTauAct π P).symm.le⟩

/-- `piTauPerm π` sends the cycle finset of `Γ` onto the cycle finset of `cycleTauInv π Γ`. -/
theorem image_piTauPerm_cycleFinset (π : Equiv.Perm X) (Γ : CycleQuotient (cAction X (π ^ 2))) :
    (cycleFinset (cAction X (π ^ 2)) Γ).image (piTauPerm π) =
      cycleFinset (cAction X (π ^ 2)) (cycleTauInv π Γ) := by
  ext q; simp only [Finset.mem_image, mem_cycleFinset]
  exact ⟨fun ⟨p, hp, hq⟩ ↦ hq ▸ hp ▸ (cycleTauInv_mk π p).symm, fun hq ↦
    ⟨(piTauPerm π).symm q, (cycleTauInv π).injective <| by
      rw [cycleTauInv_mk, (piTauPerm π).apply_symm_apply, hq], (piTauPerm π).apply_symm_apply q⟩⟩

/-- `cycleTauInv π` preserves `π ^ 2`-cycle lengths. -/
theorem cycleLen_cycleTauInv (π : Equiv.Perm X) (Γ : CycleQuotient (cAction X (π ^ 2))) :
    cycleLen (cAction X (π ^ 2)) (cycleTauInv π Γ) = cycleLen (cAction X (π ^ 2)) Γ := by
  rw [Equiv.Perm.cycleLen_def, Equiv.Perm.cycleLen_def, ← image_piTauPerm_cycleFinset,
    Finset.card_image_of_injective _ (piTauPerm π).injective]

instance instDecidableIsSingularCycle (π : Equiv.Perm X) : DecidablePred (IsSingularCycle π) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))
instance instDecidableIsRegularCycle (π : Equiv.Perm X) : DecidablePred (IsRegularCycle π) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ≠ _))
instance instDecidableRelAssociatePairSetoid (π : Equiv.Perm X) :
    DecidableRel (associatePairSetoid π).r := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
instance instDecidableEqAssociatePair (π : Equiv.Perm X) :
    DecidableEq (Quotient (associatePairSetoid π)) :=
  @Quotient.decidableEq _ (associatePairSetoid π) (instDecidableRelAssociatePairSetoid π)
noncomputable instance instFintypeAssociatePair (π : Equiv.Perm X) :
    Fintype (Quotient (associatePairSetoid π)) :=
  @Quotient.fintype _ _ (associatePairSetoid π) (instDecidableRelAssociatePairSetoid π)

/-- Twice the number of associate pairs equals the number of regular `π ^ 2`-cycles. -/
theorem two_mul_card_associatePairs (π : Equiv.Perm X) :
    2 * Fintype.card (Quotient (associatePairSetoid π)) =
      #{Γ : CycleQuotient (cAction X (π ^ 2)) | IsRegularCycle π Γ} := by
  classical
  have hP : ∀ Γ, IsRegularCycle π (cycleTauInv π Γ) ↔ IsRegularCycle π Γ :=
    fun _ ↦ isRegularCycle_cycleTauInv_iff
  have hf := (cycleTauInv_involutive π).involutive_restrict hP
  have hq : Quotient (associatePairSetoid π) ≃ hf.OrbitQuotient := Quotient.congrRight
    fun _ _ ↦ by simp [associatePairSetoid_rel_iff, Function.Involutive.orbitRel_iff,
      Subtype.ext_iff, Function.Involutive.coe_restrict_apply]
  have hmain := card_quotient_involution_subset (cycleTauInv_involutive π) hP
  rw [@Nat.card_of_isEmpty {a // IsRegularCycle π a ∧ cycleTauInv π a = a}
    ⟨fun u ↦ u.2.1 u.2.2⟩, add_zero] at hmain
  rw [← Nat.card_eq_fintype_card, Nat.card_congr hq, hmain, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end

end CycleTauInvolution

/-! ### 3. Classification of Singular `π²`-Cycles (`\label{sing}`) -/

section SingularClassification

open Equiv.Perm (CycleQuotient SameCycle cycleFinset cycleLen mem_cycleFinset
  cycleFinset_nonempty cycleLen_pos pow_cycleLen_apply pow_apply_eq_pow_apply_iff_modEq
  existsUnique_lt_cycleLen_pow_eq apply_mem_cycleFinset_iff pow_apply_mem_cycleFinset_iff)

private lemma cAction_sq_natPow_apply {X : Type*} (π : Equiv.Perm X) (k : ℕ) (x y : X) :
    ((cAction X (π ^ 2) : Equiv.Perm (X × X)) ^ k) (x, y) =
      ((π ^ (2 * k)) x, (π ^ (2 * k)) y) := by rw [← map_pow, ← pow_mul, cAction_apply]
private lemma odd_two_mul_modEq_one {m : ℕ} (hm : Odd m) : 2 * ((m + 1) / 2) ≡ 1 [MOD m] := by
  obtain ⟨k, rfl⟩ := hm; change 2 * ((2 * k + 1 + 1) / 2) % (2 * k + 1) = 1 % (2 * k + 1)
  rw [show 2 * ((2 * k + 1 + 1) / 2) = (2 * k + 1) + 1 by omega, Nat.add_mod_left]

/-- The unique `π`-panel `(C₁, C₂)` containing the `π ^ 2`-cycle `Γ`. -/
@[expose] def panelOf {X : Type*} (π : Equiv.Perm X) (Γ : CycleQuotient (cAction X (π ^ 2))) :
    CycleQuotient π × CycleQuotient π :=
  Quotient.liftOn Γ (fun p ↦ (⟦p.1⟧, ⟦p.2⟧)) fun ⟨_, _⟩ ⟨_, _⟩ ⟨k, hk⟩ ↦ by
    rw [← map_zpow, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, cAction_apply,
      Prod.mk.injEq] at hk
    exact Prod.ext (Quotient.sound ⟨2 * k, hk.1⟩) (Quotient.sound ⟨2 * k, hk.2⟩)

@[simp, grind =] theorem panelOf_mk {X : Type*} (π : Equiv.Perm X) (x y : X) :
    panelOf π (Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (x, y)) =
      (Quotient.mk (SameCycle.setoid π) x, Quotient.mk (SameCycle.setoid π) y) := rfl

/-- Applying `cycleTauInv π` swaps the two `π`-cycle coordinates of `panelOf π`. -/
@[simp] theorem panelOf_cycleTauInv {X : Type*} (π : Equiv.Perm X)
    (Γ : CycleQuotient (cAction X (π ^ 2))) : panelOf π (cycleTauInv π Γ) = (panelOf π Γ).swap :=
  Quotient.inductionOn Γ fun ⟨_, _⟩ ↦ Prod.ext
    (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))
    (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))

/-- Every `π ^ 2`-cycle in an off-diagonal `π`-panel (`C₁ ≠ C₂`) is regular. -/
theorem isRegularCycle_of_panelOf_ne {X : Type*} {π : Equiv.Perm X}
    {Γ : CycleQuotient (cAction X (π ^ 2))} (hne : (panelOf π Γ).1 ≠ (panelOf π Γ).2) :
    IsRegularCycle π Γ := fun hSing ↦
  hne (Prod.ext_iff.1 (by simpa using congrArg (panelOf π) hSing)).1.symm

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- If `panelOf π Γ = (C₁, C₂)`, every `(x, y)` in `Γ` lies in
`cycleFinset π C₁ ×ˢ cycleFinset π C₂`. -/
theorem mem_cycleFinset_pi_of_panelOf {π : Equiv.Perm X} {Γ : CycleQuotient (cAction X (π ^ 2))}
    {C₁ C₂ : CycleQuotient π} (hΓ : panelOf π Γ = (C₁, C₂)) {x y : X}
    (hxy : (x, y) ∈ cycleFinset (cAction X (π ^ 2)) Γ) :
    x ∈ cycleFinset π C₁ ∧ y ∈ cycleFinset π C₂ := by
  simp only [mem_cycleFinset] at hxy ⊢; rw [← hxy, panelOf_mk, Prod.mk.injEq] at hΓ; exact hΓ

/-- `Γ` lies in the `π`-panel `C₁ × C₂` iff `panelOf π Γ = (C₁, C₂)`. -/
theorem cycleFinset_subset_piPanel_iff {π : Equiv.Perm X} {Γ : CycleQuotient (cAction X (π ^ 2))}
    {C₁ C₂ : CycleQuotient π} :
    cycleFinset (cAction X (π ^ 2)) Γ ⊆ cycleFinset π C₁ ×ˢ cycleFinset π C₂ ↔
      panelOf π Γ = (C₁, C₂) := by
  refine ⟨fun hsub ↦ ?_, fun hΓ ⟨_, _⟩ hxy ↦
    Finset.mem_product.2 (mem_cycleFinset_pi_of_panelOf hΓ hxy)⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hsub hxy); simp only [mem_cycleFinset] at hxy hx hy
  rw [← hxy, panelOf_mk, hx, hy]

/-- **Proposition (`\label{sing}`, point characterization)**: A `π ^ 2`-cycle represented by
`(x, y)` is singular iff `x` and `y` lie in the same `π`-cycle `C` of length `λ`, with either
`Odd λ` and `y = x` or `λ % 4 = 2` and `y = (π ^ (λ / 2)) x`. -/
theorem isSingularCycle_mk_iff (π : Equiv.Perm X) (x y : X) :
    IsSingularCycle π (Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (x, y)) ↔
      Quotient.mk (SameCycle.setoid π) y = Quotient.mk (SameCycle.setoid π) x ∧
        ((Odd (cycleLen π (Quotient.mk (SameCycle.setoid π) x)) ∧ y = x) ∨
          (cycleLen π (Quotient.mk (SameCycle.setoid π) x) % 4 = 2 ∧
            y = (π ^ (cycleLen π (Quotient.mk (SameCycle.setoid π) x) / 2)) x)) := by
  set C := Quotient.mk (SameCycle.setoid π) x; set lam := cycleLen π C
  have hxC : x ∈ cycleFinset π C := mem_cycleFinset.2 rfl; have hlam_pos := cycleLen_pos π C
  constructor
  · intro hSing; have hpan := congrArg (panelOf π) hSing
    rw [panelOf_cycleTauInv, panelOf_mk, Prod.swap_prod_mk, Prod.mk.injEq] at hpan
    refine ⟨hpan.1, ?_⟩
    obtain ⟨d, ⟨hd_lt, rfl⟩, -⟩ := existsUnique_lt_cycleLen_pow_eq hxC (mem_cycleFinset.2 hpan.1)
    obtain ⟨k, hk⟩ := SameCycle.exists_nat_pow_eq (Quotient.exact hSing.symm)
    rw [cAction_sq_natPow_apply, piTauPerm_apply, Prod.mk.injEq] at hk; dsimp only at hk
    have hm1 : 2 * k ≡ d + 1 [MOD lam] := (pow_apply_eq_pow_apply_iff_modEq hxC).1
      (by rw [hk.1, add_comm d 1, pow_add, Equiv.Perm.mul_apply, pow_one])
    have hm2 : 2 * k + d ≡ 1 [MOD lam] := (pow_apply_eq_pow_apply_iff_modEq hxC).1
      (by rw [pow_add, Equiv.Perm.mul_apply, hk.2, pow_one])
    have hdvd : lam ∣ 2 * d := Nat.modEq_zero_iff_dvd.1 <| ((show 2 * d + 1 ≡ 0 + 1 [MOD lam]
      from by rw [show 2 * d + 1 = d + 1 + d by omega, zero_add]
              exact (hm1.symm.add_right d).trans hm2).add_right_cancel' 1)
    by_cases hodd : Odd lam
    · exact Or.inl ⟨hodd, by rw [Nat.eq_zero_of_dvd_of_lt
        ((Nat.coprime_two_right.2 hodd).dvd_of_dvd_mul_left hdvd) hd_lt]; rfl⟩
    · right; obtain ⟨m, hm⟩ := even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 hodd)
      have h2m : (2 * k) % 2 = (d + 1) % 2 := Nat.ModEq.of_dvd (hm ▸ dvd_mul_right 2 m) hm1
      obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left two_pos).1 (hm ▸ hdvd)
      rcases q with _ | _ | q
      · rw [mul_zero] at hq; rw [hq] at h2m; omega
      · exact ⟨by rw [hq, zero_add, mul_one] at h2m; omega,
          by rw [hq, zero_add, mul_one, show lam / 2 = m by omega]⟩
      · rw [hq, show m * (q + 1 + 1) = m * q + 2 * m by ring] at hd_lt; omega
  · rintro ⟨_, ⟨hodd, hy⟩ | ⟨h4, hy⟩⟩ <;>
      rw [isSingularCycle_iff_eq, cycleTauInv_mk, Quotient.eq]
    · refine SameCycle.symm ⟨((lam + 1) / 2 : ℕ), ?_⟩
      rw [zpow_natCast, cAction_sq_natPow_apply, hy, piTauPerm_apply,
        show (π ^ (2 * ((lam + 1) / 2))) x = π x by
          simpa [pow_one] using
            (pow_apply_eq_pow_apply_iff_modEq hxC).2 (odd_two_mul_modEq_one hodd)]
    · refine SameCycle.symm ⟨((lam / 2 + 1) / 2 : ℕ), ?_⟩
      rw [zpow_natCast, cAction_sq_natPow_apply, hy, piTauPerm_apply,
        show 2 * ((lam / 2 + 1) / 2) = lam / 2 + 1 by omega]
      exact Prod.ext (by dsimp; rw [pow_succ', Equiv.Perm.mul_apply]) <| by
        dsimp; rw [← Equiv.Perm.mul_apply, ← pow_add, show lam / 2 + 1 + lam / 2 =
          cycleLen π C + 1 by omega, pow_succ', Equiv.Perm.mul_apply, pow_cycleLen_apply hxC]

/-- **Proposition (`\label{sing}`, global characterization)**: A `π ^ 2`-cycle `Γ` is singular iff
it lies in a diagonal `π`-panel and every `(x, y) ∈ Γ` satisfies `y = x` (for odd `λ`) or
`y = (π ^ (λ / 2)) x` (for `λ % 4 = 2`). -/
theorem isSingularCycle_iff (π : Equiv.Perm X) (Γ : CycleQuotient (cAction X (π ^ 2))) :
    IsSingularCycle π Γ ↔ (panelOf π Γ).1 = (panelOf π Γ).2 ∧
      ∀ p ∈ cycleFinset (cAction X (π ^ 2)) Γ,
        let lam := cycleLen π (Quotient.mk (SameCycle.setoid π) p.1)
        (Odd lam ∧ p.2 = p.1) ∨ (lam % 4 = 2 ∧ p.2 = (π ^ (lam / 2)) p.1) := by
  refine ⟨fun hSing ↦ ⟨(Prod.ext_iff.1 (by simpa using congrArg (panelOf π) hSing)).1.symm,
    fun ⟨x, y⟩ hxy ↦ ((isSingularCycle_mk_iff π x y).1 ((mem_cycleFinset.1 hxy) ▸ hSing)).2⟩,
    fun ⟨hpan, hall⟩ ↦ ?_⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
  have hΓ := mem_cycleFinset.1 hxy
  rw [← hΓ, isSingularCycle_mk_iff]; rw [← hΓ, panelOf_mk] at hpan; exact ⟨hpan.symm, hall _ hxy⟩

private lemma singular_cond {π : Equiv.Perm X} {Γ : CycleQuotient (cAction X (π ^ 2))}
    {C : CycleQuotient π} (hSing : IsSingularCycle π Γ) (hpan : panelOf π Γ = (C, C))
    {u v : X} (huv : (u, v) ∈ cycleFinset (cAction X (π ^ 2)) Γ) :
    (Odd (cycleLen π C) ∧ v = u) ∨ (cycleLen π C % 4 = 2 ∧ v = (π ^ (cycleLen π C / 2)) u) := by
  have h := ((isSingularCycle_iff π Γ).1 hSing).2 (u, v) huv
  rwa [mem_cycleFinset.1 (mem_cycleFinset_pi_of_panelOf hpan huv).1] at h

/-- **Proposition (`\label{sing}`, complete panel classification)**:
1. Off-diagonal panels contain `0` singular cycles.
2. Each odd-length `π`-cycle `C` (`Odd λ`) contains a unique singular `π ^ 2`-cycle `Γ`, and `Γ`
   is diagonal (`∀ p ∈ Γ, p.1 = p.2`).
3. Each twice-odd `π`-cycle `C` (`λ % 4 = 2`) contains exactly `2` singular `π ^ 2`-cycles,
   namely `{(x, (π ^ (λ / 2)) x) • ⟨π ^ 2⟩}` and its `π`-shift, both non-diagonal.
4. Each `π`-cycle with `λ % 4 = 0` contains `0` singular cycles. -/
theorem singularCycles_panel_classification (π : Equiv.Perm X) :
    (∀ C₁ C₂ : CycleQuotient π, C₁ ≠ C₂ → ∀ Γ, panelOf π Γ = (C₁, C₂) → ¬ IsSingularCycle π Γ) ∧
    (∀ C : CycleQuotient π, Odd (cycleLen π C) →
      ∃! Γ : CycleQuotient (cAction X (π ^ 2)), panelOf π Γ = (C, C) ∧ IsSingularCycle π Γ ∧
        ∀ p ∈ cycleFinset (cAction X (π ^ 2)) Γ, p.1 = p.2) ∧
    (∀ C : CycleQuotient π, cycleLen π C % 4 = 2 → ∀ x ∈ cycleFinset π C,
      let lam := cycleLen π C
      let Γ₀ := Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (x, (π ^ (lam / 2)) x)
      let Γ₁ := Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (π x, π ((π ^ (lam / 2)) x))
      Γ₀ ≠ Γ₁ ∧ (∀ p ∈ cycleFinset (cAction X (π ^ 2)) Γ₀, p.1 ≠ p.2) ∧
        (∀ p ∈ cycleFinset (cAction X (π ^ 2)) Γ₁, p.1 ≠ p.2) ∧
        {Γ : CycleQuotient (cAction X (π ^ 2)) |
          panelOf π Γ = (C, C) ∧ IsSingularCycle π Γ} = {Γ₀, Γ₁}) ∧
    (∀ C : CycleQuotient π, cycleLen π C % 4 = 0 →
      ∀ Γ, panelOf π Γ = (C, C) → ¬ IsSingularCycle π Γ) := by
  refine ⟨fun _ _ hne _ hpan hSing ↦ isRegularCycle_of_panelOf_ne (hpan ▸ hne) hSing,
    fun C hodd ↦ ?_, fun C h4 x hxC ↦ ?_, fun C h4 Γ hpan hSing ↦ ?_⟩
  · obtain ⟨x, hxC⟩ := cycleFinset_nonempty π C; have hxmk := mem_cycleFinset.1 hxC
    let Γ₀ := Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))) (x, x)
    have hS0 : IsSingularCycle π Γ₀ :=
      (isSingularCycle_mk_iff π x x).2 ⟨rfl, Or.inl ⟨hxmk ▸ hodd, rfl⟩⟩
    have hP0 : panelOf π Γ₀ = (C, C) := by rw [panelOf_mk, hxmk]
    refine ⟨Γ₀, ⟨hP0, hS0, fun _ h ↦ (singular_cond hS0 hP0 h).elim (·.2.symm)
      fun _ ↦ by obtain ⟨_, _⟩ := hodd; omega⟩, fun Γ' ⟨hpan', hSing', _⟩ ↦ ?_⟩
    obtain ⟨⟨u, v⟩, huv⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ'
    obtain rfl : v = u :=
      (singular_cond hSing' hpan' huv).elim (·.2) fun _ ↦ by obtain ⟨_, _⟩ := hodd; omega
    obtain ⟨i, ⟨_, rfl⟩, -⟩ :=
      existsUnique_lt_cycleLen_pow_eq hxC (mem_cycleFinset_pi_of_panelOf hpan' huv).1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (π ^ (2 * k)) x = (π ^ i) x :=
      (Nat.even_or_odd i).elim (fun ⟨q, h⟩ ↦ ⟨q, by rw [h, two_mul]⟩) fun ⟨m, h⟩ ↦
        let ⟨k, _⟩ := hodd; ⟨m + k + 1, by rw [h, show 2 * (m + k + 1) = (2 * m + 1) +
          cycleLen π C by omega, pow_add, Equiv.Perm.mul_apply, pow_cycleLen_apply hxC]⟩
    rw [← mem_cycleFinset.1 huv, Quotient.eq]
    exact SameCycle.symm ⟨(k : ℤ), by rw [zpow_natCast, cAction_sq_natPow_apply, hk]⟩
  · intro lam Γ₀ Γ₁; have hxmk := mem_cycleFinset.1 hxC
    have hp := mem_cycleFinset.1 ((pow_apply_mem_cycleFinset_iff π C (lam / 2) x).2 hxC)
    have hpx := mem_cycleFinset.1 ((apply_mem_cycleFinset_iff π C x).2 hxC)
    have hp1 := mem_cycleFinset.1 ((apply_mem_cycleFinset_iff π C _).2 (mem_cycleFinset.2 hp))
    have hP0 : panelOf π Γ₀ = (C, C) := by rw [panelOf_mk, hxmk, hp]
    have hP1 : panelOf π Γ₁ = (C, C) := by rw [panelOf_mk, hpx, hp1]
    have hS0 : IsSingularCycle π Γ₀ := (isSingularCycle_mk_iff π _ _).2
      ⟨hp.trans hxmk.symm, Or.inr ⟨hxmk ▸ h4, by rw [hxmk]⟩⟩
    have hS1 : IsSingularCycle π Γ₁ := (isSingularCycle_mk_iff π _ _).2 ⟨hp1.trans hpx.symm,
      Or.inr ⟨hpx ▸ h4, by rw [hpx, ← Equiv.Perm.mul_apply, ← pow_succ', pow_succ,
        Equiv.Perm.mul_apply]⟩⟩
    have hnondiag : ∀ Γ, IsSingularCycle π Γ → panelOf π Γ = (C, C) →
        ∀ p ∈ cycleFinset (cAction X (π ^ 2)) Γ, p.1 ≠ p.2 := fun Γ hS hP ⟨u, v⟩ huv heq ↦ by
      rcases singular_cond hS hP huv with ⟨⟨_, _⟩, _⟩ | ⟨_, hvu⟩; · omega
      have hmod := (pow_apply_eq_pow_apply_iff_modEq (mem_cycleFinset_pi_of_panelOf hP huv).1).1
        (by simpa using hvu.symm.trans heq.symm : (π ^ (lam / 2)) u = (π ^ 0) u)
      change (lam / 2) % lam = 0 % lam at hmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hmod; omega
    refine ⟨fun h ↦ ?_, hnondiag Γ₀ hS0 hP0, hnondiag Γ₁ hS1 hP1, Set.ext fun Γ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := SameCycle.exists_nat_pow_eq (Quotient.exact h)
      rw [cAction_sq_natPow_apply, Prod.mk.injEq] at hm
      have h2 := Nat.ModEq.of_dvd (by omega : 2 ∣ lam) ((pow_apply_eq_pow_apply_iff_modEq hxC).1
        (by simpa using hm.1 : (π ^ (2 * m)) x = (π ^ 1) x))
      change (2 * m) % 2 = 1 % 2 at h2; omega
    · simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ h.elim (· ▸ ⟨hP0, hS0⟩) (· ▸ ⟨hP1, hS1⟩)⟩
      rintro ⟨hpan, hSing⟩; obtain ⟨⟨u, v⟩, huv⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
      have hvu : v = (π ^ (lam / 2)) u :=
        (singular_cond hSing hpan huv).elim (fun ⟨⟨_, _⟩, _⟩ ↦ by omega) (·.2)
      obtain ⟨i, ⟨_, rfl⟩, -⟩ :=
        existsUnique_lt_cycleLen_pow_eq hxC (mem_cycleFinset_pi_of_panelOf hpan huv).1
      have hcomm : (π ^ (lam / 2)) ((π ^ i) x) = (π ^ i) ((π ^ (lam / 2)) x) := by
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_add, ← pow_add, add_comm]
      rw [(mem_cycleFinset.1 huv).symm]; rcases Nat.even_or_odd i with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl <| Quotient.sound (SameCycle.symm ⟨(q : ℤ), by
          rw [zpow_natCast, cAction_sq_natPow_apply, hvu, hcomm, two_mul]⟩)
      · exact Or.inr <| Quotient.sound (SameCycle.symm ⟨(q : ℤ), by rw [zpow_natCast,
          cAction_sq_natPow_apply, hvu, hcomm, ← Equiv.Perm.mul_apply, ← pow_succ,
          ← Equiv.Perm.mul_apply, ← pow_succ]⟩)
  · obtain ⟨⟨_, _⟩, hxy⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
    rcases singular_cond hSing hpan hxy with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ <;> omega

/-- Exact count of singular `π ^ 2`-cycles inside any `π`-panel `(C₁, C₂)`. -/
theorem card_singularCycles_in_panel (π : Equiv.Perm X) (C₁ C₂ : CycleQuotient π) :
    #{Γ : CycleQuotient (cAction X (π ^ 2)) | panelOf π Γ = (C₁, C₂) ∧ IsSingularCycle π Γ} =
      if C₁ = C₂ then
        (if cycleLen π C₁ % 4 = 2 then 2 else if Even (cycleLen π C₁) then 0 else 1)
      else 0 := by
  have hcls := singularCycles_panel_classification π; split_ifs with hC h2 hev
  · subst hC; obtain ⟨x, hxC⟩ := cycleFinset_nonempty π C₁
    obtain ⟨hne, _, _, hset⟩ := hcls.2.2.1 C₁ h2 x hxC
    rw [show (Finset.univ.filter fun Γ ↦ panelOf π Γ = (C₁, C₁) ∧ IsSingularCycle π Γ) =
        {Quotient.mk _ (x, (π ^ (cycleLen π C₁ / 2)) x),
         Quotient.mk _ (π x, π ((π ^ (cycleLen π C₁ / 2)) x))} from by
      ext Γ; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        using Set.ext_iff.1 hset Γ, Finset.card_pair hne]
  · subst hC; exact Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun Γ _ h ↦
      hcls.2.2.2 C₁ (by obtain ⟨_, _⟩ := even_iff_two_dvd.1 hev; omega) Γ h.1 h.2
  · subst hC; obtain ⟨Γ₀, hΓ₀, huniq⟩ := hcls.2.1 C₁ (Nat.not_even_iff_odd.1 hev)
    refine Finset.card_eq_one.2 ⟨Γ₀, Finset.ext fun Γ ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ huniq Γ ⟨h.1, h.2, fun p hp ↦ (singular_cond h.2 h.1 hp).elim (·.2.symm)
      (fun h4 ↦ absurd h4.1 h2)⟩, fun h ↦ h ▸ ⟨hΓ₀.1, hΓ₀.2.1⟩⟩
  · exact Finset.card_eq_zero.2 <|
      Finset.filter_eq_empty_iff.2 fun _ _ h ↦ hcls.1 C₁ C₂ hC _ h.1 h.2

end

end SingularClassification

/-! ### 4. Repaired Theorem `\label{thm:C}` and Explicit Counterexample -/

section TheoremC

open Equiv.Perm (CycleQuotient SameCycle cycleFinset mem_cycleFinset cycleFinset_nonempty
  apply_mem_cycleFinset_iff)

section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The `Finset` of regular `π ^ 2`-cycles covered by a subset `S_Q` of associate pairs. -/
@[expose] def coveredCycles (π : Equiv.Perm X) (S_Q : Finset (Quotient (associatePairSetoid π))) :
    Finset (CycleQuotient (cAction X (π ^ 2))) :=
  Finset.univ.filter fun Γ ↦ ∃ h : IsRegularCycle π Γ, associateMk π Γ h ∈ S_Q

theorem mem_coveredCycles {π : Equiv.Perm X} {S_Q : Finset (Quotient (associatePairSetoid π))}
    {Γ : CycleQuotient (cAction X (π ^ 2))} :
    Γ ∈ coveredCycles π S_Q ↔ ∃ h : IsRegularCycle π Γ, associateMk π Γ h ∈ S_Q := by
  simp [coveredCycles]
@[simp] theorem cycleTauInv_mem_coveredCycles_iff {π : Equiv.Perm X}
    {S_Q : Finset (Quotient (associatePairSetoid π))} {Γ : CycleQuotient (cAction X (π ^ 2))} :
    cycleTauInv π Γ ∈ coveredCycles π S_Q ↔ Γ ∈ coveredCycles π S_Q := by
  simp only [mem_coveredCycles, isRegularCycle_cycleTauInv_iff]
  exact exists_congr fun _ ↦ by rw [associateMk_cycleTauInv]

/-- Self-dual matching-orthogonal condition on a total partition `Q` of `coveredCycles π S_Q`. -/
@[expose] def IsSelfDualCyclePartition (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) (Q : Finpartition (coveredCycles π S_Q)) :
    Prop :=
  (∀ B ∈ Q.parts, B.image (cycleTauInv π) ∈ Q.parts) ∧
    (∀ B ∈ Q.parts, ∀ Γ ∈ B, cycleTauInv π Γ ∉ B)
theorem isSelfDualCyclePartition_def (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) (Q : Finpartition (coveredCycles π S_Q)) :
    IsSelfDualCyclePartition π S_Q Q = ((∀ B ∈ Q.parts, B.image (cycleTauInv π) ∈ Q.parts) ∧
      (∀ B ∈ Q.parts, ∀ Γ ∈ B, cycleTauInv π Γ ∉ B)) := rfl
@[simp, grind =] theorem isSelfDualCyclePartition_iff {π : Equiv.Perm X}
    {S_Q : Finset (Quotient (associatePairSetoid π))} {Q : Finpartition (coveredCycles π S_Q)} :
    IsSelfDualCyclePartition π S_Q Q ↔ (∀ B ∈ Q.parts, B.image (cycleTauInv π) ∈ Q.parts) ∧
      (∀ B ∈ Q.parts, ∀ Γ ∈ B, cycleTauInv π Γ ∉ B) := Iff.rfl
instance instDecidableIsSelfDualCyclePartition (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) (Q : Finpartition (coveredCycles π S_Q)) :
    Decidable (IsSelfDualCyclePartition π S_Q Q) :=
  decidable_of_iff' _ isSelfDualCyclePartition_iff

end

private abbrev C2Q {X : Type*} (π : Equiv.Perm X) := CycleQuotient (cAction X (π ^ 2))
private abbrev APSet {X : Type*} (π : Equiv.Perm X) := Finset (Quotient (associatePairSetoid π))
private noncomputable def sdoFwd {X : Type*} (π : Equiv.Perm X) (S_Q : APSet π)
    (p : S_Q × Bool) : C2Q π :=
  if p.2 then cycleTauInv π (Quotient.out p.1.1).1 else (Quotient.out p.1.1).1
private lemma sdoFwd_dual {X : Type*} (π : Equiv.Perm X) (S_Q : APSet π) (p : S_Q × Bool) :
    sdoFwd π S_Q (Prod.map id not p) = cycleTauInv π (sdoFwd π S_Q p) := by
  rcases p with ⟨_, _ | _⟩ <;> simp [sdoFwd]
private lemma sdoFwd_mk {X : Type*} (π : Equiv.Perm X) (S_Q : APSet π) (a : S_Q) (b : Bool) :
    ∃ h : IsRegularCycle π (sdoFwd π S_Q (a, b)), associateMk π (sdoFwd π S_Q (a, b)) h = a.1 :=
  b.casesOn ⟨(Quotient.out a.1).2, Quotient.out_eq a.1⟩
    ⟨isRegularCycle_cycleTauInv_iff.2 (Quotient.out a.1).2,
      (associateMk_cycleTauInv π _ _).trans (Quotient.out_eq a.1)⟩
private lemma sdoFwd_inj {X : Type*} (π : Equiv.Perm X) (S_Q : APSet π) :
    Function.Injective (sdoFwd π S_Q) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain ⟨_, hm₁⟩ := sdoFwd_mk π S_Q a₁ b₁; obtain ⟨_, hm₂⟩ := sdoFwd_mk π S_Q a₂ b₂
  obtain rfl : a₁ = a₂ :=
    Subtype.ext (hm₁.symm.trans ((associateMk_eq_iff.2 (Or.inl h)).trans hm₂))
  cases b₁ <;> cases b₂ <;> first | rfl | exact absurd h (Quotient.out a₁.1).2 |
    exact absurd h.symm (Quotient.out a₁.1).2

private lemma supIndep_image {α β : Type*} [DecidableEq β] {s : Finset (Finset α)}
    {f : Finset α → Finset β} (h : ∀ A₁ ∈ s, ∀ A₂ ∈ s, ∀ x, x ∈ f A₁ → x ∈ f A₂ → A₁ = A₂) :
    (s.image f).SupIndep id :=
  Finset.supIndep_iff_pairwiseDisjoint.2 fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.2 fun x
    hx₁ hx₂ ↦ let ⟨_, hA₁, e₁⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₁)
    let ⟨_, hA₂, e₂⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h₂)
    hne (e₁ ▸ e₂ ▸ congrArg f (h _ hA₁ _ hA₂ x (e₁ ▸ hx₁) (e₂ ▸ hx₂)))
private lemma bot_notMem_image {α β : Type*} [DecidableEq β] {s : Finset (Finset α)}
    {f : Finset α → Finset β} (h : ∀ A ∈ s, (f A).Nonempty) : ⊥ ∉ s.image f := fun hm ↦
  let ⟨A, hA, hAe⟩ := Finset.mem_image.1 hm; let ⟨x, hx⟩ := h A hA
  Finset.notMem_empty x (Finset.bot_eq_empty ▸ hAe ▸ hx)

private def finpartitionMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {s : Finset α} {t : Finset β} (f : α → β) (hf : Function.Injective f) (hs : s.image f = t)
    (Q : Finpartition s) : Finpartition t where
  parts := Q.parts.image (Finset.image f)
  supIndep := supIndep_image fun _ h₁ _ h₂ _ hx₁ hx₂ ↦
    let ⟨_, ha₁, e₁⟩ := Finset.mem_image.1 hx₁; let ⟨_, ha₂, e₂⟩ := Finset.mem_image.1 hx₂
    Q.eq_of_mem_parts h₁ h₂ ha₁ ((hf (e₁.trans e₂.symm)).symm ▸ ha₂)
  sup_parts := by
    rw [← hs, Finset.sup_image, Function.id_comp]; ext b
    simp only [Finset.mem_sup, Finset.mem_image]
    exact ⟨fun ⟨_, hC, a, haC, ha⟩ ↦ ⟨a, Q.le hC haC, ha⟩,
      fun ⟨a, ha, hab⟩ ↦ let ⟨C, hC, haC⟩ := Q.exists_mem ha; ⟨C, hC, a, haC, hab⟩⟩
  bot_notMem := fun h ↦
    let ⟨C, hC, hCe⟩ := Finset.mem_image.1 h; Q.ne_empty hC (Finset.image_eq_empty.1 hCe)

section
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma sdoFwd_mem (π : Equiv.Perm X) (S_Q : APSet π) (p : S_Q × Bool) :
    sdoFwd π S_Q p ∈ coveredCycles π S_Q :=
  let ⟨h, hm⟩ := sdoFwd_mk π S_Q p.1 p.2; mem_coveredCycles.2 ⟨h, hm ▸ p.1.2⟩
private lemma sdoFwd_surj (π : Equiv.Perm X) (S_Q : APSet π) {Γ : C2Q π}
    (hΓ : Γ ∈ coveredCycles π S_Q) : ∃ p : S_Q × Bool, sdoFwd π S_Q p = Γ :=
  let ⟨hreg, ha⟩ := mem_coveredCycles.1 hΓ; let a : S_Q := ⟨associateMk π Γ hreg, ha⟩
  (Quotient.exact (Quotient.out_eq a.1).symm).elim (fun h ↦ ⟨(a, false), h.symm⟩)
    fun h ↦ ⟨(a, true), (congrArg (cycleTauInv π) h).trans (cycleTauInv_cycleTauInv π Γ)⟩
private lemma image_sdoFwd_univ (π : Equiv.Perm X) (S_Q : APSet π) :
    (Finset.univ : Finset (S_Q × Bool)).image (sdoFwd π S_Q) = coveredCycles π S_Q :=
  Finset.ext fun _ ↦ ⟨fun h ↦ let ⟨_, _, hp⟩ := Finset.mem_image.1 h; hp ▸ sdoFwd_mem π S_Q _,
    fun hΓ ↦ let ⟨p, hp⟩ := sdoFwd_surj π S_Q hΓ; Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩⟩

/-- Cardinality of `coveredCycles π S_Q` is `2 * #S_Q`. -/
theorem card_coveredCycles (π : Equiv.Perm X) (S_Q : Finset (Quotient (associatePairSetoid π))) :
    #(coveredCycles π S_Q) = 2 * #S_Q := by
  rw [← image_sdoFwd_univ, Finset.card_image_of_injective _ (sdoFwd_inj π S_Q), Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_coe, mul_comm]

private lemma image_filter_sdoFwd (π : Equiv.Perm X) (S_Q : APSet π) {B : Finset (C2Q π)}
    (hB : B ⊆ coveredCycles π S_Q) :
    (Finset.univ.filter fun p ↦ sdoFwd π S_Q p ∈ B).image (sdoFwd π S_Q) = B := Finset.ext fun _ ↦
  ⟨fun h ↦ let ⟨_, hp, heq⟩ := Finset.mem_image.1 h; heq ▸ (Finset.mem_filter.1 hp).2,
   fun hΓ ↦ let ⟨p, hp⟩ := sdoFwd_surj π S_Q (hB hΓ)
     Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.symm ▸ hΓ⟩, hp⟩⟩

/-- Canonical bijection between self-dual orthogonal partitions on `coveredCycles π S_Q` and
`Finpartition.IsSelfDualOrthogonal` on `S_Q × Bool`. -/
noncomputable def selfDualCyclePartitionEquivSDO (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) :
    {Q : Finpartition (coveredCycles π S_Q) // IsSelfDualCyclePartition π S_Q Q} ≃
      {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) // Q.IsSelfDualOrthogonal} := by
  have hflt : ∀ C : Finset (S_Q × Bool), (Finset.univ.filter fun p ↦
      sdoFwd π S_Q p ∈ C.image (sdoFwd π S_Q)) = C := fun C ↦ by
    ext p; simp [(sdoFwd_inj π S_Q).eq_iff]
  refine
    { toFun := fun Q ↦
        ⟨{ parts := Q.1.parts.image fun B ↦ Finset.univ.filter fun p ↦ sdoFwd π S_Q p ∈ B
           supIndep := supIndep_image fun _ h₁ _ h₂ _ hp₁ hp₂ ↦
             Q.1.eq_of_mem_parts h₁ h₂ (Finset.mem_filter.1 hp₁).2 (Finset.mem_filter.1 hp₂).2
           sup_parts := Finset.ext fun p ↦ by
             simpa [Finset.sup_image] using Q.1.exists_mem (sdoFwd_mem π S_Q p)
           bot_notMem := bot_notMem_image fun B hB ↦
             let ⟨_, hΓ⟩ := Q.1.nonempty_of_mem_parts hB
             let ⟨p, hp⟩ := sdoFwd_surj π S_Q (Q.1.le hB hΓ)
             ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.symm ▸ hΓ⟩⟩ },
         Finpartition.isSelfDualOrthogonal_iff.2 ⟨fun _ hC ↦ ?_, fun _ hC a ⟨hf, ht⟩ ↦ ?_⟩⟩
      invFun := fun Q ↦
        ⟨finpartitionMap (sdoFwd π S_Q) (sdoFwd_inj π S_Q) (image_sdoFwd_univ π S_Q) Q.1,
         isSelfDualCyclePartition_iff.2 ⟨fun _ hB ↦ ?_, fun _ hB Γ hΓB hdualΓ ↦ ?_⟩⟩
      left_inv := fun Q ↦ Subtype.ext <| Finpartition.ext <| Finset.ext fun _ ↦ by
        simp only [Finset.mem_image, finpartitionMap]
        exact ⟨fun ⟨_, ⟨_, hB₀, rfl⟩, h⟩ ↦ (image_filter_sdoFwd π S_Q (Q.1.le hB₀) ▸ h) ▸ hB₀,
          fun hB ↦ ⟨_, ⟨_, hB, rfl⟩, image_filter_sdoFwd π S_Q (Q.1.le hB)⟩⟩
      right_inv := fun Q ↦ Subtype.ext <| Finpartition.ext <| Finset.ext fun _ ↦ by
        simp only [Finset.mem_image, finpartitionMap]
        exact ⟨fun ⟨_, ⟨_, hC₀, rfl⟩, h⟩ ↦ (hflt _ ▸ h) ▸ hC₀,
          fun hC ↦ ⟨_, ⟨_, hC, rfl⟩, hflt _⟩⟩ }
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hC
    refine Finset.mem_image.2 ⟨B.image (cycleTauInv π), Q.2.1 B hB, Finset.ext fun _ ↦ ?_⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨Γ, hΓB, hΓeq⟩ ↦ let ⟨q, hq⟩ := sdoFwd_surj π S_Q (Q.1.le hB hΓB)
        ⟨q, hq.symm ▸ hΓB, sdoFwd_inj π S_Q (by rw [sdoFwd_dual, hq, hΓeq])⟩,
      fun ⟨q, hqB, hqeq⟩ ↦ ⟨sdoFwd π S_Q q, hqB, hqeq ▸ (sdoFwd_dual π S_Q q).symm⟩⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hC; rw [Finset.mem_filter] at hf ht
    exact Q.2.2 B hB (sdoFwd π S_Q (a, false)) hf.2 (sdoFwd_dual π S_Q (a, false) ▸ ht.2)
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hB
    refine Finset.mem_image.2 ⟨C.image (Prod.map id not), Q.2.1 C hC, ?_⟩
    rw [Finset.image_image, Finset.image_image]; exact Finset.image_congr fun _ _ ↦ sdoFwd_dual ..
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨⟨a, b⟩, hab, hΓ⟩ := Finset.mem_image.1 hΓB
    obtain ⟨q', hq', hdual'⟩ := Finset.mem_image.1 hdualΓ
    have hq_eq : Prod.map id not (a, b) = q' := sdoFwd_inj π S_Q (by rw [sdoFwd_dual, hΓ, hdual'])
    rw [← hq_eq] at hq'
    cases b <;> [exact Q.2.2 C hC a ⟨hab, hq'⟩; exact Q.2.2 C hC a ⟨hq', hab⟩]

theorem card_parts_selfDualCyclePartitionEquivSDO (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π)))
    (Q : {Q : Finpartition (coveredCycles π S_Q) // IsSelfDualCyclePartition π S_Q Q}) :
    #(selfDualCyclePartitionEquivSDO π S_Q Q).1.parts = #Q.1.parts := by
  dsimp [selfDualCyclePartitionEquivSDO]
  refine Finset.card_image_of_injOn fun B₁ hB₁ B₂ hB₂ hEq ↦ ?_
  have h1 := congrArg (Finset.image (sdoFwd π S_Q)) hEq
  rwa [image_filter_sdoFwd π S_Q (Q.1.le hB₁), image_filter_sdoFwd π S_Q (Q.1.le hB₂)] at h1

theorem IsSelfDualCyclePartition.even_card_parts {π : Equiv.Perm X}
    {S_Q : Finset (Quotient (associatePairSetoid π))} {Q : Finpartition (coveredCycles π S_Q)}
    (hQ : IsSelfDualCyclePartition π S_Q Q) : Even #Q.parts := by
  rw [← card_parts_selfDualCyclePartitionEquivSDO π S_Q ⟨Q, hQ⟩]
  exact (selfDualCyclePartitionEquivSDO π S_Q ⟨Q, hQ⟩).2.even_card_parts

/-- The collapsed type of remaining `π ^ 2`-cycles (singular cycles and associate pairs outside
`S_Q`). -/
@[expose] def CollapsedCycles (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) : Type _ :=
  {Γ : CycleQuotient (cAction X (π ^ 2)) // IsSingularCycle π Γ} ⊕
    {a : Quotient (associatePairSetoid π) // a ∉ S_Q}

instance instDecidableEqCollapsedCycles (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) : DecidableEq (CollapsedCycles π S_Q) :=
  @instDecidableEqSum _ _ inferInstance inferInstance
noncomputable instance instFintypeCollapsedCycles (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) : Fintype (CollapsedCycles π S_Q) :=
  @instFintypeSum _ _ inferInstance inferInstance

private def collapseCycle (π : Equiv.Perm X) (Γ : C2Q π) :
    {Γ : C2Q π // IsSingularCycle π Γ} ⊕ Quotient (associatePairSetoid π) :=
  if h : IsSingularCycle π Γ then Sum.inl ⟨Γ, h⟩ else Sum.inr (associateMk π Γ h)
private lemma collapseCycle_eq_iff (π : Equiv.Perm X) {Γ₁ Γ₂ : C2Q π} :
    collapseCycle π Γ₁ = collapseCycle π Γ₂ ↔ Γ₁ = Γ₂ ∨ Γ₂ = cycleTauInv π Γ₁ := by
  dsimp [collapseCycle]; split_ifs with h₁ h₂ h₂
  · exact ⟨fun h ↦ Or.inl (congrArg Subtype.val (Sum.inl.inj h)),
      fun h ↦ congrArg Sum.inl (Subtype.ext (h.elim id fun h' ↦ (h'.trans h₁).symm))⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd (h.elim (· ▸ h₁)
      (·.symm ▸ isSingularCycle_cycleTauInv_iff.2 h₁)) h₂⟩
  · exact ⟨by rintro ⟨⟩, fun h ↦ absurd (h.elim (·.symm ▸ h₂)
      fun h' ↦ isSingularCycle_cycleTauInv_iff.1 (h' ▸ h₂)) h₁⟩
  · exact (Sum.inr.injEq _ _).to_iff.trans associateMk_eq_iff
private lemma collapseCycle_surjective (π : Equiv.Perm X) :
    Function.Surjective (collapseCycle π) := by
  rintro (⟨Γ, h⟩ | a)
  · exact ⟨Γ, by dsimp [collapseCycle]; split_ifs; rfl⟩
  · induction a using Quotient.inductionOn with | h u =>
    exact ⟨u.1, by dsimp [collapseCycle]; split_ifs with h' <;> [exact absurd h' u.2; rfl]⟩
private lemma mem_range_collapsed_iff {π : Equiv.Perm X} {S_Q : APSet π} (Γ : C2Q π) :
    (∃ y : CollapsedCycles π S_Q, collapseCycle π Γ = Sum.map id Subtype.val y) ↔
      Γ ∉ coveredCycles π S_Q := by
  dsimp [collapseCycle]; rw [mem_coveredCycles]; split_ifs with h
  · exact ⟨fun _ ⟨hr, _⟩ ↦ hr h, fun _ ↦ ⟨Sum.inl ⟨Γ, h⟩, rfl⟩⟩
  · refine ⟨fun ⟨y, hy⟩ ⟨_, ha'⟩ ↦ ?_, fun hn ↦ ⟨Sum.inr ⟨_, fun ha' ↦ hn ⟨h, ha'⟩⟩, rfl⟩⟩
    rcases y with _ | a <;> [cases hy; exact a.2 (Sum.inr.inj hy ▸ ha')]

private lemma image_pow_eq_self_of_isBlockFixed {Y : Type*} [Fintype Y] [DecidableEq Y]
    {σ : Equiv.Perm Y} {P : PartialFinpartition (Finset.univ : Finset Y)}
    (hP : P.IsBlockFixed σ) {A : Finset Y} (hA : A ∈ P.parts) (m : ℕ) :
    A.image (σ ^ m : Equiv.Perm Y) = A := by
  induction m with | zero => simp | succ m hm =>
    rw [pow_succ', Equiv.Perm.coe_mul, ← Finset.image_image, hm, hP A hA]
private lemma biUnion_cycleFinset_image_mk_sq {π : Equiv.Perm X}
    {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hP : P.IsBlockFixed (cAction X (π ^ 2))) {A : Finset (X × X)} (hA : A ∈ P.parts) :
    (A.image (Quotient.mk (SameCycle.setoid (cAction X (π ^ 2))))).biUnion
      (cycleFinset (cAction X (π ^ 2))) = A := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_image, mem_cycleFinset]
  refine ⟨fun ⟨_, ⟨q, hqA, rfl⟩, hpq⟩ ↦ ?_, fun hp ↦ ⟨Quotient.mk _ p, ⟨p, hp, rfl⟩, rfl⟩⟩
  obtain ⟨k, hkp⟩ := SameCycle.exists_nat_pow_eq (Quotient.exact hpq).symm
  rw [← image_pow_eq_self_of_isBlockFixed hP hA k, ← hkp]; exact Finset.mem_image_of_mem _ hqA

private abbrev CycleFixed (π : Equiv.Perm X) :=
  {G : PartialFinpartition (Finset.univ : Finset (C2Q π)) //
    ∀ B ∈ G.parts, B.image (cycleTauInv π) ∈ G.parts}

private def blockFixedPiTauEquivCycle (π : Equiv.Perm X) :
    {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
        P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P} ≃ CycleFixed π where
  toFun P :=
    ⟨{ parts := P.1.parts.image (Finset.image (Quotient.mk _))
       supIndep := supIndep_image fun _ h₁ _ h₂ _ hΓ₁ hΓ₂ ↦ by
         obtain ⟨p₁, hp₁, hmk₁⟩ := Finset.mem_image.1 hΓ₁
         obtain ⟨p₂, hp₂, hmk₂⟩ := Finset.mem_image.1 hΓ₂
         obtain ⟨k, hkp⟩ := SameCycle.exists_nat_pow_eq (Quotient.exact (hmk₁.trans hmk₂.symm))
         exact P.1.eq_of_mem_parts h₁ h₂ (image_pow_eq_self_of_isBlockFixed P.2.1 h₁ k ▸
           hkp ▸ Finset.mem_image_of_mem _ hp₁) hp₂
       sup_le := Finset.subset_univ _
       bot_notMem := fun h ↦ let ⟨A, hA, hAe⟩ := Finset.mem_image.1 h
         P.1.ne_empty hA (Finset.image_eq_empty.1 hAe) },
     fun _ hB ↦ by
       obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hB
       refine Finset.mem_image.2 ⟨_, (piTauAct_eq_self_iff π P.1).1 P.2.2 A hA, ?_⟩
       rw [Finset.image_image, Finset.image_image]
       exact Finset.image_congr fun p _ ↦ (cycleTauInv_mk π p).symm⟩
  invFun G :=
    let P : PartialFinpartition (Finset.univ : Finset (X × X)) :=
      { parts := G.1.parts.image fun B ↦ B.biUnion (cycleFinset (cAction X (π ^ 2)))
        supIndep := supIndep_image fun _ h₁ _ h₂ _ hp₁ hp₂ ↦ by
          obtain ⟨_, hΓ₁, hpΓ₁⟩ := Finset.mem_biUnion.1 hp₁
          obtain ⟨_, hΓ₂, hpΓ₂⟩ := Finset.mem_biUnion.1 hp₂
          exact G.1.eq_of_mem_parts h₁ h₂ hΓ₁
            (((mem_cycleFinset.1 hpΓ₁).symm.trans (mem_cycleFinset.1 hpΓ₂)) ▸ hΓ₂)
        sup_le := Finset.subset_univ _
        bot_notMem := bot_notMem_image fun _ hB ↦ by
          obtain ⟨Γ, hΓ⟩ := G.1.nonempty_of_mem_parts hB
          obtain ⟨p, hp⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
          exact ⟨p, Finset.mem_biUnion.2 ⟨Γ, hΓ, hp⟩⟩ }
    ⟨P, fun _ hA ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hA; rw [Finset.biUnion_image]
        exact Finset.biUnion_congr rfl fun Γ _ ↦ Finset.ext fun p ↦
          ⟨fun h ↦ let ⟨q, hq, hpq⟩ := Finset.mem_image.1 h
             hpq ▸ (apply_mem_cycleFinset_iff _ Γ q).2 hq,
           fun hp ↦ Finset.mem_image.2 ⟨(cAction X (π ^ 2))⁻¹ p,
             (apply_mem_cycleFinset_iff _ Γ _).1 (by simpa using hp), by simp⟩⟩,
      (piTauAct_eq_self_iff π P).2 fun _ hA ↦ by
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
        rw [Finset.biUnion_image, Finset.biUnion_congr rfl fun _ _ ↦
          image_piTauPerm_cycleFinset π _, ← Finset.image_biUnion]
        exact Finset.mem_image.2 ⟨B.image (cycleTauInv π), G.2 B hB, rfl⟩⟩
  left_inv P := Subtype.ext <| PartialFinpartition.ext_parts fun _ ↦ by
    dsimp only; rw [Finset.image_image, Finset.mem_image]
    refine ⟨fun ⟨A₀, hA₀, h⟩ ↦ ?_,
      fun hA ↦ ⟨_, hA, biUnion_cycleFinset_image_mk_sq P.2.1 hA⟩⟩
    dsimp only [Function.comp_apply] at h
    rw [biUnion_cycleFinset_image_mk_sq P.2.1 hA₀] at h; exact h ▸ hA₀
  right_inv G := Subtype.ext <| PartialFinpartition.ext_parts fun _ ↦ by
    have hc : ∀ B₀ : Finset (C2Q π), (B₀.biUnion (cycleFinset (cAction X (π ^ 2)))).image
        (Quotient.mk (SameCycle.setoid (cAction X (π ^ 2)))) = B₀ := fun B₀ ↦ by
      ext Γ; simp only [Finset.mem_image, Finset.mem_biUnion]
      exact ⟨fun ⟨_, ⟨_, hΓ', hp⟩, h⟩ ↦ h ▸ (mem_cycleFinset.1 hp) ▸ hΓ', fun hΓ ↦
        let ⟨p, hp⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
        ⟨p, ⟨Γ, hΓ, hp⟩, mem_cycleFinset.1 hp⟩⟩
    simp [Finset.image_image, Function.comp_def, hc]

private def qParts {π : Equiv.Perm X} (G : CycleFixed π) :=
  G.1.parts.filter fun B ↦ B.image (cycleTauInv π) ≠ B
private def rParts {π : Equiv.Perm X} (G : CycleFixed π) :=
  G.1.parts.filter fun B ↦ B.image (cycleTauInv π) = B
private noncomputable def coveredPairs {π : Equiv.Perm X} (G : CycleFixed π) : APSet π :=
  Finset.univ.filter fun a ↦
    ∃ B ∈ qParts G, ∃ Γ ∈ B, ∃ h : IsRegularCycle π Γ, associateMk π Γ h = a
private lemma mem_qParts_image_tau {π : Equiv.Perm X} {G : CycleFixed π} {B : Finset (C2Q π)}
    (hB : B ∈ qParts G) : B.image (cycleTauInv π) ∈ qParts G :=
  let ⟨hBG, hne⟩ := Finset.mem_filter.1 hB
  Finset.mem_filter.2 ⟨G.2 B hBG, fun h ↦ hne
    (((by ext; simp : (B.image (cycleTauInv π)).image (cycleTauInv π) = B) ▸ h).symm)⟩
private lemma sup_qParts_eq_coveredCycles {π : Equiv.Perm X} (G : CycleFixed π) :
    (qParts G).sup id = coveredCycles π (coveredPairs G) := by
  ext Γ; simp only [Finset.mem_sup, id_eq, mem_coveredCycles, coveredPairs, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨B, hB, hΓB⟩ ↦ ?_, fun ⟨_, B, hB, Γ', hΓ'B, _, hmk⟩ ↦
    (associateMk_eq_iff.1 hmk).elim (· ▸ ⟨B, hB, hΓ'B⟩)
      fun h ↦ ⟨_, mem_qParts_image_tau hB, Finset.mem_image.2 ⟨_, hΓ'B, h.symm⟩⟩⟩
  have hr : IsRegularCycle π Γ := fun hSing ↦ let ⟨hBG, hne⟩ := Finset.mem_filter.1 hB
    Finset.disjoint_left.1 (G.1.disjoint hBG (G.2 B hBG) hne.symm) hΓB
      (isSingularCycle_iff_eq.1 hSing ▸ Finset.mem_image_of_mem _ hΓB)
  exact ⟨hr, B, hB, Γ, hΓB, hr, rfl⟩
private lemma not_mem_coveredCycles_of_mem_rParts {π : Equiv.Perm X} {G : CycleFixed π}
    {B : Finset (C2Q π)} (hB : B ∈ rParts G) {Γ : C2Q π} (hΓB : Γ ∈ B) :
    Γ ∉ coveredCycles π (coveredPairs G) := fun hcov ↦
  let ⟨_, hB', hΓB'⟩ := Finset.mem_sup.1 (sup_qParts_eq_coveredCycles G ▸ hcov)
  (Finset.mem_filter.1 hB').2 ((G.1.eq_of_mem_parts (Finset.filter_subset _ _ hB)
    (Finset.filter_subset _ _ hB') hΓB hΓB') ▸ (Finset.mem_filter.1 hB).2)

private noncomputable def liftRemBlock (π : Equiv.Perm X) (S_Q : APSet π)
    (C : Finset (CollapsedCycles π S_Q)) : Finset (C2Q π) :=
  @Finset.filter _ (fun Γ ↦ ∃ y ∈ C, collapseCycle π Γ = Sum.map id Subtype.val y)
    (Classical.decPred _) Finset.univ
private noncomputable def projRemBlock (π : Equiv.Perm X) (S_Q : APSet π)
    (B : Finset (C2Q π)) : Finset (CollapsedCycles π S_Q) :=
  @Finset.filter _ (fun y ↦ ∃ Γ ∈ B, collapseCycle π Γ = Sum.map id Subtype.val y)
    (Classical.decPred _) Finset.univ
@[simp] private lemma mem_liftRemBlock {π : Equiv.Perm X} {S_Q : APSet π}
    {C : Finset (CollapsedCycles π S_Q)} {Γ : C2Q π} : Γ ∈ liftRemBlock π S_Q C ↔
      ∃ y ∈ C, collapseCycle π Γ = Sum.map id Subtype.val y := by simp [liftRemBlock]
@[simp] private lemma mem_projRemBlock {π : Equiv.Perm X} {S_Q : APSet π}
    {B : Finset (C2Q π)} {y : CollapsedCycles π S_Q} : y ∈ projRemBlock π S_Q B ↔
      ∃ Γ ∈ B, collapseCycle π Γ = Sum.map id Subtype.val y := by simp [projRemBlock]
private lemma projRemBlock_liftRemBlock (π : Equiv.Perm X) (S_Q : APSet π)
    (C : Finset (CollapsedCycles π S_Q)) : projRemBlock π S_Q (liftRemBlock π S_Q C) = C :=
  Finset.ext fun y ↦ by
    simp only [mem_projRemBlock, mem_liftRemBlock]
    exact ⟨fun ⟨_, ⟨_, hy'C, hy'⟩, hy⟩ ↦ (Function.injective_id.sumMap Subtype.coe_injective)
        (hy.symm.trans hy') ▸ hy'C,
      fun hyC ↦ let ⟨Γ, hΓ⟩ := collapseCycle_surjective π _; ⟨Γ, ⟨y, hyC, hΓ⟩, hΓ⟩⟩
private lemma liftRemBlock_projRemBlock (π : Equiv.Perm X) (S_Q : APSet π)
    {B : Finset (C2Q π)} (hsub : ∀ Γ ∈ B, Γ ∉ coveredCycles π S_Q)
    (hinv : B.image (cycleTauInv π) = B) : liftRemBlock π S_Q (projRemBlock π S_Q B) = B :=
  Finset.ext fun Γ ↦ by
    simp only [mem_liftRemBlock, mem_projRemBlock]
    refine ⟨fun ⟨_, ⟨Γ', hΓ'B, hΓ'⟩, hΓ⟩ ↦ ((collapseCycle_eq_iff π).1 (hΓ.trans hΓ'.symm)).elim
        (· ▸ hΓ'B) fun hc ↦ (by rw [hc, cycleTauInv_cycleTauInv] : Γ = cycleTauInv π Γ') ▸
          hinv ▸ Finset.mem_image_of_mem _ hΓ'B,
      fun hΓB ↦ let ⟨y, hy⟩ := (mem_range_collapsed_iff Γ).2 (hsub Γ hΓB)
        ⟨y, ⟨Γ, hΓB, hy⟩, hy⟩⟩
private lemma image_tau_liftRemBlock (π : Equiv.Perm X) (S_Q : APSet π)
    (C : Finset (CollapsedCycles π S_Q)) :
    (liftRemBlock π S_Q C).image (cycleTauInv π) = liftRemBlock π S_Q C := Finset.ext fun Γ ↦ by
  have hc : ∀ x, collapseCycle π (cycleTauInv π x) = collapseCycle π x :=
    fun x ↦ ((collapseCycle_eq_iff π).2 (Or.inr rfl)).symm
  simp only [Finset.mem_image, mem_liftRemBlock]
  exact ⟨fun ⟨x, ⟨y, hyC, h⟩, hx⟩ ↦ ⟨y, hyC, hx ▸ (hc x).trans h⟩, fun ⟨y, hyC, h⟩ ↦
    ⟨cycleTauInv π Γ, ⟨y, hyC, (hc _).trans h⟩, cycleTauInv_cycleTauInv π Γ⟩⟩

private abbrev ThmCRHS (π : Equiv.Perm X) :=
  Σ (S_Q : APSet π), {Q : Finpartition (coveredCycles π S_Q) //
    IsSelfDualCyclePartition π S_Q Q} ×
      PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q))

private noncomputable def cycleFixedToThmCData (π : Equiv.Perm X) (G : CycleFixed π) :
    ThmCRHS π :=
  ⟨coveredPairs G,
   ⟨{ parts := qParts G, supIndep := G.1.supIndep.subset (Finset.filter_subset _ _)
      sup_parts := sup_qParts_eq_coveredCycles G
      bot_notMem := fun h ↦ G.1.bot_notMem (Finset.filter_subset _ _ h) },
    isSelfDualCyclePartition_iff.2 ⟨fun _ ↦ mem_qParts_image_tau, fun B hB Γ hΓB hdual ↦
      Finset.disjoint_left.1 (G.1.disjoint (Finset.filter_subset _ _ hB)
        (G.2 B (Finset.filter_subset _ _ hB)) (Finset.mem_filter.1 hB).2.symm)
        hdual (Finset.mem_image_of_mem _ hΓB)⟩⟩,
   { parts := (rParts G).image (projRemBlock π (coveredPairs G))
     supIndep := supIndep_image fun B₁ hB₁ B₂ hB₂ _ hy₁ hy₂ ↦ by
       obtain ⟨Γ₁, hΓ₁B, hΓ₁y⟩ := mem_projRemBlock.1 hy₁
       obtain ⟨Γ₂, hΓ₂B, hΓ₂y⟩ := mem_projRemBlock.1 hy₂
       exact ((collapseCycle_eq_iff π).1 (hΓ₁y.trans hΓ₂y.symm)).elim
         (fun h ↦ G.1.eq_of_mem_parts (Finset.filter_subset _ _ hB₁)
           (Finset.filter_subset _ _ hB₂) hΓ₁B (h ▸ hΓ₂B))
         fun hc ↦ G.1.eq_of_mem_parts (Finset.filter_subset _ _ hB₁)
           (Finset.filter_subset _ _ hB₂)
           ((Finset.mem_filter.1 hB₁).2 ▸ Finset.mem_image_of_mem _ hΓ₁B) (hc ▸ hΓ₂B)
     sup_le := Finset.subset_univ _
     bot_notMem := bot_notMem_image fun _ hB ↦
       let ⟨Γ, hΓ⟩ := G.1.nonempty_of_mem_parts (Finset.filter_subset _ _ hB)
       let ⟨y, hy⟩ :=
         (mem_range_collapsed_iff Γ).2 (not_mem_coveredCycles_of_mem_rParts hB hΓ)
       ⟨y, mem_projRemBlock.2 ⟨Γ, hΓ, hy⟩⟩ }⟩

private noncomputable def thmCDataToCycleFixed (π : Equiv.Perm X) : ThmCRHS π → CycleFixed π
  | ⟨S_Q, ⟨Q, hQ⟩, R⟩ =>
    ⟨{ parts := Q.parts ∪ R.parts.image (liftRemBlock π S_Q)
       supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun B₁ hB₁ B₂ hB₂ hne ↦ by
         have hd : ∀ {A B}, A ∈ Q.parts → B ∈ R.parts.image (liftRemBlock π S_Q) →
             Disjoint A B := fun hA hB ↦ by
           obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hB
           exact Finset.disjoint_left.2 fun Γ hΓ₁ hΓ₂ ↦ ((mem_range_collapsed_iff Γ).1
             ⟨_, (mem_liftRemBlock.1 hΓ₂).choose_spec.2⟩) (Q.le hA hΓ₁)
         rcases Finset.mem_union.1 (Finset.mem_coe.1 hB₁) with h₁ | h₁ <;>
           rcases Finset.mem_union.1 (Finset.mem_coe.1 hB₂) with h₂ | h₂
         · exact Q.disjoint h₁ h₂ hne
         · exact hd h₁ h₂
         · exact (hd h₂ h₁).symm
         · obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 h₁
           obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 h₂
           refine Finset.disjoint_left.2 fun Γ hΓ₁ hΓ₂ ↦ hne ?_
           obtain ⟨y₁, hy₁C, hy₁⟩ := mem_liftRemBlock.1 hΓ₁
           obtain ⟨y₂, hy₂C, hy₂⟩ := mem_liftRemBlock.1 hΓ₂
           rw [R.eq_of_mem_parts hC₁ hC₂ hy₁C ((Function.injective_id.sumMap
             Subtype.coe_injective) (hy₁.symm.trans hy₂) ▸ hy₂C)]
       sup_le := Finset.subset_univ _
       bot_notMem := fun h ↦ (Finset.mem_union.1 h).elim Q.bot_notMem (bot_notMem_image
         fun _ hC ↦ let ⟨y, hy⟩ := R.nonempty_of_mem_parts hC
         let ⟨Γ, hΓ⟩ := collapseCycle_surjective π (Sum.map id Subtype.val y)
         ⟨Γ, mem_liftRemBlock.2 ⟨y, hy, hΓ⟩⟩) },
     fun _ hB ↦ (Finset.mem_union.1 hB).elim (fun hBQ ↦ Finset.mem_union_left _ (hQ.1 _ hBQ))
       fun hBR ↦ by obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hBR; rw [image_tau_liftRemBlock]
                    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)⟩

private lemma sigma_thmC_eq {π : Equiv.Perm X} {x₁ x₂ : ThmCRHS π} (hS : x₁.1 = x₂.1)
    (hQ : ∀ B, B ∈ x₁.2.1.1.parts ↔ B ∈ x₂.2.1.1.parts)
    (hR : x₁.2.2.parts.image (liftRemBlock π x₁.1) = x₂.2.2.parts.image (liftRemBlock π x₂.1)) :
    x₁ = x₂ := by
  rcases x₁ with ⟨S₁, Q₁, R₁⟩; rcases x₂ with ⟨S₂, Q₂, R₂⟩; dsimp at hS hQ hR; subst hS
  obtain rfl := Subtype.ext (Finpartition.ext (Finset.ext hQ))
  have hinj : Function.Injective (liftRemBlock π S₁) := fun _ _ h ↦ by
    have := congrArg (projRemBlock π S₁) h
    rwa [projRemBlock_liftRemBlock, projRemBlock_liftRemBlock] at this
  obtain rfl := PartialFinpartition.parts_injective (Finset.image_injective hinj hR); rfl

/-- Canonical cycle-quotient form of **Theorem `\label{thm:C}`** (with repaired self-duality on
`Q`). -/
noncomputable def thmC_cycleEquiv (π : Equiv.Perm X) :
    {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
        P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P} ≃
      Σ (S_Q : Finset (Quotient (associatePairSetoid π))),
        {Q : Finpartition (coveredCycles π S_Q) // IsSelfDualCyclePartition π S_Q Q} ×
          PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)) :=
  (blockFixedPiTauEquivCycle π).trans
    { toFun := cycleFixedToThmCData π, invFun := thmCDataToCycleFixed π
      left_inv := fun G ↦ Subtype.ext <| PartialFinpartition.ext_parts fun B ↦ by
        have hlim : ∀ {B}, B ∈ rParts G → liftRemBlock π (coveredPairs G)
            (projRemBlock π (coveredPairs G) B) = B := fun hB ↦
          liftRemBlock_projRemBlock _ _ (fun _ ↦ not_mem_coveredCycles_of_mem_rParts hB)
            (Finset.mem_filter.1 hB).2
        simp only [thmCDataToCycleFixed, cycleFixedToThmCData, Finset.mem_union, Finset.mem_image]
        refine ⟨fun h ↦ h.elim (fun h ↦ (Finset.mem_filter.1 h).1)
            fun ⟨_, ⟨_, hB₀, rfl⟩, h⟩ ↦ (hlim hB₀ ▸ h) ▸ (Finset.mem_filter.1 hB₀).1,
          fun hB ↦ if hfix : B.image (cycleTauInv π) = B then Or.inr ⟨_, ⟨B,
            Finset.mem_filter.2 ⟨hB, hfix⟩, rfl⟩, hlim (Finset.mem_filter.2 ⟨hB, hfix⟩)⟩
            else Or.inl (Finset.mem_filter.2 ⟨hB, hfix⟩)⟩
      right_inv := fun ⟨S_Q, ⟨Q, hQ⟩, R⟩ ↦ by
        let G := thmCDataToCycleFixed π ⟨S_Q, ⟨Q, hQ⟩, R⟩
        have hQ_ne : ∀ B ∈ Q.parts, B.image (cycleTauInv π) ≠ B := fun B hB heq ↦
          let ⟨_, hΓ⟩ := Q.nonempty_of_mem_parts hB
          hQ.2 B hB _ hΓ (heq ▸ Finset.mem_image_of_mem _ hΓ)
        have hQ_eq : qParts G = Q.parts := Finset.ext fun B ↦ by
          simp only [qParts, G, thmCDataToCycleFixed, Finset.mem_filter, Finset.mem_union,
            Finset.mem_image]
          exact ⟨fun ⟨h, hne⟩ ↦ h.elim id fun ⟨C, _, hEq⟩ ↦
            absurd (hEq ▸ image_tau_liftRemBlock π S_Q C) hne, fun h ↦ ⟨Or.inl h, hQ_ne B h⟩⟩
        have hR_eq : rParts G = R.parts.image (liftRemBlock π S_Q) := Finset.ext fun B ↦ by
          simp only [rParts, G, thmCDataToCycleFixed, Finset.mem_filter, Finset.mem_union,
            Finset.mem_image]
          exact ⟨fun ⟨h, hfix⟩ ↦ h.elim (fun hQ' ↦ absurd hfix (hQ_ne B hQ')) id,
            fun ⟨C, hC, hEq⟩ ↦ ⟨Or.inr ⟨C, hC, hEq⟩, hEq ▸ image_tau_liftRemBlock π S_Q C⟩⟩
        have hS : (cycleFixedToThmCData π G).1 = S_Q := Finset.ext fun a ↦ by
          simp only [cycleFixedToThmCData, coveredPairs, Finset.mem_filter, Finset.mem_univ,
            true_and, hQ_eq]
          refine ⟨fun ⟨B, hB, _, hΓB, _, hmk⟩ ↦
              hmk ▸ (mem_coveredCycles.1 (Q.le hB hΓB)).choose_spec, fun ha ↦ ?_⟩
          obtain ⟨B, hB, hΓB⟩ := Q.exists_mem (mem_coveredCycles.2 ⟨(Quotient.out a).2, by
            change Quotient.mk (associatePairSetoid π) (Quotient.out a) ∈ S_Q
            rwa [Quotient.out_eq]⟩)
          exact ⟨B, hB, (Quotient.out a).1, hΓB, (Quotient.out a).2, Quotient.out_eq a⟩
        refine sigma_thmC_eq hS (fun B ↦ by change B ∈ qParts G ↔ B ∈ Q.parts; rw [hQ_eq]) ?_
        change ((rParts G).image (projRemBlock π (coveredPairs G))).image
            (liftRemBlock π (coveredPairs G)) = R.parts.image (liftRemBlock π S_Q)
        rw [Finset.image_image, ← hR_eq]
        exact (Finset.image_congr fun B hB ↦ liftRemBlock_projRemBlock π (coveredPairs G)
          (fun _ hΓ ↦ not_mem_coveredCycles_of_mem_rParts hB hΓ)
          (Finset.mem_filter.1 hB).2).trans Finset.image_id }

/-- Block count relation for `thmC_cycleEquiv`. -/
theorem card_parts_thmC_cycleEquiv (π : Equiv.Perm X)
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
      P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P}) :
    #P.1.parts = #(thmC_cycleEquiv π P).2.1.1.parts + #(thmC_cycleEquiv π P).2.2.parts := by
  let G := blockFixedPiTauEquivCycle π P
  have h1 : #G.1.parts = #P.1.parts := Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦ by
    have heq := congrArg (Finset.biUnion · (cycleFinset (cAction X (π ^ 2)))) h
    rwa [biUnion_cycleFinset_image_mk_sq P.2.1 h₁,
      biUnion_cycleFinset_image_mk_sq P.2.1 h₂] at heq
  have h3 : #(thmC_cycleEquiv π P).2.2.parts = #(rParts G) := Finset.card_image_of_injOn
    fun B₁ hB₁ B₂ hB₂ hEq ↦ by
      have hL := congrArg (liftRemBlock π (coveredPairs G)) hEq
      rwa [liftRemBlock_projRemBlock _ _ (fun _ h ↦ not_mem_coveredCycles_of_mem_rParts hB₁ h)
          (Finset.mem_filter.1 hB₁).2, liftRemBlock_projRemBlock _ _
          (fun _ h ↦ not_mem_coveredCycles_of_mem_rParts hB₂ h) (Finset.mem_filter.1 hB₂).2] at hL
  rw [← h1, show #G.1.parts = #(qParts G) + #(rParts G) by
    rw [qParts, rParts, add_comm, Finset.card_filter_add_card_filter_not], h3]; rfl

/-- **Theorem `\label{thm:C}` (repaired with self-duality on `Q`)**: Canonical equivalence between
`π ^ 2`-block-fixed and `piTauAct π`-fixed partial partitions of `X × X` and triples `(S_Q, Q, R)`
with `Q` a self-dual orthogonal total partition of `S_Q × Bool` and `R` a partial partition of the
collapsed remaining cycles `CollapsedCycles π S_Q`. -/
noncomputable def thmC_equiv (π : Equiv.Perm X) :
    {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
        P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P} ≃
      Σ (S_Q : Finset (Quotient (associatePairSetoid π))),
        {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) // Q.IsSelfDualOrthogonal} ×
          PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)) :=
  (thmC_cycleEquiv π).trans (Equiv.sigmaCongrRight fun S_Q ↦
    Equiv.prodCongr (selfDualCyclePartitionEquivSDO π S_Q) (Equiv.refl _))

/-- Exact block-count relation `#P.parts = #Q.parts + #R.parts` for `thmC_equiv`. -/
theorem card_parts_thmC_equiv (π : Equiv.Perm X)
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
      P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P}) :
    #P.1.parts = #(thmC_equiv π P).2.1.1.parts + #(thmC_equiv π P).2.2.parts := by
  rw [card_parts_thmC_cycleEquiv π P]
  exact congrArg (· + #(thmC_cycleEquiv π P).2.2.parts)
    (card_parts_selfDualCyclePartitionEquivSDO π _ (thmC_cycleEquiv π P).2.1).symm

/-- The `Q`-component in `thmC_equiv π P` always has an even number of blocks. -/
theorem even_card_parts_thmC_equiv_Q (π : Equiv.Perm X)
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
      P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P}) :
    Even #(thmC_equiv π P).2.1.1.parts := (thmC_equiv π P).2.1.2.even_card_parts

/-- Exported `2 * t` rank form `#P.parts = 2 * (#Q.parts / 2) + #R.parts` for `thmC_equiv`. -/
theorem card_parts_thmC_equiv_two_mul (π : Equiv.Perm X)
    (P : {P : PartialFinpartition (Finset.univ : Finset (X × X)) //
      P.IsBlockFixed (cAction X (π ^ 2)) ∧ piTauAct π P = P}) :
    #P.1.parts = 2 * (#(thmC_equiv π P).2.1.1.parts / 2) + #(thmC_equiv π P).2.2.parts := by
  rw [card_parts_thmC_equiv π P]; congr 1
  exact (Nat.two_mul_div_two_of_even (even_card_parts_thmC_equiv_Q π P)).symm

/-- Inverse block-count relation for `(thmC_equiv π).symm`. -/
theorem card_parts_thmC_equiv_symm (π : Equiv.Perm X)
    (x : Σ (S_Q : Finset (Quotient (associatePairSetoid π))),
      {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) // Q.IsSelfDualOrthogonal} ×
        PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q))) :
    #((thmC_equiv π).symm x).1.parts = #x.2.1.1.parts + #x.2.2.parts := by
  have h := card_parts_thmC_equiv π ((thmC_equiv π).symm x)
  rwa [(thmC_equiv π).apply_symm_apply] at h

/-- Every semirigid partial partition `P` fixed by `piTauAct π` is uniquely represented by a
triple `(S_Q, Q, R)` via `thmC_equiv π`. -/
theorem thmC_semirigid_existsUnique (π : Equiv.Perm X)
    {P : PartialFinpartition (Finset.univ : Finset (X × X))}
    (hSemi : IsSemirigidPart P) (hFix : piTauAct π P = P) :
    ∃! x : Σ (S_Q : Finset (Quotient (associatePairSetoid π))),
        {Q : Finpartition (Finset.univ : Finset (S_Q × Bool)) // Q.IsSelfDualOrthogonal} ×
          PartialFinpartition (Finset.univ : Finset (CollapsedCycles π S_Q)),
      ((thmC_equiv π).symm x).1 = P :=
  ⟨thmC_equiv π ⟨P, hSemi.isBlockFixed_sq_of_piTauAct hFix, hFix⟩, by simp, fun _ hx ↦
    (Equiv.symm_apply_eq (thmC_equiv π)).1 (Subtype.ext hx)⟩

end

private lemma mk_cAction_one_inj : Function.Injective (Quotient.mk (SameCycle.setoid
    (cAction (Fin 3) ((1 : Equiv.Perm (Fin 3)) ^ 2)))) := fun _ _ h ↦ by
  obtain ⟨_, hk⟩ := SameCycle.exists_nat_pow_eq (Quotient.exact h)
  rwa [one_pow, map_one, one_pow, Equiv.Perm.coe_one, id_eq] at hk

/-- **Explicit counterexample to the raw un-self-dual statement of Theorem `\label{thm:C}`**:
For `r = 3` (`X = Fin 3`) and `π = 1`, let `S_Q` consist of the two associate pairs
`{{(0, 1)}, {(1, 0)}}` and `{{(0, 2)}, {(2, 0)}}`, and let
`Q = {{{(0, 1), (0, 2)}, {(1, 0)}, {(2, 0)}}}` (with `R = ∅`).
Then `Q` is a total partition of `coveredCycles 1 S_Q` with no associate pair in the same block,
yet `¬ IsSelfDualCyclePartition 1 S_Q Q`, `#Q.parts = 3`, and the induced partial partition `P`
satisfies `P.IsBlockFixed (cAction (Fin 3) (1 ^ 2))` while **`piTauAct 1 P ≠ P`**. -/
theorem thmC_counterexample_omitting_selfDual :
    let π : Equiv.Perm (Fin 3) := 1
    let mkC : Fin 3 × Fin 3 → CycleQuotient (cAction (Fin 3) (π ^ 2)) :=
      Quotient.mk (SameCycle.setoid (cAction (Fin 3) (π ^ 2)))
    ∀ (h01 : IsRegularCycle π (mkC (0, 1))) (h02 : IsRegularCycle π (mkC (0, 2))),
      let S_Q : Finset (Quotient (associatePairSetoid π)) :=
        {associateMk π (mkC (0, 1)) h01, associateMk π (mkC (0, 2)) h02}
      IsRegularCycle π (mkC (0, 1)) ∧ IsRegularCycle π (mkC (0, 2)) ∧
      ∃ (Q : Finpartition (coveredCycles π S_Q))
        (P : PartialFinpartition (Finset.univ : Finset (Fin 3 × Fin 3))),
        (∀ B ∈ Q.parts, ∀ Γ ∈ B, cycleTauInv π Γ ∉ B) ∧ ¬ IsSelfDualCyclePartition π S_Q Q ∧
        #Q.parts = 3 ∧ P.parts = {{(0, 1), (0, 2)}, {(1, 0)}, {(2, 0)}} ∧
        P.IsBlockFixed (cAction (Fin 3) (π ^ 2)) ∧ piTauAct π P ≠ P := by
  intro π mkC h01 h02 S_Q; refine ⟨h01, h02, ?_⟩
  have hcov_eq : coveredCycles π S_Q =
      ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)).image mkC := by
    ext Γ; induction Γ using Quotient.inductionOn with | h p =>
    rw [mem_coveredCycles]; simp only [S_Q, π, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, associateMk_eq_iff, cycleTauInv_mk, piTauPerm_apply, Equiv.Perm.one_apply]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun ⟨q, hq, h⟩ ↦ ?_⟩
    · rcases p with ⟨_, _⟩; rcases hp with (hp | hp) | (hp | hp) <;>
        (obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (mk_cAction_one_inj hp); refine ⟨_, ?_, rfl⟩; decide)
    · obtain rfl := mk_cAction_one_inj h; rcases hq with rfl | rfl | rfl | rfl <;> first
        | exact ⟨h01, Or.inl (Or.inl rfl)⟩ | exact ⟨h02, Or.inr (Or.inl rfl)⟩
        | exact ⟨isRegularCycle_cycleTauInv_iff.2 h01, Or.inl (Or.inr rfl)⟩
        | exact ⟨isRegularCycle_cycleTauInv_iff.2 h02, Or.inr (Or.inr rfl)⟩
  let Q₀ : Finpartition ({(0, 1), (0, 2), (1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) :=
    ⟨{{(0, 1), (0, 2)}, {(1, 0)}, {(2, 0)}}, by decide, by decide, by decide⟩
  let Q := finpartitionMap mkC mk_cAction_one_inj hcov_eq.symm Q₀
  let P : PartialFinpartition (Finset.univ : Finset (Fin 3 × Fin 3)) :=
    ⟨{{(0, 1), (0, 2)}, {(1, 0)}, {(2, 0)}}, by decide, Finset.subset_univ _, by decide⟩
  refine ⟨Q, P, fun A hA Γ hΓ hdual ↦ ?_, fun hSD ↦ ?_, ?_, rfl, fun _ _ ↦ ?_, fun hFix ↦ ?_⟩
  · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA; obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hΓ
    obtain ⟨q₂, hq₂, hqeq⟩ := Finset.mem_image.1 hdual; rw [mk_cAction_one_inj hqeq] at hq₂
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂ <;>
      [rcases hq₁ with rfl | rfl; subst hq₁; subst hq₁] <;> simp [π] at hq₂
  · obtain ⟨B, hB, hBeq⟩ := Finset.mem_image.1 (hSD.1 (Finset.image mkC {(0, 1), (0, 2)})
      (Finset.mem_image_of_mem _ (by decide)))
    rw [Finset.image_image] at hBeq
    exact absurd (Finset.image_injective mk_cAction_one_inj (hBeq.trans <| by
      rw [Finset.image_insert, Finset.image_singleton, Finset.image_insert,
        Finset.image_singleton]; rfl) ▸ hB) (by decide)
  · dsimp [Q, finpartitionMap]
    rw [Finset.card_image_of_injective _ (Finset.image_injective mk_cAction_one_inj)]; decide
  · rw [show cAction (Fin 3) (π ^ 2) = 1 from by ext ⟨_, _⟩ <;> rfl, Equiv.Perm.coe_one,
      Finset.image_id]
  · have hmem : ({(1, 0), (2, 0)} : Finset (Fin 3 × Fin 3)) ∈ (piTauAct π P).parts := by
      rw [piTauAct_parts]; refine Finset.mem_image.2 ⟨{(0, 1), (0, 2)}, by decide, ?_⟩
      rw [Finset.image_insert, Finset.image_singleton]; rfl
    exact absurd (hFix ▸ hmem) (by decide)

end TheoremC

/-! ### 5. Exact Counts `η(λ)` and `ζ(λ)` (`\label{thm:sap}`) -/

section TheoremSAP

open Equiv.Perm (CycleQuotient SameCycle cycleFinset cycleLen mem_cycleFinset
  cycleFinset_nonempty cycleLen_def cycleLen_pos cycleLen_eq_minimalPeriod
  pow_apply_eq_pow_apply_iff_modEq map_cycleLen_eq_parts_partition
  prodCongr_self_cycleFinset_subset cycleLen_prodCongr_self disjoint_cycleFinset_of_ne)

private def halfPeriod (n : ℕ) : ℕ := if Even n then n / 2 else n
private lemma dvd_two_mul_iff_halfPeriod_dvd {lam n : ℕ} : lam ∣ 2 * n ↔ halfPeriod lam ∣ n := by
  dsimp [halfPeriod]; split_ifs with h
  · obtain ⟨_, rfl⟩ := even_iff_two_dvd.1 h
    rw [Nat.mul_div_right _ two_pos]; exact Nat.mul_dvd_mul_iff_left two_pos
  · exact (Nat.coprime_two_right.2 (Nat.not_even_iff_odd.1 h)).dvd_mul_left
private lemma halfPeriod_pos {n : ℕ} (hn : 0 < n) : 0 < halfPeriod n := by
  dsimp [halfPeriod]; split_ifs with h <;> [obtain ⟨_, _⟩ := even_iff_two_dvd.1 h; skip] <;> omega

private lemma panel_mul_identity (a b : ℕ) :
    (if Even a ∨ Even b then 2 else 1) * Nat.gcd a b * Nat.lcm (halfPeriod a) (halfPeriod b) =
      a * b := by
  have hodd : ∀ {u v : ℕ}, Odd v → Nat.gcd (2 * u) v = Nat.gcd u v := fun hv ↦ by
    rw [Nat.gcd_comm, (Nat.coprime_two_left.2 hv).gcd_mul_left_cancel_right, Nat.gcd_comm]
  dsimp [halfPeriod]; by_cases ha : Even a <;> by_cases hb : Even b <;>
    simp only [ha, hb, or_self, or_false, false_or, ↓reduceIte, one_mul]
  · obtain ⟨a', rfl⟩ := even_iff_two_dvd.1 ha; obtain ⟨b', rfl⟩ := even_iff_two_dvd.1 hb
    rw [Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos, Nat.gcd_mul_left,
      mul_assoc 2, mul_assoc 2, Nat.gcd_mul_lcm]; ring
  · obtain ⟨a', rfl⟩ := even_iff_two_dvd.1 ha
    rw [Nat.mul_div_right _ two_pos, hodd (Nat.not_even_iff_odd.1 hb), mul_assoc,
      Nat.gcd_mul_lcm]; ring
  · obtain ⟨b', rfl⟩ := even_iff_two_dvd.1 hb
    rw [Nat.mul_div_right _ two_pos, Nat.gcd_comm a (2 * b'),
      hodd (Nat.not_even_iff_odd.1 ha), Nat.gcd_comm b' a, mul_assoc, Nat.gcd_mul_lcm]; ring
  · exact Nat.gcd_mul_lcm a b

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma cycleLen_sq_mk (π : Equiv.Perm X) (x : X) :
    cycleLen (π ^ 2) (Quotient.mk (SameCycle.setoid (π ^ 2)) x) =
      halfPeriod (cycleLen π (Quotient.mk (SameCycle.setoid π) x)) := by
  rw [cycleLen_eq_minimalPeriod, cycleLen_eq_minimalPeriod]
  have hper : ∀ n, Function.IsPeriodicPt ((π ^ 2 : Equiv.Perm X) : X → X) n x ↔
      halfPeriod (Function.minimalPeriod π x) ∣ n := fun n ↦ by
    change ((π ^ 2 : Equiv.Perm X) : X → X)^[n] x = x ↔ _
    rw [← Equiv.Perm.coe_pow, ← pow_mul, ← dvd_two_mul_iff_halfPeriod_dvd,
      ← cycleLen_eq_minimalPeriod]
    simpa [Nat.ModEq, Nat.dvd_iff_mod_eq_zero] using
      pow_apply_eq_pow_apply_iff_modEq (mem_cycleFinset.2 rfl) (m := 2 * n) (n := 0)
  exact Nat.dvd_antisymm (Function.isPeriodicPt_iff_minimalPeriod_dvd.1 ((hper _).2 dvd_rfl))
    ((hper _).1 (Function.isPeriodicPt_minimalPeriod _ _))

private lemma cycleLen_cAction_mk (σ : Equiv.Perm X) (x y : X) :
    cycleLen (cAction X σ) (Quotient.mk (SameCycle.setoid (cAction X σ)) (x, y)) =
      Nat.lcm (cycleLen σ (Quotient.mk (SameCycle.setoid σ) x))
        (cycleLen σ (Quotient.mk (SameCycle.setoid σ) y)) := by
  refine (congrArg (fun τ : Equiv.Perm (X × X) ↦
    cycleLen τ (Quotient.mk (SameCycle.setoid τ) (x, y))) (cAction_def X σ)).trans ?_
  obtain ⟨_, hp, _⟩ := prodCongr_self_cycleFinset_subset σ (Quotient.mk _ (x, y))
  obtain ⟨hx, hy⟩ := Finset.mem_product.1 (hp (mem_cycleFinset.2 rfl))
  rw [cycleLen_prodCongr_self hp, ← mem_cycleFinset.1 hx, ← mem_cycleFinset.1 hy]

/-- Exact count of `π ^ 2`-cycles inside the `π`-panel `(C₁, C₂)`. -/
theorem card_cycles_in_piPanel (π : Equiv.Perm X) (C₁ C₂ : CycleQuotient π) :
    #{Γ : CycleQuotient (cAction X (π ^ 2)) | panelOf π Γ = (C₁, C₂)} =
      (if Even (cycleLen π C₁) ∨ Even (cycleLen π C₂) then 2 else 1) *
        Nat.gcd (cycleLen π C₁) (cycleLen π C₂) := by
  have hbi : (Finset.univ.filter fun Γ : CycleQuotient (cAction X (π ^ 2)) ↦
      panelOf π Γ = (C₁, C₂)).biUnion (cycleFinset (cAction X (π ^ 2))) =
      cycleFinset π C₁ ×ˢ cycleFinset π C₂ := Finset.ext fun ⟨x, y⟩ ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cycleFinset, Finset.mem_product]
    exact ⟨fun ⟨_, hp, hm⟩ ↦ by
        have := congrArg (panelOf π) hm; rwa [panelOf_mk, hp, Prod.mk.injEq] at this,
      fun ⟨hx, hy⟩ ↦ ⟨Quotient.mk _ (x, y), by rw [panelOf_mk, hx, hy], rfl⟩⟩
  refine Nat.eq_of_mul_eq_mul_right (Nat.lcm_pos (halfPeriod_pos (cycleLen_pos π C₁))
    (halfPeriod_pos (cycleLen_pos π C₂))) ?_
  rw [panel_mul_identity (cycleLen π C₁) (cycleLen π C₂)]
  conv_rhs => rw [cycleLen_def, cycleLen_def]
  rw [← Finset.card_product, ← hbi,
    Finset.card_biUnion fun _ _ _ _ h ↦ disjoint_cycleFinset_of_ne h,
    Finset.sum_congr rfl fun Γ hΓ ↦ ?_, Finset.sum_const, smul_eq_mul]
  obtain ⟨⟨x, y⟩, hxy⟩ := cycleFinset_nonempty (cAction X (π ^ 2)) Γ
  obtain ⟨hx, hy⟩ := mem_cycleFinset_pi_of_panelOf (Finset.mem_filter.1 hΓ).2 hxy
  rw [← cycleLen_def, ← mem_cycleFinset.1 hxy, cycleLen_cAction_mk, cycleLen_sq_mk,
    cycleLen_sq_mk, mem_cycleFinset.1 hx, mem_cycleFinset.1 hy]

/-- **Theorem (`\label{thm:sap}`, singular count `η`)**: The number of singular `π ^ 2`-cycles
equals `π.partition.eta`. -/
theorem card_singularCycles_eq_eta (π : Equiv.Perm X) :
    #{Γ : CycleQuotient (cAction X (π ^ 2)) | IsSingularCycle π Γ} = π.partition.eta := by
  rw [Finset.card_eq_sum_card_fiberwise (f := panelOf π) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
  simp_rw [show ∀ C₁ C₂, #{Γ ∈ Finset.univ.filter (IsSingularCycle π) | panelOf π Γ = (C₁, C₂)} =
      #{Γ | panelOf π Γ = (C₁, C₂) ∧ IsSingularCycle π Γ} from fun _ _ ↦ congrArg Finset.card
      (by ext; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm),
    card_singularCycles_in_panel]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Nat.Partition.eta_def, ← map_cycleLen_eq_parts_partition π]
  simp only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]

/-- Subtype cardinality form of `card_singularCycles_eq_eta`. -/
theorem card_subtype_isSingularCycle_eq_eta (π : Equiv.Perm X) :
    Fintype.card {Γ : CycleQuotient (cAction X (π ^ 2)) // IsSingularCycle π Γ} =
      π.partition.eta := by rw [Fintype.card_subtype, card_singularCycles_eq_eta]

private lemma card_cycleQuotient_eq_eta_add_two_mul (π : Equiv.Perm X) :
    Fintype.card (CycleQuotient (cAction X (π ^ 2))) =
      π.partition.eta + 2 * Fintype.card (Quotient (associatePairSetoid π)) := by
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (IsSingularCycle π), card_singularCycles_eq_eta, two_mul_card_associatePairs]
  exact congrArg (_ + Finset.card ·)
    (Finset.filter_congr fun _ _ ↦ isRegularCycle_iff_not_isSingularCycle.symm)

/-- **Theorem (`\label{thm:sap}`, associate-pair count `ζ`)**: The number of associate pairs of
regular `π ^ 2`-cycles equals `π.partition.zeta`. -/
theorem card_associatePairs_eq_zeta (π : Equiv.Perm X) :
    Fintype.card (Quotient (associatePairSetoid π)) = π.partition.zeta := by
  let f : ℕ → ℕ → ℕ := fun a b ↦ (if Even a ∨ Even b then 2 else 1) * Nat.gcd a b
  have hsplit := card_cycleQuotient_eq_eta_add_two_mul π
  have hall : Fintype.card (CycleQuotient (cAction X (π ^ 2))) =
      (π.partition.parts.map fun a ↦ (π.partition.parts.map (f a)).sum).sum := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := panelOf π) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Fintype.sum_prod_type]
    simp_rw [card_cycles_in_piPanel]; rw [← map_cycleLen_eq_parts_partition π]
    simp only [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]; rfl
  have hdiag : (π.partition.parts.map fun a ↦ f a a).sum = 2 * (π.partition.parts.map fun a ↦
        if a % 4 = 0 then a else if a % 4 = 2 then a - 1 else (a - 1) / 2).sum +
      π.partition.eta := by
    rw [Nat.Partition.eta_def, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_add]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a ha ↦ ?_)
    have := π.partition.parts_pos ha; simp only [f, Nat.gcd_self, or_self, even_iff_two_dvd]
    split_ifs <;> omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (π.partition.parts.map fun a ↦
        (π.partition.parts.map (f a)).sum).sum =
      (π.partition.parts.map fun a ↦ f a a).sum + 2 * k := by
    induction π.partition.parts using Multiset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | cons x s ih =>
      obtain ⟨k, hk⟩ := ih; refine ⟨k + (s.map (f x)).sum, ?_⟩
      have hcomm : (s.map fun a ↦ f a x).sum = (s.map (f x)).sum := congrArg Multiset.sum
        (Multiset.map_congr rfl fun a _ ↦ by simp [f, or_comm, Nat.gcd_comm])
      simp only [Multiset.map_cons, Multiset.sum_cons]
      change f x x + (s.map (f x)).sum + (s.map fun a ↦ f a x + (s.map (f a)).sum).sum = _
      rw [Multiset.sum_map_add, hcomm, hk]; ring
  rw [Nat.Partition.zeta_def, hk, Nat.add_sub_cancel_left, Nat.mul_div_right _ two_pos]
  rw [hall, hk, hdiag] at hsplit; omega

/-- Number of chiral `cycleTauInv π`-orbits in `CycleQuotient (cAction X (π ^ 2))` equals
`π.partition.zeta`. -/
theorem card_chiralOrbit_eq_zeta (π : Equiv.Perm X) :
    (cycleTauInv_involutive π).chiralOrbitCount = π.partition.zeta := by
  have h1 := (cycleTauInv_involutive π).two_mul_chiralOrbitCount
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Function.isChiral_iff),
    Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
  change 2 * _ = #{Γ | IsRegularCycle π Γ} at h1
  rw [← two_mul_card_associatePairs, card_associatePairs_eq_zeta] at h1; omega

/-- The number of regular `π ^ 2`-cycles equals `2 * π.partition.zeta`. -/
theorem card_regularCycles_eq_two_mul_zeta (π : Equiv.Perm X) :
    #{Γ : CycleQuotient (cAction X (π ^ 2)) | IsRegularCycle π Γ} = 2 * π.partition.zeta := by
  rw [← two_mul_card_associatePairs, card_associatePairs_eq_zeta]

/-- **Theorem (`\label{thm:sap}`, `i < j` form)**: Explicit formula for the associate-pair
count via `Nat.Partition.zeta_eq_sum_sort`. -/
theorem card_associatePairs_eq_sum_sort (π : Equiv.Perm X) :
    let l := π.partition.parts.sort (· ≥ ·)
    Fintype.card (Quotient (associatePairSetoid π)) =
      (∑ i : Fin l.length,
        ((if Even l[i] then 2 else 1) * (l[i] + 1) - 2 * (if l[i] % 4 = 2 then 2 else 1)) / 2) +
      ∑ i : Fin l.length, ∑ j ∈ Finset.univ.filter (i < ·),
        (if Even l[i] ∨ Even l[j] then 2 else 1) * Nat.gcd l[i] l[j] := by
  rw [card_associatePairs_eq_zeta, Nat.Partition.zeta_eq_sum_sort]

/-- Exact cardinality of `CollapsedCycles π S_Q`:
`π.partition.eta + (π.partition.zeta - #S_Q)`. -/
theorem card_collapsedCycles_eq (π : Equiv.Perm X)
    (S_Q : Finset (Quotient (associatePairSetoid π))) :
    Fintype.card (CollapsedCycles π S_Q) = π.partition.eta + (π.partition.zeta - #S_Q) := by
  change Fintype.card
      ({Γ : CycleQuotient (cAction X (π ^ 2)) // IsSingularCycle π Γ} ⊕
        {a : Quotient (associatePairSetoid π) // a ∉ S_Q}) =
      π.partition.eta + (π.partition.zeta - #S_Q)
  rw [Fintype.card_sum, card_subtype_isSingularCycle_eq_eta, Fintype.card_subtype_compl,
    Fintype.card_coe, card_associatePairs_eq_zeta]

/-- Total number of `π ^ 2`-cycles on `X × X` equals `π.partition.eta + 2 * π.partition.zeta`. -/
theorem card_cycleQuotient_cAction_sq (π : Equiv.Perm X) :
    Fintype.card (CycleQuotient (cAction X (π ^ 2))) =
      π.partition.eta + 2 * π.partition.zeta := by
  rw [card_cycleQuotient_eq_eta_add_two_mul, card_associatePairs_eq_zeta]

end TheoremSAP

end Papers.arxiv_2411_00466

end
