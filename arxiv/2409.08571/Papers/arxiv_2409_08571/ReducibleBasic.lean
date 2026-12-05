module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, Geetha Venkataraman,
   "Conjugacy classes of completely reducible cube-free solvable p'-subgroups of GL(2, q)",
   arXiv:2409.08571, https://arxiv.org/abs/2409.08571, DOI:
   https://doi.org/10.1142/s0219498825502597. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_08571.StructureBasic

import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm

/-!
# Monomial Orbits, Burnside Reduction, and Prime-Power Counts in $D(2, q)$

This module formalizes the orbit-reduction and prime-power subgroup counting components of
Section 2 of Kumar--Venkataraman (`arXiv:2409.08571`):

- Two subgroups of $D(2, F)$ conjugate in $\mathrm{GL}(2, F)$ are conjugate in $M(2, F)$
  (`diag_isConj_mem_monomialSubgroup`, `[PKGV2023, Lemma 1.3]`).
- Bijection between $\mathrm{GL}(2, q)$-conjugacy classes of reducible $p'$-subgroups isomorphic to
  $H$ and $M(2, q)$-orbits on `DiagSubgroup F m H`, together with Burnside's lemma giving
  $2 N_{\mathrm{red}}(m, H) = |\mathcal{Y}_M| + |\mathrm{Fix}(a)|$.
- Uniqueness of non-cyclic subgroups of $D(2, q)$ of order $r^2$ (`[PKGV2023, Lemma 1.2]`) and
  counts of cyclic and Weyl-invariant cyclic subgroups of order $r^\beta$ (`[PKGV2023, Lemma 2.2]`).

## Main declarations

- `diag_isConj_mem_monomialSubgroup`: monomial conjugacy reduction for subgroups of $D(2, F)$.
- `DiagSubgroup`, `numRedClasses_eq_card_orbits`, `two_mul_numRedClasses_eq_card_add_fixedBy`:
  $M(2, q)$-orbit bijection and Burnside reduction formula.
- `unique_noncyclic_prime_sq_le_diagonalTorus`, `weyl_conj_eq_self_of_noncyclic_prime_sq`:
  uniqueness and Weyl invariance of non-cyclic $r^2$-subgroups in $D(2, q)$.
- `natCard_cyclic_subgroups_diagonalTorus`, `natCard_weyl_fixed_cyclic_subgroups_diagonalTorus`:
  counts of cyclic and Weyl-fixed cyclic $r^\beta$-subgroups of $D(2, q)$.

## Source correspondence

- `main.tex` (`arXiv:2409.08571`, Section 2, lines 274--313):
  orbit reduction, Burnside step, and `[PKGV2023, Lemmas 1.2, 1.3, and 2.2]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_08571

open Matrix MulAction
open scoped Pointwise

/-! ### Monomial conjugation and orbit bijection -/

section MonomialOrbits

/-- Two subgroups of $D(2, F)$ that are conjugate in $\mathrm{GL}(2, F)$ are conjugate in
$M(2, F)$ (`[PKGV2023, Lemma 1.3]`). -/
theorem diag_isConj_mem_monomialSubgroup {F : Type*} [Field F]
    {T₁ T₂ : Subgroup (GL (Fin 2) F)} (hT₁ : T₁ ≤ TauCeti.diagonalTorus F 2)
    (hT₂ : T₂ ≤ TauCeti.diagonalTorus F 2)
    (hconj : ∃ g : GL (Fin 2) F, MulAut.conj g • T₁ = T₂) :
    ∃ m ∈ monomialSubgroup F, MulAut.conj m • T₁ = T₂ := by
  obtain ⟨g, hg⟩ := hconj
  by_cases hZ : T₁ ≤ Subgroup.center (GL (Fin 2) F)
  · have hfix : MulAut.conj g • T₁ = T₁ := by
      ext x
      constructor
      · intro hx
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, inv_inv] at hx
        have hc := Subgroup.mem_center_iff.mp (hZ hx) g
        have hcomm : g⁻¹ * x * g = x := by
          calc g⁻¹ * x * g = (g * (g⁻¹ * x * g)) * g⁻¹ := by
                rw [hc]; group
            _ = x := by group
        rwa [hcomm] at hx
      · intro hx
        have hc := Subgroup.mem_center_iff.mp (hZ hx) g
        have hconj_x : MulAut.conj g x = x := by
          rw [MulAut.conj_apply, hc, mul_inv_cancel_right]
        rw [← hconj_x]
        exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) T₁ hx
    refine ⟨1, (monomialSubgroup F).one_mem, ?_⟩
    rw [map_one, one_smul, ← hg, hfix]
  · rw [IsConcreteLE.not_le_iff_exists] at hZ
    obtain ⟨x, hxT₁, hxZ⟩ := hZ
    obtain ⟨d₁, d₂, rfl⟩ := mem_diagonalTorus_iff_exists_dia.mp (hT₁ hxT₁)
    have hne : d₁ ≠ d₂ := fun heq ↦ hxZ (dia_mem_center_iff.mpr heq)
    have hxT₂ : MulAut.conj g (dia d₁ d₂) ∈ T₂ := by
      rw [← hg]
      exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) T₁ hxT₁
    obtain ⟨e₁, e₂, heq⟩ := mem_diagonalTorus_iff_exists_dia.mp (hT₂ hxT₂)
    have hconj_el : IsConj (TauCeti.diagGL ![d₁, d₂]) (TauCeti.diagGL ![e₁, e₂]) := by
      rw [← dia_def, ← dia_def]
      exact isConj_iff.mpr ⟨g, heq⟩
    rcases (TauCeti.isConj_diagGL_iff d₁ d₂ e₁ e₂).mp hconj_el with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hg_cent : g ∈ Subgroup.centralizer {TauCeti.diagGL ![d₁, d₂]} := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [← dia_def]
        have heq' : g * dia d₁ d₂ * g⁻¹ = dia d₁ d₂ := heq
        calc dia d₁ d₂ * g = (g * dia d₁ d₂ * g⁻¹) * g := by rw [heq']
          _ = g * dia d₁ d₂ := inv_mul_cancel_right _ _
      have hdiff : (![d₁, d₂] : Fin 2 → Fˣ) 0 ≠ ![d₁, d₂] 1 := hne
      rw [TauCeti.centralizer_diagGL hdiff] at hg_cent
      exact ⟨g, diagonalTorus_le_monomialSubgroup F hg_cent, hg⟩
    · have hga_cent :
          g * TauCeti.GL2WeylElement F ∈ Subgroup.centralizer {TauCeti.diagGL ![d₂, d₁]} := by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [← dia_def]
        have hconj_ga : (g * TauCeti.GL2WeylElement F) * dia d₂ d₁ *
            (g * TauCeti.GL2WeylElement F)⁻¹ = dia d₂ d₁ := by
          calc (g * TauCeti.GL2WeylElement F) * dia d₂ d₁ *
                (g * TauCeti.GL2WeylElement F)⁻¹
              = g * (TauCeti.GL2WeylElement F * dia d₂ d₁ *
                  (TauCeti.GL2WeylElement F)⁻¹) * g⁻¹ := by
                rw [_root_.mul_inv_rev]; group
            _ = g * dia d₁ d₂ * g⁻¹ := by rw [weyl_mul_dia_mul_weyl_inv]
            _ = dia d₂ d₁ := heq
        calc dia d₂ d₁ * (g * TauCeti.GL2WeylElement F)
            = ((g * TauCeti.GL2WeylElement F) * dia d₂ d₁ *
                (g * TauCeti.GL2WeylElement F)⁻¹) * (g * TauCeti.GL2WeylElement F) := by
              rw [hconj_ga]
          _ = (g * TauCeti.GL2WeylElement F) * dia d₂ d₁ := inv_mul_cancel_right _ _
      have hdiff : (![d₂, d₁] : Fin 2 → Fˣ) 0 ≠ ![d₂, d₁] 1 := hne.symm
      rw [TauCeti.centralizer_diagGL hdiff] at hga_cent
      exact ⟨g, mem_monomialSubgroup_iff.mpr (Or.inr hga_cent), hg⟩

/-- The set $\mathcal{Y}_M$ of subgroups of $D(2, F)$ of order $m$ isomorphic to $H$. -/
@[ext]
structure DiagSubgroup (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] where
  /-- Underlying subgroup of $\mathrm{GL}(2, F)$. -/
  val : Subgroup (GL (Fin 2) F)
  /-- Containment in the diagonal torus $D(2, F)$. -/
  le_diagonalTorus : val ≤ TauCeti.diagonalTorus F 2
  /-- Cardinality equals $m$. -/
  card_eq : Nat.card val = m
  /-- Group isomorphism to $H$. -/
  nonempty_mulEquiv : Nonempty (val ≃* H)

/-- Equivalence between `DiagSubgroup F m H` and the subtype of subgroups of $D(2, F)$ of
cardinality $m$ isomorphic to $H$. -/
def diagSubgroupEquivSubtype (F : Type*) [Field F] (m : ℕ) (H : Type*) [Group H] :
    DiagSubgroup F m H ≃
      { T : Subgroup (GL (Fin 2) F) //
        T ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card T = m ∧ Nonempty (T ≃* H) } where
  toFun T := ⟨T.val, T.le_diagonalTorus, T.card_eq, T.nonempty_mulEquiv⟩
  invFun T := ⟨T.1, T.2.1, T.2.2.1, T.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDiagSubgroup {F : Type*} [Field F] [Finite F]
    {m : ℕ} {H : Type*} [Group H] : Finite (DiagSubgroup F m H) :=
  Finite.of_injective (fun T ↦ (T.val : Set (GL (Fin 2) F))) fun _ _ h ↦
    DiagSubgroup.ext (SetLike.coe_injective h)

lemma conj_smul_le_diagonalTorus_of_mem_monomialSubgroup {F : Type*} [Field F]
    {g : GL (Fin 2) F} (hg : g ∈ monomialSubgroup F) {T : Subgroup (GL (Fin 2) F)}
    (hTD : T ≤ TauCeti.diagonalTorus F 2) :
    MulAut.conj g • T ≤ TauCeti.diagonalTorus F 2 := by
  have hnorm := diagonalTorus_normal_in_monomialSubgroup F
  rintro _ ⟨x, hx, rfl⟩
  have hmem := hnorm.conj_mem ⟨x, diagonalTorus_le_monomialSubgroup F (hTD hx)⟩ (hTD hx) ⟨g, hg⟩
  exact Subgroup.mem_subgroupOf.mp hmem

instance instMulActionMonomialDiagSubgroup {F : Type*} [Field F]
    {m : ℕ} {H : Type*} [Group H] :
    MulAction (monomialSubgroup F) (DiagSubgroup F m H) where
  smul g T :=
    let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj g.1)).subgroupMap T.val
    { val := MulAut.conj g.1 • T.val
      le_diagonalTorus := conj_smul_le_diagonalTorus_of_mem_monomialSubgroup g.2 T.le_diagonalTorus
      card_eq := (Nat.card_congr φ.toEquiv).symm.trans T.card_eq
      nonempty_mulEquiv := T.nonempty_mulEquiv.map fun e ↦ φ.symm.trans e }
  one_smul T := by
    apply DiagSubgroup.ext
    change MulAut.conj (1 : GL (Fin 2) F) • T.val = T.val
    rw [map_one, one_smul]
  mul_smul g₁ g₂ T := by
    apply DiagSubgroup.ext
    change MulAut.conj (g₁.1 * g₂.1) • T.val =
      MulAut.conj g₁.1 • (MulAut.conj g₂.1 • T.val)
    rw [map_mul, mul_smul]

@[simp]
theorem smul_val_diagSubgroup {F : Type*} [Field F] {m : ℕ} {H : Type*} [Group H]
    (g : monomialSubgroup F) (T : DiagSubgroup F m H) :
    (g • T).val = MulAut.conj g.1 • T.val :=
  rfl

/-- Bijection between $\mathrm{GL}(2, F)$-conjugacy classes of reducible $p'$-subgroups of order $m$
isomorphic to $H$ and $M(2, F)$-orbits on `DiagSubgroup F m H`. -/
theorem numRedClasses_eq_card_orbits {F : Type*} [Field F] [Finite F]
    {m : ℕ} {H : Type*} [Group H] (hcop : (ringChar F).Coprime m) :
    numRedClasses F m H =
      Nat.card (MulAction.orbitRel.Quotient (monomialSubgroup F) (DiagSubgroup F m H)) := by
  rw [numRedClasses_def, numConjClasses_def]
  let P : Subgroup (GL (Fin 2) F) → Prop :=
    fun K ↦ Matrix.GeneralLinearGroup.IsReducibleGL2Subgroup K ∧ Nat.card K = m ∧
      Nonempty (K ≃* H)
  let f : MulAction.orbitRel.Quotient (monomialSubgroup F) (DiagSubgroup F m H) →
      Quotient (subgroupConjSetoid (GL (Fin 2) F) P) :=
    Quotient.lift
      (fun T ↦ Quotient.mk (subgroupConjSetoid (GL (Fin 2) F) P)
        ⟨T.val, isReducibleGL2Subgroup_of_le_diagonalTorus T.le_diagonalTorus,
          T.card_eq, T.nonempty_mulEquiv⟩)
      fun T₁ T₂ hrel ↦ by
        change (MulAction.orbitRel (monomialSubgroup F) (DiagSubgroup F m H)) T₁ T₂ at hrel
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
        obtain ⟨⟨g, _⟩, hsmul⟩ := hrel
        apply Quotient.sound
        change (subgroupConjSetoid (GL (Fin 2) F) P).r _ _
        rw [subgroupConjSetoid_r]
        refine ⟨g⁻¹, ?_⟩
        have hval := congrArg DiagSubgroup.val hsmul
        change MulAut.conj g • T₂.val = T₁.val at hval
        change MulAut.conj g⁻¹ • T₁.val = T₂.val
        rw [← hval, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hbij : Function.Bijective f := by
    constructor
    · intro q₁ q₂ hq
      obtain ⟨T₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨T₂, rfl⟩ := Quotient.exists_rep q₂
      have hr := Quotient.exact hq
      change (subgroupConjSetoid (GL (Fin 2) F) P).r _ _ at hr
      rw [subgroupConjSetoid_r] at hr
      obtain ⟨g, hgM, hgconj⟩ :=
        diag_isConj_mem_monomialSubgroup T₁.le_diagonalTorus T₂.le_diagonalTorus hr
      apply Quotient.sound
      change (MulAction.orbitRel (monomialSubgroup F) (DiagSubgroup F m H)) T₁ T₂
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨⟨g⁻¹, (monomialSubgroup F).inv_mem hgM⟩, DiagSubgroup.ext ?_⟩
      change MulAut.conj g⁻¹ • T₂.val = T₁.val
      rw [← hgconj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    · intro q
      obtain ⟨⟨K, hKred, hKcard, hKiso⟩, rfl⟩ := Quotient.exists_rep q
      obtain ⟨C, hCD⟩ := exists_conj_le_diagonalTorus_of_isReducible hKred (hKcard ▸ hcop)
      let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj C)).subgroupMap K
      let T : DiagSubgroup F m H :=
        { val := MulAut.conj C • K
          le_diagonalTorus := hCD
          card_eq := (Nat.card_congr φ.toEquiv).symm.trans hKcard
          nonempty_mulEquiv := hKiso.map fun e ↦ φ.symm.trans e }
      refine ⟨Quotient.mk _ T, Quotient.sound ?_⟩
      change (subgroupConjSetoid (GL (Fin 2) F) P).r _ _
      rw [subgroupConjSetoid_r]
      refine ⟨C⁻¹, ?_⟩
      change MulAut.conj C⁻¹ • (MulAut.conj C • K) = K
      rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

end MonomialOrbits

/-! ### Burnside reduction on `DiagSubgroup` -/

section BurnsideReduction

private lemma diag_conj_eq_self {F : Type*} [Field F] {d : GL (Fin 2) F}
    (hd : d ∈ TauCeti.diagonalTorus F 2) {T : Subgroup (GL (Fin 2) F)}
    (hTD : T ≤ TauCeti.diagonalTorus F 2) :
    MulAut.conj d • T = T := by
  let eD := (TauCeti.diagonalTorusEquiv F 2).symm
  have hcomm_D : IsMulCommutative (TauCeti.diagonalTorus F 2) :=
    ⟨⟨fun a b ↦ eD.injective (by simp [mul_comm (eD a) (eD b)])⟩⟩
  have hfix {x : GL (Fin 2) F} (hx : x ∈ TauCeti.diagonalTorus F 2) : d * x * d⁻¹ = x := by
    have hm := congrArg Subtype.val (mul_comm' (⟨d, hd⟩ : TauCeti.diagonalTorus F 2) ⟨x, hx⟩)
    change d * x = x * d at hm
    rw [hm, mul_inv_cancel_right]
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]
  constructor
  · intro hx
    have h1 : d * (d⁻¹ * x * d) * d⁻¹ = x := by group
    rw [hfix (hTD hx)] at h1
    rwa [← h1]
  · intro hx
    have h1 : d⁻¹ * x * d = x := by
      calc d⁻¹ * x * d = d⁻¹ * (d * x * d⁻¹) * d := by rw [hfix (hTD hx)]
        _ = x := by group
    rwa [h1]

/-- Burnside's lemma applied to $M(2, q) = D(2, q) \cup D(2, q)a$ acting on `DiagSubgroup`:
$2 \cdot N_{\mathrm{red}}(m, H) = |\mathcal{Y}_M| + |\mathrm{Fix}(a)|$. -/
theorem two_mul_numRedClasses_eq_card_add_fixedBy {F : Type*} [Field F] [Finite F]
    {m : ℕ} {H : Type*} [Group H] (hcop : (ringChar F).Coprime m) :
    2 * numRedClasses F m H =
      Nat.card (DiagSubgroup F m H) +
        Nat.card (MulAction.fixedBy (DiagSubgroup F m H)
          (⟨TauCeti.GL2WeylElement F, gl2WeylElement_mem_monomialSubgroup F⟩ :
            monomialSubgroup F)) := by
  classical
  let _ : Fintype (monomialSubgroup F) := Fintype.ofFinite _
  let _ : Fintype (DiagSubgroup F m H) := Fintype.ofFinite _
  let _ : Fintype (TauCeti.diagonalTorus F 2) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (monomialSubgroup F) (DiagSubgroup F m H)) :=
    Fintype.ofFinite _
  let eM : (TauCeti.diagonalTorus F 2 ⊕ TauCeti.diagonalTorus F 2) ≃ monomialSubgroup F :=
    { toFun := fun x ↦ match x with
        | Sum.inl d => ⟨d.1, diagonalTorus_le_monomialSubgroup F d.2⟩
        | Sum.inr d => ⟨d.1 * TauCeti.GL2WeylElement F,
            (monomialSubgroup F).mul_mem (diagonalTorus_le_monomialSubgroup F d.2)
              (gl2WeylElement_mem_monomialSubgroup F)⟩
      invFun := fun g ↦
        if h : g.1 ∈ TauCeti.diagonalTorus F 2 then Sum.inl ⟨g.1, h⟩
        else Sum.inr ⟨g.1 * TauCeti.GL2WeylElement F,
          (mem_monomialSubgroup_iff.mp g.2).resolve_left h⟩
      left_inv := fun x ↦ by
        rcases x with d | d
        · simp [d.2]
        · have hnot : d.1 * TauCeti.GL2WeylElement F ∉ TauCeti.diagonalTorus F 2 := by
            intro hmem
            have hw : TauCeti.GL2WeylElement F ∈ TauCeti.diagonalTorus F 2 := by
              have heq : TauCeti.GL2WeylElement F = d.1⁻¹ * (d.1 * TauCeti.GL2WeylElement F) := by
                group
              rw [heq]
              exact (TauCeti.diagonalTorus F 2).mul_mem ((TauCeti.diagonalTorus F 2).inv_mem d.2)
                hmem
            exact gl2WeylElement_notMem_diagonalTorus F hw
          simp [hnot, mul_assoc, TauCeti.gl2WeylElement_mul_self]
      right_inv := fun g ↦ by
        by_cases h : g.1 ∈ TauCeti.diagonalTorus F 2
        · simp [h]
        · simp [h, mul_assoc, TauCeti.gl2WeylElement_mul_self] }
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (monomialSubgroup F) (DiagSubgroup F m H)
  simp only [← Nat.card_eq_fintype_card] at hburn
  have heq_sum :
      (∑ g : monomialSubgroup F, Nat.card (MulAction.fixedBy (DiagSubgroup F m H) g)) =
        ∑ x : TauCeti.diagonalTorus F 2 ⊕ TauCeti.diagonalTorus F 2,
          Nat.card (MulAction.fixedBy (DiagSubgroup F m H) (eM x)) :=
    (Fintype.sum_bijective eM eM.bijective _ _ fun _ ↦ rfl).symm
  rw [Fintype.sum_sum_type] at heq_sum
  have hfix_d (d : TauCeti.diagonalTorus F 2) :
      Nat.card (MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inl d))) =
        Nat.card (DiagSubgroup F m H) := by
    have huniv :
        MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inl d)) = Set.univ := by
      ext T
      simp only [MulAction.mem_fixedBy, Set.mem_univ, iff_true]
      apply DiagSubgroup.ext
      rw [smul_val_diagSubgroup]
      exact diag_conj_eq_self d.2 T.le_diagonalTorus
    rw [huniv, Nat.card_congr (Equiv.Set.univ (DiagSubgroup F m H))]
  let aM : monomialSubgroup F := ⟨TauCeti.GL2WeylElement F, gl2WeylElement_mem_monomialSubgroup F⟩
  have hfix_da (d : TauCeti.diagonalTorus F 2) :
      Nat.card (MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inr d))) =
        Nat.card (MulAction.fixedBy (DiagSubgroup F m H) aM) := by
    have heq_set :
        MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inr d)) =
          MulAction.fixedBy (DiagSubgroup F m H) aM := by
      ext T
      simp only [MulAction.mem_fixedBy]
      have hval_eq : ((eM (Sum.inr d)) • T).val = (aM • T).val := by
        rw [smul_val_diagSubgroup, smul_val_diagSubgroup]
        change MulAut.conj (d.1 * TauCeti.GL2WeylElement F) • T.val =
          MulAut.conj (TauCeti.GL2WeylElement F) • T.val
        rw [map_mul, mul_smul]
        exact diag_conj_eq_self d.2
          (conj_smul_le_diagonalTorus_of_mem_monomialSubgroup
            (gl2WeylElement_mem_monomialSubgroup F) T.le_diagonalTorus)
      constructor
      · intro h
        exact DiagSubgroup.ext (hval_eq.symm.trans (congrArg DiagSubgroup.val h))
      · intro h
        exact DiagSubgroup.ext (hval_eq.trans (congrArg DiagSubgroup.val h))
    rw [heq_set]
  have hsum_l :
      (∑ d : TauCeti.diagonalTorus F 2,
        Nat.card (MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inl d)))) =
        Nat.card (TauCeti.diagonalTorus F 2) * Nat.card (DiagSubgroup F m H) := by
    simp_rw [hfix_d]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hsum_r :
      (∑ d : TauCeti.diagonalTorus F 2,
        Nat.card (MulAction.fixedBy (DiagSubgroup F m H) (eM (Sum.inr d)))) =
        Nat.card (TauCeti.diagonalTorus F 2) *
          Nat.card (MulAction.fixedBy (DiagSubgroup F m H) aM) := by
    simp_rw [hfix_da]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hcard_M : Nat.card (monomialSubgroup F) = 2 * Nat.card (TauCeti.diagonalTorus F 2) := by
    rw [← Nat.card_congr eM, Nat.card_sum, two_mul]
  rw [heq_sum, hsum_l, hsum_r, ← mul_add, hcard_M, ← numRedClasses_eq_card_orbits hcop] at hburn
  have hD_pos : 0 < Nat.card (TauCeti.diagonalTorus F 2) := Nat.card_pos
  have hmul :
      Nat.card (TauCeti.diagonalTorus F 2) * (2 * numRedClasses F m H) =
        Nat.card (TauCeti.diagonalTorus F 2) *
          (Nat.card (DiagSubgroup F m H) +
            Nat.card (MulAction.fixedBy (DiagSubgroup F m H) aM)) := by
    linarith [hburn]
  exact Nat.mul_left_cancel hD_pos hmul

end BurnsideReduction

/-! ### Prime-power subgroup counts in $D(2, q)$ (`[PKGV2023, Lemmas 1.2 and 2.2]`) -/

section PrimePowerCounts

lemma isMulCommutative_diagonalTorus (F : Type*) [Field F] :
    IsMulCommutative (TauCeti.diagonalTorus F 2) :=
  ⟨⟨fun a b ↦ by
    let eD := (TauCeti.diagonalTorusEquiv F 2).symm
    exact eD.injective (by simp [mul_comm (eD a) (eD b)])⟩⟩

private lemma isCyclic_units_finite (F : Type*) [Field F] [Finite F] : IsCyclic Fˣ :=
  inferInstance

private lemma mem_subgroup_units_iff_orderOf_dvd {F : Type*} [Field F] [Finite F]
    {U : Subgroup Fˣ} {k : ℕ} (hk : Nat.card U = k) {d : Fˣ} :
    d ∈ U ↔ orderOf d ∣ k := by
  have _ : IsCyclic Fˣ := isCyclic_units_finite F
  rw [← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_natCard_dvd, Nat.card_zpowers, hk]

private def torsionDiagonalSubgroup (F : Type*) [Field F] (r : ℕ) : Subgroup (GL (Fin 2) F) where
  carrier := { g | g ∈ TauCeti.diagonalTorus F 2 ∧ g ^ r = 1 }
  one_mem' := ⟨(TauCeti.diagonalTorus F 2).one_mem, one_pow r⟩
  mul_mem' {a b} ha hb := by
    have _ := isMulCommutative_diagonalTorus F
    refine ⟨(TauCeti.diagonalTorus F 2).mul_mem ha.1 hb.1, ?_⟩
    have hc : Commute a b :=
      congrArg Subtype.val (mul_comm' (⟨a, ha.1⟩ : TauCeti.diagonalTorus F 2) ⟨b, hb.1⟩)
    rw [hc.mul_pow, ha.2, hb.2, mul_one]
  inv_mem' {a} ha :=
    ⟨(TauCeti.diagonalTorus F 2).inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

private lemma diag_eq_dia_of_mem {F : Type*} [Field F] {g : GL (Fin 2) F}
    (hg : g ∈ TauCeti.diagonalTorus F 2) :
    g = dia ((TauCeti.diagonalTorusEquiv F 2).symm ⟨g, hg⟩ 0)
      ((TauCeti.diagonalTorusEquiv F 2).symm ⟨g, hg⟩ 1) := by
  have h1 := congrArg Subtype.val ((TauCeti.diagonalTorusEquiv F 2).apply_symm_apply ⟨g, hg⟩)
  rw [TauCeti.coe_diagonalTorusEquiv_apply] at h1
  dsimp only at h1
  conv_lhs => rw [← h1]
  rw [dia_def]
  congr 1
  ext i
  fin_cases i <;> rfl

private lemma diagonalTorusEquiv_symm_dia {F : Type*} [Field F] (d₁ d₂ : Fˣ) :
    (TauCeti.diagonalTorusEquiv F 2).symm ⟨dia d₁ d₂, dia_mem_diagonalTorus d₁ d₂⟩ =
      ![d₁, d₂] := by
  apply (TauCeti.diagonalTorusEquiv F 2).injective
  apply Subtype.ext
  rw [(TauCeti.diagonalTorusEquiv F 2).apply_symm_apply, TauCeti.coe_diagonalTorusEquiv_apply,
    ← dia_def]

/-- **Lemma (`[PKGV2023, Lemma 1.2]`)**: For any prime $r \mid q - 1$, $D(2, q)$ contains a unique
non-cyclic subgroup of order $r^2$, namely the $r$-torsion subgroup of $D(2, q)$. -/
theorem unique_noncyclic_prime_sq_le_diagonalTorus {F : Type*} [Field F] [Finite F]
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ Nat.card F - 1) :
    ∃! S : Subgroup (GL (Fin 2) F),
      S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ 2 ∧ ¬ IsCyclic S := by
  have _ : IsCyclic Fˣ := isCyclic_units_finite F
  have hdvdU : r ∣ Nat.card Fˣ := by rwa [Nat.card_units]
  obtain ⟨U, hUcard, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hdvdU
  let Q := torsionDiagonalSubgroup F r
  have hQD : Q ≤ TauCeti.diagonalTorus F 2 := fun _ hx ↦ hx.1
  let eQU : ↥U × ↥U ≃* Q :=
    { toFun := fun p ↦ ⟨dia p.1.1 p.2.1, dia_mem_diagonalTorus _ _, by
        have h1 : p.1.1 ^ r = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp ((mem_subgroup_units_iff_orderOf_dvd hUcard).mp p.1.2)
        have h2 : p.2.1 ^ r = 1 :=
          orderOf_dvd_iff_pow_eq_one.mp ((mem_subgroup_units_iff_orderOf_dvd hUcard).mp p.2.2)
        rw [dia_pow, h1, h2, dia_one_one]⟩
      invFun := fun g ↦
        let t := (TauCeti.diagonalTorusEquiv F 2).symm ⟨g.1, g.2.1⟩
        have hg_eq : g.1 = dia (t 0) (t 1) := diag_eq_dia_of_mem g.2.1
        have hpow : (dia (t 0) (t 1)) ^ r = 1 := hg_eq ▸ g.2.2
        have hpows : t 0 ^ r = 1 ∧ t 1 ^ r = 1 := by
          rw [dia_pow, ← dia_one_one] at hpow
          exact dia_inj hpow
        (⟨t 0, (mem_subgroup_units_iff_orderOf_dvd hUcard).mpr
            (orderOf_dvd_iff_pow_eq_one.mpr hpows.1)⟩,
          ⟨t 1, (mem_subgroup_units_iff_orderOf_dvd hUcard).mpr
            (orderOf_dvd_iff_pow_eq_one.mpr hpows.2)⟩)
      left_inv := fun p ↦ by
        have ht := diagonalTorusEquiv_symm_dia p.1.1 p.2.1
        ext <;> simp [ht]
      right_inv := fun g ↦ by
        apply Subtype.ext
        exact (diag_eq_dia_of_mem g.2.1).symm
      map_mul' := fun p₁ p₂ ↦ by
        apply Subtype.ext
        exact (dia_mul_dia p₁.1.1 p₁.2.1 p₂.1.1 p₂.2.1).symm }
  have hQcard : Nat.card Q = r ^ 2 := by
    rw [← Nat.card_congr eQU.toEquiv, Nat.card_prod, hUcard, sq]
  have hQnc : ¬ IsCyclic Q := by
    intro hcyc
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Q)
    have hpow : g ^ r = 1 := Subtype.ext g.2.2
    have hdvd : r ^ 2 ∣ r := by
      rw [← hQcard, ← hg]
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hle : r ^ 2 ≤ r := Nat.le_of_dvd hr.pos hdvd
    have hlt : r < r ^ 2 := by nlinarith [hr.one_lt]
    omega
  refine ⟨Q, ⟨hQD, hQcard, hQnc⟩, fun S ⟨hSD, hScard, hSnc⟩ ↦ ?_⟩
  have hS_le_Q : S ≤ Q := by
    intro x hx
    refine ⟨hSD hx, ?_⟩
    have hord : orderOf (⟨x, hx⟩ : S) ∣ r ^ 2 := hScard ▸ orderOf_dvd_natCard _
    obtain ⟨j, hj2, hj⟩ := (Nat.dvd_prime_pow hr).mp hord
    have hj_le : j ≤ 1 := by
      by_contra hj_gt
      have hj2' : j = 2 := by omega
      apply hSnc
      refine ⟨⟨⟨x, hx⟩, fun y ↦ ?_⟩⟩
      have htop : Subgroup.zpowers (⟨x, hx⟩ : S) = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hj, hj2', hScard])
      exact Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top y)
    have hdvd_r : orderOf x ∣ r := by
      have hxord : orderOf x = r ^ j := by simpa [Subgroup.orderOf_mk] using hj
      rw [hxord]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le with rfl | rfl <;> simp
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd_r
  exact Subgroup.eq_of_le_of_card_ge hS_le_Q (by rw [hQcard, hScard])

/-- The unique non-cyclic subgroup of $D(2, q)$ of order $r^2$ is invariant under the Weyl
involution $a$. -/
theorem weyl_conj_eq_self_of_noncyclic_prime_sq {F : Type*} [Field F] [Finite F]
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ Nat.card F - 1)
    {S : Subgroup (GL (Fin 2) F)} (hSD : S ≤ TauCeti.diagonalTorus F 2)
    (hScard : Nat.card S = r ^ 2) (hSnc : ¬ IsCyclic S) :
    MulAut.conj (TauCeti.GL2WeylElement F) • S = S := by
  obtain ⟨Q, _, hQuniq⟩ := unique_noncyclic_prime_sq_le_diagonalTorus hr hdvd
  let a := TauCeti.GL2WeylElement F
  let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F) (MulAut.conj a)).subgroupMap S
  have haS_D : MulAut.conj a • S ≤ TauCeti.diagonalTorus F 2 :=
    conj_smul_le_diagonalTorus_of_mem_monomialSubgroup (gl2WeylElement_mem_monomialSubgroup F) hSD
  have haS_card : Nat.card ↥(MulAut.conj a • S) = r ^ 2 :=
    (Nat.card_congr φ.toEquiv).symm.trans hScard
  have haS_nc : ¬ IsCyclic ↥(MulAut.conj a • S) := fun h ↦
    hSnc ((MulEquiv.isCyclic φ).mpr h)
  exact (hQuniq (MulAut.conj a • S) ⟨haS_D, haS_card, haS_nc⟩).trans
    (hQuniq S ⟨hSD, hScard, hSnc⟩).symm

private lemma isUnit_toAdd_iff_orderOf {n : ℕ} (hn : 0 < n) (u : Multiplicative (ZMod n)) :
    IsUnit (Multiplicative.toAdd u) ↔ orderOf u = n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hpow (k : ℕ) : u ^ k = 1 ↔ (k : ZMod n) * Multiplicative.toAdd u = 0 := by
    rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_one, toAdd_pow, nsmul_eq_mul]
  constructor
  · rintro ⟨v, hv⟩
    rw [orderOf_eq_iff hn]
    refine ⟨(hpow n).mpr (by simp), fun m hm hm0 hm1 ↦ ?_⟩
    have hmZ : (m : ZMod n) * Multiplicative.toAdd u = 0 := (hpow m).mp hm1
    have hm0Z : (m : ZMod n) = 0 := by
      calc (m : ZMod n) = (m : ZMod n) * Multiplicative.toAdd u * (v⁻¹ : (ZMod n)ˣ) := by
            rw [← hv]; simp [mul_assoc]
        _ = 0 := by rw [hmZ, zero_mul]
    have hdvd : n ∣ m := (ZMod.natCast_eq_zero_iff m n).mp hm0Z
    exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hm)
  · intro ho
    let x := (Multiplicative.toAdd u).val
    let g := Nat.gcd x n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right x hn
    have hg_n : g ∣ n := Nat.gcd_dvd_right x n
    have hg_x : g ∣ x := Nat.gcd_dvd_left x n
    let k := n / g
    have hkx : k * x = n * (x / g) := by
      calc k * x = (n / g) * (g * (x / g)) := by rw [Nat.mul_div_cancel' hg_x]
        _ = ((n / g) * g) * (x / g) := by ring
        _ = n * (x / g) := by rw [Nat.div_mul_cancel hg_n]
    have hkz : (k : ZMod n) * Multiplicative.toAdd u = 0 := by
      have hcast : ((x : ℕ) : ZMod n) = Multiplicative.toAdd u := ZMod.natCast_zmod_val _
      rw [← hcast, ← Nat.cast_mul, hkx, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hdvd : n ∣ k := ho ▸ orderOf_dvd_iff_pow_eq_one.mpr ((hpow k).mpr hkz)
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hg_n) hg_pos
    have hle : n ≤ n / g := Nat.le_of_dvd hk_pos hdvd
    have hg1 : g = 1 := by
      by_contra hne
      have hg2 : 1 < g := by omega
      exact absurd hle (not_le_of_gt (Nat.div_lt_self hn hg2))
    let v : (ZMod n)ˣ := ZMod.unitOfCoprime x hg1
    refine ⟨v, ?_⟩
    change ((x : ℕ) : ZMod n) = Multiplicative.toAdd u
    exact ZMod.natCast_zmod_val _

private lemma natCard_generators_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    {n : ℕ} (hn : 0 < n) (hcard : Nat.card G = n) :
    Nat.card { g : G // orderOf g = n } = n.totient := by
  subst hcard
  have : NeZero (Nat.card G) := ⟨hn.ne'⟩
  let e := zmodCyclicMulEquiv (inferInstance : IsCyclic G)
  let φ : { g : G // orderOf g = Nat.card G } ≃ (ZMod (Nat.card G))ˣ :=
    { toFun := fun g ↦
        ((isUnit_toAdd_iff_orderOf hn (e.symm g.1)).mpr
          (by rw [e.symm.orderOf_eq]; exact g.2)).unit
      invFun := fun u ↦
        ⟨e (Multiplicative.ofAdd u.1), by
          rw [e.orderOf_eq]
          exact (isUnit_toAdd_iff_orderOf hn (Multiplicative.ofAdd u.1)).mp u.isUnit⟩
      left_inv := fun g ↦ by
        apply Subtype.ext
        simp
      right_inv := fun u ↦ by
        apply Units.ext
        simp }
  rw [Nat.card_congr φ, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma lcm_eq_prime_pow_iff {r β a b : ℕ} (hr : r.Prime) (hβ : 1 ≤ β) :
    Nat.lcm a b = r ^ β ↔
      (a ∣ r ^ β ∧ b ∣ r ^ β) ∧ ¬ (a ∣ r ^ (β - 1) ∧ b ∣ r ^ (β - 1)) := by
  constructor
  · intro hlcm
    refine ⟨⟨hlcm ▸ Nat.dvd_lcm_left a b, hlcm ▸ Nat.dvd_lcm_right a b⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
    have hdvd : r ^ β ∣ r ^ (β - 1) := hlcm ▸ Nat.lcm_dvd ha hb
    have hle : r ^ β ≤ r ^ (β - 1) := Nat.le_of_dvd (pow_pos hr.pos _) hdvd
    have hlt : r ^ (β - 1) < r ^ β := Nat.pow_lt_pow_right hr.one_lt (by omega)
    omega
  · rintro ⟨⟨ha, hb⟩, hnot⟩
    have hlcm_dvd : Nat.lcm a b ∣ r ^ β := Nat.lcm_dvd ha hb
    obtain ⟨j, hjβ, hj⟩ := (Nat.dvd_prime_pow hr).mp hlcm_dvd
    rcases eq_or_lt_of_le hjβ with rfl | hj_lt
    · exact hj
    · exfalso
      apply hnot
      have hj_le : j ≤ β - 1 := by omega
      have hj_dvd : Nat.lcm a b ∣ r ^ (β - 1) := hj ▸ pow_dvd_pow r hj_le
      exact ⟨(Nat.dvd_lcm_left a b).trans hj_dvd, (Nat.dvd_lcm_right a b).trans hj_dvd⟩

/-- **Lemma (`[PKGV2023, Lemma 2.2]`, cyclic count)**: For any prime $r$ and $\beta \ge 1$ with
$r^\beta \mid q - 1$, $D(2, q)$ contains exactly $r^\beta + r^{\beta - 1}$ cyclic subgroups of
order $r^\beta$. -/
theorem natCard_cyclic_subgroups_diagonalTorus {F : Type*} [Field F] [Finite F]
    {r β : ℕ} (hr : r.Prime) (hβ : 1 ≤ β) (hdvd : r ^ β ∣ Nat.card F - 1) :
    Nat.card { S : Subgroup (GL (Fin 2) F) //
      S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ β ∧ IsCyclic S } =
      r ^ β + r ^ (β - 1) := by
  classical
  have _ : IsCyclic Fˣ := isCyclic_units_finite F
  have hrβ_pos : 0 < r ^ β := pow_pos hr.pos β
  have hdvdU : r ^ β ∣ Nat.card Fˣ := by rwa [Nat.card_units]
  have hdvdU1 : r ^ (β - 1) ∣ Nat.card Fˣ :=
    (pow_dvd_pow r (Nat.sub_le β 1)).trans hdvdU
  obtain ⟨Uβ, hUβ_card, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hdvdU
  obtain ⟨Uβ1, hUβ1_card, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hdvdU1
  let A := { g : GL (Fin 2) F // g ∈ TauCeti.diagonalTorus F 2 ∧ orderOf g = r ^ β }
  let 𝒞 := { S : Subgroup (GL (Fin 2) F) //
    S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ β ∧ IsCyclic S }
  let eA_sig : A ≃ Σ S : 𝒞, { g : S.1 // orderOf g = r ^ β } :=
    { toFun := fun g ↦
        ⟨⟨Subgroup.zpowers g.1, Subgroup.zpowers_le.mpr g.2.1,
          (Nat.card_zpowers g.1).trans g.2.2, inferInstance⟩,
          ⟨⟨g.1, Subgroup.mem_zpowers g.1⟩, by simpa [Subgroup.orderOf_mk] using g.2.2⟩⟩
      invFun := fun ⟨S, g⟩ ↦ ⟨g.1.1, S.2.1 g.1.2, by simpa [Subgroup.orderOf_mk] using g.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨S, hSD, hScard, hScyc⟩, ⟨⟨g, hgS⟩, hgord⟩⟩ ↦ by
        have hS_eq : S = Subgroup.zpowers g := by
          symm
          apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgS)
          rw [Nat.card_zpowers, hScard]
          simpa [Subgroup.orderOf_mk] using hgord.ge
        subst hS_eq
        rfl }
  let _ : Finite 𝒞 := Finite.of_injective (fun S : 𝒞 ↦ (S.1 : Set (GL (Fin 2) F))) fun _ _ h ↦
    Subtype.ext (SetLike.coe_injective h)
  let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
  let _ : ∀ S : 𝒞, Fintype { g : S.1 // orderOf g = r ^ β } := fun S ↦ Fintype.ofFinite _
  have hcard_sig : Nat.card A = Nat.card 𝒞 * (r ^ β).totient := by
    rw [Nat.card_congr eA_sig, Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hfib (S : 𝒞) :
        Fintype.card { g : S.1 // orderOf g = r ^ β } = (r ^ β).totient := by
      have _ : IsCyclic S.1 := S.2.2.2
      rw [← Nat.card_eq_fintype_card]
      exact natCard_generators_of_isCyclic hrβ_pos S.2.2.1
    simp [hfib, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card]
  let eD := TauCeti.diagonalTorusEquiv F 2
  let eProd : ↥Uβ × ↥Uβ ≃ A ⊕ (↥Uβ1 × ↥Uβ1) :=
    { toFun := fun p ↦
        if h : p.1.1 ∈ Uβ1 ∧ p.2.1 ∈ Uβ1 then
          Sum.inr (⟨p.1.1, h.1⟩, ⟨p.2.1, h.2⟩)
        else
          Sum.inl ⟨dia p.1.1 p.2.1, dia_mem_diagonalTorus _ _, by
            rw [orderOf_dia, lcm_eq_prime_pow_iff hr hβ]
            refine ⟨⟨(mem_subgroup_units_iff_orderOf_dvd hUβ_card).mp p.1.2,
              (mem_subgroup_units_iff_orderOf_dvd hUβ_card).mp p.2.2⟩, ?_⟩
            intro ⟨h1, h2⟩
            exact h ⟨(mem_subgroup_units_iff_orderOf_dvd hUβ1_card).mpr h1,
              (mem_subgroup_units_iff_orderOf_dvd hUβ1_card).mpr h2⟩⟩
      invFun := fun x ↦
        match x with
        | Sum.inl g =>
          let t := eD.symm ⟨g.1, g.2.1⟩
          have hg_eq : g.1 = dia (t 0) (t 1) := diag_eq_dia_of_mem g.2.1
          have hlcm : Nat.lcm (orderOf (t 0)) (orderOf (t 1)) = r ^ β := by
            rw [← orderOf_dia, ← hg_eq]
            exact g.2.2
          have hmem := (lcm_eq_prime_pow_iff hr hβ).mp hlcm
          (⟨t 0, (mem_subgroup_units_iff_orderOf_dvd hUβ_card).mpr hmem.1.1⟩,
            ⟨t 1, (mem_subgroup_units_iff_orderOf_dvd hUβ_card).mpr hmem.1.2⟩)
        | Sum.inr q =>
          have hU_le : Uβ1 ≤ Uβ :=
            IsCyclic.subgroup_le_iff_natCard_dvd.mpr
              (by rw [hUβ1_card, hUβ_card]; exact pow_dvd_pow r (Nat.sub_le β 1))
          (⟨q.1.1, hU_le q.1.2⟩, ⟨q.2.1, hU_le q.2.2⟩)
      left_inv := fun p ↦ by
        by_cases h : p.1.1 ∈ Uβ1 ∧ p.2.1 ∈ Uβ1
        · simp [h]
        · dsimp only
          rw [dite_eq_right_of_eq_false (eq_false h)]
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
            dsimp only [eD] <;> rw [diagonalTorusEquiv_symm_dia] <;> rfl
      right_inv := fun x ↦ by
        rcases x with g | q
        · dsimp only
          have hg_eq : g.1 = dia ((eD.symm ⟨g.1, g.2.1⟩) 0) ((eD.symm ⟨g.1, g.2.1⟩) 1) :=
            diag_eq_dia_of_mem g.2.1
          have hlcm : Nat.lcm (orderOf ((eD.symm ⟨g.1, g.2.1⟩) 0))
              (orderOf ((eD.symm ⟨g.1, g.2.1⟩) 1)) = r ^ β := by
            rw [← orderOf_dia, ← hg_eq]
            exact g.2.2
          have hnot : ¬ ((eD.symm ⟨g.1, g.2.1⟩) 0 ∈ Uβ1 ∧
              (eD.symm ⟨g.1, g.2.1⟩) 1 ∈ Uβ1) := by
            intro ⟨h1, h2⟩
            exact ((lcm_eq_prime_pow_iff hr hβ).mp hlcm).2
              ⟨(mem_subgroup_units_iff_orderOf_dvd hUβ1_card).mp h1,
                (mem_subgroup_units_iff_orderOf_dvd hUβ1_card).mp h2⟩
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          congr 1
          exact Subtype.ext hg_eq.symm
        · simp [q.1.2, q.2.2] }
  have hcard_prod :
      r ^ β * r ^ β = Nat.card A + r ^ (β - 1) * r ^ (β - 1) := by
    have h := Nat.card_congr eProd
    rw [Nat.card_prod, hUβ_card, Nat.card_sum, Nat.card_prod, hUβ1_card] at h
    exact h
  have htot : (r ^ β).totient = r ^ (β - 1) * (r - 1) := Nat.totient_prime_pow hr hβ
  have htot_eq : (r ^ β).totient = r ^ β - r ^ (β - 1) := by
    rw [htot, Nat.mul_sub_left_distrib, mul_one]
    have hpow : r ^ (β - 1) * r = r ^ β := by
      conv_rhs => rw [← Nat.sub_add_cancel hβ, pow_succ]
    rw [hpow]
  have hdiff : (r ^ β).totient * Nat.card 𝒞 = (r ^ β).totient * (r ^ β + r ^ (β - 1)) := by
    have hA_eq : Nat.card A = r ^ β * r ^ β - r ^ (β - 1) * r ^ (β - 1) := by omega
    have hle : r ^ (β - 1) ≤ r ^ β := pow_le_pow_right₀ hr.pos (Nat.sub_le β 1)
    have hfactor :
        r ^ β * r ^ β - r ^ (β - 1) * r ^ (β - 1) =
          (r ^ β - r ^ (β - 1)) * (r ^ β + r ^ (β - 1)) := by
      zify [hle, mul_le_mul' hle hle]
      ring
    rw [mul_comm (r ^ β).totient, ← hcard_sig, hA_eq, hfactor, ← htot_eq]
  have htot_pos : 0 < (r ^ β).totient := Nat.totient_pos.mpr hrβ_pos
  exact Nat.mul_left_cancel htot_pos hdiff

private lemma pow_zmod_val_eq_zpow {G : Type*} [Group G] {n : ℕ} (hn : 0 < n) (d : G)
    (hd : d ^ n = 1) (m : ℤ) : d ^ m = d ^ ((m : ZMod n).val) := by
  have hn_z : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hq : d ^ (n : ℤ) = 1 := by rw [zpow_natCast, hd]
  have hmod : d ^ m = d ^ (m % (n : ℤ)) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod m (n : ℤ)]
    rw [_root_.zpow_add, _root_.zpow_mul, hq, _root_.one_zpow, one_mul]
  rw [hmod]
  have hcast : ((m % (n : ℤ) : ℤ).toNat : ℤ) = m % (n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m hn_z.ne')
  have hval : (m : ZMod n).val = (m % (n : ℤ)).toNat := by
    have : NeZero n := ⟨hn.ne'⟩
    have hz := ZMod.val_intCast (n := n) m
    exact Nat.cast_inj.mp (hz.trans hcast.symm)
  rw [hval, ← zpow_natCast, hcast]

private lemma weyl_fixed_cyclic_subgroups_equiv_zmod {F : Type*} [Field F] [Finite F]
    {r β : ℕ} (hr : r.Prime) (hβ : 1 ≤ β) (hdvd : r ^ β ∣ Nat.card F - 1) :
    Nonempty ({ S : Subgroup (GL (Fin 2) F) //
      S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ β ∧ IsCyclic S ∧
      MulAut.conj (TauCeti.GL2WeylElement F) • S = S } ≃
      { k : (ZMod (r ^ β))ˣ // k ^ 2 = 1 }) := by
  have _ : IsCyclic Fˣ := isCyclic_units_finite F
  have hrβ_pos : 0 < r ^ β := pow_pos hr.pos β
  have hdvdU : r ^ β ∣ Nat.card Fˣ := by rwa [Nat.card_units]
  obtain ⟨Uβ, hUβ_card, -⟩ := IsCyclic.existsUnique_subgroup_of_dvd_natCard hdvdU
  obtain ⟨⟨u₀, hu₀_mem⟩, hu₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Uβ)
  have hu₀_ord' : orderOf u₀ = r ^ β := by simpa [Subgroup.orderOf_mk, hUβ_card] using hu₀_ord
  have hu₀_pow : u₀ ^ (r ^ β) = 1 := hu₀_ord' ▸ pow_orderOf_eq_one u₀
  have hUβ_zpow : Subgroup.zpowers u₀ = Uβ := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₀_mem)
    rw [Nat.card_zpowers, hu₀_ord', hUβ_card]
  let a := TauCeti.GL2WeylElement F
  let 𝒞fix := { S : Subgroup (GL (Fin 2) F) //
    S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ β ∧ IsCyclic S ∧ MulAut.conj a • S = S }
  let 𝒦 := { k : (ZMod (r ^ β))ˣ // k ^ 2 = 1 }
  let toFunPair : (S : 𝒞fix) →
      { k : 𝒦 // ∀ x ∈ S.1, a * x * a⁻¹ = x ^ ((k.1 : ZMod (r ^ β)).val) } := fun S ↦ by
    classical
    let _ : IsCyclic S.1 := S.2.2.2.1
    let g := Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := S.1))
    have hg_ord : orderOf g = Nat.card S.1 :=
      Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := S.1))
    let t := (TauCeti.diagonalTorusEquiv F 2).symm ⟨g.1, S.2.1 g.2⟩
    have hg_dia : g.1 = dia (t 0) (t 1) := diag_eq_dia_of_mem (S.2.1 g.2)
    have hgo : orderOf (g.1 : GL (Fin 2) F) = Nat.card S.1 :=
      (Subgroup.orderOf_mk (H := S.1) g.1 g.2).symm.trans hg_ord
    have hS_zpow : S.1 = Subgroup.zpowers (g.1 : GL (Fin 2) F) := by
      symm
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
      rw [Nat.card_zpowers, hgo]
    have hconj_in : a * g.1 * a⁻¹ ∈ S.1 := by
      have hmem : MulAut.conj a g.1 ∈ MulAut.conj a • S.1 :=
        Subgroup.smul_mem_pointwise_smul _ (MulAut.conj a) S.1 g.2
      rwa [S.2.2.2.2] at hmem
    have hex_m : ∃ m : ℤ, g.1 ^ m = a * g.1 * a⁻¹ := by
      have hmem' : a * g.1 * a⁻¹ ∈ Subgroup.zpowers (g.1 : GL (Fin 2) F) :=
        Eq.mp (congrArg (fun K : Subgroup (GL (Fin 2) F) ↦ a * g.1 * a⁻¹ ∈ K) hS_zpow) hconj_in
      exact Subgroup.mem_zpowers_iff.mp hmem'
    let m := Classical.choose hex_m
    have hm_eq : g.1 ^ m = a * g.1 * a⁻¹ := Classical.choose_spec hex_m
    have hdia_m : dia (t 0 ^ m) (t 1 ^ m) = dia (t 1) (t 0) := by
      rw [← dia_zpow, ← hg_dia, hm_eq, hg_dia, weyl_mul_dia_mul_weyl_inv]
    obtain ⟨hm0, hm1⟩ := dia_inj hdia_m
    have hg_ord_r : orderOf g.1 = r ^ β := hgo.trans S.2.2.1
    have ho0_dvd : orderOf (t 0) ∣ r ^ β := by
      have := orderOf_dia (t 0) (t 1)
      rw [← hg_dia, hg_ord_r] at this
      exact this ▸ Nat.dvd_lcm_left _ _
    have ht0_pow : t 0 ^ (r ^ β) = 1 := orderOf_dvd_iff_pow_eq_one.mp ho0_dvd
    have ho01 : orderOf (t 0) = orderOf (t 1) := by
      apply Nat.dvd_antisymm
      · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
        rw [← hm1, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
          zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow]
      · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
        rw [← hm0, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul,
          zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow]
    have ho0_eq : orderOf (t 0) = r ^ β := by
      have := orderOf_dia (t 0) (t 1)
      rw [← hg_dia, hg_ord_r, ← ho01, Nat.lcm_self] at this
      exact this.symm
    have hsq : t 0 ^ (m * m) = t 0 := by
      rw [_root_.zpow_mul, hm0, hm1]
    have hpow_z : ((m * m : ℤ) : ZMod (r ^ β)) = 1 := by
      have hd1 : t 0 ^ (m * m - 1) = 1 := by
        rw [_root_.zpow_sub, zpow_one, hsq, mul_inv_cancel]
      have hmod := pow_zmod_val_eq_zpow hrβ_pos (t 0) ht0_pow (m * m - 1)
      rw [hd1] at hmod
      have hdvd_val : r ^ β ∣ ((m * m - 1 : ℤ) : ZMod (r ^ β)).val := by
        have hord_dvd := orderOf_dvd_iff_pow_eq_one.mpr hmod.symm
        rwa [ho0_eq] at hord_dvd
      have hzero : ((m * m - 1 : ℤ) : ZMod (r ^ β)) = 0 := by
        have : NeZero (r ^ β) := ⟨hrβ_pos.ne'⟩
        rw [← ZMod.natCast_zmod_val ((m * m - 1 : ℤ) : ZMod (r ^ β))]
        exact (ZMod.natCast_eq_zero_iff _ (r ^ β)).mpr hdvd_val
      have heq1 : ((m * m : ℤ) : ZMod (r ^ β)) - 1 = 0 := by simpa using hzero
      exact sub_eq_zero.mp heq1
    have hkz : (m : ZMod (r ^ β)) * (m : ZMod (r ^ β)) = 1 := by
      simpa [Int.cast_mul] using hpow_z
    have hconj_eq : ∀ x ∈ S.1, a * x * a⁻¹ = x ^ ((m : ZMod (r ^ β)).val) := by
      intro x hx
      have hx' : x ∈ Subgroup.zpowers (g.1 : GL (Fin 2) F) :=
        Eq.mp (congrArg (fun K : Subgroup (GL (Fin 2) F) ↦ x ∈ K) hS_zpow) hx
      obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx'
      have hg_pow : (g.1 : GL (Fin 2) F) ^ (r ^ β) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hg_ord_r.dvd
      have hm_nat := pow_zmod_val_eq_zpow hrβ_pos (g.1 : GL (Fin 2) F) hg_pow m
      calc a * g.1 ^ c * a⁻¹
          = (MulAut.conj a) (g.1 ^ c) := rfl
        _ = ((MulAut.conj a) g.1) ^ c := map_zpow _ g.1 c
        _ = (a * g.1 * a⁻¹) ^ c := rfl
        _ = (g.1 ^ m) ^ c := by rw [hm_eq]
        _ = (g.1 ^ ((m : ZMod (r ^ β)).val)) ^ c := by rw [hm_nat]
        _ = (g.1 ^ (((m : ZMod (r ^ β)).val : ℕ) : ℤ)) ^ c := by rw [zpow_natCast]
        _ = g.1 ^ ((((m : ZMod (r ^ β)).val : ℕ) : ℤ) * c) := (_root_.zpow_mul _ _ _).symm
        _ = g.1 ^ (c * (((m : ZMod (r ^ β)).val : ℕ) : ℤ)) := by rw [mul_comm]
        _ = (g.1 ^ c) ^ (((m : ZMod (r ^ β)).val : ℕ) : ℤ) := _root_.zpow_mul _ _ _
        _ = (g.1 ^ c) ^ ((m : ZMod (r ^ β)).val) := zpow_natCast _ _
    exact ⟨⟨⟨(m : ZMod (r ^ β)), (m : ZMod (r ^ β)), hkz, hkz⟩, by
      apply Units.ext
      simpa [sq] using hkz⟩, hconj_eq⟩
  let toFun : 𝒞fix → 𝒦 := fun S ↦ (toFunPair S).1
  have htoFun : ∀ S : 𝒞fix, ∀ x ∈ S.1,
      a * x * a⁻¹ = x ^ (((toFun S).1 : ZMod (r ^ β)).val) :=
    fun S x hx ↦ (toFunPair S).2 x hx
  let invFun : 𝒦 → 𝒞fix := fun k ↦
    let g := dia u₀ (u₀ ^ (k.1 : ZMod (r ^ β)).val)
    ⟨Subgroup.zpowers g, Subgroup.zpowers_le.mpr (dia_mem_diagonalTorus _ _), by
      rw [Nat.card_zpowers, orderOf_dia, hu₀_ord']
      have hdiv : orderOf (u₀ ^ (k.1 : ZMod (r ^ β)).val) ∣ r ^ β :=
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, pow_mul, hu₀_pow, one_pow])
      exact Nat.lcm_eq_left hdiv, inferInstance, by
      have hfix : a * g * a⁻¹ ∈ Subgroup.zpowers g := by
        dsimp only [g]
        rw [weyl_mul_dia_mul_weyl_inv]
        refine Subgroup.mem_zpowers_iff.mpr ⟨((k.1 : ZMod (r ^ β)).val : ℤ), ?_⟩
        rw [dia_zpow, zpow_natCast, zpow_natCast]
        congr 1
        rw [← pow_mul, ← zpow_natCast,
          pow_zmod_val_eq_zpow hrβ_pos u₀ hu₀_pow
            (((k.1 : ZMod (r ^ β)).val * (k.1 : ZMod (r ^ β)).val : ℕ) : ℤ)]
        have : Fact (1 < r ^ β) := ⟨one_lt_pow₀ hr.one_lt (by omega)⟩
        have hk2 :
            ((((k.1 : ZMod (r ^ β)).val * (k.1 : ZMod (r ^ β)).val : ℕ) : ℤ) :
              ZMod (r ^ β)) = 1 := by
          rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, ← sq,
            ← Units.val_pow_eq_pow_val, k.2, Units.val_one]
        have hval1 :
            ((((k.1 : ZMod (r ^ β)).val * (k.1 : ZMod (r ^ β)).val : ℕ) : ℤ) :
              ZMod (r ^ β)).val = 1 :=
          (congrArg ZMod.val hk2).trans (ZMod.val_one (r ^ β))
        rw [hval1, pow_one]
      have hle : MulAut.conj a • Subgroup.zpowers g ≤ Subgroup.zpowers g := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        change a * g ^ n * a⁻¹ ∈ Subgroup.zpowers g
        rw [← MulAut.conj_apply a (g ^ n), map_zpow, MulAut.conj_apply]
        exact (Subgroup.zpowers g).zpow_mem hfix n
      let φ := (MulDistribMulAction.toMulEquiv (GL (Fin 2) F)
        (MulAut.conj a)).subgroupMap (Subgroup.zpowers g)
      have hcard_eq : Nat.card ↥(MulAut.conj a • Subgroup.zpowers g) =
          Nat.card ↥(Subgroup.zpowers g) :=
        (Nat.card_congr φ.toEquiv).symm
      exact Subgroup.eq_of_le_of_card_ge hle hcard_eq.ge⟩
  refine ⟨⟨toFun, invFun, fun S ↦ ?_, fun k ↦ ?_⟩⟩
  · apply Subtype.ext
    dsimp only [invFun]
    classical
    let _ : IsCyclic S.1 := S.2.2.2.1
    let g := Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := S.1))
    have hg_ord : orderOf g = Nat.card S.1 :=
      Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := S.1))
    let t := (TauCeti.diagonalTorusEquiv F 2).symm ⟨g.1, S.2.1 g.2⟩
    have hg_dia : g.1 = dia (t 0) (t 1) := diag_eq_dia_of_mem (S.2.1 g.2)
    have hgo : orderOf (g.1 : GL (Fin 2) F) = Nat.card S.1 :=
      (Subgroup.orderOf_mk (H := S.1) g.1 g.2).symm.trans hg_ord
    have hg_ord_r : orderOf g.1 = r ^ β := hgo.trans S.2.2.1
    have hS_zpow : S.1 = Subgroup.zpowers (g.1 : GL (Fin 2) F) := by
      symm
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr g.2)
      rw [Nat.card_zpowers, hgo]
    let v : ℕ := ((toFun S).1 : ZMod (r ^ β)).val
    have hconj_g : a * g.1 * a⁻¹ = g.1 ^ v := htoFun S g.1 g.2
    have hdia_v : dia (t 0 ^ v) (t 1 ^ v) = dia (t 1) (t 0) := by
      rw [← dia_pow, ← hg_dia, ← hconj_g, hg_dia, weyl_mul_dia_mul_weyl_inv]
    obtain ⟨hv0, hv1⟩ := dia_inj hdia_v
    have ho01 : orderOf (t 0) = orderOf (t 1) := by
      apply Nat.dvd_antisymm
      · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
        rw [← hv1, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
        rw [← hv0, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    have ho0_eq : orderOf (t 0) = r ^ β := by
      have := orderOf_dia (t 0) (t 1)
      rw [← hg_dia, hg_ord_r, ← ho01, Nat.lcm_self] at this
      exact this.symm
    have ht0_mem : t 0 ∈ Uβ := (mem_subgroup_units_iff_orderOf_dvd hUβ_card).mpr ho0_eq.dvd
    have ht0_zpow : Subgroup.zpowers (t 0) = Uβ := by
      apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ht0_mem)
      rw [Nat.card_zpowers, ho0_eq, hUβ_card]
    have hu₀_in_t0 : u₀ ∈ Subgroup.zpowers (t 0) := by rw [ht0_zpow]; exact hu₀_mem
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hu₀_in_t0
    have hmem_S : dia u₀ (u₀ ^ v) ∈ S.1 := by
      rw [hS_zpow, hg_dia]
      refine Subgroup.mem_zpowers_iff.mpr ⟨s, ?_⟩
      rw [dia_zpow, hs]
      congr 1
      calc (t 1) ^ s = (t 0 ^ v) ^ s := by rw [hv0]
        _ = (t 0 ^ (v : ℤ)) ^ s := by rw [zpow_natCast]
        _ = t 0 ^ ((v : ℤ) * s) := (_root_.zpow_mul _ _ _).symm
        _ = t 0 ^ (s * (v : ℤ)) := by rw [mul_comm]
        _ = (t 0 ^ s) ^ (v : ℤ) := _root_.zpow_mul _ _ _
        _ = u₀ ^ v := by rw [hs, zpow_natCast]
    have hcard_le : Nat.card S.1 ≤ Nat.card (Subgroup.zpowers (dia u₀ (u₀ ^ v))) := by
      rw [S.2.2.1, Nat.card_zpowers, orderOf_dia, hu₀_ord']
      have hdiv : orderOf (u₀ ^ v) ∣ r ^ β :=
        orderOf_dvd_iff_pow_eq_one.mpr (by rw [← pow_mul, mul_comm, pow_mul, hu₀_pow, one_pow])
      rw [Nat.lcm_eq_left hdiv]
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem_S) hcard_le
  · apply Subtype.ext
    apply Units.ext
    have : NeZero (r ^ β) := ⟨hrβ_pos.ne'⟩
    let S' := invFun k
    let k' := toFun S'
    let g₀ : GL (Fin 2) F := dia u₀ (u₀ ^ ((k.1 : ZMod (r ^ β)).val))
    have hg₀_mem : g₀ ∈ S'.1 := Subgroup.mem_zpowers g₀
    have hconj_g₀ : a * g₀ * a⁻¹ = g₀ ^ ((k'.1 : ZMod (r ^ β)).val) :=
      htoFun S' g₀ hg₀_mem
    have hdia_eq : dia (u₀ ^ ((k.1 : ZMod (r ^ β)).val)) u₀ =
        dia (u₀ ^ ((k'.1 : ZMod (r ^ β)).val))
          ((u₀ ^ ((k.1 : ZMod (r ^ β)).val)) ^ ((k'.1 : ZMod (r ^ β)).val)) := by
      calc dia (u₀ ^ ((k.1 : ZMod (r ^ β)).val)) u₀
          = a * g₀ * a⁻¹ := (weyl_mul_dia_mul_weyl_inv u₀ _).symm
        _ = g₀ ^ ((k'.1 : ZMod (r ^ β)).val) := hconj_g₀
        _ = _ := dia_pow _ _ _
    have hpow_eq : u₀ ^ ((k'.1 : ZMod (r ^ β)).val) = u₀ ^ ((k.1 : ZMod (r ^ β)).val) :=
      (dia_inj hdia_eq).1.symm
    have ha_lt : ((k'.1 : ZMod (r ^ β)).val) < r ^ β := ZMod.val_lt _
    have hb_lt : ((k.1 : ZMod (r ^ β)).val) < r ^ β := ZMod.val_lt _
    have hval_eq : ((k'.1 : ZMod (r ^ β)).val) = ((k.1 : ZMod (r ^ β)).val) := by
      rcases Nat.le_or_le ((k.1 : ZMod (r ^ β)).val) ((k'.1 : ZMod (r ^ β)).val) with hle | hle
      · have h1 : u₀ ^ (((k'.1 : ZMod (r ^ β)).val) - ((k.1 : ZMod (r ^ β)).val)) = 1 := by
          apply mul_right_cancel (b := u₀ ^ ((k.1 : ZMod (r ^ β)).val))
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow_eq]
        have hd_ord : orderOf u₀ ∣ ((k'.1 : ZMod (r ^ β)).val) - ((k.1 : ZMod (r ^ β)).val) :=
          orderOf_dvd_iff_pow_eq_one.mpr h1
        have hd : r ^ β ∣ ((k'.1 : ZMod (r ^ β)).val) - ((k.1 : ZMod (r ^ β)).val) := by
          rwa [hu₀_ord'] at hd_ord
        have hzero : ((k'.1 : ZMod (r ^ β)).val) - ((k.1 : ZMod (r ^ β)).val) = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
      · have h1 : u₀ ^ (((k.1 : ZMod (r ^ β)).val) - ((k'.1 : ZMod (r ^ β)).val)) = 1 := by
          apply mul_right_cancel (b := u₀ ^ ((k'.1 : ZMod (r ^ β)).val))
          rw [← pow_add, Nat.sub_add_cancel hle, one_mul, hpow_eq]
        have hd_ord : orderOf u₀ ∣ ((k.1 : ZMod (r ^ β)).val) - ((k'.1 : ZMod (r ^ β)).val) :=
          orderOf_dvd_iff_pow_eq_one.mpr h1
        have hd : r ^ β ∣ ((k.1 : ZMod (r ^ β)).val) - ((k'.1 : ZMod (r ^ β)).val) := by
          rwa [hu₀_ord'] at hd_ord
        have hzero : ((k.1 : ZMod (r ^ β)).val) - ((k'.1 : ZMod (r ^ β)).val) = 0 :=
          Nat.eq_zero_of_dvd_of_lt hd (by omega)
        omega
    exact ZMod.val_injective (r ^ β) hval_eq

/-- **Lemma (`[PKGV2023, Lemma 2.2]`, Weyl-fixed cyclic count)**: The number of Weyl-invariant
cyclic subgroups of $D(2, q)$ of order $r^\beta$ ($r^\beta \mid q - 1$) is $2$ if $r > 2$,
$1$ if $r = 2, \beta = 1$, and $2$ if $r = 2, \beta = 2$. -/
theorem natCard_weyl_fixed_cyclic_subgroups_diagonalTorus {F : Type*} [Field F] [Finite F]
    {r β : ℕ} (hr : r.Prime) (hβ : 1 ≤ β) (hdvd : r ^ β ∣ Nat.card F - 1)
    (hcase : 2 < r ∨ β = 1 ∨ β = 2) :
    Nat.card { S : Subgroup (GL (Fin 2) F) //
      S ≤ TauCeti.diagonalTorus F 2 ∧ Nat.card S = r ^ β ∧ IsCyclic S ∧
      MulAut.conj (TauCeti.GL2WeylElement F) • S = S } =
      if 2 < r then 2 else if β = 1 then 1 else 2 := by
  obtain ⟨e⟩ := weyl_fixed_cyclic_subgroups_equiv_zmod hr hβ hdvd
  rw [Nat.card_congr e]
  by_cases hr2 : 2 < r
  · simp only [hr2, ↓reduceIte]
    have hn_gt2 : 2 < r ^ β := lt_of_lt_of_le hr2 (Nat.le_self_pow (by omega) r)
    have : NeZero (r ^ β) := ⟨(pow_pos hr.pos β).ne'⟩
    have hne : (1 : (ZMod (r ^ β))ˣ) ≠ -1 := by
      intro heq
      have hv : (1 : ZMod (r ^ β)) = -1 := congrArg Units.val heq
      have h2 : ((2 : ℕ) : ZMod (r ^ β)) = 0 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one]
        exact add_eq_zero_iff_eq_neg.mpr hv
      have hd : r ^ β ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (r ^ β)).mp h2
      have hle := Nat.le_of_dvd (by decide) hd
      omega
    have hmem (k : (ZMod (r ^ β))ˣ) (hk : k ^ 2 = 1) : k = 1 ∨ k = -1 := by
      have hv : (k : ZMod (r ^ β)) ^ 2 = 1 := by simpa using congrArg Units.val hk
      let m := (k : ZMod (r ^ β)).val
      have hm_eq : (m : ZMod (r ^ β)) = k := ZMod.natCast_zmod_val _
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero] at hm_eq
        have h01 : (0 : ZMod (r ^ β)) ^ 2 = 1 := by rw [hm_eq]; exact hv
        rw [sq, zero_mul] at h01
        have hd1 : r ^ β ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (r ^ β)).mp (by simpa using h01.symm)
        have hle1 := Nat.le_of_dvd (by decide) hd1
        omega
      have hdvd_sq : r ^ β ∣ (m - 1) * (m + 1) := by
        have h1le : 1 ≤ m ^ 2 := by nlinarith
        have hm2 : ((m ^ 2 - 1 : ℕ) : ZMod (r ^ β)) = 0 := by
          rw [Nat.cast_sub h1le, Nat.cast_pow, hm_eq, hv, Nat.cast_one, sub_self]
        have hd := (ZMod.natCast_eq_zero_iff _ (r ^ β)).mp hm2
        rwa [show m ^ 2 - 1 = (m - 1) * (m + 1) by zify [hm_pos, h1le]; ring] at hd
      have hnot_both : ¬ r ∣ m - 1 ∨ ¬ r ∣ m + 1 := by
        by_contra hboth
        push Not at hboth
        have hd2 : r ∣ (m + 1) - (m - 1) := Nat.dvd_sub hboth.2 hboth.1
        rw [show (m + 1) - (m - 1) = 2 by omega] at hd2
        have hle := Nat.le_of_dvd (by decide) hd2
        omega
      rcases hnot_both with h1 | h2
      · have hcop : (r ^ β).Coprime (m - 1) := (hr.coprime_iff_not_dvd.mpr h1).pow_left β
        have hd_plus := hcop.dvd_of_dvd_mul_left hdvd_sq
        have hzp : ((m + 1 : ℕ) : ZMod (r ^ β)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (r ^ β)).mpr hd_plus
        right
        apply Units.ext
        rw [Nat.cast_add, Nat.cast_one] at hzp
        rw [Units.val_neg, Units.val_one, ← hm_eq]
        exact eq_neg_of_add_eq_zero_left hzp
      · have hcop : (r ^ β).Coprime (m + 1) := (hr.coprime_iff_not_dvd.mpr h2).pow_left β
        have hd_minus := hcop.dvd_of_dvd_mul_right hdvd_sq
        have hzm : ((m - 1 : ℕ) : ZMod (r ^ β)) = 0 :=
          (ZMod.natCast_eq_zero_iff _ (r ^ β)).mpr hd_minus
        left
        apply Units.ext
        rw [Units.val_one, ← hm_eq]
        rw [Nat.cast_sub hm_pos, Nat.cast_one] at hzm
        exact sub_eq_zero.mp hzm
    let eBool : { k : (ZMod (r ^ β))ˣ // k ^ 2 = 1 } ≃ Bool :=
      { toFun := fun k ↦ if k.1 = 1 then true else false
        invFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨-1, neg_one_sq⟩
        left_inv := fun k ↦ Subtype.ext (by
          dsimp only
          rcases hmem k.1 k.2 with h1 | h2
          · simp [h1]
          · have hne' : k.1 ≠ 1 := fun h ↦ hne (h.symm.trans h2)
            simp only [hne', ite_false]
            exact h2.symm)
        right_inv := fun b ↦ by
          cases b
          · simp [hne.symm]
          · simp }
    rw [Nat.card_congr eBool, Nat.card_eq_fintype_card, Fintype.card_bool]
  · have hr_eq2 : r = 2 := by have := hr.two_le; omega
    subst hr_eq2
    simp only [hr2, ↓reduceIte]
    rcases hcase with hgt | rfl | rfl
    · exact absurd hgt hr2
    · simp only [↓reduceIte]
      rw [pow_one]
      have huniq : Unique { k : (ZMod 2)ˣ // k ^ 2 = 1 } :=
        { default := ⟨1, one_pow 2⟩
          uniq := fun k ↦ Subtype.ext ((by decide : ∀ x : (ZMod 2)ˣ, x = 1) k.1) }
      exact Nat.card_unique
    · simp only [show ¬ (2 = 1) by decide, ↓reduceIte]
      rw [show (2 ^ 2 : ℕ) = 4 by norm_num]
      let eZ4 : { k : (ZMod 4)ˣ // k ^ 2 = 1 } ≃ Bool :=
        { toFun := fun k ↦ if k.1 = 1 then true else false
          invFun := fun b ↦ if b then ⟨1, one_pow 2⟩ else ⟨-1, neg_one_sq⟩
          left_inv := fun k ↦ Subtype.ext (by
            dsimp only
            have hcases : k.1 = 1 ∨ k.1 = -1 :=
              (by decide : ∀ x : (ZMod 4)ˣ, x = 1 ∨ x = -1) k.1
            rcases hcases with h1 | h2
            · simp [h1]
            · have hne' : k.1 ≠ 1 := by rw [h2]; decide
              simp only [hne', ite_false]
              exact h2.symm)
          right_inv := fun b ↦ by
            cases b <;> decide }
      rw [Nat.card_congr eZ4, Nat.card_eq_fintype_card, Fintype.card_bool]

end PrimePowerCounts

end Papers.arxiv_2409_08571
