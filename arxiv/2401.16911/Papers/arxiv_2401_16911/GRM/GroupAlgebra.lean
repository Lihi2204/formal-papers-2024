module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.AbelianCode.Dimension
public import PaperLib.InformationTheory.Coding.GroupAlgebraCode
public import TauCeti.InformationTheory.Coding.ParityExtension

/-!
# Group Algebra Ambient Space and Cyclic-to-Group-Algebra Embedding

Formalization of the ambient group algebra $\mathbb{F} G$ and its cyclic-code embedding from
Section IV (`\label{GRMcodes}`) of José Joaquín Bernal, *"Generalized Reed-Muller codes: A new
construction of information sets"* (`arXiv:2401.16911v1`):

* The explicit enumeration `fieldExpEnum` ($0 \mapsto \mathrm{none}$, $\alpha^i \mapsto
  \mathrm{some}\ i$) and `F`-linear isomorphism `groupAlgebraEquiv` identifying
  `AddMonoidAlgebra F E` ($\mathbb{F} G$) with `Option (ZMod n) → F` via
  `InformationTheory.groupAlgebraEquivFun` (`main.tex` lines 246–252, `\eqref{polynomial}`).
* The canonical cyclic-to-group-algebra embedding `cyclicAlgebraToGroupAlgebra` from
  $\mathbb{A}(n) = \mathbb{F}[X]/\langle X^n - 1 \rangle$ into $\mathbb{F} G$ (`main.tex`
  lines 269–273, `\eqref{inmersionciclicos}`), coinciding with `TauCeti.parityExtension`
  (`map_cyclicAlgebraToGroupAlgebra_eq_map_parityExtension`).

## Main declarations

* `Papers.«arxiv-2401.16911».fieldExpEnum`,
  `Papers.«arxiv-2401.16911».groupAlgebraEquiv`,
  `Papers.«arxiv-2401.16911».cyclicAlgebraToGroupAlgebra`,
  `Papers.«arxiv-2401.16911».cyclicAlgebraToGroupAlgebra_injective`,
  `Papers.«arxiv-2401.16911».cyclicAlgebraToGroupAlgebra_apply_mk_codewordToPoly`,
  `Papers.«arxiv-2401.16911».map_cyclicAlgebraToGroupAlgebra_eq_map_parityExtension`.

## Source correspondence

* `main.tex`: `\label{GRMcodes}` (lines 244–275), including
  `\eqref{polynomial}` (lines 248–252) and `\eqref{inmersionciclicos}` (lines 269–273).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset Polynomial

/-! ### 1. Group algebra ambient space $\mathbb{F} G$ and coordinate enumeration -/

section GroupAlgebraAmbient

variable {F E : Type*} {n : ℕ}

/-- Explicit enumeration `Option (ZMod n) ≃ E` sending `none` to `0` and `some i` to `α ^ i.val`,
given a primitive $n$-th root of unity `α : E` in a field `E` of cardinality `n + 1`. -/
noncomputable def fieldExpEnum (n : ℕ) [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) : Option (ZMod n) ≃ E :=
  Equiv.ofBijective (fun j : Option (ZMod n) ↦ j.elim 0 (fun i ↦ α ^ i.val))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro a b hab
      rcases a with _ | i <;> rcases b with _ | j
      · rfl
      · exfalso; exact pow_ne_zero j.val (hα.ne_zero (NeZero.ne n)) hab.symm
      · exfalso; exact pow_ne_zero i.val (hα.ne_zero (NeZero.ne n)) hab
      · congr 1
        exact ZMod.val_injective n (hα.pow_inj i.val_lt j.val_lt hab),
      by rw [Fintype.card_option, ZMod.card, hn]⟩)

@[simp, grind =]
theorem fieldExpEnum_none [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) :
    fieldExpEnum n hα hn none = 0 := by
  rw [fieldExpEnum]; rfl

@[simp, grind =]
theorem fieldExpEnum_some [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (i : ZMod n) :
    fieldExpEnum n hα hn (some i) = α ^ i.val := by
  rw [fieldExpEnum]; rfl

/-- Image of `some '' S` under `fieldExpEnum` is `{α^i | i ∈ S} ⊆ E`. -/
theorem fieldExpEnum_image_some [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (S : Set (ZMod n)) :
    fieldExpEnum n hα hn '' (some '' S) = (fun i : ZMod n ↦ α ^ i.val) '' S := by
  rw [Set.image_image]
  simp_rw [fieldExpEnum_some]

/-- Image of `insert none (some '' S)` under `fieldExpEnum` is `{0} ∪ {α^i | i ∈ S} ⊆ E`. -/
theorem fieldExpEnum_image_insert_none [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (S : Set (ZMod n)) :
    fieldExpEnum n hα hn '' insert none (some '' S) =
      insert (0 : E) ((fun i : ZMod n ↦ α ^ i.val) '' S) := by
  rw [Set.image_insert_eq, fieldExpEnum_none, fieldExpEnum_image_some]

/-- Canonical `F`-linear equivalence between the additive group algebra `AddMonoidAlgebra F E`
($\mathbb{F} G$) and `Option (ZMod n) → F` via `InformationTheory.groupAlgebraEquivFun` and
`fieldExpEnum`. -/
noncomputable def groupAlgebraEquiv (F : Type*) [Field F] (n : ℕ) [NeZero n] {E : Type*}
    [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) :
    AddMonoidAlgebra F E ≃ₗ[F] (Option (ZMod n) → F) :=
  (InformationTheory.groupAlgebraEquivFun (F := F) (G := E)).trans
    (LinearEquiv.funCongrLeft F F (fieldExpEnum n hα hn))

theorem groupAlgebraEquiv_def (F : Type*) [Field F] (n : ℕ) [NeZero n] {E : Type*}
    [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) :
    groupAlgebraEquiv F n hα hn =
      (InformationTheory.groupAlgebraEquivFun (F := F) (G := E)).trans
        (LinearEquiv.funCongrLeft F F (fieldExpEnum n hα hn)) := by
  rw [groupAlgebraEquiv]

@[simp, grind =]
theorem groupAlgebraEquiv_apply_none [Field F] [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (f : AddMonoidAlgebra F E) :
    groupAlgebraEquiv F n hα hn f none = f.coeff 0 := by
  rw [groupAlgebraEquiv_def]
  change InformationTheory.groupAlgebraEquivFun f (fieldExpEnum n hα hn none) = f.coeff 0
  rw [fieldExpEnum_none, InformationTheory.groupAlgebraEquivFun_apply]

@[simp, grind =]
theorem groupAlgebraEquiv_apply_some [Field F] [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (f : AddMonoidAlgebra F E)
    (i : ZMod n) :
    groupAlgebraEquiv F n hα hn f (some i) = f.coeff (α ^ i.val) := by
  rw [groupAlgebraEquiv_def]
  change InformationTheory.groupAlgebraEquivFun f (fieldExpEnum n hα hn (some i)) =
    f.coeff (α ^ i.val)
  rw [fieldExpEnum_some, InformationTheory.groupAlgebraEquivFun_apply]

theorem groupAlgebraEquiv_single_zero [Field F] [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (b : F) :
    groupAlgebraEquiv F n hα hn (AddMonoidAlgebra.single (0 : E) b) =
      Pi.single (none : Option (ZMod n)) b := by
  classical
  ext j
  cases j with
  | none => simp
  | some i =>
    have hne : α ^ i.val ≠ 0 := pow_ne_zero i.val (hα.ne_zero (NeZero.ne n))
    simp [AddMonoidAlgebra.coeff_single, hne]

theorem groupAlgebraEquiv_single_pow [Field F] [NeZero n] [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveRoot α n) (hn : Fintype.card E = n + 1) (i : ZMod n) (a : F) :
    groupAlgebraEquiv F n hα hn (AddMonoidAlgebra.single (α ^ i.val) a) =
      Pi.single (some i) a := by
  classical
  ext j
  cases j with
  | none =>
    have hne : (0 : E) ≠ α ^ i.val := (pow_ne_zero i.val (hα.ne_zero (NeZero.ne n))).symm
    simp [AddMonoidAlgebra.coeff_single, hne]
  | some k =>
    simp only [groupAlgebraEquiv_apply_some, AddMonoidAlgebra.coeff_single, Pi.single_apply,
      Option.some.injEq]
    by_cases hki : k = i
    · subst hki; simp
    · have hne : α ^ i.val ≠ α ^ k.val :=
        fun h ↦ hki (ZMod.val_injective n (hα.pow_inj k.val_lt i.val_lt h.symm))
      simp [hne, hki]

private lemma zmodFinEquiv_val (n : ℕ) [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  rcases n, ‹NeZero n› with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rfl

/-- The canonical $\mathbb{F}$-linear embedding of the cyclic ambient algebra $\mathbb{A}(n) =
\mathbb{F}[X]/\langle X^n - 1 \rangle$ into the group algebra $\mathbb{F} G$ sending
$\sum_{i=0}^{n-1} a_i X^i$ to $(-\sum_{i=0}^{n-1} a_i) X^0 + \sum_{i=0}^{n-1} a_i X^{\alpha^i}$.
-/
noncomputable def cyclicAlgebraToGroupAlgebra (F : Type*) [Field F] (n : ℕ) [NeZero n]
    {E : Type*} [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) :
    (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) →ₗ[F] AddMonoidAlgebra F E :=
  (groupAlgebraEquiv F n hα hn).symm.toLinearMap.comp
    (TauCeti.parityExtend.comp
      ((LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv).toLinearMap.comp
        (TauCeti.cyclicQuotLinearEquiv F n).symm.toLinearMap))

theorem cyclicAlgebraToGroupAlgebra_def (F : Type*) [Field F] (n : ℕ) [NeZero n]
    {E : Type*} [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) :
    cyclicAlgebraToGroupAlgebra F n hα hn =
      (groupAlgebraEquiv F n hα hn).symm.toLinearMap.comp
        (TauCeti.parityExtend.comp
          ((LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv).toLinearMap.comp
            (TauCeti.cyclicQuotLinearEquiv F n).symm.toLinearMap)) := by
  rw [cyclicAlgebraToGroupAlgebra]

/-- The linear embedding `cyclicAlgebraToGroupAlgebra` is injective. -/
theorem cyclicAlgebraToGroupAlgebra_injective (F : Type*) [Field F] (n : ℕ) [NeZero n]
    {E : Type*} [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) :
    Function.Injective (cyclicAlgebraToGroupAlgebra F n hα hn) := by
  rw [cyclicAlgebraToGroupAlgebra_def]
  exact (groupAlgebraEquiv F n hα hn).symm.injective.comp
    (TauCeti.parityExtend_injective.comp
      ((LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv).injective.comp
        (TauCeti.cyclicQuotLinearEquiv F n).symm.injective))

/-- Explicit evaluation of `cyclicAlgebraToGroupAlgebra` on the polynomial representation of a
word $a : \mathrm{Fin}\ n \to F$:
$\sum_{i=0}^{n-1} a_i X^i \mapsto (-\sum_{i=0}^{n-1} a_i) X^0 + \sum_{i=0}^{n-1} a_i
X^{\alpha^i}$. -/
theorem cyclicAlgebraToGroupAlgebra_apply_mk_codewordToPoly [Field F] [NeZero n]
    {E : Type*} [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) (a : Fin n → F) :
    cyclicAlgebraToGroupAlgebra F n hα hn
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (TauCeti.codewordToPoly a)) =
      AddMonoidAlgebra.single (0 : E) (-∑ i : Fin n, a i) +
        ∑ i : Fin n, AddMonoidAlgebra.single (α ^ (i : ℕ)) (a i) := by
  apply (groupAlgebraEquiv F n hα hn).injective
  rw [cyclicAlgebraToGroupAlgebra_def]
  change (groupAlgebraEquiv F n hα hn)
      ((groupAlgebraEquiv F n hα hn).symm
        (TauCeti.parityExtend
          (LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv
            ((TauCeti.cyclicQuotLinearEquiv F n).symm (TauCeti.cyclicQuotLinearEquiv F n a))))) =
    _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, map_add, map_sum,
    groupAlgebraEquiv_single_zero hα hn]
  have hterm : ∀ i : Fin n,
      groupAlgebraEquiv F n hα hn (AddMonoidAlgebra.single (α ^ (i : ℕ)) (a i)) =
        Pi.single (some (ZMod.finEquiv n i)) (a i) := fun i ↦ by
    rw [← zmodFinEquiv_val n i]
    exact groupAlgebraEquiv_single_pow hα hn (ZMod.finEquiv n i) (a i)
  simp_rw [hterm]
  ext j
  cases j with
  | none =>
    rw [TauCeti.parityExtend_none, Pi.add_apply, Pi.single_eq_same, Finset.sum_apply]
    have hzero :
        (∑ i : Fin n, (Pi.single (some (ZMod.finEquiv n i)) (a i) :
          Option (ZMod n) → F) none) = 0 := by
      simp
    rw [hzero, add_zero]
    congr 1
    exact Fintype.sum_equiv (ZMod.finEquiv n).symm.toEquiv _ _ fun _ ↦ rfl
  | some k =>
    rw [TauCeti.parityExtend_some, Pi.add_apply, Finset.sum_apply]
    have hnone0 :
        (Pi.single (none : Option (ZMod n)) (-∑ i : Fin n, a i) :
          Option (ZMod n) → F) (some k) = 0 := by
      simp
    rw [hnone0, zero_add]
    change a ((ZMod.finEquiv n).symm k) = _
    rw [Finset.sum_eq_single ((ZMod.finEquiv n).symm k)]
    · have hself : some (ZMod.finEquiv n ((ZMod.finEquiv n).symm k)) = some k := by simp
      rw [hself, Pi.single_eq_same]
    · intro i _ hi
      refine Pi.single_eq_of_ne (fun h ↦ hi ?_) _
      apply (ZMod.finEquiv n).injective
      simpa using (Option.some.inj h).symm
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Under `cyclicAlgebraToGroupAlgebra`, the image in $\mathbb{F} G$ of any cyclic code `Cstar` on
`ZMod n` coincides with `TauCeti.parityExtension Cstar` transferred via `groupAlgebraEquiv`. -/
theorem map_cyclicAlgebraToGroupAlgebra_eq_map_parityExtension [Field F] [NeZero n]
    {E : Type*} [Field E] [Fintype E] {α : E} (hα : IsPrimitiveRoot α n)
    (hn : Fintype.card E = n + 1) (Cstar : TauCeti.LinearCode F (ZMod n)) :
    ((TauCeti.reindex Cstar (ZMod.finEquiv n).toEquiv).map
        (TauCeti.cyclicQuotLinearEquiv F n).toLinearMap).map
      (cyclicAlgebraToGroupAlgebra F n hα hn) =
      (TauCeti.parityExtension Cstar).map (groupAlgebraEquiv F n hα hn).symm.toLinearMap := by
  ext x
  simp only [Submodule.mem_map, TauCeti.mem_reindex, TauCeti.mem_parityExtension]
  constructor
  · rintro ⟨_, ⟨v, ⟨c, hc, hcv⟩, rfl⟩, rfl⟩
    refine ⟨TauCeti.parityExtend c, ⟨?_, TauCeti.sum_parityExtend c⟩, ?_⟩
    · have hcomp : TauCeti.parityExtend c ∘ some = c := by ext i; simp
      rwa [hcomp]
    · rw [cyclicAlgebraToGroupAlgebra_def]
      dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [LinearEquiv.symm_apply_apply]
      have hvc : LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv v = c := by
        ext k
        change v ((ZMod.finEquiv n).symm k) = c k
        rw [← hcv]
        simp
      rw [hvc]
  · rintro ⟨y, ⟨hy_some, hy_sum⟩, rfl⟩
    refine ⟨TauCeti.cyclicQuotLinearEquiv F n (y ∘ some ∘ ZMod.finEquiv n),
      ⟨y ∘ some ∘ ZMod.finEquiv n, ⟨y ∘ some, hy_some, fun _ ↦ rfl⟩, rfl⟩, ?_⟩
    rw [cyclicAlgebraToGroupAlgebra_def]
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply]
    have hcomp : LinearEquiv.funCongrLeft F F (ZMod.finEquiv n).symm.toEquiv
        (y ∘ some ∘ ZMod.finEquiv n) = y ∘ some := by
      ext k; simp
    rw [hcomp, TauCeti.parityExtend_comp_some hy_sum]

end GroupAlgebraAmbient

end Papers.arxiv_2401_16911
