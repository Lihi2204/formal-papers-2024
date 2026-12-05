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

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2404_09224.Defs

import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Ideal Order, Module Length, and Invariants `varrho` and `xi`

Formalizes the order-equals-length theorem (`order_len`), length invariants `varrho` and `xi`
(and left/right counterparts), equal orders of `a A` and `A a` in the socle, and semi-maximality
from Section 3 (`Fredholm Ideals`) of Niklas Ludwig, *"Quotient Modules of Finite Length and Their
Relation to Fredholm Elements in Semiprime Rings"*, `arXiv:2404.09224v1`.

## Main declarations

- `Papers.arxiv_2404_09224.mem_span_one_sub_iff_mul_eq_zero`,
  `Papers.arxiv_2404_09224.mem_rightSpan_one_sub_iff_mul_eq_zero`,
  `Papers.arxiv_2404_09224.quotientSpanOneSubEquiv`,
  `Papers.arxiv_2404_09224.quotientRightSpanOneSubEquiv`: membership in `A(1 - p)` and
  `(1 - p)A`, and `A / A(1 - p) ≃ A p` with right dual.
- `Papers.arxiv_2404_09224.varrho`, `Papers.arxiv_2404_09224.xi`,
  `Papers.arxiv_2404_09224.varrhoL`, `Papers.arxiv_2404_09224.xiL`,
  `Papers.arxiv_2404_09224.rightVarRho`, `Papers.arxiv_2404_09224.rightXi`,
  `Papers.arxiv_2404_09224.varrhoR`, `Papers.arxiv_2404_09224.xiR`: length invariants.
- `Papers.arxiv_2404_09224.IsSemiMaximal`: semi-maximal left ideals.
- `Papers.arxiv_2404_09224.isFiniteOrder_iff_isFiniteLength_ideal`,
  `Papers.arxiv_2404_09224.idealOrder_eq_length`,
  `Papers.arxiv_2404_09224.rightIdealOrder_eq_length`: order-length equality (`order_len`).
- `Papers.arxiv_2404_09224.rightIdealOrder_rightSpan_eq_idealOrder_span`,
  `Papers.arxiv_2404_09224.length_rightSpan_eq_length_span_of_mem_socle`: Lemma L152.

## Source correspondence

- `article.tex` (`arXiv:2404.09224v1`): Section 3, Lemma `order_len`
  (`L126-L143`), Definition `L145-L150`, Lemma `L152-L160`, and Definition `L195-L197`.

## Formalization Notes

None (note that on L146 and L149, $\mathrm{len}_{\mathcal{A}}(\mathrm{Ran}(L))$ and
$\mathrm{len}_{\mathcal{A}}(\mathcal{A}/a\mathcal{A})$ denote module lengths as right
$\mathcal{A}$-modules, formalized via `Module.length Aᵐᵒᵖ`).
-/

namespace Papers.arxiv_2404_09224

open Module Submodule

public section

section RingHelpers

variable {A : Type*} [Ring A]

/-- Membership in `Ideal.span {1 - p}` for an idempotent `p` holds iff `x * p = 0`. -/
theorem mem_span_one_sub_iff_mul_eq_zero {p x : A} (hp : IsIdempotentElem p) :
    x ∈ (Ideal.span {1 - p} : Ideal A) ↔ x * p = 0 := by
  rw [mem_span_singleton_iff_of_idemp hp.one_sub, mul_sub, mul_one, sub_eq_self]

/-- Membership in `Submodule.span Aᵐᵒᵖ {1 - p}` for an idempotent `p` holds iff `p * x = 0`. -/
theorem mem_rightSpan_one_sub_iff_mul_eq_zero {p x : A} (hp : IsIdempotentElem p) :
    x ∈ (Submodule.span Aᵐᵒᵖ {1 - p} : Submodule Aᵐᵒᵖ A) ↔ p * x = 0 := by
  rw [mem_rightSpan_singleton_iff_of_idemp hp.one_sub, sub_mul, one_mul, sub_eq_self]

/-- Characterization of `A ⧸ m` being simple as `m.IsMaximal`. -/
theorem isSimpleModule_quotient_iff_isMaximal {m : Ideal A} :
    IsSimpleModule A (A ⧸ m) ↔ m.IsMaximal := by
  rw [isSimpleModule_iff_isCoatom]
  exact ⟨fun h ↦ ⟨h⟩, fun h ↦ h.out⟩

/-- If `R₁` and `R₂` are right ideals of finite order, then `R₁ ⊔ R₂` has finite order. -/
theorem isRightFiniteOrder_sup {R₁ R₂ : Submodule Aᵐᵒᵖ A}
    (h₁ : IsRightFiniteOrder R₁) (h₂ : IsRightFiniteOrder R₂) :
    IsRightFiniteOrder (R₁ ⊔ R₂) := by
  rcases h₁ with ⟨k₁, m₁, hm₁, rfl⟩
  rcases h₂ with ⟨k₂, m₂, hm₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append m₁ m₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]; exact hm₁ j
    · rw [Fin.append_right]; exact hm₂ j
  · apply le_antisymm
    · refine sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_)
      · rw [← Fin.append_left m₁ m₂ j]
        exact le_iSup (fun i : Fin (k₁ + k₂) ↦ Fin.append m₁ m₂ i) (Fin.castAdd k₂ j)
      · rw [← Fin.append_right m₁ m₂ j]
        exact le_iSup (fun i : Fin (k₁ + k₂) ↦ Fin.append m₁ m₂ i) (Fin.natAdd k₁ j)
    · refine iSup_le (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
      · rw [Fin.append_left]; exact le_trans (le_iSup m₁ j) le_sup_left
      · rw [Fin.append_right]; exact le_trans (le_iSup m₂ j) le_sup_right

/-- The sum `L₁ ⊔ L₂` of two left ideals of finite order has finite order. -/
theorem isFiniteOrder_sup {L₁ L₂ : Ideal A}
    (h₁ : IsFiniteOrder L₁) (h₂ : IsFiniteOrder L₂) :
    IsFiniteOrder (L₁ ⊔ L₂) := by
  rcases h₁ with ⟨k₁, m₁, hm₁, rfl⟩
  rcases h₂ with ⟨k₂, m₂, hm₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append m₁ m₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · rw [Fin.append_left]; exact hm₁ j
    · rw [Fin.append_right]; exact hm₂ j
  · apply le_antisymm
    · refine sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_)
      · rw [← Fin.append_left m₁ m₂ j]
        exact le_iSup (fun i : Fin (k₁ + k₂) ↦ Fin.append m₁ m₂ i) (Fin.castAdd k₂ j)
      · rw [← Fin.append_right m₁ m₂ j]
        exact le_iSup (fun i : Fin (k₁ + k₂) ↦ Fin.append m₁ m₂ i) (Fin.natAdd k₁ j)
    · refine iSup_le (Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_))
      · rw [Fin.append_left]; exact le_trans (le_iSup m₁ j) le_sup_left
      · rw [Fin.append_right]; exact le_trans (le_iSup m₂ j) le_sup_right

/-- For an idempotent `p`, `A ⧸ Ideal.span {1 - p}` is `A`-linearly isomorphic to
`Ideal.span {p}`. -/
noncomputable def quotientSpanOneSubEquiv (p : A) (hp : IsIdempotentElem p) :
    (A ⧸ (Ideal.span {1 - p} : Ideal A)) ≃ₗ[A] (Ideal.span {p} : Ideal A) := by
  let f : A →ₗ[A] (Ideal.span {p} : Ideal A) :=
    { toFun := fun x ↦ ⟨x * p, mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (add_mul x y p)
      map_smul' := fun r x ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
  have hker : LinearMap.ker f = (Ideal.span {1 - p} : Ideal A) := by
    ext x
    simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, f]
    exact (mem_span_one_sub_iff_mul_eq_zero hp).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [mem_span_singleton_iff_of_idemp hp] at hy
    exact ⟨y, Subtype.ext hy⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

/-- Right-ideal analogue: `A ⧸ Submodule.span Aᵐᵒᵖ {1 - p} ≃ₗ[Aᵐᵒᵖ] Submodule.span Aᵐᵒᵖ {p}`. -/
noncomputable def quotientRightSpanOneSubEquiv (p : A) (hp : IsIdempotentElem p) :
    (A ⧸ (Submodule.span Aᵐᵒᵖ {1 - p} : Submodule Aᵐᵒᵖ A)) ≃ₗ[Aᵐᵒᵖ]
      (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) := by
  let f : A →ₗ[Aᵐᵒᵖ] (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) :=
    { toFun := fun x ↦ ⟨p * x, mem_rightSpan_singleton_iff.mpr ⟨x, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add p x y)
      map_smul' := fun r x ↦ Subtype.ext (by
        change p * (r • x) = r • (p * x)
        simp only [MulOpposite.smul_eq_mul_unop, mul_assoc]) }
  have hker : LinearMap.ker f = (Submodule.span Aᵐᵒᵖ {1 - p} : Submodule Aᵐᵒᵖ A) := by
    ext x
    simp only [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero, f]
    exact (mem_rightSpan_one_sub_iff_mul_eq_zero hp).symm
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rw [mem_rightSpan_singleton_iff_of_idemp hp] at hy
    exact ⟨y, Subtype.ext hy⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective f hsurj)

end RingHelpers

section LengthInvariants

variable {A : Type*} [Ring A]

/-- Right-annihilator length invariant
$\varrho(L) = \mathrm{len}_{A^{\mathrm{op}}}(\mathrm{Ran}(L))$ of a left ideal `L`. -/
@[expose] noncomputable def varrho (L : Ideal A) : ℕ∞ :=
  Module.length Aᵐᵒᵖ (ran (L : Set A))

/-- Quotient length invariant $\xi(L) = \mathrm{len}_A(A / L)$ of a left ideal `L`. -/
@[expose] noncomputable def xi (L : Ideal A) : ℕ∞ :=
  Module.length A (A ⧸ L)

/-- Left-annihilator length invariant $\varrho_l(a) = \varrho(A a)$ of an element `a : A`. -/
@[expose] noncomputable def varrhoL (a : A) : ℕ∞ :=
  varrho (Ideal.span {a})

/-- Left quotient length invariant $\xi_l(a) = \xi(A a)$ of an element `a : A`. -/
@[expose] noncomputable def xiL (a : A) : ℕ∞ :=
  xi (Ideal.span {a})

/-- Right-ideal counterpart $\varrho(R) = \mathrm{len}_A(\mathrm{Lan}(R))$. -/
@[expose] noncomputable def rightVarRho (R : Submodule Aᵐᵒᵖ A) : ℕ∞ :=
  Module.length A (lan (R : Set A))

/-- Right-ideal counterpart $\xi(R) = \mathrm{len}_{A^{\mathrm{op}}}(A / R)$. -/
@[expose] noncomputable def rightXi (R : Submodule Aᵐᵒᵖ A) : ℕ∞ :=
  Module.length Aᵐᵒᵖ (A ⧸ R)

/-- Right-annihilator length invariant $\varrho_r(a) = \mathrm{len}_A(\mathrm{Lan}(a))$ of an
element `a : A`. -/
@[expose] noncomputable def varrhoR (a : A) : ℕ∞ :=
  rightVarRho (Submodule.span Aᵐᵒᵖ {a})

/-- Right quotient length invariant $\xi_r(a) = \mathrm{len}_{A^{\mathrm{op}}}(A / a A)$ of an
element `a : A`. -/
@[expose] noncomputable def xiR (a : A) : ℕ∞ :=
  rightXi (Submodule.span Aᵐᵒᵖ {a})

/-- Unfolding lemma for `varrho`. -/
theorem varrho_def (L : Ideal A) : varrho L = Module.length Aᵐᵒᵖ (ran (L : Set A)) := rfl

/-- Unfolding lemma for `xi`. -/
theorem xi_def (L : Ideal A) : xi L = Module.length A (A ⧸ L) := rfl

/-- Unfolding lemma for `varrhoL`. -/
theorem varrhoL_def (a : A) : varrhoL a = varrho (Ideal.span {a}) := rfl

/-- Unfolding lemma for `xiL`. -/
theorem xiL_def (a : A) : xiL a = xi (Ideal.span {a}) := rfl

/-- Unfolding lemma for `rightVarRho`. -/
theorem rightVarRho_def (R : Submodule Aᵐᵒᵖ A) :
    rightVarRho R = Module.length A (lan (R : Set A)) := rfl

/-- Unfolding lemma for `rightXi`. -/
theorem rightXi_def (R : Submodule Aᵐᵒᵖ A) : rightXi R = Module.length Aᵐᵒᵖ (A ⧸ R) := rfl

/-- Unfolding lemma for `varrhoR`. -/
theorem varrhoR_def (a : A) : varrhoR a = rightVarRho (Submodule.span Aᵐᵒᵖ {a}) := rfl

/-- Unfolding lemma for `xiR`. -/
theorem xiR_def (a : A) : xiR a = rightXi (Submodule.span Aᵐᵒᵖ {a}) := rfl

/-- Antitonicity of `xi`. -/
theorem xi_anti {L₁ L₂ : Ideal A} (h : L₁ ≤ L₂) : xi L₂ ≤ xi L₁ :=
  TauCeti.length_quotient_anti h

/-- Antitonicity of `rightXi`. -/
theorem rightXi_anti {R₁ R₂ : Submodule Aᵐᵒᵖ A} (h : R₁ ≤ R₂) : rightXi R₂ ≤ rightXi R₁ :=
  TauCeti.length_quotient_anti h

/-- Antitonicity of `varrho`. -/
theorem varrho_anti {L₁ L₂ : Ideal A} (h : L₁ ≤ L₂) : varrho L₂ ≤ varrho L₁ :=
  Module.length_le_of_injective (Submodule.inclusion (ran_anti h))
    (Submodule.inclusion_injective _)

/-- Antitonicity of `rightVarRho`. -/
theorem rightVarRho_anti {R₁ R₂ : Submodule Aᵐᵒᵖ A} (h : R₁ ≤ R₂) :
    rightVarRho R₂ ≤ rightVarRho R₁ :=
  Module.length_le_of_injective (Submodule.inclusion (lan_anti h))
    (Submodule.inclusion_injective _)

/-- `varrho` of `Ideal.span {a}` equals `Module.length Aᵐᵒᵖ (ran {a})`. -/
theorem varrhoL_eq_length_ran (a : A) :
    varrhoL a = Module.length Aᵐᵒᵖ (ran {a} : Submodule Aᵐᵒᵖ A) := by
  rw [varrhoL_def, varrho_def, ran_span_singleton]

/-- `varrhoR a` equals `Module.length A (lan {a})`. -/
theorem varrhoR_eq_length_lan (a : A) :
    varrhoR a = Module.length A (lan {a} : Ideal A) := by
  rw [varrhoR_def, rightVarRho_def, lan_rightSpan_singleton]

/-- A left ideal `L` is *semi-maximal* if it is an intersection of maximal left ideals. -/
@[expose] def IsSemiMaximal (L : Ideal A) : Prop :=
  ∃ S : Set (Ideal A), (∀ m ∈ S, m.IsMaximal) ∧ L = sInf S

/-- Characterization of `IsSemiMaximal`. -/
theorem isSemiMaximal_iff {L : Ideal A} :
    IsSemiMaximal L ↔ ∃ S : Set (Ideal A), (∀ m ∈ S, m.IsMaximal) ∧ L = sInf S :=
  Iff.rfl

/-- `L` is semi-maximal iff every element outside `L` is avoided by a maximal left ideal
containing `L`. -/
theorem isSemiMaximal_iff_forall_not_mem {L : Ideal A} :
    IsSemiMaximal L ↔ ∀ x ∉ L, ∃ m : Ideal A, m.IsMaximal ∧ L ≤ m ∧ x ∉ m := by
  constructor
  · rintro ⟨S, hS, rfl⟩ x hx
    rw [Submodule.mem_sInf] at hx
    push Not at hx
    rcases hx with ⟨m, hmS, hxm⟩
    exact ⟨m, hS m hmS, sInf_le hmS, hxm⟩
  · intro h
    refine ⟨{m : Ideal A | m.IsMaximal ∧ L ≤ m}, fun _ hm ↦ hm.1, le_antisymm ?_ ?_⟩
    · exact le_sInf fun _ hm ↦ hm.2
    · intro x hx
      by_contra hxL
      obtain ⟨m, hm_max, hLm, hxm⟩ := h x hxL
      exact hxm ((Submodule.mem_sInf.mp hx) m ⟨hm_max, hLm⟩)

end LengthInvariants

section OrderLength

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

private theorem idealOrder_le_coe_of_length_eq :
    ∀ k : ℕ, ∀ L : Ideal A, Module.length A L = (k : ℕ∞) →
      idealOrder L ≤ (k : ℕ∞) ∧ IsFiniteOrder L := by
  intro k
  induction k with
  | zero =>
    intro L hL
    have hsub : Subsingleton L := Module.length_eq_zero_iff.mp hL
    have hbot : L = ⊥ := by
      ext x
      simp only [Ideal.mem_bot]
      exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : L) 0),
        fun hx ↦ hx ▸ L.zero_mem⟩
    refine ⟨idealOrder_le_coe_iff.mpr ⟨0, Fin.elim0, le_rfl, fun i ↦ i.elim0, ?_⟩,
      ⟨0, Fin.elim0, fun i ↦ i.elim0, ?_⟩⟩
    · rw [hbot, iSup_of_empty]
    · rw [hbot, iSup_of_empty]
  | succ k ih =>
    intro L hL
    have hnt : Nontrivial L := Module.length_pos_iff.mp (by rw [hL]; simp)
    have hfin : IsFiniteLength A L :=
      Module.length_ne_top_iff.mp (by rw [hL]; exact (WithTop.coe_lt_top _).ne)
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfin
    obtain ⟨m₀, hm₀_ne, hm₀_min⟩ :=
      IsArtinian.set_has_minimal {S : Submodule A L | S ≠ ⊥} ⟨⊤, top_ne_bot⟩
    have hm₀_atom : IsAtom m₀ :=
      ⟨hm₀_ne, fun b hb ↦ by_contra fun hb0 ↦ hm₀_min b hb0 hb⟩
    let m : Ideal A := m₀.map L.subtype
    have hm_simp : IsSimpleModule A m :=
      (LinearEquiv.isSimpleModule_iff (Submodule.equivMapOfInjective L.subtype
        L.injective_subtype m₀)).mp (isSimpleModule_iff_isAtom.mpr hm₀_atom)
    obtain ⟨p, hp_id, _, hm_eq⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hm_simp
    let L' : Ideal A := L ⊓ Ideal.span {1 - p}
    have hL_eq : m ⊔ L' = L := by
      refine le_antisymm (sup_le (fun x ⟨y, _, hy⟩ ↦ hy ▸ y.2) inf_le_left) ?_
      intro x hx
      have hxp : x * p ∈ m := hm_eq ▸ mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩
      have hx1p : x * (1 - p) ∈ L' := by
        refine ⟨?_, mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩⟩
        have hxpL : x * p ∈ L := by
          rcases hxp with ⟨y, _, hy⟩
          rw [← hy]; exact y.2
        have : x * (1 - p) = x - x * p := by noncomm_ring
        rw [this]
        exact L.sub_mem hx hxpL
      have : x = x * p + x * (1 - p) := by noncomm_ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mem_sup_left hxp) (Ideal.mem_sup_right hx1p)
    have hL_disj : m ⊓ L' = ⊥ := by
      apply le_antisymm _ bot_le
      intro x ⟨hxm, hxL'⟩
      have hxm' : x ∈ (Ideal.span {p} : Ideal A) := hm_eq ▸ hxm
      rw [mem_span_singleton_iff_of_idemp hp_id] at hxm'
      have hx1p : x * p = 0 := (mem_span_one_sub_iff_mul_eq_zero hp_id).mp hxL'.2
      rw [Ideal.mem_bot, ← hxm', hx1p]
    let mL : Submodule A L := m₀
    let L'L : Submodule A L := Submodule.comap L.subtype (L' : Submodule A A)
    have hm_sub : m ≤ L := fun x hx ↦ by rcases hx with ⟨y, _, rfl⟩; exact y.2
    have hL'_sub : L' ≤ L := inf_le_left
    have hcompl : IsCompl mL L'L := by
      rw [isCompl_iff]
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff]
        apply le_antisymm _ bot_le
        rintro ⟨x, hx⟩ ⟨hxm, hxL'⟩
        have hxL'' : x ∈ L' := hxL'
        have hx_inf : x ∈ m ⊓ L' := ⟨Submodule.mem_map_of_mem hxm, hxL''⟩
        rw [hL_disj, Ideal.mem_bot] at hx_inf
        exact Subtype.ext hx_inf
      · rw [codisjoint_iff]
        apply le_antisymm le_top
        rintro ⟨x, hx⟩ _
        have hx_sup : x ∈ m ⊔ L' := hL_eq ▸ hx
        rcases Submodule.mem_sup.mp hx_sup with ⟨u, hu, v, hv, huv⟩
        rcases hu with ⟨y, hy, rfl⟩
        exact Submodule.mem_sup.mpr ⟨y, hy, ⟨v, hL'_sub hv⟩, hv, Subtype.ext huv⟩
    have heq_len : Module.length A L = Module.length A mL + Module.length A L'L := by
      have hquot : (L ⧸ mL) ≃ₗ[A] L'L :=
        Submodule.quotientEquivOfIsCompl mL L'L hcompl
      rw [Module.length_eq_add_of_exact mL.subtype mL.mkQ
        mL.injective_subtype mL.mkQ_surjective (LinearMap.exact_subtype_mkQ mL),
        hquot.length_eq]
    have hmL_simp : IsSimpleModule A mL := isSimpleModule_iff_isAtom.mpr hm₀_atom
    have hmL_len : Module.length A mL = 1 := Module.length_eq_one A mL
    have hL'L_equiv : L'L ≃ₗ[A] L' := by
      refine (Submodule.equivMapOfInjective L.subtype L.injective_subtype L'L).trans
        (LinearEquiv.ofEq _ _ ?_)
      rw [Submodule.map_comap_subtype, inf_of_le_right hL'_sub]
    have hL'_len : Module.length A L' = (k : ℕ∞) := by
      rw [← hL'L_equiv.length_eq]
      rw [hL, hmL_len] at heq_len
      have h1 : (1 : ℕ∞) + Module.length A L'L = 1 + (k : ℕ∞) := by
        simpa [add_comm] using heq_len.symm
      exact WithTop.add_left_cancel (WithTop.coe_ne_top : ((1 : ℕ) : WithTop ℕ) ≠ ⊤) h1
    obtain ⟨j, m', hj, hm', hL'eq⟩ := idealOrder_le_coe_iff.mp (ih L' hL'_len).1
    let mAll : Fin (j + 1) → Ideal A := Fin.cons m m'
    have hmAll : ∀ i, IsSimpleModule A (mAll i) := Fin.cases hm_simp hm'
    have hLAll : L = ⨆ i, mAll i := by
      apply le_antisymm
      · rw [← hL_eq]
        refine sup_le (le_iSup mAll 0) ?_
        rw [hL'eq]
        exact iSup_le fun i ↦ le_iSup mAll i.succ
      · refine iSup_le (Fin.cases hm_sub fun i ↦ ?_)
        exact le_trans (le_iSup m' i) (hL'eq ▸ hL'_sub)
    exact ⟨idealOrder_le_coe_iff.mpr ⟨j + 1, mAll, Nat.succ_le_succ hj, hmAll, hLAll⟩,
      ⟨j + 1, mAll, hmAll, hLAll⟩⟩

/-- In a semiprime ring `A`, a left ideal `L` has finite order iff it has finite length as a left
`A`-module. -/
theorem isFiniteOrder_iff_isFiniteLength_ideal {L : Ideal A} :
    IsFiniteOrder L ↔ IsFiniteLength A L := by
  constructor
  · rintro ⟨k, m, hm, rfl⟩
    let Ψ : (∀ i : Fin k, m i) →ₗ[A] ↥(⨆ i, m i) :=
      { toFun := fun z ↦ ∑ i : Fin k, Submodule.inclusion (le_iSup m i) (z i)
        map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by simp [Finset.smul_sum] }
    have hsurj : Function.Surjective Ψ := by
      rintro ⟨x, hx⟩
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
      rcases hx with ⟨f, hf_mem, hf_sum⟩
      refine ⟨fun i ↦ ⟨f i, hf_mem i⟩, Subtype.ext ?_⟩
      simpa [Ψ, Finsupp.sum_fintype] using hf_sum
    have hlen : Module.length A ↥(⨆ i, m i) ≤ (k : ℕ∞) := by
      calc Module.length A ↥(⨆ i, m i)
          ≤ Module.length A (∀ i : Fin k, m i) := Module.length_le_of_surjective Ψ hsurj
        _ = ∑ i : Fin k, Module.length A (m i) :=
              Module.length_pi_of_fintype A (fun i : Fin k ↦ ↥(m i))
        _ = ∑ _ : Fin k, (1 : ℕ∞) :=
              Finset.sum_congr rfl fun i _ ↦ @Module.length_eq_one A _ _ _ _ (hm i)
        _ = k := by simp
    exact Module.length_ne_top_iff.mp (lt_of_le_of_lt hlen (WithTop.coe_lt_top k)).ne
  · intro hfin
    have hne : Module.length A L ≠ ⊤ := Module.length_ne_top_iff.mpr hfin
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    exact (idealOrder_le_coe_of_length_eq k L hk.symm).2

/-- In a semiprime ring `A`, the order of any left ideal `L` equals its module length. -/
theorem idealOrder_eq_length {L : Ideal A} : idealOrder L = Module.length A L := by
  by_cases hfin : IsFiniteOrder L
  · apply le_antisymm
    · have hfinL : IsFiniteLength A L := isFiniteOrder_iff_isFiniteLength_ideal.mp hfin
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfinL)
      rw [← hk]
      exact (idealOrder_le_coe_of_length_eq k L hk.symm).1
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (idealOrder_lt_top_iff.mpr hfin).ne
      obtain ⟨m, hm, hL⟩ := exists_simple_iSup_of_idealOrder_eq hk.symm
      rw [← hk, hL]
      let Ψ : (∀ i : Fin k, m i) →ₗ[A] ↥(⨆ i, m i) :=
        { toFun := fun z ↦ ∑ i : Fin k, Submodule.inclusion (le_iSup m i) (z i)
          map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun r z ↦ by simp [Finset.smul_sum] }
      have hsurj : Function.Surjective Ψ := by
        rintro ⟨x, hx⟩
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hx
        rcases hx with ⟨f, hf_mem, hf_sum⟩
        refine ⟨fun i ↦ ⟨f i, hf_mem i⟩, Subtype.ext ?_⟩
        simpa [Ψ, Finsupp.sum_fintype] using hf_sum
      calc Module.length A ↥(⨆ i, m i)
          ≤ Module.length A (∀ i : Fin k, m i) := Module.length_le_of_surjective Ψ hsurj
        _ = ∑ i : Fin k, Module.length A (m i) :=
              Module.length_pi_of_fintype A (fun i : Fin k ↦ ↥(m i))
        _ = ∑ _ : Fin k, (1 : ℕ∞) :=
              Finset.sum_congr rfl fun i _ ↦ @Module.length_eq_one A _ _ _ _ (hm i)
        _ = k := by simp
  · have h1 : idealOrder L = ⊤ := eq_top_iff.mpr (by
      by_contra hlt
      exact hfin (idealOrder_lt_top_iff.mp (lt_of_not_ge hlt)))
    have h2 : Module.length A L = ⊤ := by
      by_contra hne
      exact hfin (isFiniteOrder_iff_isFiniteLength_ideal.mpr (Module.length_ne_top_iff.mp hne))
    rw [h1, h2]

/-- In a semiprime ring `A`, the order of any right ideal `R` equals its module length. -/
theorem rightIdealOrder_eq_length {R : Submodule Aᵐᵒᵖ A} :
    rightIdealOrder R = Module.length Aᵐᵒᵖ R := by
  have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
  let eOp := opRightEquiv A
  let Rop : Ideal Aᵐᵒᵖ := R.map eOp.toLinearMap
  have hlen : Module.length Aᵐᵒᵖ R = Module.length Aᵐᵒᵖ Rop :=
    (eOp.submoduleMap R).length_eq
  have hord : rightIdealOrder R = idealOrder Rop := by
    apply le_antisymm
    · by_cases htop : idealOrder Rop = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hk]
        obtain ⟨mOp, hmOp, hRop⟩ := exists_simple_iSup_of_idealOrder_eq hk.symm
        let m : Fin k → Submodule Aᵐᵒᵖ A :=
          fun i ↦ Submodule.comap (eOp : A →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (mOp i : Submodule Aᵐᵒᵖ Aᵐᵒᵖ)
        have hmap_eq : ∀ i, Submodule.map (eOp : A →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (m i) =
            (mOp i : Submodule Aᵐᵒᵖ Aᵐᵒᵖ) := fun i ↦
          Submodule.map_comap_eq_of_surjective eOp.surjective _
        have hm : ∀ i, IsSimpleModule Aᵐᵒᵖ (m i) := fun i ↦
          (LinearEquiv.isSimpleModule_iff ((eOp.submoduleMap (m i)).trans
            (LinearEquiv.ofEq _ _ (hmap_eq i)))).mpr (hmOp i)
        have hReq : R = ⨆ i, m i := by
          apply Submodule.ext
          intro x
          have hx : x ∈ R ↔ eOp x ∈ Rop :=
            ⟨fun h ↦ Submodule.mem_map_of_mem h, fun h ↦ by
              rcases Submodule.mem_map.mp h with ⟨y, hy, hyx⟩
              rwa [← eOp.injective hyx]⟩
          rw [hx, hRop]
          have hsup_map : Submodule.map (eOp : A →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ) (⨆ i, m i) =
              ⨆ i, (mOp i : Submodule Aᵐᵒᵖ Aᵐᵒᵖ) := by
            rw [Submodule.map_iSup]
            exact iSup_congr hmap_eq
          rw [← hsup_map, Submodule.mem_map]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ eOp.injective hyx ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩
        exact rightIdealOrder_le_coe_iff.mpr ⟨k, m, le_rfl, hm, hReq⟩
    · by_cases htop : rightIdealOrder R = ⊤
      · rw [htop]; exact le_top
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
        rw [← hk]
        obtain ⟨m, hm, hR⟩ := exists_simple_iSup_of_rightIdealOrder_eq hk.symm
        let mOp : Fin k → Ideal Aᵐᵒᵖ := fun i ↦ (m i).map eOp.toLinearMap
        have hmOp : ∀ i, IsSimpleModule Aᵐᵒᵖ (mOp i) := fun i ↦
          (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap (m i))).mp (hm i)
        have hRop : Rop = ⨆ i, mOp i := by
          simp only [Rop, mOp, hR, Submodule.map_iSup]
        exact idealOrder_le_coe_iff.mpr ⟨k, mOp, le_rfl, hmOp, hRop⟩
  rw [hord, hlen]
  exact idealOrder_eq_length

/-- Right-ideal counterpart of `isFiniteOrder_iff_isFiniteLength_ideal`. -/
theorem isRightFiniteOrder_iff_isFiniteLength_rightIdeal {R : Submodule Aᵐᵒᵖ A} :
    IsRightFiniteOrder R ↔ IsFiniteLength Aᵐᵒᵖ R := by
  rw [← rightIdealOrder_lt_top_iff, rightIdealOrder_eq_length,
    lt_top_iff_ne_top, Module.length_ne_top_iff]

/-- For `a ∈ TauCeti.socle A A` in a semiprime ring `A`, `a A` and `A a` have the same order. -/
theorem rightIdealOrder_rightSpan_eq_idealOrder_span {a : A} (ha : a ∈ TauCeti.socle A A) :
    rightIdealOrder (Submodule.span Aᵐᵒᵖ {a}) = idealOrder (Ideal.span {a}) := by
  have hfgL : (Ideal.span {a} : Ideal A).FG := Submodule.fg_span_singleton a
  have hleL : (Ideal.span {a} : Ideal A) ≤ TauCeti.socle A A :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)
  have hfinL : IsFiniteOrder (Ideal.span {a} : Ideal A) :=
    isFiniteOrder_of_le_socle_of_fg hleL hfgL
  have hfgR : (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A).FG := Submodule.fg_span_singleton a
  have hfinR : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) :=
    isRightFiniteOrder_of_le_socle_of_fg (fun x hx ↦ by
      rcases mem_rightSpan_singleton_iff.mp hx with ⟨r, rfl⟩
      exact (isTwoSided_socle A).mul_mem_of_left r ha) hfgR
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (idealOrder_lt_top_iff.mpr hfinL).ne
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (rightIdealOrder_lt_top_iff.mpr hfinR).ne
  rw [rightIdealOrder_eq_length, idealOrder_eq_length]
  apply le_antisymm
  · obtain ⟨m, hm, hspan⟩ := exists_simple_iSup_of_idealOrder_eq hn.symm
    have hme : ∀ i : Fin n, ∃ e : A, IsIdempotentElem e ∧ m i = Ideal.span {e} := fun i ↦
      have ⟨e, he, _, h⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal (hm i)
      ⟨e, he, h⟩
    choose e he_id hm_eq using hme
    have he_simpR : ∀ i : Fin n,
        IsSimpleModule Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {e i} : Submodule Aᵐᵒᵖ A) := fun i ↦
      isSimpleModule_rightSpan_of_isSimpleModule_span (he_id i) (hm_eq i ▸ hm i)
    have ha_mem : a ∈ (⨆ i : Fin n, m i : Ideal A) := hspan ▸ Ideal.mem_span_singleton_self a
    rw [Submodule.mem_iSup_iff_exists_finsupp] at ha_mem
    rcases ha_mem with ⟨f, hf_mem, hf_sum⟩
    have hs : ∀ i : Fin n, ∃ s : A, f i = s * e i := fun i ↦ by
      have hfi : f i ∈ Ideal.span {e i} := hm_eq i ▸ hf_mem i
      rcases mem_ideal_span_singleton_iff.mp hfi with ⟨s, hs⟩
      exact ⟨s, hs.symm⟩
    choose s hs using hs
    let Φ : (∀ i : Fin n, (Submodule.span Aᵐᵒᵖ {e i} : Submodule Aᵐᵒᵖ A)) →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun z ↦ ∑ i : Fin n, s i * (z i : A)
        map_add' := fun u v ↦ by
          change ∑ i : Fin n, s i * ((u i : A) + (v i : A)) =
            (∑ i : Fin n, s i * (u i : A)) + ∑ i : Fin n, s i * (v i : A)
          simp only [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by
          change ∑ i : Fin n, s i * (r • (z i : A)) = r • ∑ i : Fin n, s i * (z i : A)
          simp only [MulOpposite.smul_eq_mul_unop, ← mul_assoc, Finset.sum_mul] }
    have ha_range : (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) ≤ LinearMap.range Φ := by
      rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨fun i ↦ ⟨e i, Submodule.subset_span rfl⟩, ?_⟩
      change ∑ i : Fin n, s i * e i = a
      simp only [← hs]
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hf_sum
    have hlenR : Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) ≤ (n : ℕ∞) :=
      calc Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A)
          ≤ Module.length Aᵐᵒᵖ (LinearMap.range Φ) :=
              Module.length_le_of_injective (Submodule.inclusion ha_range)
                (Submodule.inclusion_injective _)
        _ ≤ Module.length Aᵐᵒᵖ (∀ i : Fin n, (Submodule.span Aᵐᵒᵖ {e i} : Submodule Aᵐᵒᵖ A)) :=
              Module.length_le_of_surjective Φ.rangeRestrict Φ.surjective_rangeRestrict
        _ = ∑ i : Fin n, Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {e i} : Submodule Aᵐᵒᵖ A) :=
              Module.length_pi_of_fintype Aᵐᵒᵖ
                (fun i : Fin n ↦ ↥(Submodule.span Aᵐᵒᵖ {e i} : Submodule Aᵐᵒᵖ A))
        _ = ∑ _ : Fin n, (1 : ℕ∞) :=
              Finset.sum_congr rfl fun i _ ↦ @Module.length_eq_one Aᵐᵒᵖ _ _ _ _ (he_simpR i)
        _ = n := by simp
    exact hlenR.trans (hn.trans idealOrder_eq_length).le
  · obtain ⟨m, hm, hspan⟩ := exists_simple_iSup_of_rightIdealOrder_eq hk.symm
    have hme : ∀ i : Fin k,
        ∃ e : A, IsIdempotentElem e ∧ m i = (Submodule.span Aᵐᵒᵖ {e} : Submodule Aᵐᵒᵖ A) := by
      intro i
      have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
      let eOp := opRightEquiv A
      let mOp : Ideal Aᵐᵒᵖ := (m i).map eOp.toLinearMap
      have hmOp : IsSimpleModule Aᵐᵒᵖ mOp :=
        (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap (m i))).mp (hm i)
      obtain ⟨eop, heop, _, hmOpeq⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hmOp
      refine ⟨eop.unop, ?_, ?_⟩
      · simpa [IsIdempotentElem] using congrArg MulOpposite.unop heop.eq
      · apply Submodule.ext
        intro x
        have hx : x ∈ m i ↔ eOp x ∈ mOp :=
          ⟨fun h ↦ Submodule.mem_map_of_mem h, fun h ↦ by
            rcases Submodule.mem_map.mp h with ⟨y, hy, hyx⟩
            rwa [← eOp.injective hyx]⟩
        rw [hx, hmOpeq, mem_ideal_span_singleton_iff, mem_rightSpan_singleton_iff]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r.unop, ?_⟩
          have h1 := congrArg MulOpposite.unop hr
          simpa [eOp, MulOpposite.unop_mul] using h1
        · rintro ⟨r, hr⟩
          refine ⟨MulOpposite.op r, ?_⟩
          change MulOpposite.op r * eop = MulOpposite.op x
          rw [← hr, MulOpposite.op_mul, MulOpposite.op_unop]
    choose e he_id hm_eq using hme
    have he_simpL : ∀ i : Fin k, IsSimpleModule A (Ideal.span {e i} : Ideal A) := by
      intro i
      have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
      let σ : (Aᵐᵒᵖ)ᵐᵒᵖ ≃+* A :=
        { toFun := fun z ↦ z.unop.unop
          invFun := fun a ↦ MulOpposite.op (MulOpposite.op a)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl }
      let eop := MulOpposite.op (e i)
      have heop : IsIdempotentElem eop := by
        simpa [IsIdempotentElem, eop, ← MulOpposite.op_mul] using
          congrArg MulOpposite.op (he_id i).eq
      let eOp := opRightEquiv A
      have hmOp : IsSimpleModule Aᵐᵒᵖ ((m i).map eOp.toLinearMap) :=
        (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap (m i))).mp (hm i)
      have hmOpeq : (m i).map eOp.toLinearMap = Ideal.span {eop} := by
        ext z
        rw [hm_eq i, Submodule.mem_map]
        simp only [eOp, mem_rightSpan_singleton_iff, mem_ideal_span_singleton_iff, eop]
        constructor
        · rintro ⟨y, ⟨r, rfl⟩, rfl⟩
          exact ⟨MulOpposite.op r, by simp [MulOpposite.op_mul]⟩
        · rintro ⟨r, hr⟩
          refine ⟨e i * r.unop, ⟨r.unop, rfl⟩, ?_⟩
          change MulOpposite.op (e i * r.unop) = z
          rw [MulOpposite.op_mul, MulOpposite.op_unop]
          exact hr
      have hsimp_opop := isSimpleModule_rightSpan_of_isSimpleModule_span heop (hmOpeq ▸ hmOp)
      let l : (Submodule.span (Aᵐᵒᵖ)ᵐᵒᵖ {eop} : Submodule (Aᵐᵒᵖ)ᵐᵒᵖ Aᵐᵒᵖ) →ₛₗ[
          (σ : (Aᵐᵒᵖ)ᵐᵒᵖ →+* A)] (Ideal.span {e i} : Ideal A) :=
        { toFun := fun z ↦ ⟨(z : Aᵐᵒᵖ).unop, by
            rcases mem_rightSpan_singleton_iff.mp z.2 with ⟨r, hr⟩
            rw [mem_ideal_span_singleton_iff]
            exact ⟨r.unop, by simpa [eop] using congrArg MulOpposite.unop hr⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext rfl
          map_smul' := fun r z ↦ Subtype.ext (by
            change (r • (z : Aᵐᵒᵖ)).unop = σ r • (z : Aᵐᵒᵖ).unop
            rw [MulOpposite.smul_eq_mul_unop, MulOpposite.unop_mul, smul_eq_mul]; rfl) }
      have hl_bij : Function.Bijective l := by
        refine ⟨fun u v huv ↦ Subtype.ext (MulOpposite.unop_injective (congrArg Subtype.val huv)),
          fun ⟨y, hy⟩ ↦ ?_⟩
        rcases mem_ideal_span_singleton_iff.mp hy with ⟨r, rfl⟩
        refine ⟨⟨MulOpposite.op (r * e i), ?_⟩, Subtype.ext rfl⟩
        rw [mem_rightSpan_singleton_iff]
        exact ⟨MulOpposite.op r, by simp [eop, MulOpposite.op_mul]⟩
      exact (LinearMap.isSimpleModule_iff_of_bijective l hl_bij).mp hsimp_opop
    have ha_mem : a ∈ (⨆ i : Fin k, m i : Submodule Aᵐᵒᵖ A) := hspan ▸ Submodule.subset_span rfl
    rw [Submodule.mem_iSup_iff_exists_finsupp] at ha_mem
    rcases ha_mem with ⟨f, hf_mem, hf_sum⟩
    have ht : ∀ i : Fin k, ∃ t : A, f i = e i * t := fun i ↦ by
      have hfi : f i ∈ Submodule.span Aᵐᵒᵖ {e i} := hm_eq i ▸ hf_mem i
      rcases mem_rightSpan_singleton_iff.mp hfi with ⟨t, ht⟩
      exact ⟨t, ht.symm⟩
    choose t ht using ht
    let Φ : (∀ i : Fin k, (Ideal.span {e i} : Ideal A)) →ₗ[A] A :=
      { toFun := fun z ↦ ∑ i : Fin k, (z i : A) * t i
        map_add' := fun u v ↦ by
          change ∑ i : Fin k, ((u i : A) + (v i : A)) * t i =
            (∑ i : Fin k, (u i : A) * t i) + ∑ i : Fin k, (v i : A) * t i
          simp only [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r z ↦ by
          change ∑ i : Fin k, (r • (z i : A)) * t i = r • ∑ i : Fin k, (z i : A) * t i
          simp only [smul_eq_mul, mul_assoc, Finset.mul_sum] }
    have ha_range : (Ideal.span {a} : Ideal A) ≤ LinearMap.range Φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_range]
      refine ⟨fun i ↦ ⟨e i, Ideal.mem_span_singleton_self (e i)⟩, ?_⟩
      change ∑ i : Fin k, e i * t i = a
      simp only [← ht]
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hf_sum
    have hlenL : Module.length A (Ideal.span {a} : Ideal A) ≤ (k : ℕ∞) :=
      calc Module.length A (Ideal.span {a} : Ideal A)
          ≤ Module.length A (LinearMap.range Φ) :=
              Module.length_le_of_injective (Submodule.inclusion ha_range)
                (Submodule.inclusion_injective _)
        _ ≤ Module.length A (∀ i : Fin k, (Ideal.span {e i} : Ideal A)) :=
              Module.length_le_of_surjective Φ.rangeRestrict Φ.surjective_rangeRestrict
        _ = ∑ i : Fin k, Module.length A (Ideal.span {e i} : Ideal A) :=
              Module.length_pi_of_fintype A (fun i : Fin k ↦ ↥(Ideal.span {e i} : Ideal A))
        _ = ∑ _ : Fin k, (1 : ℕ∞) :=
              Finset.sum_congr rfl fun i _ ↦ @Module.length_eq_one A _ _ _ _ (he_simpL i)
        _ = k := by simp
    exact hlenL.trans (hk.trans rightIdealOrder_eq_length).le

/-- For `a ∈ TauCeti.socle A A` in a semiprime ring `A`, `a A` and `A a` have equal module
lengths. -/
theorem length_rightSpan_eq_length_span_of_mem_socle {a : A} (ha : a ∈ TauCeti.socle A A) :
    Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) =
      Module.length A (Ideal.span {a} : Ideal A) := by
  rw [← rightIdealOrder_eq_length, ← idealOrder_eq_length]
  exact rightIdealOrder_rightSpan_eq_idealOrder_span ha

end OrderLength

end

end Papers.arxiv_2404_09224
