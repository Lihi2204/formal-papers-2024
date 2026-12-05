module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Piotr Koszmider,
   "Products of C*-algebras that do not embed into the Calkin algebra", arXiv:2412.11191,
   https://arxiv.org/abs/2412.11191, DOI: https://doi.org/10.4064/fm250516-22-9. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.DeltaSystem
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Delta-Systems and Disjoint Sequences in `ω₂^ℕ`

This module formalizes the set-theoretic preliminaries on `Δ`-systems and transfinite extractions
in `ω₂` from Section 2.4 of Głodkowski and Koszmider (arXiv:2412.11191), proved under standard
Lean axioms:

1. **Indexed `Δ`-systems (`IsDeltaSystem`)**:
   an `A`-indexed family `(S i)_{i ∈ A}` has constant pairwise intersection `Δ` for distinct
   indices `i, j ∈ A`, bridging directly to `Set.IsSunflowerWithCore` and yielding pairwise
   disjointness of the petals `S i \ Δ`.
2. **The `Δ`-system lemma under `CH` (`exists_deltaSystem_alephTwo_of_ch`)**:
   assuming `Cardinal.continuum = Cardinal.aleph 1`, every `ω₂`-indexed family of countable sets
   contains an `ℵ₂`-sized subfamily forming a `Δ`-system with countable root `Δ`, proved via
   Fodor's pressing-down lemma on the stationary set `{ξ < ω₂ | cf(ξ) = ω₁}`, countable-subset
   counting under `CH`, and transfinite extraction.
3. **Disjoint cross-extraction under `CH` (`exists_disjoint_cross_of_ch`)**:
   assuming `CH`, if `(S_α)_{α < ω₂}` are pairwise disjoint countable subsets of `ω₂` and
   `(R_α)_{α < ω₂}` are countable subsets of `ω₂`, there exist `ξ ≠ η` with `Disjoint (S ξ) (R η)`
   and `Disjoint (S η) (R ξ)`.
4. **Transfinite extraction in `ω₂^ℕ` (`exists_disjoint_omegaTwo_seqs`)**:
   given `ℵ₂`-sized `Δ`-systems `(S_{n, α})_{α ∈ A_n}` with roots `Δ_n` satisfying
   `(⋃ k, Δ_k) ∩ S_{n, α} = Δ_n`, lexicographic transfinite recursion on `ω₂ ×ₗ ℕ` constructs
   `γ : ω₂ → ℕ → ω₂` with `γ ξ n ∈ A_n`, pairwise disjoint off-root parts `S_{n, γ ξ n} \ Δ_n`,
   and pairwise disjoint function graphs.
-/

public section

namespace Papers.arxiv_2412_11191

open Cardinal Function Order Ordinal Set

/-! ### 1. Indexed `Δ`-systems and sunflower equivalence -/

/-- An `A`-indexed family `(S i)_{i ∈ A}` of subsets of `α` is a `Δ`-system with root `Δ` if any
two distinct indices `i, j ∈ A` satisfy `S i ∩ S j = Δ`. -/
def IsDeltaSystem {ι : Type*} {α : Type*} (S : ι → Set α) (A : Set ι) (Δ : Set α) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → S i ∩ S j = Δ

/-- Definitional characterization of `IsDeltaSystem`. -/
theorem isDeltaSystem_def {ι : Type*} {α : Type*} {S : ι → Set α} {A : Set ι} {Δ : Set α} :
    IsDeltaSystem S A Δ ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → S i ∩ S j = Δ :=
  Iff.rfl

/-- Simp characterization of `IsDeltaSystem`. -/
@[simp, grind =]
theorem isDeltaSystem_iff {ι : Type*} {α : Type*} {S : ι → Set α} {A : Set ι} {Δ : Set α} :
    IsDeltaSystem S A Δ ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → S i ∩ S j = Δ :=
  Iff.rfl

/-- Passing to a subset preserves `IsDeltaSystem` with the same root. -/
theorem IsDeltaSystem.mono {ι : Type*} {α : Type*} {S : ι → Set α} {A B : Set ι} {Δ : Set α}
    (hS : IsDeltaSystem S A Δ) (hBA : B ⊆ A) : IsDeltaSystem S B Δ :=
  fun i hi j hj hij ↦ hS i (hBA hi) j (hBA hj) hij

/-- Compatibility abbreviation bridging `Set.IsSunflowerWithCore` dot-notation to
`PaperLib.Sunflower.IsSunflowerWithCore`. -/
abbrev _root_.Set.IsSunflowerWithCore {α : Type*} (s : Set (Set α)) (c : Set α) : Prop :=
  PaperLib.Sunflower.IsSunflowerWithCore c s

/-- The image family `S '' A` of a `Δ`-system with root `Δ` is a sunflower with core `Δ`. -/
theorem IsDeltaSystem.isSunflowerWithCore {ι : Type*} {α : Type*} {S : ι → Set α} {A : Set ι}
    {Δ : Set α} (hS : IsDeltaSystem S A Δ) : (S '' A).IsSunflowerWithCore Δ := by
  refine PaperLib.Sunflower.isSunflowerWithCore_iff.mpr ?_
  rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hne
  exact hS i hi j hj fun hij ↦ hne (congrArg S hij)

/-- When `S` is injective on `A`, `IsDeltaSystem S A Δ` is equivalent to `S '' A` being a
sunflower with core `Δ`. -/
theorem isDeltaSystem_iff_isSunflowerWithCore_of_injOn {ι : Type*} {α : Type*} {S : ι → Set α}
    {A : Set ι} {Δ : Set α} (hinj : Set.InjOn S A) :
    IsDeltaSystem S A Δ ↔ (S '' A).IsSunflowerWithCore Δ := by
  refine ⟨IsDeltaSystem.isSunflowerWithCore, fun hsun i hi j hj hij ↦ ?_⟩
  exact PaperLib.Sunflower.isSunflowerWithCore_iff.mp hsun (Set.mem_image_of_mem S hi)
    (Set.mem_image_of_mem S hj) (hinj.ne hi hj hij)

/-- The off-root parts `S i \ Δ` of a `Δ`-system are pairwise disjoint on `A`. -/
theorem IsDeltaSystem.pairwiseDisjoint_sdiff {ι : Type*} {α : Type*} {S : ι → Set α} {A : Set ι}
    {Δ : Set α} (hS : IsDeltaSystem S A Δ) : A.PairwiseDisjoint fun i ↦ S i \ Δ := by
  intro i hi j hj hij
  rw [Function.onFun, Set.disjoint_left]
  rintro x ⟨hxi, hxΔ⟩ ⟨hxj, -⟩
  have hxinter : x ∈ S i ∩ S j := ⟨hxi, hxj⟩
  rw [hS i hi j hj hij] at hxinter
  exact hxΔ hxinter

/-- In a nontrivial `Δ`-system, the root `Δ` is contained in every member `S i` (`i ∈ A`). -/
theorem IsDeltaSystem.root_subset_of_nontrivial {ι : Type*} {α : Type*} {S : ι → Set α}
    {A : Set ι} {Δ : Set α} (hS : IsDeltaSystem S A Δ) (hA : A.Nontrivial) :
    ∀ i ∈ A, Δ ⊆ S i := by
  intro i hi
  obtain ⟨j, hj, hji⟩ := hA.exists_ne i
  rw [← hS i hi j hj hji.symm]
  exact Set.inter_subset_left

/-! ### 2. Order and cardinal properties of `ω₂` -/

universe u

private abbrev OmegaTwo : Type u := (Ordinal.omega 2 : Ordinal.{u}).ToType

private theorem one_add_one_ord : (1 : Ordinal.{u}) + 1 = 2 :=
  one_add_one_eq_two

private theorem mk_omegaTwo : Cardinal.mk OmegaTwo.{u} = Cardinal.aleph 2 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private theorem cof_omegaTwo : Order.cof OmegaTwo.{u} = Cardinal.aleph 2 := by
  rw [Ordinal.cof_toType, ← one_add_one_ord.{u}, Cardinal.cof_omega_add_one]

private local instance instIsRegularCardinalOrderOmegaTwo :
    IsRegularCardinalOrder OmegaTwo.{u} where
  type_lt_le_ord_cof := by
    rw [Ordinal.type_toType, cof_omegaTwo, Cardinal.ord_aleph]

private theorem mk_Iio_omegaTwo_lt (x : OmegaTwo.{u}) :
    Cardinal.mk (Set.Iio x) < Cardinal.aleph 2 := by
  have hlt : Ordinal.typein (α := OmegaTwo.{u}) (· < ·) x < Ordinal.omega 2 :=
    Ordinal.typein_lt_self x
  have hcard := (Ordinal.isInitial_omega 2).card_lt_card.mpr hlt
  simp only [Ordinal.card_typein, Ordinal.card_omega] at hcard
  exact hcard

private theorem mk_Iio_omegaTwo_le (x : OmegaTwo.{u}) :
    Cardinal.mk (Set.Iio x) ≤ Cardinal.aleph 1 := by
  have hlt : Cardinal.mk (Set.Iio x) < Order.succ (Cardinal.aleph 1) := by
    rw [Cardinal.succ_aleph, one_add_one_ord.{u}]
    exact mk_Iio_omegaTwo_lt x
  exact Order.lt_succ_iff.mp hlt

private theorem mk_Iic_omegaTwo_le (x : OmegaTwo.{u}) :
    Cardinal.mk (Set.Iic x) ≤ Cardinal.aleph 1 := by
  have hsub : Set.Iic x = insert x (Set.Iio x) := by
    ext y
    simp [le_iff_eq_or_lt]
  rw [hsub]
  refine Cardinal.mk_insert_le.trans ?_
  calc
    Cardinal.mk (Set.Iio x) + 1 ≤ Cardinal.aleph 1 + 1 :=
      add_le_add (mk_Iio_omegaTwo_le x) le_rfl
    _ = Cardinal.aleph 1 := Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)

private theorem mk_eq_alephTwo_of_isStationary {E : Set OmegaTwo.{u}} (hE : IsStationary E) :
    Cardinal.mk E = Cardinal.aleph 2 := by
  have hcof : IsCofinal E := by
    intro a
    have hclub : IsClub (Set.Ici a) := by
      refine ⟨?_, fun b ↦ ⟨max a b, le_max_left a b, le_max_right a b⟩⟩
      intro s hs hs₀ _ x hx
      obtain ⟨y, hy⟩ := hs₀
      exact (hs hy).trans (hx.1 hy)
    obtain ⟨x, hxE, hxa⟩ := hE hclub
    exact ⟨x, hxE, hxa⟩
  refine le_antisymm ?_ ?_
  · calc
      Cardinal.mk E ≤ Cardinal.mk OmegaTwo.{u} := Cardinal.mk_set_le E
      _ = Cardinal.aleph 2 := mk_omegaTwo
  · rw [← cof_omegaTwo]
    exact Order.cof_le hcof

private def setSdiff (A B : Set OmegaTwo.{u}) : Set OmegaTwo.{u} := A \ B

private theorem mk_sdiff_le_alephOne_eq {A B : Set OmegaTwo.{u}}
    (hA : Cardinal.mk A = Cardinal.aleph 2) (hB : Cardinal.mk B ≤ Cardinal.aleph 1) :
    Cardinal.mk (setSdiff A B) = Cardinal.aleph 2 := by
  refine le_antisymm ?_ ?_
  · exact (Cardinal.mk_le_mk_of_subset Set.sdiff_subset).trans_eq hA
  · by_contra hlt
    push Not at hlt
    have hlt' : Cardinal.mk (setSdiff A B) ≤ Cardinal.aleph 1 := by
      rw [← Order.lt_succ_iff, Cardinal.succ_aleph, one_add_one_ord.{u}]
      exact hlt
    have hsub : A ⊆ setSdiff A B ∪ B := fun x hx ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩
    have hle : Cardinal.mk A ≤ Cardinal.mk (setSdiff A B) + Cardinal.mk B :=
      (Cardinal.mk_le_mk_of_subset hsub).trans (Cardinal.mk_union_le _ _)
    rw [hA] at hle
    have hsum : Cardinal.mk (setSdiff A B) + Cardinal.mk B ≤ Cardinal.aleph 1 := by
      calc
        Cardinal.mk (setSdiff A B) + Cardinal.mk B ≤ Cardinal.aleph 1 + Cardinal.aleph 1 :=
          add_le_add hlt' hB
        _ = Cardinal.aleph 1 :=
          Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1) le_rfl
    have h12 : Cardinal.aleph.{u} 1 < Cardinal.aleph 2 :=
      Cardinal.aleph_lt_aleph.mpr one_lt_two
    exact (hle.trans hsum).not_gt h12

private theorem isStationary_cof_eq_alephOne :
    IsStationary {x : OmegaTwo.{u} | Order.cof (Set.Iio x) = Cardinal.aleph 1} := by
  intro C hC
  let f : OmegaTwo.{u} → OmegaTwo.{u} := Subtype.val ∘ Order.enum C hC.isCofinal
  have hf : Order.IsNormal f := hC.isNormal_enum
  have hω₁_lt : (Ordinal.omega 1 : Ordinal.{u}) < Ordinal.omega 2 :=
    Ordinal.omega_lt_omega.mpr one_lt_two
  let ξ₁ : OmegaTwo.{u} := Ordinal.ToType.mk ⟨Ordinal.omega 1, hω₁_lt⟩
  have hξ₁_lim : Order.IsSuccLimit ξ₁ := by
    rw [Order.isSuccLimit_iff]
    refine ⟨?_, ?_⟩
    · rw [not_isMin_iff]
      refine ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 2⟩, Ordinal.ToType.mk.strictMono ?_⟩
      exact Subtype.mk_lt_mk.mpr (Ordinal.omega_pos 1)
    · intro y hcov
      have h1 : Ordinal.ToType.toOrd y < ⟨Ordinal.omega 1, hω₁_lt⟩ := by
        have := Ordinal.ToType.mk.symm.strictMono hcov.lt
        simpa [ξ₁] using this
      have hy_lt : (Ordinal.ToType.toOrd y).1 < Ordinal.omega 1 := Subtype.mk_lt_mk.mp h1
      have hsucc_lt : (Ordinal.ToType.toOrd y).1 + 1 < Ordinal.omega 1 :=
        (Cardinal.isSuccLimit_omega 1).add_one_lt hy_lt
      let z : OmegaTwo.{u} :=
        Ordinal.ToType.mk ⟨(Ordinal.ToType.toOrd y).1 + 1, hsucc_lt.trans hω₁_lt⟩
      have hyz : y < z := by
        have hlt1 : Ordinal.ToType.toOrd y <
            ⟨(Ordinal.ToType.toOrd y).1 + 1, hsucc_lt.trans hω₁_lt⟩ :=
          Subtype.mk_lt_mk.mpr (Order.lt_succ _)
        simpa [z] using Ordinal.ToType.mk.strictMono hlt1
      have hzξ : z < ξ₁ :=
        Ordinal.ToType.mk.strictMono (Subtype.mk_lt_mk.mpr hsucc_lt)
      exact hcov.2 hyz hzξ
  have hcof_ξ₁ : Order.cof (Set.Iio ξ₁) = Cardinal.aleph 1 := by
    let e : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o Set.Iio ξ₁ :=
      { toFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨y.1, y.2.trans hω₁_lt⟩,
          Ordinal.ToType.mk.strictMono (Subtype.mk_lt_mk.mpr y.2)⟩
        invFun := fun z ↦ ⟨(Ordinal.ToType.toOrd z.1).1, by
          have hz : Ordinal.ToType.toOrd z.1 < ⟨Ordinal.omega 1, hω₁_lt⟩ := by
            simpa [ξ₁] using Ordinal.ToType.mk.symm.strictMono z.2
          exact hz⟩
        left_inv := fun y ↦ by ext; simp
        right_inv := fun z ↦ by
          apply Subtype.ext
          exact Ordinal.ToType.mk.apply_symm_apply z.1
        map_rel_iff' := fun {a b} ↦ by
          change Ordinal.ToType.mk ⟨a.1, a.2.trans hω₁_lt⟩ ≤
            Ordinal.ToType.mk ⟨b.1, b.2.trans hω₁_lt⟩ ↔ a ≤ b
          rw [Ordinal.ToType.mk.le_iff_le]
          rfl }
    have hlift := OrderIso.lift_cof_congr e
    rw [Ordinal.cof_Iio, Ordinal.lift_omega, Ordinal.lift_one, Cardinal.cof_omega_one] at hlift
    rw [Cardinal.lift_aleph, Ordinal.lift_one] at hlift
    have hlift' : Cardinal.lift.{u + 1, u} (Cardinal.aleph.{u} 1) =
        Cardinal.lift.{u + 1, u} (Order.cof (Set.Iio ξ₁)) := by
      simpa [Cardinal.lift_aleph, Ordinal.lift_one] using hlift
    exact (Cardinal.lift_inj.mp hlift').symm
  refine ⟨f ξ₁, ?_, (Order.enum C hC.isCofinal ξ₁).2⟩
  let g : Set.Iio ξ₁ → Set.Iio (f ξ₁) := fun y ↦ ⟨f y.1, hf.strictMono y.2⟩
  have hg_mono : StrictMono g := fun _ _ hab ↦ hf.strictMono hab
  have hg_cof : IsCofinal (Set.range g) := by
    rintro ⟨z, hz⟩
    obtain ⟨y, hyξ, hzy⟩ := (hf.lt_iff_exists_lt hξ₁_lim).mp hz
    exact ⟨g ⟨y, hyξ⟩, ⟨⟨y, hyξ⟩, rfl⟩, Subtype.mk_le_mk.mpr (le_of_lt hzy)⟩
  change Order.cof (Set.Iio (f ξ₁)) = Cardinal.aleph 1
  rw [← Order.cof_congr_of_strictMono hg_mono hg_cof, hcof_ξ₁]

/-! ### 3. The `Δ`-system lemma under CH -/

private theorem mk_countable_subsets_le_alephOne
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1) {X : Type u}
    (hX : Cardinal.mk X ≤ Cardinal.aleph 1) :
    Cardinal.mk {s : Set X | s.Countable} ≤ Cardinal.aleph 1 := by
  by_cases hne : Nonempty X
  · let 𝒮 : Set (Set X) := insert (∅ : Set X) (Set.range (Set.range : (ℕ → X) → Set X))
    have hcov : {s : Set X | s.Countable} ⊆ 𝒮 := by
      intro s hs
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact Set.mem_insert _ _
      · obtain ⟨u, rfl⟩ := hs.exists_eq_range hsne
        exact Set.mem_insert_of_mem _ ⟨u, rfl⟩
    have hle1 : Cardinal.mk {s : Set X | s.Countable} ≤ Cardinal.mk 𝒮 :=
      Cardinal.mk_le_mk_of_subset hcov
    have hle2 : Cardinal.mk 𝒮 ≤ Cardinal.mk (ℕ → X) + 1 :=
      Cardinal.mk_insert_le.trans (add_le_add Cardinal.mk_range_le le_rfl)
    have hCHu : (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} = Cardinal.aleph.{u} 1 := by
      have h := congrArg Cardinal.lift.{u, 0} hCH
      simpa [← Cardinal.two_power_aleph0, Cardinal.lift_power, Cardinal.lift_two,
        Cardinal.lift_aleph0, Cardinal.lift_aleph, Ordinal.lift_one] using h
    have hpow : Cardinal.mk (ℕ → X) ≤ Cardinal.aleph 1 := by
      simp only [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat,
        Cardinal.lift_uzero, Cardinal.lift_aleph0]
      calc
        Cardinal.mk X ^ Cardinal.aleph0.{u} ≤ Cardinal.aleph.{u} 1 ^ Cardinal.aleph0.{u} :=
          Cardinal.power_le_power_right hX
        _ = ((2 : Cardinal.{u}) ^ Cardinal.aleph0.{u}) ^ Cardinal.aleph0.{u} := by rw [hCHu]
        _ = (2 : Cardinal.{u}) ^ (Cardinal.aleph0.{u} * Cardinal.aleph0.{u}) := by
          rw [← Cardinal.power_mul]
        _ = (2 : Cardinal.{u}) ^ Cardinal.aleph0.{u} := by rw [Cardinal.aleph0_mul_aleph0]
        _ = Cardinal.aleph.{u} 1 := hCHu
    exact hle1.trans (hle2.trans (by
      calc
        Cardinal.mk (ℕ → X) + 1 ≤ Cardinal.aleph 1 + 1 := add_le_add hpow le_rfl
        _ = Cardinal.aleph 1 := Cardinal.add_one_of_aleph0_le (Cardinal.aleph0_le_aleph 1)))
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    have hsub : Subsingleton (Set X) := inferInstance
    have hle : Cardinal.mk {s : Set X | s.Countable} ≤ 1 :=
      Cardinal.mk_le_one_iff_set_subsingleton.mpr Set.subsingleton_of_subsingleton
    exact hle.trans (Cardinal.one_lt_aleph0.le.trans (Cardinal.aleph0_le_aleph 1))

private theorem exists_deltaSystem_alephTwo_of_ch_omegaTwo
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1)
    {T : OmegaTwo.{u} → Set OmegaTwo.{u}} (hT : ∀ ξ, (T ξ).Countable) :
    ∃ (A : Set OmegaTwo.{u}) (Δ : Set OmegaTwo.{u}),
      Cardinal.mk A = Cardinal.aleph 2 ∧ Δ.Countable ∧ IsDeltaSystem T A Δ := by
  let E : Set OmegaTwo.{u} := {x : OmegaTwo.{u} | Order.cof (Set.Iio x) = Cardinal.aleph 1}
  have hE_stat : IsStationary E := isStationary_cof_eq_alephOne
  have hpress : ∀ x ∈ E, ∃ b < x, ∀ y ∈ T x, y < x → y ≤ b := by
    intro x hx
    by_contra hnot
    push Not at hnot
    have hcof : IsCofinal {y : Set.Iio x | (y : OmegaTwo.{u}) ∈ T x} := by
      intro ⟨b, hbx⟩
      obtain ⟨y, hyT, hyx, hby⟩ := hnot b hbx
      exact ⟨⟨y, hyx⟩, hyT, le_of_lt hby⟩
    have hle : Order.cof (Set.Iio x) ≤ Cardinal.mk {y : Set.Iio x | (y : OmegaTwo.{u}) ∈ T x} :=
      Order.cof_le hcof
    have hcnt : Cardinal.mk {y : Set.Iio x | (y : OmegaTwo.{u}) ∈ T x} ≤ Cardinal.aleph0 :=
      ((hT x).preimage Subtype.val_injective).le_aleph0
    rw [hx] at hle
    exact (hle.trans hcnt).not_gt Cardinal.aleph0_lt_aleph_one
  let f : OmegaTwo.{u} → OmegaTwo.{u} := fun x ↦
    if hx : x ∈ E then (hpress x hx).choose else x
  have hf_lt : ∀ x ∈ E, f x < x := fun x hx ↦ by
    simp only [f, hx, ↓reduceDIte]
    exact (hpress x hx).choose_spec.1
  have hf_bound : ∀ x ∈ E, ∀ y ∈ T x, y < x → y ≤ f x := fun x hx y hyT hyx ↦ by
    simp only [f, hx, ↓reduceDIte]
    exact (hpress x hx).choose_spec.2 y hyT hyx
  obtain ⟨β₀, hE₁_stat⟩ := exists_isStationary_preimage_singleton
    (by rw [cof_omegaTwo]; exact (Cardinal.aleph0_lt_aleph.mpr zero_lt_two).ne') hE_stat hf_lt
  let E₁ : Set OmegaTwo.{u} := E ∩ f ⁻¹' {β₀}
  have hE₁_mk : Cardinal.mk E₁ = Cardinal.aleph 2 := mk_eq_alephTwo_of_isStationary hE₁_stat
  let C_cnt := {s : Set (Set.Iic β₀) | s.Countable}
  have hC_mk : Cardinal.mk C_cnt ≤ Cardinal.aleph 1 :=
    mk_countable_subsets_le_alephOne hCH (mk_Iic_omegaTwo_le β₀)
  let g : E₁ → C_cnt := fun x ↦
    ⟨Subtype.val ⁻¹' (T x.1 ∩ Set.Iio x.1),
      ((hT x.1).mono Set.inter_subset_left).preimage Subtype.val_injective⟩
  have hcof_aleph2 : Cardinal.aleph.{u} 2 ≤ (Cardinal.aleph.{u} 2).ord.cof := by
    rw [Cardinal.ord_aleph, ← one_add_one_ord.{u}, Cardinal.cof_omega_add_one]
  have hC_lt : Cardinal.mk C_cnt < (Cardinal.aleph.{u} 2).ord.cof :=
    (hC_mk.trans_lt (Cardinal.aleph_lt_aleph.mpr one_lt_two)).trans_le hcof_aleph2
  obtain ⟨Δ_sub, hfiber⟩ := Cardinal.infinite_pigeonhole_card g (Cardinal.aleph 2)
    hE₁_mk.ge (Cardinal.aleph0_le_aleph 2) hC_lt
  let E₂ : Set OmegaTwo.{u} := {x ∈ E₁ | Subtype.val ⁻¹' (T x ∩ Set.Iio x) = Δ_sub.1}
  have hE₂_mk : Cardinal.mk E₂ = Cardinal.aleph 2 := by
    refine le_antisymm ((Cardinal.mk_le_mk_of_subset (Set.sep_subset _ _)).trans_eq hE₁_mk) ?_
    have hmap : Cardinal.mk (g ⁻¹' {Δ_sub}) ≤ Cardinal.mk E₂ := by
      refine Cardinal.mk_le_of_injective (f := fun x : g ⁻¹' {Δ_sub} ↦
        (⟨x.1.1, ⟨x.1.2, by
          have hx : g x.1 = Δ_sub := x.2
          have hval : (g x.1).1 = Δ_sub.1 := congrArg Subtype.val hx
          simpa [g] using hval⟩⟩ : E₂)) ?_
      intro a b hab
      exact Subtype.ext (Subtype.ext (congrArg (fun z : E₂ ↦ (z.1 : OmegaTwo.{u})) hab))
    exact hfiber.trans hmap
  let Δ : Set OmegaTwo.{u} := Subtype.val '' Δ_sub.1
  have hΔ_cnt : Δ.Countable := Δ_sub.2.image Subtype.val
  have hE₂_inter : ∀ x ∈ E₂, T x ∩ Set.Iio x = Δ := by
    intro x hx
    have hx' : x ∈ E₁ ∧ Subtype.val ⁻¹' (T x ∩ Set.Iio x) = Δ_sub.1 := hx
    have hsub : T x ∩ Set.Iio x ⊆ Set.Iic β₀ := by
      rintro y ⟨hyT, hyx⟩
      exact (hf_bound x hx'.1.1 y hyT hyx).trans_eq hx'.1.2
    ext y
    simp only [Δ, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro hy
      refine ⟨hsub hy, ?_⟩
      rw [← hx'.2]
      exact hy
    · rintro ⟨_, hyΔ⟩
      rw [← hx'.2] at hyΔ
      exact hyΔ
  have hstep : ∀ (i : OmegaTwo.{u}) (prev : ∀ j < i, OmegaTwo.{u}),
      ∃ x ∈ E₂, ∀ j (hj : j < i), prev j hj < x ∧ ∀ z ∈ T (prev j hj), z < x := by
    intro i prev
    let B : Set OmegaTwo.{u} :=
      (⋃ j : Set.Iio i, T (prev j.1 j.2)) ∪ Set.range fun j : Set.Iio i ↦ prev j.1 j.2
    have hB_mk : Cardinal.mk B ≤ Cardinal.aleph 1 := by
      have hu : Cardinal.mk (⋃ j : Set.Iio i, T (prev j.1 j.2)) ≤ Cardinal.aleph 1 := by
        refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
        have hsum : Cardinal.sum (fun j : Set.Iio i ↦ Cardinal.mk (T (prev j.1 j.2))) ≤
            Cardinal.mk (Set.Iio i) * Cardinal.aleph0 :=
          (Cardinal.sum_le_mk_mul_iSup _).trans
            (mul_le_mul_right (ciSup_le' fun j ↦ (hT _).le_aleph0) _)
        exact hsum.trans (by
          calc
            Cardinal.mk (Set.Iio i) * Cardinal.aleph0 ≤ Cardinal.aleph 1 * Cardinal.aleph0 :=
              mul_le_mul_left (mk_Iio_omegaTwo_le i) _
            _ = Cardinal.aleph 1 := Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
              (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero)
      have hr : Cardinal.mk (Set.range fun j : Set.Iio i ↦ prev j.1 j.2) ≤ Cardinal.aleph 1 :=
        Cardinal.mk_range_le.trans (mk_Iio_omegaTwo_le i)
      exact (Cardinal.mk_union_le _ _).trans (by
        calc
          Cardinal.mk (⋃ j : Set.Iio i, T (prev j.1 j.2)) +
              Cardinal.mk (Set.range fun j : Set.Iio i ↦ prev j.1 j.2) ≤
              Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add hu hr
          _ = Cardinal.aleph 1 := Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1) le_rfl)
    have hB_not_cof : ¬ IsCofinal B := by
      intro hcof
      have hle := Order.cof_le hcof
      rw [cof_omegaTwo] at hle
      exact (hB_mk.trans_lt (Cardinal.aleph_lt_aleph.mpr one_lt_two)).not_ge hle
    obtain ⟨b, hb⟩ := not_isCofinal_iff.mp hB_not_cof
    have hE₂_diff : Cardinal.mk (setSdiff E₂ (Set.Iic b)) = Cardinal.aleph 2 :=
      mk_sdiff_le_alephOne_eq hE₂_mk (mk_Iic_omegaTwo_le b)
    have hne : (setSdiff E₂ (Set.Iic b)).Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hE₂_diff]
      exact (Cardinal.aleph_pos 2).ne'
    obtain ⟨x, hxE₂, hxb⟩ := hne
    have hbx : b < x := lt_of_not_ge hxb
    refine ⟨x, hxE₂, fun j hj ↦ ⟨?_, fun z hzT ↦ ?_⟩⟩
    · exact (hb (prev j hj) (Or.inr ⟨⟨j, hj⟩, rfl⟩)).trans hbx
    · exact (hb z (Or.inl (Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hzT⟩))).trans hbx
  let h : OmegaTwo.{u} → OmegaTwo.{u} := WellFoundedLT.fix fun i prev ↦ (hstep i prev).choose
  have hh_mem : ∀ i, h i ∈ E₂ := fun i ↦ by
    change WellFoundedLT.fix (fun i prev ↦ (hstep i prev).choose) i ∈ E₂
    rw [WellFoundedLT.fix_eq]
    exact (hstep i _).choose_spec.1
  have hh_lt : ∀ {j i}, j < i → h j < h i := fun {j i} hji ↦ by
    change h j < WellFoundedLT.fix (fun i prev ↦ (hstep i prev).choose) i
    rw [WellFoundedLT.fix_eq]
    exact ((hstep i _).choose_spec.2 j hji).1
  have hh_sub : ∀ {j i}, j < i → T (h j) ⊆ Set.Iio (h i) := fun {j i} hji z hzT ↦ by
    change z < WellFoundedLT.fix (fun i prev ↦ (hstep i prev).choose) i
    rw [WellFoundedLT.fix_eq]
    exact ((hstep i _).choose_spec.2 j hji).2 z hzT
  have hh_mono : StrictMono h := fun _ _ hji ↦ hh_lt hji
  refine ⟨Set.range h, Δ, ?_, hΔ_cnt, ?_⟩
  · rw [Cardinal.mk_range_eq h hh_mono.injective, mk_omegaTwo]
  · rintro _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ hne
    have hji : j ≠ i := fun hEq ↦ hne (congrArg h hEq)
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have hsub : T (h j) ⊆ Set.Iio (h i) := hh_sub hlt
      calc
        T (h j) ∩ T (h i) = T (h j) ∩ (T (h i) ∩ Set.Iio (h i)) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_Iio]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨a, b, hsub a⟩, fun ⟨a, b, _⟩ ↦ ⟨a, b⟩⟩
        _ = T (h j) ∩ Δ := by rw [hE₂_inter (h i) (hh_mem i)]
        _ = Δ := Set.inter_eq_right.mpr
          (by rw [← hE₂_inter (h j) (hh_mem j)]; exact Set.inter_subset_left)
    · exact False.elim (hji rfl)
    · have hsub : T (h i) ⊆ Set.Iio (h j) := hh_sub hgt
      calc
        T (h j) ∩ T (h i) = (T (h j) ∩ Set.Iio (h j)) ∩ T (h i) := by
          ext z
          simp only [Set.mem_inter_iff, Set.mem_Iio]
          exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨a, hsub b⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩⟩
        _ = Δ ∩ T (h i) := by rw [hE₂_inter (h j) (hh_mem j)]
        _ = Δ := Set.inter_eq_left.mpr
          (by rw [← hE₂_inter (h i) (hh_mem i)]; exact Set.inter_subset_left)

/-- **Lemma (`\label{Delta_lemma_CH}`, Jech Theorem 9.19)**: assuming `CH`, every `ω₂`-indexed
family `(S ξ)_{ξ < ω₂}` of countable sets admits an `ℵ₂`-sized index set `A` and a countable
root `Δ` such that `(S ξ)_{ξ ∈ A}` is a `Δ`-system with root `Δ`. -/
theorem exists_deltaSystem_alephTwo_of_ch {α : Type*}
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1)
    {S : (Ordinal.omega 2 : Ordinal.{u}).ToType → Set α}
    (hS : ∀ ξ, (S ξ).Countable) :
    ∃ (A : Set (Ordinal.omega 2 : Ordinal.{u}).ToType) (Δ : Set α),
      Cardinal.mk A = Cardinal.aleph 2 ∧ Δ.Countable ∧ IsDeltaSystem S A Δ := by
  classical
  let U : Set α := ⋃ ξ : OmegaTwo.{u}, S ξ
  let ψ : ∀ ξ : OmegaTwo.{u}, {x : α // x ∈ S ξ} → ℕ := fun ξ ↦
    (@exists_injective_nat _ (hS ξ).to_subtype).choose
  have hψ_inj : ∀ ξ : OmegaTwo.{u}, Function.Injective (ψ ξ) := fun ξ ↦
    (@exists_injective_nat _ (hS ξ).to_subtype).choose_spec
  let fU : U → OmegaTwo.{u} × ℕ := fun y ↦
    let ξ := (Set.mem_iUnion.mp y.2).choose
    (ξ, ψ ξ ⟨y.1, (Set.mem_iUnion.mp y.2).choose_spec⟩)
  have hψ_val :
      ∀ {ξ₁ ξ₂ : OmegaTwo.{u}} {x₁ : {x : α // x ∈ S ξ₁}} {x₂ : {x : α // x ∈ S ξ₂}},
        ξ₁ = ξ₂ → ψ ξ₁ x₁ = ψ ξ₂ x₂ → (x₁ : α) = (x₂ : α) := by
    rintro ξ₁ _ x₁ x₂ rfl h
    exact congrArg Subtype.val (hψ_inj ξ₁ h)
  have hfU_inj : Function.Injective fU := by
    intro y₁ y₂ hEq
    obtain ⟨hξ, hψ⟩ := Prod.mk.inj hEq
    exact Subtype.ext (hψ_val hξ hψ)
  have hprod_le :
      Cardinal.lift.{u, u} (Cardinal.mk (OmegaTwo.{u} × ℕ)) ≤
        Cardinal.lift.{u, u} (Cardinal.mk OmegaTwo.{u}) := by
    rw [Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_prod, Cardinal.mk_nat,
      Cardinal.lift_uzero, Cardinal.lift_aleph0, mk_omegaTwo,
      Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 2)
        (Cardinal.aleph0_le_aleph 2) Cardinal.aleph0_ne_zero]
  obtain ⟨g⟩ := Cardinal.lift_mk_le'.mp hprod_le
  let φ : U → OmegaTwo.{u} := g ∘ fU
  have hφ_inj : Function.Injective φ := g.injective.comp hfU_inj
  let T : OmegaTwo.{u} → Set OmegaTwo.{u} := fun ξ ↦ φ '' (Subtype.val ⁻¹' S ξ)
  have hT_cnt : ∀ ξ, (T ξ).Countable := fun ξ ↦
    ((hS ξ).preimage Subtype.val_injective).image φ
  obtain ⟨A, Δ₀, hA_mk, hΔ₀_cnt, hT_delta⟩ := exists_deltaSystem_alephTwo_of_ch_omegaTwo hCH hT_cnt
  let Δ : Set α := Subtype.val '' (φ ⁻¹' Δ₀)
  have hΔ_cnt : Δ.Countable := (hΔ₀_cnt.preimage hφ_inj).image Subtype.val
  refine ⟨A, Δ, hA_mk, hΔ_cnt, fun ξ hξ η hη hξη ↦ ?_⟩
  ext x
  simp only [Δ, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, Subtype.exists,
    exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hxξ, hxη⟩
    have hxU : x ∈ U := Set.mem_iUnion.mpr ⟨ξ, hxξ⟩
    refine ⟨hxU, ?_⟩
    have hmem : φ ⟨x, hxU⟩ ∈ T ξ ∩ T η :=
      ⟨⟨⟨x, hxU⟩, hxξ, rfl⟩, ⟨⟨x, hxU⟩, hxη, rfl⟩⟩
    rwa [hT_delta ξ hξ η hη hξη] at hmem
  · rintro ⟨hxU, hxΔ₀⟩
    rw [← hT_delta ξ hξ η hη hξη] at hxΔ₀
    rcases hxΔ₀ with ⟨⟨y₁, hy₁ξ, hy₁eq⟩, ⟨y₂, hy₂η, hy₂eq⟩⟩
    have heq₁ : y₁ = ⟨x, hxU⟩ := hφ_inj hy₁eq
    have heq₂ : y₂ = ⟨x, hxU⟩ := hφ_inj hy₂eq
    subst heq₁ heq₂
    exact ⟨hy₁ξ, hy₂η⟩

/-! ### 4. Disjoint cross-extraction under CH -/

private theorem mk_setOf_not_disjoint_le_aleph0 {α : Type*}
    {S : OmegaTwo.{u} → Set α} (hDisj : Pairwise (Disjoint on S))
    (A : Set OmegaTwo.{u}) {K : Set α} (hK : K.Countable) :
    Cardinal.mk {ξ ∈ A | ¬ Disjoint (S ξ) K} ≤ Cardinal.aleph0 := by
  have hcov : {ξ ∈ A | ¬ Disjoint (S ξ) K} ⊆ ⋃ x ∈ K, {ξ ∈ A | x ∈ S ξ} := by
    rintro ξ ⟨hξA, hnd⟩
    rw [Set.not_disjoint_iff] at hnd
    obtain ⟨x, hxS, hxK⟩ := hnd
    exact Set.mem_biUnion hxK ⟨hξA, hxS⟩
  have hsub_cnt : ∀ x ∈ K, ({ξ ∈ A | x ∈ S ξ} : Set OmegaTwo.{u}).Countable := by
    intro x _
    refine Set.Subsingleton.countable fun ξ hξ η hη ↦ ?_
    by_contra hne
    exact Set.disjoint_left.mp (hDisj hne) hξ.2 hη.2
  exact ((hK.biUnion hsub_cnt).mono hcov).le_aleph0

/-- **Lemma**: assuming `CH`, if `(S_α)_{α < ω₂}` are pairwise disjoint countable
subsets of `ω₂` and `(R_α)_{α < ω₂}` are countable subsets of `ω₂`, then there exist `ξ ≠ η`
such that `Disjoint (S ξ) (R η)` and `Disjoint (S η) (R ξ)`. -/
theorem exists_disjoint_cross_of_ch
    (hCH : (Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1)
    {S R : (Ordinal.omega 2 : Ordinal.{u}).ToType →
      Set (Ordinal.omega 2 : Ordinal.{u}).ToType}
    (hS : ∀ ξ, (S ξ).Countable) (hR : ∀ ξ, (R ξ).Countable)
    (hDisj : Pairwise (Disjoint on S)) :
    ∃ ξ η, ξ ≠ η ∧ Disjoint (S ξ) (R η) ∧ Disjoint (S η) (R ξ) := by
  classical
  obtain ⟨A, Δ, hA_mk, hΔ_cnt, hR_delta⟩ := exists_deltaSystem_alephTwo_of_ch hCH hR
  let B : Set OmegaTwo.{u} := {ξ ∈ A | Disjoint (S ξ) Δ}
  have hB_eq : B = setSdiff A {ξ ∈ A | ¬ Disjoint (S ξ) Δ} := by
    ext ξ; simp [B, setSdiff]
  have hB_mk : Cardinal.mk B = Cardinal.aleph 2 := by
    rw [hB_eq]
    exact mk_sdiff_le_alephOne_eq hA_mk
      ((mk_setOf_not_disjoint_le_aleph0 hDisj A hΔ_cnt).trans (Cardinal.aleph0_le_aleph 1))
  have hB_ne : B.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hB_mk]
    exact (Cardinal.aleph_pos 2).ne'
  obtain ⟨ξ, hξB⟩ := hB_ne
  let C : Set OmegaTwo.{u} := {η ∈ B | Disjoint (S η) (R ξ)}
  have hC_eq : C = setSdiff B {η ∈ B | ¬ Disjoint (S η) (R ξ)} := by
    ext η; simp [C, setSdiff]
  have hC_mk : Cardinal.mk C = Cardinal.aleph 2 := by
    rw [hC_eq]
    exact mk_sdiff_le_alephOne_eq hB_mk
      ((mk_setOf_not_disjoint_le_aleph0 hDisj B (hR ξ)).trans (Cardinal.aleph0_le_aleph 1))
  have hR_petal_disj :
      Pairwise (Disjoint on fun η : OmegaTwo.{u} ↦ if η ∈ C then R η \ Δ else ∅) := by
    intro a b hab
    by_cases haC : a ∈ C <;> by_cases hbC : b ∈ C <;>
      simp only [Function.onFun, haC, hbC, ↓reduceIte]
    · exact (hR_delta.mono ((Set.sep_subset _ _).trans (Set.sep_subset _ _))).pairwiseDisjoint_sdiff
        haC hbC hab
    · simp
    · simp
    · simp
  let D : Set OmegaTwo.{u} := setSdiff {η ∈ C | Disjoint (R η \ Δ) (S ξ)} {ξ}
  have hD_eq : D = setSdiff C ({η ∈ C | ¬ Disjoint (R η \ Δ) (S ξ)} ∪ {ξ}) := by
    ext η
    simp only [D, setSdiff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_union]
    tauto
  have hD_mk : Cardinal.mk D = Cardinal.aleph 2 := by
    rw [hD_eq]
    refine mk_sdiff_le_alephOne_eq hC_mk ?_
    have hbad : {η ∈ C | ¬ Disjoint (R η \ Δ) (S ξ)} ⊆
        {η ∈ C | ¬ Disjoint (if η ∈ C then R η \ Δ else ∅) (S ξ)} := by
      intro η hη
      have hη' : η ∈ C ∧ ¬ Disjoint (R η \ Δ) (S ξ) := hη
      exact ⟨hη'.1, by simpa [hη'.1] using hη'.2⟩
    have hle1 : Cardinal.mk {η ∈ C | ¬ Disjoint (R η \ Δ) (S ξ)} ≤ Cardinal.aleph0 :=
      (Cardinal.mk_le_mk_of_subset hbad).trans
        (mk_setOf_not_disjoint_le_aleph0 hR_petal_disj C (hS ξ))
    have hle2 : Cardinal.mk ({η ∈ C | ¬ Disjoint (R η \ Δ) (S ξ)} ∪ {ξ} : Set OmegaTwo.{u}) ≤
        Cardinal.aleph 1 := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      rw [Cardinal.mk_singleton]
      exact (add_le_add hle1 le_rfl).trans
        ((Cardinal.add_one_of_aleph0_le le_rfl).le.trans (Cardinal.aleph0_le_aleph 1))
    exact hle2
  have hD_ne : D.Nonempty := by
    rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hD_mk]
    exact (Cardinal.aleph_pos 2).ne'
  obtain ⟨η, ⟨hηC, hη_petal⟩, hη_ne_ξ⟩ := hD_ne
  refine ⟨ξ, η, Ne.symm hη_ne_ξ, ?_, hηC.2⟩
  rw [Set.disjoint_left]
  intro x hxS hxR
  by_cases hxΔ : x ∈ Δ
  · exact Set.disjoint_left.mp hξB.2 hxS hxΔ
  · exact Set.disjoint_left.mp hη_petal.symm hxS ⟨hxR, hxΔ⟩

/-! ### 5. Extraction of disjoint `ω₂`-sequences in `ω₂^ℕ` -/

private theorem mk_Iio_lex_omegaTwo_nat_le (p : Lex (OmegaTwo.{u} × ℕ)) :
    Cardinal.mk (Set.Iio p) ≤ Cardinal.aleph 1 := by
  rcases p with ⟨ξ, n⟩
  let f : Set.Iio (toLex (ξ, n)) → (Set.Iio ξ × ℕ) ⊕ Fin n := fun q ↦
    if hlt : (ofLex q.1).1 < ξ then
      Sum.inl (⟨(ofLex q.1).1, hlt⟩, (ofLex q.1).2)
    else
      Sum.inr ⟨(ofLex q.1).2, by
        have hq := Prod.Lex.lt_iff.mp q.2
        simp only [ofLex_toLex] at hq
        rcases hq with h1 | ⟨_, h2⟩
        · exact False.elim (hlt h1)
        · exact h2⟩
  have hfinj : Function.Injective f := by
    intro a b hab
    have ha := Prod.Lex.lt_iff.mp a.2
    have hb := Prod.Lex.lt_iff.mp b.2
    simp only [ofLex_toLex] at ha hb
    dsimp only [f] at hab
    split_ifs at hab with ha_lt hb_lt hb_lt
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
      exact Subtype.ext (ofLex.injective (Prod.ext (congrArg Subtype.val hab.1) hab.2))
    · simp only [Sum.inr.injEq, Fin.mk.injEq] at hab
      have ha_eq : (ofLex a.1).1 = ξ := (ha.resolve_left ha_lt).1
      have hb_eq : (ofLex b.1).1 = ξ := (hb.resolve_left hb_lt).1
      exact Subtype.ext (ofLex.injective (Prod.ext (ha_eq.trans hb_eq.symm) hab))
  have hle : Cardinal.mk (Set.Iio (toLex (ξ, n))) ≤
      Cardinal.mk ((Set.Iio ξ × ℕ) ⊕ Fin n) :=
    Cardinal.mk_le_of_injective hfinj
  simp only [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.mk_fin,
    Cardinal.lift_uzero, Cardinal.lift_aleph0, Cardinal.lift_natCast] at hle
  refine hle.trans ?_
  calc
    Cardinal.mk (Set.Iio ξ) * Cardinal.aleph0.{u} + n ≤
        Cardinal.aleph.{u} 1 * Cardinal.aleph0.{u} + Cardinal.aleph.{u} 1 :=
      add_le_add (mul_le_mul_left (mk_Iio_omegaTwo_le ξ) _)
        ((Cardinal.natCast_lt_aleph0 (n := n)).le.trans (Cardinal.aleph0_le_aleph 1))
    _ = Cardinal.aleph.{u} 1 + Cardinal.aleph.{u} 1 := by
      rw [Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
        (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero]
    _ = Cardinal.aleph 1 := Cardinal.add_eq_left (Cardinal.aleph0_le_aleph 1) le_rfl

/-- **Lemma**: given `ℵ₂`-sized `Δ`-systems `(S_{n, α})_{α ∈ A_n}` with
roots `Δ_n` such that `(⋃ k, Δ_k) ∩ S_{n, α} = Δ_n` for all `α ∈ A_n`, lexicographic transfinite
recursion constructs `γ : ω₂ → ℕ → ω₂` such that:
(a) `γ ξ n ∈ A n` for all `ξ, n`,
(b) `Disjoint (S n (γ ξ n) \ Δ n) (S m (γ η m) \ Δ m)` whenever `(ξ, n) ≠ (η, m)`, and
(c) the function graphs `{(n, γ ξ n) | n ∈ ℕ}` are pairwise disjoint for `ξ ≠ η` (in particular,
    `γ ξ n ≠ γ η n`). -/
theorem exists_disjoint_omegaTwo_seqs
    {A : ℕ → Set (Ordinal.omega 2 : Ordinal.{u}).ToType}
    (hA : ∀ n, Cardinal.mk (A n) = Cardinal.aleph 2)
    {S : ℕ → (Ordinal.omega 2 : Ordinal.{u}).ToType →
      Set (Ordinal.omega 2 : Ordinal.{u}).ToType}
    (hS : ∀ n α, (S n α).Countable)
    {Δ : ℕ → Set (Ordinal.omega 2 : Ordinal.{u}).ToType}
    (hDelta : ∀ n, IsDeltaSystem (S n) (A n) (Δ n))
    (hInter : ∀ n, ∀ α ∈ A n, (⋃ k, Δ k) ∩ S n α = Δ n) :
    ∃ γ : (Ordinal.omega 2 : Ordinal.{u}).ToType → ℕ →
      (Ordinal.omega 2 : Ordinal.{u}).ToType,
      (∀ ξ n, γ ξ n ∈ A n) ∧
      (∀ ξ n η m, (ξ, n) ≠ (η, m) →
        Disjoint (S n (γ ξ n) \ Δ n) (S m (γ η m) \ Δ m)) ∧
      (∀ ξ η, ξ ≠ η →
        Disjoint (Set.range fun n ↦ (n, γ ξ n)) (Set.range fun n ↦ (n, γ η n)) ∧
          ∀ n, γ ξ n ≠ γ η n) := by
  classical
  let Δ_all : Set OmegaTwo.{u} := ⋃ k, Δ k
  have hsdiff_eq : ∀ n, ∀ α ∈ A n, S n α \ Δ_all = S n α \ Δ n := by
    intro n α hαA
    ext x
    simp only [Set.mem_sdiff]
    constructor
    · rintro ⟨hxS, hxnot⟩
      exact ⟨hxS, fun hxΔn ↦ hxnot (Set.mem_iUnion.mpr ⟨n, hxΔn⟩)⟩
    · rintro ⟨hxS, hxnot⟩
      refine ⟨hxS, fun hxall ↦ hxnot ?_⟩
      have hxinter : x ∈ Δ_all ∩ S n α := ⟨hxall, hxS⟩
      rwa [hInter n α hαA] at hxinter
  have hstep : ∀ (p : Lex (OmegaTwo.{u} × ℕ)) (prev : ∀ q < p, OmegaTwo.{u}),
      ∃ β ∈ A (ofLex p).2,
        (∀ q (hq : q < p), prev q hq < β) ∧
        (∀ q (hq : q < p),
          Disjoint (S (ofLex p).2 β \ Δ (ofLex p).2)
            (S (ofLex q).2 (prev q hq) \ Δ (ofLex q).2)) := by
    intro p prev
    let n := (ofLex p).2
    let V : Set OmegaTwo.{u} := Set.range fun q : Set.Iio p ↦ prev q.1 q.2
    have hV_mk : Cardinal.mk V ≤ Cardinal.aleph 1 :=
      Cardinal.mk_range_le.trans (mk_Iio_lex_omegaTwo_nat_le p)
    have hV_not_cof : ¬ IsCofinal V := by
      intro hcof
      have hle := Order.cof_le hcof
      rw [cof_omegaTwo] at hle
      exact (hV_mk.trans_lt (Cardinal.aleph_lt_aleph.mpr one_lt_two)).not_ge hle
    obtain ⟨δ, hδ⟩ := not_isCofinal_iff.mp hV_not_cof
    let B : Set OmegaTwo.{u} :=
      ⋃ q : Set.Iio p, setSdiff (S (ofLex q.1).2 (prev q.1 q.2)) (Δ (ofLex q.1).2)
    have hB_mk : Cardinal.mk B ≤ Cardinal.aleph 1 := by
      refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
      have hsum : Cardinal.sum (fun q : Set.Iio p ↦
          Cardinal.mk (setSdiff (S (ofLex q.1).2 (prev q.1 q.2)) (Δ (ofLex q.1).2))) ≤
          Cardinal.mk (Set.Iio p) * Cardinal.aleph0 :=
        (Cardinal.sum_le_mk_mul_iSup _).trans
          (mul_le_mul_right (ciSup_le' fun q ↦ ((hS _ _).mono Set.sdiff_subset).le_aleph0) _)
      exact hsum.trans (by
        calc
          Cardinal.mk (Set.Iio p) * Cardinal.aleph0 ≤ Cardinal.aleph 1 * Cardinal.aleph0 :=
            mul_le_mul_left (mk_Iio_lex_omegaTwo_nat_le p) _
          _ = Cardinal.aleph 1 := Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
            (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero)
    have hpetal_disj :
        Pairwise (Disjoint on fun β : OmegaTwo.{u} ↦ if β ∈ A n then S n β \ Δ n else ∅) := by
      intro a b hab
      by_cases ha : a ∈ A n <;> by_cases hb : b ∈ A n <;>
        simp only [Function.onFun, ha, hb, ↓reduceIte]
      · exact (hDelta n).pairwiseDisjoint_sdiff ha hb hab
      · simp
      · simp
      · simp
    have hbad_B : Cardinal.mk {β ∈ A n | ¬ Disjoint (S n β \ Δ n) B} ≤ Cardinal.aleph 1 := by
      have hsub : {β ∈ A n | ¬ Disjoint (S n β \ Δ n) B} ⊆
          ⋃ b ∈ B, {β ∈ A n | b ∈ S n β \ Δ n} := by
        rintro β ⟨hβA, hnd⟩
        rw [Set.not_disjoint_iff] at hnd
        obtain ⟨b, hbS, hbB⟩ := hnd
        exact Set.mem_biUnion hbB ⟨hβA, hbS⟩
      have hfib : ∀ b ∈ B,
          Cardinal.mk ({β ∈ A n | b ∈ S n β \ Δ n} : Set OmegaTwo.{u}) ≤ 1 := by
        intro b _
        refine Cardinal.mk_le_one_iff_set_subsingleton.mpr fun a ha c hc ↦ ?_
        by_contra hne
        have hdisj := hpetal_disj hne
        simp only [Function.onFun, ha.1, hc.1, ↓reduceIte] at hdisj
        exact Set.disjoint_left.mp hdisj ha.2 hc.2
      refine (Cardinal.mk_le_mk_of_subset hsub).trans ?_
      refine (Cardinal.mk_biUnion_le _ _).trans ?_
      have hsup :
          (⨆ b : B, Cardinal.mk ({β ∈ A n | b.1 ∈ S n β \ Δ n} : Set OmegaTwo.{u})) ≤ 1 :=
        ciSup_le' fun b ↦ hfib b.1 b.2
      calc
        Cardinal.mk B *
            (⨆ b : B, Cardinal.mk ({β ∈ A n | b.1 ∈ S n β \ Δ n} : Set OmegaTwo.{u})) ≤
            Cardinal.mk B * 1 := mul_le_mul_right hsup _
        _ = Cardinal.mk B := mul_one _
        _ ≤ Cardinal.aleph 1 := hB_mk
    let Above : Set OmegaTwo.{u} := {β ∈ A n | δ < β}
    have hAbove_eq : Above = setSdiff (A n) (Set.Iic δ) := by
      ext β
      simp [Above, setSdiff]
    have hAbove_mk : Cardinal.mk Above = Cardinal.aleph 2 := by
      rw [hAbove_eq]
      exact mk_sdiff_le_alephOne_eq (hA n) (mk_Iic_omegaTwo_le δ)
    let Good : Set OmegaTwo.{u} := setSdiff Above {β ∈ A n | ¬ Disjoint (S n β \ Δ n) B}
    have hGood_mk : Cardinal.mk Good = Cardinal.aleph 2 :=
      mk_sdiff_le_alephOne_eq hAbove_mk hbad_B
    have hGood_ne : Good.Nonempty := by
      rw [← Set.nonempty_coe_sort, ← Cardinal.mk_ne_zero_iff, hGood_mk]
      exact (Cardinal.aleph_pos 2).ne'
    obtain ⟨β, ⟨hβA, hδβ⟩, hβB⟩ := hGood_ne
    have hβ_disj : Disjoint (S n β \ Δ n) B := by
      by_contra hnd
      exact hβB ⟨hβA, hnd⟩
    refine ⟨β, hβA, fun q hq ↦ (hδ (prev q hq) ⟨⟨q, hq⟩, rfl⟩).trans hδβ, fun q hq ↦ ?_⟩
    exact hβ_disj.mono_right (Set.subset_iUnion
      (fun r : Set.Iio p ↦ S (ofLex r.1).2 (prev r.1 r.2) \ Δ (ofLex r.1).2) ⟨q, hq⟩)
  let γ_lex : Lex (OmegaTwo.{u} × ℕ) → OmegaTwo.{u} :=
    WellFoundedLT.fix fun p prev ↦ (hstep p prev).choose
  have hγ_mem : ∀ p, γ_lex p ∈ A (ofLex p).2 := fun p ↦ by
    change WellFoundedLT.fix (fun p prev ↦ (hstep p prev).choose) p ∈ A (ofLex p).2
    rw [WellFoundedLT.fix_eq]
    exact (hstep p _).choose_spec.1
  have hγ_lt : ∀ {q p}, q < p → γ_lex q < γ_lex p := fun {q p} hqp ↦ by
    change γ_lex q < WellFoundedLT.fix (fun p prev ↦ (hstep p prev).choose) p
    rw [WellFoundedLT.fix_eq]
    exact ((hstep p _).choose_spec.2.1 q hqp)
  have hγ_disj_lt : ∀ {q p}, q < p →
      Disjoint (S (ofLex p).2 (γ_lex p) \ Δ (ofLex p).2)
        (S (ofLex q).2 (γ_lex q) \ Δ (ofLex q).2) := fun {q p} hqp ↦ by
    change Disjoint (S (ofLex p).2 (WellFoundedLT.fix (fun p prev ↦ (hstep p prev).choose) p) \
      Δ (ofLex p).2) (S (ofLex q).2 (γ_lex q) \ Δ (ofLex q).2)
    rw [WellFoundedLT.fix_eq]
    exact ((hstep p _).choose_spec.2.2 q hqp)
  let γ : OmegaTwo.{u} → ℕ → OmegaTwo.{u} := fun ξ n ↦ γ_lex (toLex (ξ, n))
  refine ⟨γ, fun ξ n ↦ hγ_mem (toLex (ξ, n)), ?_, ?_⟩
  · intro ξ n η m hne
    have hlex_ne : toLex (ξ, n) ≠ toLex (η, m) := fun hEq ↦ hne (toLex.injective hEq)
    rcases lt_trichotomy (toLex (ξ, n)) (toLex (η, m)) with hlt | hEq | hgt
    · exact (hγ_disj_lt hlt).symm
    · exact False.elim (hlex_ne hEq)
    · exact hγ_disj_lt hgt
  · intro ξ η hξη
    have hne_all : ∀ n m, γ ξ n ≠ γ η m := by
      intro n m
      rcases lt_trichotomy ξ η with hlt | rfl | hgt
      · have hlex : toLex (ξ, n) < toLex (η, m) :=
          Prod.Lex.lt_iff.mpr (Or.inl hlt)
        exact (hγ_lt hlex).ne
      · exact False.elim (hξη rfl)
      · have hlex : toLex (η, m) < toLex (ξ, n) :=
          Prod.Lex.lt_iff.mpr (Or.inl hgt)
        exact (hγ_lt hlex).ne'
    refine ⟨?_, fun n ↦ hne_all n n⟩
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    obtain ⟨hmn, hval⟩ := Prod.mk.inj hm
    exact hne_all n m (hmn ▸ hval.symm)

end Papers.arxiv_2412_11191
