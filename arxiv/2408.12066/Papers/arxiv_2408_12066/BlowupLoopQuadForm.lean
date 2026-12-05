module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2408_12066.LoopQuadForm

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic

/-!
# Blowup Matching Cycles and `invQuadForm` Sign Factorization

Connects rank-`N` blowup matchings `M : BlowupMatching Γ N` and the lifted reference matching
`R.liftBlowup N` to the loop-system quadratic form `invQuadForm` in Section IV of Sri Tata,
*Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Projected blowup loop cycle (`blowupDiffChain`, `blowupDiffCycle`)**: projects the mod-2
   symmetric difference `M ⊔ ℛ̃` to `CycleSubmodule Γ` as
   `e ↦ (M.multiplicity e : ZMod 2) + (N : ZMod 2) * dimerChain R e`.
2. **Blowup matching inversion formula (`orderedInversionForm_blowup`)**: relates
   `permSignZ2 (M.matchingPerm bIdx wIdx)` to `orderedInversionForm cil bIdx wIdx` on
   `fun e ↦ (M.multiplicity e : ZMod 2)` plus `(M.totalInversions cil : ZMod 2)`.
3. **Reference ciliation factorization (`invQuadForm_blowup_diff`, `permSign_blowupMatching_eq`)**:
   proves `invQuadForm R.ciliation (blowupDiffCycle M R) = permSignZ2 (M.matchingPerm bIdx wIdx) +
   (M.totalInversions R.ciliation : ZMod 2) + permSignZ2 ((R.liftBlowup N).matchingPerm bIdx wIdx)`,
   yielding the exact unit sign factorization used in Theorem 2 (`thm:dks_on_surfaces`).

## Main declarations

- `Papers.arxiv_2408_12066.blowupDiffChain`
- `Papers.arxiv_2408_12066.blowupDiffChain_mem_cycleSubmodule`,
  `Papers.arxiv_2408_12066.blowupDiffCycle`
- `Papers.arxiv_2408_12066.orderedInversionForm_blowup`
- `Papers.arxiv_2408_12066.invQuadForm_blowup_diff`
- `Papers.arxiv_2408_12066.permSign_blowupMatching_eq`
- `Papers.arxiv_2408_12066.sign_liftBlowup_matchingPerm`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section II.A (Eqs. (9)–(11)),
  Section IV (`\label{thm:dks_on_surfaces}` and `\label{sec:proof_main_thm}`, lines 655–687,
  817–960).
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma zmod2_two_eq_zero' : (2 : ZMod 2) = 0 := by decide

private lemma zmod2_eq_zero_or_one'' (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma blackPos_val_eq'' {Γ : BipartiteRibbonGraph.{u}} {cil : Ciliation Γ} {e : Γ.E}
    {b : Γ.B} (h : Γ.blackEnd e = b) :
    ((cil.blackOrder b).symm ⟨e, h⟩).val = (cil.blackPos e).val := by
  subst h; rw [cil.blackPos_def]

private lemma whitePos_val_eq'' {Γ : BipartiteRibbonGraph.{u}} {cil : Ciliation Γ} {e : Γ.E}
    {w : Γ.W} (h : Γ.whiteEnd e = w) :
    ((cil.whiteOrder w).symm ⟨e, h⟩).val = (cil.whitePos e).val := by
  subst h; rw [cil.whitePos_def]

private lemma blackPos_inj'' {Γ : BipartiteRibbonGraph.{u}} {cil : Ciliation Γ} {b : Γ.B}
    {x y : IncidentBlack Γ b} (h : (cil.blackPos x.1).val = (cil.blackPos y.1).val) : x = y :=
  (cil.blackOrder b).symm.injective
    (Fin.ext ((blackPos_val_eq'' x.2).trans (h.trans (blackPos_val_eq'' y.2).symm)))

private lemma whitePos_inj'' {Γ : BipartiteRibbonGraph.{u}} {cil : Ciliation Γ} {w : Γ.W}
    {x y : IncidentWhite Γ w} (h : (cil.whitePos x.1).val = (cil.whitePos y.1).val) : x = y :=
  (cil.whiteOrder w).symm.injective
    (Fin.ext ((whitePos_val_eq'' x.2).trans (h.trans (whitePos_val_eq'' y.2).symm)))

private noncomputable def sortSubEquiv' {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) : Fin k ≃ α := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective
    (fun a ↦ (⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩).symm

private lemma sortSubEquiv'_strictMono {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) :
    StrictMono (key ∘ sortSubEquiv' hcard key hinj) := by
  classical
  intro r₁ r₂ hr; dsimp [sortSubEquiv']
  set S := Finset.univ.image key
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let ke : α ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩
  have hv : ∀ y : S, key (ke.symm y) = y.1 := fun y ↦ congrArg Subtype.val (ke.apply_symm_apply y)
  change key (ke.symm _) < key (ke.symm _); rw [hv, hv]; exact (S.orderIsoOfFin hS).strictMono hr

private lemma sortSubEquiv'_symm_lt_iff {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) (x y : α) :
    (sortSubEquiv' hcard key hinj).symm x < (sortSubEquiv' hcard key hinj).symm y ↔
      key x < key y := by
  have hm := sortSubEquiv'_strictMono hcard key hinj
  simpa [Function.comp_apply] using
    (hm.lt_iff_lt (a := (sortSubEquiv' hcard key hinj).symm x)
      (b := (sortSubEquiv' hcard key hinj).symm y)).symm

private lemma permSignZ2_eq_card_pairs' {α β₁ β₂ : Type*} [Fintype α] {k : ℕ}
    (hcard : Fintype.card α = k) (e₁ e₂ : Fin k ≃ α) (key₁ : α → β₁) (key₂ : α → β₂)
    [LinearOrder β₁] [LinearOrder β₂]
    (h₁ : ∀ x y : α, e₁.symm x < e₁.symm y ↔ key₁ x < key₁ y)
    (h₂ : ∀ x y : α, e₂.symm x < e₂.symm y ↔ key₂ x < key₂ y) :
    permSignZ2 (e₁.trans e₂.symm) =
      ((Finset.univ.filter fun p : α × α ↦ key₁ p.1 < key₁ p.2 ∧ key₂ p.2 < key₂ p.1).card :
        ZMod 2) := by
  classical
  have _ := hcard
  rw [permSignZ2_eq_card_inversions]
  congr 1
  refine Finset.card_bij (fun p _ ↦ (e₁ p.1, e₁ p.2)) ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    obtain ⟨hij, hinv⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · refine (h₁ (e₁ i) (e₁ j)).mp ?_; simpa using hij
    · refine (h₂ (e₁ j) (e₁ i)).mp ?_; exact hinv
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    injection h with ha hb
    exact Prod.ext (e₁.injective ha) (e₁.injective hb)
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := (Finset.mem_filter.mp hp).2
    refine ⟨(e₁.symm x, e₁.symm y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Prod.ext (e₁.apply_symm_apply x) (e₁.apply_symm_apply y)⟩
    · exact (h₁ x y).mpr hx
    · change e₂.symm (e₁ (e₁.symm y)) < e₂.symm (e₁ (e₁.symm x))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
      exact (h₂ y x).mpr hy

private lemma equiv_fin_eq_of_lt_iff' {α : Type*} [Finite α] {n : ℕ}
    (σ₁ σ₂ : Fin n ≃ α) (h : ∀ a b : α, σ₁.symm a < σ₁.symm b ↔ σ₂.symm a < σ₂.symm b) :
    σ₁ = σ₂ := by
  classical
  let _ := Fintype.ofFinite α
  have hsymm : ∀ a : α, (σ₁.symm a).1 = (σ₂.symm a).1 := fun a ↦ by
    have hc : ∀ σ : Fin n ≃ α,
        (σ.symm a).1 = (Finset.univ.filter fun x : α ↦ σ.symm x < σ.symm a).card := fun σ ↦ by
      have hbij : (Finset.univ.filter fun x : α ↦ σ.symm x < σ.symm a).card =
          (Finset.Iio (σ.symm a)).card :=
        Finset.card_bij (fun x _ ↦ σ.symm x)
          (fun x hx ↦ Finset.mem_Iio.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ hxy ↦ σ.symm.injective hxy)
          (fun i hi ↦ ⟨σ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using Finset.mem_Iio.mp hi⟩, σ.symm_apply_apply i⟩)
      rw [hbij, Fin.card_Iio]
    rw [hc σ₁, hc σ₂]; congr 1; ext x; simp [h x a]
  ext k : 1
  exact σ₁.symm.injective (Fin.ext (by
    simpa [Equiv.symm_apply_apply] using (hsymm (σ₂ k)).symm))

private lemma sum_fiber_eq' {Γ : BipartiteRibbonGraph.{u}} {V M : Type*} [AddCommMonoid M]
    [Fintype V] [DecidableEq V] (endMap : Γ.E → V) (f : Γ.E → M) :
    (∑ v : V, ∑ x : {e : Γ.E // endMap e = v}, f x.1) = ∑ e : Γ.E, f e :=
  (Fintype.sum_sigma (f := fun p : (v : V) × {e : Γ.E // endMap e = v} ↦ f p.2.1)).symm.trans
    (Equiv.sum_comp (Equiv.sigmaFiberEquiv endMap) f)

private lemma sum_edgeOrder_eq_raw_plus_cross' {Γ : BipartiteRibbonGraph.{u}} {V : Type u}
    [Fintype V] [DecidableEq V] {nV : ℕ} (endMap : Γ.E → V) (vIdx : Fin nV ≃ V) (pos : Γ.E → ℕ)
    (ord : Fin (Fintype.card Γ.E) ≃ Γ.E)
    (hord : ∀ e₁ e₂, ord.symm e₁ < ord.symm e₂ ↔
      vIdx.symm (endMap e₁) < vIdx.symm (endMap e₂) ∨
        (endMap e₁ = endMap e₂ ∧ pos e₁ < pos e₂))
    (u v : Γ.E → ZMod 2) :
    (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, if ord.symm e₁ < ord.symm e₂ then u e₁ * v e₂ else 0) =
      (∑ x : V, ∑ e₁ : {e : Γ.E // endMap e = x}, ∑ e₂ : {e : Γ.E // endMap e = x},
        if pos e₁.1 < pos e₂.1 then u e₁.1 * v e₂.1 else 0) +
      ∑ i : Fin nV, ∑ j : Fin nV,
        if i < j then (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, u e₁.1) *
          (∑ e₂ : {e : Γ.E // endMap e = vIdx j}, v e₂.1) else 0 := by
  rw [← sum_fiber_eq' endMap]
  simp_rw [← sum_fiber_eq' endMap]
  rw [← vIdx.sum_comp]
  have hswap : ∀ i : Fin nV,
      (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ y : V, ∑ e₂ : {e : Γ.E // endMap e = y},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0) =
      ∑ j : Fin nV, ∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ e₂ : {e : Γ.E // endMap e = vIdx j},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0 := fun i ↦ by
    rw [Finset.sum_comm, ← vIdx.sum_comp]
  rw [Finset.sum_congr rfl fun i _ ↦ hswap i]
  have hsplit : ∀ i j : Fin nV,
      (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, ∑ e₂ : {e : Γ.E // endMap e = vIdx j},
        if ord.symm e₁.1 < ord.symm e₂.1 then u e₁.1 * v e₂.1 else 0) =
      (if i = j then ∑ e₁ : {e : Γ.E // endMap e = vIdx i},
          ∑ e₂ : {e : Γ.E // endMap e = vIdx i},
          if pos e₁.1 < pos e₂.1 then u e₁.1 * v e₂.1 else 0 else 0) +
      (if i < j then (∑ e₁ : {e : Γ.E // endMap e = vIdx i}, u e₁.1) *
          (∑ e₂ : {e : Γ.E // endMap e = vIdx j}, v e₂.1) else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne), zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd hij h)]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [ite_eq_left_iff.mpr]; intro h; exact absurd ((hord e₁.1 e₂.1).mpr (Or.inl (by
        rw [e₁.2, e₂.2, vIdx.symm_apply_apply, vIdx.symm_apply_apply]; exact hij))) h
    · simp only [↓reduceIte, lt_self_iff_false, add_zero]
      refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
      have heq : endMap e₁.1 = endMap e₂.1 := e₁.2.trans e₂.2.symm
      by_cases hp : pos e₁.1 < pos e₂.1
      · simp [hp, (hord e₁.1 e₂.1).mpr (Or.inr ⟨heq, hp⟩)]
      · have hnot : ¬ ord.symm e₁.1 < ord.symm e₂.1 := fun h ↦ by
          rcases (hord e₁.1 e₂.1).mp h with hl | ⟨_, hr⟩
          · have he1 : endMap e₁.1 = vIdx i := e₁.2
            have he2 : endMap e₂.1 = vIdx i := e₂.2
            rw [he1, he2, vIdx.symm_apply_apply] at hl
            exact lt_irrefl _ hl
          · exact hp hr
        simp [hp, hnot]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij.ne'), zero_add,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_asymm hij))]
      refine Finset.sum_eq_zero fun e₁ _ ↦ Finset.sum_eq_zero fun e₂ _ ↦ ?_
      rw [ite_eq_right_iff]; intro h
      rcases (hord e₁.1 e₂.1).mp h with hl | ⟨heq, _⟩
      · have he1 : endMap e₁.1 = vIdx i := e₁.2
        have he2 : endMap e₂.1 = vIdx j := e₂.2
        rw [he1, he2, vIdx.symm_apply_apply, vIdx.symm_apply_apply] at hl
        exact absurd hl (lt_asymm hij)
      · exact absurd (vIdx.injective (e₁.2.symm.trans (heq.trans e₂.2))) hij.ne'
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [← vIdx.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma units_sign_eq_neg_one_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι) :
    σ.sign = (-1 : ℤˣ) ^ (permSignZ2 σ).val := by
  rw [permSignZ2_def]
  split_ifs with h
  · simp [h]
  · rcases Int.units_eq_one_or σ.sign with h1 | h1
    · exact absurd h1 h
    · simp [h1, ZMod.val_one]

private lemma neg_one_pow_nat_eq_zmod2 (m : ℕ) :
    (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ ((m : ZMod 2).val) := by
  have hpow : ∀ k : ℕ, (-1 : ℤˣ) ^ (2 * k) = 1 := fun k ↦ by
    rw [pow_mul]; simp
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · have hev : m = 2 * (m / 2) := by omega
    rw [ZMod.val_natCast, hm, pow_zero]
    conv_lhs => rw [hev]
    exact hpow (m / 2)
  · have hod : m = 2 * (m / 2) + 1 := by omega
    rw [ZMod.val_natCast, hm, pow_one]
    conv_lhs => rw [hod]
    rw [pow_add, pow_one, hpow (m / 2), one_mul]

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤˣ) ^ a.val * (-1 : ℤˣ) ^ b.val = (-1 : ℤˣ) ^ (a + b).val := by
  rcases zmod2_eq_zero_or_one'' a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one'' b with rfl | rfl <;> decide

end Helpers

/-! ### 1. Projected Blowup Loop Cycle and Sign Factorization -/

section BlowupMatchingParity

variable {Γ : BipartiteRibbonGraph.{u}}

/-- Mod-2 1-chain projection of the symmetric difference `M ⊔ ℛ̃` for a blowup matching
`M : BlowupMatching Γ N` and reference dimer cover `R : DimerCover Γ`. -/
def blowupDiffChain {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ) (e : Γ.E) : ZMod 2 :=
  (M.multiplicity e : ZMod 2) + (N : ZMod 2) * dimerChain R e

@[simp]
theorem blowupDiffChain_apply {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ) (e : Γ.E) :
    blowupDiffChain M R e = (M.multiplicity e : ZMod 2) + (N : ZMod 2) * dimerChain R e := by
  rfl

private lemma multiplicity_liftBlowup {N : ℕ} (R : DimerCover Γ) (e : Γ.E)
    [Decidable (e ∈ R.edges)] :
    (R.liftBlowup N).multiplicity e = if e ∈ R.edges then N else 0 := by
  rw [BlowupMatching.multiplicity_def]
  by_cases he : e ∈ R.edges
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd he h)]
    trans (Finset.univ : Finset (Fin N)).card
    · refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := ((R.mem_liftBlowup_edges N).mp (BlowupMatching.mem_edgePairs.mp hp₁)).2
        have h2 := ((R.mem_liftBlowup_edges N).mp (BlowupMatching.mem_edgePairs.mp hp₂)).2
        exact Prod.ext h (h1.symm.trans (h.trans h2))
      · intro i _
        exact ⟨(i, i), BlowupMatching.mem_edgePairs.mpr
          ((R.mem_liftBlowup_edges N).mpr ⟨he, rfl⟩), rfl⟩
    · exact Finset.card_fin N
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h he), BlowupMatching.edgePairs_def,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact he ((R.mem_liftBlowup_edges N).mp hp).1

@[simp]
theorem blowupDiffChain_liftBlowup_self {N : ℕ} (R : DimerCover Γ) :
    blowupDiffChain (R.liftBlowup N) R = 0 := by
  classical
  ext e
  rw [blowupDiffChain_apply, multiplicity_liftBlowup, Pi.zero_apply]
  by_cases he : e ∈ R.edges <;> simp [dimerChain_apply, he, CharTwo.add_self_eq_zero]

/-- The projected blowup symmetric difference `blowupDiffChain M R` lies in `CycleSubmodule Γ`. -/
theorem blowupDiffChain_mem_cycleSubmodule {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    blowupDiffChain M R ∈ CycleSubmodule Γ := by
  rw [mem_cycleSubmodule_iff]
  refine ⟨fun b ↦ ?_, fun w ↦ ?_⟩
  · simp only [blowupDiffChain_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      dimerChain_sum_black, mul_one, ← BlowupMatching.toMultiweb_mult, M.toMultiweb.sum_black,
      CharTwo.add_self_eq_zero]
  · simp only [blowupDiffChain_apply, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
      dimerChain_sum_white, mul_one, ← BlowupMatching.toMultiweb_mult, M.toMultiweb.sum_white,
      CharTwo.add_self_eq_zero]

/-- Mod-2 1-cycle `[M ⊔ ℛ̃] ∈ CycleSubmodule Γ` induced by a blowup matching `M` and reference
dimer cover `R`. -/
def blowupDiffCycle {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ) : CycleSubmodule Γ :=
  ⟨blowupDiffChain M R, blowupDiffChain_mem_cycleSubmodule M R⟩

@[simp]
theorem coe_blowupDiffCycle {N : ℕ} (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    (blowupDiffCycle M R).1 = blowupDiffChain M R := by
  rfl

@[simp]
theorem blowupDiffCycle_liftBlowup_self {N : ℕ} (R : DimerCover Γ) :
    blowupDiffCycle (R.liftBlowup N) R = 0 :=
  Subtype.ext (blowupDiffChain_liftBlowup_self R)

private noncomputable def whiteEquivEdges {N : ℕ} (M : BlowupMatching Γ N) :
    (Γ.W × Fin N) ≃ M.edges where
  toFun wj := ⟨M.whiteEdge wj.1 wj.2, M.whiteEdge_mem wj.1 wj.2⟩
  invFun x := (Γ.whiteEnd x.1.1, x.1.2.2)
  left_inv wj := Prod.ext (M.whiteEnd_whiteEdge wj.1 wj.2) (M.snd_whiteEdge wj.1 wj.2)
  right_inv x := Subtype.ext (M.eq_whiteEdge_of_mem x.2 rfl rfl).symm

/-- Exact mod-2 inversion parity identity for a rank-`N` blowup matching `M`:
`orderedInversionForm cil bIdx wIdx (fun e ↦ (M.multiplicity e : ZMod 2)) +
(M.totalInversions cil : ZMod 2) = permSignZ2 (M.matchingPerm bIdx wIdx)`. -/
theorem orderedInversionForm_blowup (cil : Ciliation Γ) {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W) (M : BlowupMatching Γ N) :
    orderedInversionForm cil bIdx wIdx (fun e ↦ (M.multiplicity e : ZMod 2)) +
        (M.totalInversions cil : ZMod 2) =
      permSignZ2 (M.matchingPerm bIdx wIdx) := by
  classical
  let φB : (Fin n × Fin N) ≃ M.edges :=
    (Equiv.prodCongr bIdx (Equiv.refl (Fin N))).trans M.blackEquivEdges
  let φW : (Fin n × Fin N) ≃ M.edges :=
    (Equiv.prodCongr wIdx (Equiv.refl (Fin N))).trans (whiteEquivEdges M)
  have hmatch : φB.trans φW.symm = M.matchingPerm bIdx wIdx := by
    ext ⟨r, i⟩ <;> simp [φB, φW, whiteEquivEdges]
  have hcardM : Fintype.card M.edges = n * N :=
    (Fintype.card_congr φB.symm).trans (by simp [Fintype.card_prod])
  let oB := blackEdgeOrder cil bIdx
  let oW := whiteEdgeOrder cil wIdx
  let keyB_idx : M.edges → Fin n ×ₗ Fin N := fun x ↦ toLex (bIdx.symm (Γ.blackEnd x.1.1), x.1.2.1)
  let keyW_idx : M.edges → Fin n ×ₗ Fin N := fun x ↦ toLex (wIdx.symm (Γ.whiteEnd x.1.1), x.1.2.2)
  let keyB : M.edges → Fin (Fintype.card Γ.E) ×ₗ Fin N := fun x ↦ toLex (oB.symm x.1.1, x.1.2.1)
  let keyW : M.edges → Fin (Fintype.card Γ.E) ×ₗ Fin N := fun x ↦ toLex (oW.symm x.1.1, x.1.2.2)
  have hB_idx_inj : Function.Injective keyB_idx := fun x y h ↦ by
    have hb : Γ.blackEnd x.1.1 = Γ.blackEnd y.1.1 :=
      bIdx.symm.injective (congrArg (fun q ↦ (ofLex q).1) h)
    have hi : x.1.2.1 = y.1.2.1 := congrArg (fun q ↦ (ofLex q).2) h
    exact Subtype.ext ((M.eq_blackEdge_of_mem x.2 rfl rfl).trans
      (by rw [hb, hi]; exact (M.eq_blackEdge_of_mem y.2 rfl rfl).symm))
  have hW_idx_inj : Function.Injective keyW_idx := fun x y h ↦ by
    have hw : Γ.whiteEnd x.1.1 = Γ.whiteEnd y.1.1 :=
      wIdx.symm.injective (congrArg (fun q ↦ (ofLex q).1) h)
    have hj : x.1.2.2 = y.1.2.2 := congrArg (fun q ↦ (ofLex q).2) h
    exact Subtype.ext ((M.eq_whiteEdge_of_mem x.2 rfl rfl).trans
      (by rw [hw, hj]; exact (M.eq_whiteEdge_of_mem y.2 rfl rfl).symm))
  have hB_inj : Function.Injective keyB := fun x y h ↦ by
    have he : x.1.1 = y.1.1 := oB.symm.injective (congrArg (fun q ↦ (ofLex q).1) h)
    have hi : x.1.2.1 = y.1.2.1 := congrArg (fun q ↦ (ofLex q).2) h
    exact hB_idx_inj (by dsimp [keyB_idx]; rw [he, hi])
  have hW_inj : Function.Injective keyW := fun x y h ↦ by
    have he : x.1.1 = y.1.1 := oW.symm.injective (congrArg (fun q ↦ (ofLex q).1) h)
    have hj : x.1.2.2 = y.1.2.2 := congrArg (fun q ↦ (ofLex q).2) h
    exact hW_idx_inj (by dsimp [keyW_idx]; rw [he, hj])
  let eB_idx : Fin (n * N) ≃ M.edges := sortSubEquiv' hcardM keyB_idx hB_idx_inj
  let eW_idx : Fin (n * N) ≃ M.edges := sortSubEquiv' hcardM keyW_idx hW_idx_inj
  let eB : Fin (n * N) ≃ M.edges := sortSubEquiv' hcardM keyB hB_inj
  let eW : Fin (n * N) ≃ M.edges := sortSubEquiv' hcardM keyW hW_inj
  have hB_idx_lt : ∀ x y, eB_idx.symm x < eB_idx.symm y ↔ keyB_idx x < keyB_idx y :=
    sortSubEquiv'_symm_lt_iff hcardM keyB_idx hB_idx_inj
  have hW_idx_lt : ∀ x y, eW_idx.symm x < eW_idx.symm y ↔ keyW_idx x < keyW_idx y :=
    sortSubEquiv'_symm_lt_iff hcardM keyW_idx hW_idx_inj
  have hB_lt : ∀ x y, eB.symm x < eB.symm y ↔ keyB x < keyB y :=
    sortSubEquiv'_symm_lt_iff hcardM keyB hB_inj
  have hW_lt : ∀ x y, eW.symm x < eW.symm y ↔ keyW x < keyW y :=
    sortSubEquiv'_symm_lt_iff hcardM keyW hW_inj
  have hequiv_BW : eB_idx.trans φB.symm = eW_idx.trans φW.symm := by
    refine equiv_fin_eq_of_lt_iff' _ _ fun p q ↦ ?_
    change eB_idx.symm (φB p) < eB_idx.symm (φB q) ↔ eW_idx.symm (φW p) < eW_idx.symm (φW q)
    rw [hB_idx_lt, hW_idx_lt]
    have hpB : keyB_idx (φB p) = toLex p := by
      dsimp [keyB_idx, φB]; simp [M.blackEnd_blackEdge]
    have hqB : keyB_idx (φB q) = toLex q := by
      dsimp [keyB_idx, φB]; simp [M.blackEnd_blackEdge]
    have hpW : keyW_idx (φW p) = toLex p := by
      dsimp [keyW_idx, φW, whiteEquivEdges]; simp [M.whiteEnd_whiteEdge]
    have hqW : keyW_idx (φW q) = toLex q := by
      dsimp [keyW_idx, φW, whiteEquivEdges]; simp [M.whiteEnd_whiteEdge]
    rw [hpB, hqB, hpW, hqW]
  let γ : Fin (n * N) ≃ (Fin n × Fin N) := eB_idx.trans φB.symm
  have hconj : eB_idx.trans eW_idx.symm = γ.symm.permCongr (M.matchingPerm bIdx wIdx) := by
    ext k : 1
    rw [Equiv.permCongr_apply, Equiv.symm_symm, ← hmatch]
    have h1 : (φB.trans φW.symm) (γ k) = φW.symm (eB_idx k) := by
      dsimp only [γ]
      rw [Equiv.trans_apply φB φW.symm, Equiv.trans_apply eB_idx φB.symm, φB.apply_symm_apply]
    rw [h1]
    change eW_idx.symm (eB_idx k) = γ.symm (φW.symm (eB_idx k))
    dsimp only [γ]; rw [hequiv_BW]; simp
  have hmatch_sign :
      permSignZ2 (M.matchingPerm bIdx wIdx) = permSignZ2 (eB_idx.trans eW_idx.symm) := by
    rw [hconj, permSignZ2_permCongr]
  have hfactor : permSignZ2 (eB_idx.trans eW_idx.symm) =
      permSignZ2 (eB_idx.trans eB.symm) + permSignZ2 (eB.trans eW.symm) +
        permSignZ2 (eW_idx.trans eW.symm) := by
    have hcomp : eB_idx.trans eW_idx.symm =
        (eW.trans eW_idx.symm) * ((eB.trans eW.symm) * (eB_idx.trans eB.symm)) := by
      ext k; simp
    have hinv_sign : permSignZ2 (eW.trans eW_idx.symm) = permSignZ2 (eW_idx.trans eW.symm) := by
      have hsi : (eW.trans eW_idx.symm) = (eW_idx.trans eW.symm)⁻¹ := by ext k; simp
      rw [hsi, permSignZ2_inv]
    rw [hcomp, permSignZ2_mul, permSignZ2_mul, hinv_sign]; ring
  have hB_vert : permSignZ2 (eB_idx.trans eB.symm) =
      ((∑ b : Γ.B, M.blackVertexInversions cil b : ℕ) : ZMod 2) := by
    rw [permSignZ2_eq_card_pairs' hcardM eB_idx eB keyB_idx keyB hB_idx_lt hB_lt]
    congr 1
    let Bset : Γ.B → Finset (Fin N × Fin N) := fun b ↦
      (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ M.blackSlot cil b p.2 < M.blackSlot cil b p.1
    have hcard_sum : (∑ b : Γ.B, M.blackVertexInversions cil b) =
        ((Finset.univ : Finset Γ.B).sigma Bset).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun b _ ↦ M.blackVertexInversions_def cil b
    rw [hcard_sum]
    have hcond : ∀ x y : M.edges,
        (keyB_idx x < keyB_idx y ∧ keyB y < keyB x) ↔
          (Γ.blackEnd x.1.1 = Γ.blackEnd y.1.1 ∧ x.1.2.1 < y.1.2.1 ∧
            M.blackSlot cil (Γ.blackEnd x.1.1) y.1.2.1 <
              M.blackSlot cil (Γ.blackEnd x.1.1) x.1.2.1) := fun x y ↦ by
      have hx_eq : M.blackEdge (Γ.blackEnd x.1.1) x.1.2.1 = x.1 :=
        (M.eq_blackEdge_of_mem x.2 rfl rfl).symm
      have hy_eq : M.blackEdge (Γ.blackEnd y.1.1) y.1.2.1 = y.1 :=
        (M.eq_blackEdge_of_mem y.2 rfl rfl).symm
      dsimp only [keyB_idx, keyB, oB]
      rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff, ofLex_toLex, ofLex_toLex, ofLex_toLex, ofLex_toLex,
        blackEdgeOrder_symm_lt_iff]
      simp only [bIdx.symm.injective.eq_iff, (blackEdgeOrder cil bIdx).symm.injective.eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have heq : Γ.blackEnd x.1.1 = Γ.blackEnd y.1.1 := by
          rcases h1 with hlt1 | ⟨he, _⟩
          · exfalso
            rcases h2 with (hlt2 | ⟨he2, _⟩) | ⟨heq2, _⟩
            · exact asymm hlt1 hlt2
            · exact hlt1.ne (congrArg bIdx.symm he2.symm)
            · exact hlt1.ne (congrArg (fun z ↦ bIdx.symm (Γ.blackEnd z)) heq2.symm)
          · exact he
        have hi : x.1.2.1 < y.1.2.1 := by
          rcases h1 with hlt1 | ⟨_, hi⟩
          · exfalso; rw [heq] at hlt1; exact lt_irrefl _ hlt1
          · exact hi
        refine ⟨heq, hi, ?_⟩
        have hpos_lt : (cil.blackPos y.1.1).val < (cil.blackPos x.1.1).val := by
          rcases h2 with (hlt2 | ⟨_, hpos⟩) | ⟨_, hji⟩
          · exfalso; rw [heq] at hlt2; exact lt_irrefl _ hlt2
          · exact hpos
          · exact absurd hji (asymm hi)
        have hy_eq' : M.blackEdge (Γ.blackEnd x.1.1) y.1.2.1 = y.1 := heq ▸ hy_eq
        rw [Fin.lt_def, M.blackSlot_def, M.blackSlot_def, blackPos_val_eq'', blackPos_val_eq'',
          hy_eq', hx_eq]
        exact hpos_lt
      · rintro ⟨heq, hi, hslot⟩
        have hy_eq' : M.blackEdge (Γ.blackEnd x.1.1) y.1.2.1 = y.1 := heq ▸ hy_eq
        refine ⟨Or.inr ⟨heq, hi⟩, Or.inl (Or.inr ⟨heq.symm, ?_⟩)⟩
        rw [Fin.lt_def, M.blackSlot_def, M.blackSlot_def, blackPos_val_eq'', blackPos_val_eq'',
          hy_eq', hx_eq] at hslot
        exact hslot
    refine Finset.card_bij (fun p _ ↦ ⟨Γ.blackEnd p.1.1.1, (p.1.1.2.1, p.2.1.2.1)⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨heq, hi, hslot⟩ := (hcond p.1 p.2).mp (Finset.mem_filter.mp hp).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi, hslot⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have hb : Γ.blackEnd p₁.1.1.1 = Γ.blackEnd p₂.1.1.1 := congrArg Sigma.fst h
      have hfst : p₁.1.1.2.1 = p₂.1.1.2.1 :=
        congrArg (fun z : (b : Γ.B) × (Fin N × Fin N) ↦ z.2.1) h
      have hsnd : p₁.2.1.2.1 = p₂.2.1.2.1 :=
        congrArg (fun z : (b : Γ.B) × (Fin N × Fin N) ↦ z.2.2) h
      have heq₁ := ((hcond p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2).1
      have heq₂ := ((hcond p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2).1
      have hx : p₁.1 = p₂.1 := Subtype.ext ((M.eq_blackEdge_of_mem p₁.1.2 rfl rfl).trans
        (by rw [hb, hfst]; exact (M.eq_blackEdge_of_mem p₂.1.2 rfl rfl).symm))
      have hy : p₁.2 = p₂.2 := Subtype.ext ((M.eq_blackEdge_of_mem p₁.2.2 heq₁.symm rfl).trans
        (by rw [hb, hsnd]; exact (M.eq_blackEdge_of_mem p₂.2.2 heq₂.symm rfl).symm))
      exact Prod.ext hx hy
    · rintro ⟨b, ⟨i₁, i₂⟩⟩ hmem
      obtain ⟨hi, hslot⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      let x : M.edges := ⟨M.blackEdge b i₁, M.blackEdge_mem b i₁⟩
      let y : M.edges := ⟨M.blackEdge b i₂, M.blackEdge_mem b i₂⟩
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond x y).mpr ?_⟩, ?_⟩
      · refine ⟨(M.blackEnd_blackEdge b i₁).trans (M.blackEnd_blackEdge b i₂).symm, ?_, ?_⟩
        · simp [x, y, hi]
        · have hx_b : Γ.blackEnd x.1.1 = b := M.blackEnd_blackEdge b i₁
          have hx_i : x.1.2.1 = i₁ := M.fst_blackEdge b i₁
          have hy_i : y.1.2.1 = i₂ := M.fst_blackEdge b i₂
          rw [hx_b, hx_i, hy_i]; exact hslot
      · exact Sigma.ext (M.blackEnd_blackEdge b i₁) (heq_of_eq (Prod.ext
          (M.fst_blackEdge b i₁) (M.fst_blackEdge b i₂)))
  have hW_vert : permSignZ2 (eW_idx.trans eW.symm) =
      ((∑ w : Γ.W, M.whiteVertexInversions cil w : ℕ) : ZMod 2) := by
    rw [permSignZ2_eq_card_pairs' hcardM eW_idx eW keyW_idx keyW hW_idx_lt hW_lt]
    congr 1
    let Wset : Γ.W → Finset (Fin N × Fin N) := fun w ↦
      (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1 < p.2 ∧ M.whiteSlot cil w p.2 < M.whiteSlot cil w p.1
    have hcard_sum : (∑ w : Γ.W, M.whiteVertexInversions cil w) =
        ((Finset.univ : Finset Γ.W).sigma Wset).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun w _ ↦ M.whiteVertexInversions_def cil w
    rw [hcard_sum]
    have hcond : ∀ x y : M.edges,
        (keyW_idx x < keyW_idx y ∧ keyW y < keyW x) ↔
          (Γ.whiteEnd x.1.1 = Γ.whiteEnd y.1.1 ∧ x.1.2.2 < y.1.2.2 ∧
            M.whiteSlot cil (Γ.whiteEnd x.1.1) y.1.2.2 <
              M.whiteSlot cil (Γ.whiteEnd x.1.1) x.1.2.2) := fun x y ↦ by
      have hx_eq : M.whiteEdge (Γ.whiteEnd x.1.1) x.1.2.2 = x.1 :=
        (M.eq_whiteEdge_of_mem x.2 rfl rfl).symm
      have hy_eq : M.whiteEdge (Γ.whiteEnd y.1.1) y.1.2.2 = y.1 :=
        (M.eq_whiteEdge_of_mem y.2 rfl rfl).symm
      dsimp only [keyW_idx, keyW, oW]
      rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff, ofLex_toLex, ofLex_toLex, ofLex_toLex, ofLex_toLex,
        whiteEdgeOrder_symm_lt_iff]
      simp only [wIdx.symm.injective.eq_iff, (whiteEdgeOrder cil wIdx).symm.injective.eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have heq : Γ.whiteEnd x.1.1 = Γ.whiteEnd y.1.1 := by
          rcases h1 with hlt1 | ⟨he, _⟩
          · exfalso
            rcases h2 with (hlt2 | ⟨he2, _⟩) | ⟨heq2, _⟩
            · exact asymm hlt1 hlt2
            · exact hlt1.ne (congrArg wIdx.symm he2.symm)
            · exact hlt1.ne (congrArg (fun z ↦ wIdx.symm (Γ.whiteEnd z)) heq2.symm)
          · exact he
        have hj : x.1.2.2 < y.1.2.2 := by
          rcases h1 with hlt1 | ⟨_, hj⟩
          · exfalso; rw [heq] at hlt1; exact lt_irrefl _ hlt1
          · exact hj
        refine ⟨heq, hj, ?_⟩
        have hpos_lt : (cil.whitePos y.1.1).val < (cil.whitePos x.1.1).val := by
          rcases h2 with (hlt2 | ⟨_, hpos⟩) | ⟨_, hji⟩
          · exfalso; rw [heq] at hlt2; exact lt_irrefl _ hlt2
          · exact hpos
          · exact absurd hji (asymm hj)
        have hy_eq' : M.whiteEdge (Γ.whiteEnd x.1.1) y.1.2.2 = y.1 := heq ▸ hy_eq
        rw [Fin.lt_def, M.whiteSlot_def, M.whiteSlot_def, whitePos_val_eq'', whitePos_val_eq'',
          hy_eq', hx_eq]
        exact hpos_lt
      · rintro ⟨heq, hj, hslot⟩
        have hy_eq' : M.whiteEdge (Γ.whiteEnd x.1.1) y.1.2.2 = y.1 := heq ▸ hy_eq
        refine ⟨Or.inr ⟨heq, hj⟩, Or.inl (Or.inr ⟨heq.symm, ?_⟩)⟩
        rw [Fin.lt_def, M.whiteSlot_def, M.whiteSlot_def, whitePos_val_eq'', whitePos_val_eq'',
          hy_eq', hx_eq] at hslot
        exact hslot
    refine Finset.card_bij (fun p _ ↦ ⟨Γ.whiteEnd p.1.1.1, (p.1.1.2.2, p.2.1.2.2)⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨heq, hj, hslot⟩ := (hcond p.1 p.2).mp (Finset.mem_filter.mp hp).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hj, hslot⟩⟩
    · intro p₁ hp₁ p₂ hp₂ h
      have hw : Γ.whiteEnd p₁.1.1.1 = Γ.whiteEnd p₂.1.1.1 := congrArg Sigma.fst h
      have hfst : p₁.1.1.2.2 = p₂.1.1.2.2 :=
        congrArg (fun z : (w : Γ.W) × (Fin N × Fin N) ↦ z.2.1) h
      have hsnd : p₁.2.1.2.2 = p₂.2.1.2.2 :=
        congrArg (fun z : (w : Γ.W) × (Fin N × Fin N) ↦ z.2.2) h
      have heq₁ := ((hcond p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2).1
      have heq₂ := ((hcond p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2).1
      have hx : p₁.1 = p₂.1 := Subtype.ext ((M.eq_whiteEdge_of_mem p₁.1.2 rfl rfl).trans
        (by rw [hw, hfst]; exact (M.eq_whiteEdge_of_mem p₂.1.2 rfl rfl).symm))
      have hy : p₁.2 = p₂.2 := Subtype.ext ((M.eq_whiteEdge_of_mem p₁.2.2 heq₁.symm rfl).trans
        (by rw [hw, hsnd]; exact (M.eq_whiteEdge_of_mem p₂.2.2 heq₂.symm rfl).symm))
      exact Prod.ext hx hy
    · rintro ⟨w, ⟨j₁, j₂⟩⟩ hmem
      obtain ⟨hj, hslot⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
      let x : M.edges := ⟨M.whiteEdge w j₁, M.whiteEdge_mem w j₁⟩
      let y : M.edges := ⟨M.whiteEdge w j₂, M.whiteEdge_mem w j₂⟩
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcond x y).mpr ?_⟩, ?_⟩
      · refine ⟨(M.whiteEnd_whiteEdge w j₁).trans (M.whiteEnd_whiteEdge w j₂).symm, ?_, ?_⟩
        · simp [x, y, hj]
        · have hw_w : Γ.whiteEnd x.1.1 = w := M.whiteEnd_whiteEdge w j₁
          have hx_j : x.1.2.2 = j₁ := M.snd_whiteEdge w j₁
          have hy_j : y.1.2.2 = j₂ := M.snd_whiteEdge w j₂
          rw [hw_w, hx_j, hy_j]; exact hslot
      · exact Sigma.ext (M.whiteEnd_whiteEdge w j₁) (heq_of_eq (Prod.ext
          (M.snd_whiteEdge w j₁) (M.snd_whiteEdge w j₂)))
  have hBW_edge : permSignZ2 (eB.trans eW.symm) =
      orderedInversionForm cil bIdx wIdx (fun e ↦ (M.multiplicity e : ZMod 2)) +
        ((∑ e : Γ.E, M.edgeInversions e : ℕ) : ZMod 2) := by
    rw [permSignZ2_eq_card_pairs' hcardM eB eW keyB keyW hB_lt hW_lt]
    let S := Finset.univ.filter fun p : M.edges × M.edges ↦
      keyB p.1 < keyB p.2 ∧ keyW p.2 < keyW p.1
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.1.1.1 ≠ p.2.1.1),
      Nat.cast_add]
    congr 1
    · have hS_off : S.filter (fun p ↦ p.1.1.1 ≠ p.2.1.1) =
          Finset.univ.filter fun p : M.edges × M.edges ↦
            oB.symm p.1.1.1 < oB.symm p.2.1.1 ∧ oW.symm p.2.1.1 < oW.symm p.1.1.1 := by
        ext ⟨x, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, keyB, keyW,
          Prod.Lex.lt_iff, ofLex_toLex, oB.symm.injective.eq_iff, oW.symm.injective.eq_iff]
        constructor
        · rintro ⟨⟨hxB, hyW⟩, hne⟩
          refine ⟨hxB.resolve_right (fun h ↦ hne h.1), hyW.resolve_right (fun h ↦ hne h.1.symm)⟩
        · rintro ⟨h1, h2⟩
          exact ⟨⟨Or.inl h1, Or.inl h2⟩, fun h ↦ by rw [h] at h1; exact lt_irrefl _ h1⟩
      rw [hS_off, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
        Fintype.sum_prod_type]
      have hmult_sum : ∀ f : Γ.E → ZMod 2,
          (∑ x : M.edges, f x.1.1) = ∑ e : Γ.E, (M.multiplicity e : ZMod 2) * f e := fun f ↦ by
        rw [Finset.sum_coe_sort M.edges (fun x ↦ f x.1),
          ← Finset.sum_fiberwise M.edges (fun x ↦ x.1) (fun x ↦ f x.1)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        have hcongr : (∑ x ∈ M.edges.filter (fun x ↦ x.1 = e), f x.1) =
            ∑ _ ∈ M.edges.filter (fun x ↦ x.1 = e), f e :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
        congr 2
        rw [M.multiplicity_def]
        refine Finset.card_bij (fun x _ ↦ x.2)
          (fun x hx ↦
            M.mem_edgePairs.mpr ((Finset.mem_filter.mp hx).2 ▸ (Finset.mem_filter.mp hx).1))
          (fun x₁ hx₁ x₂ hx₂ h ↦ by
            rcases x₁ with ⟨e₁, p₁⟩; rcases x₂ with ⟨e₂, p₂⟩
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            dsimp at h h1 h2; rw [h1, h2, h])
          (fun p hp ↦ ⟨(e, p), Finset.mem_filter.mpr ⟨M.mem_edgePairs.mp hp, rfl⟩, rfl⟩)
      rw [hmult_sum (fun e₁ ↦ ∑ y : M.edges,
        if oB.symm e₁ < oB.symm y.1.1 ∧ oW.symm y.1.1 < oW.symm e₁ then (1 : ZMod 2) else 0),
        orderedInversionForm_def]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [hmult_sum (fun e₂ ↦ if oB.symm e₁ < oB.symm e₂ ∧ oW.symm e₂ < oW.symm e₁ then 1 else 0),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      split_ifs <;> simp
    · have hdiag : (S.filter fun p ↦ ¬ p.1.1.1 ≠ p.2.1.1).card = ∑ e : Γ.E, M.edgeInversions e := by
        let Eset : Γ.E → Finset ((Fin N × Fin N) × (Fin N × Fin N)) := fun e ↦
          (M.edgePairs e ×ˢ M.edgePairs e).filter fun q ↦ q.1.1 < q.2.1 ∧ q.2.2 < q.1.2
        have hcard_sum : (∑ e : Γ.E, M.edgeInversions e) =
            ((Finset.univ : Finset Γ.E).sigma Eset).card := by
          rw [Finset.card_sigma]
          exact Finset.sum_congr rfl fun e _ ↦ M.edgeInversions_def e
        rw [hcard_sum]
        have hdiag_iff : ∀ p : M.edges × M.edges,
            p ∈ S.filter (fun p ↦ ¬ p.1.1.1 ≠ p.2.1.1) ↔
              p.1.1.1 = p.2.1.1 ∧ p.1.1.2.1 < p.2.1.2.1 ∧ p.2.1.2.2 < p.1.1.2.2 := fun p ↦ by
          simp only [S, not_not, Finset.mem_filter, Finset.mem_univ, true_and, keyB, keyW,
            Prod.Lex.lt_iff, ofLex_toLex, oB.symm.injective.eq_iff, oW.symm.injective.eq_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, heq⟩
            refine ⟨heq, ?_, ?_⟩
            · rcases h1 with hlt | ⟨_, hi⟩
              · exfalso; rw [heq] at hlt; exact lt_irrefl _ hlt
              · exact hi
            · rcases h2 with hlt | ⟨_, hj⟩
              · exfalso; rw [heq] at hlt; exact lt_irrefl _ hlt
              · exact hj
          · rintro ⟨heq, hi, hj⟩
            exact ⟨⟨Or.inr ⟨heq, hi⟩, Or.inr ⟨heq.symm, hj⟩⟩, heq⟩
        refine Finset.card_bij (fun p _ ↦ ⟨p.1.1.1, (p.1.1.2, p.2.1.2)⟩) ?_ ?_ ?_
        · intro p hp
          obtain ⟨heq, hi, hj⟩ := (hdiag_iff p).mp hp
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨M.mem_edgePairs.mpr p.1.2,
              M.mem_edgePairs.mpr (heq ▸ p.2.2)⟩, hi, hj⟩⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have he₁ := congrArg Sigma.fst h
          have he₁' := ((hdiag_iff p₁).mp hp₁).1
          have he₂' := ((hdiag_iff p₂).mp hp₂).1
          have h1 : p₁.1.1.2 = p₂.1.1.2 :=
            congrArg (fun z : (e : Γ.E) × ((Fin N × Fin N) × (Fin N × Fin N)) ↦ z.2.1) h
          have h2 : p₁.2.1.2 = p₂.2.1.2 :=
            congrArg (fun z : (e : Γ.E) × ((Fin N × Fin N) × (Fin N × Fin N)) ↦ z.2.2) h
          exact Prod.ext
            (Subtype.ext (Prod.ext he₁ h1))
            (Subtype.ext (Prod.ext (he₁'.symm.trans (he₁.trans he₂')) h2))
        · rintro ⟨e, ⟨q₁, q₂⟩⟩ hmem
          have hmem' := Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2
          obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem'.1
          obtain ⟨hi, hj⟩ := hmem'.2
          let x : M.edges := ⟨(e, q₁), M.mem_edgePairs.mp hq₁⟩
          let y : M.edges := ⟨(e, q₂), M.mem_edgePairs.mp hq₂⟩
          exact ⟨(x, y), (hdiag_iff (x, y)).mpr ⟨rfl, hi, hj⟩, rfl⟩
      rw [hdiag]
  rw [hmatch_sign, hfactor, hB_vert, hBW_edge, hW_vert, M.totalInversions_def]
  push_cast
  ring

private theorem rawIntersectionForm_ciliation_dimer_left_of_sum_one
    (R : DimerCover Γ) (m : Γ.E → ZMod 2)
    (hmB : ∀ b : Γ.B, ∑ x : IncidentBlack Γ b, m x.1 = 1)
    (hmW : ∀ w : Γ.W, ∑ x : IncidentWhite Γ w, m x.1 = 1) :
    rawIntersectionForm R.ciliation (dimerChain R) m = 0 := by
  classical
  rw [rawIntersectionForm_eq_pos]
  have hB : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
      if (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos x.1).val
      then dimerChain R x.1 * m y.1 else 0) =
      (Fintype.card Γ.B : ZMod 2) + ∑ e : Γ.E, dimerChain R e * m e := by
    have hcard : (Fintype.card Γ.B : ZMod 2) = ∑ _ : Γ.B, (1 : ZMod 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← sum_fiber_eq' Γ.blackEnd (fun e ↦ dimerChain R e * m e),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (R.blackEdge b) (fun x _ hx ↦ by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : x.1 ∉ R.edges := fun hm ↦ hx (Subtype.ext (R.eq_blackEdge_of_mem hm x.2))
        simp [dimerChain_apply, hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm : ∀ y : IncidentBlack Γ b,
        (if (R.ciliation.blackPos y.1).val < (R.ciliation.blackPos (R.blackEdge b).1).val
         then dimerChain R (R.blackEdge b).1 * m y.1 else 0) =
        m y.1 + dimerChain R y.1 * m y.1 := fun y ↦ by
      rw [dimerChain_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (R.blackEdge_mem b) h), one_mul]
      by_cases hy : y = R.blackEdge b
      · subst hy
        simp only [lt_self_iff_false, ↓reduceIte, dimerChain_apply, R.blackEdge_mem b, one_mul,
          CharTwo.add_self_eq_zero]
      · have hne : (R.ciliation.blackPos y.1).val ≠
            (R.ciliation.blackPos (R.blackEdge b).1).val := fun h ↦ hy (blackPos_inj'' h)
        have h1 := R.ciliation_blackPos_ref (R.blackEdge_mem b)
        have h2 := (R.ciliation.blackPos y.1).2
        have hdeg : Γ.blackDegree (Γ.blackEnd (R.blackEdge b).1) = Γ.blackDegree (Γ.blackEnd y.1) :=
          congrArg Γ.blackDegree ((R.blackEdge b).2.trans y.2.symm)
        have hy_lt : (R.ciliation.blackPos y.1).val <
            (R.ciliation.blackPos (R.blackEdge b).1).val := by omega
        have hnot : y.1 ∉ R.edges := fun hm ↦ hy (Subtype.ext (R.eq_blackEdge_of_mem hm y.2))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_lt h), dimerChain_apply R y.1,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot), zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun y _ ↦ hterm y), Finset.sum_add_distrib, hmB b]
  have hW : (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
      if (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos x.1).val
      then dimerChain R x.1 * m y.1 else 0) =
      (Fintype.card Γ.W : ZMod 2) + ∑ e : Γ.E, dimerChain R e * m e := by
    have hcard : (Fintype.card Γ.W : ZMod 2) = ∑ _ : Γ.W, (1 : ZMod 2) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hcard, ← sum_fiber_eq' Γ.whiteEnd (fun e ↦ dimerChain R e * m e),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.sum_eq_single (R.whiteEdge w) (fun x _ hx ↦ by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        have hnot : x.1 ∉ R.edges := fun hm ↦ hx (Subtype.ext (R.eq_whiteEdge_of_mem hm x.2))
        simp [dimerChain_apply, hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hterm : ∀ y : IncidentWhite Γ w,
        (if (R.ciliation.whitePos y.1).val < (R.ciliation.whitePos (R.whiteEdge w).1).val
         then dimerChain R (R.whiteEdge w).1 * m y.1 else 0) =
        m y.1 + dimerChain R y.1 * m y.1 := fun y ↦ by
      rw [dimerChain_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (R.whiteEdge_mem w) h), one_mul]
      by_cases hy : y = R.whiteEdge w
      · subst hy
        simp only [lt_self_iff_false, ↓reduceIte, dimerChain_apply, R.whiteEdge_mem w, one_mul,
          CharTwo.add_self_eq_zero]
      · have hne : (R.ciliation.whitePos y.1).val ≠
            (R.ciliation.whitePos (R.whiteEdge w).1).val := fun h ↦ hy (whitePos_inj'' h)
        have h1 := R.ciliation_whitePos_ref (R.whiteEdge_mem w)
        have h2 := (R.ciliation.whitePos y.1).2
        have hdeg : Γ.whiteDegree (Γ.whiteEnd (R.whiteEdge w).1) = Γ.whiteDegree (Γ.whiteEnd y.1) :=
          congrArg Γ.whiteDegree ((R.whiteEdge w).2.trans y.2.symm)
        have hy_lt : (R.ciliation.whitePos y.1).val <
            (R.ciliation.whitePos (R.whiteEdge w).1).val := by omega
        have hnot : y.1 ∉ R.edges := fun hm ↦ hy (Subtype.ext (R.eq_whiteEdge_of_mem hm y.2))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hy_lt h), dimerChain_apply R y.1,
          ite_eq_right_iff.mpr (fun hm ↦ absurd hm hnot), zero_mul, add_zero]
    rw [Finset.sum_congr rfl (fun y _ ↦ hterm y), Finset.sum_add_distrib, hmW w]
  rw [hB, hW, R.card_black_eq_card_white]
  exact CharTwo.add_self_eq_zero _

/-- Parity of `(R.liftBlowup N).matchingPerm bIdx wIdx` equals `(N : ZMod 2) *
permSignZ2 (R.matchingPerm bIdx wIdx)`. -/
theorem permSignZ2_liftBlowup_matchingPerm {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) :
    permSignZ2 ((R.liftBlowup N).matchingPerm bIdx wIdx) =
      (N : ZMod 2) * permSignZ2 (R.matchingPerm bIdx wIdx) := by
  classical
  have h := (orderedInversionForm_blowup R.ciliation bIdx wIdx (R.liftBlowup N)).symm
  rw [R.totalInversions_liftBlowup N R.ciliation, Nat.cast_zero, add_zero] at h
  rw [h]
  rcases zmod2_eq_zero_or_one'' (N : ZMod 2) with hN | hN
  · have hm : (fun e : Γ.E ↦ ((R.liftBlowup N).multiplicity e : ZMod 2)) = 0 := funext fun e ↦ by
      rw [multiplicity_liftBlowup]; by_cases he : e ∈ R.edges <;> simp [he, hN]
    have hz : orderedInversionForm R.ciliation bIdx wIdx 0 = 0 := by
      rw [orderedInversionForm_def]; simp
    rw [hm, hz, hN, zero_mul]
  · have hm : (fun e : Γ.E ↦ ((R.liftBlowup N).multiplicity e : ZMod 2)) = dimerChain R := by
      ext e; rw [multiplicity_liftBlowup, dimerChain_apply]
      by_cases he : e ∈ R.edges <;> simp [he, hN]
    rw [hm, orderedInversionForm_dimerCover, hN, one_mul]

/-- Exact unit sign of `(R.liftBlowup N).matchingPerm bIdx wIdx`: equals
`((R.matchingPerm bIdx wIdx).sign) ^ N`. -/
theorem sign_liftBlowup_matchingPerm {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (R : DimerCover Γ) :
    ((R.liftBlowup N).matchingPerm bIdx wIdx).sign = (R.matchingPerm bIdx wIdx).sign ^ N := by
  rw [units_sign_eq_neg_one_pow, units_sign_eq_neg_one_pow, permSignZ2_liftBlowup_matchingPerm,
    ← pow_mul]
  rcases zmod2_eq_zero_or_one'' (permSignZ2 (R.matchingPerm bIdx wIdx)) with hR | hR
  · simp [hR]
  · rw [hR, mul_one, ZMod.val_one, one_mul]
    exact (neg_one_pow_nat_eq_zmod2 N).symm

/-- Reference-ciliation quadratic-form factorization of a blowup matching `M` relative to
`R.liftBlowup N` (Theorem 2, Section IV):
`invQuadForm R.ciliation (blowupDiffCycle M R) = permSignZ2 (M.matchingPerm bIdx wIdx) +
(M.totalInversions R.ciliation : ZMod 2) + permSignZ2 ((R.liftBlowup N).matchingPerm bIdx wIdx)`. -/
theorem invQuadForm_blowup_diff {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    invQuadForm R.ciliation (blowupDiffCycle M R) =
      permSignZ2 (M.matchingPerm bIdx wIdx) + (M.totalInversions R.ciliation : ZMod 2) +
        permSignZ2 ((R.liftBlowup N).matchingPerm bIdx wIdx) := by
  classical
  let cil := R.ciliation
  let m : Γ.E → ZMod 2 := fun e ↦ (M.multiplicity e : ZMod 2)
  rw [invQuadForm_eq_orderedInversionForm cil bIdx wIdx, coe_blowupDiffCycle]
  have hM := orderedInversionForm_blowup cil bIdx wIdx M
  rcases zmod2_eq_zero_or_one'' (N : ZMod 2) with hN | hN
  · have hchain : blowupDiffChain M R = m := funext fun e ↦ by simp [m, hN]
    rw [hchain, permSignZ2_liftBlowup_matchingPerm, hN, zero_mul, add_zero]
    have hfin : orderedInversionForm cil bIdx wIdx m =
        permSignZ2 (M.matchingPerm bIdx wIdx) + (M.totalInversions cil : ZMod 2) := by
      rw [← hM, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    exact hfin
  · have hchain : blowupDiffChain M R = m + dimerChain R := funext fun e ↦ by simp [m, hN]
    rw [hchain, orderedInversionForm_add_chain, orderedInversionForm_dimerCover]
    have hmB : ∀ b : Γ.B, ∑ x : IncidentBlack Γ b, m x.1 = 1 := fun b ↦ by
      simp only [m, ← Nat.cast_sum, ← BlowupMatching.toMultiweb_mult, M.toMultiweb.sum_black, hN]
    have hmW : ∀ w : Γ.W, ∑ x : IncidentWhite Γ w, m x.1 = 1 := fun w ↦ by
      simp only [m, ← Nat.cast_sum, ← BlowupMatching.toMultiweb_mult, M.toMultiweb.sum_white, hN]
    have hB := sum_edgeOrder_eq_raw_plus_cross' Γ.blackEnd bIdx (fun e ↦ (cil.blackPos e).val)
      (blackEdgeOrder cil bIdx) (blackEdgeOrder_symm_lt_iff cil bIdx) m (dimerChain R)
    have hW := sum_edgeOrder_eq_raw_plus_cross' Γ.whiteEnd wIdx (fun e ↦ (cil.whitePos e).val)
      (whiteEdgeOrder cil wIdx) (whiteEdgeOrder_symm_lt_iff cil wIdx) m (dimerChain R)
    have hcrossB : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then (∑ e₁ : IncidentBlack Γ (bIdx i), m e₁.1) *
          (∑ e₂ : IncidentBlack Γ (bIdx j), dimerChain R e₂.1) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [hmB (bIdx i), dimerChain_sum_black, mul_one]
    have hcrossW : (∑ i : Fin n, ∑ j : Fin n,
        if i < j then (∑ e₁ : IncidentWhite Γ (wIdx i), m e₁.1) *
          (∑ e₂ : IncidentWhite Γ (wIdx j), dimerChain R e₂.1) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [hmW (wIdx i), dimerChain_sum_white, mul_one]
    rw [hB, hW, hcrossB, hcrossW]
    have hraw : (∑ b : Γ.B, ∑ x : IncidentBlack Γ b, ∑ y : IncidentBlack Γ b,
          if (cil.blackPos x.1).val < (cil.blackPos y.1).val
          then m x.1 * dimerChain R y.1 else 0) +
        (∑ w : Γ.W, ∑ x : IncidentWhite Γ w, ∑ y : IncidentWhite Γ w,
          if (cil.whitePos x.1).val < (cil.whitePos y.1).val
          then m x.1 * dimerChain R y.1 else 0) =
        rawIntersectionForm cil (dimerChain R) m := by
      rw [rawIntersectionForm_eq_pos]
      congr 1
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          split_ifs <;> simp [mul_comm]
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
          split_ifs <;> simp [mul_comm]
    set C := ∑ i : Fin n, ∑ j : Fin n, if i < j then (1 : ZMod 2) else 0
    have hC : C + C = 0 := CharTwo.add_self_eq_zero C
    have hadd : ∀ a b c : ZMod 2, a + (b + C) + (c + C) = a + ((b + c) + (C + C)) := by
      intro a b c; ring
    rw [hadd, hraw, rawIntersectionForm_ciliation_dimer_left_of_sum_one R m hmB hmW, hC, add_zero,
      add_zero, permSignZ2_liftBlowup_matchingPerm, hN, one_mul]
    have hM' : orderedInversionForm cil bIdx wIdx m =
        permSignZ2 (M.matchingPerm bIdx wIdx) + (M.totalInversions cil : ZMod 2) := by
      rw [← hM, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [hM']

/-- Exact unit sign factorization for a rank-`N` blowup matching `M` relative to `R.liftBlowup N`
(Eqs. (663)–(685) & (821) of `main.tex`):
`(M.matchingPerm bIdx wIdx).sign * ((R.liftBlowup N).matchingPerm bIdx wIdx).sign =
M.blowupSignUnits R.ciliation * (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val`. -/
theorem permSign_blowupMatching_eq {n N : ℕ} (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    (M.matchingPerm bIdx wIdx).sign * ((R.liftBlowup N).matchingPerm bIdx wIdx).sign =
      M.blowupSignUnits R.ciliation *
        (-1 : ℤˣ) ^ (invQuadForm R.ciliation (blowupDiffCycle M R)).val := by
  have hinv := invQuadForm_blowup_diff bIdx wIdx M R
  have hsum : permSignZ2 (M.matchingPerm bIdx wIdx) +
      permSignZ2 ((R.liftBlowup N).matchingPerm bIdx wIdx) =
      (M.totalInversions R.ciliation : ZMod 2) + invQuadForm R.ciliation (blowupDiffCycle M R) := by
    rw [hinv]; ring_nf; simp [zmod2_two_eq_zero']
  rw [units_sign_eq_neg_one_pow, units_sign_eq_neg_one_pow, neg_one_pow_zmod2_add, hsum,
    ← neg_one_pow_zmod2_add, ← neg_one_pow_nat_eq_zmod2, M.blowupSignUnits_eq_neg_one_pow]

end BlowupMatchingParity

end Papers.arxiv_2408_12066
end
