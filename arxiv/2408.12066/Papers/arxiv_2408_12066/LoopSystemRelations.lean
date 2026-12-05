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
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Ring
import TauCeti.Data.Fin.Basic
import TauCeti.GroupTheory.Perm.Basic

/-!
# Face Boundary Parity Identity for `invQuadForm`

Formalizes the combinatorial face-boundary parity law for the loop-system quadratic form
`invQuadForm` in Section II.B (`\label{sec:geometric_setup}`, lines 366–405, Eq. (16), Fig.
`\ref{fig:vectorFieldKasteleyn}`) of Sri Tata, *Rank-$N$ Dimer Models on Surfaces*
(`arXiv:2408.12066v1`):

1. **General ciliation face-boundary law (`invQuadForm_faceBoundaryCycle`)**: for any face
   `f : Γ.Face` of combinatorial degree `2k_f` (`k_f = (faceOrbitEdges Γ f).card`) and any
   ciliation `cil : Ciliation Γ`, `invQuadForm cil (faceBoundaryCycle Γ f)` plus the ciliation
   pointer indicators around `f` equals `k_f + 1 (mod 2)`.
2. **Reference positive ciliation specialization (`invQuadForm_ciliation_faceBoundary`)**: under
   the positive ciliation `R.ciliation` of a reference dimer cover `R`, the pointer indicators at
   black and white endpoints cancel identically, yielding
   `invQuadForm R.ciliation (faceBoundaryCycle Γ f) = (k_f + 1 : ZMod 2)`, matching the Kasteleyn
   face condition (`+1` for degree `2 mod 4`, `-1` for degree `0 mod 4`).

## Main declarations

- `Papers.arxiv_2408_12066.invQuadForm_faceBoundaryCycle`
- `Papers.arxiv_2408_12066.invQuadForm_ciliation_faceBoundary`

## Source correspondence

- `main.tex`, `arXiv:2408.12066v1`, Section II.B
  (`\label{sec:geometric_setup}`, lines 366–405, Eq. (16)) and
  Fig. `\ref{fig:vectorFieldKasteleyn}`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv Equiv.Perm TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma mk_face_rotW_eq_rotB_inv (Γ : BipartiteRibbonGraph.{u}) (e : Γ.E) :
    (Quotient.mk'' (Γ.rotW e) : Γ.Face) = Quotient.mk'' (Γ.rotB⁻¹ e) :=
  Quotient.sound ⟨1, by rw [zpow_one, Γ.facePerm_def, mul_inv_rev, Perm.mul_apply]; simp⟩

private lemma mk_face_facePerm_inv (Γ : BipartiteRibbonGraph.{u}) (e : Γ.E) :
    (Quotient.mk'' (Γ.facePerm⁻¹ e) : Γ.Face) = Quotient.mk'' e :=
  Quotient.sound ⟨1, by simp⟩

private noncomputable def sortSubEquiv {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) : Fin k ≃ α := by
  classical
  let S := Finset.univ.image key
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  exact (S.orderIsoOfFin hS).toEquiv.trans (Equiv.ofBijective
    (fun a ↦ (⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩ : S))
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩).symm

private lemma sortSubEquiv_strictMono {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) :
    StrictMono (key ∘ sortSubEquiv hcard key hinj) := by
  classical
  intro r₁ r₂ hr; dsimp [sortSubEquiv]
  set S := Finset.univ.image key
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, hcard]
  let ke : α ≃ S := Equiv.ofBijective
    (fun a ↦ ⟨key a, Finset.mem_image_of_mem key (Finset.mem_univ a)⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
      fun y ↦ let ⟨a, _, ha⟩ := Finset.mem_image.mp y.2; ⟨a, Subtype.ext ha⟩⟩
  have hv : ∀ y : S, key (ke.symm y) = y.1 := fun y ↦ congrArg Subtype.val (ke.apply_symm_apply y)
  change key (ke.symm _) < key (ke.symm _); rw [hv, hv]; exact (S.orderIsoOfFin hS).strictMono hr

private lemma sortSubEquiv_symm_lt_iff {α β : Type*} [Fintype α] [LinearOrder β] {k : ℕ}
    (hcard : Fintype.card α = k) (key : α → β) (hinj : Function.Injective key) (x y : α) :
    (sortSubEquiv hcard key hinj).symm x < (sortSubEquiv hcard key hinj).symm y ↔
      key x < key y := by
  have hm := sortSubEquiv_strictMono hcard key hinj
  simpa [Function.comp_apply] using
    (hm.lt_iff_lt (a := (sortSubEquiv hcard key hinj).symm x)
      (b := (sortSubEquiv hcard key hinj).symm y)).symm

private lemma permSignZ2_eq_card_pairs {α β : Type*} [Fintype α] {k : ℕ}
    (hcard : Fintype.card α = k) (e₁ e₂ : Fin k ≃ α) (key₁ key₂ : α → β) [LinearOrder β]
    (h₁ : ∀ x y : α, e₁.symm x < e₁.symm y ↔ key₁ x < key₁ y)
    (h₂ : ∀ x y : α, e₂.symm x < e₂.symm y ↔ key₂ x < key₂ y) :
    permSignZ2 (e₁.trans e₂.symm) =
      ((Finset.univ.filter fun p : α × α ↦ key₁ p.1 < key₁ p.2 ∧ key₂ p.2 < key₂ p.1).card :
        ZMod 2) := by
  classical
  have _ : Fin k ≃ α := e₁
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

private lemma cyclePowerEquiv_perm_finRotate {α : Type*} [Fintype α] (σ : Perm α) (x₀ : α)
    (hcyc : ∀ x y : α, σ.SameCycle x y) :
    let hper : Function.minimalPeriod σ x₀ = Fintype.card α := by
      rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ (hcyc x₀),
        Nat.card_eq_fintype_card]
    let hinj : Function.Injective (fun k : Fin (Fintype.card α) ↦ (σ ^ k.val) x₀) := by
      intro i j hij; ext
      have hi : i.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := by
        simp [Set.mem_Iio, hper]
      have hj : j.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := by
        simp [Set.mem_Iio, hper]
      exact Function.iterate_injOn_Iio_minimalPeriod hi hj (by simpa [Equiv.Perm.coe_pow] using hij)
    let e : Fin (Fintype.card α) ≃ α :=
      Equiv.ofBijective _
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩)
    e.trans (σ.trans e.symm) = finRotate (Fintype.card α) := by
  intro hper hinj e
  have hpow : (σ ^ Fintype.card α) x₀ = x₀ := by
    rw [← hper, Equiv.Perm.coe_pow]
    exact Function.isPeriodicPt_minimalPeriod σ x₀
  ext k : 1
  refine e.injective ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  change σ ((σ ^ k.val) x₀) = (σ ^ (finRotate (Fintype.card α) k).val) x₀
  revert k hpow
  generalize Fintype.card α = n
  intro hpow k
  rcases n with _ | m
  · exact k.elim0
  · rw [Fin.coe_finRotate_eq_ite]
    split_ifs with hk
    · rw [← Equiv.Perm.mul_apply, ← pow_succ', hk, hpow, pow_zero, Perm.one_apply]
    · rw [← Equiv.Perm.mul_apply, ← pow_succ']

private lemma permSignZ2_of_isCycle {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (σ : Perm α) (hcyc : ∀ x y : α, σ.SameCycle x y) :
    permSignZ2 σ = ((Fintype.card α + 1 : ℕ) : ZMod 2) := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let hper : Function.minimalPeriod σ x₀ = Fintype.card α := by
    rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle σ (hcyc x₀),
      Nat.card_eq_fintype_card]
  let hinj : Function.Injective (fun k : Fin (Fintype.card α) ↦ (σ ^ k.val) x₀) := by
    intro i j hij; ext
    have hi : i.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := by
      simp [Set.mem_Iio, hper]
    have hj : j.val ∈ Set.Iio (Function.minimalPeriod σ x₀) := by
      simp [Set.mem_Iio, hper]
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj (by simpa [Equiv.Perm.coe_pow] using hij)
  let e : Fin (Fintype.card α) ≃ α :=
    Equiv.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, Fintype.card_fin _⟩)
  have hconj : e.trans (σ.trans e.symm) = finRotate (Fintype.card α) :=
    cyclePowerEquiv_perm_finRotate σ x₀ hcyc
  have heq : permSignZ2 σ = permSignZ2 (finRotate (Fintype.card α)) := by
    rw [← hconj]
    have hc : e.trans (σ.trans e.symm) = e.symm.permCongr σ := by ext k; simp
    rw [hc, permSignZ2_permCongr]
  rw [heq, permSignZ2_def, sign_finRotate]
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  have hparity : (Fintype.card α - 1 : ℕ) % 2 = (Fintype.card α + 1 : ℕ) % 2 := by omega
  rcases Nat.even_or_odd (Fintype.card α - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hev : Even (Fintype.card α - 1) := ⟨m, hm⟩
    rw [hev.neg_one_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← ZMod.natCast_mod,
      ← hparity, ZMod.natCast_mod, hm, ← two_mul]
    push_cast; simp [zmod2_two_eq_zero]
  · have hod : Odd (Fintype.card α - 1) := ⟨m, hm⟩
    rw [hod.neg_one_pow]
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), ← ZMod.natCast_mod, ← hparity,
      ZMod.natCast_mod, hm]
    push_cast; simp [zmod2_two_eq_zero]

private lemma cycleOrder_finRotate' {d : ℕ} {α β : Type*} (f : α → β) (σ : Perm β)
    (ord : Fin d ≃ α) (hd : 0 < d) (hord : ∀ k : Fin d, f (ord k) = (σ ^ k.val) (f (ord ⟨0, hd⟩)))
    (hpow : (σ ^ d) (f (ord ⟨0, hd⟩)) = f (ord ⟨0, hd⟩)) (k : Fin d) :
    f (ord (finRotate d k)) = σ (f (ord k)) := by
  rcases d with _ | m; · cases hd
  rw [hord (finRotate (m + 1) k), Fin.coe_finRotate_eq_ite]; split_ifs with hk
  · have hk' : (σ ^ (k.val + 1)) (f (ord ⟨0, hd⟩)) = (σ ^ (m + 1)) (f (ord ⟨0, hd⟩)) := by rw [hk]
    rw [pow_zero, Perm.one_apply, ← hpow, ← hk', pow_succ', Perm.mul_apply, ← hord]
  · rw [pow_succ', Perm.mul_apply, ← hord]

end Helpers

/-! ### 1. Face Boundary Parity Identity (`invQuadForm` on `faceBoundaryCycle`) -/

section FaceBoundaryParity

variable {Γ : BipartiteRibbonGraph.{u}}

private lemma vertex_orbit_finset_sum {d : ℕ} (hd : 0 < d) (P : Finset (Fin d)) :
    (if (⟨0, hd⟩ : Fin d) ∈ P then (P.card - 1 : ZMod 2) else 0) +
      (∑ p ∈ P, ∑ q ∈ P, if p < (finRotate d).symm q then (1 : ZMod 2) else 0) =
    (∑ p ∈ P, ∑ q ∈ P, if p < q then (1 : ZMod 2) else 0) +
      (if (⟨0, hd⟩ : Fin d) ∈ P then (1 : ZMod 2) else 0) +
      ∑ q ∈ P, if (finRotate d).symm q ∈ P then (1 : ZMod 2) else 0 := by
  classical
  rcases d with _ | m
  · cases hd
  have hzero_eq : (⟨0, hd⟩ : Fin (m + 1)) = 0 := rfl
  rw [hzero_eq]
  have hq_nz : ∀ q : Fin (m + 1), q ≠ 0 →
      (∑ p ∈ P, if p < (finRotate (m + 1)).symm q then (1 : ZMod 2) else 0) =
      (∑ p ∈ P, if p < q then (1 : ZMod 2) else 0) +
        (if (finRotate (m + 1)).symm q ∈ P then (1 : ZMod 2) else 0) := by
    intro q hq
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hq
    subst hj
    rw [Fin.finRotate_symm_succ]
    have hsum : ∀ p : Fin (m + 1),
        (if p < j.castSucc then (1 : ZMod 2) else 0) +
        (if p = j.castSucc then (1 : ZMod 2) else 0) =
        if p < j.succ then (1 : ZMod 2) else 0 := fun p ↦ by
      simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | decide
    have hsplit := Finset.sum_congr rfl fun p (_ : p ∈ P) ↦ hsum p
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsplit
    rw [← hsplit, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsum_nz : ∀ S : Finset (Fin (m + 1)), 0 ∉ S →
      (∑ q ∈ S, ∑ p ∈ P, if p < (finRotate (m + 1)).symm q then (1 : ZMod 2) else 0) =
      (∑ q ∈ S, ∑ p ∈ P, if p < q then (1 : ZMod 2) else 0) +
        ∑ q ∈ S, if (finRotate (m + 1)).symm q ∈ P then (1 : ZMod 2) else 0 := by
    intro S h0
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q hq ↦ hq_nz q (fun h ↦ h0 (h ▸ hq))
  rw [Finset.sum_comm (f := fun p q ↦ if p < (finRotate (m + 1)).symm q then (1 : ZMod 2) else 0),
    Finset.sum_comm (f := fun p q ↦ if p < q then (1 : ZMod 2) else 0)]
  by_cases h0 : (0 : Fin (m + 1)) ∈ P
  · simp only [h0, ↓reduceIte]
    rw [← Finset.add_sum_erase P
          (fun q ↦ ∑ p ∈ P, if p < (finRotate (m + 1)).symm q then (1 : ZMod 2) else 0) h0,
      ← Finset.add_sum_erase P (fun q ↦ ∑ p ∈ P, if p < q then (1 : ZMod 2) else 0) h0,
      ← Finset.add_sum_erase P (fun q ↦ if (finRotate (m + 1)).symm q ∈ P then 1 else 0) h0,
      hsum_nz _ (Finset.notMem_erase 0 P)]
    have h0q : (∑ p ∈ P, if p < (0 : Fin (m + 1)) then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by simp
    have hrot0 : (∑ p ∈ P, if p < (finRotate (m + 1)).symm 0 then (1 : ZMod 2) else 0) =
        (P.card : ZMod 2) + if (finRotate (m + 1)).symm 0 ∈ P then (1 : ZMod 2) else 0 := by
      rw [Fin.finRotate_symm_zero]
      have hp_eq : ∀ p : Fin (m + 1),
          (if p < Fin.last m then (1 : ZMod 2) else 0) +
          (if p = Fin.last m then (1 : ZMod 2) else 0) = 1 := fun p ↦ by
        simp only [Fin.lt_def, Fin.ext_iff, Fin.val_last]
        split_ifs <;> first | omega | decide
      have htot := Finset.sum_congr rfl fun p (_ : p ∈ P) ↦ hp_eq p
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_ite_eq'] at htot
      rw [← htot, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hcard_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨0, h0⟩
    have hsub1 : ((P.card : ZMod 2) - 1) + (P.card : ZMod 2) = 1 := by
      have h1 : (P.card : ZMod 2) + (P.card : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
      rw [sub_eq_add_neg, add_assoc, add_comm (-1 : ZMod 2), ← add_assoc, h1, zero_add]
      decide
    rw [h0q, hrot0, zero_add]
    calc
      ((P.card : ZMod 2) - 1) + ((↑P.card + if (finRotate (m + 1)).symm 0 ∈ P then (1 : ZMod 2)
            else 0) + ((∑ x ∈ P.erase 0, ∑ p ∈ P, if p < x then (1 : ZMod 2) else 0) +
            ∑ x ∈ P.erase 0, if (finRotate (m + 1)).symm x ∈ P then (1 : ZMod 2) else 0))
        = ((P.card : ZMod 2) - 1 + (P.card : ZMod 2)) +
            (∑ x ∈ P.erase 0, ∑ p ∈ P, if p < x then (1 : ZMod 2) else 0) +
            ((if (finRotate (m + 1)).symm 0 ∈ P then (1 : ZMod 2) else 0) +
            ∑ x ∈ P.erase 0, if (finRotate (m + 1)).symm x ∈ P then (1 : ZMod 2) else 0) := by
          ring
      _ = (∑ x ∈ P.erase 0, ∑ p ∈ P, if p < x then (1 : ZMod 2) else 0) + 1 +
            ((if (finRotate (m + 1)).symm 0 ∈ P then (1 : ZMod 2) else 0) +
            ∑ x ∈ P.erase 0, if (finRotate (m + 1)).symm x ∈ P then (1 : ZMod 2) else 0) := by
          rw [hsub1]; ring
  · simp only [h0, ↓reduceIte, zero_add, add_zero, hsum_nz _ h0]

private lemma vertex_orbit_rot_inversions :
    ∀ {d : ℕ} (hd : 0 < d) (P : Finset (Fin d)),
      (∑ p ∈ P, ∑ q ∈ P,
        if (finRotate d).symm p < (finRotate d).symm q ∧ q < p then (1 : ZMod 2) else 0) =
      if (⟨0, hd⟩ : Fin d) ∈ P then ((P.card - 1 : ℕ) : ZMod 2) else 0
  | 0, hd, _ => by cases hd
  | m + 1, hd, P => by
    classical
    have h0eq : (⟨0, hd⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0eq]
    have hinv : ∀ p q : Fin (m + 1),
        ((finRotate (m + 1)).symm p < (finRotate (m + 1)).symm q ∧ q < p) ↔
          (q = 0 ∧ p ≠ 0) := fun p q ↦ by
      by_cases hq0 : q = 0
      · subst hq0
        simp only [true_and, ne_eq]
        by_cases hp0 : p = 0
        · subst hp0; simp
        · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hp0
          subst hj
          rw [Fin.finRotate_symm_zero, Fin.finRotate_symm_succ, Fin.lt_def, Fin.lt_def]
          simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.ext_iff]
          omega
      · obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hq0
        subst hj
        rw [Fin.finRotate_symm_succ]
        by_cases hp0 : p = 0
        · subst hp0
          rw [Fin.finRotate_symm_zero, Fin.lt_def, Fin.lt_def]
          simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, Fin.ext_iff]
          omega
        · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.mpr hp0
          subst hi
          rw [Fin.finRotate_symm_succ]
          constructor
          · rintro ⟨h1, h2⟩
            rw [Fin.castSucc_lt_castSucc_iff] at h1
            rw [Fin.succ_lt_succ_iff] at h2
            exact absurd h1 (lt_asymm h2)
          · rintro ⟨h, _⟩
            exact absurd h (Fin.succ_ne_zero j)
    simp_rw [hinv]
    by_cases hin : (0 : Fin (m + 1)) ∈ P
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hin h), Finset.sum_comm]
      rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun q _ hq ↦ Finset.sum_eq_zero fun p _ ↦ by
          simp [hq]) (fun h ↦ absurd hin h)]
      have hcnt : (∑ p ∈ P, if (0 : Fin (m + 1)) = 0 ∧ p ≠ 0
          then (1 : ZMod 2) else 0) = ((P.erase 0).card : ZMod 2) := by
        simp_rw [true_and]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp [Finset.mem_erase, and_comm]
      rw [hcnt, Finset.card_erase_of_mem hin]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hin)]
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q hq ↦
        ite_eq_right_iff.mpr fun ⟨hq0, _⟩ ↦ absurd (hq0 ▸ hq) hin

private lemma sum_fiber_pairs_lt {V : Type u} [Fintype V] [DecidableEq V] {nV : ℕ}
    (endMap : Γ.E → V) (vIdx : Fin nV ≃ V) {deg : V → ℕ}
    (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v})
    (pos : Γ.E → ℕ) (hpos : ∀ {e v} (h : endMap e = v), ((ord v).symm ⟨e, h⟩).val = pos e)
    (gOrd : Fin (Fintype.card Γ.E) ≃ Γ.E)
    (hgOrd : ∀ e₁ e₂, gOrd.symm e₁ < gOrd.symm e₂ ↔
      vIdx.symm (endMap e₁) < vIdx.symm (endMap e₂) ∨ (endMap e₁ = endMap e₂ ∧ pos e₁ < pos e₂))
    (A : Finset Γ.E) (τ : Γ.E → Γ.E) (hτ_end : ∀ e, endMap (τ e) = endMap e) :
    (∑ a₁ ∈ A, ∑ a₂ ∈ A, if gOrd.symm a₁ < gOrd.symm (τ a₂) then (1 : ZMod 2) else 0) =
      (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
      ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
          if (p : Fin (deg v)).val < pos (τ (ord v q).1) then (1 : ZMod 2) else 0 := by
  classical
  have hA_eq : ∀ f : Γ.E → ZMod 2, (∑ a ∈ A, f a) =
      ∑ i : Fin nV, ∑ a ∈ A.filter (fun e ↦ endMap e = vIdx i), f a := fun f ↦ by
    rw [← Finset.sum_fiberwise A endMap f,
      ← vIdx.sum_comp (fun v ↦ ∑ a ∈ A.filter (fun e ↦ endMap e = v), f a)]
  rw [hA_eq]
  simp_rw [fun a₁ ↦ hA_eq (fun a₂ ↦ if gOrd.symm a₁ < gOrd.symm (τ a₂) then 1 else 0)]
  have hswap_inner : ∀ i : Fin nV,
      (∑ a₁ ∈ A.filter (fun e ↦ endMap e = vIdx i),
       ∑ j : Fin nV, ∑ a₂ ∈ A.filter (fun e ↦ endMap e = vIdx j),
        if gOrd.symm a₁ < gOrd.symm (τ a₂) then (1 : ZMod 2) else 0) =
      ∑ j : Fin nV, ∑ a₁ ∈ A.filter (fun e ↦ endMap e = vIdx i),
       ∑ a₂ ∈ A.filter (fun e ↦ endMap e = vIdx j),
        if gOrd.symm a₁ < gOrd.symm (τ a₂) then (1 : ZMod 2) else 0 := fun i ↦
    Finset.sum_comm
  simp_rw [hswap_inner]
  have hij : ∀ i j : Fin nV,
      (∑ a₁ ∈ A.filter (fun e ↦ endMap e = vIdx i),
       ∑ a₂ ∈ A.filter (fun e ↦ endMap e = vIdx j),
        if gOrd.symm a₁ < gOrd.symm (τ a₂) then (1 : ZMod 2) else 0) =
      (if i < j then
        ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
        ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
      (if i = j then
        ∑ p ∈ Finset.univ.filter (fun p : Fin (deg (vIdx i)) ↦ (ord (vIdx i) p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg (vIdx i)) ↦ (ord (vIdx i) q).1 ∈ A),
          if p.val < pos (τ (ord (vIdx i) q).1) then (1 : ZMod 2) else 0 else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij_lt | rfl | hij_gt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij_lt h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij_lt.ne), add_zero]
      have hsum1 : (∑ a₁ ∈ A.filter (fun e ↦ endMap e = vIdx i),
          ∑ a₂ ∈ A.filter (fun e ↦ endMap e = vIdx j),
            if gOrd.symm a₁ < gOrd.symm (τ a₂) then (1 : ZMod 2) else 0) =
          ∑ _ ∈ A.filter (fun e ↦ endMap e = vIdx i),
          ∑ _ ∈ A.filter (fun e ↦ endMap e = vIdx j), (1 : ZMod 2) := by
        refine Finset.sum_congr rfl fun a₁ ha₁ ↦ Finset.sum_congr rfl fun a₂ ha₂ ↦ ?_
        have hlt := (hgOrd a₁ (τ a₂)).mpr (Or.inl (by
          rw [(Finset.mem_filter.mp ha₁).2, hτ_end a₂, (Finset.mem_filter.mp ha₂).2,
            vIdx.symm_apply_apply, vIdx.symm_apply_apply]; exact hij_lt))
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
      rw [hsum1]; simp [Finset.sum_const, nsmul_eq_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_irrefl i)), zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      let P := Finset.univ.filter (fun p : Fin (deg (vIdx i)) ↦ (ord (vIdx i) p).1 ∈ A)
      have hsub : ∀ f : Γ.E → ZMod 2,
          (∑ a ∈ A.filter (fun e ↦ endMap e = vIdx i), f a) = ∑ p ∈ P, f (ord (vIdx i) p).1 :=
        fun f ↦ Finset.sum_bij (fun a ha ↦ (ord (vIdx i)).symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp ha).1⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val ((ord (vIdx i)).symm.injective h))
          (fun p hp ↦ ⟨(ord (vIdx i) p).1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hp).2, (ord (vIdx i) p).2⟩, by simp⟩)
          (fun _ _ ↦ by simp)
      rw [hsub]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hsub]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h1 : endMap (ord (vIdx i) p).1 = endMap (τ (ord (vIdx i) q).1) :=
        (ord (vIdx i) p).2.trans ((ord (vIdx i) q).2.symm.trans (hτ_end _).symm)
      have hp1 : pos (ord (vIdx i) p).1 = p.val := by
        rw [← hpos (ord (vIdx i) p).2, Equiv.symm_apply_apply]
      have hiff : gOrd.symm (ord (vIdx i) p).1 < gOrd.symm (τ (ord (vIdx i) q).1) ↔
          p.val < pos (τ (ord (vIdx i) q).1) := by
        rw [hgOrd]; simp [h1, hp1]
      simp only [hiff]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (lt_asymm hij_gt)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hij_gt.ne'), add_zero]
      refine Finset.sum_eq_zero fun a₁ ha₁ ↦ Finset.sum_eq_zero fun a₂ ha₂ ↦ ?_
      rw [ite_eq_right_iff]; intro hlt; exfalso
      have h1 := (Finset.mem_filter.mp ha₁).2
      have h2 := (Finset.mem_filter.mp ha₂).2
      rcases (hgOrd a₁ (τ a₂)).mp hlt with hl | ⟨heq, _⟩
      · rw [h1, hτ_end a₂, h2, vIdx.symm_apply_apply, vIdx.symm_apply_apply] at hl
        exact absurd hl (lt_asymm hij_gt)
      · exact hij_gt.ne' (vIdx.injective (h1.symm.trans (heq.trans ((hτ_end a₂).trans h2))))
  simp_rw [hij, Finset.sum_add_distrib]
  congr 1
  rw [← vIdx.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma single_color_vertex_orbit {V : Type u} [Fintype V]
    {nV k : ℕ} (endMap : Γ.E → V) (vIdx : Fin nV ≃ V)
    {deg : V → ℕ} (hd : ∀ v, 0 < deg v)
    (first : ∀ v, {e : Γ.E // endMap e = v})
    (ord : ∀ v, Fin (deg v) ≃ {e : Γ.E // endMap e = v})
    (σ : Perm Γ.E) (hσ_end : ∀ e, endMap (σ e) = endMap e)
    (hord : ∀ v (i : Fin (deg v)), (ord v i).1 = (σ ^ i.val) (first v).1)
    (hpow : ∀ v, (σ ^ deg v) (first v).1 = (first v).1)
    (pos : Γ.E → ℕ) (hpos : ∀ {e v} (h : endMap e = v), ((ord v).symm ⟨e, h⟩).val = pos e)
    (gOrd : Fin (Fintype.card Γ.E) ≃ Γ.E)
    (hgOrd : ∀ e₁ e₂, gOrd.symm e₁ < gOrd.symm e₂ ↔
      vIdx.symm (endMap e₁) < vIdx.symm (endMap e₂) ∨ (endMap e₁ = endMap e₂ ∧ pos e₁ < pos e₂))
    (A B : Finset Γ.E) (hA : A.card = k) (hB : ∀ e : Γ.E, e ∈ B ↔ σ e ∈ A) :
    let A_sub := {e : Γ.E // e ∈ A}
    let B_sub := {e : Γ.E // e ∈ B}
    let φ : B_sub ≃ A_sub :=
      { toFun := fun e ↦ ⟨σ e.1, (hB e.1).mp e.2⟩
        invFun := fun a ↦ ⟨σ⁻¹ a.1, (hB _).mpr (by simp [a.2])⟩
        left_inv := fun e ↦ Subtype.ext (σ.symm_apply_apply e.1)
        right_inv := fun a ↦ Subtype.ext (σ.apply_symm_apply a.1) }
    let hcardA : Fintype.card A_sub = k := by simpa [A_sub] using hA
    let hcardB : Fintype.card B_sub = k := (Fintype.card_congr φ).trans hcardA
    let ord_A : Fin k ≃ A_sub := sortSubEquiv hcardA (fun a ↦ gOrd.symm a.1)
      (fun _ _ h ↦ Subtype.ext (gOrd.symm.injective h))
    let ord_B : Fin k ≃ B_sub := sortSubEquiv hcardB (fun b ↦ gOrd.symm b.1)
      (fun _ _ h ↦ Subtype.ext (gOrd.symm.injective h))
    let ρ : Perm (Fin k) := ord_B.trans (φ.trans ord_A.symm)
    let T := ∑ e₁ ∈ A, ∑ e₂ ∈ B, if gOrd.symm e₁ < gOrd.symm e₂ then (1 : ZMod 2) else 0
    permSignZ2 ρ + T =
      (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0) +
        (∑ v : V, if (first v).1 ∈ A then (1 : ZMod 2) else 0) +
        ∑ a ∈ A, if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
  classical
  intro A_sub B_sub φ hcardA hcardB ord_A ord_B ρ T
  have hord_A : ∀ x y : A_sub, ord_A.symm x < ord_A.symm y ↔ gOrd.symm x.1 < gOrd.symm y.1 :=
    sortSubEquiv_symm_lt_iff hcardA _ _
  have hord_B : ∀ x y : B_sub, ord_B.symm x < ord_B.symm y ↔ gOrd.symm x.1 < gOrd.symm y.1 :=
    sortSubEquiv_symm_lt_iff hcardB _ _
  let ord'_A : Fin k ≃ B_sub := ord_A.trans φ.symm
  have hord'_A : ∀ x y : B_sub,
      ord'_A.symm x < ord'_A.symm y ↔ gOrd.symm (σ x.1) < gOrd.symm (σ y.1) := fun x y ↦
    hord_A (φ x) (φ y)
  have hR_pairs : permSignZ2 ρ =
      ((Finset.univ.filter fun p : B_sub × B_sub ↦
        gOrd.symm p.1.1 < gOrd.symm p.2.1 ∧ gOrd.symm (σ p.2.1) < gOrd.symm (σ p.1.1)).card :
        ZMod 2) :=
    permSignZ2_eq_card_pairs hcardB ord_B ord'_A _ _ hord_B hord'_A
  have hσ_inv_end : ∀ e, endMap (σ⁻¹ e) = endMap e := fun e ↦ by
    have := hσ_end (σ⁻¹ e)
    simpa using this.symm
  have hpos_rot : ∀ {e v} (h : endMap e = v),
      pos (σ⁻¹ e) = ((finRotate (deg v)).symm ((ord v).symm ⟨e, h⟩)).val := fun {e v} h ↦ by
    have hinv_end : endMap (σ⁻¹ e) = v := (hσ_inv_end e).trans h
    have hstep := cycleOrder_finRotate' (σ := σ) Subtype.val (ord v) (hd v)
      (fun k ↦ by simpa [hord v ⟨0, hd v⟩] using hord v k)
      (by simpa [hord v ⟨0, hd v⟩] using hpow v)
    have hact : (ord v ((finRotate (deg v)).symm ((ord v).symm ⟨e, h⟩))).1 = σ⁻¹ e := by
      have hs := hstep ((finRotate (deg v)).symm ((ord v).symm ⟨e, h⟩))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hs
      exact σ.injective (hs.symm.trans (σ.apply_symm_apply e).symm)
    have hord_eq : (ord v).symm ⟨σ⁻¹ e, hinv_end⟩ =
        (finRotate (deg v)).symm ((ord v).symm ⟨e, h⟩) :=
      (ord v).injective (by rw [Equiv.apply_symm_apply]; exact Subtype.ext hact.symm)
    rw [← hpos hinv_end, hord_eq]
  have hR_sum : permSignZ2 ρ =
      ∑ v : V, if (first v).1 ∈ A then
        (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0 := by
    rw [hR_pairs, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter,
      Fintype.sum_prod_type]
    have hbijA : (∑ x : B_sub, ∑ y : B_sub,
        if gOrd.symm x.1 < gOrd.symm y.1 ∧ gOrd.symm (σ y.1) < gOrd.symm (σ x.1)
        then (1 : ZMod 2) else 0) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A,
          if gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ a₂) ∧ gOrd.symm a₂ < gOrd.symm a₁
          then (1 : ZMod 2) else 0 := by
      have h1 : ∀ g : Γ.E → ZMod 2, (∑ x : B_sub, g (φ x).1) = ∑ a ∈ A, g a := fun g ↦ by
        rw [Fintype.sum_equiv φ (fun x ↦ g (φ x).1) (fun a ↦ g a.1) (fun _ ↦ rfl)]
        exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hlhs : (∑ x : B_sub, ∑ y : B_sub,
          if gOrd.symm x.1 < gOrd.symm y.1 ∧ gOrd.symm (σ y.1) < gOrd.symm (σ x.1)
          then (1 : ZMod 2) else 0) =
          ∑ x : B_sub, ∑ y : B_sub,
            if gOrd.symm (σ⁻¹ (φ x).1) < gOrd.symm (σ⁻¹ (φ y).1) ∧
                gOrd.symm (φ y).1 < gOrd.symm (φ x).1 then (1 : ZMod 2) else 0 :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          simp [φ]
      rw [hlhs, h1 (fun a₁ ↦ ∑ y : B_sub,
        if gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ (φ y).1) ∧
            gOrd.symm (φ y).1 < gOrd.symm a₁ then (1 : ZMod 2) else 0)]
      exact Finset.sum_congr rfl fun a₁ _ ↦ h1 fun a₂ ↦
        if gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ a₂) ∧ gOrd.symm a₂ < gOrd.symm a₁
        then (1 : ZMod 2) else 0
    rw [hbijA]
    have hsame : ∀ a₁ a₂ : Γ.E,
        (if gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ a₂) ∧ gOrd.symm a₂ < gOrd.symm a₁
         then (1 : ZMod 2) else 0) =
        ∑ v : V, if endMap a₁ = v ∧ endMap a₂ = v ∧
            pos (σ⁻¹ a₁) < pos (σ⁻¹ a₂) ∧ pos a₂ < pos a₁ then (1 : ZMod 2) else 0 := by
      intro a₁ a₂
      by_cases he : endMap a₁ = endMap a₂
      · let v₀ := endMap a₁
        rw [Finset.sum_eq_single v₀
          (fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hw)
          (fun hn ↦ absurd (Finset.mem_univ _) hn)]
        have heq_iff : (gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ a₂) ∧ gOrd.symm a₂ < gOrd.symm a₁) ↔
            (endMap a₁ = v₀ ∧ endMap a₂ = v₀ ∧
              pos (σ⁻¹ a₁) < pos (σ⁻¹ a₂) ∧ pos a₂ < pos a₁) := by
          rw [hgOrd (σ⁻¹ a₁) (σ⁻¹ a₂), hgOrd a₂ a₁, hσ_inv_end a₁, hσ_inv_end a₂, he]
          simp [v₀, he]
        simp only [heq_iff]
      · have hne1 : ¬ (gOrd.symm (σ⁻¹ a₁) < gOrd.symm (σ⁻¹ a₂) ∧ gOrd.symm a₂ < gOrd.symm a₁) := by
          rintro ⟨h1, h2⟩
          rcases (hgOrd (σ⁻¹ a₁) (σ⁻¹ a₂)).mp h1 with hlt1 | ⟨heq, _⟩
          · rw [hσ_inv_end a₁, hσ_inv_end a₂] at hlt1
            rcases (hgOrd a₂ a₁).mp h2 with hlt2 | ⟨heq', _⟩
            · exact asymm hlt1 hlt2
            · exact he heq'.symm
          · exact he ((hσ_inv_end a₁).symm.trans (heq.trans (hσ_inv_end a₂)))
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1)]
        exact (Finset.sum_eq_zero fun v _ ↦ ite_eq_right_iff.mpr fun ⟨h1, h2, _⟩ ↦
          absurd (h1.trans h2.symm) he).symm
    simp_rw [hsame]
    simp_rw [Finset.sum_comm (s := A) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let Av := A.filter fun e ↦ endMap e = v
    have hAv : (∑ a₁ ∈ A, ∑ a₂ ∈ A,
        if endMap a₁ = v ∧ endMap a₂ = v ∧ pos (σ⁻¹ a₁) < pos (σ⁻¹ a₂) ∧ pos a₂ < pos a₁
        then (1 : ZMod 2) else 0) =
        ∑ a₁ ∈ Av, ∑ a₂ ∈ Av,
          if pos (σ⁻¹ a₁) < pos (σ⁻¹ a₂) ∧ pos a₂ < pos a₁ then (1 : ZMod 2) else 0 := by
      simp only [Av, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      by_cases h1 : endMap a₁ = v
      · simp only [h1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        by_cases h2 : endMap a₂ = v <;> simp [h2]
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hAv]
    let P : Finset (Fin (deg v)) := Finset.univ.filter fun p ↦ (ord v p).1 ∈ A
    have hP_eq : Av.card = P.card :=
      Finset.card_bij (fun e he ↦ (ord v).symm ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp he).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val ((ord v).symm.injective h))
        (fun p hp ↦ ⟨(ord v p).1, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).2, (ord v p).2⟩,
          by simp⟩)
    have hAvP : (∑ a₁ ∈ Av, ∑ a₂ ∈ Av,
        if pos (σ⁻¹ a₁) < pos (σ⁻¹ a₂) ∧ pos a₂ < pos a₁ then (1 : ZMod 2) else 0) =
        ∑ p ∈ P, ∑ q ∈ P,
          if (finRotate (deg v)).symm p < (finRotate (deg v)).symm q ∧ q < p
          then (1 : ZMod 2) else 0 := by
      have hsub_sum : ∀ f : Γ.E → ZMod 2, (∑ a ∈ Av, f a) = ∑ p ∈ P, f (ord v p).1 := fun f ↦
        Finset.sum_bij (fun a ha ↦ (ord v).symm ⟨a, (Finset.mem_filter.mp ha).2⟩)
          (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp ha).1⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val ((ord v).symm.injective h))
          (fun p hp ↦ ⟨(ord v p).1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hp).2, (ord v p).2⟩, by simp⟩)
          (fun a ha ↦ by simp)
      rw [hsub_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [hsub_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hp1 : pos (ord v p).1 = p.val := by rw [← hpos (ord v p).2, Equiv.symm_apply_apply]
      have hq1 : pos (ord v q).1 = q.val := by rw [← hpos (ord v q).2, Equiv.symm_apply_apply]
      have hpr : pos (σ⁻¹ (ord v p).1) = ((finRotate (deg v)).symm p).val := by
        rw [hpos_rot (ord v p).2, Equiv.symm_apply_apply]
      have hqr : pos (σ⁻¹ (ord v q).1) = ((finRotate (deg v)).symm q).val := by
        rw [hpos_rot (ord v q).2, Equiv.symm_apply_apply]
      have hiff :
          (pos (σ⁻¹ (ord v p).1) < pos (σ⁻¹ (ord v q).1) ∧ pos (ord v q).1 < pos (ord v p).1) ↔
            ((finRotate (deg v)).symm p < (finRotate (deg v)).symm q ∧ q < p) := by
        rw [hpr, hqr, hq1, hp1, Fin.lt_def, Fin.lt_def]
      simp only [hiff]
    rw [hAvP, hP_eq]
    have h0_mem : (first v).1 ∈ A ↔ (⟨0, hd v⟩ : Fin (deg v)) ∈ P := by
      simp [P, hord v ⟨0, hd v⟩]
    simp only [h0_mem]
    exact vertex_orbit_rot_inversions (hd v) P
  have hT_re : T = ∑ a₁ ∈ A, ∑ a₂ ∈ A,
      if gOrd.symm a₁ < gOrd.symm (σ⁻¹ a₂) then (1 : ZMod 2) else 0 := by
    dsimp only [T]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    refine Finset.sum_bij (fun e _ ↦ σ e)
      (fun e he ↦ (hB e).mp he)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun a ha ↦ ⟨σ⁻¹ a, (hB _).mpr (by simp [ha]), σ.apply_symm_apply a⟩)
      (fun e _ ↦ by simp)
  have hT_split : T =
      (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
      ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
          if p < (finRotate (deg v)).symm q then (1 : ZMod 2) else 0 := by
    rw [hT_re, sum_fiber_pairs_lt endMap vIdx ord pos hpos gOrd hgOrd A ⇑σ⁻¹ hσ_inv_end]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    have hq_eta : (⟨(ord v q).1, (ord v q).2⟩ : {e : Γ.E // endMap e = v}) = ord v q := rfl
    have hiff : p.val < pos (σ⁻¹ (ord v q).1) ↔ p < (finRotate (deg v)).symm q := by
      rw [hpos_rot (ord v q).2, hq_eta, Equiv.symm_apply_apply]; exact Fin.lt_def.symm
    simp only [hiff]
  have hord_A_sum : (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0) =
      (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
      ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
          if p < q then (1 : ZMod 2) else 0 := by
    have h1 : (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, if gOrd.symm a₁ < gOrd.symm a₂ then (1 : ZMod 2) else 0 := by
      have ho : (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0) =
          ∑ a₁ : A_sub, ∑ a₂ : A_sub,
            if ord_A.symm a₁ < ord_A.symm a₂ then (1 : ZMod 2) else 0 := by
        rw [← ord_A.symm.sum_comp]
        refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
        rw [← ord_A.symm.sum_comp]
      rw [ho]; simp_rw [hord_A]
      have hsub : ∀ f : Γ.E → ZMod 2, (∑ x : A_sub, f x.1) = ∑ e ∈ A, f e := fun f ↦
        Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      rw [hsub (fun a₁ ↦ ∑ a₂ : A_sub,
        if gOrd.symm a₁ < gOrd.symm a₂.1 then (1 : ZMod 2) else 0)]
      exact Finset.sum_congr rfl fun a₁ _ ↦
        hsub fun a₂ ↦ if gOrd.symm a₁ < gOrd.symm a₂ then (1 : ZMod 2) else 0
    rw [h1]
    change (∑ a₁ ∈ A, ∑ a₂ ∈ A, if gOrd.symm a₁ < gOrd.symm (id a₂) then (1 : ZMod 2) else 0) = _
    rw [sum_fiber_pairs_lt endMap vIdx ord pos hpos gOrd hgOrd A id (fun _ ↦ rfl)]
    congr 1; refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    rw [id_eq, ← hpos (ord v q).2, Equiv.symm_apply_apply]; rfl
  have hvertex_eq : ∀ v : V,
      (if (first v).1 ∈ A then (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
          if p < (finRotate (deg v)).symm q then (1 : ZMod 2) else 0) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
        ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
          if p < q then (1 : ZMod 2) else 0) +
      (if (first v).1 ∈ A then (1 : ZMod 2) else 0) +
      ∑ a ∈ A.filter (fun e ↦ endMap e = v), if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
    intro v
    let P := Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A)
    have hP_eq : (A.filter fun e ↦ endMap e = v).card = P.card :=
      Finset.card_bij (fun e he ↦ (ord v).symm ⟨e, (Finset.mem_filter.mp he).2⟩)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp he).1⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val ((ord v).symm.injective h))
        (fun p hp ↦ ⟨(ord v p).1, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hp).2, (ord v p).2⟩, by simp⟩)
    have h0_mem : (first v).1 ∈ A ↔ (⟨0, hd v⟩ : Fin (deg v)) ∈ P := by
      simp [P, hord v ⟨0, hd v⟩]
    have hrot_sum : (∑ q ∈ P, if (finRotate (deg v)).symm q ∈ P then (1 : ZMod 2) else 0) =
        ∑ a ∈ A.filter (fun e ↦ endMap e = v), if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
      refine Finset.sum_bij (fun q _ ↦ (ord v q).1)
        (fun q hq ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, (ord v q).2⟩)
        (fun _ _ _ _ h ↦ (ord v).injective (Subtype.ext h))
        (fun a ha ↦ ⟨(ord v).symm ⟨a, (Finset.mem_filter.mp ha).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp ha).1⟩, by simp⟩)
        (fun q _ ↦ ?_)
      have hact : (ord v ((finRotate (deg v)).symm q)).1 = σ⁻¹ (ord v q).1 := by
        have hstep := cycleOrder_finRotate' (σ := σ) Subtype.val (ord v) (hd v)
          (fun k ↦ by simpa [hord v ⟨0, hd v⟩] using hord v k)
          (by simpa [hord v ⟨0, hd v⟩] using hpow v) ((finRotate (deg v)).symm q)
        rw [Equiv.apply_symm_apply] at hstep
        exact σ.injective (hstep.symm.trans (σ.apply_symm_apply _).symm)
      have hm_iff : (finRotate (deg v)).symm q ∈ P ↔ σ⁻¹ (ord v q).1 ∈ A := by
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, hact]
      simp only [hm_iff]
    have hcast_eq :
        (if (first v).1 ∈ A then
          (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0) =
          if (⟨0, hd v⟩ : Fin (deg v)) ∈ P then (P.card : ZMod 2) - 1 else 0 := by
      rw [hP_eq]
      simp only [h0_mem]
      split_ifs with h0
      · rw [Nat.cast_sub (Finset.card_pos.mpr ⟨_, h0⟩), Nat.cast_one]
      · rfl
    have h0_ite : (if (first v).1 ∈ A then (1 : ZMod 2) else 0) =
        if (⟨0, hd v⟩ : Fin (deg v)) ∈ P then (1 : ZMod 2) else 0 := by
      simp only [h0_mem]
    rw [hcast_eq, h0_ite, ← hrot_sum]
    exact vertex_orbit_finset_sum (hd v) P
  have hinter_eq : (∑ v : V, ∑ a ∈ A.filter (fun e ↦ endMap e = v),
      if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) =
      ∑ a ∈ A, if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 :=
    Finset.sum_fiberwise A endMap (fun a ↦ if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0)
  rw [hR_sum, hT_split]
  calc
    (∑ v : V, if (first v).1 ∈ A then
        (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0) +
      ((∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
        ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
          ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
            if p < (finRotate (deg v)).symm q then (1 : ZMod 2) else 0)
      = (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
        ((∑ v : V, if (first v).1 ∈ A then
            (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0) +
          ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
              if p < (finRotate (deg v)).symm q then (1 : ZMod 2) else 0) := by
          ring
    _ = (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
        ∑ v : V, ((if (first v).1 ∈ A then
            (((A.filter fun e ↦ endMap e = v).card - 1 : ℕ) : ZMod 2) else 0) +
          ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
              if p < (finRotate (deg v)).symm q then (1 : ZMod 2) else 0) := by
          rw [← Finset.sum_add_distrib]
    _ = (∑ i : Fin nV, ∑ j : Fin nV, if i < j then
          ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
          ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
        ∑ v : V, ((∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
              if p < q then (1 : ZMod 2) else 0) +
          (if (first v).1 ∈ A then (1 : ZMod 2) else 0) +
          ∑ a ∈ A.filter (fun e ↦ endMap e = v), if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) := by
          simp_rw [hvertex_eq]
    _ = ((∑ i : Fin nV, ∑ j : Fin nV, if i < j then
            ((A.filter fun e ↦ endMap e = vIdx i).card : ZMod 2) *
            ((A.filter fun e ↦ endMap e = vIdx j).card : ZMod 2) else 0) +
          ∑ v : V, ∑ p ∈ Finset.univ.filter (fun p : Fin (deg v) ↦ (ord v p).1 ∈ A),
            ∑ q ∈ Finset.univ.filter (fun q : Fin (deg v) ↦ (ord v q).1 ∈ A),
              if p < q then (1 : ZMod 2) else 0) +
        (∑ v : V, if (first v).1 ∈ A then (1 : ZMod 2) else 0) +
        (∑ v : V, ∑ a ∈ A.filter (fun e ↦ endMap e = v),
          if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) := by
          simp_rw [Finset.sum_add_distrib]; ring
    _ = (∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0) +
        (∑ v : V, if (first v).1 ∈ A then (1 : ZMod 2) else 0) +
        ∑ a ∈ A, if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
          rw [← hord_A_sum, hinter_eq]

private lemma orderedInversionForm_indicator {cil : Ciliation Γ} {nB nW k : ℕ}
    (bIdx : Fin nB ≃ Γ.B) (wIdx : Fin nW ≃ Γ.W) (S : Finset Γ.E) (hS : S.card = k) :
    let S_sub := {e : Γ.E // e ∈ S}
    let hcard : Fintype.card S_sub = k := by simpa [S_sub] using hS
    let oB := blackEdgeOrder cil bIdx
    let oW := whiteEdgeOrder cil wIdx
    let ordB : Fin k ≃ S_sub := sortSubEquiv hcard (fun a ↦ oB.symm a.1)
      (fun _ _ h ↦ Subtype.ext (oB.symm.injective h))
    let ordW : Fin k ≃ S_sub := sortSubEquiv hcard (fun a ↦ oW.symm a.1)
      (fun _ _ h ↦ Subtype.ext (oW.symm.injective h))
    orderedInversionForm cil bIdx wIdx (fun e ↦ if e ∈ S then (1 : ZMod 2) else 0) =
      permSignZ2 (ordB.trans ordW.symm) := by
  classical
  intro S_sub hcard oB oW ordB ordW
  have hB : ∀ x y : S_sub, ordB.symm x < ordB.symm y ↔ oB.symm x.1 < oB.symm y.1 :=
    sortSubEquiv_symm_lt_iff hcard _ _
  have hW : ∀ x y : S_sub, ordW.symm x < ordW.symm y ↔ oW.symm x.1 < oW.symm y.1 :=
    sortSubEquiv_symm_lt_iff hcard _ _
  rw [permSignZ2_eq_card_pairs hcard ordB ordW _ _ hB hW, orderedInversionForm_def,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter, Fintype.sum_prod_type]
  dsimp only
  have hsub : ∀ f : Γ.E → ZMod 2, (∑ x : S_sub, f x.1) = ∑ e ∈ S, f e := fun f ↦
    Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ x.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun a ha ↦ ⟨⟨a, ha⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub (fun e₁ ↦ ∑ y : S_sub,
    if oB.symm e₁ < oB.symm y.1 ∧ oW.symm y.1 < oW.symm e₁ then (1 : ZMod 2) else 0)]
  simp_rw [fun e₁ : Γ.E ↦ hsub (fun e₂ ↦
    if oB.symm e₁ < oB.symm e₂ ∧ oW.symm e₂ < oW.symm e₁ then (1 : ZMod 2) else 0)]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₁ ↦ e₁ ∈ S)]
  have hkill1 : (∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ e₁ ∉ S), ∑ e₂ : Γ.E,
      if oB.symm e₁ < oB.symm e₂ ∧ oW.symm e₂ < oW.symm e₁
      then (if e₁ ∈ S then (1 : ZMod 2) else 0) * (if e₂ ∈ S then 1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by
      simp [(Finset.mem_filter.mp he₁).2]
  rw [hkill1, add_zero, Finset.filter_univ_mem]
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ ↦ e₂ ∈ S)]
  have hkill2 : (∑ e₂ ∈ Finset.univ.filter (fun e₂ ↦ e₂ ∉ S),
      if oB.symm e₁ < oB.symm e₂ ∧ oW.symm e₂ < oW.symm e₁
      then (if e₁ ∈ S then (1 : ZMod 2) else 0) * (if e₂ ∈ S then 1 else 0) else 0) = 0 :=
    Finset.sum_eq_zero fun e₂ he₂ ↦ by simp [(Finset.mem_filter.mp he₂).2]
  rw [hkill2, add_zero, Finset.filter_univ_mem]
  exact Finset.sum_congr rfl fun e₂ he₂ ↦ by simp [oB, oW, he₁, he₂]

/-- Face-boundary quadratic form identity under an arbitrary ciliation `cil`: `invQuadForm cil
(faceBoundaryCycle Γ f)` plus the ciliation-pointer indicators around `f` equals `k_f + 1 (mod 2)`
where `2k_f = faceDegree Γ f` (Fig. `\ref{fig:vectorFieldKasteleyn}`, middle). -/
theorem invQuadForm_faceBoundaryCycle (Γ : BipartiteRibbonGraph.{u}) (cil : Ciliation Γ)
    (f : Γ.Face) :
    invQuadForm cil (faceBoundaryCycle Γ f) +
      (∑ b : Γ.B, if (cil.firstBlack b).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2) else 0) +
      (∑ w : Γ.W, if (cil.firstWhite w).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2) else 0) =
      (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) := by
  classical
  let bIdx := (Fintype.equivFin Γ.B).symm
  let wIdx := (Fintype.equivFin Γ.W).symm
  rw [invQuadForm_eq_orderedInversionForm cil bIdx wIdx, coe_faceBoundaryCycle]
  let A := faceOrbitEdges Γ f
  let k := A.card
  let B := Finset.univ.filter fun e : Γ.E ↦ (Quotient.mk'' (Γ.rotB⁻¹ e) : Γ.Face) = f
  let u : Γ.E → ZMod 2 := fun e ↦ if e ∈ A then 1 else 0
  let v : Γ.E → ZMod 2 := fun e ↦ if e ∈ B then 1 else 0
  have huv : faceBoundary Γ f = u + v := funext fun e ↦ by
    simp [u, v, A, B, faceBoundary_apply, mk_face_rotW_eq_rotB_inv]
  rw [huv, orderedInversionForm_add_chain cil bIdx wIdx u v]
  let A_sub := {e : Γ.E // e ∈ A}
  let B_sub := {e : Γ.E // e ∈ B}
  have hB_mem : ∀ e : Γ.E, e ∈ B ↔ Γ.rotB⁻¹ e ∈ A := fun e ↦ by simp [A, B]
  have hW_mem : ∀ e : Γ.E, e ∈ B ↔ Γ.rotW e ∈ A := fun e ↦ by
    simp [A, B, mk_face_rotW_eq_rotB_inv]
  let φB : B_sub ≃ A_sub :=
    { toFun := fun e ↦ ⟨Γ.rotB⁻¹ e.1, (hB_mem e.1).mp e.2⟩
      invFun := fun a ↦ ⟨Γ.rotB a.1, (hB_mem _).mpr (by simp [a.2])⟩
      left_inv := fun e ↦ Subtype.ext (Γ.rotB.apply_symm_apply e.1)
      right_inv := fun a ↦ Subtype.ext (Γ.rotB.symm_apply_apply a.1) }
  let φW : B_sub ≃ A_sub :=
    { toFun := fun e ↦ ⟨Γ.rotW e.1, (hW_mem e.1).mp e.2⟩
      invFun := fun a ↦ ⟨Γ.rotW⁻¹ a.1, (hW_mem _).mpr (by simp [a.2])⟩
      left_inv := fun e ↦ Subtype.ext (Γ.rotW.symm_apply_apply e.1)
      right_inv := fun a ↦ Subtype.ext (Γ.rotW.apply_symm_apply a.1) }
  have hcardA : Fintype.card A_sub = k := by simp [A_sub, k]
  have hcardB : Fintype.card B_sub = k := (Fintype.card_congr φB).trans hcardA
  let oB := blackEdgeOrder cil bIdx
  let oW := whiteEdgeOrder cil wIdx
  let ordB_A : Fin k ≃ A_sub := sortSubEquiv hcardA (fun a ↦ oB.symm a.1)
    (fun _ _ h ↦ Subtype.ext (oB.symm.injective h))
  let ordW_A : Fin k ≃ A_sub := sortSubEquiv hcardA (fun a ↦ oW.symm a.1)
    (fun _ _ h ↦ Subtype.ext (oW.symm.injective h))
  let ordB_B : Fin k ≃ B_sub := sortSubEquiv hcardB (fun b ↦ oB.symm b.1)
    (fun _ _ h ↦ Subtype.ext (oB.symm.injective h))
  let ordW_B : Fin k ≃ B_sub := sortSubEquiv hcardB (fun b ↦ oW.symm b.1)
    (fun _ _ h ↦ Subtype.ext (oW.symm.injective h))
  have hqu : orderedInversionForm cil bIdx wIdx u = permSignZ2 (ordB_A.trans ordW_A.symm) :=
    orderedInversionForm_indicator bIdx wIdx A rfl
  have hqv : orderedInversionForm cil bIdx wIdx v = permSignZ2 (ordB_B.trans ordW_B.symm) :=
    orderedInversionForm_indicator bIdx wIdx B (by simpa [B_sub] using hcardB)
  let pA : Perm (Fin k) := ordB_A.trans ordW_A.symm
  let pB : Perm (Fin k) := ordB_B.trans ordW_B.symm
  let ρB : Perm (Fin k) := ordB_B.trans (φB.trans ordB_A.symm)
  let ρW : Perm (Fin k) := ordW_B.trans (φW.trans ordW_A.symm)
  let φ_cyc : Perm A_sub :=
    { toFun := fun a ↦ ⟨Γ.facePerm⁻¹ a.1, by
        have hm := a.2
        simp only [A, mem_faceOrbitEdges_iff] at hm ⊢
        exact (mk_face_facePerm_inv Γ a.1).trans hm⟩
      invFun := fun a ↦ ⟨Γ.facePerm a.1, by
        have hm := a.2
        simp only [A, mem_faceOrbitEdges_iff] at hm ⊢
        have hq : (Quotient.mk'' (Γ.facePerm a.1) : Γ.Face) = Quotient.mk'' a.1 :=
          (mk_face_facePerm_inv Γ (Γ.facePerm a.1)).symm.trans (by simp)
        exact hq.trans hm⟩
      left_inv := fun a ↦ Subtype.ext (Γ.facePerm.apply_symm_apply a.1)
      right_inv := fun a ↦ Subtype.ext (Γ.facePerm.symm_apply_apply a.1) }
  have hcyc : ∀ x y : A_sub, φ_cyc.SameCycle x y := fun x y ↦ by
    have hx := (mem_faceOrbitEdges_iff Γ f x.1).mp x.2
    have hy := (mem_faceOrbitEdges_iff Γ f y.1).mp y.2
    obtain ⟨m, hm⟩ := Quotient.exact (hx.trans hy.symm)
    refine ⟨-m, Subtype.ext ?_⟩
    have hpow_coe : ∀ n : ℤ, ((φ_cyc ^ n) x).1 = (Γ.facePerm⁻¹ ^ n) x.1 := fun n ↦
      Function.Semiconj.perm_zpow_right (g := Subtype.val) (σ := φ_cyc) (τ := Γ.facePerm⁻¹)
        (fun _ ↦ rfl) n x
    rw [hpow_coe (-m), inv_zpow, zpow_neg, inv_inv]
    exact hm
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep f
  have hnon : Nonempty A_sub := ⟨⟨e₀, (mem_faceOrbitEdges_iff Γ f e₀).mpr he₀⟩⟩
  have hcyc_sign : permSignZ2 φ_cyc = ((k + 1 : ℕ) : ZMod 2) := by
    let _ := hnon
    simpa [k, A_sub] using permSignZ2_of_isCycle φ_cyc hcyc
  let eBA : Fin k ≃ A_sub := ordB_B.trans φB
  have hperm_rel : pB.trans (ρW.trans (pA.symm.trans ρB.symm)) = eBA.symm.permCongr φ_cyc := by
    ext i : 1
    refine ordB_B.injective (Subtype.ext ?_)
    simp only [pB, ρW, pA, ρB, eBA, Equiv.trans_apply, Equiv.permCongr_apply,
      Equiv.apply_symm_apply]
    simp [φW, φB, φ_cyc, Γ.facePerm_def, mul_inv_rev, Perm.mul_apply]
  have hquv_id : orderedInversionForm cil bIdx wIdx u + orderedInversionForm cil bIdx wIdx v =
      permSignZ2 ρB + permSignZ2 ρW + ((k + 1 : ℕ) : ZMod 2) := by
    have hmul : permSignZ2 (pB.trans (ρW.trans (pA.symm.trans ρB.symm))) =
        permSignZ2 pB + permSignZ2 ρW + permSignZ2 pA + permSignZ2 ρB := by
      have hm1 : pB.trans (ρW.trans (pA.symm.trans ρB.symm)) =
          ρB.symm * (pA.symm * (ρW * pB)) := by ext i; simp
      have hspA : Equiv.symm pA = pA⁻¹ := rfl
      have hspB : Equiv.symm ρB = ρB⁻¹ := rfl
      rw [hm1, permSignZ2_mul, permSignZ2_mul, permSignZ2_mul, hspA, hspB,
        permSignZ2_inv, permSignZ2_inv]
      ring
    rw [hperm_rel, permSignZ2_permCongr, hcyc_sign] at hmul
    rw [hqu, hqv]
    change permSignZ2 pA + permSignZ2 pB = _
    have hfin : permSignZ2 pA + permSignZ2 pB =
        (permSignZ2 pB + permSignZ2 ρW + permSignZ2 pA + permSignZ2 ρB) +
          (permSignZ2 ρB + permSignZ2 ρW) := by
      rw [show permSignZ2 pB + permSignZ2 ρW + permSignZ2 pA + permSignZ2 ρB +
            (permSignZ2 ρB + permSignZ2 ρW) =
            (permSignZ2 pA + permSignZ2 pB) +
            ((permSignZ2 ρB + permSignZ2 ρB) + (permSignZ2 ρW + permSignZ2 ρW)) by ring,
        CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero, add_zero]
    rw [hfin, ← hmul, add_comm ((k + 1 : ℕ) : ZMod 2)]
  have hB_pos : ∀ {e : Γ.E} {b : Γ.B} (h : Γ.blackEnd e = b),
      ((cil.blackOrder b).symm ⟨e, h⟩).val = (cil.blackPos e).val := fun h ↦ by
    subst h; rw [cil.blackPos_def]
  have hW_pos : ∀ {e : Γ.E} {w : Γ.W} (h : Γ.whiteEnd e = w),
      ((cil.whiteOrder w).symm ⟨e, h⟩).val = (cil.whitePos e).val := fun h ↦ by
    subst h; rw [cil.whitePos_def]
  have hB_pow : ∀ b : Γ.B,
      (Γ.rotB⁻¹ ^ Γ.blackDegree b) (cil.firstBlack b).1 = (cil.firstBlack b).1 :=
    fun b ↦ rotBInv_pow_blackDegree Γ b (cil.firstBlack b)
  have hW_pow : ∀ w : Γ.W,
      (Γ.rotW ^ Γ.whiteDegree w) (cil.firstWhite w).1 = (cil.firstWhite w).1 :=
    fun w ↦ rotW_pow_whiteDegree Γ w (cil.firstWhite w)
  have hB_orb := single_color_vertex_orbit (Γ := Γ) Γ.blackEnd bIdx Γ.blackDegree_pos
    cil.firstBlack cil.blackOrder Γ.rotB⁻¹ (fun e ↦ by
      have := Γ.blackEnd_rotB (Γ.rotB⁻¹ e); simpa using this.symm)
    (fun b i ↦ cil.blackOrder_apply b i) hB_pow (fun e ↦ (cil.blackPos e).val) hB_pos oB
    (blackEdgeOrder_symm_lt_iff cil bIdx) A B rfl hB_mem
  have hW_orb := single_color_vertex_orbit (Γ := Γ) Γ.whiteEnd wIdx Γ.whiteDegree_pos
    cil.firstWhite cil.whiteOrder Γ.rotW Γ.whiteEnd_rotW
    (fun w i ↦ cil.whiteOrder_apply w i) hW_pow (fun e ↦ (cil.whitePos e).val) hW_pos oW
    (whiteEdgeOrder_symm_lt_iff cil wIdx) A B rfl hW_mem
  have hTB : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
      if oB.symm e₁ < oB.symm e₂ then u e₁ * v e₂ else 0) =
      ∑ e₁ ∈ A, ∑ e₂ ∈ B, if oB.symm e₁ < oB.symm e₂ then (1 : ZMod 2) else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₁ ↦ e₁ ∈ A)]
    have hkill1 : (∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ e₁ ∉ A), ∑ e₂ : Γ.E,
        if oB.symm e₁ < oB.symm e₂ then u e₁ * v e₂ else 0) = 0 :=
      Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by
        simp [u, (Finset.mem_filter.mp he₁).2]
    rw [hkill1, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ ↦ e₂ ∈ B)]
    have hkill2 : (∑ e₂ ∈ Finset.univ.filter (fun e₂ ↦ e₂ ∉ B),
        if oB.symm e₁ < oB.symm e₂ then u e₁ * v e₂ else 0) = 0 :=
      Finset.sum_eq_zero fun e₂ he₂ ↦ by simp [v, (Finset.mem_filter.mp he₂).2]
    rw [hkill2, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun e₂ he₂ ↦ by simp [u, v, he₁, he₂]
  have hTW : (∑ e₁ : Γ.E, ∑ e₂ : Γ.E,
      if oW.symm e₁ < oW.symm e₂ then u e₁ * v e₂ else 0) =
      ∑ e₁ ∈ A, ∑ e₂ ∈ B, if oW.symm e₁ < oW.symm e₂ then (1 : ZMod 2) else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₁ ↦ e₁ ∈ A)]
    have hkill1 : (∑ e₁ ∈ Finset.univ.filter (fun e₁ ↦ e₁ ∉ A), ∑ e₂ : Γ.E,
        if oW.symm e₁ < oW.symm e₂ then u e₁ * v e₂ else 0) = 0 :=
      Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ _ ↦ by
        simp [u, (Finset.mem_filter.mp he₁).2]
    rw [hkill1, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e₂ ↦ e₂ ∈ B)]
    have hkill2 : (∑ e₂ ∈ Finset.univ.filter (fun e₂ ↦ e₂ ∉ B),
        if oW.symm e₁ < oW.symm e₂ then u e₁ * v e₂ else 0) = 0 :=
      Finset.sum_eq_zero fun e₂ he₂ ↦ by simp [v, (Finset.mem_filter.mp he₂).2]
    rw [hkill2, add_zero, Finset.filter_univ_mem]
    refine Finset.sum_congr rfl fun e₂ he₂ ↦ by simp [u, v, he₁, he₂]
  have hrot_inter : (∑ a ∈ A, if (Γ.rotW)⁻¹ a ∈ A then (1 : ZMod 2) else 0) =
      ∑ a ∈ A, if (Γ.rotB⁻¹)⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
    have hsum_all : ∀ σ : Perm Γ.E, (∀ e, e ∈ B ↔ σ e ∈ A) →
        (∑ a ∈ A, if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) =
          ∑ e : Γ.E, if e ∈ A ∧ e ∈ B then (1 : ZMod 2) else 0 := fun σ hσ ↦ by
      have h1 : (∑ a ∈ A, if σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) =
          ∑ a : Γ.E, if a ∈ A ∧ σ⁻¹ a ∈ A then (1 : ZMod 2) else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ a ∈ A)]
        have hk : (∑ a ∈ Finset.univ.filter (fun a ↦ a ∉ A),
            if a ∈ A ∧ σ⁻¹ a ∈ A then (1 : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun a ha ↦ by simp [(Finset.mem_filter.mp ha).2]
        rw [hk, add_zero, Finset.filter_univ_mem]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
      rw [h1, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [hσ e, and_comm]
    exact (hsum_all Γ.rotW hW_mem).trans (hsum_all Γ.rotB⁻¹ hB_mem).symm
  change orderedInversionForm cil bIdx wIdx u + orderedInversionForm cil bIdx wIdx v +
      (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, if oB.symm e₁ < oB.symm e₂ then u e₁ * v e₂ else 0) +
      (∑ e₁ : Γ.E, ∑ e₂ : Γ.E, if oW.symm e₁ < oW.symm e₂ then u e₁ * v e₂ else 0) +
      (∑ b : Γ.B, if (cil.firstBlack b).1 ∈ A then (1 : ZMod 2) else 0) +
      (∑ w : Γ.W, if (cil.firstWhite w).1 ∈ A then (1 : ZMod 2) else 0) = _
  rw [hquv_id, hTB, hTW]
  set SB := permSignZ2 ρB + ∑ e₁ ∈ A, ∑ e₂ ∈ B, if oB.symm e₁ < oB.symm e₂ then (1 : ZMod 2) else 0
  set SW := permSignZ2 ρW + ∑ e₁ ∈ A, ∑ e₂ ∈ B, if oW.symm e₁ < oW.symm e₂ then (1 : ZMod 2) else 0
  set C := ∑ i : Fin k, ∑ j : Fin k, if i < j then (1 : ZMod 2) else 0
  set FB := ∑ b : Γ.B, if (cil.firstBlack b).1 ∈ A then (1 : ZMod 2) else 0
  set FW := ∑ w : Γ.W, if (cil.firstWhite w).1 ∈ A then (1 : ZMod 2) else 0
  set IB := ∑ a ∈ A, if (Γ.rotB⁻¹)⁻¹ a ∈ A then (1 : ZMod 2) else 0
  set IW := ∑ a ∈ A, if (Γ.rotW)⁻¹ a ∈ A then (1 : ZMod 2) else 0
  change (permSignZ2 ρB + permSignZ2 ρW + ((k + 1 : ℕ) : ZMod 2)) +
      (∑ e₁ ∈ A, ∑ e₂ ∈ B, if oB.symm e₁ < oB.symm e₂ then (1 : ZMod 2) else 0) +
      (∑ e₁ ∈ A, ∑ e₂ ∈ B, if oW.symm e₁ < oW.symm e₂ then (1 : ZMod 2) else 0) + FB + FW =
    ((k + 1 : ℕ) : ZMod 2)
  have h1 : (permSignZ2 ρB + permSignZ2 ρW + ((k + 1 : ℕ) : ZMod 2)) +
      (∑ e₁ ∈ A, ∑ e₂ ∈ B, if oB.symm e₁ < oB.symm e₂ then (1 : ZMod 2) else 0) +
      (∑ e₁ ∈ A, ∑ e₂ ∈ B, if oW.symm e₁ < oW.symm e₂ then (1 : ZMod 2) else 0) + FB + FW =
      ((k + 1 : ℕ) : ZMod 2) + (SB + SW) + (FB + FW) := by
    dsimp only [SB, SW]; ring
  rw [h1]
  have hB_orb' : SB = C + FB + IB := hB_orb
  have hW_orb' : SW = C + FW + IW := hW_orb
  rw [hB_orb', hW_orb', ← hrot_inter]
  have hsum_zero : ((C + FB + IW) + (C + FW + IW)) + (FB + FW) =
      (C + C) + (FB + FB) + (FW + FW) + (IW + IW) := by ring
  rw [add_assoc ((k + 1 : ℕ) : ZMod 2), hsum_zero]
  simp [CharTwo.add_self_eq_zero]

/-- Under the positive ciliation `R.ciliation` of any reference dimer cover `R`, `invQuadForm
R.ciliation (faceBoundaryCycle Γ f)` equals `(k_f + 1 : ZMod 2)` where `2k_f = faceDegree Γ f`
(Eq. (16), `main.tex:396–402`). -/
theorem invQuadForm_ciliation_faceBoundary (Γ : BipartiteRibbonGraph.{u}) (R : DimerCover Γ)
    (f : Γ.Face) :
    invQuadForm R.ciliation (faceBoundaryCycle Γ f) =
      (((faceOrbitEdges Γ f).card + 1 : ℕ) : ZMod 2) := by
  classical
  have h := invQuadForm_faceBoundaryCycle Γ R.ciliation f
  have hsum_eq :
      (∑ b : Γ.B, if (R.ciliation.firstBlack b).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2) else 0) =
        ∑ w : Γ.W,
          if (R.ciliation.firstWhite w).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2) else 0 := by
    have hB :
        (∑ b : Γ.B, if (R.ciliation.firstBlack b).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2)
          else 0) =
        ∑ b : Γ.B,
          if (Quotient.mk'' (Γ.rotW (R.blackEdge b).1) : Γ.Face) = f then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hmemB : (R.ciliation.firstBlack b).1 ∈ faceOrbitEdges Γ f ↔
          (Quotient.mk'' (Γ.rotW (R.blackEdge b).1) : Γ.Face) = f := by
        rw [DimerCover.ciliation_firstBlack, coe_rotBInvFiber_apply, mem_faceOrbitEdges_iff,
          ← mk_face_rotW_eq_rotB_inv]
      simp only [hmemB]
    have hW :
        (∑ w : Γ.W, if (R.ciliation.firstWhite w).1 ∈ faceOrbitEdges Γ f then (1 : ZMod 2)
          else 0) =
        ∑ w : Γ.W,
          if (Quotient.mk'' (Γ.rotW (R.whiteEdge w).1) : Γ.Face) = f then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hmemW : (R.ciliation.firstWhite w).1 ∈ faceOrbitEdges Γ f ↔
          (Quotient.mk'' (Γ.rotW (R.whiteEdge w).1) : Γ.Face) = f := by
        rw [DimerCover.ciliation_firstWhite, coe_rotWFiber_apply, mem_faceOrbitEdges_iff]
      simp only [hmemW]
    rw [hB, hW]
    refine Fintype.sum_equiv R.toEquiv _ _ fun b ↦ ?_
    rw [R.whiteEdge_toEquiv b]
  rw [add_assoc, hsum_eq, CharTwo.add_self_eq_zero, add_zero] at h
  exact h

end FaceBoundaryParity

end Papers.arxiv_2408_12066
end
