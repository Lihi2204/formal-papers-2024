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

public import Papers.arxiv_2404_09224.Defs
public import Papers.arxiv_2404_09224.IdealOrder
public import Papers.arxiv_2404_09224.WeakFredholm

import Mathlib.RingTheory.FiniteLength
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2404_09224.FredholmIdeals
import TauCeti.RingTheory.Length

/-!
# Essential Socle, Weak-Fredholm Defects `zetaL` / `zetaR`, and Index Additivity

Formalizes the second half of Section 4 (`Weak-Fredholm Elements`) from Niklas Ludwig,
*"Quotient Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings"*,
`arXiv:2404.09224v1`.

## Main declarations

- `Papers.arxiv_2404_09224.HasEssentialSocle`: essential socle predicate (Definition L309).
- `Papers.arxiv_2404_09224.hasEssentialSocle_tfae`: 3-way characterization of essential socle in
  semiprime rings (Proposition `ch_ess_soc`, L315).
- `Papers.arxiv_2404_09224.length_le_of_forall_idempotent_mem_socle_length_le`: right-ideal
  length bound via socle idempotents (Lemma `soc_bound_len`, L335).
- `Papers.arxiv_2404_09224.varrho_le_xi_of_hasEssentialSocle` and
  `Papers.arxiv_2404_09224.varrhoL_lt_top_of_hasEssentialSocle_of_isWeakPlusFredholm`:
  Theorem L348 and Corollary L358.
- `Papers.arxiv_2404_09224.zetaL`, `Papers.arxiv_2404_09224.zetaR`,
  `Papers.arxiv_2404_09224.zetaL_nonneg`,
  `Papers.arxiv_2404_09224.zetaL_eq_zero_iff_isSemiPlusFredholm`,
  `Papers.arxiv_2404_09224.zetaR_nonneg`,
  `Papers.arxiv_2404_09224.zetaR_eq_zero_iff_isSemiMinusFredholm`: Definition L368 and
  Proposition L373.
- `Papers.arxiv_2404_09224.IsFredholmLinearMap`, `Papers.arxiv_2404_09224.moduleInd`,
  `Papers.arxiv_2404_09224.moduleInd_comp`: Fredholm module maps and index additivity
  (Definition L386 and Lemma `atkinson_fred`, L394).
- `Papers.arxiv_2404_09224.zetaL_add_zetaR_mul`,
  `Papers.arxiv_2404_09224.isFredholmElem_or_isSemiFredholm_of_zeta_le_one`,
  `Papers.arxiv_2404_09224.dvd_zetaL_add_zetaR_of_pow_eq`,
  `Papers.arxiv_2404_09224.isFredholmElem_of_forall_exists_root`: Theorem L403, Corollary L417,
  and Corollary L424.

## Source correspondence

- `article.tex` (`arXiv:2404.09224v1`): Section 4 (`L309-L428`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open Module Submodule

public section

section EssentialSocle

/-- A ring `A` has *essential socle* if every two-sided ideal `I` meeting `TauCeti.socle A A`
trivially is `⊥`. -/
@[expose] def HasEssentialSocle (A : Type*) [Ring A] : Prop :=
  ∀ I : TwoSidedIdeal A, I.asIdeal ⊓ TauCeti.socle A A = ⊥ → I = ⊥

/-- Unfolding lemma for `HasEssentialSocle`. -/
theorem hasEssentialSocle_def (A : Type*) [Ring A] :
    HasEssentialSocle A =
      ∀ I : TwoSidedIdeal A, I.asIdeal ⊓ TauCeti.socle A A = ⊥ → I = ⊥ := rfl

/-- Characterization of `HasEssentialSocle`. -/
@[simp, grind =]
theorem hasEssentialSocle_iff (A : Type*) [Ring A] :
    HasEssentialSocle A ↔
      ∀ I : TwoSidedIdeal A, I.asIdeal ⊓ TauCeti.socle A A = ⊥ → I = ⊥ := Iff.rfl

/-- Three-way `List.TFAE` characterization of essential socle in a semiprime ring `A`. -/
theorem hasEssentialSocle_tfae (A : Type*) [Ring A] [IsSemiprimeRing A] :
    List.TFAE [HasEssentialSocle A,
      ∀ a : A, (∀ s ∈ TauCeti.socle A A, a * s = 0) → a = 0,
      ∀ a : A, (∀ s ∈ TauCeti.socle A A, s * a = 0) → a = 0] := by
  tfae_have 1 → 3 := fun hess a ha ↦ by
    let J_ideal : Ideal A :=
      { carrier := {z : A | ∀ s ∈ TauCeti.socle A A, s * z = 0}
        add_mem' := fun hz₁ hz₂ s hs ↦ by rw [mul_add, hz₁ s hs, hz₂ s hs, add_zero]
        zero_mem' := fun s _ ↦ mul_zero s
        smul_mem' := fun r {z} hz s hs ↦ by
          change s * (r * z) = 0
          rw [← mul_assoc]
          exact hz (s * r) ((isTwoSided_socle A).mul_mem_of_left r hs) }
    have hJ_ts : Ideal.IsTwoSided J_ideal :=
      ⟨fun {z} r hz s hs ↦ by rw [← mul_assoc, hz s hs, zero_mul]⟩
    let J : TwoSidedIdeal A := @Ideal.toTwoSided A _ J_ideal hJ_ts
    have hJ_as : J.asIdeal = J_ideal := @Ideal.asIdeal_toTwoSided A _ J_ideal hJ_ts
    have ha_span : TwoSidedIdeal.span {a} ≤ J :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change a ∈ J.asIdeal
        rw [hJ_as]
        exact ha))
    have hinf : (TwoSidedIdeal.span {a}).asIdeal ⊓ TauCeti.socle A A = ⊥ := by
      apply le_antisymm _ bot_le
      intro x ⟨hx_span, hx_soc⟩
      have hfin : IsFiniteOrder (Ideal.span {x} : Ideal A) :=
        isFiniteOrder_of_le_socle_of_fg
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_soc))
          (Submodule.fg_span_singleton x)
      obtain ⟨p, hp_soc, hp_id, hp_eq⟩ := exists_idempotent_span_eq_of_isFiniteOrder hfin
      have hp_mem : p ∈ (TwoSidedIdeal.span {a}).asIdeal := by
        have hp_x : p ∈ (Ideal.span {x} : Ideal A) := hp_eq ▸ Ideal.mem_span_singleton_self p
        rcases mem_ideal_span_singleton_iff.mp hp_x with ⟨r, rfl⟩
        exact (TwoSidedIdeal.span {a}).asIdeal.mul_mem_left r hx_span
      have hpJ : ∀ s ∈ TauCeti.socle A A, s * p = 0 := by
        have hp_in : p ∈ J.asIdeal := ha_span hp_mem
        rw [hJ_as] at hp_in
        exact hp_in
      have hp0 : p = 0 := by rw [← hp_id.eq, hpJ p hp_soc]
      have hx_mem : x ∈ (Ideal.span {p} : Ideal A) := hp_eq ▸ Ideal.mem_span_singleton_self x
      rw [hp0, Ideal.span_singleton_eq_bot.mpr rfl] at hx_mem
      exact hx_mem
    have hbot : (TwoSidedIdeal.span {a}).asIdeal = ⊥ :=
      congrArg TwoSidedIdeal.asIdeal (hess (TwoSidedIdeal.span {a}) hinf)
    have ha_mem : a ∈ (TwoSidedIdeal.span {a}).asIdeal :=
      TwoSidedIdeal.subset_span (Set.mem_singleton a)
    have ha_bot : a ∈ (⊥ : Ideal A) := hbot ▸ ha_mem
    exact Ideal.mem_bot.mp ha_bot
  tfae_have 3 → 1 := fun h I hinf ↦ by
    apply TwoSidedIdeal.asIdeal_injective
    change I.asIdeal = ⊥
    rw [eq_bot_iff]
    intro a haI
    rw [Ideal.mem_bot]
    refine h a fun s hs ↦ ?_
    have hmem : s * a ∈ I.asIdeal ⊓ TauCeti.socle A A :=
      ⟨I.asIdeal.mul_mem_left s haI, (isTwoSided_socle A).mul_mem_of_left a hs⟩
    rw [hinf, Ideal.mem_bot] at hmem
    exact hmem
  tfae_have 1 → 2 := fun hess a ha ↦ by
    let J_ideal : Ideal A :=
      { carrier := {z : A | ∀ s ∈ TauCeti.socle A A, z * s = 0}
        add_mem' := fun hz₁ hz₂ s hs ↦ by rw [add_mul, hz₁ s hs, hz₂ s hs, add_zero]
        zero_mem' := fun s _ ↦ zero_mul s
        smul_mem' := fun r {z} hz s hs ↦ by
          change (r * z) * s = 0
          rw [mul_assoc, hz s hs, mul_zero] }
    have hJ_ts : Ideal.IsTwoSided J_ideal :=
      ⟨fun {z} r hz s hs ↦ by
        rw [mul_assoc]
        exact hz (r * s) ((TauCeti.socle A A).smul_mem r hs)⟩
    let J : TwoSidedIdeal A := @Ideal.toTwoSided A _ J_ideal hJ_ts
    have hJ_as : J.asIdeal = J_ideal := @Ideal.asIdeal_toTwoSided A _ J_ideal hJ_ts
    have ha_span : TwoSidedIdeal.span {a} ≤ J :=
      TwoSidedIdeal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        change a ∈ J.asIdeal
        rw [hJ_as]
        exact ha))
    have hinf : (TwoSidedIdeal.span {a}).asIdeal ⊓ TauCeti.socle A A = ⊥ := by
      apply le_antisymm _ bot_le
      intro x ⟨hx_span, hx_soc⟩
      have hfin : IsFiniteOrder (Ideal.span {x} : Ideal A) :=
        isFiniteOrder_of_le_socle_of_fg
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_soc))
          (Submodule.fg_span_singleton x)
      obtain ⟨p, hp_soc, hp_id, hp_eq⟩ := exists_idempotent_span_eq_of_isFiniteOrder hfin
      have hp_mem : p ∈ (TwoSidedIdeal.span {a}).asIdeal := by
        have hp_x : p ∈ (Ideal.span {x} : Ideal A) := hp_eq ▸ Ideal.mem_span_singleton_self p
        rcases mem_ideal_span_singleton_iff.mp hp_x with ⟨r, rfl⟩
        exact (TwoSidedIdeal.span {a}).asIdeal.mul_mem_left r hx_span
      have hpJ : ∀ s ∈ TauCeti.socle A A, p * s = 0 := by
        have hp_in : p ∈ J.asIdeal := ha_span hp_mem
        rw [hJ_as] at hp_in
        exact hp_in
      have hp0 : p = 0 := by rw [← hp_id.eq, hpJ p hp_soc]
      have hx_mem : x ∈ (Ideal.span {p} : Ideal A) := hp_eq ▸ Ideal.mem_span_singleton_self x
      rw [hp0, Ideal.span_singleton_eq_bot.mpr rfl] at hx_mem
      exact hx_mem
    have hbot : (TwoSidedIdeal.span {a}).asIdeal = ⊥ :=
      congrArg TwoSidedIdeal.asIdeal (hess (TwoSidedIdeal.span {a}) hinf)
    have ha_mem : a ∈ (TwoSidedIdeal.span {a}).asIdeal :=
      TwoSidedIdeal.subset_span (Set.mem_singleton a)
    have ha_bot : a ∈ (⊥ : Ideal A) := hbot ▸ ha_mem
    exact Ideal.mem_bot.mp ha_bot
  tfae_have 2 → 1 := fun h I hinf ↦ by
    apply TwoSidedIdeal.asIdeal_injective
    change I.asIdeal = ⊥
    rw [eq_bot_iff]
    intro a haI
    rw [Ideal.mem_bot]
    refine h a fun s hs ↦ ?_
    have hmem : a * s ∈ I.asIdeal ⊓ TauCeti.socle A A :=
      ⟨I.asIdeal.mul_mem_right s haI, (TauCeti.socle A A).smul_mem a hs⟩
    rw [hinf, Ideal.mem_bot] at hmem
    exact hmem
  tfae_finish

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

/-- In a semiprime ring `A` with essential socle, if every idempotent `p ∈ TauCeti.socle A A ⊓ R`
satisfies `len_{Aᵒᵖ}(p A) ≤ M`, then `len_{Aᵒᵖ}(R) ≤ M`. -/
theorem length_le_of_forall_idempotent_mem_socle_length_le
    (hess : HasEssentialSocle A) (R : Submodule Aᵐᵒᵖ A) (M : ℕ)
    (hM : ∀ p ∈ TauCeti.socle A A, IsIdempotentElem p → p ∈ R →
      Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) ≤ (M : ℕ∞)) :
    Module.length Aᵐᵒᵖ R ≤ (M : ℕ∞) := by
  let S : Set ℕ := {k : ℕ | k ≤ M ∧ ∃ p ∈ TauCeti.socle A A, IsIdempotentElem p ∧ p ∈ R ∧
    Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) = (k : ℕ∞)}
  have h0_mem : 0 ∈ S := by
    refine ⟨Nat.zero_le M, 0, (TauCeti.socle A A).zero_mem, IsIdempotentElem.zero, R.zero_mem, ?_⟩
    have hbot : (Submodule.span Aᵐᵒᵖ {(0 : A)} : Submodule Aᵐᵒᵖ A) = ⊥ :=
      Submodule.span_singleton_eq_bot.mpr rfl
    rw [hbot]
    exact Module.length_eq_zero_iff.mpr inferInstance
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨M, fun _ h ↦ h.1⟩
  have hsup_mem : sSup S ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨_, p, hp_soc, hp_id, hpR, hlen_p⟩ := hsup_mem
  have hp_le_R : (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) ≤ R :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpR)
  have hR_eq : (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) = R := by
    by_contra hne
    have hlt : (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) < R := lt_of_le_of_ne hp_le_R hne
    rw [IsConcreteLE.lt_iff_le_and_exists] at hlt
    rcases hlt with ⟨_, r, hrR, hr_not⟩
    have hpr_ne : p * r ≠ r := fun hpr ↦
      hr_not ((mem_rightSpan_singleton_iff_of_idemp hp_id).mpr hpr)
    let y : A := (1 - p) * r
    have hy0 : y ≠ 0 := fun hy ↦ hpr_ne (by
      have : r - p * r = 0 := by simpa [y, sub_mul, one_mul] using hy
      exact (sub_eq_zero.mp this).symm)
    have hyR : y ∈ R := by
      have hprR : p * r ∈ R := R.smul_mem (MulOpposite.op r) hpR
      have : y = r - p * r := by
        dsimp only [y]
        noncomm_ring
      rw [this]
      exact R.sub_mem hrR hprR
    have h12 := (hasEssentialSocle_tfae A).out 1 2
    have h2 := h12.mp hess y
    have hex_s : ∃ s ∈ TauCeti.socle A A, y * s ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy0 (h2 hall)
    rcases hex_s with ⟨s, hs_soc, hx0⟩
    let x : A := y * s
    have hx_soc : x ∈ TauCeti.socle A A := (TauCeti.socle A A).smul_mem y hs_soc
    have hxR : x ∈ R := R.smul_mem (MulOpposite.op s) hyR
    have hpx : p * x = 0 := by
      calc p * x = p * ((1 - p) * r * s) := rfl
        _ = (p - p * p) * (r * s) := by noncomm_ring
        _ = 0 := by rw [hp_id]; noncomm_ring
    let R' : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {p} ⊔ Submodule.span Aᵐᵒᵖ {x}
    have hpR_fin : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) :=
      isRightFiniteOrder_of_le_socle_of_fg (fun z hz ↦ by
        rcases mem_rightSpan_singleton_iff.mp hz with ⟨t, rfl⟩
        exact (isTwoSided_socle A).mul_mem_of_left t hp_soc) (Submodule.fg_span_singleton p)
    have hxR_fin : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {x} : Submodule Aᵐᵒᵖ A) :=
      isRightFiniteOrder_of_le_socle_of_fg (fun z hz ↦ by
        rcases mem_rightSpan_singleton_iff.mp hz with ⟨t, rfl⟩
        exact (isTwoSided_socle A).mul_mem_of_left t hx_soc) (Submodule.fg_span_singleton x)
    obtain ⟨q, hq_soc, hq_id, hq_eq⟩ :=
      exists_idempotent_rightSpan_eq_of_isRightFiniteOrder (isRightFiniteOrder_sup hpR_fin hxR_fin)
    have hR'_le_R : R' ≤ R :=
      sup_le hp_le_R (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxR))
    have hqR : q ∈ R := hR'_le_R (by
      have hq_mem : q ∈ (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := Submodule.subset_span rfl
      rw [hq_eq] at hq_mem
      exact hq_mem)
    have hp_lt_q : (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) <
        (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := by
      rw [hq_eq]
      refine lt_of_le_of_ne le_sup_left fun heq ↦ ?_
      have hx_in_p : x ∈ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) := by
        rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hpx_eq : p * x = x := (mem_rightSpan_singleton_iff_of_idemp hp_id).mp hx_in_p
      exact hx0 (hpx_eq.symm.trans hpx)
    have hq_len_le : Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) ≤ (M : ℕ∞) :=
      hM q hq_soc hq_id hqR
    obtain ⟨kq, hkq⟩ := WithTop.ne_top_iff_exists.mp
      (lt_of_le_of_lt hq_len_le (WithTop.coe_lt_top M)).ne
    have hkq' : (kq : ℕ∞) =
        Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := hkq
    have hkq_M : kq ≤ M := Nat.cast_le.mp (hkq' ▸ hq_len_le)
    let h_inj : (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) →ₗ[Aᵐᵒᵖ]
        (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := Submodule.inclusion hp_lt_q.le
    have hinj_inj : Function.Injective h_inj := Submodule.inclusion_injective hp_lt_q.le
    have hlen_lt : ((sSup S : ℕ) : ℕ∞) < (kq : ℕ∞) := by
      rw [← hlen_p]
      change Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) < WithTop.some kq
      rw [hkq]
      refine lt_of_le_of_ne (Module.length_le_of_injective h_inj hinj_inj) ?_
      intro heq
      have hlen_p_ne_top :
          Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) ≠ ⊤ := by
        rw [heq, ← hkq']
        exact (WithTop.coe_lt_top kq).ne
      have hsurj : Function.Surjective h_inj :=
        TauCeti.surjective_of_injective_of_length_eq hinj_inj hlen_p_ne_top heq
      apply hp_lt_q.ne
      apply le_antisymm hp_lt_q.le
      intro z hz
      obtain ⟨⟨w, hw⟩, hzw⟩ := hsurj ⟨z, hz⟩
      dsimp only [h_inj, Submodule.inclusion_apply] at hzw
      have hwz : w = z := congrArg Subtype.val hzw
      rwa [← hwz]
    have hkq_mem : kq ∈ S := ⟨hkq_M, q, hq_soc, hq_id, hqR, hkq.symm⟩
    exact not_lt_of_ge (le_csSup hS_bdd hkq_mem) (Nat.cast_lt.mp hlen_lt)
  rw [← hR_eq]
  exact hM p hp_soc hp_id hpR

/-- In a semiprime ring `A` with essential socle, every left ideal `L` with `xi L < ⊤` satisfies
`varrho L ≤ xi L`. -/
theorem varrho_le_xi_of_hasEssentialSocle (hess : HasEssentialSocle A) {L : Ideal A}
    (hxi : xi L < ⊤) : varrho L ≤ xi L := by
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hxi.ne
  rw [varrho_def, ← hM]
  refine length_le_of_forall_idempotent_mem_socle_length_le hess (ran (L : Set A)) M ?_
  intro p hp_soc hp_id hp_ran
  have hL_le : L ≤ Ideal.span {1 - p} := by
    intro x hx
    rw [mem_span_one_sub_iff_mul_eq_zero hp_id]
    exact hp_ran x hx
  calc Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A)
      = Module.length A (Ideal.span {p} : Ideal A) :=
          length_rightSpan_eq_length_span_of_mem_socle hp_soc
    _ = xi (Ideal.span {1 - p}) := by
          rw [xi_def]
          exact (quotientSpanOneSubEquiv p hp_id).length_eq.symm
    _ ≤ xi L := xi_anti hL_le
    _ = (M : ℕ∞) := hM.symm

/-- In a semiprime ring `A` with essential socle, every weak⁺-Fredholm element `a` satisfies
`varrhoL a < ⊤`. -/
theorem varrhoL_lt_top_of_hasEssentialSocle_of_isWeakPlusFredholm
    (hess : HasEssentialSocle A) {a : A} (ha : IsWeakPlusFredholm a) :
    varrhoL a < ⊤ :=
  lt_of_le_of_lt (varrho_le_xi_of_hasEssentialSocle hess ha) ha

end EssentialSocle

section ZetaAndIndex

/-- Left defect $\zeta_l(a) = \xi_l(a) - \varrho_l(a) \in \mathbb{Z}$ of `a : A`, totalized via
`ENat.toNat` (which maps `⊤` to `0`; meaningful when `xiL a < ⊤` and `varrhoL a < ⊤`). -/
@[expose] noncomputable def zetaL {A : Type*} [Ring A] (a : A) : ℤ :=
  ((xiL a).toNat : ℤ) - ((varrhoL a).toNat : ℤ)

/-- Right defect $\zeta_r(a) = \xi_r(a) - \varrho_r(a) \in \mathbb{Z}$ of `a : A`, totalized via
`ENat.toNat` (which maps `⊤` to `0`; meaningful when `xiR a < ⊤` and `varrhoR a < ⊤`). -/
@[expose] noncomputable def zetaR {A : Type*} [Ring A] (a : A) : ℤ :=
  ((xiR a).toNat : ℤ) - ((varrhoR a).toNat : ℤ)

/-- Unfolding lemma for `zetaL`. -/
theorem zetaL_def {A : Type*} [Ring A] (a : A) :
    zetaL a = ((xiL a).toNat : ℤ) - ((varrhoL a).toNat : ℤ) := rfl

/-- Unfolding lemma for `zetaR`. -/
theorem zetaR_def {A : Type*} [Ring A] (a : A) :
    zetaR a = ((xiR a).toNat : ℤ) - ((varrhoR a).toNat : ℤ) := rfl

section OpTransfer

variable {A : Type*} [Ring A]

private theorem xiR_eq_xiL_op (a : A) : xiR a = xiL (MulOpposite.op a) := by
  rw [xiR_def, rightXi_def, xiL_def, xi_def]
  let eOp := opRightEquiv A
  let Ra : Submodule Aᵐᵒᵖ A := Submodule.span Aᵐᵒᵖ {a}
  let Lop : Ideal Aᵐᵒᵖ := Ideal.span {MulOpposite.op a}
  have hmap : Ra.map eOp.toLinearMap = Lop := by
    ext z
    rw [Submodule.mem_map]
    simp only [eOp, Ra, Lop, mem_rightSpan_singleton_iff, mem_ideal_span_singleton_iff]
    constructor
    · rintro ⟨y, ⟨r, rfl⟩, rfl⟩
      exact ⟨MulOpposite.op r, by simp [MulOpposite.op_mul]⟩
    · rintro ⟨r, hr⟩
      refine ⟨a * r.unop, ⟨r.unop, rfl⟩, ?_⟩
      change MulOpposite.op (a * r.unop) = z
      rw [MulOpposite.op_mul, MulOpposite.op_unop]
      exact hr
  let φ : (A ⧸ Ra) →ₗ[Aᵐᵒᵖ] (Aᵐᵒᵖ ⧸ Lop) :=
    Submodule.liftQ Ra (Lop.mkQ.comp eOp.toLinearMap) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, ← hmap]
      exact Submodule.mem_map_of_mem hx
  have hbij : Function.Bijective φ := by
    refine ⟨fun u v huv ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Ra.mkQ_surjective u
      obtain ⟨y, rfl⟩ := Ra.mkQ_surjective v
      simp only [φ, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.eq] at huv ⊢
      rw [← hmap, Submodule.mem_map] at huv
      rcases huv with ⟨w, hw, hweq⟩
      have hxy : x - y = w := eOp.injective (by simpa [map_sub] using hweq.symm)
      rwa [hxy]
    · obtain ⟨z, rfl⟩ := Lop.mkQ_surjective q
      exact ⟨Ra.mkQ z.unop, rfl⟩
  exact (LinearEquiv.ofBijective φ hbij).length_eq

private theorem varrhoR_eq_varrhoL_op (a : A) : varrhoR a = varrhoL (MulOpposite.op a) := by
  let σ : A ≃+* (Aᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun x ↦ MulOpposite.op (MulOpposite.op x)
      invFun := fun x ↦ x.unop.unop
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  rw [varrhoR_eq_length_lan, varrhoL_eq_length_ran]
  let l : (lan {a} : Ideal A) →ₛₗ[(σ : A →+* (Aᵐᵒᵖ)ᵐᵒᵖ)]
      (ran ({MulOpposite.op a} : Set Aᵐᵒᵖ) : Submodule (Aᵐᵒᵖ)ᵐᵒᵖ Aᵐᵒᵖ) :=
    { toFun := fun z ↦ ⟨MulOpposite.op (z : A), by
        rw [mem_ran_iff]
        rintro _ rfl
        have hza : (z : A) * a = 0 := z.2 a rfl
        rw [← MulOpposite.op_mul, hza, MulOpposite.op_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun r z ↦ Subtype.ext (by
        change MulOpposite.op (r • (z : A)) = σ r • MulOpposite.op (z : A)
        rw [smul_eq_mul, MulOpposite.op_mul, MulOpposite.smul_eq_mul_unop]; rfl) }
  have hbij : Function.Bijective l := by
    refine ⟨fun u v huv ↦ Subtype.ext (MulOpposite.op_injective (congrArg Subtype.val huv)),
      fun ⟨z, hz⟩ ↦ ?_⟩
    have hza : z.unop * a = 0 := by
      have h1 := congrArg MulOpposite.unop (hz (MulOpposite.op a) rfl)
      simpa using h1
    exact ⟨⟨z.unop, fun s hs ↦ by rw [Set.mem_singleton_iff.mp hs]; exact hza⟩, Subtype.ext rfl⟩
  exact LinearMap.length_eq_of_bijective l hbij

private theorem zetaR_eq_zetaL_op (a : A) : zetaR a = zetaL (MulOpposite.op a) := by
  rw [zetaR_def, zetaL_def, xiR_eq_xiL_op, varrhoR_eq_varrhoL_op]

end OpTransfer

section SemiprimeZeta

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

private theorem varrhoL_le_xiL_of_varrhoL_lt_top {a : A} (hvar : varrhoL a < ⊤) :
    varrhoL a ≤ xiL a := by
  have hRfin : IsRightFiniteOrder (ran ((Ideal.span {a} : Ideal A) : Set A)) := by
    rw [isRightFiniteOrder_iff_isFiniteLength_rightIdeal, ← Module.length_ne_top_iff]
    exact hvar.ne
  obtain ⟨p, hp_soc, hp_id, hp_ran⟩ :=
    exists_idempotent_rightSpan_eq_of_isRightFiniteOrder hRfin
  have ha_le : (Ideal.span {a} : Ideal A) ≤ Ideal.span {1 - p} := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      mem_span_one_sub_iff_mul_eq_zero hp_id]
    have hp_mem : p ∈ ran ((Ideal.span {a} : Ideal A) : Set A) := by
      rw [← hp_ran]; exact Submodule.subset_span rfl
    exact hp_mem a (Ideal.mem_span_singleton_self a)
  calc varrhoL a
      = Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) := by
          rw [varrhoL_def, varrho_def, hp_ran]
    _ = Module.length A (Ideal.span {p} : Ideal A) :=
          length_rightSpan_eq_length_span_of_mem_socle hp_soc
    _ = xi (Ideal.span {1 - p}) := by
          rw [xi_def]
          exact (quotientSpanOneSubEquiv p hp_id).length_eq.symm
    _ ≤ xiL a := xi_anti ha_le

/-- In a semiprime ring `A`, if `a` is weak⁺-Fredholm with `varrhoL a < ⊤`, then `0 ≤ zetaL a`. -/
theorem zetaL_nonneg {a : A} (hweak : IsWeakPlusFredholm a) (hvar : varrhoL a < ⊤) :
    0 ≤ zetaL a := by
  rw [zetaL_def, sub_nonneg, Int.ofNat_le]
  exact ENat.toNat_le_toNat (varrhoL_le_xiL_of_varrhoL_lt_top hvar) hweak.ne

/-- In a semiprime ring `A`, if `a` is weak⁺-Fredholm with `varrhoL a < ⊤`, then
`zetaL a = 0 ↔ IsSemiPlusFredholm a`. -/
theorem zetaL_eq_zero_iff_isSemiPlusFredholm {a : A}
    (hweak : IsWeakPlusFredholm a) (hvar : varrhoL a < ⊤) :
    zetaL a = 0 ↔ IsSemiPlusFredholm a := by
  rw [isSemiPlusFredholm_iff_isFredholmLeftIdeal_span, isFredholmLeftIdeal_iff_xi_le_varrho,
    zetaL_def, sub_eq_zero, Int.ofNat_inj]
  have heq_iff : (xiL a).toNat = (varrhoL a).toNat ↔ xiL a = varrhoL a := by
    have h1 := ENat.natCast_toNat hweak.ne
    have h2 := ENat.natCast_toNat hvar.ne
    constructor
    · intro h
      rw [← h1, ← h2, h]
    · intro h
      rw [h]
  rw [heq_iff, ← xiL_def]
  exact ⟨fun h ↦ ⟨h.le, hvar⟩,
    fun ⟨hle, _⟩ ↦ le_antisymm hle (varrhoL_le_xiL_of_varrhoL_lt_top hvar)⟩

/-- In a semiprime ring `A`, if `a` is weak⁻-Fredholm with `varrhoR a < ⊤`, then `0 ≤ zetaR a`. -/
theorem zetaR_nonneg {a : A} (hweak : IsWeakMinusFredholm a) (hvar : varrhoR a < ⊤) :
    0 ≤ zetaR a := by
  have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
  rw [zetaR_eq_zetaL_op]
  have hweakOp : IsWeakPlusFredholm (MulOpposite.op a) := by
    rw [isWeakPlusFredholm_iff, ← xiR_eq_xiL_op]; exact hweak
  exact zetaL_nonneg hweakOp (varrhoR_eq_varrhoL_op a ▸ hvar)

/-- In a semiprime ring `A`, if `a` is weak⁻-Fredholm with `varrhoR a < ⊤`, then
`zetaR a = 0 ↔ IsSemiMinusFredholm a`. -/
theorem zetaR_eq_zero_iff_isSemiMinusFredholm {a : A}
    (hweak : IsWeakMinusFredholm a) (hvar : varrhoR a < ⊤) :
    zetaR a = 0 ↔ IsSemiMinusFredholm a := by
  have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
  rw [zetaR_eq_zetaL_op]
  have hweakOp : IsWeakPlusFredholm (MulOpposite.op a) := by
    rw [isWeakPlusFredholm_iff, ← xiR_eq_xiL_op]; exact hweak
  have hvarOp : varrhoL (MulOpposite.op a) < ⊤ := varrhoR_eq_varrhoL_op a ▸ hvar
  rw [zetaL_eq_zero_iff_isSemiPlusFredholm hweakOp hvarOp, isSemiPlusFredholm_iff,
    isSemiMinusFredholm_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b.unop, ?_⟩
    rw [mem_socle_iff_mem_rightSocle]
    have hmap := TauCeti.socle_map_equiv (opRightEquiv A)
    rw [← hmap, Submodule.mem_map] at hb
    rcases hb with ⟨y, hy, hy_eq⟩
    have hy1 : y = 1 - a * b.unop := MulOpposite.op_injective (by
      simpa [opRightEquiv_apply, MulOpposite.op_sub, MulOpposite.op_mul] using hy_eq)
    rwa [hy1] at hy
  · rintro ⟨b, hb⟩
    refine ⟨MulOpposite.op b, ?_⟩
    rw [mem_socle_iff_mem_rightSocle] at hb
    have hmap := TauCeti.socle_map_equiv (opRightEquiv A)
    have hmem : opRightEquiv A (1 - a * b) ∈ TauCeti.socle Aᵐᵒᵖ Aᵐᵒᵖ := by
      rw [← hmap]; exact Submodule.mem_map_of_mem hb
    simpa [opRightEquiv_apply, MulOpposite.op_sub, MulOpposite.op_mul] using hmem

end SemiprimeZeta

section ModuleFredholm

variable {R : Type*} [Ring R]

/-- An `R`-linear map `φ : M₁ →ₗ[R] M₂` is *Fredholm* if both `ker φ` and `M₂ ⧸ range φ` have
finite module length. -/
@[expose] def IsFredholmLinearMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) : Prop :=
  Module.length R (LinearMap.ker φ) < ⊤ ∧ Module.length R (M₂ ⧸ LinearMap.range φ) < ⊤

/-- The *index*
$\mathrm{ind}(\varphi) = \mathrm{len}_R(\ker \varphi) - \mathrm{len}_R(\mathrm{coker}\,\varphi)
\in \mathbb{Z}$ of an `R`-linear map `φ`, totalized via `ENat.toNat` (meaningful when
`IsFredholmLinearMap φ`). -/
@[expose] noncomputable def moduleInd {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) : ℤ :=
  ((Module.length R (LinearMap.ker φ)).toNat : ℤ) -
    ((Module.length R (M₂ ⧸ LinearMap.range φ)).toNat : ℤ)

/-- Unfolding lemma for `IsFredholmLinearMap`. -/
theorem isFredholmLinearMap_def {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) :
    IsFredholmLinearMap φ =
      (Module.length R (LinearMap.ker φ) < ⊤ ∧ Module.length R (M₂ ⧸ LinearMap.range φ) < ⊤) :=
  rfl

/-- Unfolding lemma for `moduleInd`. -/
theorem moduleInd_def {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (φ : M₁ →ₗ[R] M₂) :
    moduleInd φ = ((Module.length R (LinearMap.ker φ)).toNat : ℤ) -
      ((Module.length R (M₂ ⧸ LinearMap.range φ)).toNat : ℤ) := rfl

/-- Composition of Fredholm `R`-linear maps is Fredholm and satisfies index additivity
`moduleInd (ψ ∘ₗ φ) = moduleInd ψ + moduleInd φ` (Xiong 2020, Theorem 4). -/
theorem isFredholmLinearMap_comp_and_moduleInd_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    {φ : M₁ →ₗ[R] M₂} {ψ : M₂ →ₗ[R] M₃}
    (hφ : IsFredholmLinearMap φ) (hψ : IsFredholmLinearMap ψ) :
    IsFredholmLinearMap (ψ ∘ₗ φ) ∧ moduleInd (ψ ∘ₗ φ) = moduleInd ψ + moduleInd φ := by
  let K₁ : Submodule R M₁ := LinearMap.ker φ
  let K₂ : Submodule R M₂ := LinearMap.ker ψ
  let K : Submodule R M₁ := LinearMap.ker (ψ ∘ₗ φ)
  let I : Submodule R M₂ := LinearMap.range φ ⊓ LinearMap.ker ψ
  let C₁ := M₂ ⧸ LinearMap.range φ
  let C₂ := M₃ ⧸ LinearMap.range ψ
  let C := M₃ ⧸ LinearMap.range (ψ ∘ₗ φ)
  -- Sequence 1: 0 → K₁ → K → I → 0
  let ι₁ : K₁ →ₗ[R] K :=
    { toFun := fun x ↦ ⟨x.1, by simp [K, LinearMap.mem_ker]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let π₁ : K →ₗ[R] I :=
    { toFun := fun x ↦ ⟨φ x.1, ⟨LinearMap.mem_range_self φ x.1, x.2⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add φ u.1 v.1)
      map_smul' := fun r u ↦ Subtype.ext (map_smul φ r u.1) }
  have hι₁_inj : Function.Injective ι₁ := fun u v h ↦
    Subtype.ext (congrArg (fun z : K ↦ (z : M₁)) h)
  have hπ₁_surj : Function.Surjective π₁ := by
    rintro ⟨y, ⟨x, rfl⟩, hy⟩
    exact ⟨⟨x, hy⟩, rfl⟩
  have hex₁ : Function.Exact ι₁ π₁ := by
    rw [LinearMap.exact_iff]
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, π₁, ι₁, K₁, K, I]
    exact ⟨fun hx0 ↦ ⟨⟨x, hx0⟩, rfl⟩, fun ⟨⟨u, hu⟩, hux⟩ ↦ hux ▸ hu⟩
  have hlen_K : Module.length R K = Module.length R K₁ + Module.length R I :=
    Module.length_eq_add_of_exact ι₁ π₁ hι₁_inj hπ₁_surj hex₁
  -- Sequence 2: 0 → I → K₂ → K₂ ⧸ Submodule.comap K₂.subtype I → 0
  let I_K₂ : Submodule R K₂ := Submodule.comap K₂.subtype I
  have hI_equiv : I ≃ₗ[R] I_K₂ :=
    { toFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ ⟨z.1.1, z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hlen_K₂ : Module.length R K₂ = Module.length R I + Module.length R (K₂ ⧸ I_K₂) := by
    rw [hI_equiv.length_eq]
    exact Module.length_eq_add_of_exact I_K₂.subtype I_K₂.mkQ
      I_K₂.injective_subtype I_K₂.mkQ_surjective (LinearMap.exact_subtype_mkQ I_K₂)
  -- Sequence 3: 0 → (K₂ ⧸ I_K₂) → C₁ → Q → 0
  let Q : Submodule R C := Submodule.map (LinearMap.range (ψ ∘ₗ φ)).mkQ (LinearMap.range ψ)
  let θ : C₁ →ₗ[R] Q :=
    Submodule.liftQ (LinearMap.range φ)
      { toFun := fun y ↦ ⟨(LinearMap.range (ψ ∘ₗ φ)).mkQ (ψ y),
          Submodule.mem_map_of_mem (LinearMap.mem_range_self ψ y)⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [map_add])
        map_smul' := fun r u ↦ Subtype.ext (by simp [map_smul]) }
      fun y hy ↦ by
        rcases hy with ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change (LinearMap.range (ψ ∘ₗ φ)).mkQ (ψ (φ x)) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, rfl⟩
  have hθ_surj : Function.Surjective θ := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_map.mp hz with ⟨w, ⟨y, rfl⟩, rfl⟩
    exact ⟨(LinearMap.range φ).mkQ y, rfl⟩
  let κ : K₂ →ₗ[R] C₁ := (LinearMap.range φ).mkQ.comp K₂.subtype
  have hker_κ : LinearMap.ker κ = I_K₂ := by
    ext ⟨y, hy⟩
    change (LinearMap.range φ).mkQ y = 0 ↔ y ∈ LinearMap.range φ ⊓ LinearMap.ker ψ
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_inf]
    exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩
  have hrange_κ : LinearMap.range κ = LinearMap.ker θ := by
    ext q
    obtain ⟨y, rfl⟩ := (LinearMap.range φ).mkQ_surjective q
    change (∃ z : K₂, (LinearMap.range φ).mkQ z.1 = (LinearMap.range φ).mkQ y) ↔
      (⟨(LinearMap.range (ψ ∘ₗ φ)).mkQ (ψ y),
        Submodule.mem_map_of_mem (LinearMap.mem_range_self ψ y)⟩ : Q) = 0
    rw [Subtype.ext_iff]
    change (∃ z : K₂, (LinearMap.range φ).mkQ z.1 = (LinearMap.range φ).mkQ y) ↔
      (LinearMap.range (ψ ∘ₗ φ)).mkQ (ψ y) = 0
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨z, hz⟩, hzy⟩
      have hyz : y - z ∈ LinearMap.range φ := by
        simpa using (LinearMap.range φ).neg_mem hzy
      rcases hyz with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have hy_eq : y = z + φ x := eq_add_of_sub_eq' hx.symm
      rw [LinearMap.comp_apply, hy_eq, map_add, hz, zero_add]
    · rintro ⟨x, hx⟩
      rw [LinearMap.comp_apply] at hx
      refine ⟨⟨y - φ x, ?_⟩, ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hx, sub_self]
      · have hdiff : (y - φ x) - y = -φ x := by abel
        rw [hdiff]
        exact (LinearMap.range φ).neg_mem ⟨x, rfl⟩
  have hquot_ker : (K₂ ⧸ I_K₂) ≃ₗ[R] LinearMap.ker θ :=
    (Submodule.quotEquivOfEq _ _ hker_κ.symm).trans
      ((LinearMap.quotKerEquivRange κ).trans (LinearEquiv.ofEq _ _ hrange_κ))
  have hlen_C₁ : Module.length R C₁ = Module.length R (K₂ ⧸ I_K₂) + Module.length R Q := by
    rw [hquot_ker.length_eq]
    exact Module.length_eq_add_of_exact (LinearMap.ker θ).subtype θ
      (LinearMap.ker θ).injective_subtype hθ_surj
      (by rw [LinearMap.exact_iff]; ext z; simp [LinearMap.mem_ker])
  -- Sequence 4: 0 → Q → C → C₂ → 0
  let π₄ : C →ₗ[R] C₂ := Submodule.factor (LinearMap.range_comp_le_range φ ψ)
  have hπ₄_surj : Function.Surjective π₄ := Submodule.factor_surjective _
  have hker_π₄ : LinearMap.ker π₄ = Q := by
    ext q
    obtain ⟨w, rfl⟩ := (LinearMap.range (ψ ∘ₗ φ)).mkQ_surjective q
    change (LinearMap.range ψ).mkQ w = 0 ↔ (LinearMap.range (ψ ∘ₗ φ)).mkQ w ∈ Q
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simp only [Q, Submodule.mem_map, Submodule.mkQ_apply, Submodule.Quotient.eq]
    constructor
    · intro hw
      exact ⟨w, hw, by rw [sub_self]; exact (LinearMap.range (ψ ∘ₗ φ)).zero_mem⟩
    · rintro ⟨u, hu, huw⟩
      have hsub := (LinearMap.range ψ).sub_mem hu
        (LinearMap.range_comp_le_range φ ψ huw)
      simpa using hsub
  have hlen_C : Module.length R C = Module.length R Q + Module.length R C₂ := by
    rw [← hker_π₄]
    exact Module.length_eq_add_of_exact (LinearMap.ker π₄).subtype π₄
      (LinearMap.ker π₄).injective_subtype hπ₄_surj
      (by rw [LinearMap.exact_iff]; ext z; simp [LinearMap.mem_ker])
  -- Finiteness of K and C
  have hI_fin : Module.length R I < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective _)) hψ.1
  have hK_fin : Module.length R K < ⊤ := by
    rw [hlen_K]
    exact WithTop.add_lt_top.mpr ⟨hφ.1, hI_fin⟩
  have hQ_fin : Module.length R Q < ⊤ :=
    lt_of_le_of_lt (Module.length_le_of_surjective θ hθ_surj) hφ.2
  have hC_fin : Module.length R C < ⊤ := by
    rw [hlen_C]
    exact WithTop.add_lt_top.mpr ⟨hQ_fin, hψ.2⟩
  have hq_fin : Module.length R (K₂ ⧸ I_K₂) < ⊤ := by
    rw [hquot_ker.length_eq]
    exact lt_of_le_of_lt (Module.length_le_of_injective (LinearMap.ker θ).subtype
      (LinearMap.ker θ).injective_subtype) hφ.2
  -- Extract natural number equations and conclude by `omega`
  have ha : (Module.length R K).toNat =
      (Module.length R K₁).toNat + (Module.length R I).toNat := by
    rw [hlen_K, ENat.toNat_add hφ.1.ne hI_fin.ne]
  have ha₂ : (Module.length R K₂).toNat =
      (Module.length R I).toNat + (Module.length R (K₂ ⧸ I_K₂)).toNat := by
    rw [hlen_K₂, ENat.toNat_add hI_fin.ne hq_fin.ne]
  have hb₁ : (Module.length R C₁).toNat =
      (Module.length R (K₂ ⧸ I_K₂)).toNat + (Module.length R Q).toNat := by
    rw [hlen_C₁, ENat.toNat_add hq_fin.ne hQ_fin.ne]
  have hb : (Module.length R C).toNat =
      (Module.length R Q).toNat + (Module.length R C₂).toNat := by
    rw [hlen_C, ENat.toNat_add hQ_fin.ne hψ.2.ne]
  refine ⟨⟨hK_fin, hC_fin⟩, ?_⟩
  rw [moduleInd_def, moduleInd_def, moduleInd_def]
  change ((Module.length R K).toNat : ℤ) - ((Module.length R C).toNat : ℤ) =
    (((Module.length R K₂).toNat : ℤ) - ((Module.length R C₂).toNat : ℤ)) +
      (((Module.length R K₁).toNat : ℤ) - ((Module.length R C₁).toNat : ℤ))
  omega

/-- Index additivity for the composition of Fredholm `R`-linear maps. -/
theorem moduleInd_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    {φ : M₁ →ₗ[R] M₂} {ψ : M₂ →ₗ[R] M₃}
    (hφ : IsFredholmLinearMap φ) (hψ : IsFredholmLinearMap ψ) :
    moduleInd (ψ ∘ₗ φ) = moduleInd ψ + moduleInd φ :=
  (isFredholmLinearMap_comp_and_moduleInd_comp hφ hψ).2

end ModuleFredholm

section ZetaAdditivity

variable {A : Type*} [Ring A]

private lemma mulRight_isFredholm_and_ind (a : A)
    (hweak : IsWeakPlusFredholm a) (hvar : varrhoR a < ⊤) :
    IsFredholmLinearMap (LinearMap.mulRight A a) ∧
      moduleInd (LinearMap.mulRight A a) = ((varrhoR a).toNat : ℤ) - ((xiL a).toNat : ℤ) := by
  have hker : LinearMap.ker (LinearMap.mulRight A a) = (lan {a} : Ideal A) := by
    ext x
    simp [LinearMap.mem_ker, mem_lan_iff]
  have hrange : LinearMap.range (LinearMap.mulRight A a) = (Ideal.span {a} : Ideal A) := by
    ext x
    simp [LinearMap.mem_range, mem_ideal_span_singleton_iff]
  have hlen_ker : Module.length A (LinearMap.ker (LinearMap.mulRight A a)) = varrhoR a := by
    rw [hker, varrhoR_eq_length_lan]
  have hlen_coker : Module.length A (A ⧸ LinearMap.range (LinearMap.mulRight A a)) = xiL a := by
    rw [hrange, xiL_def, xi_def]
  refine ⟨⟨hlen_ker ▸ hvar, hlen_coker ▸ hweak⟩, ?_⟩
  rw [moduleInd_def, hlen_ker, hlen_coker]

private lemma mulLeft_isFredholm_and_ind (a : A)
    (hweak : IsWeakMinusFredholm a) (hvar : varrhoL a < ⊤) :
    let φ : A →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun x ↦ a * x
        map_add' := mul_add a
        map_smul' := fun r x ↦ by
          change a * (x * r.unop) = (a * x) * r.unop
          rw [mul_assoc] }
    IsFredholmLinearMap φ ∧ moduleInd φ = ((varrhoL a).toNat : ℤ) - ((xiR a).toNat : ℤ) := by
  dsimp only
  let φ : A →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun x ↦ a * x
      map_add' := mul_add a
      map_smul' := fun r x ↦ by
        change a * (x * r.unop) = (a * x) * r.unop
        rw [mul_assoc] }
  have hker : LinearMap.ker φ = (ran {a} : Submodule Aᵐᵒᵖ A) := by
    ext x
    simp [φ, LinearMap.mem_ker, mem_ran_iff]
  have hrange : LinearMap.range φ = (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) := by
    ext x
    simp [φ, LinearMap.mem_range, mem_rightSpan_singleton_iff]
  have hlen_ker : Module.length Aᵐᵒᵖ (LinearMap.ker φ) = varrhoL a := by
    rw [hker, varrhoL_eq_length_ran]
  have hlen_coker : Module.length Aᵐᵒᵖ (A ⧸ LinearMap.range φ) = xiR a := by
    rw [hrange, xiR_def, rightXi_def]
  refine ⟨⟨hlen_ker ▸ hvar, hlen_coker ▸ hweak⟩, ?_⟩
  rw [moduleInd_def, hlen_ker, hlen_coker]

/-- Additivity of the total defect `zetaL + zetaR` on products of weak-Fredholm elements `a, b`
with finite `varrhoL` and `varrhoR`. -/
theorem zetaL_add_zetaR_mul {a b : A}
    (ha : IsWeakFredholm a) (hb : IsWeakFredholm b)
    (hvaL : varrhoL a < ⊤) (hvaR : varrhoR a < ⊤)
    (hvbL : varrhoL b < ⊤) (hvbR : varrhoR b < ⊤) :
    zetaL (a * b) + zetaR (a * b) = zetaL a + zetaR a + zetaL b + zetaR b := by
  obtain ⟨hφ_fred, hφ_ind⟩ := mulRight_isFredholm_and_ind a ha.1 hvaR
  obtain ⟨hψ_fred, hψ_ind⟩ := mulRight_isFredholm_and_ind b hb.1 hvbR
  have hcomp_eq : LinearMap.mulRight A b ∘ₗ LinearMap.mulRight A a =
      LinearMap.mulRight A (a * b) :=
    LinearMap.ext fun x ↦ mul_assoc x a b
  obtain ⟨hψφ_fred, hψφ_ind⟩ := isFredholmLinearMap_comp_and_moduleInd_comp hφ_fred hψ_fred
  rw [hcomp_eq] at hψφ_fred hψφ_ind
  have hab_weak : IsWeakFredholm (a * b) := ha.mul hb
  have hker_ab : LinearMap.ker (LinearMap.mulRight A (a * b)) = (lan {a * b} : Ideal A) := by
    ext x
    change x * (a * b) = 0 ↔ ∀ s ∈ ({a * b} : Set A), x * s = 0
    simp
  have hvaR_ab : varrhoR (a * b) < ⊤ := by
    rw [varrhoR_eq_length_lan, ← hker_ab]; exact hψφ_fred.1
  obtain ⟨_, hab_indR⟩ := mulRight_isFredholm_and_ind (a * b) hab_weak.1 hvaR_ab
  -- Right multiplication in `Aᵐᵒᵖ`
  let φ' : A →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun x ↦ b * x
      map_add' := mul_add b
      map_smul' := fun r x ↦ by
        change b * (x * r.unop) = (b * x) * r.unop; rw [mul_assoc] }
  let ψ' : A →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun x ↦ a * x
      map_add' := mul_add a
      map_smul' := fun r x ↦ by
        change a * (x * r.unop) = (a * x) * r.unop; rw [mul_assoc] }
  let ψφ' : A →ₗ[Aᵐᵒᵖ] A :=
    { toFun := fun x ↦ (a * b) * x
      map_add' := mul_add (a * b)
      map_smul' := fun r x ↦ by
        change (a * b) * (x * r.unop) = ((a * b) * x) * r.unop
        exact (mul_assoc (a * b) x _).symm }
  have hcomp'_eq : ψ' ∘ₗ φ' = ψφ' := LinearMap.ext fun x ↦ (mul_assoc a b x).symm
  obtain ⟨hφ'_fred, hφ'_ind⟩ := mulLeft_isFredholm_and_ind b hb.2 hvbL
  obtain ⟨hψ'_fred, hψ'_ind⟩ := mulLeft_isFredholm_and_ind a ha.2 hvaL
  obtain ⟨hψφ'_fred, hψφ'_ind⟩ := isFredholmLinearMap_comp_and_moduleInd_comp hφ'_fred hψ'_fred
  rw [hcomp'_eq] at hψφ'_fred hψφ'_ind
  have hker'_ab : LinearMap.ker ψφ' = (ran {a * b} : Submodule Aᵐᵒᵖ A) := by
    ext x; simp [ψφ', LinearMap.mem_ker, mem_ran_iff]
  have hvaL_ab : varrhoL (a * b) < ⊤ := by
    rw [varrhoL_eq_length_ran, ← hker'_ab]; exact hψφ'_fred.1
  obtain ⟨_, hab_indL⟩ := mulLeft_isFredholm_and_ind (a * b) hab_weak.2 hvaL_ab
  rw [zetaL_def, zetaR_def, zetaL_def, zetaR_def, zetaL_def, zetaR_def]
  have h1 : ((varrhoR (a * b)).toNat : ℤ) - ((xiL (a * b)).toNat : ℤ) =
      (((varrhoR b).toNat : ℤ) - ((xiL b).toNat : ℤ)) +
        (((varrhoR a).toNat : ℤ) - ((xiL a).toNat : ℤ)) := by
    rw [← hab_indR, hψφ_ind, hψ_ind, hφ_ind]
  have h2 : ((varrhoL (a * b)).toNat : ℤ) - ((xiR (a * b)).toNat : ℤ) =
      (((varrhoL a).toNat : ℤ) - ((xiR a).toNat : ℤ)) +
        (((varrhoL b).toNat : ℤ) - ((xiR b).toNat : ℤ)) := by
    rw [← hab_indL, hψφ'_ind, hψ'_ind, hφ'_ind]
  omega

/-- In a semiprime ring `A`, if `a, b` are weak-Fredholm with finite `varrhoL` and `varrhoR`, and
`zetaL (a * b) ≤ 1` and `zetaR (a * b) ≤ 1`, then `a` is Fredholm, or `b` is Fredholm, or both
`a` and `b` are semi-Fredholm. -/
theorem isFredholmElem_or_isSemiFredholm_of_zeta_le_one [IsSemiprimeRing A] {a b : A}
    (ha : IsWeakFredholm a) (hb : IsWeakFredholm b)
    (hvaL : varrhoL a < ⊤) (hvaR : varrhoR a < ⊤)
    (hvbL : varrhoL b < ⊤) (hvbR : varrhoR b < ⊤)
    (hzL : zetaL (a * b) ≤ 1) (hzR : zetaR (a * b) ≤ 1) :
    IsFredholmElem a ∨ IsFredholmElem b ∨ (IsSemiFredholm a ∧ IsSemiFredholm b) := by
  have hadd := zetaL_add_zetaR_mul ha hb hvaL hvaR hvbL hvbR
  have hzaL : 0 ≤ zetaL a := zetaL_nonneg ha.1 hvaL
  have hzaR : 0 ≤ zetaR a := zetaR_nonneg ha.2 hvaR
  have hzbL : 0 ≤ zetaL b := zetaL_nonneg hb.1 hvbL
  have hzbR : 0 ≤ zetaR b := zetaR_nonneg hb.2 hvbR
  have hsum_le : zetaL a + zetaR a + zetaL b + zetaR b ≤ 2 := by omega
  have ha_plus : zetaL a = 0 → IsSemiPlusFredholm a :=
    (zetaL_eq_zero_iff_isSemiPlusFredholm ha.1 hvaL).mp
  have ha_minus : zetaR a = 0 → IsSemiMinusFredholm a :=
    (zetaR_eq_zero_iff_isSemiMinusFredholm ha.2 hvaR).mp
  have hb_plus : zetaL b = 0 → IsSemiPlusFredholm b :=
    (zetaL_eq_zero_iff_isSemiPlusFredholm hb.1 hvbL).mp
  have hb_minus : zetaR b = 0 → IsSemiMinusFredholm b :=
    (zetaR_eq_zero_iff_isSemiMinusFredholm hb.2 hvbR).mp
  by_cases ha0 : zetaL a = 0 ∧ zetaR a = 0
  · exact Or.inl (isFredholmElem_iff_semiPlus_and_semiMinus.mpr ⟨ha_plus ha0.1, ha_minus ha0.2⟩)
  · by_cases hb0 : zetaL b = 0 ∧ zetaR b = 0
    · exact Or.inr (Or.inl
        (isFredholmElem_iff_semiPlus_and_semiMinus.mpr ⟨hb_plus hb0.1, hb_minus hb0.2⟩))
    · refine Or.inr (Or.inr ⟨?_, ?_⟩)
      · by_cases haL0 : zetaL a = 0
        · exact Or.inl (ha_plus haL0)
        · have haR0 : zetaR a = 0 := by omega
          exact Or.inr (ha_minus haR0)
      · by_cases hbL0 : zetaL b = 0
        · exact Or.inl (hb_plus hbL0)
        · have hbR0 : zetaR b = 0 := by omega
          exact Or.inr (hb_minus hbR0)

/-- Helper: powers of a weak-Fredholm element with finite `varrhoL, varrhoR` inherit those
properties and multiply `zetaL + zetaR` by `n`. -/
private theorem pow_weakFredholm_props {s : A}
    (hs : IsWeakFredholm s) (hvL : varrhoL s < ⊤) (hvR : varrhoR s < ⊤) :
    ∀ n : ℕ, 1 ≤ n →
      IsWeakFredholm (s ^ n) ∧ varrhoL (s ^ n) < ⊤ ∧ varrhoR (s ^ n) < ⊤ ∧
        zetaL (s ^ n) + zetaR (s ^ n) = (n : ℤ) * (zetaL s + zetaR s) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by simpa using hs, by simpa using hvL, by simpa using hvR, by simp⟩
  | succ k hk ih =>
    rcases ih with ⟨hwk, hvLk, hvRk, hzk⟩
    have hpow : s ^ (k + 1) = s ^ k * s := pow_succ s k
    have hw_next : IsWeakFredholm (s ^ (k + 1)) := hpow ▸ hwk.mul hs
    obtain ⟨hφ_fred, _⟩ := mulRight_isFredholm_and_ind (s ^ k) hwk.1 hvRk
    obtain ⟨hψ_fred, _⟩ := mulRight_isFredholm_and_ind s hs.1 hvR
    have hcomp_eq : LinearMap.mulRight A s ∘ₗ LinearMap.mulRight A (s ^ k) =
        LinearMap.mulRight A (s ^ (k + 1)) :=
      LinearMap.ext fun x ↦ by simp [hpow, mul_assoc]
    obtain ⟨hψφ_fred, _⟩ := isFredholmLinearMap_comp_and_moduleInd_comp hφ_fred hψ_fred
    rw [hcomp_eq] at hψφ_fred
    have hvR_next : varrhoR (s ^ (k + 1)) < ⊤ := by
      have hker : LinearMap.ker (LinearMap.mulRight A (s ^ (k + 1))) =
          (lan {s ^ (k + 1)} : Ideal A) := by
        ext x; simp [LinearMap.mem_ker, mem_lan_iff]
      rw [varrhoR_eq_length_lan, ← hker]
      exact hψφ_fred.1
    let φ' : A →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun x ↦ s * x
        map_add' := mul_add s
        map_smul' := fun r x ↦ by
          change s * (x * r.unop) = (s * x) * r.unop; rw [mul_assoc] }
    let ψ' : A →ₗ[Aᵐᵒᵖ] A :=
      { toFun := fun x ↦ (s ^ k) * x
        map_add' := mul_add (s ^ k)
        map_smul' := fun r x ↦ by
          change (s ^ k) * (x * r.unop) = ((s ^ k) * x) * r.unop; rw [mul_assoc] }
    obtain ⟨hφ'_fred, _⟩ := mulLeft_isFredholm_and_ind s hs.2 hvL
    obtain ⟨hψ'_fred, _⟩ := mulLeft_isFredholm_and_ind (s ^ k) hwk.2 hvLk
    obtain ⟨hψφ'_fred, _⟩ := isFredholmLinearMap_comp_and_moduleInd_comp hφ'_fred hψ'_fred
    have hvL_next : varrhoL (s ^ (k + 1)) < ⊤ := by
      have hker : LinearMap.ker (ψ' ∘ₗ φ') = (ran {s ^ (k + 1)} : Submodule Aᵐᵒᵖ A) := by
        ext x
        simp [ψ', φ', LinearMap.mem_ker, mem_ran_iff, hpow, mul_assoc]
      rw [varrhoL_eq_length_ran, ← hker]
      exact hψφ'_fred.1
    have hz_next : zetaL (s ^ (k + 1)) + zetaR (s ^ (k + 1)) =
        ((k + 1 : ℕ) : ℤ) * (zetaL s + zetaR s) := by
      rw [hpow, zetaL_add_zetaR_mul hwk hs hvLk hvRk hvL hvR, hzk]
      push_cast
      ring
    exact ⟨hw_next, hvL_next, hvR_next, hz_next⟩

/-- If `a` is weak-Fredholm with finite `varrhoL a` and `varrhoR a`, and `s ^ n = a` for `1 ≤ n`,
then `(n : ℤ) ∣ zetaL a + zetaR a`. -/
theorem dvd_zetaL_add_zetaR_of_pow_eq {a s : A} {n : ℕ} (hn : 1 ≤ n)
    (ha : IsWeakFredholm a) (hvaL : varrhoL a < ⊤) (hvaR : varrhoR a < ⊤)
    (hpow : s ^ n = a) :
    (n : ℤ) ∣ zetaL a + zetaR a := by
  cases n with
  | zero => omega
  | succ k =>
    have hspanL : (Ideal.span {a} : Ideal A) ≤ Ideal.span {s} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [← hpow, pow_succ]
        exact Ideal.mul_mem_left _ (s ^ k) (Ideal.mem_span_singleton_self s)))
    have hspanR : (Submodule.span Aᵐᵒᵖ {a} : Submodule Aᵐᵒᵖ A) ≤ Submodule.span Aᵐᵒᵖ {s} :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, ← hpow, pow_succ', mem_rightSpan_singleton_iff]
        exact ⟨s ^ k, rfl⟩))
    have hs : IsWeakFredholm s :=
      ⟨lt_of_le_of_lt (xi_anti hspanL) ha.1, lt_of_le_of_lt (rightXi_anti hspanR) ha.2⟩
    have hvL : varrhoL s < ⊤ := lt_of_le_of_lt (varrho_anti hspanL) hvaL
    have hvR : varrhoR s < ⊤ := lt_of_le_of_lt (rightVarRho_anti hspanR) hvaR
    refine ⟨zetaL s + zetaR s, ?_⟩
    rw [← hpow]
    exact (pow_weakFredholm_props hs hvL hvR (k + 1) (Nat.succ_pos k)).2.2.2

/-- In a semiprime ring `A`, if a weak-Fredholm element `a` with finite `varrhoL a` and `varrhoR a`
admits an `n`-th root for arbitrarily large `n`, then `a` is Fredholm. -/
theorem isFredholmElem_of_forall_exists_root [IsSemiprimeRing A] {a : A}
    (ha : IsWeakFredholm a) (hvaL : varrhoL a < ⊤) (hvaR : varrhoR a < ⊤)
    (hroots : ∀ N : ℕ, ∃ n > N, ∃ s : A, s ^ n = a) :
    IsFredholmElem a := by
  let M : ℕ := (zetaL a + zetaR a).natAbs
  obtain ⟨n, hn_gt, s, hpow⟩ := hroots M
  have hn1 : 1 ≤ n := by omega
  have hdvd : (n : ℤ) ∣ zetaL a + zetaR a :=
    dvd_zetaL_add_zetaR_of_pow_eq hn1 ha hvaL hvaR hpow
  have hsum0 : zetaL a + zetaR a = 0 := by
    by_contra hne
    have hpos : 0 < (zetaL a + zetaR a).natAbs := Int.natAbs_pos.mpr hne
    have hle : n ≤ (zetaL a + zetaR a).natAbs :=
      Nat.le_of_dvd hpos (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hzL0 : 0 ≤ zetaL a := zetaL_nonneg ha.1 hvaL
  have hzR0 : 0 ≤ zetaR a := zetaR_nonneg ha.2 hvaR
  have hL0 : zetaL a = 0 := by omega
  have hR0 : zetaR a = 0 := by omega
  exact isFredholmElem_iff_semiPlus_and_semiMinus.mpr
    ⟨(zetaL_eq_zero_iff_isSemiPlusFredholm ha.1 hvaL).mp hL0,
     (zetaR_eq_zero_iff_isSemiMinusFredholm ha.2 hvaR).mp hR0⟩

end ZetaAdditivity

end ZetaAndIndex

end

end Papers.arxiv_2404_09224
