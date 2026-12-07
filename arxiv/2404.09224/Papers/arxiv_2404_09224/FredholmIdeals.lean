module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Ludwig, "Quotient Modules of Finite
   Length and Their Relation to Fredholm Elements in Semiprime Rings", arXiv:2404.09224 (v2),
   https://arxiv.org/abs/2404.09224v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2404_09224.Defs
public import Papers.arxiv_2404_09224.IdealOrder

import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Fredholm Left Ideals, Semisimplicity of Quotients, and Right Annihilator Rings

Formalizes the main Section 3 results on Fredholm left ideals from Niklas Ludwig, *"Quotient
Modules of Finite Length and Their Relation to Fredholm Elements in Semiprime Rings"*,
`arXiv:2404.09224v2`.

## Main declarations

- `Papers.arxiv_2404_09224.isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub`
  (`ch_fred_idp`).
- `Papers.arxiv_2404_09224.isSemiPlusFredholm_iff_isFredholmLeftIdeal_span`: `a` is
  semi⁺-Fredholm iff `Ideal.span {a}` is Fredholm (Corollary L108).
- `Papers.arxiv_2404_09224.isFredholmLeftIdeal_inf`,
  `Papers.arxiv_2404_09224.isFredholmLeftIdeal_iInf`: finite intersections (`inter_fred`).
- `Papers.arxiv_2404_09224.isFredholmLeftIdeal_iff_xi_le_varrho` (`ch_fred_len`) and
  `Papers.arxiv_2404_09224.xi_eq_varrho_of_isFredholmLeftIdeal`.
- `Papers.arxiv_2404_09224.isFredholmLeftIdeal_tfae` (`ch_fred_th`).
- `Papers.arxiv_2404_09224.isSemisimpleModule_quotient_tfae` (`ch_semisimple`) and
  `Papers.arxiv_2404_09224.IsFredholmLeftIdeal.isSemisimpleModule_quotient` (Corollary L221).
- `Papers.arxiv_2404_09224.rightAnnihilatorRing_tfae`: 4-way equivalence for right annihilator
  and semisimple rings (Proposition L228; Barnes 1966 / 1969).

## Source correspondence

- `article.tex` (`arXiv:2404.09224v2`): Section 3 (`L94-L239`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2404_09224

open Module Submodule

public section

section SemiprimeFredholm

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

/-- In a semiprime ring `A`, a left ideal `L` is Fredholm iff there exists an idempotent
`p ∈ TauCeti.socle A A` such that `L = Ideal.span {1 - p}`. -/
theorem isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub {L : Ideal A} :
    IsFredholmLeftIdeal L ↔
      ∃ p ∈ TauCeti.socle A A, IsIdempotentElem p ∧ L = Ideal.span {1 - p} := by
  constructor
  · rintro ⟨a, haL, ha_fred⟩
    have ha_plus : IsSemiPlusFredholm a :=
      (isFredholmElem_iff_semiPlus_and_semiMinus.mp ha_fred).1
    obtain ⟨q, hq_soc, hq_id, hqa_eq⟩ :=
      exists_idempotent_span_one_sub_of_isSemiPlusFredholm ha_plus
    have h1q_mem : 1 - q ∈ L := by
      have hsub : Ideal.span {1 - q} ≤ L := by
        rw [← hqa_eq, Ideal.span_le, Set.singleton_subset_iff]; exact haL
      exact hsub (Ideal.mem_span_singleton_self (1 - q))
    let L' : Ideal A := L ⊓ Ideal.span {q}
    have hL'_le_soc : L' ≤ TauCeti.socle A A :=
      inf_le_right.trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_soc))
    have hq_fin : Module.Finite A (Ideal.span {q} : Ideal A) :=
      Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton q)
    have : IsSemisimpleModule A (Ideal.span {q} : Ideal A) :=
      TauCeti.le_socle_iff_isSemisimpleModule.mp
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_soc))
    have : IsNoetherian A (Ideal.span {q} : Ideal A) :=
      ((IsSemisimpleModule.finite_tfae (R := A) (M := (Ideal.span {q} : Ideal A))).out 1 2).mp
        hq_fin
    have hL'_fg : L'.FG := by
      let Q : Submodule A A := (Ideal.span {q} : Ideal A)
      let sub : Submodule A Q := Submodule.comap Q.subtype L'
      have hsub_fg : sub.FG := IsNoetherian.noetherian sub
      have hmap : sub.map Q.subtype = L' := by
        rw [Submodule.map_comap_subtype]
        exact inf_of_le_right inf_le_right
      rw [← hmap]
      exact hsub_fg.map _
    obtain ⟨p'₀, _, hp'₀_id, hp'₀_eq⟩ :=
      exists_idempotent_span_eq_of_isFiniteOrder (isFiniteOrder_of_le_socle_of_fg hL'_le_soc hL'_fg)
    have hp'₀_q : p'₀ * q = p'₀ := by
      rw [← mem_span_singleton_iff_of_idemp hq_id]
      exact (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀).2
    let p' : A := q * p'₀
    have hp'_id : IsIdempotentElem p' := by
      change (q * p'₀) * (q * p'₀) = q * p'₀
      calc (q * p'₀) * (q * p'₀) = q * (p'₀ * q) * p'₀ := by noncomm_ring
        _ = q * p'₀ * p'₀ := by rw [hp'₀_q]
        _ = q * (p'₀ * p'₀) := mul_assoc _ _ _
        _ = q * p'₀ := by rw [hp'₀_id.eq]
    have hqp' : q * p' = p' := by
      change q * (q * p'₀) = q * p'₀; rw [← mul_assoc, hq_id.eq]
    have hp'q : p' * q = p' := by
      change (q * p'₀) * q = q * p'₀; rw [mul_assoc, hp'₀_q]
    have hp'_eq : (Ideal.span {p'} : Ideal A) = L' := by
      refine le_antisymm ?_ ?_
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        exact L'.mul_mem_left q (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀)
      · rw [← hp'₀_eq, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
          mem_span_singleton_iff_of_idemp hp'_id]
        change p'₀ * (q * p'₀) = p'₀
        rw [← mul_assoc, hp'₀_q, hp'₀_id.eq]
    let p : A := q - p'
    have hp_soc : p ∈ TauCeti.socle A A :=
      (TauCeti.socle A A).sub_mem hq_soc ((TauCeti.socle A A).smul_mem q
        (hL'_le_soc (hp'₀_eq ▸ Ideal.mem_span_singleton_self p'₀)))
    have hp_id : IsIdempotentElem p := by
      change (q - p') * (q - p') = q - p'
      calc (q - p') * (q - p') = q * q - q * p' - p' * q + p' * p' := by noncomm_ring
        _ = q - p' := by rw [hq_id.eq, hqp', hp'q, hp'_id.eq]; abel
    have hp'p : p' * p = 0 := by
      change p' * (q - p') = 0
      rw [mul_sub, hp'q, hp'_id.eq, sub_self]
    refine ⟨p, hp_soc, hp_id, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [mem_span_one_sub_iff_mul_eq_zero hp_id]
      have hxq_mem : x * q ∈ L' := by
        refine ⟨?_, mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩⟩
        have hx1q : x * (1 - q) ∈ L := L.mul_mem_left x h1q_mem
        have : x * q = x - x * (1 - q) := by noncomm_ring
        rw [this]
        exact L.sub_mem hx hx1q
      rw [← hp'_eq, mem_ideal_span_singleton_iff] at hxq_mem
      rcases hxq_mem with ⟨b, hb⟩
      calc x * p = x * (1 - q) * p + (x * q) * p := by noncomm_ring
        _ = x * ((1 - q) * (q - p')) + (b * p') * p := by
              rw [← hb]; dsimp only [p]; noncomm_ring
        _ = x * (q - q * q - (p' - q * p')) + b * (p' * p) := by noncomm_ring
        _ = 0 := by rw [hq_id.eq, hqp', hp'p, mul_zero]; noncomm_ring
    · intro x hx
      rw [mem_span_one_sub_iff_mul_eq_zero hp_id] at hx
      have hxq : x * q = x * p' := by
        have : x * p = x * q - x * p' := by simp only [p, mul_sub]
        rw [hx] at this
        exact sub_eq_zero.mp this.symm
      have hx1q : x * (1 - q) ∈ L := L.mul_mem_left x h1q_mem
      have hx_p' : x * p' ∈ L := by
        have : x * p' ∈ (Ideal.span {p'} : Ideal A) := mem_ideal_span_singleton_iff.mpr ⟨x, rfl⟩
        rw [hp'_eq] at this
        exact this.1
      have : x = x * (1 - q) + x * p' := by
        calc x = x * (1 - q) + x * q := by noncomm_ring
          _ = x * (1 - q) + x * p' := by rw [hxq]
      rw [this]
      exact L.add_mem hx1q hx_p'
  · rintro ⟨p, hp_soc, _, rfl⟩
    exact ⟨1 - p, Ideal.mem_span_singleton_self (1 - p),
      isFredholmElem_one_sub_of_mem_socle hp_soc⟩

/-- In a semiprime ring `A`, an element `a : A` is semi⁺-Fredholm iff the principal left ideal
`Ideal.span {a}` is Fredholm. -/
theorem isSemiPlusFredholm_iff_isFredholmLeftIdeal_span {a : A} :
    IsSemiPlusFredholm a ↔ IsFredholmLeftIdeal (Ideal.span {a} : Ideal A) := by
  constructor
  · intro ha
    obtain ⟨q, hq_soc, hq_id, hqa⟩ := exists_idempotent_span_one_sub_of_isSemiPlusFredholm ha
    exact isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨q, hq_soc, hq_id, hqa⟩
  · rintro ⟨x, hx, hx_fred⟩
    rcases mem_ideal_span_singleton_iff.mp hx with ⟨r, rfl⟩
    have hx_plus := (isFredholmElem_iff_semiPlus_and_semiMinus.mp hx_fred).1
    rw [isSemiPlusFredholm_iff] at hx_plus ⊢
    rcases hx_plus with ⟨b, hb⟩
    refine ⟨b * r, ?_⟩
    simpa [mul_assoc] using hb

/-- In a semiprime ring `A`, the intersection of two Fredholm left ideals is Fredholm. -/
theorem isFredholmLeftIdeal_inf {L L' : Ideal A}
    (hL : IsFredholmLeftIdeal L) (hL' : IsFredholmLeftIdeal L') :
    IsFredholmLeftIdeal (L ⊓ L') := by
  obtain ⟨p, hp_soc, hp_id, rfl⟩ :=
    isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hL
  obtain ⟨q, hq_soc, hq_id, rfl⟩ :=
    isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hL'
  have hpR : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) := by
    refine isRightFiniteOrder_of_le_socle_of_fg (fun x hx ↦ ?_) (Submodule.fg_span_singleton p)
    rcases mem_rightSpan_singleton_iff.mp hx with ⟨r, rfl⟩
    exact (isTwoSided_socle A).mul_mem_of_left r hp_soc
  have hqR : IsRightFiniteOrder (Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := by
    refine isRightFiniteOrder_of_le_socle_of_fg (fun x hx ↦ ?_) (Submodule.fg_span_singleton q)
    rcases mem_rightSpan_singleton_iff.mp hx with ⟨r, rfl⟩
    exact (isTwoSided_socle A).mul_mem_of_left r hq_soc
  obtain ⟨r, hr_soc, hr_id, hr_eq⟩ :=
    exists_idempotent_rightSpan_eq_of_isRightFiniteOrder (isRightFiniteOrder_sup hpR hqR)
  have hp_mem : p ∈ (Submodule.span Aᵐᵒᵖ {r} : Submodule Aᵐᵒᵖ A) := by
    rw [hr_eq]; exact Submodule.mem_sup_left (Submodule.subset_span rfl)
  have hq_mem : q ∈ (Submodule.span Aᵐᵒᵖ {r} : Submodule Aᵐᵒᵖ A) := by
    rw [hr_eq]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  have hr_mem : r ∈ (Submodule.span Aᵐᵒᵖ {p} ⊔ Submodule.span Aᵐᵒᵖ {q} : Submodule Aᵐᵒᵖ A) := by
    rw [← hr_eq]; exact Submodule.subset_span rfl
  have hrp : r * p = p := (mem_rightSpan_singleton_iff_of_idemp hr_id).mp hp_mem
  have hrq : r * q = q := (mem_rightSpan_singleton_iff_of_idemp hr_id).mp hq_mem
  refine isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨r, hr_soc, hr_id, ?_⟩
  ext x
  simp only [Ideal.mem_inf, mem_span_one_sub_iff_mul_eq_zero hp_id,
    mem_span_one_sub_iff_mul_eq_zero hq_id, mem_span_one_sub_iff_mul_eq_zero hr_id]
  constructor
  · rintro ⟨hxp, hxq⟩
    rcases Submodule.mem_sup.mp hr_mem with ⟨u, hu, v, hv, huv⟩
    rcases mem_rightSpan_singleton_iff.mp hu with ⟨s₁, rfl⟩
    rcases mem_rightSpan_singleton_iff.mp hv with ⟨s₂, rfl⟩
    calc x * r = x * (p * s₁ + q * s₂) := by rw [huv]
      _ = (x * p) * s₁ + (x * q) * s₂ := by noncomm_ring
      _ = 0 := by rw [hxp, hxq, zero_mul, zero_mul, add_zero]
  · intro hxr
    refine ⟨?_, ?_⟩
    · calc x * p = x * (r * p) := by rw [hrp]
        _ = (x * r) * p := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hxr, zero_mul]
    · calc x * q = x * (r * q) := by rw [hrq]
        _ = (x * r) * q := (mul_assoc _ _ _).symm
        _ = 0 := by rw [hxr, zero_mul]

/-- Any finite intersection of Fredholm left ideals is Fredholm. -/
theorem isFredholmLeftIdeal_iInf {ι : Type*} [Finite ι] {L : ι → Ideal A}
    (hL : ∀ i, IsFredholmLeftIdeal (L i)) : IsFredholmLeftIdeal (⨅ i, L i) := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, IsFredholmLeftIdeal (⨅ i ∈ s, L i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have htop : (⨅ i ∈ (∅ : Finset ι), L i) = ⊤ := by simp
    rw [htop]
    exact isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr
      ⟨0, (TauCeti.socle A A).zero_mem, IsIdempotentElem.zero,
        by rw [sub_zero, Ideal.span_singleton_one]⟩
  | @insert a s has ih =>
    rw [Finset.iInf_insert]
    exact isFredholmLeftIdeal_inf (hL a) ih

/-- In a semiprime ring `A`, a left ideal `L` is Fredholm iff `xi L ≤ varrho L` and
`varrho L < ⊤`. -/
theorem isFredholmLeftIdeal_iff_xi_le_varrho {L : Ideal A} :
    IsFredholmLeftIdeal L ↔ xi L ≤ varrho L ∧ varrho L < ⊤ := by
  constructor
  · intro hL
    obtain ⟨p, hp_soc, hp_id, rfl⟩ :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hL
    have hran : ran ((Ideal.span {1 - p} : Ideal A) : Set A) = Submodule.span Aᵐᵒᵖ {p} :=
      ran_span_one_sub hp_id
    have hxi : xi (Ideal.span {1 - p}) = Module.length A (Ideal.span {p} : Ideal A) := by
      rw [xi_def]
      exact (quotientSpanOneSubEquiv p hp_id).length_eq
    have hvar : varrho (Ideal.span {1 - p}) =
        Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {p} : Submodule Aᵐᵒᵖ A) := by
      rw [varrho_def, hran]
    have heq : xi (Ideal.span {1 - p}) = varrho (Ideal.span {1 - p}) := by
      rw [hxi, hvar]
      exact (length_rightSpan_eq_length_span_of_mem_socle hp_soc).symm
    have hfin : IsFiniteOrder (Ideal.span {p} : Ideal A) :=
      isFiniteOrder_of_le_socle_of_fg
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_soc))
        (Submodule.fg_span_singleton p)
    have hlt : varrho (Ideal.span {1 - p}) < ⊤ := by
      rw [← heq, hxi, ← idealOrder_eq_length]
      exact idealOrder_lt_top_iff.mpr hfin
    exact ⟨heq.le, hlt⟩
  · rintro ⟨hle, hlt⟩
    have hRfin : IsRightFiniteOrder (ran (L : Set A)) := by
      rw [isRightFiniteOrder_iff_isFiniteLength_rightIdeal, ← Module.length_ne_top_iff]
      exact hlt.ne
    obtain ⟨p, hp_soc, hp_id, hp_ran⟩ :=
      exists_idempotent_rightSpan_eq_of_isRightFiniteOrder hRfin
    let L' : Ideal A := Ideal.span {1 - p}
    have hL_le : L ≤ L' := by
      intro x hx
      rw [mem_span_one_sub_iff_mul_eq_zero hp_id]
      have hp_mem : p ∈ ran (L : Set A) := by rw [← hp_ran]; exact Submodule.subset_span rfl
      exact hp_mem x hx
    have hL'_var : varrho L' = varrho L := by
      rw [varrho_def, varrho_def, ran_span_one_sub hp_id, hp_ran]
    have hL'_xi : xi L' = varrho L := by
      rw [← hL'_var, xi_def, varrho_def, ran_span_one_sub hp_id,
        (quotientSpanOneSubEquiv p hp_id).length_eq]
      exact (length_rightSpan_eq_length_span_of_mem_socle hp_soc).symm
    let ν : (A ⧸ L) →ₗ[A] (A ⧸ L') := Submodule.factor hL_le
    have hν_surj : Function.Surjective ν := Submodule.factor_surjective hL_le
    have hlen_le : Module.length A (A ⧸ L) ≤ Module.length A (A ⧸ L') := hle.trans hL'_xi.symm.le
    have hlen_ge : Module.length A (A ⧸ L') ≤ Module.length A (A ⧸ L) :=
      Module.length_le_of_surjective ν hν_surj
    have hν_inj : Function.Injective ν :=
      TauCeti.injective_of_surjective_of_length_eq hν_surj (hL'_xi ▸ hlt).ne
        (le_antisymm hlen_le hlen_ge)
    have hLL' : L = L' := by
      apply le_antisymm hL_le
      intro x hx
      have h0 : ν (L.mkQ x) = 0 := (Submodule.Quotient.mk_eq_zero L').mpr hx
      exact (Submodule.Quotient.mk_eq_zero L).mp (hν_inj (h0.trans (map_zero ν).symm))
    exact isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨p, hp_soc, hp_id, hLL'⟩

/-- If `L` is a Fredholm left ideal in a semiprime ring `A`, then `xi L = varrho L`. -/
theorem xi_eq_varrho_of_isFredholmLeftIdeal {L : Ideal A} (hL : IsFredholmLeftIdeal L) :
    xi L = varrho L := by
  obtain ⟨p, hp_soc, hp_id, rfl⟩ :=
    isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hL
  rw [xi_def, varrho_def, ran_span_one_sub hp_id, (quotientSpanOneSubEquiv p hp_id).length_eq]
  exact (length_rightSpan_eq_length_span_of_mem_socle hp_soc).symm

/-- Three-way `List.TFAE` characterization of Fredholm left ideals in a semiprime ring `A`. -/
theorem isFredholmLeftIdeal_tfae (L : Ideal A) :
    List.TFAE [IsFredholmLeftIdeal L,
      L = lan (ran (L : Set A) : Set A) ∧ varrho L < ⊤,
      ∃ (n : ℕ) (p : Fin n → A),
        (∀ j, IsIdempotentElem (p j) ∧ (Ideal.span {p j} : Ideal A).IsMaximal) ∧
          L = ⨅ j, (Ideal.span {p j} : Ideal A)] := by
  tfae_have 1 → 2 := fun hL ↦ by
    have hfin := isFredholmLeftIdeal_iff_xi_le_varrho.mp hL
    obtain ⟨p, _, hp_id, rfl⟩ := isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp hL
    refine ⟨?_, hfin.2⟩
    rw [ran_span_one_sub hp_id]
    simpa [sub_sub_cancel] using (lan_rightSpan_one_sub hp_id.one_sub).symm
  tfae_have 2 → 3 := fun ⟨hlan, hvar⟩ ↦ by
    have hRfin : IsRightFiniteOrder (ran (L : Set A)) := by
      rw [isRightFiniteOrder_iff_isFiniteLength_rightIdeal, ← Module.length_ne_top_iff]
      exact hvar.ne
    rcases hRfin with ⟨n, m, hm, hm_eq⟩
    have hm_id : ∀ j : Fin n,
        ∃ q : A, IsIdempotentElem q ∧ m j = Submodule.span Aᵐᵒᵖ {q} := by
      intro j
      have : IsSemiprimeRing Aᵐᵒᵖ := isSemiprimeRing_mulOpposite A
      let eOp := opRightEquiv A
      let mOp : Ideal Aᵐᵒᵖ := (m j).map eOp.toLinearMap
      have hmOp : IsSimpleModule Aᵐᵒᵖ mOp :=
        (LinearEquiv.isSimpleModule_iff (eOp.submoduleMap (m j))).mp (hm j)
      obtain ⟨qop, hqop, _, hmq⟩ := exists_isIdempotentElem_of_isSimpleModule_ideal hmOp
      refine ⟨qop.unop, ?_, ?_⟩
      · simpa [IsIdempotentElem] using congrArg MulOpposite.unop hqop.eq
      · apply Submodule.ext
        intro x
        have hx : x ∈ m j ↔ eOp x ∈ mOp :=
          ⟨fun h ↦ Submodule.mem_map_of_mem h, fun h ↦ by
            rcases Submodule.mem_map.mp h with ⟨y, hy, hyx⟩
            rwa [← eOp.injective hyx]⟩
        rw [hx, hmq, mem_ideal_span_singleton_iff, mem_rightSpan_singleton_iff]
        constructor
        · rintro ⟨r, hr⟩
          refine ⟨r.unop, ?_⟩
          have h1 := congrArg MulOpposite.unop hr
          simpa [eOp, MulOpposite.unop_mul] using h1
        · rintro ⟨r, hr⟩
          refine ⟨MulOpposite.op r, ?_⟩
          change MulOpposite.op r * qop = MulOpposite.op x
          rw [← hr, MulOpposite.op_mul, MulOpposite.op_unop]
    choose q hq_id hqm using hm_id
    refine ⟨n, fun j ↦ 1 - q j, fun j ↦ ⟨(hq_id j).one_sub, ?_⟩, ?_⟩
    · rw [← isSimpleModule_quotient_iff_isMaximal]
      have heq_quot := quotientRightSpanOneSubEquiv (1 - q j) (hq_id j).one_sub
      rw [sub_sub_cancel] at heq_quot
      have hq_span : IsSimpleModule Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {q j} : Submodule Aᵐᵒᵖ A) :=
        hqm j ▸ hm j
      have hq_soc : q j ∈ TauCeti.socle A A := by
        rw [mem_socle_iff_mem_rightSocle]
        exact TauCeti.le_socle hq_span (Submodule.subset_span rfl)
      have hlenR : Module.length Aᵐᵒᵖ (Submodule.span Aᵐᵒᵖ {q j} : Submodule Aᵐᵒᵖ A) = 1 :=
        @Module.length_eq_one Aᵐᵒᵖ _ _ _ _ hq_span
      have hlenL : Module.length A (Ideal.span {q j} : Ideal A) = 1 := by
        rw [← length_rightSpan_eq_length_span_of_mem_socle hq_soc, hlenR]
      have hsimpL : IsSimpleModule A (Ideal.span {q j} : Ideal A) :=
        Module.length_eq_one_iff.mp hlenL
      exact LinearEquiv.isSimpleModule_iff (quotientSpanOneSubEquiv (q j) (hq_id j)) |>.mpr hsimpL
    · rw [hlan, hm_eq]
      apply le_antisymm
      · refine le_iInf fun j x hx ↦ ?_
        rw [mem_span_one_sub_iff_mul_eq_zero (hq_id j)]
        have hqm_mem : q j ∈ ⨆ i, m i :=
          le_iSup m j (hqm j ▸ Submodule.subset_span rfl)
        exact hx (q j) hqm_mem
      · intro x hx s hs
        have hle : (⨆ j, m j : Submodule Aᵐᵒᵖ A) ≤ ran {x} := by
          refine iSup_le fun j y hy ↦ ?_
          rw [hqm j, mem_rightSpan_singleton_iff] at hy
          rcases hy with ⟨r, rfl⟩
          rw [mem_ran_iff]
          intro t ht
          rw [Set.mem_singleton_iff.mp ht]
          have hxj : x * q j = 0 :=
            (mem_span_one_sub_iff_mul_eq_zero (hq_id j)).mp ((Ideal.mem_iInf.mp hx) j)
          rw [← mul_assoc, hxj, zero_mul]
        exact (hle hs) x rfl
  tfae_have 3 → 1 := fun ⟨n, p, hp, hL⟩ ↦ by
    rw [hL]
    refine isFredholmLeftIdeal_iInf fun j ↦ ?_
    have hpj : IsIdempotentElem (p j) := (hp j).1
    have hmax : (Ideal.span {p j} : Ideal A).IsMaximal := (hp j).2
    have hsimp_quot : IsSimpleModule A (A ⧸ (Ideal.span {p j} : Ideal A)) :=
      isSimpleModule_quotient_iff_isMaximal.mpr hmax
    have h1p_id : IsIdempotentElem (1 - p j) := hpj.one_sub
    have hquot : (A ⧸ (Ideal.span {p j} : Ideal A)) ≃ₗ[A] (Ideal.span {1 - p j} : Ideal A) :=
      (Submodule.quotEquivOfEq _ _ (by rw [sub_sub_cancel])).trans
        (quotientSpanOneSubEquiv (1 - p j) h1p_id)
    have hsimp_1p : IsSimpleModule A (Ideal.span {1 - p j} : Ideal A) :=
      (LinearEquiv.isSimpleModule_iff hquot).mp hsimp_quot
    have h1p_soc : 1 - p j ∈ TauCeti.socle A A :=
      TauCeti.le_socle hsimp_1p (Ideal.mem_span_singleton_self (1 - p j))
    refine isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨1 - p j, h1p_soc, h1p_id, ?_⟩
    rw [sub_sub_cancel]
  tfae_finish

end SemiprimeFredholm

section RingQuotientSemisimple

variable {A : Type*} [Ring A]

/-- Three-way `List.TFAE` characterization of when `A ⧸ L` is a semisimple left `A`-module. -/
theorem isSemisimpleModule_quotient_tfae (L : Ideal A) :
    List.TFAE [IsSemisimpleModule A (A ⧸ L),
      IsSemiMaximal L ∧ xi L < ⊤,
      ∃ (n : ℕ) (m : Fin n → Ideal A),
        (∀ j, (m j).IsMaximal) ∧ L = ⨅ j, m j] := by
  tfae_have 1 → 3 := fun hss ↦ by
    have hfg : Module.Finite A (A ⧸ L) := by
      rw [Module.finite_def]
      refine Submodule.fg_of_fg_map_injective (LinearMap.id : (A ⧸ L) →ₗ[A] (A ⧸ L))
        Function.injective_id ?_
      rw [Submodule.map_top, LinearMap.range_id]
      refine ⟨({L.mkQ 1} : Finset (A ⧸ L)), eq_top_iff.mpr fun x _ ↦ ?_⟩
      obtain ⟨a, rfl⟩ := L.mkQ_surjective x
      rw [Finset.coe_singleton, Submodule.mem_span_singleton]
      exact ⟨a, by rw [← map_smul, smul_eq_mul, mul_one]⟩
    have hfl : IsFiniteLength A (A ⧸ L) :=
      ((IsSemisimpleModule.finite_tfae (R := A) (M := A ⧸ L)).out 1 4).mp hfg
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (Module.length_ne_top_iff.mpr hfl)
    let quotComapEquiv : ∀ {I : Ideal A} (D : Submodule A (A ⧸ I)),
        (A ⧸ Submodule.comap I.mkQ D) ≃ₗ[A] ((A ⧸ I) ⧸ D) := fun {I} D ↦
      (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_comp, Submodule.ker_mkQ])).trans
        (LinearMap.quotKerEquivOfSurjective (D.mkQ.comp I.mkQ)
          (D.mkQ_surjective.comp I.mkQ_surjective))
    suffices ∀ (k : ℕ) (I : Ideal A), IsSemisimpleModule A (A ⧸ I) →
        Module.length A (A ⧸ I) = (k : ℕ∞) →
        ∃ m : Fin k → Ideal A, (∀ j, (m j).IsMaximal) ∧ I = ⨅ j, m j from
      ⟨n, this n L hss hn.symm⟩
    intro k
    induction k with
    | zero =>
      intro I _ hI
      have hsub : Subsingleton (A ⧸ I) := Module.length_eq_zero_iff.mp hI
      refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
      rw [iInf_of_empty]
      ext x
      simp only [Submodule.mem_top, iff_true]
      exact (Submodule.Quotient.mk_eq_zero I).mp (Subsingleton.elim _ 0)
    | succ k ih =>
      intro I hssI hlenI
      have hnt : Nontrivial (A ⧸ I) := Module.length_pos_iff.mp (by rw [hlenI]; simp)
      obtain ⟨S, hS_simp⟩ := IsSemisimpleModule.exists_simple_submodule (R := A) (M := A ⧸ I)
      obtain ⟨C, hcompl⟩ := exists_isCompl S
      let m₀ : Ideal A := Submodule.comap I.mkQ C
      have hm₀ : m₀.IsMaximal := by
        rw [← isSimpleModule_quotient_iff_isMaximal]
        let e : (A ⧸ m₀) ≃ₗ[A] ((A ⧸ I) ⧸ C) := quotComapEquiv C
        have hCS : ((A ⧸ I) ⧸ C) ≃ₗ[A] S := Submodule.quotientEquivOfIsCompl C S hcompl.symm
        exact (LinearEquiv.isSimpleModule_iff (e.trans hCS)).mpr hS_simp
      let I' : Ideal A := Submodule.comap I.mkQ S
      have hssI' : IsSemisimpleModule A (A ⧸ I') := IsSemisimpleModule.congr (quotComapEquiv S)
      have hlenI' : Module.length A (A ⧸ I') = (k : ℕ∞) := by
        let e' : (A ⧸ I') ≃ₗ[A] ((A ⧸ I) ⧸ S) := quotComapEquiv S
        have hex := Module.length_eq_add_of_exact S.subtype S.mkQ
          S.injective_subtype S.mkQ_surjective (LinearMap.exact_subtype_mkQ S)
        rw [hlenI, @Module.length_eq_one A _ _ _ _ hS_simp, ← e'.length_eq] at hex
        have h1 : (1 : ℕ∞) + Module.length A (A ⧸ I') = 1 + (k : ℕ∞) := by
          simpa [add_comm] using hex.symm
        exact WithTop.add_left_cancel (WithTop.coe_ne_top : ((1 : ℕ) : WithTop ℕ) ≠ ⊤) h1
      obtain ⟨m', hm', hI'eq⟩ := ih I' hssI' hlenI'
      refine ⟨Fin.cons m₀ m', Fin.cases hm₀ hm', ?_⟩
      have hinf : m₀ ⊓ I' = I := by
        rw [← Submodule.comap_inf, hcompl.symm.inf_eq_bot, Submodule.comap_bot,
          Submodule.ker_mkQ]
      rw [← hinf, hI'eq]
      exact le_antisymm
        (le_iInf (Fin.cases inf_le_left fun i ↦ inf_le_right.trans (iInf_le _ i)))
        (le_inf (iInf_le _ 0) (le_iInf fun i ↦ iInf_le _ i.succ))
  tfae_have 3 → 2 := fun ⟨n, m, hm, hL⟩ ↦ by
    refine ⟨⟨Set.range m, Set.forall_mem_range.mpr hm, ?_⟩, ?_⟩
    · rw [hL, sInf_range]
    · let Φ : (A ⧸ L) →ₗ[A] (∀ j : Fin n, A ⧸ m j) :=
        Submodule.liftQ L (LinearMap.pi fun j ↦ (m j).mkQ) fun x hx ↦ by
          rw [LinearMap.mem_ker]
          ext j
          rw [LinearMap.pi_apply, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [hL] at hx
          exact (Ideal.mem_iInf.mp hx) j
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := L.mkQ_surjective q
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hL, Ideal.mem_iInf]
        intro j
        have hj := congr_fun hq j
        simpa [Φ] using hj
      have hlen : xi L ≤ (n : ℕ∞) := by
        rw [xi_def]
        calc Module.length A (A ⧸ L)
            ≤ Module.length A (∀ j : Fin n, A ⧸ m j) :=
                Module.length_le_of_injective Φ hΦ_inj
          _ = ∑ j : Fin n, Module.length A (A ⧸ m j) :=
                Module.length_pi_of_fintype A (fun j : Fin n ↦ A ⧸ m j)
          _ = ∑ _ : Fin n, (1 : ℕ∞) := Finset.sum_congr rfl fun j _ ↦ by
                have := isSimpleModule_quotient_iff_isMaximal.mpr (hm j)
                exact Module.length_eq_one A (A ⧸ m j)
          _ = n := by simp
      exact lt_of_le_of_lt hlen (WithTop.coe_lt_top n)
  tfae_have 3 → 1 := fun ⟨n, m, hm, hL⟩ ↦ by
    let Φ : (A ⧸ L) →ₗ[A] (∀ j : Fin n, A ⧸ m j) :=
      Submodule.liftQ L (LinearMap.pi fun j ↦ (m j).mkQ) fun x hx ↦ by
        rw [LinearMap.mem_ker]
        ext j
        rw [LinearMap.pi_apply, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rw [hL] at hx
        exact (Ideal.mem_iInf.mp hx) j
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨x, rfl⟩ := L.mkQ_surjective q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hL, Ideal.mem_iInf]
      intro j
      simpa [Φ] using congr_fun hq j
    have : ∀ j : Fin n, IsSemisimpleModule A (A ⧸ m j) := fun j ↦ by
      have := isSimpleModule_quotient_iff_isMaximal.mpr (hm j)
      infer_instance
    exact IsSemisimpleModule.of_injective Φ hΦ_inj
  tfae_have 2 → 1 := fun ⟨hsm, hxi⟩ ↦ by
    obtain ⟨S, hS_max, rfl⟩ := hsm
    by_contra hnot
    have hfl : IsFiniteLength A (A ⧸ sInf S) :=
      Module.length_ne_top_iff.mp hxi.ne
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hfl
    let cand : Set (Submodule A (A ⧸ sInf S)) :=
      {Q : Submodule A (A ⧸ sInf S) |
        ∃ T : Finset (Ideal A), (↑T : Set (Ideal A)) ⊆ S ∧
          Q = Submodule.map (sInf S).mkQ (⨅ m ∈ T, m : Submodule A A)}
    have hne : cand.Nonempty := ⟨⊤, ∅, by simp, by simp [Submodule.map_top]⟩
    obtain ⟨Q₀, ⟨T₀, hT₀S, hQ₀⟩, hmin⟩ := IsArtinian.set_has_minimal cand hne
    have hQ₀_bot : Q₀ = ⊥ := by
      by_contra hne_bot
      have hne_le : ¬ ((⨅ m ∈ T₀, m : Ideal A) ≤ sInf S) := by
        intro hle
        apply hne_bot
        rw [hQ₀, eq_bot_iff]
        rintro _ ⟨x, hx, rfl⟩
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hle hx)
      rw [IsConcreteLE.not_le_iff_exists] at hne_le
      rcases hne_le with ⟨x, hxT, hxs⟩
      rw [Submodule.mem_sInf] at hxs
      push Not at hxs
      rcases hxs with ⟨m₁, hm₁S, hxm₁⟩
      have hm₁T : ((insert m₁ T₀ : Finset (Ideal A)) : Set (Ideal A)) ⊆ S := by
        simpa [Finset.coe_insert, Set.insert_subset_iff] using ⟨hm₁S, hT₀S⟩
      let Q₁ : Submodule A (A ⧸ sInf S) :=
        Submodule.map (sInf S).mkQ (⨅ m ∈ insert m₁ T₀, m : Submodule A A)
      have hQ₁_cand : Q₁ ∈ cand := ⟨insert m₁ T₀, hm₁T, rfl⟩
      have hQ₁_lt : Q₁ < Q₀ := by
        refine lt_of_le_of_ne ?_ ?_
        · rw [hQ₀]
          refine Submodule.map_mono ?_
          rw [Finset.iInf_insert]
          exact inf_le_right
        · intro heq
          have hxQ₀ : (sInf S).mkQ x ∈ Q₀ := hQ₀ ▸ Submodule.mem_map_of_mem hxT
          rw [← heq] at hxQ₀
          rcases Submodule.mem_map.mp hxQ₀ with ⟨y, hy, hyx⟩
          have hxy : x - y ∈ sInf S := by
            have hsub : (sInf S).mkQ (x - y) = 0 := by rw [map_sub, hyx, sub_self]
            rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hsub
          have hxm₁' : x - y ∈ m₁ := (Submodule.mem_sInf.mp hxy) m₁ hm₁S
          have hym₁ : y ∈ m₁ := by
            change y ∈ (⨅ m ∈ insert m₁ T₀, m : Ideal A) at hy
            rw [Finset.iInf_insert] at hy
            exact hy.1
          exact hxm₁ (by simpa using m₁.add_mem hxm₁' hym₁)
      exact hmin Q₁ hQ₁_cand hQ₁_lt
    have hinf_eq : sInf S = ⨅ m ∈ T₀, m := by
      apply le_antisymm (le_iInf fun m ↦ le_iInf fun hm ↦ sInf_le (hT₀S hm))
      intro x hx
      have hxQ : (sInf S).mkQ x ∈ Q₀ := hQ₀ ▸ Submodule.mem_map_of_mem hx
      rw [hQ₀_bot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hxQ
      exact hxQ
    let f : Fin T₀.card ≃ T₀ := (Finset.equivFin T₀).symm
    have hss' : IsSemisimpleModule A (A ⧸ sInf S) := by
      let Φ : (A ⧸ sInf S) →ₗ[A] (∀ j : Fin T₀.card, A ⧸ (f j).1) :=
        Submodule.liftQ (sInf S) (LinearMap.pi fun j ↦ (f j).1.mkQ) fun x hx ↦ by
          rw [LinearMap.mem_ker]; ext j
          rw [LinearMap.pi_apply, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [hinf_eq] at hx
          exact (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hx (f j).1) (f j).2)
      have hΦ_inj : Function.Injective Φ := by
        rw [injective_iff_map_eq_zero]; intro q hq
        obtain ⟨x, rfl⟩ := (sInf S).mkQ_surjective q
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hinf_eq, Ideal.mem_iInf]
        intro m; rw [Ideal.mem_iInf]; intro hm
        have hj := congr_fun hq (f.symm ⟨m, hm⟩)
        simpa [Φ] using hj
      have : ∀ j : Fin T₀.card, IsSemisimpleModule A (A ⧸ (f j).1) := fun j ↦ by
        have := isSimpleModule_quotient_iff_isMaximal.mpr (hS_max (f j).1 (hT₀S (f j).2))
        infer_instance
      exact IsSemisimpleModule.of_injective Φ hΦ_inj
    exact hnot hss'
  tfae_finish

end RingQuotientSemisimple

section SemiprimeQuotientCor

variable {A : Type*} [Ring A] [IsSemiprimeRing A]

/-- In a semiprime ring `A`, if `L` is a Fredholm left ideal, then `A ⧸ L` is a semisimple left
`A`-module. -/
theorem IsFredholmLeftIdeal.isSemisimpleModule_quotient {L : Ideal A}
    (hL : IsFredholmLeftIdeal L) : IsSemisimpleModule A (A ⧸ L) := by
  obtain ⟨n, p, hp, hLeq⟩ := ((isFredholmLeftIdeal_tfae L).out 1 3).mp hL
  have hss_eqv := (isSemisimpleModule_quotient_tfae L).out 1 3
  exact hss_eqv.mpr ⟨n, fun j ↦ Ideal.span {p j}, fun j ↦ (hp j).2, hLeq⟩

end SemiprimeQuotientCor

section RightAnnihilatorEquiv

/-- Four-way `List.TFAE` characterization of right annihilator rings and semisimple rings among
unital semiprime rings (Barnes 1966, Theorem 4.3; Barnes 1969, Theorem 2.4). -/
theorem rightAnnihilatorRing_tfae (A : Type*) [Ring A] [IsSemiprimeRing A] :
    List.TFAE [IsRightAnnihilatorRing A,
      ∀ L : Ideal A, IsFredholmLeftIdeal L,
      IsSemisimpleRing A,
      ∀ m : Ideal A, m.IsMaximal → IsFredholmLeftIdeal m] := by
  tfae_have 2 → 4 := fun h m _ ↦ h m
  tfae_have 4 → 3 := fun h ↦ by
    change IsSemisimpleModule A A
    rw [← TauCeti.socle_eq_top_iff]
    by_contra hne
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (TauCeti.socle A A) hne
    obtain ⟨p, hp_soc, hp_id, hm_eq⟩ :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp (h m hm_max)
    have hpp : p * p = 0 :=
      (mem_span_one_sub_iff_mul_eq_zero hp_id).mp (hm_eq ▸ hm_le hp_soc)
    have hp0 : p = 0 := by rw [← hp_id.eq, hpp]
    have hm_top : m = ⊤ := by rw [hm_eq, hp0, sub_zero, Ideal.span_singleton_one]
    exact hm_max.ne_top hm_top
  tfae_have 3 → 2 := fun hss L ↦ by
    have : IsSemisimpleModule A A := hss
    obtain ⟨K, hcompl⟩ := exists_isCompl (L : Submodule A A)
    have h1 : (1 : A) ∈ (L ⊔ K : Ideal A) := by rw [hcompl.codisjoint.eq_top]; trivial
    rcases Submodule.mem_sup.mp h1 with ⟨u, huL, p, hpK, hup⟩
    have hp_soc : p ∈ TauCeti.socle A A := by rw [TauCeti.socle_eq_top]; trivial
    have hp_id : IsIdempotentElem p := by
      have hpp : p - p * p ∈ L ⊓ K := by
        refine ⟨?_, K.sub_mem hpK (K.mul_mem_left p hpK)⟩
        have heq_pu : p - p * p = p * u := by
          have : u = 1 - p := by rw [← hup]; abel
          rw [this]; noncomm_ring
        rw [heq_pu]
        exact L.mul_mem_left p huL
      rw [hcompl.disjoint.eq_bot, Ideal.mem_bot] at hpp
      exact (sub_eq_zero.mp hpp).symm
    have hL_eq : L = Ideal.span {1 - p} := by
      apply le_antisymm
      · intro x hx
        rw [mem_span_one_sub_iff_mul_eq_zero hp_id]
        have hx1 : x * p = x - x * u := by
          have : p = 1 - u := by rw [← hup]; abel
          rw [this]; noncomm_ring
        have hxpK : x * p ∈ K := K.mul_mem_left x hpK
        have hxpL : x * p ∈ L := by
          rw [hx1]; exact L.sub_mem hx (L.mul_mem_left x huL)
        have hx_inf : x * p ∈ L ⊓ K := ⟨hxpL, hxpK⟩
        rwa [hcompl.disjoint.eq_bot, Ideal.mem_bot] at hx_inf
      · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
        have : 1 - p = u := by rw [← hup]; abel
        rwa [this]
    exact isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mpr ⟨p, hp_soc, hp_id, hL_eq⟩
  tfae_have 2 → 1 := fun h m hm_max ↦ by
    obtain ⟨p, _, hp_id, hm_eq⟩ :=
      isFredholmLeftIdeal_iff_exists_idempotent_span_one_sub.mp (h m)
    have hp0 : p ≠ 0 := fun h0 ↦ by
      apply hm_max.ne_top
      rw [hm_eq, h0, sub_zero, Ideal.span_singleton_one]
    have hp_ran : p ∈ ran (m : Set A) := by
      rw [hm_eq, ran_span_one_sub hp_id]
      exact Submodule.subset_span rfl
    exact fun hbot ↦ hp0 (by rw [hbot] at hp_ran; exact hp_ran)
  tfae_have 1 → 3 := fun hright ↦ by
    change IsSemisimpleModule A A
    rw [← TauCeti.socle_eq_top_iff]
    by_contra hne
    obtain ⟨m, hm_max, hm_le⟩ := Ideal.exists_le_maximal (TauCeti.socle A A) hne
    have hran_ne : ran (m : Set A) ≠ ⊥ := hright m hm_max
    have : ∃ y : A, y ∈ ran (m : Set A) ∧ y ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hran_ne
      exact eq_bot_iff.mpr fun y hy ↦ hall y hy
    rcases this with ⟨y, hy_ran, hy0⟩
    have hle_lan : m ≤ lan {y} := fun x hx s hs ↦ by
      rw [Set.mem_singleton_iff.mp hs]
      exact hy_ran x hx
    have h1_not : (1 : A) ∉ lan {y} := fun h1 ↦ hy0 (by simpa using h1 y rfl)
    have hlan_eq : lan {y} = m :=
      (hm_max.out.le_iff.mp hle_lan).resolve_left fun htop ↦
        h1_not (htop.symm ▸ (Submodule.mem_top : (1 : A) ∈ (⊤ : Ideal A)))
    let φ : A →ₗ[A] (Ideal.span {y} : Ideal A) :=
      { toFun := fun a ↦ ⟨a * y, mem_ideal_span_singleton_iff.mpr ⟨a, rfl⟩⟩
        map_add' := fun a b ↦ Subtype.ext (add_mul a b y)
        map_smul' := fun r a ↦ Subtype.ext (by simp [smul_eq_mul, mul_assoc]) }
    have hker : LinearMap.ker φ = m := by
      rw [← hlan_eq]
      ext a
      simp [LinearMap.mem_ker, φ, mem_lan_iff]
    have hsurj : Function.Surjective φ := by
      rintro ⟨z, hz⟩
      rcases mem_ideal_span_singleton_iff.mp hz with ⟨a, rfl⟩
      exact ⟨a, Subtype.ext rfl⟩
    have heq_quot : (A ⧸ m) ≃ₗ[A] (Ideal.span {y} : Ideal A) :=
      (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
    have hsimp_y : IsSimpleModule A (Ideal.span {y} : Ideal A) :=
      (LinearEquiv.isSimpleModule_iff heq_quot).mp
        (isSimpleModule_quotient_iff_isMaximal.mpr hm_max)
    have hy_soc : y ∈ TauCeti.socle A A :=
      TauCeti.le_socle hsimp_y (Ideal.mem_span_singleton_self y)
    have hy_zero : y = 0 := (isSemiprimeRing_iff_forall_mul_mul_eq_zero).mp ‹_› y fun r ↦ by
      have hyr_soc : y * r ∈ TauCeti.socle A A :=
        (isTwoSided_socle A).mul_mem_of_left r hy_soc
      exact hy_ran (y * r) (hm_le hyr_soc)
    exact hy0 hy_zero
  tfae_finish

end RightAnnihilatorEquiv

end

end Papers.arxiv_2404_09224
