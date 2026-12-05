module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Omid Hasanzadeh, Arash
   Javan, Ahmad Moussavi, "Rings whose Non-Invertible Elements are Strongly Nil-Clean",
   arXiv:2404.10651, https://arxiv.org/abs/2404.10651. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.PGroup
public import TauCeti.Algebra.MonoidAlgebra.Augmentation
public import TauCeti.GroupTheory.LocallyFinite
public import TauCeti.GroupTheory.PGroup
public import Papers.arxiv_2404_10651.GsncStructure
public import Papers.arxiv_2404_10651.GuncCriteria

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# GUNC and GSNC Group Rings

This module formalizes Sections 3 and 5 of Peter Danchev, Omid Hasanzadeh, Arash Javan, and Ahmad
Moussavi, *Rings whose Non-Invertible Elements are Strongly Nil-Clean* (`arXiv:2404.10651v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_10651.augmentationIdeal`,
  `Papers.arxiv_2404_10651.augmentationQuotientRingEquiv`: the augmentation ideal
  $\Delta(RG) = \ker(\varepsilon)$ of `TauCeti.MonoidAlgebra.augmentation R G` and the canonical
  isomorphism $RG / \Delta(RG) \cong R$.
- `Papers.arxiv_2404_10651.isGSNC_iff_of_surjective_ringHom`: GSNC criterion across a surjective
  ring homomorphism whose kernel contains no nonzero idempotents.
- `Papers.arxiv_2404_10651.isGSNC_monoidAlgebra_iff_of_augmentationIdeal_inter_idempotent`:
  characterization of GSNC group rings when $\Delta(RG)$ contains no nonzero idempotents.
- `Papers.arxiv_2404_10651.augmentationIdeal_le_jacobson_of_isPGroup`: containment
  $\Delta(RG) \subseteq J(RG)$ for locally finite $p$-groups with $p \in J(R)$ (Zhou 2010).
- `Papers.arxiv_2404_10651.isGSNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup`: GSNC
  characterization for group rings of locally finite $p$-groups when $p \in J(R)$.
- `Papers.arxiv_2404_10651.pro3_1_pro3_2_counterexample_trivial_group`: counterexample for
  trivial groups ($R = \mathbb{Q}$, $G = \{1\}$).
- `Papers.arxiv_2404_10651.isGUNC_monoidAlgebra_imp`: necessary conditions for $RG$ to be GUNC
  (repaired with `[Nontrivial R] [Nontrivial G]`).
- `Papers.arxiv_2404_10651.isGUNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup`: GUNC
  characterization for group rings of nontrivial locally finite $p$-groups (repaired with
  `[Nontrivial G]`).

## Source correspondence

- Section 3, Proposition 3.1: `isGUNC_monoidAlgebra_imp` (repaired with
  `[Nontrivial R] [Nontrivial G]`), `pro3_1_pro3_2_counterexample_trivial_group`.
- Section 3, Proposition 3.2:
  `isGUNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup` (repaired with `[Nontrivial G]`),
  `pro3_1_pro3_2_counterexample_trivial_group`.
- Section 5, Lemma 5.1: `isGSNC_iff_of_surjective_ringHom`.
- Section 5, Lemma 5.2:
  `isGSNC_monoidAlgebra_iff_of_augmentationIdeal_inter_idempotent`.
- Section 5, Lemma 5.3 (`\label{lem5.3}`, Zhou 2010): `augmentationIdeal_le_jacobson_of_isPGroup`.
- Section 5, Lemma 5.4:
  `isGSNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup`.

## Formalization notes

- Propositions 3.1 and 3.2 (`\label{pro3.1}`, `main.tex:530–544`) omit the
  hypothesis that $G$ is nontrivial (and Proposition 3.1 tacitly assumes $R \neq 0$): for
  $R = \mathbb{Q}$ and trivial $G = \{1\}$ (a locally finite $2$-group),
  $\mathbb{Q}[G] \cong \mathbb{Q}$ is GUNC whereas neither $2$ nor any prime $p$ lies in
  $\mathrm{Nil}(\mathbb{Q})$ (`pro3_1_pro3_2_counterexample_trivial_group`). See
  `Papers/arxiv_2404_10651/README.md`.
-/

public section

namespace Papers.arxiv_2404_10651

universe u v

/-! ### Canonical augmentation ideal and quotient -/

section Augmentation

private theorem augmentation_surjective (R : Type u) (G : Type v) [Ring R] [Group G] :
    Function.Surjective (MonoidAlgebra.augmentation R G) := fun r ↦
  let ⟨x, hx⟩ := MonoidAlgebra.augmentationLinearMap_surjective R G r
  ⟨x, (MonoidAlgebra.augmentationLinearMap_apply R G x).symm.trans hx⟩

/-- The augmentation ideal $\Delta(RG) = \ker(\varepsilon)$ as a two-sided ideal of $RG$. -/
noncomputable def augmentationIdeal (R : Type u) (G : Type v) [Ring R] [Group G] :
    TwoSidedIdeal (MonoidAlgebra R G) :=
  TwoSidedIdeal.ker (MonoidAlgebra.augmentation R G)

@[simp]
theorem mem_augmentationIdeal_iff {R : Type u} {G : Type v} [Ring R] [Group G]
    {x : MonoidAlgebra R G} :
    x ∈ augmentationIdeal R G ↔ MonoidAlgebra.augmentation R G x = 0 :=
  TwoSidedIdeal.mem_ker (MonoidAlgebra.augmentation R G)

/-- The quotient $RG / \Delta(RG)$ is canonically isomorphic to $R$. -/
noncomputable def augmentationQuotientRingEquiv (R : Type u) (G : Type v) [Ring R] [Group G] :
    (MonoidAlgebra R G ⧸ (augmentationIdeal R G).asIdeal) ≃+* R :=
  have hker : (augmentationIdeal R G).asIdeal =
      RingHom.ker (MonoidAlgebra.augmentation R G) := by
    ext x
    simp [augmentationIdeal, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_ker]
  let eEq : (MonoidAlgebra R G ⧸ (augmentationIdeal R G).asIdeal) ≃+*
      (MonoidAlgebra R G ⧸ RingHom.ker (MonoidAlgebra.augmentation R G)) :=
    { toFun := Ideal.Quotient.lift (augmentationIdeal R G).asIdeal
        (Ideal.Quotient.mk (RingHom.ker (MonoidAlgebra.augmentation R G))) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hker ▸ ha)
      invFun := Ideal.Quotient.lift (RingHom.ker (MonoidAlgebra.augmentation R G))
        (Ideal.Quotient.mk (augmentationIdeal R G).asIdeal) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hker.symm ▸ ha)
      left_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      right_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl
      map_add' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rfl }
  eEq.trans (RingHom.quotientKerEquivOfSurjective (augmentation_surjective R G))

end Augmentation

/-! ### Private ring-theoretic transport helpers -/

section Helpers

private def quotientIdealEquivOfEq {A : Type*} [Ring A] {I J : Ideal A} [I.IsTwoSided]
    [J.IsTwoSided] (h : I = J) : (A ⧸ I) ≃+* (A ⧸ J) where
  toFun := Ideal.Quotient.lift I (Ideal.Quotient.mk J) fun a ha ↦
    (Ideal.Quotient.eq_zero_iff_mem).mpr (h ▸ ha)
  invFun := Ideal.Quotient.lift J (Ideal.Quotient.mk I) fun a ha ↦
    (Ideal.Quotient.eq_zero_iff_mem).mpr (h.symm ▸ ha)
  left_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  right_inv := fun x ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  map_mul' := fun x y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  map_add' := fun x y ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl

private theorem isGSNC_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (hA : IsGSNC A) : IsGSNC B := by
  intro y hy
  have hx : ¬ IsUnit (e.symm y) := fun hu ↦ hy (by simpa using hu.map e.toRingHom)
  obtain ⟨idA, q, hid, ⟨k, hk⟩, hcomm, heq⟩ := hA (e.symm y) hx
  refine ⟨e idA, e q, ?_, ⟨k, ?_⟩, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, hid.eq]
  · rw [← map_pow, hk, map_zero]
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq]
  · rw [← map_add, ← heq, e.apply_symm_apply]

private theorem isGUNC_of_ringEquiv {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B)
    (hA : IsGUNC A) : IsGUNC B := by
  intro b hb
  have ha : ¬ IsUnit (e.symm b) := fun hu ↦ hb (by simpa using hu.map e.toRingHom)
  obtain ⟨f, ⟨hf, hnil⟩, huniq⟩ := hA (e.symm b) ha
  refine ⟨e f, ⟨by rw [IsIdempotentElem, ← map_mul, hf.eq], ?_⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hnil
    refine ⟨k, ?_⟩
    have hb_eq : b = e (e.symm b) := (e.apply_symm_apply b).symm
    rw [hb_eq, ← map_sub, ← map_pow, hk, map_zero]
  · intro g ⟨hg, hgnil⟩
    have hfg : e.symm g = f := huniq (e.symm g) ⟨by
      rw [IsIdempotentElem, ← map_mul, hg.eq], by
      obtain ⟨k, hk⟩ := hgnil
      refine ⟨k, ?_⟩
      rw [← map_sub, ← map_pow, hk, map_zero]⟩
    simpa using congrArg e hfg

end Helpers

/-! ### Section 5: GSNC group rings -/

section SectionFive

/-- If $\phi : R \to S$ is a surjective ring homomorphism with $\ker(\phi) \cap \mathrm{Id}(R) =
\{0\}$, then $R$ is GSNC if and only if $S$ is GSNC and $\ker(\phi)$ is a nil ideal of $R$. -/
theorem isGSNC_iff_of_surjective_ringHom {R : Type u} {S : Type v} [Ring R] [Ring S]
    (φ : R →+* S) (hφ : Function.Surjective φ)
    (hidem : ∀ e : R, IsIdempotentElem e → φ e = 0 → e = 0) :
    IsGSNC R ↔ IsGSNC S ∧ ∀ x : R, φ x = 0 → IsNilpotent x := by
  let I : TwoSidedIdeal R := TwoSidedIdeal.ker φ
  have hker_as : I.asIdeal = RingHom.ker φ := by
    ext x
    simp [I, TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_ker]
  let eQ : (R ⧸ I.asIdeal) ≃+* S :=
    (quotientIdealEquivOfEq hker_as).trans (RingHom.quotientKerEquivOfSurjective hφ)
  constructor
  · intro hR
    have hnil : ∀ x : R, φ x = 0 → IsNilpotent x := by
      intro x hx
      by_cases hu : IsUnit x
      · obtain ⟨u, rfl⟩ := hu
        have h10 : φ 1 = 0 := by
          calc φ 1 = φ (↑u * ↑u⁻¹) := by rw [Units.mul_inv]
            _ = φ ↑u * φ ↑u⁻¹ := map_mul φ _ _
            _ = 0 * φ ↑u⁻¹ := by rw [hx]
            _ = 0 := zero_mul _
        have h1_zero : (1 : R) = 0 := hidem 1 IsIdempotentElem.one h10
        have hsub : Subsingleton R := subsingleton_of_zero_eq_one h1_zero.symm
        rw [Subsingleton.elim (↑u : R) 0]
        exact IsNilpotent.zero
      · obtain ⟨e, q, he, hq, _, rfl⟩ := hR x hu
        have hfe_eq : φ e = -φ q := by
          have hsum : φ e + φ q = 0 := by rw [← map_add, hx]
          exact eq_neg_of_add_eq_zero_left hsum
        have hfe_nil : IsNilpotent (φ e) := by
          rw [hfe_eq, ← map_neg]
          exact hq.neg.map φ
        have he0 : e = 0 :=
          hidem e he ((he.map φ).eq_zero_of_isNilpotent hfe_nil)
        rw [he0, zero_add]
        exact hq
    have hI : ∀ x ∈ I, IsNilpotent x :=
      fun x hx ↦ hnil x ((TwoSidedIdeal.mem_ker φ).mp hx)
    have hQ : IsGSNC (R ⧸ I.asIdeal) :=
      (isGSNC_iff_quotient_nil_ideal I hI).mp hR
    exact ⟨isGSNC_of_ringEquiv eQ hQ, hnil⟩
  · rintro ⟨hS, hnil⟩
    have hI : ∀ x ∈ I, IsNilpotent x :=
      fun x hx ↦ hnil x ((TwoSidedIdeal.mem_ker φ).mp hx)
    exact (isGSNC_iff_quotient_nil_ideal I hI).mpr (isGSNC_of_ringEquiv eQ.symm hS)

/-- If $R$ is a ring and $G$ is a group such that $\Delta(RG) \cap \mathrm{Id}(RG) = \{0\}$, then
$RG$ is GSNC if and only if $R$ is GSNC and $\Delta(RG)$ is a nil ideal of $RG$. -/
theorem isGSNC_monoidAlgebra_iff_of_augmentationIdeal_inter_idempotent
    {R : Type u} {G : Type v} [Ring R] [Group G]
    (hidem : ∀ e : MonoidAlgebra R G, IsIdempotentElem e → e ∈ augmentationIdeal R G → e = 0) :
    IsGSNC (MonoidAlgebra R G) ↔ IsGSNC R ∧ ∀ x ∈ augmentationIdeal R G, IsNilpotent x := by
  have h := isGSNC_iff_of_surjective_ringHom (MonoidAlgebra.augmentation R G)
    (augmentation_surjective R G)
    (fun e he h0 ↦ hidem e he (mem_augmentationIdeal_iff.mpr h0))
  simpa only [mem_augmentationIdeal_iff] using h

private theorem single_one_mem_jacobson_of_finite {R : Type u} {H : Type v} [Ring R] [Group H]
    [Finite H] {r : R} (hr : r ∈ Ring.jacobson R) :
    MonoidAlgebra.single (1 : H) r ∈ Ring.jacobson (MonoidAlgebra R H) := by
  classical
  cases nonempty_fintype H
  rw [Ring.jacobson, Module.jacobson, Submodule.mem_sInf]
  intro (L : Ideal (MonoidAlgebra R H)) hL_coatom
  have hL : L.IsMaximal := Ideal.isMaximal_def.mpr hL_coatom
  let J : Ideal R := Ring.jacobson R
  let P : MonoidAlgebra R H → Prop := fun f ↦
    ∃ a : H → R, (∀ h : H, a h ∈ J) ∧ f - ∑ h : H, MonoidAlgebra.single h (a h) ∈ L
  have hP_single : ∀ (h' : H) (c : R) (f : MonoidAlgebra R H),
      P f → P (MonoidAlgebra.single h' c * f) := by
    rintro h' c f ⟨a, haJ, hfL⟩
    refine ⟨fun h ↦ c * a (h'⁻¹ * h), fun h ↦ J.mul_mem_left c (haJ _), ?_⟩
    have hmulL : MonoidAlgebra.single h' c * (f - ∑ h : H, MonoidAlgebra.single h (a h)) ∈ L :=
      L.mul_mem_left _ hfL
    have hsum_eq : MonoidAlgebra.single h' c * ∑ h : H, MonoidAlgebra.single h (a h) =
        ∑ h : H, MonoidAlgebra.single h (c * a (h'⁻¹ * h)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft h') _ _ fun h ↦ ?_
      simp only [Equiv.coe_mulLeft, MonoidAlgebra.single_mul_single, inv_mul_cancel_left]
    rw [mul_sub, hsum_eq] at hmulL
    exact hmulL
  have hP_add : ∀ {f₁ f₂ : MonoidAlgebra R H}, P f₁ → P f₂ → P (f₁ + f₂) := by
    rintro f₁ f₂ ⟨a₁, ha₁J, hf₁L⟩ ⟨a₂, ha₂J, hf₂L⟩
    refine ⟨fun h ↦ a₁ h + a₂ h, fun h ↦ J.add_mem (ha₁J h) (ha₂J h), ?_⟩
    have hsum_add : ∑ h : H, MonoidAlgebra.single h (a₁ h + a₂ h) =
        (∑ h : H, MonoidAlgebra.single h (a₁ h)) + (∑ h : H, MonoidAlgebra.single h (a₂ h)) := by
      simp only [MonoidAlgebra.single_add, Finset.sum_add_distrib]
    have hdiff : (f₁ + f₂) - ∑ h : H, MonoidAlgebra.single h (a₁ h + a₂ h) =
        (f₁ - ∑ h : H, MonoidAlgebra.single h (a₁ h)) +
          (f₂ - ∑ h : H, MonoidAlgebra.single h (a₂ h)) := by
      rw [hsum_add]
      abel
    rw [hdiff]
    exact L.add_mem hf₁L hf₂L
  let K : Ideal (MonoidAlgebra R H) :=
    { carrier := { f | P f }
      zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ J.zero_mem, by simp [L.zero_mem]⟩
      add_mem' := fun hf₁ hf₂ ↦ hP_add hf₁ hf₂
      smul_mem' := fun g {f} hf ↦ by
        change P (g * f)
        induction g using MonoidAlgebra.induction_linear with
        | zero =>
          rw [zero_mul]
          exact ⟨fun _ ↦ 0, fun _ ↦ J.zero_mem, by simp [L.zero_mem]⟩
        | add g₁ g₂ hg₁ hg₂ =>
          rw [add_mul]
          exact hP_add hg₁ hg₂
        | single h' c =>
          exact hP_single h' c f hf }
  have hLK : L ≤ K := fun f hf ↦ ⟨fun _ ↦ 0, fun _ ↦ J.zero_mem, by simpa using hf⟩
  have h1rK : MonoidAlgebra.single (1 : H) r ∈ K := by
    refine ⟨fun h ↦ if h = 1 then r else 0, fun h ↦ ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact hr
      · exact J.zero_mem
    · have hsum : ∑ h : H, MonoidAlgebra.single h (if h = 1 then r else 0) =
          MonoidAlgebra.single (1 : H) r := by
        rw [Finset.sum_eq_single (1 : H)]
        · simp
        · intro h _ hh1; simp [hh1]
        · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
      rw [hsum, sub_self]
      exact L.zero_mem
  have hNotTop : K ≠ ⊤ := by
    intro htop
    have h1K : (1 : MonoidAlgebra R H) ∈ K := htop ▸ Submodule.mem_top
    have hspan : ∀ (m : ℕ) (S : Finset H), S.card = m →
        (∀ f : MonoidAlgebra R H, ∃ c : H → R, (∀ h ∉ S, c h = 0) ∧
          f - ∑ h : H, MonoidAlgebra.single h (c h) ∈ L) →
        ∀ f : MonoidAlgebra R H, f ∈ L := by
      intro m
      induction m with
      | zero =>
        intro S hScard hgen f
        have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
        obtain ⟨c, hc0, hcL⟩ := hgen f
        have hsum0 : ∑ h : H, MonoidAlgebra.single h (c h) = 0 := by
          refine Finset.sum_eq_zero fun h _ ↦ ?_
          rw [hc0 h (by simp [hSempty]), MonoidAlgebra.single_zero]
        rwa [hsum0, sub_zero] at hcL
      | succ m ih =>
        intro S hScard hgen f
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨h₀, hh₀⟩ := hSne
        apply ih (S.erase h₀) (Finset.card_erase_of_mem hh₀ ▸ by omega)
        intro f'
        have hh₀K : MonoidAlgebra.single h₀ (1 : R) ∈ K := by
          have heq : MonoidAlgebra.single h₀ (1 : R) =
              MonoidAlgebra.single h₀ (1 : R) * (1 : MonoidAlgebra R H) := (mul_one _).symm
          rw [heq]
          exact K.mul_mem_left _ h1K
        obtain ⟨a, haJ, haL⟩ := hh₀K
        choose d hd0 hdL using fun g : H ↦ hgen (MonoidAlgebra.single g (1 : R))
        let a' : H → R := fun s ↦ ∑ g : H, a g * d g s
        have ha'0 : ∀ s ∉ S, a' s = 0 := fun s hs ↦
          Finset.sum_eq_zero fun g _ ↦ by rw [hd0 g s hs, mul_zero]
        have ha'J : ∀ s : H, a' s ∈ J := fun s ↦
          J.sum_mem fun g _ ↦ J.mul_mem_right (d g s) (haJ g)
        have ha'L : MonoidAlgebra.single h₀ (1 : R) -
            ∑ s : H, MonoidAlgebra.single s (a' s) ∈ L := by
          have hcorr : ∑ g : H, MonoidAlgebra.single (1 : H) (a g) *
              (MonoidAlgebra.single g (1 : R) -
                ∑ s : H, MonoidAlgebra.single s (d g s)) ∈ L :=
            L.sum_mem fun g _ ↦ L.mul_mem_left _ (hdL g)
          have hsum_id : (MonoidAlgebra.single h₀ (1 : R) -
              ∑ g : H, MonoidAlgebra.single g (a g)) +
              ∑ g : H, MonoidAlgebra.single (1 : H) (a g) *
                (MonoidAlgebra.single g (1 : R) -
                  ∑ s : H, MonoidAlgebra.single s (d g s)) =
              MonoidAlgebra.single h₀ (1 : R) -
                ∑ s : H, MonoidAlgebra.single s (a' s) := by
            have hterm : ∀ g : H, MonoidAlgebra.single (1 : H) (a g) *
                (MonoidAlgebra.single g (1 : R) -
                  ∑ s : H, MonoidAlgebra.single s (d g s)) =
                MonoidAlgebra.single g (a g) -
                  ∑ s : H, MonoidAlgebra.single s (a g * d g s) := by
              intro g
              rw [mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [MonoidAlgebra.single_mul_single, one_mul]
            simp_rw [hterm, Finset.sum_sub_distrib]
            have hcomm : ∑ g : H, ∑ s : H, MonoidAlgebra.single s (a g * d g s) =
                ∑ s : H, MonoidAlgebra.single s (a' s) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hhom : ∑ g : H, MonoidAlgebra.single s (a g * d g s) =
                  MonoidAlgebra.single s (∑ g : H, a g * d g s) := by
                ext g'
                simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
                  Finsupp.single_apply]
                by_cases hsg : s = g' <;> simp [hsg]
              exact hhom
            rw [hcomm]
            abel
          rw [← hsum_id]
          exact L.add_mem haL hcorr
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)] at ha'L
        have hu_unit : IsUnit (1 - a' h₀) := by
          have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
            (ha'J h₀)) (-1)
          simpa [sub_eq_add_neg] using h1
        obtain ⟨u, hu⟩ := hu_unit
        have hh₀_approx : MonoidAlgebra.single h₀ (1 : R) -
            ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (↑u⁻¹ * a' h) ∈ L := by
          have hmul : MonoidAlgebra.single (1 : H) (↑u⁻¹ : R) *
              (MonoidAlgebra.single h₀ (1 : R) -
                (MonoidAlgebra.single h₀ (a' h₀) +
                  ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (a' h))) ∈ L :=
            L.mul_mem_left _ ha'L
          have hcalc : MonoidAlgebra.single (1 : H) (↑u⁻¹ : R) *
              (MonoidAlgebra.single h₀ (1 : R) -
                (MonoidAlgebra.single h₀ (a' h₀) +
                  ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (a' h))) =
              MonoidAlgebra.single h₀ (1 : R) -
                ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (↑u⁻¹ * a' h) := by
            rw [mul_sub, mul_add, MonoidAlgebra.single_mul_single, one_mul, mul_one,
              MonoidAlgebra.single_mul_single, one_mul, sub_add_eq_sub_sub,
              ← MonoidAlgebra.single_sub]
            have h1 : (↑u⁻¹ : R) - ↑u⁻¹ * a' h₀ = 1 := by
              calc (↑u⁻¹ : R) - ↑u⁻¹ * a' h₀
                  = ↑u⁻¹ * 1 - ↑u⁻¹ * a' h₀ := by rw [mul_one]
                _ = ↑u⁻¹ * (1 - a' h₀) := (mul_sub _ _ _).symm
                _ = ↑u⁻¹ * ↑u := by rw [hu]
                _ = 1 := Units.inv_mul u
            rw [h1, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rwa [hcalc] at hmul
        obtain ⟨c, hc0, hcL⟩ := hgen f'
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)] at hcL
        let c' : H → R := fun h ↦ if h ∈ S.erase h₀ then c h₀ * (↑u⁻¹ * a' h) + c h else 0
        refine ⟨c', fun h hh ↦ ite_eq_right_iff.mpr fun hmem ↦ False.elim (hh hmem), ?_⟩
        have hsum_c' : ∑ h : H, MonoidAlgebra.single h (c' h) =
            ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (c h₀ * (↑u⁻¹ * a' h) + c h) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h₀)]
          have hc'h₀ : c' h₀ = 0 :=
            ite_eq_right_iff.mpr fun hmem ↦ False.elim (Finset.notMem_erase h₀ S hmem)
          rw [hc'h₀, MonoidAlgebra.single_zero, zero_add]
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          by_cases hhS : h ∈ S.erase h₀
          · have hc'h : c' h = c h₀ * (↑u⁻¹ * a' h) + c h :=
              ite_eq_left_iff.mpr fun hmem ↦ False.elim (hmem hhS)
            rw [hc'h]
          · have hhnotS : h ∉ S := fun hS ↦ hhS (Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hh).1, hS⟩)
            have hc'h : c' h = 0 := ite_eq_right_iff.mpr fun hmem ↦ False.elim (hhS hmem)
            rw [hc'h, hc0 h hhnotS, ha'0 h hhnotS, mul_zero, add_zero, mul_zero]
        rw [hsum_c']
        have hstep : f' -
            ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (c h₀ * (↑u⁻¹ * a' h) + c h) =
            (f' - (MonoidAlgebra.single h₀ (c h₀) +
              ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (c h))) +
              MonoidAlgebra.single (1 : H) (c h₀) *
                (MonoidAlgebra.single h₀ (1 : R) -
                  ∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (↑u⁻¹ * a' h)) := by
          rw [mul_sub, MonoidAlgebra.single_mul_single, one_mul, mul_one, Finset.mul_sum]
          have hsum_split : ∑ h ∈ Finset.univ.erase h₀,
              MonoidAlgebra.single h (c h₀ * (↑u⁻¹ * a' h) + c h) =
              (∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single (1 : H) (c h₀) *
                MonoidAlgebra.single h (↑u⁻¹ * a' h)) +
              (∑ h ∈ Finset.univ.erase h₀, MonoidAlgebra.single h (c h)) := by
            simp only [MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, one_mul,
              Finset.sum_add_distrib]
          rw [hsum_split]
          abel
        rw [hstep]
        exact L.add_mem hcL (L.mul_mem_left _ hh₀_approx)
    have hgen_univ : ∀ f : MonoidAlgebra R H,
        ∃ c : H → R, (∀ h ∉ (Finset.univ : Finset H), c h = 0) ∧
          f - ∑ h : H, MonoidAlgebra.single h (c h) ∈ L := by
      intro f
      refine ⟨fun h ↦ f.coeff h, fun _ hh ↦ False.elim (hh (Finset.mem_univ _)), ?_⟩
      have hf_eq : f = ∑ h : H, MonoidAlgebra.single h (f.coeff h) := by
        simpa [Finsupp.sum_fintype] using (MonoidAlgebra.sum_coeff_single f).symm
      rw [← hf_eq, sub_self]
      exact L.zero_mem
    have h1L : (1 : MonoidAlgebra R H) ∈ L :=
      hspan (Finset.univ : Finset H).card Finset.univ rfl hgen_univ 1
    exact hL.ne_top (L.eq_top_of_isUnit_mem h1L isUnit_one)
  have hLK_eq : L = K := hL.eq_of_le hNotTop hLK
  exact hLK_eq ▸ h1rK

private theorem commute_single_sub_one_of_mem_center {R : Type u} {H : Type v} [Ring R] [Group H]
    {z : H} (hz : z ∈ Subgroup.center H) (f : MonoidAlgebra R H) :
    Commute (MonoidAlgebra.single z (1 : R) - 1) f := by
  have hz_comm : Commute (MonoidAlgebra.single z (1 : R)) f :=
    MonoidAlgebra.single_commute (fun h ↦ (Subgroup.mem_center_iff.mp hz h).symm)
      (fun r ↦ Commute.one_left r) f
  exact hz_comm.sub_left (Commute.one_left f)

private theorem mem_ker_mapDomain_quotient_zpowers {R : Type u} {H : Type v} [Ring R] [Group H]
    {z : H} (hz : z ∈ Subgroup.center H) (N : Subgroup H) [N.Normal]
    (hN : N = Subgroup.zpowers z) (u : MonoidAlgebra R H)
    (hu : MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' N) u = 0) :
    ∃ q : MonoidAlgebra R H, u = (MonoidAlgebra.single z (1 : R) - 1) * q := by
  let δ : MonoidAlgebra R H := MonoidAlgebra.single z (1 : R) - 1
  have hδ_comm : ∀ f : MonoidAlgebra R H, Commute δ f :=
    commute_single_sub_one_of_mem_center hz
  let I : TwoSidedIdeal (MonoidAlgebra R H) := TwoSidedIdeal.span {δ}
  have hI_form : ∀ x ∈ I, ∃ q : MonoidAlgebra R H, x = δ * q := by
    intro x hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      exact ⟨1, by rw [hy, mul_one]⟩
    | zero => exact ⟨0, by rw [mul_zero]⟩
    | add x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨q₁, rfl⟩ := ih₁
      obtain ⟨q₂, rfl⟩ := ih₂
      exact ⟨q₁ + q₂, (mul_add δ q₁ q₂).symm⟩
    | neg x₁ _ ih =>
      obtain ⟨q, rfl⟩ := ih
      exact ⟨-q, (mul_neg δ q).symm⟩
    | left_absorb a x₁ _ ih =>
      obtain ⟨q, rfl⟩ := ih
      refine ⟨a * q, ?_⟩
      calc a * (δ * q) = (a * δ) * q := (mul_assoc a δ q).symm
        _ = (δ * a) * q := by rw [(hδ_comm a).symm.eq]
        _ = δ * (a * q) := mul_assoc δ a q
    | right_absorb b x₁ _ ih =>
      obtain ⟨q, rfl⟩ := ih
      exact ⟨q * b, mul_assoc δ q b⟩
  have hpow_nat : ∀ (n : ℕ) (h : H) (r : R),
      MonoidAlgebra.single (h * z ^ n) r - MonoidAlgebra.single h r ∈ I := by
    intro n
    induction n with
    | zero =>
      intro h r
      simp [I.zero_mem]
    | succ n ih =>
      intro h r
      have hstep : MonoidAlgebra.single (h * z ^ (n + 1)) r - MonoidAlgebra.single h r =
          (MonoidAlgebra.single (h * z ^ n) r * δ) +
            (MonoidAlgebra.single (h * z ^ n) r - MonoidAlgebra.single h r) := by
        dsimp only [δ]
        rw [mul_sub, mul_one, MonoidAlgebra.single_mul_single, mul_one, pow_succ, ← mul_assoc]
        noncomm_ring
      rw [hstep]
      have hδ_mem : δ ∈ I := TwoSidedIdeal.subset_span (Set.mem_singleton δ)
      exact I.add_mem (I.mul_mem_left (MonoidAlgebra.single (h * z ^ n) r) δ hδ_mem) (ih h r)
  have hpow_int : ∀ (k : ℤ) (h : H) (r : R),
      MonoidAlgebra.single (h * z ^ k) r - MonoidAlgebra.single h r ∈ I := by
    intro k
    cases k with
    | ofNat n =>
      intro h r
      simpa using hpow_nat n h r
    | negSucc n =>
      intro h r
      have h1 := hpow_nat (n + 1) (h * z ^ Int.negSucc n) r
      have hcancel : (h * z ^ Int.negSucc n) * z ^ (n + 1) = h := by
        rw [mul_assoc, ← zpow_natCast, ← zpow_add, Int.negSucc_eq]
        have hexp : -(↑n + 1 : ℤ) + (↑(n + 1) : ℤ) = 0 := by omega
        rw [hexp, zpow_zero, mul_one]
      rw [hcancel] at h1
      have hneg := I.neg_mem h1
      simpa [neg_sub] using hneg
  let s : (H ⧸ N) → H := Quotient.out
  have hs_sec : ∀ h : H, ∃ k : ℤ, h = s (QuotientGroup.mk' N h) * z ^ k := by
    intro h
    have hmk : QuotientGroup.mk' N (s (QuotientGroup.mk' N h)) = QuotientGroup.mk' N h :=
      Quotient.out_eq (QuotientGroup.mk' N h)
    have hmemN : (s (QuotientGroup.mk' N h))⁻¹ * h ∈ Subgroup.zpowers z := by
      rw [← hN, ← QuotientGroup.eq]
      exact hmk
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmemN
    refine ⟨k, ?_⟩
    rw [hk, mul_inv_cancel_left]
  have hdiff_I : ∀ f : MonoidAlgebra R H,
      f - MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) f ∈ I := by
    intro f
    induction f using MonoidAlgebra.induction_linear with
    | zero => simp [I.zero_mem]
    | add f₁ f₂ hf₁ hf₂ =>
      rw [MonoidAlgebra.mapDomain_add]
      have hsplit : (f₁ + f₂) -
          (MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) f₁ +
            MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) f₂) =
          (f₁ - MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) f₁) +
            (f₂ - MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) f₂) := by
        abel
      rw [hsplit]
      exact I.add_mem hf₁ hf₂
    | single h r =>
      rw [MonoidAlgebra.mapDomain_single]
      obtain ⟨k, hk⟩ := hs_sec h
      have hrew : MonoidAlgebra.single h r =
          MonoidAlgebra.single (s (QuotientGroup.mk' N h) * z ^ k) r :=
        congrArg (fun x ↦ MonoidAlgebra.single x r) hk
      rw [hrew]
      exact hpow_int k (s (QuotientGroup.mk' N h)) r
  have hmap_zero : MonoidAlgebra.mapDomain (s ∘ QuotientGroup.mk' N) u = 0 := by
    ext g
    simp only [MonoidAlgebra.mapDomain, Finsupp.mapDomain_comp, MonoidAlgebra.coeff_ofCoeff,
      MonoidAlgebra.coeff_zero]
    have hcoeff : u.coeff.mapDomain (QuotientGroup.mk' N) = 0 :=
      congrArg MonoidAlgebra.coeff hu
    rw [hcoeff, Finsupp.mapDomain_zero, Finsupp.zero_apply]
  have huI : u ∈ I := by
    have h1 := hdiff_I u
    rwa [hmap_zero, sub_zero] at h1
  exact hI_form u huI

private theorem single_zpowers_sub_one_pow_prime {R : Type u} {H : Type v} [Ring R] [Group H]
    {z : H} {p : ℕ} (hp : Nat.Prime p) (hord : orderOf z = p) :
    (MonoidAlgebra.single z (1 : R) - 1) ^ p =
      - ∑ k ∈ Finset.Ico 1 p,
        (MonoidAlgebra.single z (1 : R) - 1) ^ k * (Nat.choose p k : MonoidAlgebra R H) := by
  let δ : MonoidAlgebra R H := MonoidAlgebra.single z (1 : R) - 1
  have hp2 : 2 ≤ p := hp.two_le
  have h1δ : 1 + δ = MonoidAlgebra.single z (1 : R) := add_sub_cancel 1 _
  have hpow1 : (1 + δ) ^ p = 1 := by
    rw [h1δ, MonoidAlgebra.single_pow, one_pow, ← hord, pow_orderOf_eq_one,
      MonoidAlgebra.one_def]
  have hbin : (δ + 1) ^ p =
      ∑ k ∈ Finset.range (p + 1), δ ^ k * (Nat.choose p k : MonoidAlgebra R H) := by
    have h := (Commute.one_right δ).add_pow p
    simpa only [one_pow, mul_one] using h
  rw [add_comm 1 δ, hbin, Finset.sum_range_succ] at hpow1
  simp only [Nat.choose_self, Nat.cast_one, mul_one] at hpow1
  have hp1 : p = (p - 1) + 1 := by omega
  rw [hp1, Finset.sum_range_succ'] at hpow1
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at hpow1
  rw [← hp1] at hpow1
  have hIco : (Finset.range (p - 1)).image (· + 1) = Finset.Ico 1 p := by
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨a, ha, rfl⟩; omega
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
  have hsum_eq : ∑ x ∈ Finset.range (p - 1),
      δ ^ (x + 1) * (Nat.choose p (x + 1) : MonoidAlgebra R H) =
      ∑ k ∈ Finset.Ico 1 p, δ ^ k * (Nat.choose p k : MonoidAlgebra R H) := by
    rw [← hIco, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  rw [hsum_eq] at hpow1
  have h0 : (∑ k ∈ Finset.Ico 1 p, δ ^ k * (Nat.choose p k : MonoidAlgebra R H)) + δ ^ p = 0 := by
    have h1 : 1 + ((∑ k ∈ Finset.Ico 1 p, δ ^ k * (Nat.choose p k : MonoidAlgebra R H)) + δ ^ p) =
        1 + 0 := by
      rw [← add_assoc, add_comm 1 (∑ k ∈ Finset.Ico 1 p, _), hpow1, add_zero]
    exact add_left_cancel h1
  exact eq_neg_of_add_eq_zero_right h0

private theorem isUnit_of_sub_pow_mem_jacobson {A : Type*} [Ring A] {t : A} {p : ℕ}
    (htp : t ^ p ∈ Ring.jacobson A) : IsUnit (1 - t) := by
  let s : A := ∑ i ∈ Finset.range p, t ^ i
  have hfac1 : (1 - t) * s = 1 - t ^ p := by
    have hsum : ∀ m : ℕ, (1 - t) * ∑ i ∈ Finset.range m, t ^ i = 1 - t ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
        noncomm_ring
    exact hsum p
  have hfac2 : s * (1 - t) = 1 - t ^ p := by
    have hsum : ∀ m : ℕ, (∑ i ∈ Finset.range m, t ^ i) * (1 - t) = 1 - t ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        noncomm_ring
    exact hsum p
  have hcomm : (1 - t) * s = s * (1 - t) := hfac1.trans hfac2.symm
  have hu : IsUnit (1 - t ^ p) := by
    have h1 := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp htp) (-1)
    simpa [sub_eq_add_neg] using h1
  obtain ⟨v, hv⟩ := hu
  refine ⟨⟨1 - t, s * ↑v⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hfac1, ← hv, Units.mul_inv]
  · have hcomm_sv : s * ↑v⁻¹ = ↑v⁻¹ * s := by
      have hsv : s * ↑v = ↑v * s := by
        calc s * ↑v = s * (1 - t ^ p) := by rw [hv]
          _ = s * (s * (1 - t)) := by rw [hfac2]
          _ = (s * s) * (1 - t) := (mul_assoc s s (1 - t)).symm
          _ = s * ((1 - t) * s) := by rw [mul_assoc, hcomm]
          _ = (s * (1 - t)) * s := (mul_assoc s (1 - t) s).symm
          _ = ((1 - t) * s) * s := by rw [← hcomm]
          _ = (1 - t ^ p) * s := by rw [hfac1]
          _ = ↑v * s := by rw [hv]
      calc s * ↑v⁻¹ = ↑v⁻¹ * (↑v * s) * ↑v⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑v⁻¹ * (s * ↑v) * ↑v⁻¹ := by rw [hsv]
        _ = ↑v⁻¹ * s := by rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [hcomm_sv, mul_assoc, hfac2, ← hv, Units.inv_mul]

private theorem augmentationIdeal_le_jacobson_of_finite_isPGroup
    {R : Type u} [Ring R] {p : ℕ} (hp : Nat.Prime p) (hpJ : (p : R) ∈ Ring.jacobson R) :
    ∀ (n : ℕ) (H : Type v) [Group H] [Finite H],
      Nat.card H = n → IsPGroup p H →
      (augmentationIdeal R H).asIdeal ≤ Ring.jacobson (MonoidAlgebra R H) := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ _ hcard hH x hx
    have hx_aug : MonoidAlgebra.augmentation R H x = 0 :=
      mem_augmentationIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hx)
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    by_cases hsub : Subsingleton H
    · have hx0 : x = 0 := by
        have h1 : (MonoidAlgebra.uniqueRingEquiv H).symm
            (MonoidAlgebra.uniqueRingEquiv H x) = x :=
          (MonoidAlgebra.uniqueRingEquiv H).left_inv x
        rw [MonoidAlgebra.uniqueRingEquiv_symm_apply] at h1
        have hc : (MonoidAlgebra.uniqueRingEquiv H x) = 0 := by
          have haug : MonoidAlgebra.augmentation R H (MonoidAlgebra.single (1 : H)
              (MonoidAlgebra.uniqueRingEquiv H x)) = 0 := by
            rw [h1, hx_aug]
          simpa using haug
        rw [← h1, hc, MonoidAlgebra.single_zero]
      rw [hx0, mul_zero, add_zero]
      exact isUnit_one
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨z, hz, hord⟩ := IsPGroup.exists_mem_center_orderOf_eq_prime hH
      let N : Subgroup H := Subgroup.zpowers z
      have hN_le : N ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hz
      have : N.Normal := ⟨fun n hn g ↦ by
        have hnc : n ∈ Subgroup.center H := hN_le hn
        have hcomm : g * n = n * g := Subgroup.mem_center_iff.mp hnc g
        simpa [hcomm] using hn⟩
      have hcardN : Nat.card N = p := by
        rw [Nat.card_zpowers, hord]
      have hcard_lt : Nat.card (H ⧸ N) < n := by
        have hmul : Nat.card (H ⧸ N) * Nat.card N = Nat.card H :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup N |>.symm
        rw [hcardN, hcard] at hmul
        have hpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      let π : MonoidAlgebra R H →+* MonoidAlgebra R (H ⧸ N) :=
        MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' N)
      have haug_comp : (MonoidAlgebra.augmentation R (H ⧸ N)).comp π =
          MonoidAlgebra.augmentation R H :=
        MonoidAlgebra.augmentation_comp_mapDomainRingHom R (QuotientGroup.mk' N)
      have hπx : π x ∈ (augmentationIdeal R (H ⧸ N)).asIdeal := by
        rw [TwoSidedIdeal.mem_asIdeal, mem_augmentationIdeal_iff]
        have h1 : MonoidAlgebra.augmentation R (H ⧸ N) (π x) =
            MonoidAlgebra.augmentation R H x :=
          RingHom.congr_fun haug_comp x
        rw [h1, hx_aug]
      have hπxJ : π x ∈ Ring.jacobson (MonoidAlgebra R (H ⧸ N)) :=
        ih (Nat.card (H ⧸ N)) hcard_lt (H ⧸ N) rfl (hH.to_quotient N) hπx
      have hunit_bar : IsUnit (π (1 + y * x)) := by
        rw [map_add, map_one, map_mul]
        exact (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hπxJ) (π y)
      obtain ⟨u, hu⟩ := hunit_bar
      let s : (H ⧸ N) → H := Quotient.out
      let b : MonoidAlgebra R H := MonoidAlgebra.mapDomain s (↑u⁻¹ : MonoidAlgebra R (H ⧸ N))
      have hπb : π b = ↑u⁻¹ := by
        ext c
        simp only [π, b, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain,
          MonoidAlgebra.coeff_ofCoeff]
        have hid : (QuotientGroup.mk' N ∘ s) = id := funext fun q ↦ Quotient.out_eq q
        rw [← Finsupp.mapDomain_comp, hid, Finsupp.mapDomain_id]
      let a : MonoidAlgebra R H := 1 + y * x
      have hab_ker : π (a * b - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ← hu, hπb, Units.mul_inv, sub_self]
      have hba_ker : π (b * a - 1) = 0 := by
        rw [map_sub, map_mul, map_one, ← hu, hπb, Units.inv_mul, sub_self]
      obtain ⟨q₁, hq₁⟩ := mem_ker_mapDomain_quotient_zpowers hz N rfl (a * b - 1) hab_ker
      obtain ⟨q₂, hq₂⟩ := mem_ker_mapDomain_quotient_zpowers hz N rfl (b * a - 1) hba_ker
      let δ : MonoidAlgebra R H := MonoidAlgebra.single z (1 : R) - 1
      have hδ_comm : ∀ f : MonoidAlgebra R H, Commute δ f :=
        commute_single_sub_one_of_mem_center hz
      have hpJ_alg : (p : MonoidAlgebra R H) ∈ Ring.jacobson (MonoidAlgebra R H) := by
        rw [MonoidAlgebra.natCast_def]
        exact single_one_mem_jacobson_of_finite hpJ
      have hδpJ : δ ^ p ∈ Ring.jacobson (MonoidAlgebra R H) := by
        rw [single_zpowers_sub_one_pow_prime hp hord]
        refine (Ring.jacobson (MonoidAlgebra R H)).neg_mem ?_
        refine (Ring.jacobson (MonoidAlgebra R H)).sum_mem fun k hk ↦ ?_
        rw [Finset.mem_Ico] at hk
        obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hk.2
        have hcast : (Nat.choose p k : MonoidAlgebra R H) =
            (p : MonoidAlgebra R H) * (m : MonoidAlgebra R H) := by
          rw [hm, Nat.cast_mul]
        rw [hcast, ← mul_assoc]
        exact (Ring.jacobson (MonoidAlgebra R H)).mul_mem_right _
          ((Ring.jacobson (MonoidAlgebra R H)).mul_mem_left _ hpJ_alg)
      have hab_unit : IsUnit (a * b) := by
        have hpow_mem : (1 - a * b) ^ p ∈ Ring.jacobson (MonoidAlgebra R H) := by
          have hneg : 1 - a * b = -(δ * q₁) := by rw [← hq₁]; noncomm_ring
          rw [hneg, neg_pow, (hδ_comm q₁).mul_pow]
          refine (Ring.jacobson (MonoidAlgebra R H)).mul_mem_left _ ?_
          exact (Ring.jacobson (MonoidAlgebra R H)).mul_mem_right _ hδpJ
        have h1 := isUnit_of_sub_pow_mem_jacobson hpow_mem
        simpa [sub_sub_cancel] using h1
      have hba_unit : IsUnit (b * a) := by
        have hpow_mem : (1 - b * a) ^ p ∈ Ring.jacobson (MonoidAlgebra R H) := by
          have hneg : 1 - b * a = -(δ * q₂) := by rw [← hq₂]; noncomm_ring
          rw [hneg, neg_pow, (hδ_comm q₂).mul_pow]
          refine (Ring.jacobson (MonoidAlgebra R H)).mul_mem_left _ ?_
          exact (Ring.jacobson (MonoidAlgebra R H)).mul_mem_right _ hδpJ
        have h1 := isUnit_of_sub_pow_mem_jacobson hpow_mem
        simpa [sub_sub_cancel] using h1
      obtain ⟨v₁, hv₁⟩ := hab_unit
      obtain ⟨v₂, hv₂⟩ := hba_unit
      refine ⟨⟨a, b * ↑v₁⁻¹, ?_, ?_⟩, rfl⟩
      · rw [← mul_assoc, ← hv₁, Units.mul_inv]
      · have hcomm : b * (a * b) = (b * a) * b := (mul_assoc b a b).symm
        rw [← hv₁, ← hv₂] at hcomm
        have hcomm' : ↑v₂⁻¹ * b = b * ↑v₁⁻¹ := by
          calc ↑v₂⁻¹ * b = ↑v₂⁻¹ * (b * ↑v₁) * ↑v₁⁻¹ := by
                  rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
            _ = ↑v₂⁻¹ * (↑v₂ * b) * ↑v₁⁻¹ := by rw [hcomm]
            _ = b * ↑v₁⁻¹ := by rw [← mul_assoc, Units.inv_mul, one_mul]
        rw [← hcomm', mul_assoc, ← hv₂, Units.inv_mul]

/-- If $p$ is a prime with $p \in J(R)$ and $G$ is a locally finite $p$-group, then
$\Delta(RG) \subseteq J(RG)$ (Zhou 2010). -/
theorem augmentationIdeal_le_jacobson_of_isPGroup {R : Type u} {G : Type v} [Ring R] [Group G]
    {p : ℕ} (hp : Nat.Prime p) (hpJ : (p : R) ∈ Ring.jacobson R)
    [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup p G) :
    (augmentationIdeal R G).asIdeal ≤ Ring.jacobson (MonoidAlgebra R G) := by
  classical
  intro x hx
  have hx_aug : MonoidAlgebra.augmentation R G x = 0 :=
    mem_augmentationIdeal_iff.mp (TwoSidedIdeal.mem_asIdeal.mp hx)
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro y
  let S : Finset G := x.coeff.support ∪ y.coeff.support
  let H : Subgroup G := Subgroup.closure (S : Set G)
  have : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset S
  have hH : IsPGroup p H := hG.to_subgroup H
  let ι : MonoidAlgebra R H →+* MonoidAlgebra R G :=
    MonoidAlgebra.mapDomainRingHom R H.subtype
  let x₀ : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype Subtype.coe_injective x
  let y₀ : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype Subtype.coe_injective y
  have hx_supp : ↑x.coeff.support ⊆ Set.range H.subtype := fun g hg ↦
    ⟨⟨g, Subgroup.subset_closure (Finset.mem_union_left _ (Finset.mem_coe.mp hg))⟩, rfl⟩
  have hy_supp : ↑y.coeff.support ⊆ Set.range H.subtype := fun g hg ↦
    ⟨⟨g, Subgroup.subset_closure (Finset.mem_union_right _ (Finset.mem_coe.mp hg))⟩, rfl⟩
  have hιx₀ : ι x₀ = x := MonoidAlgebra.mapDomain_comapDomain hx_supp Subtype.coe_injective
  have hιy₀ : ι y₀ = y := MonoidAlgebra.mapDomain_comapDomain hy_supp Subtype.coe_injective
  have haug_comp : (MonoidAlgebra.augmentation R G).comp ι =
      MonoidAlgebra.augmentation R H :=
    MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype
  have hx₀_mem : x₀ ∈ (augmentationIdeal R H).asIdeal := by
    rw [TwoSidedIdeal.mem_asIdeal, mem_augmentationIdeal_iff]
    have h1 : MonoidAlgebra.augmentation R G (ι x₀) =
        MonoidAlgebra.augmentation R H x₀ :=
      RingHom.congr_fun haug_comp x₀
    rw [← h1, hιx₀, hx_aug]
  have hx₀J : x₀ ∈ Ring.jacobson (MonoidAlgebra R H) :=
    augmentationIdeal_le_jacobson_of_finite_isPGroup hp hpJ (Nat.card H) H rfl hH hx₀_mem
  have hu₀ : IsUnit (1 + y₀ * x₀) :=
    (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hx₀J) y₀
  have hu : IsUnit (ι (1 + y₀ * x₀)) := hu₀.map ι
  rwa [map_add, map_one, map_mul, hιx₀, hιy₀] at hu

/-- If $R$ is a ring and $G$ is a locally finite $p$-group with $p$ prime and $p \in J(R)$, then
$RG$ is GSNC if and only if $R$ is GSNC and $\Delta(RG)$ is a nil ideal of $RG$. -/
theorem isGSNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup
    {R : Type u} {G : Type v} [Ring R] [Group G] {p : ℕ} (hp : Nat.Prime p)
    (hpJ : (p : R) ∈ Ring.jacobson R) [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup p G) :
    IsGSNC (MonoidAlgebra R G) ↔ IsGSNC R ∧ ∀ x ∈ augmentationIdeal R G, IsNilpotent x := by
  constructor
  · intro hRG
    have hle := augmentationIdeal_le_jacobson_of_isPGroup hp hpJ hG
    have hnil : ∀ x ∈ augmentationIdeal R G, IsNilpotent x :=
      fun x hx ↦ hRG.jacobson_nil x (hle (TwoSidedIdeal.mem_asIdeal.mpr hx))
    have hidem : ∀ e : MonoidAlgebra R G, IsIdempotentElem e → e ∈ augmentationIdeal R G → e = 0 :=
      fun e he he_mem ↦ he.eq_zero_of_isNilpotent (hnil e he_mem)
    exact (isGSNC_monoidAlgebra_iff_of_augmentationIdeal_inter_idempotent hidem).mp hRG
  · rintro ⟨hR, hnil⟩
    have hidem : ∀ e : MonoidAlgebra R G, IsIdempotentElem e → e ∈ augmentationIdeal R G → e = 0 :=
      fun e he he_mem ↦ he.eq_zero_of_isNilpotent (hnil e he_mem)
    exact (isGSNC_monoidAlgebra_iff_of_augmentationIdeal_inter_idempotent hidem).mpr ⟨hR, hnil⟩

end SectionFive

/-! ### Section 3: GUNC group rings -/

section SectionThree

/-- Counterexample for trivial groups: for $R = \mathbb{Q}$ and $G = \{1\}$ (a locally finite
$2$-group), $\mathbb{Q}[G] \cong \mathbb{Q}$ is GUNC, whereas neither $2$ nor any prime $p$ is
nilpotent in $\mathbb{Q}$. -/
theorem pro3_1_pro3_2_counterexample_trivial_group :
    IsGUNC (MonoidAlgebra ℚ Unit) ∧
      TauCeti.Group.IsLocallyFinite Unit ∧ IsPGroup 2 Unit ∧ ¬ IsNilpotent (2 : ℚ) ∧
      ∀ p : ℕ, Nat.Prime p → ¬ IsNilpotent (p : ℚ) := by
  refine ⟨?_, TauCeti.Group.IsLocallyFinite.of_finite, IsPGroup.of_subsingleton 2 Unit, ?_, ?_⟩
  · exact isGUNC_of_ringEquiv (MonoidAlgebra.uniqueRingEquiv Unit).symm isGUNC_of_divisionRing
  · rintro ⟨k, hk⟩
    exact pow_ne_zero k (by norm_num : (2 : ℚ) ≠ 0) hk
  · exact fun p hp ⟨k, hk⟩ ↦ pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero) hk

private theorem isOfFinOrder_of_single_sub_one_isNilpotent {R : Type u} {G : Type v} [Ring R]
    [Nontrivial R] [Group G] {g : G}
    (h : IsNilpotent (MonoidAlgebra.single g (1 : R) - 1)) : IsOfFinOrder g := by
  by_contra hinf
  have hinj : Function.Injective (fun n : ℕ ↦ g ^ n) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : g ^ (b - a) = 1 := by
        rw [pow_sub g hlt.le, hab, mul_inv_cancel]
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨b - a, by omega, hpow⟩)
    · have hpow : g ^ (a - b) = 1 := by
        rw [pow_sub g hgt.le, hab, mul_inv_cancel]
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨a - b, by omega, hpow⟩)
  obtain ⟨k, hk⟩ := h
  have hbin : (MonoidAlgebra.single g (1 : R) - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        MonoidAlgebra.single (g ^ j) ((-1 : R) ^ (k - j) * (Nat.choose k j : R)) := by
    have hcomm : Commute (MonoidAlgebra.single g (1 : R)) (-1 : MonoidAlgebra R G) :=
      (Commute.one_right _).neg_right
    rw [sub_eq_add_neg, hcomm.add_pow k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MonoidAlgebra.single_pow, one_pow, MonoidAlgebra.natCast_def, MonoidAlgebra.one_def,
      ← MonoidAlgebra.single_neg, MonoidAlgebra.single_pow, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single]
    simp only [one_pow, mul_one, one_mul]
  have hcoeff := congrArg (fun f : MonoidAlgebra R G ↦ f.coeff (g ^ k)) hk
  rw [hbin, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
  change (Finsupp.applyAddHom (g ^ k))
      (∑ i ∈ Finset.range (k + 1),
        (MonoidAlgebra.single (g ^ i) ((-1) ^ (k - i) * (Nat.choose k i : R))).coeff) = 0 at hcoeff
  rw [map_sum] at hcoeff
  simp only [Finsupp.applyAddHom_apply] at hcoeff
  rw [Finset.sum_eq_single k] at hcoeff
  · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
    exact one_ne_zero hcoeff
  · intro j _ hjk
    exact Finsupp.single_eq_of_ne (fun h ↦ hjk (hinj h.symm))
  · intro hk_mem
    exact False.elim (hk_mem (Finset.mem_range.mpr (Nat.lt_succ_self k)))

private theorem prime_isNilpotent_of_orderOf_eq_prime_of_single_sub_one_isNilpotent
    {R : Type u} {G : Type v} [Ring R] [Group G] {h : G} {q : ℕ} (hq : Nat.Prime q)
    (hord : orderOf h = q) (hnil : IsNilpotent (MonoidAlgebra.single h (1 : R) - 1)) :
    IsNilpotent (q : R) := by
  let δ : MonoidAlgebra R G := MonoidAlgebra.single h (1 : R) - 1
  have hq2 : 2 ≤ q := hq.two_le
  let u : MonoidAlgebra R G :=
    ∑ j ∈ Finset.Ico 2 (q + 1), (Nat.choose q j : MonoidAlgebra R G) * δ ^ (j - 2)
  have hcomm_δu : Commute δ u := by
    refine Commute.sum_right _ _ _ fun j _ ↦ ?_
    exact (Nat.commute_cast δ _).mul_right ((Commute.refl δ).pow_right _)
  have hrel : (q : MonoidAlgebra R G) * δ = -(δ ^ 2 * u) := by
    have h1δ : 1 + δ = MonoidAlgebra.single h (1 : R) := add_sub_cancel 1 _
    have hpow1 : (1 + δ) ^ q = 1 := by
      rw [h1δ, MonoidAlgebra.single_pow, one_pow, ← hord, pow_orderOf_eq_one,
        MonoidAlgebra.one_def]
    have hbin : (δ + 1) ^ q =
        ∑ j ∈ Finset.range (q + 1), (Nat.choose q j : MonoidAlgebra R G) * δ ^ j := by
      have h := (Commute.one_right δ).add_pow q
      refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      simp only [one_pow, mul_one]
      exact (Nat.commute_cast (δ ^ j) (q.choose j)).eq
    rw [add_comm 1 δ, hbin, Finset.sum_range_succ'] at hpow1
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hpow1
    have hq1_eq : q = (q - 1) + 1 := by omega
    rw [hq1_eq, Finset.sum_range_succ'] at hpow1
    simp only [zero_add, pow_one, Nat.choose_one_right] at hpow1
    rw [← hq1_eq] at hpow1
    have hIco : (Finset.range (q - 1)).image (· + 2) = Finset.Ico 2 (q + 1) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩; omega
      · intro ⟨h1, h2⟩; exact ⟨x - 2, by omega, by omega⟩
    have htail : ∑ x ∈ Finset.range (q - 1),
        (Nat.choose q (x + 1 + 1) : MonoidAlgebra R G) * δ ^ (x + 1 + 1) = δ ^ 2 * u := by
      dsimp only [u]
      rw [Finset.mul_sum, ← hIco, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx2 : x + 1 + 1 = x + 2 := by omega
      have hexp : x + 2 = 2 + ((x + 2) - 2) := by omega
      have hpow_split : δ ^ (x + 2) = δ ^ 2 * δ ^ ((x + 2) - 2) := by
        nth_rw 1 [hexp]
        rw [pow_add]
      calc (Nat.choose q (x + 1 + 1) : MonoidAlgebra R G) * δ ^ (x + 1 + 1)
          = (Nat.choose q (x + 2) : MonoidAlgebra R G) * δ ^ (x + 2) := by rw [hx2]
        _ = (Nat.choose q (x + 2) : MonoidAlgebra R G) * (δ ^ 2 * δ ^ ((x + 2) - 2)) := by
            rw [hpow_split]
        _ = ((Nat.choose q (x + 2) : MonoidAlgebra R G) * δ ^ 2) * δ ^ ((x + 2) - 2) := by
            rw [mul_assoc]
        _ = (δ ^ 2 * (Nat.choose q (x + 2) : MonoidAlgebra R G)) * δ ^ ((x + 2) - 2) := by
            rw [(Nat.commute_cast (δ ^ 2) (q.choose (x + 2))).eq]
        _ = δ ^ 2 * ((Nat.choose q (x + 2) : MonoidAlgebra R G) * δ ^ ((x + 2) - 2)) := by
            rw [mul_assoc]
    rw [htail, add_comm (δ ^ 2 * u) ((q : MonoidAlgebra R G) * δ)] at hpow1
    have hsum0 : (q : MonoidAlgebra R G) * δ + δ ^ 2 * u = 0 := by
      have h1 : ((q : MonoidAlgebra R G) * δ + δ ^ 2 * u) + 1 = 0 + 1 := by
        rw [zero_add]; exact hpow1
      exact add_right_cancel h1
    exact eq_neg_of_add_eq_zero_left hsum0
  obtain ⟨k, hk⟩ := hnil
  have hiter : ∀ m : ℕ,
      (q : MonoidAlgebra R G) ^ m * δ = (-1 : MonoidAlgebra R G) ^ m * δ ^ (m + 1) * u ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc (q : MonoidAlgebra R G) ^ (m + 1) * δ
          = (q : MonoidAlgebra R G) ^ m * ((q : MonoidAlgebra R G) * δ) := by
            rw [pow_succ, mul_assoc]
        _ = (q : MonoidAlgebra R G) ^ m * (-(δ ^ 2 * u)) := by rw [hrel]
        _ = -((q : MonoidAlgebra R G) ^ m * δ) * (δ * u) := by noncomm_ring
        _ = -((-1 : MonoidAlgebra R G) ^ m * δ ^ (m + 1) * u ^ m) * (δ * u) := by rw [ih]
        _ = (-1 : MonoidAlgebra R G) ^ (m + 1) * (δ ^ (m + 1) * (u ^ m * δ)) * u := by
            rw [pow_succ']
            noncomm_ring
        _ = (-1 : MonoidAlgebra R G) ^ (m + 1) * (δ ^ (m + 1) * (δ * u ^ m)) * u := by
            rw [(hcomm_δu.pow_right m).symm.eq]
        _ = (-1 : MonoidAlgebra R G) ^ (m + 1) * δ ^ (m + 1 + 1) * u ^ (m + 1) := by
            rw [pow_succ _ (m + 1), pow_succ u m]
            simp only [mul_assoc]
  have hk_eq : (q : MonoidAlgebra R G) ^ k * δ = 0 := by
    rw [hiter k, pow_succ, hk, zero_mul, mul_zero, zero_mul]
  have hh_ne : h ≠ 1 := by
    intro hh1
    rw [hh1, orderOf_one] at hord
    omega
  have hcoeff := congrArg (fun f : MonoidAlgebra R G ↦ f.coeff h) hk_eq
  rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_pow, one_pow,
    MonoidAlgebra.coeff_single_one_mul, MonoidAlgebra.coeff_zero] at hcoeff
  have hδh : δ.coeff h = 1 := by
    simp [δ, MonoidAlgebra.one_def, hh_ne.symm]
  rw [hδh, mul_one] at hcoeff
  exact ⟨k, hcoeff⟩

private theorem eq_of_prime_isNilpotent {R : Type u} [Ring R] [Nontrivial R] {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpnil : IsNilpotent (p : R))
    (hqnil : IsNilpotent (q : R)) : p = q := by
  by_contra hpq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p q + (q : ℤ) * Nat.gcdB p q := by
    have h := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h
  have hbezR : (1 : R) = (p : R) * (Nat.gcdA p q : R) + (q : R) * (Nat.gcdB p q : R) := by
    have h := congrArg (Int.cast : ℤ → R) hbez
    simpa only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] using h
  have h1 : IsNilpotent ((p : R) * (Nat.gcdA p q : R)) := by
    obtain ⟨m, hm⟩ := hpnil
    exact ⟨m, by rw [(Nat.commute_cast (Nat.gcdA p q : R) p).symm.mul_pow, hm, zero_mul]⟩
  have h2 : IsNilpotent ((q : R) * (Nat.gcdB p q : R)) := by
    obtain ⟨m, hm⟩ := hqnil
    exact ⟨m, by rw [(Nat.commute_cast (Nat.gcdB p q : R) q).symm.mul_pow, hm, zero_mul]⟩
  have hcomm : Commute ((p : R) * (Nat.gcdA p q : R)) ((q : R) * (Nat.gcdB p q : R)) := by
    rw [Commute, SemiconjBy]
    have hab : (Nat.gcdA p q : R) * (Nat.gcdB p q : R) =
        (Nat.gcdB p q : R) * (Nat.gcdA p q : R) := by
      rw [← Int.cast_mul, mul_comm (p.gcdA q), Int.cast_mul]
    calc ((p : R) * (Nat.gcdA p q : R)) * ((q : R) * (Nat.gcdB p q : R))
        = (p : R) * (((Nat.gcdA p q : R) * (q : R)) * (Nat.gcdB p q : R)) := by
          simp only [mul_assoc]
      _ = (p : R) * (((q : R) * (Nat.gcdA p q : R)) * (Nat.gcdB p q : R)) := by
          rw [Nat.commute_cast (Nat.gcdA p q : R) q]
      _ = (p : R) * ((q : R) * ((Nat.gcdA p q : R) * (Nat.gcdB p q : R))) := by
          simp only [mul_assoc]
      _ = ((q : R) * ((Nat.gcdA p q : R) * (Nat.gcdB p q : R))) * (p : R) :=
          (Nat.commute_cast ((q : R) * ((Nat.gcdA p q : R) * (Nat.gcdB p q : R))) p).symm
      _ = ((q : R) * ((Nat.gcdB p q : R) * (Nat.gcdA p q : R))) * (p : R) := by rw [hab]
      _ = ((q : R) * (Nat.gcdB p q : R)) * ((Nat.gcdA p q : R) * (p : R)) := by
          simp only [mul_assoc]
      _ = ((q : R) * (Nat.gcdB p q : R)) * ((p : R) * (Nat.gcdA p q : R)) := by
          rw [Nat.commute_cast (Nat.gcdA p q : R) p]
  have h1_nil : IsNilpotent (1 : R) := by
    rw [hbezR]
    exact hcomm.isNilpotent_add h1 h2
  obtain ⟨k, hk⟩ := h1_nil
  rw [one_pow] at hk
  exact one_ne_zero hk

private theorem exists_prime_pow_of_primeFactors_eq {p : ℕ} (hp : Nat.Prime p) :
    ∀ (m : ℕ), 0 < m → (∀ q ∈ m.primeFactors, q = p) → ∃ k : ℕ, m = p ^ k := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hpos hpf
    by_cases hm1 : m = 1
    · exact ⟨0, by rw [hm1, pow_zero]⟩
    · let q : ℕ := m.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hm1
      have hqdvd : q ∣ m := Nat.minFac_dvd m
      have hqp : q = p := hpf q (Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hpos.ne'⟩)
      have hpdvd : p ∣ m := hqp ▸ hqdvd
      have hdiv_pos : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hpos hpdvd) hp.pos
      have hdiv_lt : m / p < m := Nat.div_lt_self hpos hp.one_lt
      have hdiv_pf : ∀ r ∈ (m / p).primeFactors, r = p := by
        intro r hr
        apply hpf r
        rw [Nat.mem_primeFactors] at hr ⊢
        exact ⟨hr.1, hr.2.1.trans (Nat.div_dvd_of_dvd hpdvd), hpos.ne'⟩
      obtain ⟨k, hk⟩ := ih (m / p) hdiv_lt hdiv_pos hdiv_pf
      refine ⟨k + 1, ?_⟩
      calc m = p * (m / p) := (Nat.mul_div_cancel' hpdvd).symm
        _ = p * p ^ k := by rw [hk]
        _ = p ^ (k + 1) := (pow_succ' p k).symm

private theorem isPGroup_and_prime_isNilpotent_of_single_sub_one_isNilpotent
    {R : Type u} {G : Type v} [Ring R] [Nontrivial R] [Group G] [Nontrivial G]
    (hsingle : ∀ g : G, IsNilpotent (MonoidAlgebra.single g (1 : R) - 1)) :
    ∃ p : ℕ, Nat.Prime p ∧ IsPGroup p G ∧ IsNilpotent (p : R) := by
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hfin₀ : IsOfFinOrder g₀ := isOfFinOrder_of_single_sub_one_isNilpotent (hsingle g₀)
  have hord_gt : 1 < orderOf g₀ := by
    have hpos : 0 < orderOf g₀ := hfin₀.orderOf_pos
    have hne1 : orderOf g₀ ≠ 1 := fun h ↦ hg₀ (orderOf_eq_one_iff.mp h)
    omega
  let p : ℕ := (orderOf g₀).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ orderOf g₀ := Nat.minFac_dvd (orderOf g₀)
  let h₀ : G := g₀ ^ (orderOf g₀ / p)
  have hord_h₀ : orderOf h₀ = p := by
    rw [orderOf_pow' g₀ (Nat.div_ne_zero_iff_of_dvd hpdvd |>.mpr
      ⟨by omega, hp.ne_zero⟩)]
    have hgcd : Nat.gcd (orderOf g₀) (orderOf g₀ / p) = orderOf g₀ / p :=
      Nat.gcd_eq_right (Nat.div_dvd_of_dvd hpdvd)
    rw [hgcd, Nat.div_div_self hpdvd (by omega)]
  have hpnil : IsNilpotent (p : R) :=
    prime_isNilpotent_of_orderOf_eq_prime_of_single_sub_one_isNilpotent hp hord_h₀ (hsingle h₀)
  refine ⟨p, hp, ?_, hpnil⟩
  intro g
  have hfin : IsOfFinOrder g := isOfFinOrder_of_single_sub_one_isNilpotent (hsingle g)
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hprime_eq : ∀ q ∈ (orderOf g).primeFactors, q = p := by
    intro q hq
    have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ orderOf g := Nat.dvd_of_mem_primeFactors hq
    let hq_el : G := g ^ (orderOf g / q)
    have hord_hq : orderOf hq_el = q := by
      rw [orderOf_pow' g (Nat.div_ne_zero_iff_of_dvd hq_dvd |>.mpr
        ⟨hpos.ne', hq_prime.ne_zero⟩)]
      have hgcd : Nat.gcd (orderOf g) (orderOf g / q) = orderOf g / q :=
        Nat.gcd_eq_right (Nat.div_dvd_of_dvd hq_dvd)
      rw [hgcd, Nat.div_div_self hq_dvd hpos.ne']
    have hqnil : IsNilpotent (q : R) :=
      prime_isNilpotent_of_orderOf_eq_prime_of_single_sub_one_isNilpotent
        hq_prime hord_hq (hsingle hq_el)
    exact eq_of_prime_isNilpotent hq_prime hp hqnil hpnil
  obtain ⟨k, hk⟩ := exists_prime_pow_of_primeFactors_eq hp (orderOf g) hpos hprime_eq
  exact ⟨k, by rw [← hk, pow_orderOf_eq_one]⟩

/-- If $R$ is a nontrivial ring and $G$ is a nontrivial group such that $RG$ is GUNC, then $R$ is
GUNC and there exists a prime $p$ such that $G$ is a $p$-group and $p \in \mathrm{Nil}(R)$. -/
theorem isGUNC_monoidAlgebra_imp {R : Type u} {G : Type v} [Ring R] [Nontrivial R] [Group G]
    [Nontrivial G] (hRG : IsGUNC (MonoidAlgebra R G)) :
    IsGUNC R ∧ ∃ p : ℕ, Nat.Prime p ∧ IsPGroup p G ∧ IsNilpotent (p : R) := by
  rcases isGUNC_iff_local_or_uniquelyNilClean.mp hRG with ⟨hloc, hJ⟩ | hunc
  · have haug_nil : ∀ x ∈ augmentationIdeal R G, IsNilpotent x := by
      intro x hx
      have hnu : ¬ IsUnit x := by
        intro hu
        have huR : IsUnit (MonoidAlgebra.augmentation R G x) :=
          hu.map (MonoidAlgebra.augmentation R G)
        rw [mem_augmentationIdeal_iff.mp hx] at huR
        exact not_isUnit_zero huR
      have hxJ : x ∈ Ring.jacobson (MonoidAlgebra R G) := by
        rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
        intro r
        by_cases h1 : IsUnit (1 + r * x)
        · exact h1
        · have hsum : IsUnit ((1 + r * x) + -(r * x)) := by simp
          rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1' | h2
          · exact False.elim (h1 h1')
          · obtain ⟨v, hv⟩ := h2
            have hrx : IsUnit (r * x) := ⟨-v, by simp [hv]⟩
            exact False.elim (hnu (isUnit_of_mul_isUnit_right hrx))
      exact hJ x hxJ
    have hR : IsGUNC R := by
      obtain ⟨hQ, _⟩ := (isGUNC_iff_quotient_nil_ideal (augmentationIdeal R G) haug_nil).mp hRG
      exact isGUNC_of_ringEquiv (augmentationQuotientRingEquiv R G) hQ
    have hsingle : ∀ g : G, IsNilpotent (MonoidAlgebra.single g (1 : R) - 1) := by
      intro g
      apply haug_nil
      rw [mem_augmentationIdeal_iff, map_sub, map_one,
        MonoidAlgebra.augmentation_single, sub_self]
    exact ⟨hR, isPGroup_and_prime_isNilpotent_of_single_sub_one_isNilpotent hsingle⟩
  · have huncR : Ring.IsUniquelyNilCleanRing R := ⟨fun r ↦ by
      obtain ⟨e, ⟨he, hnil⟩, huniq⟩ :=
        hunc.isUniquelyNilCleanElement (MonoidAlgebra.single (1 : G) r)
      refine ⟨MonoidAlgebra.augmentation R G e,
        ⟨he.map (MonoidAlgebra.augmentation R G), ?_⟩, ?_⟩
      · have heq : r - MonoidAlgebra.augmentation R G e =
            MonoidAlgebra.augmentation R G (MonoidAlgebra.single (1 : G) r - e) := by
          rw [map_sub, MonoidAlgebra.augmentation_single]
        rw [heq]
        exact hnil.map (MonoidAlgebra.augmentation R G)
      · rintro f ⟨hf, hfnil⟩
        have hfe : MonoidAlgebra.single (1 : G) f = e := huniq (MonoidAlgebra.single (1 : G) f) ⟨by
          rw [IsIdempotentElem, MonoidAlgebra.single_mul_single, one_mul, hf.eq], by
          have heq : MonoidAlgebra.single (1 : G) r - MonoidAlgebra.single (1 : G) f =
              MonoidAlgebra.single (1 : G) (r - f) := by
            rw [MonoidAlgebra.single_sub]
          rw [heq]
          obtain ⟨k, hk⟩ := hfnil
          exact ⟨k, by rw [MonoidAlgebra.single_pow, one_pow, hk, MonoidAlgebra.single_zero]⟩⟩
        calc f = MonoidAlgebra.augmentation R G (MonoidAlgebra.single (1 : G) f) :=
              (MonoidAlgebra.augmentation_single R 1 f).symm
          _ = MonoidAlgebra.augmentation R G e := by rw [hfe]⟩
    have hsingle : ∀ g : G, IsNilpotent (MonoidAlgebra.single g (1 : R) - 1) := by
      intro g
      let u : (MonoidAlgebra R G)ˣ :=
        ⟨MonoidAlgebra.single g (1 : R), MonoidAlgebra.single g⁻¹ (1 : R),
          by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def],
          by simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]⟩
      obtain ⟨e, ⟨he, hnil⟩, _⟩ := hunc.isUniquelyNilCleanElement (u : MonoidAlgebra R G)
      have hab : Ring.IsIdempotentCentral (MonoidAlgebra R G) :=
        @Ring.IsUniquelyNilCleanRing.toIsIdempotentCentral _ _ hunc
      have hcomm : e * (u : MonoidAlgebra R G) = (u : MonoidAlgebra R G) * e :=
        (hab.commute_of_isIdempotentElem he _).eq
      have he_unit : IsUnit e := by
        have heq : e = (u : MonoidAlgebra R G) + -((u : MonoidAlgebra R G) - e) := by
          noncomm_ring
        rw [heq]
        refine isUnit_add_of_isUnit_of_isNilpotent_of_commute u.isUnit hnil.neg ?_
        rw [Commute, SemiconjBy]
        calc -((u : MonoidAlgebra R G) - e) * (u : MonoidAlgebra R G)
            = -((u : MonoidAlgebra R G) * (u : MonoidAlgebra R G)) +
                e * (u : MonoidAlgebra R G) := by noncomm_ring
          _ = -((u : MonoidAlgebra R G) * (u : MonoidAlgebra R G)) +
                (u : MonoidAlgebra R G) * e := by rw [hcomm]
          _ = (u : MonoidAlgebra R G) * -((u : MonoidAlgebra R G) - e) := by noncomm_ring
      have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
      rw [he1] at hnil
      exact hnil
    exact ⟨@isGUNC_of_isUniquelyNilCleanRing R _ huncR,
      isPGroup_and_prime_isNilpotent_of_single_sub_one_isNilpotent hsingle⟩

private theorem augmentationIdeal_nil_of_finite_isPGroup_of_prime_isNilpotent
    {R : Type u} [Ring R] {p : ℕ} (hp : Nat.Prime p) (hpnil : IsNilpotent (p : R)) :
    ∀ (n : ℕ) (H : Type v) [Group H] [Finite H],
      Nat.card H = n → IsPGroup p H →
      ∀ x ∈ augmentationIdeal R H, IsNilpotent x := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ _ hcard hH x hx
    have hx_aug : MonoidAlgebra.augmentation R H x = 0 := mem_augmentationIdeal_iff.mp hx
    by_cases hsub : Subsingleton H
    · have hx0 : x = 0 := by
        have h1 : (MonoidAlgebra.uniqueRingEquiv H).symm
            (MonoidAlgebra.uniqueRingEquiv H x) = x :=
          (MonoidAlgebra.uniqueRingEquiv H).left_inv x
        rw [MonoidAlgebra.uniqueRingEquiv_symm_apply] at h1
        have hc : (MonoidAlgebra.uniqueRingEquiv H x) = 0 := by
          have haug : MonoidAlgebra.augmentation R H (MonoidAlgebra.single (1 : H)
              (MonoidAlgebra.uniqueRingEquiv H x)) = 0 := by
            rw [h1, hx_aug]
          simpa using haug
        rw [← h1, hc, MonoidAlgebra.single_zero]
      rw [hx0]
      exact IsNilpotent.zero
    · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
      obtain ⟨z, hz, hord⟩ := IsPGroup.exists_mem_center_orderOf_eq_prime hH
      let N : Subgroup H := Subgroup.zpowers z
      have hN_le : N ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hz
      have : N.Normal := ⟨fun n hn g ↦ by
        have hnc : n ∈ Subgroup.center H := hN_le hn
        have hcomm : g * n = n * g := Subgroup.mem_center_iff.mp hnc g
        simpa [hcomm] using hn⟩
      have hcardN : Nat.card N = p := by
        rw [Nat.card_zpowers, hord]
      have hcard_lt : Nat.card (H ⧸ N) < n := by
        have hmul : Nat.card (H ⧸ N) * Nat.card N = Nat.card H :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup N |>.symm
        rw [hcardN, hcard] at hmul
        have hpos : 0 < Nat.card (H ⧸ N) := Nat.card_pos
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      let π : MonoidAlgebra R H →+* MonoidAlgebra R (H ⧸ N) :=
        MonoidAlgebra.mapDomainRingHom R (QuotientGroup.mk' N)
      have haug_comp : (MonoidAlgebra.augmentation R (H ⧸ N)).comp π =
          MonoidAlgebra.augmentation R H :=
        MonoidAlgebra.augmentation_comp_mapDomainRingHom R (QuotientGroup.mk' N)
      have hπx : π x ∈ augmentationIdeal R (H ⧸ N) := by
        rw [mem_augmentationIdeal_iff]
        have h1 : MonoidAlgebra.augmentation R (H ⧸ N) (π x) =
            MonoidAlgebra.augmentation R H x :=
          RingHom.congr_fun haug_comp x
        rw [h1, hx_aug]
      obtain ⟨k, hk⟩ := ih (Nat.card (H ⧸ N)) hcard_lt (H ⧸ N) rfl (hH.to_quotient N) (π x) hπx
      have hπxk : π (x ^ k) = 0 := by rw [map_pow, hk]
      obtain ⟨q, hq⟩ := mem_ker_mapDomain_quotient_zpowers hz N rfl (x ^ k) hπxk
      let δ : MonoidAlgebra R H := MonoidAlgebra.single z (1 : R) - 1
      have hδ_comm : ∀ f : MonoidAlgebra R H, Commute δ f :=
        commute_single_sub_one_of_mem_center hz
      have hpnil_alg : IsNilpotent (p : MonoidAlgebra R H) := by
        obtain ⟨m, hm⟩ := hpnil
        refine ⟨m, ?_⟩
        rw [MonoidAlgebra.natCast_def, MonoidAlgebra.single_pow, hm, MonoidAlgebra.single_zero]
      have hδp_nil : IsNilpotent (δ ^ p) := by
        rw [single_zpowers_sub_one_pow_prime hp hord]
        suffices hsum : IsNilpotent
            (∑ j ∈ Finset.Ico 1 p, δ ^ j * (Nat.choose p j : MonoidAlgebra R H)) by
          obtain ⟨m, hm⟩ := hsum
          exact ⟨m, by rw [neg_pow, hm, mul_zero]⟩
        obtain ⟨m, hm⟩ := hpnil_alg
        refine ⟨m, ?_⟩
        have hdiv_sum : ∃ w : MonoidAlgebra R H,
            (∑ j ∈ Finset.Ico 1 p, δ ^ j * (Nat.choose p j : MonoidAlgebra R H)) =
              (p : MonoidAlgebra R H) * w := by
          refine ⟨∑ j ∈ Finset.Ico 1 p,
            δ ^ j * ((Nat.choose p j / p : ℕ) : MonoidAlgebra R H), ?_⟩
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hdvd : p ∣ Nat.choose p j := hp.dvd_choose_self (by omega) hj.2
          have hcast : (Nat.choose p j : MonoidAlgebra R H) =
              (p : MonoidAlgebra R H) * ((Nat.choose p j / p : ℕ) : MonoidAlgebra R H) := by
            have hmul := Nat.mul_div_cancel' hdvd
            nth_rw 1 [← hmul]
            rw [Nat.cast_mul]
          rw [hcast, ← mul_assoc, (Nat.commute_cast (δ ^ j) p).eq, mul_assoc]
        obtain ⟨w, hw⟩ := hdiv_sum
        rw [hw, (Nat.commute_cast w p).symm.mul_pow, hm, zero_mul]
      obtain ⟨m, hm⟩ := hδp_nil
      refine ⟨k * (p * m), ?_⟩
      rw [pow_mul, hq, (hδ_comm q).mul_pow, pow_mul δ p m, hm, zero_mul]

private theorem augmentationIdeal_nil_of_isPGroup_of_prime_isNilpotent
    {R : Type u} {G : Type v} [Ring R] [Group G] {p : ℕ} (hp : Nat.Prime p)
    (hpnil : IsNilpotent (p : R)) [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup p G) :
    ∀ x ∈ augmentationIdeal R G, IsNilpotent x := by
  classical
  intro x hx
  have hx_aug : MonoidAlgebra.augmentation R G x = 0 := mem_augmentationIdeal_iff.mp hx
  let H : Subgroup G := Subgroup.closure (x.coeff.support : Set G)
  have : Finite H := TauCeti.Group.IsLocallyFinite.finite_closure_finset x.coeff.support
  have hH : IsPGroup p H := hG.to_subgroup H
  let ι : MonoidAlgebra R H →+* MonoidAlgebra R G :=
    MonoidAlgebra.mapDomainRingHom R H.subtype
  let x₀ : MonoidAlgebra R H := MonoidAlgebra.comapDomain H.subtype Subtype.coe_injective x
  have hx_supp : ↑x.coeff.support ⊆ Set.range H.subtype := fun g hg ↦
    ⟨⟨g, Subgroup.subset_closure (Finset.mem_coe.mp hg)⟩, rfl⟩
  have hιx₀ : ι x₀ = x := MonoidAlgebra.mapDomain_comapDomain hx_supp Subtype.coe_injective
  have haug_comp : (MonoidAlgebra.augmentation R G).comp ι =
      MonoidAlgebra.augmentation R H :=
    MonoidAlgebra.augmentation_comp_mapDomainRingHom R H.subtype
  have hx₀_mem : x₀ ∈ augmentationIdeal R H := by
    rw [mem_augmentationIdeal_iff]
    have h1 : MonoidAlgebra.augmentation R G (ι x₀) =
        MonoidAlgebra.augmentation R H x₀ :=
      RingHom.congr_fun haug_comp x₀
    rw [← h1, hιx₀, hx_aug]
  obtain ⟨k, hk⟩ :=
    augmentationIdeal_nil_of_finite_isPGroup_of_prime_isNilpotent hp hpnil (Nat.card H) H rfl hH
      x₀ hx₀_mem
  refine ⟨k, ?_⟩
  rw [← hιx₀, ← map_pow, hk, map_zero]

/-- If $R$ is a ring and $G$ is a nontrivial locally finite $p$-group with $p$ prime, then $RG$
is GUNC if and only if $R$ is GUNC and $p \in \mathrm{Nil}(R)$. -/
theorem isGUNC_monoidAlgebra_iff_of_isLocallyFinite_isPGroup
    {R : Type u} {G : Type v} [Ring R] [Group G] [Nontrivial G] {p : ℕ} (hp : Nat.Prime p)
    [TauCeti.Group.IsLocallyFinite G] (hG : IsPGroup p G) :
    IsGUNC (MonoidAlgebra R G) ↔ IsGUNC R ∧ IsNilpotent (p : R) := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hRG
    by_cases hnt : Nontrivial R
    · obtain ⟨hR, q, hq, hGq, hqnil⟩ := isGUNC_monoidAlgebra_imp hRG
      have : Fact q.Prime := ⟨hq⟩
      have hpq : p = q := by
        by_contra hne
        have hsub : Subsingleton G := hG.subsingleton_of_ne hGq hne
        exact false_of_nontrivial_of_subsingleton G
      rw [hpq]
      exact ⟨hR, hqnil⟩
    · rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨?_, ⟨1, Subsingleton.elim _ _⟩⟩
      intro a ha
      exact False.elim (ha ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
        Subsingleton.elim _ _⟩)
  · rintro ⟨hR, hpnil⟩
    have haug_nil : ∀ x ∈ augmentationIdeal R G, IsNilpotent x :=
      augmentationIdeal_nil_of_isPGroup_of_prime_isNilpotent hp hpnil hG
    rw [isGUNC_iff_quotient_nil_ideal (augmentationIdeal R G) haug_nil]
    refine ⟨isGUNC_of_ringEquiv (augmentationQuotientRingEquiv R G).symm hR, ?_⟩
    have habR : Ring.IsIdempotentCentral R := hR.isIdempotentCentral
    refine isIdempotentCentral_of_forall_mem_subring_center fun e he ↦ ?_
    have heR : IsIdempotentElem (MonoidAlgebra.augmentation R G e) :=
      he.map (MonoidAlgebra.augmentation R G)
    let f₀ : MonoidAlgebra R G :=
      MonoidAlgebra.single 1 (MonoidAlgebra.augmentation R G e)
    have hf₀_idem : IsIdempotentElem f₀ := by
      rw [IsIdempotentElem]
      dsimp only [f₀]
      rw [MonoidAlgebra.single_mul_single, one_mul, heR.eq]
    have hf₀_center : f₀ ∈ Subring.center (MonoidAlgebra R G) := by
      rw [Subring.mem_center_iff]
      intro g
      exact (MonoidAlgebra.single_commute (fun x ↦ Commute.one_left x)
        (fun r ↦ (habR.commute_of_isIdempotentElem heR r).eq) g).symm
    have hdiff_mem : e - f₀ ∈ augmentationIdeal R G := by
      rw [mem_augmentationIdeal_iff, map_sub]
      dsimp only [f₀]
      rw [MonoidAlgebra.augmentation_single, sub_self]
    have hcomm : Commute e f₀ := Subring.mem_center_iff.mp hf₀_center e
    have he_eq : e = f₀ :=
      IsIdempotentElem.eq_of_sub_isNilpotent_of_commute he hf₀_idem hcomm (haug_nil _ hdiff_mem)
    rw [he_eq]
    exact hf₀_center

end SectionThree

end Papers.arxiv_2404_10651
