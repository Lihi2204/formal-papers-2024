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

public import Papers.arxiv_2404_10651.GsncStructure
public import Papers.arxiv_2404_10651.GuncCriteria

import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Classification and Structural Equivalences for GSNC Rings

This module formalizes Section 4 (Part 2: Lemma 4.15 through Proposition 4.25, labeled
`\label{lem3.15}` through `\label{pro3.24}` in the TeX source) of Peter Danchev, Omid
Hasanzadeh, Arash Javan, and Ahmad Moussavi, *Rings whose Non-Invertible Elements are Strongly
Nil-Clean* (`arXiv:2404.10651v1`).

## Main declarations

- `Papers.arxiv_2404_10651.isGSNC_iff_of_isSemiLocalRing`: Lemma 4.15.
- `Papers.arxiv_2404_10651.isGSNC_iff_of_isSemisimpleRing`: Corollary 4.16.
- `Papers.arxiv_2404_10651.isGSNC_iff_of_isAbelianRing`: Proposition 4.17.
- `Papers.arxiv_2404_10651.isStronglyNilCleanRing_iff_isUU_and_isStronglyCleanRing`:
  Proposition 4.18.
- `Papers.arxiv_2404_10651.isStronglyNilCleanElem_iff_mem_one_add_nilpotent_of_isUnit`,
  `Papers.arxiv_2404_10651.isUU_iff_forall_isUnit_isStronglyNilCleanElem`:
  Lemma 4.19.
- `Papers.arxiv_2404_10651.isStronglyNilCleanRing_iff_isUU_and_isGSNC`:
  Corollary 4.20.
- `Papers.arxiv_2404_10651.tfae_of_isUU`: Corollary 4.21.
- `Papers.arxiv_2404_10651.isGUNC_iff_isAbelianRing_and_isGSNC`:
  Proposition 4.22.
- `Papers.arxiv_2404_10651.isGSNC_iff_of_isNRRing`: Lemma 4.23.
- `Papers.arxiv_2404_10651.exa3_23_part1`, `Papers.arxiv_2404_10651.exa3_23_part2`,
  `Papers.arxiv_2404_10651.exa3_23_part3`: Example 4.24.
- `Papers.arxiv_2404_10651.tfae_of_idempotents_trivial_of_jacobson_nil`:
  Proposition 4.25.
-/

public section

namespace Papers.arxiv_2404_10651

open PaperLib

universe u v

section SectionFourPartTwo

variable {R : Type u} [Ring R]

private def jacobsonTwoSided' (S : Type u) [Ring S] : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' (Ring.jacobson S) (Ring.jacobson S).zero_mem (Ring.jacobson S).add_mem
    (Ring.jacobson S).neg_mem (fun {_ _} hy ↦ (Ring.jacobson S).mul_mem_left _ hy)
    (fun {_ _} hx ↦ (Ring.jacobson S).mul_mem_right _ hx)

private theorem isGSNC_of_ringEquiv' {A : Type u} {B : Type v} [Ring A] [Ring B] (e : A ≃+* B)
    (hA : IsGSNC A) : IsGSNC B := by
  intro b hb
  have ha : ¬ IsUnit (e.symm b) := fun hu ↦ hb (by simpa using hu.map e.toRingHom)
  obtain ⟨idA, q, hid, ⟨k, hk⟩, hcomm, heq⟩ := hA (e.symm b) ha
  refine ⟨e idA, e q, ?_, ⟨k, ?_⟩, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, hid.eq]
  · rw [← map_pow, hk, map_zero]
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq]
  · rw [← map_add, ← heq, e.apply_symm_apply]

private theorem isStronglyNilCleanRing_of_ringEquiv' {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (hA : Ring.IsStronglyNilCleanRing A) : Ring.IsStronglyNilCleanRing B := by
  refine ⟨fun b ↦ ?_⟩
  obtain ⟨idA, q, hid, ⟨k, hk⟩, hcomm, heq⟩ := hA.isStronglyNilCleanElement (e.symm b)
  refine ⟨e idA, e q, ?_, ⟨k, ?_⟩, ?_, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, hid.eq]
  · rw [← map_pow, hk, map_zero]
  · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hcomm.eq]
  · rw [← map_add, ← heq, e.apply_symm_apply]

private def quotientRingEquivBot {S : Type u} [Ring S] (hJ : Ring.jacobson S = ⊥) :
    (S ⧸ Ring.jacobson S) ≃+* S where
  toFun := Ideal.Quotient.lift (Ring.jacobson S) (RingHom.id S) fun a ha ↦ by
    rw [hJ] at ha
    exact ha
  invFun := Ideal.Quotient.mk (Ring.jacobson S)
  left_inv x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv _ := rfl
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  map_add' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl

private theorem isLocalRing_of_quotient_jacobson_isLocalRing
    (hQ : IsLocalRing (R ⧸ Ring.jacobson R)) : IsLocalRing R := by
  have : IsLocalRing (R ⧸ Ring.jacobson R) := hQ
  have hnt : Nontrivial R := by
    refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
    have hq10 : (1 : R ⧸ Ring.jacobson R) = 0 := by
      change Ideal.Quotient.mk (Ring.jacobson R) 1 = Ideal.Quotient.mk (Ring.jacobson R) 0
      rw [h10]
    exact one_ne_zero hq10
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
  let π := Ideal.Quotient.mk (Ring.jacobson R)
  have hq : IsUnit (π a + π b) := by
    rw [← map_add]
    exact hab.map π
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hq with ha | hb
  · exact Or.inl (isUnit_of_map_unit π a ha)
  · exact Or.inr (isUnit_of_map_unit π b hb)

private theorem isLocalRing_of_ringEquiv {A : Type u} {B : Type v} [Ring A] [Ring B]
    (e : A ≃+* B) (hB : IsLocalRing B) : IsLocalRing A := by
  have : IsLocalRing B := hB
  have hnt : Nontrivial A :=
    ⟨⟨1, 0, fun h10 ↦ zero_ne_one (α := B) (by simpa using congrArg e h10.symm)⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
  have heab : IsUnit (e a + e b) := by
    rw [← map_add]
    exact hab.map e.toRingHom
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add heab with ha | hb
  · left
    simpa using ha.map e.symm.toRingHom
  · right
    simpa using hb.map e.symm.toRingHom

private noncomputable def ringEquivZModTwoOfStronglyNilCleanDivisionRing {D : Type u}
    [DivisionRing D] (hD : Ring.IsStronglyNilCleanRing D) : D ≃+* ZMod 2 := by
  classical
  have h01 : ∀ x : D, x = 0 ∨ x = 1 := by
    intro x
    obtain ⟨k, hk⟩ :=
      isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp (hD.isStronglyNilCleanElement x)
    have hsub : x - x ^ 2 = 0 := IsNilpotent.eq_zero ⟨k, hk⟩
    have hfac : x * (1 - x) = 0 := by
      calc x * (1 - x) = x - x ^ 2 := by noncomm_ring
        _ = 0 := hsub
    rcases mul_eq_zero.mp hfac with rfl | h1x
    · exact Or.inl rfl
    · exact Or.inr (sub_eq_zero.mp h1x).symm
  have htwo : (1 : D) + 1 = 0 := by
    rcases h01 (1 + 1) with h0 | h1
    · exact h0
    · exfalso
      have h10 : (1 : D) = 0 := by
        calc (1 : D) = (1 + 1) - 1 := by noncomm_ring
          _ = 1 - 1 := by rw [h1]
          _ = 0 := sub_self 1
      exact one_ne_zero h10
  refine
    { toFun := fun x ↦ if x = 0 then 0 else 1
      invFun := fun z ↦ if z = 0 then 0 else 1
      left_inv := fun x ↦ by
        rcases h01 x with rfl | rfl <;> simp
      right_inv := fun z ↦ by
        fin_cases z
        · change (if (0 : D) = 0 then (0 : ZMod 2) else 1) = 0
          simp
        · change (if (1 : D) = 0 then (0 : ZMod 2) else 1) = 1
          simp
      map_mul' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;> simp
      map_add' := fun x y ↦ by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl
        · simp
        · simp
        · simp
        · simp only [one_ne_zero, ↓reduceIte]
          rw [htwo]
          simp only [↓reduceIte]
          decide }

/-! ### Semi-local, semisimple, and abelian GSNC rings (`lem3.15`–`pronew`) -/

/-- **Lemma 4.15**: A semi-local ring $R$ is GSNC if and only if either $R$
is a local ring with nil $J(R)$, or $R$ is strongly nil-clean, or
$R / J(R) \cong \mathrm{M}_2(\mathbb{Z}_2)$ with $J(R)$ nil. -/
theorem isGSNC_iff_of_isSemiLocalRing (hR : IsSemilocalRing R) :
    IsGSNC R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      Ring.IsStronglyNilCleanRing R ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) := by
  let J := jacobsonTwoSided' R
  have hJas : J.asIdeal = Ring.jacobson R := by
    ext x
    simp [J, jacobsonTwoSided', TwoSidedIdeal.mem_asIdeal]
  let eQ : (R ⧸ J.asIdeal) ≃+* (R ⧸ Ring.jacobson R) :=
    { toFun := Ideal.Quotient.lift J.asIdeal (Ideal.Quotient.mk (Ring.jacobson R)) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hJas ▸ ha)
      invFun := Ideal.Quotient.lift (Ring.jacobson R) (Ideal.Quotient.mk J.asIdeal) fun a ha ↦
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hJas.symm ▸ ha)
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
  constructor
  · intro hGSNC
    obtain ⟨hJ, hQ_gsnc⟩ := isGSNC_iff_quotient_jacobson.mp hGSNC
    have hJ' : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hJ x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hR.isSemisimpleRing_quotient_jacobson
    obtain ⟨n, D, d, instD, hd, ⟨e⟩⟩ :=
      IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
    have hPi_gsnc : IsGSNC (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
      isGSNC_of_ringEquiv' e hQ_gsnc
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · right; left
      have hPi_snc :
          Ring.IsStronglyNilCleanRing (∀ i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
        ⟨fun a ↦ ⟨0, 0, IsIdempotentElem.zero, IsNilpotent.zero, Commute.zero_left 0,
          Subsingleton.elim a (0 + 0)⟩⟩
      have hQJ_snc : Ring.IsStronglyNilCleanRing (R ⧸ J.asIdeal) :=
        isStronglyNilCleanRing_of_ringEquiv' (eQ.trans e).symm hPi_snc
      exact (isStronglyNilCleanRing_iff_quotient_of_nil_ideal J hJ').mpr hQJ_snc
    · by_cases hn1 : n = 1
      · subst hn1
        let e1 : (∀ i : Fin 1, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃+*
            Matrix (Fin (d 0)) (Fin (d 0)) (D 0) :=
          { toFun := fun f ↦ f 0
            invFun := fun M i ↦ Subsingleton.elim i 0 ▸ M
            left_inv := fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl }
        have hM0 : IsGSNC (Matrix (Fin (d 0)) (Fin (d 0)) (D 0)) :=
          isGSNC_of_ringEquiv' e1 hPi_gsnc
        have hd0_pos : 0 < d 0 := Nat.pos_of_ne_zero (hd 0).out
        by_cases hk1 : d 0 = 1
        · left
          let eMat1 : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃+* D 0 :=
            { toFun := fun M ↦ M ⟨0, hd0_pos⟩ ⟨0, hd0_pos⟩
              invFun := fun x _ _ ↦ x
              left_inv := fun M ↦ by
                ext i j
                have hi : i = ⟨0, hd0_pos⟩ := Fin.ext (by have := i.isLt; omega)
                have hj : j = ⟨0, hd0_pos⟩ := Fin.ext (by have := j.isLt; omega)
                rw [hi, hj]
              right_inv := fun _ ↦ rfl
              map_mul' := fun A B ↦ by
                change (∑ k : Fin (d 0), A ⟨0, hd0_pos⟩ k * B k ⟨0, hd0_pos⟩) =
                  A ⟨0, hd0_pos⟩ ⟨0, hd0_pos⟩ * B ⟨0, hd0_pos⟩ ⟨0, hd0_pos⟩
                rw [Finset.sum_eq_single ⟨0, hd0_pos⟩]
                · intro k _ hk
                  exfalso
                  apply hk
                  exact Fin.ext (by have := k.isLt; omega)
                · intro hnot
                  exact False.elim (hnot (Finset.mem_univ _))
              map_add' := fun _ _ ↦ rfl }
          have hlocD : IsLocalRing (D 0) :=
            IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ by
              by_cases ha : a = 0
              · rw [ha, zero_add] at hab
                exact Or.inr hab
              · exact Or.inl (Ne.isUnit ha)
          have hlocQ : IsLocalRing (R ⧸ Ring.jacobson R) :=
            isLocalRing_of_ringEquiv (e.trans (e1.trans eMat1)) hlocD
          exact ⟨isLocalRing_of_quotient_jacobson_isLocalRing hlocQ, hJ⟩
        · by_cases hk2 : d 0 = 2
          · right; right
            have hM2 : IsGSNC (Matrix (Fin 2) (Fin 2) (D 0)) := by
              have hfin : Fin (d 0) ≃ Fin 2 := finCongr hk2
              let eCongr : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃+*
                  Matrix (Fin 2) (Fin 2) (D 0) :=
                { toFun := fun M i j ↦ M (hfin.symm i) (hfin.symm j)
                  invFun := fun M i j ↦ M (hfin i) (hfin j)
                  left_inv := fun M ↦ by ext i j; simp
                  right_inv := fun M ↦ by ext i j; simp
                  map_mul' := fun A B ↦ by
                    ext i j
                    exact (Equiv.sum_comp hfin.symm fun k ↦
                      A (hfin.symm i) k * B k (hfin.symm j)).symm
                  map_add' := fun _ _ ↦ rfl }
              exact isGSNC_of_ringEquiv' eCongr hM0
            have hD_snc : Ring.IsStronglyNilCleanRing (D 0) := IsGSNC.of_matrix2 hM2
            let eD2 : D 0 ≃+* ZMod 2 := ringEquivZModTwoOfStronglyNilCleanDivisionRing hD_snc
            let eMat2 : Matrix (Fin (d 0)) (Fin (d 0)) (D 0) ≃+*
                Matrix (Fin 2) (Fin 2) (ZMod 2) :=
              let hfin : Fin (d 0) ≃ Fin 2 := finCongr hk2
              { toFun := fun M i j ↦ eD2 (M (hfin.symm i) (hfin.symm j))
                invFun := fun M i j ↦ eD2.symm (M (hfin i) (hfin j))
                left_inv := fun M ↦ by ext i j; simp
                right_inv := fun M ↦ by ext i j; simp
                map_mul' := fun A B ↦ by
                  ext i j
                  change eD2 (∑ x : Fin (d 0), A (hfin.symm i) x * B x (hfin.symm j)) =
                    ∑ k : Fin 2, eD2 (A (hfin.symm i) (hfin.symm k)) *
                      eD2 (B (hfin.symm k) (hfin.symm j))
                  rw [map_sum]
                  simp only [map_mul]
                  exact (Equiv.sum_comp hfin.symm fun k ↦
                    eD2 (A (hfin.symm i) k) * eD2 (B k (hfin.symm j))).symm
                map_add' := fun _ _ ↦ by
                  ext i j
                  exact map_add eD2 _ _ }
            exact ⟨⟨e.trans (e1.trans eMat2)⟩, hJ⟩
          · exfalso
            have hk3 : 3 ≤ d 0 := by omega
            exact not_isGSNC_matrix hk3 hM0
      · right; left
        have hnt_fin : Nontrivial (Fin n) :=
          ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
        have hnt_mat : ∀ i : Fin n, Nontrivial (Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
          intro i
          have hdi : 0 < d i := Nat.pos_of_ne_zero (hd i).out
          refine ⟨⟨1, 0, fun h10 ↦ ?_⟩⟩
          have h00 := congrFun (congrFun h10 ⟨0, hdi⟩) ⟨0, hdi⟩
          simp at h00
        have hEach_snc :
            ∀ i : Fin n, Ring.IsStronglyNilCleanRing (Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
          isGSNC_pi_iff.mp hPi_gsnc
        have hPi_snc :
            Ring.IsStronglyNilCleanRing (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
          refine ⟨fun f ↦ ?_⟩
          choose e_i q_i he_i hq_i hcomm_i heq_i using fun i ↦
            (hEach_snc i).isStronglyNilCleanElement (f i)
          choose k hk using hq_i
          refine ⟨e_i, q_i, funext fun i ↦ (he_i i).eq, ⟨Finset.univ.sup k, funext fun i ↦ ?_⟩,
            funext fun i ↦ (hcomm_i i).eq, funext heq_i⟩
          exact pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hk i)
        have hQJ_snc : Ring.IsStronglyNilCleanRing (R ⧸ J.asIdeal) :=
          isStronglyNilCleanRing_of_ringEquiv' (eQ.trans e).symm hPi_snc
        exact (isStronglyNilCleanRing_iff_quotient_of_nil_ideal J hJ').mpr hQJ_snc
  · rintro (⟨hloc, hJ⟩ | hSNC | ⟨⟨e⟩, hJ⟩)
    · exact isGSNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · exact @isGSNC_of_isStronglyNilCleanRing R _ hSNC
    · have hQ_gsnc : IsGSNC (R ⧸ Ring.jacobson R) :=
        isGSNC_of_ringEquiv' e.symm isGSNC_matrix2_zmod_two
      exact isGSNC_iff_quotient_jacobson.mpr ⟨hJ, hQ_gsnc⟩

/-- **Corollary 4.16**: A semisimple ring $R$ is GSNC if and only if either
$R$ is a division ring, or $R$ is strongly nil-clean, or $R \cong \mathrm{M}_2(\mathbb{Z}_2)$. -/
theorem isGSNC_iff_of_isSemisimpleRing (hR : IsSemisimpleRing R) :
    IsGSNC R ↔
      (∃ (D : Type u) (_ : DivisionRing D), Nonempty (R ≃+* D)) ∨
      Ring.IsStronglyNilCleanRing R ∨
      Nonempty (R ≃+* Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  have : IsSemisimpleRing R := hR
  have hJbot : Ring.jacobson R = ⊥ := IsSemisimpleRing.jacobson_eq_bot R
  let eQ : (R ⧸ Ring.jacobson R) ≃+* R := quotientRingEquivBot hJbot
  have hSL : IsSemilocalRing R := ⟨eQ.symm.isSemisimpleRing⟩
  have hJnil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    intro x hx
    rw [hJbot] at hx
    have hx0 : x = 0 := hx
    rw [hx0]
    exact IsNilpotent.zero
  rw [isGSNC_iff_of_isSemiLocalRing hSL]
  constructor
  · rintro (⟨hloc, _⟩ | hSNC | ⟨⟨eM⟩, _⟩)
    · left
      have : IsLocalRing R := hloc
      have hunit_of_ne : ∀ x : R, x ≠ 0 → IsUnit x := by
        intro x hx
        by_contra hnu
        apply hx
        have hxJ : x ∈ Ring.jacobson R := by
          rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
          intro r
          by_cases h1 : IsUnit (1 + r * x)
          · exact h1
          · have hra : IsUnit (r * x) := by
              have hsum : IsUnit ((1 + r * x) + -(r * x)) := by simp
              rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1' | h2
              · exact False.elim (h1 h1')
              · obtain ⟨v, hv⟩ := h2
                exact ⟨-v, by simp [hv]⟩
            exact False.elim (hnu (isUnit_of_mul_isUnit_right hra))
        rw [hJbot] at hxJ
        exact hxJ
      classical
      let instDiv : DivisionRing R :=
        { inv := fun x ↦ if h : x = 0 then 0 else (hunit_of_ne x h).unit.inv
          mul_inv_cancel := fun x hx ↦ by
            simp only [hx, ↓reduceDIte]
            exact (hunit_of_ne x hx).unit.val_inv
          inv_zero := by simp
          nnqsmul := _
          nnqsmul_def := fun _ _ ↦ rfl
          qsmul := _
          qsmul_def := fun _ _ ↦ rfl }
      exact ⟨R, instDiv, ⟨RingEquiv.refl R⟩⟩
    · exact Or.inr (Or.inl hSNC)
    · exact Or.inr (Or.inr ⟨eQ.symm.trans eM⟩)
  · rintro (⟨D, instD, ⟨eD⟩⟩ | hSNC | ⟨eM⟩)
    · left
      have hlocD : IsLocalRing D :=
        IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ by
          by_cases ha : a = 0
          · rw [ha, zero_add] at hab
            exact Or.inr hab
          · exact Or.inl (Ne.isUnit ha)
      exact ⟨isLocalRing_of_ringEquiv eD hlocD, hJnil⟩
    · exact Or.inr (Or.inl hSNC)
    · obtain ⟨eM'⟩ := eM
      exact Or.inr (Or.inr ⟨⟨eQ.trans eM'⟩, hJnil⟩)

/-- **Proposition 4.17**: An abelian ring $R$ is GSNC if and only if either
$R$ is a local ring with nil $J(R)$, or $R$ is strongly nil-clean. -/
theorem isGSNC_iff_of_isAbelianRing (hab : Ring.IsIdempotentCentral R) :
    IsGSNC R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      Ring.IsStronglyNilCleanRing R := by
  constructor
  · intro hR
    by_cases hnt : Nontrivial R
    · by_cases hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1
      · left
        have hnu_nil : ∀ a : R, ¬ IsUnit a → IsNilpotent a := by
          intro a ha
          obtain ⟨e, q, he, hq, _, rfl⟩ := hR a ha
          rcases hidem e he with rfl | rfl
          · simpa using hq
          · exfalso
            exact ha (isUnit_one_add_of_isNilpotent hq)
        have hloc : IsLocalRing R := by
          refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
          by_cases ha : IsUnit a
          · exact Or.inl ha
          · right
            obtain ⟨u, hu⟩ := hab
            have h1 : (↑u⁻¹ : R) * a + (↑u⁻¹ : R) * b = 1 := by
              rw [← mul_add, ← hu, Units.inv_mul]
            have hnu_ua : ¬ IsUnit ((↑u⁻¹ : R) * a) := by
              intro h
              apply ha
              have ha_eq : a = ↑u * ((↑u⁻¹ : R) * a) := by
                rw [← mul_assoc, Units.mul_inv, one_mul]
              rw [ha_eq]
              exact u.isUnit.mul h
            have hnil_ua : IsNilpotent ((↑u⁻¹ : R) * a) := hnu_nil _ hnu_ua
            have hub : IsUnit ((↑u⁻¹ : R) * b) := by
              have heq : (↑u⁻¹ : R) * b = 1 - (↑u⁻¹ : R) * a := eq_sub_of_add_eq' h1
              rw [heq]
              exact isUnit_one_sub_of_isNilpotent hnil_ua
            have hb_eq : b = ↑u * ((↑u⁻¹ : R) * b) := by
              rw [← mul_assoc, Units.mul_inv, one_mul]
            rw [hb_eq]
            exact u.isUnit.mul hub
        exact ⟨hloc, hR.jacobson_nil⟩
      · right
        push Not at hidem
        obtain ⟨e, he, he0, he1⟩ := hidem
        have h1e0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
        have h1e1 : 1 - e ≠ 1 := fun h ↦ he0 (sub_eq_self.mp h)
        have hc1_snc : Ring.IsStronglyNilCleanRing he.Corner := by
          refine ⟨fun x ↦ ?_⟩
          have hx_nu : ¬ IsUnit x.val := by
            rintro ⟨u, hu⟩
            have hzero : x.val * (1 - e) = 0 := by
              rcases x with ⟨_, r, rfl⟩
              calc (e * r * e) * (1 - e) = e * r * (e * (1 - e)) := by simp only [mul_assoc]
                _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
            have h1e_zero : 1 - e = 0 := by
              calc 1 - e = (↑u⁻¹ : R) * (↑u : R) * (1 - e) := by rw [Units.inv_mul, one_mul]
                _ = (↑u⁻¹ : R) * (x.val * (1 - e)) := by rw [← hu, mul_assoc]
                _ = 0 := by rw [hzero, mul_zero]
            exact h1e0 h1e_zero
          obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hR x.val hx_nu
          rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
          refine ⟨k + 1, ?_⟩
          apply Subtype.ext
          have hpow : ∀ (z : he.Corner) (m : ℕ), (z ^ (m + 1)).val = z.val ^ (m + 1) := by
            intro z m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ z.val (m + 1)]
              exact congrArg (· * z.val) ih
          rw [hpow]
          have hsub : (x - x ^ 2).val = x.val - x.val ^ 2 := by
            change x.val - (x ^ 2).val = x.val - x.val ^ 2
            rw [sq, sq]
            rfl
          rw [hsub, pow_succ, hk, zero_mul]
          rfl
        have hc2_snc : Ring.IsStronglyNilCleanRing he.one_sub.Corner := by
          refine ⟨fun y ↦ ?_⟩
          have hy_nu : ¬ IsUnit y.val := by
            rintro ⟨u, hu⟩
            have hzero : y.val * e = 0 := by
              rcases y with ⟨_, r, rfl⟩
              calc ((1 - e) * r * (1 - e)) * e = (1 - e) * r * ((1 - e) * e) := by
                    simp only [mul_assoc]
                _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
            have he_zero : e = 0 := by
              calc e = (↑u⁻¹ : R) * (↑u : R) * e := by rw [Units.inv_mul, one_mul]
                _ = (↑u⁻¹ : R) * (y.val * e) := by rw [← hu, mul_assoc]
                _ = 0 := by rw [hzero, mul_zero]
            exact he0 he_zero
          obtain ⟨k, hk⟩ := isGSNC_iff_sub_sq_isNilpotent.mp hR y.val hy_nu
          rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
          refine ⟨k + 1, ?_⟩
          apply Subtype.ext
          have hpow : ∀ (z : he.one_sub.Corner) (m : ℕ), (z ^ (m + 1)).val = z.val ^ (m + 1) := by
            intro z m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ z.val (m + 1)]
              exact congrArg (· * z.val) ih
          rw [hpow]
          have hsub : (y - y ^ 2).val = y.val - y.val ^ 2 := by
            change y.val - (y ^ 2).val = y.val - y.val ^ 2
            rw [sq, sq]
            rfl
          rw [hsub, pow_succ, hk, zero_mul]
          rfl
        refine ⟨fun a ↦ ?_⟩
        rw [isStronglyNilCleanElem_iff_sub_sq_isNilpotent]
        have hcomm : e * a = a * e :=
          (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab _ he a).eq
        let a1 : he.Corner := ⟨e * a * e, ⟨a, rfl⟩⟩
        let a2 : he.one_sub.Corner := ⟨(1 - e) * a * (1 - e), ⟨a, rfl⟩⟩
        obtain ⟨k1, hk1⟩ :=
          isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp (hc1_snc.isStronglyNilCleanElement a1)
        obtain ⟨k2, hk2⟩ :=
          isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp (hc2_snc.isStronglyNilCleanElement a2)
        have hcoe1 : ∀ (z : he.Corner) (m : ℕ), (z ^ (m + 1)).val = z.val ^ (m + 1) := by
          intro z m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ z.val (m + 1)]
            exact congrArg (· * z.val) ih
        have hcoe2 : ∀ (z : he.one_sub.Corner) (m : ℕ), (z ^ (m + 1)).val = z.val ^ (m + 1) := by
          intro z m
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ z.val (m + 1)]
            exact congrArg (· * z.val) ih
        have hnil1 : IsNilpotent (a1 - a1 ^ 2).val := by
          refine ⟨k1 + 1, ?_⟩
          rw [← hcoe1, pow_succ, hk1, zero_mul]
          rfl
        have hnil2 : IsNilpotent (a2 - a2 ^ 2).val := by
          refine ⟨k2 + 1, ?_⟩
          rw [← hcoe2, pow_succ, hk2, zero_mul]
          rfl
        have hdecomp : a - a ^ 2 = (a1 - a1 ^ 2).val + (a2 - a2 ^ 2).val := by
          have hv1 : (a1 - a1 ^ 2).val = e * a * e - (e * a * e) * (e * a * e) := by
            change a1.val - (a1 ^ 2).val = _
            rw [sq]
            rfl
          have hv2 : (a2 - a2 ^ 2).val =
              (1 - e) * a * (1 - e) - ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e)) := by
            change a2.val - (a2 ^ 2).val = _
            rw [sq]
            rfl
          rw [hv1, hv2, sq]
          have horth1 : (e * a * e) * ((1 - e) * a * (1 - e)) = 0 := by
            calc (e * a * e) * ((1 - e) * a * (1 - e))
                = e * a * (e * (1 - e)) * a * (1 - e) := by simp only [mul_assoc]
              _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
          have horth2 : ((1 - e) * a * (1 - e)) * (e * a * e) = 0 := by
            calc ((1 - e) * a * (1 - e)) * (e * a * e)
                = (1 - e) * a * ((1 - e) * e) * a * e := by simp only [mul_assoc]
              _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
          have ha_eq : a = e * a * e + (1 - e) * a * (1 - e) := by
            symm
            calc e * a * e + (1 - e) * a * (1 - e)
                = (e * a) * e + a - a * e - e * a + (e * a) * e := by noncomm_ring
              _ = (a * e) * e + a - a * e - a * e + (a * e) * e := by rw [hcomm]
              _ = a * (e * e) + a - a * e - a * e + a * (e * e) := by simp only [mul_assoc]
              _ = a := by rw [he.eq]; noncomm_ring
          have ha_sq : a * a =
              (e * a * e) * (e * a * e) + ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e)) := by
            calc a * a = (e * a * e + (1 - e) * a * (1 - e)) *
                  (e * a * e + (1 - e) * a * (1 - e)) := by rw [← ha_eq]
              _ = (e * a * e) * (e * a * e) + (e * a * e) * ((1 - e) * a * (1 - e)) +
                    ((1 - e) * a * (1 - e)) * (e * a * e) +
                    ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e)) := by noncomm_ring
              _ = (e * a * e) * (e * a * e) +
                    ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e)) := by
                  rw [horth1, horth2]; noncomm_ring
          calc a - a * a
              = (e * a * e + (1 - e) * a * (1 - e)) -
                  ((e * a * e) * (e * a * e) +
                    ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e))) := by
                rw [← ha_eq, ha_sq]
            _ = (e * a * e - (e * a * e) * (e * a * e)) +
                  ((1 - e) * a * (1 - e) -
                    ((1 - e) * a * (1 - e)) * ((1 - e) * a * (1 - e))) := by noncomm_ring
        have hcomm_diff : Commute (a1 - a1 ^ 2).val (a2 - a2 ^ 2).val := by
          have hp1 : (a1 - a1 ^ 2).val * (a2 - a2 ^ 2).val = 0 := by
            have hv1 : (a1 - a1 ^ 2).val = e * (a1 - a1 ^ 2).val := by
              rcases (a1 - a1 ^ 2) with ⟨_, r, rfl⟩
              calc e * r * e = (e * e) * r * e := by rw [he.eq]
                _ = e * (e * r * e) := by simp only [mul_assoc]
            have hv2 : (a2 - a2 ^ 2).val = (1 - e) * (a2 - a2 ^ 2).val := by
              rcases (a2 - a2 ^ 2) with ⟨_, r, rfl⟩
              calc (1 - e) * r * (1 - e) = ((1 - e) * (1 - e)) * r * (1 - e) := by
                    rw [he.one_sub.eq]
                _ = (1 - e) * ((1 - e) * r * (1 - e)) := by simp only [mul_assoc]
            have hv1r : (a1 - a1 ^ 2).val = (a1 - a1 ^ 2).val * e := by
              rcases (a1 - a1 ^ 2) with ⟨_, r, rfl⟩
              calc e * r * e = e * r * (e * e) := by rw [he.eq]
                _ = (e * r * e) * e := by simp only [mul_assoc]
            calc (a1 - a1 ^ 2).val * (a2 - a2 ^ 2).val
                = ((a1 - a1 ^ 2).val * e) * ((1 - e) * (a2 - a2 ^ 2).val) := by
                  rw [← hv1r, ← hv2]
              _ = (a1 - a1 ^ 2).val * (e * (1 - e)) * (a2 - a2 ^ 2).val := by simp only [mul_assoc]
              _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
          have hp2 : (a2 - a2 ^ 2).val * (a1 - a1 ^ 2).val = 0 := by
            have hv1 : (a1 - a1 ^ 2).val = e * (a1 - a1 ^ 2).val := by
              rcases (a1 - a1 ^ 2) with ⟨_, r, rfl⟩
              calc e * r * e = (e * e) * r * e := by rw [he.eq]
                _ = e * (e * r * e) := by simp only [mul_assoc]
            have hv2r : (a2 - a2 ^ 2).val = (a2 - a2 ^ 2).val * (1 - e) := by
              rcases (a2 - a2 ^ 2) with ⟨_, r, rfl⟩
              calc (1 - e) * r * (1 - e) = (1 - e) * r * ((1 - e) * (1 - e)) := by
                    rw [he.one_sub.eq]
                _ = ((1 - e) * r * (1 - e)) * (1 - e) := by simp only [mul_assoc]
            calc (a2 - a2 ^ 2).val * (a1 - a1 ^ 2).val
                = ((a2 - a2 ^ 2).val * (1 - e)) * (e * (a1 - a1 ^ 2).val) := by
                  rw [← hv2r, ← hv1]
              _ = (a2 - a2 ^ 2).val * ((1 - e) * e) * (a1 - a1 ^ 2).val := by simp only [mul_assoc]
              _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
          exact hp1.trans hp2.symm
        rw [hdecomp]
        exact hcomm_diff.isNilpotent_add hnil1 hnil2
    · right
      rw [not_nontrivial_iff_subsingleton] at hnt
      refine ⟨fun a ↦ ?_⟩
      exact ⟨0, 0, IsIdempotentElem.zero, IsNilpotent.zero, Commute.zero_left 0,
        Subsingleton.elim a (0 + 0)⟩
  · rintro (⟨hloc, hJ⟩ | hSNC)
    · exact isGSNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · exact @isGSNC_of_isStronglyNilCleanRing R _ hSNC

/-! ### UU rings, strongly nil-clean rings, and GUNC (`pro3.17`–`pro3.21`) -/

/-- **Proposition 4.18**: A ring $R$ is strongly nil-clean if and only if $R$
is both UU and strongly clean. -/
theorem isStronglyNilCleanRing_iff_isUU_and_isStronglyCleanRing :
    Ring.IsStronglyNilCleanRing R ↔ Ring.IsUURing R ∧ Ring.IsStronglyCleanRing R := by
  constructor
  · intro hR
    refine ⟨⟨fun {u} hu ↦ ?_⟩,
      ⟨fun x ↦ (hR.isStronglyNilCleanElement x).exists_isIdempotentElem_isUnit_commute_add⟩⟩
    obtain ⟨e, q, he, hq, hcomm, heq⟩ := hR.isStronglyNilCleanElement u
    have hcomm_qu : Commute q u := by
      rw [heq]
      exact hcomm.symm.add_right (Commute.refl q)
    have he_unit : IsUnit e := by
      have he_eq : e = u + (-q) := by rw [heq]; abel
      rw [he_eq]
      exact isUnit_add_of_isUnit_of_isNilpotent_of_commute hu hq.neg hcomm_qu.neg_left
    have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    have hqu : u - 1 = q := by rw [heq, he1]; noncomm_ring
    rw [hqu]
    exact hq
  · rintro ⟨hUU, hSC⟩
    refine ⟨fun a ↦ ?_⟩
    obtain ⟨e, u, he, hu, hcomm, heq⟩ := hSC.isStronglyCleanElem (a + 1)
    refine ⟨e, u - 1, he, hUU.isNilpotent_sub_one_of_isUnit hu,
      hcomm.sub_right (Commute.one_right e), ?_⟩
    calc a = (a + 1) - 1 := by noncomm_ring
      _ = (e + u) - 1 := by rw [heq]
      _ = e + (u - 1) := by noncomm_ring

/-- **Lemma 4.19 (`\label{lem3.18}`, first part)**: A unit $u \in R$ is strongly nil-clean if
and only if $u \in 1 + \mathrm{Nil}(R)$ (i.e., $u - 1$ is nilpotent). -/
theorem isStronglyNilCleanElem_iff_mem_one_add_nilpotent_of_isUnit {u : R} (hu : IsUnit u) :
    Ring.IsStronglyNilCleanElement u ↔ IsNilpotent (u - 1) := by
  constructor
  · rintro ⟨e, q, he, hq, hcomm, heq⟩
    have hcomm_qu : Commute q u := by
      rw [heq]
      exact hcomm.symm.add_right (Commute.refl q)
    have he_unit : IsUnit e := by
      have he_eq : e = u + (-q) := by rw [heq]; abel
      rw [he_eq]
      exact isUnit_add_of_isUnit_of_isNilpotent_of_commute hu hq.neg hcomm_qu.neg_left
    have he1 : e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit he_unit).mp he
    have hqu : u - 1 = q := by rw [heq, he1]; noncomm_ring
    rw [hqu]
    exact hq
  · intro hnil
    exact ⟨1, u - 1, IsIdempotentElem.one, hnil, Commute.one_left (u - 1),
      (add_sub_cancel 1 u).symm⟩

/-- **Lemma 4.19 (`\label{lem3.18}`, second part)**: A ring $R$ is UU if and only if every
unit of $R$ is strongly nil-clean. -/
theorem isUU_iff_forall_isUnit_isStronglyNilCleanElem :
    Ring.IsUURing R ↔ ∀ u : R, IsUnit u → Ring.IsStronglyNilCleanElement u := by
  constructor
  · intro hUU u hu
    exact (isStronglyNilCleanElem_iff_mem_one_add_nilpotent_of_isUnit hu).mpr
      (hUU.isNilpotent_sub_one_of_isUnit hu)
  · intro h
    exact ⟨fun {u} hu ↦ (isStronglyNilCleanElem_iff_mem_one_add_nilpotent_of_isUnit hu).mp (h u hu)⟩

/-- **Corollary 4.20**: A ring $R$ is strongly nil-clean if and only if $R$
is both UU and GSNC. -/
theorem isStronglyNilCleanRing_iff_isUU_and_isGSNC :
    Ring.IsStronglyNilCleanRing R ↔ Ring.IsUURing R ∧ IsGSNC R := by
  constructor
  · intro hR
    exact ⟨(isStronglyNilCleanRing_iff_isUU_and_isStronglyCleanRing.mp hR).1,
      @isGSNC_of_isStronglyNilCleanRing R _ hR⟩
  · rintro ⟨hUU, hGSNC⟩
    refine ⟨fun a ↦ ?_⟩
    by_cases hu : IsUnit a
    · exact isUU_iff_forall_isUnit_isStronglyNilCleanElem.mp hUU a hu
    · exact hGSNC a hu

/-- **Corollary 4.21**: For a UU ring $R$, being strongly clean, strongly
nil-clean, GSNC, and strongly $\pi$-regular are equivalent. -/
theorem tfae_of_isUU (hUU : Ring.IsUURing R) :
    List.TFAE [Ring.IsStronglyCleanRing R, Ring.IsStronglyNilCleanRing R,
      IsGSNC R, IsStronglyPiRegular R] := by
  tfae_have 1 → 2 := fun hSC ↦
    isStronglyNilCleanRing_iff_isUU_and_isStronglyCleanRing.mpr ⟨hUU, hSC⟩
  tfae_have 2 → 3 := fun hSNC ↦ @isGSNC_of_isStronglyNilCleanRing R _ hSNC
  tfae_have 3 → 4 := fun hGSNC ↦ hGSNC.isStronglyPiRegular
  tfae_have 4 → 1 := fun hSPR ↦ @isStronglyCleanRing_of_isStronglyPiRegular R _ hSPR
  tfae_finish

/-- **Proposition 4.22**: A ring $R$ is GUNC if and only if $R$ is both
abelian and GSNC. -/
theorem isGUNC_iff_isAbelianRing_and_isGSNC :
    IsGUNC R ↔ Ring.IsIdempotentCentral R ∧ IsGSNC R := by
  constructor
  · intro hR
    refine ⟨hR.isIdempotentCentral, ?_⟩
    rcases isGUNC_iff_local_or_uniquelyNilClean.mp hR with ⟨hloc, hJ⟩ | hUNC
    · exact isGSNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · intro a _
      obtain ⟨e, ⟨he, hnil⟩, _⟩ := hUNC.isUniquelyNilCleanElement a
      have hcomm : Commute e (a - e) :=
        (@Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hR.isIdempotentCentral _ he a)
          |>.sub_right (Commute.refl e)
      exact ⟨e, a - e, he, hnil, hcomm, (add_sub_cancel e a).symm⟩
  · rintro ⟨hab, hGSNC⟩
    rcases (isGSNC_iff_of_isAbelianRing hab).mp hGSNC with ⟨hloc, hJ⟩ | hSNC
    · exact isGUNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · have hUNC : Ring.IsUniquelyNilCleanRing R := by
        refine ⟨fun a ↦ ?_⟩
        obtain ⟨e, q, he, hq, _, rfl⟩ := hSNC.isStronglyNilCleanElement a
        refine ⟨e, ⟨he, by simpa using hq⟩, ?_⟩
        rintro f ⟨hf, hfnil⟩
        have hcomm_ef : Commute e f :=
          @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab _ he f
        have hcomm_fq : Commute ((e + q) - f) q := by
          have heq : Commute e q :=
            @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab _ he q
          have hfq : Commute f q :=
            @Ring.IsIdempotentCentral.commute_of_isIdempotentElem R _ hab _ hf q
          exact (heq.add_left (Commute.refl q)).sub_left hfq
        have hef_nil : IsNilpotent (e - f) := by
          have hsub : e - f = ((e + q) - f) - q := by noncomm_ring
          rw [hsub]
          exact hcomm_fq.isNilpotent_sub hfnil hq
        exact (IsIdempotentElem.eq_of_sub_isNilpotent_of_commute he hf hcomm_ef hef_nil).symm
      exact @isGUNC_of_isUniquelyNilCleanRing R _ hUNC

/-! ### NR rings and separating counterexamples (`lem3.22`–`exa3.23`) -/

private theorem isAbelianRing_of_isNRRing_of_jacobson_eq_bot {S : Type u} [Ring S]
    (hNR : IsNRRing S) (hJ : Ring.jacobson S = ⊥) : Ring.IsIdempotentCentral S :=
  isIdempotentCentral_of_forall_mem_subring_center fun e he ↦ by
  rw [Subring.mem_center_iff]
  intro y
  have hright : e * y * (1 - e) = 0 := by
    let a := e * y * (1 - e)
    have haJ : a ∈ Ring.jacobson S := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro r
      let t1 := (e * r * e) * (e * y * (1 - e))
      let u1 := (1 - e) * r * e
      let u2 := e * y * (1 - e)
      have ht1_nil : IsNilpotent t1 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc t1 * t1 = e * r * e * e * y * ((1 - e) * e) * r * e * e * y * (1 - e) := by
              dsimp only [t1]; simp only [mul_assoc]
          _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
      have hu1_nil : IsNilpotent u1 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc u1 * u1 = (1 - e) * r * (e * (1 - e)) * r * e := by
              dsimp only [u1]; simp only [mul_assoc]
          _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
      have hu2_nil : IsNilpotent u2 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc u2 * u2 = e * y * ((1 - e) * e) * y * (1 - e) := by
              dsimp only [u2]; simp only [mul_assoc]
          _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
      have hra_eq : r * a = t1 + u1 * u2 := by
        dsimp only [a, t1, u1, u2]
        calc r * (e * y * (1 - e))
            = (r * (e * e)) * y * (1 - e) := by rw [he.eq]; simp only [mul_assoc]
          _ = (e * r * e) * (e * y * (1 - e)) + ((1 - e) * r * e) * (e * y * (1 - e)) := by
              noncomm_ring
      have hra_nil : IsNilpotent (r * a) := by
        rw [hra_eq]
        exact (isNRRing_iff.mp hNR t1 (u1 * u2) ht1_nil
          (isNRRing_iff.mp hNR u1 u2 hu1_nil hu2_nil).2).1
      exact isUnit_one_add_of_isNilpotent hra_nil
    rw [hJ] at haJ
    exact haJ
  have hleft : (1 - e) * y * e = 0 := by
    let b := (1 - e) * y * e
    have hbJ : b ∈ Ring.jacobson S := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro r
      let t1 := ((1 - e) * r * (1 - e)) * ((1 - e) * y * e)
      let u1 := e * r * (1 - e)
      let u2 := (1 - e) * y * e
      have ht1_nil : IsNilpotent t1 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc t1 * t1 = (1 - e) * r * (1 - e) * (1 - e) * y * (e * (1 - e)) *
              r * (1 - e) * (1 - e) * y * e := by dsimp only [t1]; simp only [mul_assoc]
          _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
      have hu1_nil : IsNilpotent u1 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc u1 * u1 = e * r * ((1 - e) * e) * r * (1 - e) := by
              dsimp only [u1]; simp only [mul_assoc]
          _ = 0 := by rw [he.one_sub_mul_self]; noncomm_ring
      have hu2_nil : IsNilpotent u2 := by
        refine ⟨2, ?_⟩
        rw [sq]
        calc u2 * u2 = (1 - e) * y * (e * (1 - e)) * y * e := by
              dsimp only [u2]; simp only [mul_assoc]
          _ = 0 := by rw [he.mul_one_sub_self]; noncomm_ring
      have hrb_eq : r * b = t1 + u1 * u2 := by
        dsimp only [b, t1, u1, u2]
        calc r * ((1 - e) * y * e)
            = (r * ((1 - e) * (1 - e))) * y * e := by rw [he.one_sub.eq]; simp only [mul_assoc]
          _ = ((1 - e) * r * (1 - e)) * ((1 - e) * y * e) +
                (e * r * (1 - e)) * ((1 - e) * y * e) := by noncomm_ring
      have hrb_nil : IsNilpotent (r * b) := by
        rw [hrb_eq]
        exact (isNRRing_iff.mp hNR t1 (u1 * u2) ht1_nil
          (isNRRing_iff.mp hNR u1 u2 hu1_nil hu2_nil).2).1
      exact isUnit_one_add_of_isNilpotent hrb_nil
    rw [hJ] at hbJ
    exact hbJ
  calc y * e = e * y * e + (1 - e) * y * e := by noncomm_ring
    _ = e * y * e := by rw [hleft, add_zero]
    _ = e * y - e * y * (1 - e) := by noncomm_ring
    _ = e * y := by rw [hright, sub_zero]

/-- **Lemma 4.23**: An NR ring $R$ is either local with nil $J(R)$ or
strongly nil-clean if and only if $R$ is GSNC (with `isNRRing_zmod_four` witnessing non-vacuity
of `IsNRRing`). -/
theorem isGSNC_iff_of_isNRRing (hNR : IsNRRing R) :
    ((IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      Ring.IsStronglyNilCleanRing R) ↔
      IsGSNC R := by
  constructor
  · rintro (⟨hloc, hJ⟩ | hSNC)
    · exact isGSNC_of_isLocalRing_of_jacobson_nil hloc hJ
    · exact @isGSNC_of_isStronglyNilCleanRing R _ hSNC
  · intro hGSNC
    obtain ⟨hJ, hQ_gsnc⟩ := isGSNC_iff_quotient_jacobson.mp hGSNC
    let J := jacobsonTwoSided' R
    have hJas : J.asIdeal = Ring.jacobson R := by
      ext x
      simp [J, jacobsonTwoSided', TwoSidedIdeal.mem_asIdeal]
    have hJ' : ∀ x ∈ J, IsNilpotent x :=
      fun x hx ↦ hJ x (hJas ▸ TwoSidedIdeal.mem_asIdeal.mp hx)
    have hnil_mk_iff : ∀ z : R,
        IsNilpotent (Ideal.Quotient.mk J.asIdeal z) ↔
          IsNilpotent (Ideal.Quotient.mk (Ring.jacobson R) z) := by
      intro z
      refine ⟨?_, ?_⟩ <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, ← hJas, ← Ideal.Quotient.eq_zero_iff_mem,
          map_pow]
        exact hk
      · rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, hJas, ← Ideal.Quotient.eq_zero_iff_mem,
          map_pow]
        exact hk
    have hQ_nr : IsNRRing (R ⧸ Ring.jacobson R) := by
      rw [isNRRing_iff]
      intro xbar ybar hxbar hybar
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ybar
      have ha : IsNilpotent a :=
        (isNilpotent_iff_isNilpotent_mk_of_nil_ideal J hJ' a).mpr ((hnil_mk_iff a).mpr hxbar)
      have hb : IsNilpotent b :=
        (isNilpotent_iff_isNilpotent_mk_of_nil_ideal J hJ' b).mpr ((hnil_mk_iff b).mpr hybar)
      obtain ⟨hab_add, hab_mul⟩ := isNRRing_iff.mp hNR a b ha hb
      refine ⟨?_, ?_⟩
      · rw [← map_add]
        exact (hnil_mk_iff (a + b)).mp
          ((isNilpotent_iff_isNilpotent_mk_of_nil_ideal J hJ' (a + b)).mp hab_add)
      · rw [← map_mul]
        exact (hnil_mk_iff (a * b)).mp
          ((isNilpotent_iff_isNilpotent_mk_of_nil_ideal J hJ' (a * b)).mp hab_mul)
    have hQ_ab : Ring.IsIdempotentCentral (R ⧸ Ring.jacobson R) :=
      isAbelianRing_of_isNRRing_of_jacobson_eq_bot hQ_nr (Ring.jacobson_quotient_jacobson (R := R))
    have hQ_gunc : IsGUNC (R ⧸ Ring.jacobson R) :=
      isGUNC_iff_isAbelianRing_and_isGSNC.mpr ⟨hQ_ab, hQ_gsnc⟩
    rcases isGUNC_iff_local_or_uniquelyNilClean.mp hQ_gunc with ⟨hQ_loc, _⟩ | hQ_unc
    · exact Or.inl ⟨isLocalRing_of_quotient_jacobson_isLocalRing hQ_loc, hJ⟩
    · right
      have hQ_snc : Ring.IsStronglyNilCleanRing (R ⧸ J.asIdeal) := by
        refine ⟨fun xbar ↦ ?_⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
        let ya : R ⧸ Ring.jacobson R := Ideal.Quotient.mk (Ring.jacobson R) a
        obtain ⟨ebar, ⟨hebar, hnilbar⟩, _⟩ := hQ_unc.isUniquelyNilCleanElement ya
        obtain ⟨e0, he0⟩ := Ideal.Quotient.mk_surjective ebar
        have he_idem : IsIdempotentElem (Ideal.Quotient.mk J.asIdeal e0) := by
          rw [IsIdempotentElem, ← map_mul]
          have hrel : e0 * e0 - e0 ∈ J.asIdeal := by
            rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, he0, hebar.eq, sub_self]
          exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
        have hq_nil : IsNilpotent (Ideal.Quotient.mk J.asIdeal (a - e0)) := by
          obtain ⟨k, hk⟩ := hnilbar
          refine ⟨k, ?_⟩
          rw [← map_pow]
          have hrel : (a - e0) ^ k ∈ J.asIdeal := by
            rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_pow, map_sub, he0]
            exact hk
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr hrel
        have hcomm_eq : Commute (Ideal.Quotient.mk J.asIdeal e0)
            (Ideal.Quotient.mk J.asIdeal (a - e0)) := by
          rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
          have hrel : e0 * (a - e0) - (a - e0) * e0 ∈ J.asIdeal := by
            rw [hJas, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul, map_sub, he0]
            have hce : Commute ebar ya :=
              @Ring.IsIdempotentCentral.commute_of_isIdempotentElem _ _ hQ_ab _ hebar ya
            have hcsub : Commute ebar (ya - ebar) := hce.sub_right (Commute.refl ebar)
            rw [hcsub.eq, sub_self]
          exact sub_eq_zero.mp ((Ideal.Quotient.eq_zero_iff_mem).mpr hrel)
        refine ⟨Ideal.Quotient.mk J.asIdeal e0, Ideal.Quotient.mk J.asIdeal (a - e0),
          he_idem, hq_nil, hcomm_eq, ?_⟩
        rw [← map_add]
        congr 1
        exact (add_sub_cancel e0 a).symm
      exact (isStronglyNilCleanRing_iff_quotient_of_nil_ideal J hJ').mpr hQ_snc

/-- **Example 4.24(i)**: Every strongly nil-clean ring is GSNC, whereas
$\mathbb{Z}_3$ is GSNC without being strongly nil-clean. -/
theorem exa3_23_part1 :
    (∀ (S : Type u) [Ring S], Ring.IsStronglyNilCleanRing S → IsGSNC S) ∧
      (IsGSNC (ZMod 3) ∧ ¬ Ring.IsStronglyNilCleanRing (ZMod 3)) := by
  refine ⟨fun _ _ h ↦ @isGSNC_of_isStronglyNilCleanRing _ _ h, not_isGSNC_prod_zmod_three.1,
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ :=
    isStronglyNilCleanElem_iff_sub_sq_isNilpotent.mp (h.isStronglyNilCleanElement (2 : ZMod 3))
  have hsub : (2 : ZMod 3) - 2 ^ 2 = 1 := by decide
  rw [hsub, one_pow] at hk
  exact one_ne_zero hk

/-- **Example 4.24(ii)**: Every GSNC ring is strongly clean, whereas
$\mathbb{Z}_2[[x]]$ is strongly clean without being GSNC. -/
theorem exa3_23_part2 :
    (∀ (S : Type u) [Ring S], IsGSNC S → Ring.IsStronglyCleanRing S) ∧
      (Ring.IsStronglyCleanRing (PowerSeries (ZMod 2)) ∧ ¬ IsGSNC (PowerSeries (ZMod 2))) := by
  refine ⟨fun _ _ h ↦ h.isStronglyCleanRing, ⟨fun f ↦ ?_⟩, ?_⟩
  · by_cases hc : f.constantCoeff = 0
    · have hu1 : IsUnit (f - 1) := by
        rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_one, hc]
        decide
      exact ⟨1, f - 1, IsIdempotentElem.one, hu1, Commute.one_left (f - 1),
        (add_sub_cancel 1 f).symm⟩
    · have hc1 : f.constantCoeff = 1 := by
        generalize f.constantCoeff = c at hc ⊢
        fin_cases c
        · exact False.elim (hc rfl)
        · rfl
      have hu : IsUnit f := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hc1]; exact isUnit_one)
      exact ⟨0, f, IsIdempotentElem.zero, hu, Commute.zero_left f, (zero_add f).symm⟩
  · intro hGSNC
    have hXJ : (PowerSeries.X : PowerSeries (ZMod 2)) ∈ Ring.jacobson (PowerSeries (ZMod 2)) := by
      rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
      intro f
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp only [map_add, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, add_zero]
      exact isUnit_one
    obtain ⟨k, hk⟩ := hGSNC.jacobson_nil _ hXJ
    have hcoeff : ((PowerSeries.X : PowerSeries (ZMod 2)) ^ k).coeff k = 1 := by
      simp [PowerSeries.coeff_X_pow]
    rw [hk, map_zero] at hcoeff
    exact zero_ne_one hcoeff

/-- **Example 4.24(iii)**: Every GUNC ring is GSNC, whereas
$\mathrm{M}_2(\mathbb{Z}_2)$ is GSNC without being GUNC. -/
theorem exa3_23_part3 :
    (∀ (S : Type u) [Ring S], IsGUNC S → IsGSNC S) ∧
      (IsGSNC (Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
        ¬ IsGUNC (Matrix (Fin 2) (Fin 2) (ZMod 2))) :=
  ⟨fun _ _ h ↦ (isGUNC_iff_isAbelianRing_and_isGSNC.mp h).2,
    isGSNC_matrix2_zmod_two, not_isGUNC_matrix (le_refl 2)⟩

/-! ### Equivalence of ten ring classes when $\mathrm{Id}(R) = \{0, 1\}$ and $J(R)$ is nil
(`pro3.24`) -/

/-- **Proposition 4.25**: Let $R$ be a nontrivial ring with only trivial
idempotents ($\mathrm{Id}(R) = \{0, 1\}$) and nil Jacobson radical $J(R)$. Then being local,
GUSC, strongly clean, clean, exchange, potent, semi-potent, GUC, GUNC, and GSNC are all
equivalent. -/
theorem tfae_of_idempotents_trivial_of_jacobson_nil [Nontrivial R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x) :
    List.TFAE [IsLocalRing R, IsGUSC R, Ring.IsStronglyCleanRing R, Ring.IsCleanRing R,
      Ring.IsExchangeRing R, IsPotentRing R, IsSemipotentRing R, IsGUC R, IsGUNC R, IsGSNC R] := by
  have hab : Ring.IsIdempotentCentral R :=
    isIdempotentCentral_of_forall_mem_subring_center fun e he ↦ by
      rcases hidem e he with rfl | rfl
      · exact Subring.zero_mem _
      · exact Subring.one_mem _
  tfae_have 1 → 2 := fun hloc ↦ by
    have : IsLocalRing R := hloc
    intro a ha
    have hu1 : IsUnit (a - 1) := by
      have hsum : IsUnit ((1 - a) + a) := by simp
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with h1a | ha'
      · obtain ⟨u, hu⟩ := h1a
        refine ⟨-u, ?_⟩
        change -(u : R) = a - 1
        rw [hu]
        noncomm_ring
      · exact False.elim (ha ha')
    refine ⟨1, ⟨IsIdempotentElem.one, hu1, Commute.one_right a⟩, ?_⟩
    rintro f ⟨hf, hfu, _⟩
    rcases hidem f hf with rfl | rfl
    · exfalso; apply ha; simpa using hfu
    · rfl
  tfae_have 2 → 3 := fun hGUSC ↦ ⟨fun a ↦ by
    by_cases hu : IsUnit a
    · exact ⟨0, a, IsIdempotentElem.zero, hu, Commute.zero_left a, (zero_add a).symm⟩
    · obtain ⟨e, ⟨he, hunit, hcomm⟩, _⟩ := hGUSC a hu
      exact ⟨e, a - e, he, hunit, hcomm.symm.sub_right (Commute.refl e), (add_sub_cancel e a).symm⟩⟩
  tfae_have 3 → 4 := fun hSC ↦ ⟨fun a ↦ by
    obtain ⟨e, u, he, hu, _, heq⟩ := hSC.isStronglyCleanElem a
    exact ⟨e, u, he, hu, heq⟩⟩
  tfae_have 4 → 5 := fun hC ↦ by
    rw [isExchangeRing_iff_forall_exists_mul_right]
    intro a
    obtain ⟨f, u, hf, hu, rfl⟩ := hC.isCleanElem a
    obtain ⟨v, hv⟩ := hu
    refine ⟨(v : R) * (1 - f) * ↑v⁻¹, (1 - f) * ↑v⁻¹, -f * ↑v⁻¹, ?_, ?_, ?_⟩
    · rw [IsIdempotentElem]
      calc ((v : R) * (1 - f) * ↑v⁻¹) * ((v : R) * (1 - f) * ↑v⁻¹)
          = (v : R) * (1 - f) * (↑v⁻¹ * (v : R)) * (1 - f) * ↑v⁻¹ := by simp only [mul_assoc]
        _ = (v : R) * ((1 - f) * (1 - f)) * ↑v⁻¹ := by
              rw [Units.inv_mul, mul_one]; simp only [mul_assoc]
        _ = (v : R) * (1 - f) * ↑v⁻¹ := by rw [hf.one_sub.eq]
    · rw [← hv]
      calc (v : R) * (1 - f) * ↑v⁻¹
          = (f * (1 - f) + (v : R) * (1 - f)) * ↑v⁻¹ := by
              rw [hf.mul_one_sub_self, zero_add]
        _ = (f + (v : R)) * ((1 - f) * ↑v⁻¹) := by noncomm_ring
    · rw [← hv]
      have h1 : 1 - (v : R) * (1 - f) * ↑v⁻¹ = (v : R) * f * ↑v⁻¹ := by
        calc 1 - (v : R) * (1 - f) * ↑v⁻¹
            = (v : R) * 1 * ↑v⁻¹ - (v : R) * (1 - f) * ↑v⁻¹ := by rw [mul_one, Units.mul_inv]
          _ = (v : R) * (1 - (1 - f)) * ↑v⁻¹ := by noncomm_ring
          _ = (v : R) * f * ↑v⁻¹ := by rw [sub_sub_cancel]
      rw [h1]
      calc (v : R) * f * ↑v⁻¹
          = (-((1 - f) * f) + (v : R) * f) * ↑v⁻¹ := by
              rw [hf.one_sub_mul_self, neg_zero, zero_add]
        _ = (1 - (f + (v : R))) * (-f * ↑v⁻¹) := by noncomm_ring
  tfae_have 5 → 6 := fun hEx ↦ by
    rw [isPotentRing_iff, isSemipotentRing_iff_forall_ideal]
    refine ⟨?_, ?_⟩
    · intro I hI
      have hex : ∃ a ∈ I, a ∉ Ring.jacobson R := by
        by_contra hall
        push Not at hall
        exact hI hall
      obtain ⟨a, haI, haJ⟩ := hex
      have hno_rinv : ∃ r : R, ∀ v : R, (1 + r * a) * v ≠ 1 := by
        by_contra hall
        push Not at hall
        apply haJ
        rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
        intro r
        have hright_all : ∀ s : R, ∃ z : R, (1 + a * s) * z = 1 := by
          intro s
          obtain ⟨v, hv⟩ := hall s
          refine ⟨1 - a * v * s, ?_⟩
          calc (1 + a * s) * (1 - a * v * s)
              = 1 + a * s - (a * ((1 + s * a) * v)) * s := by noncomm_ring
            _ = 1 + a * s - (a * 1) * s := by rw [hv]
            _ = 1 := by noncomm_ring
        obtain ⟨z, hz⟩ := hright_all r
        have hz_form : z = 1 + a * (-r * z) := by
          calc z = 1 - ((1 + a * r) * z - z) := by rw [hz]; noncomm_ring
            _ = 1 + a * (-r * z) := by noncomm_ring
        obtain ⟨w, hw⟩ := hright_all (-r * z)
        rw [← hz_form] at hw
        have hw_eq : w = 1 + a * r := by
          calc w = 1 * w := (one_mul w).symm
            _ = ((1 + a * r) * z) * w := by rw [hz]
            _ = (1 + a * r) * (z * w) := by simp only [mul_assoc]
            _ = 1 + a * r := by rw [hw, mul_one]
        rw [hw_eq] at hw
        exact ⟨⟨1 + a * r, z, hz, hw⟩, rfl⟩
      obtain ⟨r, hr⟩ := hno_rinv
      let x := -r * a
      have hxI : x ∈ I := by
        dsimp only [x]
        rw [neg_mul]
        exact I.neg_mem (I.mul_mem_left r haI)
      obtain ⟨e, u, v, he, he_eq, h1e_eq⟩ :=
        isExchangeElem_iff_exists_mul_right.mp (hEx.isExchangeElem x)
      let f := (u * e) * x
      have hfI : f ∈ I := I.mul_mem_left (u * e) hxI
      have hf_idem : IsIdempotentElem f := by
        rw [IsIdempotentElem]
        have he_eq' : x * u = e := he_eq.symm
        calc ((u * e) * x) * ((u * e) * x)
            = u * e * (x * u) * e * x := by simp only [mul_assoc]
          _ = u * ((e * e) * e) * x := by rw [he_eq']; simp only [mul_assoc]
          _ = (u * e) * x := by rw [he.eq, he.eq]
      have hf0 : f ≠ 0 := by
        intro hf0
        dsimp only [f] at hf0
        have he_eq' : x * u = e := he_eq.symm
        have he0 : e = 0 := by
          calc e = e * e := he.eq.symm
            _ = (x * u) * (x * u) := by rw [he_eq']
            _ = x * (u * (x * u)) := by simp only [mul_assoc]
            _ = x * (u * e) := by rw [he_eq']
            _ = x * (u * (e * e)) := by rw [he.eq]
            _ = x * ((u * e) * (x * u)) := by rw [he_eq']; simp only [mul_assoc]
            _ = (x * ((u * e) * x)) * u := by simp only [mul_assoc]
            _ = 0 := by rw [hf0, mul_zero, zero_mul]
        have h1 : (1 + r * a) * v = 1 := by
          have hx1 : 1 - x = 1 + r * a := by dsimp only [x]; noncomm_ring
          rw [← hx1, ← h1e_eq, he0, sub_zero]
        exact hr v h1
      exact ⟨f, hfI, hf0, hf_idem⟩
    · intro xbar hxbar
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective xbar
      obtain ⟨e, r, s, he, he_eq, h1e_eq⟩ :=
        isExchangeElem_iff_exists_mul_right.mp (hEx.isExchangeElem a)
      let π := Ideal.Quotient.mk (Ring.jacobson R)
      have ha_idem : π a * π a = π a := hxbar.eq
      have h1 : π a * (1 - π e) = 0 := by
        have hq : 1 - π e = (1 - π a) * π s := by
          change Ideal.Quotient.mk _ 1 - Ideal.Quotient.mk _ e =
            (Ideal.Quotient.mk _ 1 - Ideal.Quotient.mk _ a) * Ideal.Quotient.mk _ s
          rw [← map_sub, h1e_eq, map_mul, map_sub]
        rw [hq]
        calc π a * ((1 - π a) * π s)
            = (π a - π a * π a) * π s := by noncomm_ring
          _ = 0 := by rw [ha_idem, sub_self, zero_mul]
      have h2 : (1 - π a) * π e = 0 := by
        have hq : π e = π a * π r := by
          change Ideal.Quotient.mk _ e = Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ r
          rw [he_eq, map_mul]
        rw [hq]
        calc (1 - π a) * (π a * π r)
            = (π a - π a * π a) * π r := by noncomm_ring
          _ = 0 := by rw [ha_idem, sub_self, zero_mul]
      have he_eq_a : π e = π a := by
        calc π e = π a * π e + (1 - π a) * π e := by noncomm_ring
          _ = π a * π e := by rw [h2, add_zero]
          _ = π a - π a * (1 - π e) := by noncomm_ring
          _ = π a := by rw [h1, sub_zero]
      exact ⟨e, he, he_eq_a⟩
  tfae_have 6 → 7 := fun hP ↦ (isPotentRing_iff.mp hP).1
  tfae_have 7 → 1 := fun hSP ↦ by
    refine IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun {a b} hab ↦ ?_
    by_cases ha : IsUnit a
    · exact Or.inl ha
    · right
      obtain ⟨u, hu⟩ := hab
      have h1 : (↑u⁻¹ : R) * a + (↑u⁻¹ : R) * b = 1 := by
        rw [← mul_add, ← hu, Units.inv_mul]
      let x := (↑u⁻¹ : R) * a
      have hx_nu : ¬ IsUnit x := by
        intro hux
        apply ha
        have ha_eq : a = ↑u * x := by
          dsimp only [x]
          rw [← mul_assoc, Units.mul_inv, one_mul]
        rw [ha_eq]
        exact u.isUnit.mul hux
      have hxJ : x ∈ Ring.jacobson R := by
        by_contra hx_not
        have hspan : ¬ (Ideal.span {x} ≤ Ring.jacobson R) := by
          intro hle
          exact hx_not (hle (Ideal.subset_span (Set.mem_singleton x)))
        obtain ⟨e, heI, he0, he⟩ :=
          (isSemipotentRing_iff_forall_ideal.mp hSP) (Ideal.span {x}) hspan
        rcases hidem e he with rfl | rfl
        · exact he0 rfl
        · obtain ⟨r, hrx⟩ := Ideal.mem_span_singleton'.mp heI
          have hxr_idem : IsIdempotentElem (x * r) := by
            rw [IsIdempotentElem]
            calc (x * r) * (x * r) = x * (r * x) * r := by simp only [mul_assoc]
              _ = x * r := by rw [hrx, mul_one]
          rcases hidem (x * r) hxr_idem with h0 | h1
          · have h10 : (1 : R) = 0 := by
              calc (1 : R) = (r * x) * (r * x) := by rw [hrx, mul_one]
                _ = r * (x * r) * x := by simp only [mul_assoc]
                _ = 0 := by rw [h0, mul_zero, zero_mul]
            exact one_ne_zero h10
          · exact hx_nu ⟨⟨x, r, h1, hrx⟩, rfl⟩
      have h1x_unit : IsUnit (1 - x) := by
        have h := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hxJ) (-1)
        simpa [sub_eq_add_neg] using h
      have hb_eq : b = ↑u * (1 - x) := by
        have h1x : 1 - x = (↑u⁻¹ : R) * b := (eq_sub_of_add_eq' h1).symm
        rw [h1x, ← mul_assoc, Units.mul_inv, one_mul]
      rw [hb_eq]
      exact u.isUnit.mul h1x_unit
  tfae_have 1 → 9 := fun hloc ↦ isGUNC_of_isLocalRing_of_jacobson_nil hloc hJ
  tfae_have 9 → 8 := fun hGUNC ↦ hGUNC.isGUC
  tfae_have 8 → 9 := fun hGUC ↦ isGUNC_iff_isGUC_and_jacobson_nil.mpr ⟨hGUC, hJ⟩
  tfae_have 9 → 10 := fun hGUNC ↦ (isGUNC_iff_isAbelianRing_and_isGSNC.mp hGUNC).2
  tfae_have 10 → 9 := fun hGSNC ↦ isGUNC_iff_isAbelianRing_and_isGSNC.mpr ⟨hab, hGSNC⟩
  tfae_have 10 → 3 := fun hGSNC ↦ hGSNC.isStronglyCleanRing
  tfae_finish

end SectionFourPartTwo

end Papers.arxiv_2404_10651
