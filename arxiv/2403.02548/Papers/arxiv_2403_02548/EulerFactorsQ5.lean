module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02548.EulerFactors

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Papers.arxiv_2403_02548.QuadChar24Bounds

/-!
# Explicit Euler Factors and Leading Constant $C_5$ (Section 8)

Formalization of Section 8 ($q = 5$) of Greg Martin and Chau Nguyen, *The least primary factor of
the multiplicative group*, `arXiv:2403.02548v1`: repaired `Lemma 8.1`, exact repaired evaluations
of $G_{\mathcal{B}_5}(1)$ and $C_5$ (`Theorem 1.4` for $q = 5$) in both overlapping and disjoint
character-product forms, and strict counterexamples to eq. `(1.3)`, `Lemma 8.1`, and Section 8.
All results are proved under standard Lean axioms.

## Source correspondence

* `\label{AB5 lemma}` (`Lemma 8.1`) — `eulerFactorFive`,
  `hasProd_residuePrimeCorrection_five`, `residuePrimeCorrection_five_eq`.
* `\label{C5}` (eq. `(1.3)`), `\label{q=3,4,5 theorem}` (`Theorem 1.4` for $q = 5$), and
  `\label{C5 section}` (Section 8) — `eulerProdMod72RootOne`, `residuePrimeCofactorOne_five_eq`,
  `residuePrimeCofactorOne_five_disjoint_eq`, `leadingConst_five_eq`,
  `leadingConst_five_disjoint_eq`.

## Formalization Notes

* In `Lemma 8.1`, eq. `(1.3)`, and Section 8 of `arXiv:2403.02548v1`, the local factor at
  $p \equiv 41, 65 \pmod{72}$ prints $+12$ (and $+1/2$ in $C_5$) instead of $-12$ (and $-1/2$):
  see `printedEulerFactorFive_41_ne` and `printedEulerProdMod72RootOne_lt_eulerProdMod72RootOne`.
* In eq. `(1.3)` and Section 8, the overlapping character products carry the disjoint exponents
  $(1/6, -1/12, 1/24)$ instead of $(1/4, -1/8, 1/24)$: see
  `leadingConst_five_lt_printedOverlapping` and `leadingConst_five_lt_printedLeadingConstFive`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_02548

/-! ### 1. Character subgroups modulo $72$ and `allowedResiduesCharSumInt 5` -/

/-- The $3$-primary component $\chi_3 \bmod 9$ of $\chi \bmod Q_5$ ($Q_5 = 72$). -/
noncomputable def charThreeFive (χ : DirichletCharacter ℂ (modulusQ 5)) :
    DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)) :=
  charComponent 5 χ ⟨3, by decide⟩

/-- Definitional unfolding of `charThreeFive`. -/
theorem charThreeFive_def (χ : DirichletCharacter ℂ (modulusQ 5)) :
    charThreeFive χ = charComponent 5 χ ⟨3, by decide⟩ := by rfl

/-- Nonprincipal characters $\chi \bmod Q_5$ with $\chi_3 = \chi_0$ (cardinality $3$). -/
noncomputable def charsMod72TrivThree : Finset (DirichletCharacter ℂ (modulusQ 5)) :=
  let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5))
  let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
  Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreeFive χ = 1

/-- Definitional unfolding of `charsMod72TrivThree`. -/
theorem charsMod72TrivThree_def : charsMod72TrivThree =
    let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5))
    let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
    Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreeFive χ = 1 := by rfl

/-- Membership characterization for `charsMod72TrivThree`. -/
@[simp] theorem mem_charsMod72TrivThree {χ : DirichletCharacter ℂ (modulusQ 5)} :
    χ ∈ charsMod72TrivThree ↔ χ ≠ 1 ∧ charThreeFive χ = 1 := by
  classical rw [charsMod72TrivThree_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- Nonprincipal characters $\chi \bmod Q_5$ with $\chi_3^2 = \chi_0$ (overlapping, card $7$). -/
noncomputable def charsMod72QuadThree : Finset (DirichletCharacter ℂ (modulusQ 5)) :=
  let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5))
  let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
  Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1

/-- Definitional unfolding of `charsMod72QuadThree`. -/
theorem charsMod72QuadThree_def : charsMod72QuadThree =
    let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5))
    let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
    Finset.univ.filter fun χ ↦ χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1 := by rfl

/-- Membership characterization for `charsMod72QuadThree`. -/
@[simp] theorem mem_charsMod72QuadThree {χ : DirichletCharacter ℂ (modulusQ 5)} :
    χ ∈ charsMod72QuadThree ↔ χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1 := by
  classical rw [charsMod72QuadThree_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- Characters $\chi \bmod Q_5$ with $\chi_3 \neq \chi_0$ and $\chi_3^2 = \chi_0$ (card $4$). -/
noncomputable def charsMod72QuadThreeDisj : Finset (DirichletCharacter ℂ (modulusQ 5)) :=
  let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
  Finset.univ.filter fun χ ↦ charThreeFive χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1

/-- Definitional unfolding of `charsMod72QuadThreeDisj`. -/
theorem charsMod72QuadThreeDisj_def : charsMod72QuadThreeDisj =
    let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
    Finset.univ.filter fun χ ↦ charThreeFive χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1 := by rfl

/-- Membership characterization for `charsMod72QuadThreeDisj`. -/
@[simp] theorem mem_charsMod72QuadThreeDisj {χ : DirichletCharacter ℂ (modulusQ 5)} :
    χ ∈ charsMod72QuadThreeDisj ↔ charThreeFive χ ≠ 1 ∧ charThreeFive χ ^ 2 = 1 := by
  classical
  rw [charsMod72QuadThreeDisj_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

/-- All nonprincipal characters $\chi \bmod Q_5$ (cardinality $23$). -/
noncomputable def charsMod72Nonprincipal : Finset (DirichletCharacter ℂ (modulusQ 5)) :=
  let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5)); Finset.univ.erase 1

/-- Definitional unfolding of `charsMod72Nonprincipal`. -/
theorem charsMod72Nonprincipal_def : charsMod72Nonprincipal =
    let _ := Classical.decEq (DirichletCharacter ℂ (modulusQ 5)); Finset.univ.erase 1 := by rfl

/-- Membership characterization for `charsMod72Nonprincipal`. -/
@[simp] theorem mem_charsMod72Nonprincipal {χ : DirichletCharacter ℂ (modulusQ 5)} :
    χ ∈ charsMod72Nonprincipal ↔ χ ≠ 1 := by
  classical
  rw [charsMod72Nonprincipal_def, Finset.mem_erase]; exact and_iff_left (Finset.mem_univ _)

/-- Characters $\chi \bmod Q_5$ with $\chi_3^2 \neq \chi_0$ (disjoint, card $16$). -/
noncomputable def charsMod72NonQuadThree : Finset (DirichletCharacter ℂ (modulusQ 5)) :=
  let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
  Finset.univ.filter fun χ ↦ charThreeFive χ ^ 2 ≠ 1

/-- Definitional unfolding of `charsMod72NonQuadThree`. -/
theorem charsMod72NonQuadThree_def : charsMod72NonQuadThree =
    let _ := Classical.decEq (DirichletCharacter ℂ (3 ^ (primePowThresholdExp 3 5 + 1)))
    Finset.univ.filter fun χ ↦ charThreeFive χ ^ 2 ≠ 1 := by rfl

/-- Membership characterization for `charsMod72NonQuadThree`. -/
@[simp] theorem mem_charsMod72NonQuadThree {χ : DirichletCharacter ℂ (modulusQ 5)} :
    χ ∈ charsMod72NonQuadThree ↔ charThreeFive χ ^ 2 ≠ 1 := by
  classical
  rw [charsMod72NonQuadThree_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)

private lemma eight_dvd_Q5 : 8 ∣ modulusQ 5 := by rw [modulusQ_five]; decide
private lemma twentyFour_dvd_Q5 : 24 ∣ modulusQ 5 := by rw [modulusQ_five]; decide
private lemma thresh_two_five : primePowThresholdExp 2 5 = 2 :=
  le_antisymm (not_lt.mp fun h ↦ absurd ((le_primePowThresholdExp_iff (p := 2) (q := 5) (m := 3)
    (by decide) (by decide) (by decide)).mp h) (by decide))
    ((le_primePowThresholdExp_iff (p := 2) (q := 5) (m := 2)
      (by decide) (by decide) (by decide)).mpr (by decide))
private lemma thresh_three_five : primePowThresholdExp 3 5 = 1 :=
  le_antisymm (not_lt.mp fun h ↦ absurd ((le_primePowThresholdExp_iff (p := 3) (q := 5) (m := 2)
    (by decide) (by decide) (by decide)).mp h) (by decide))
    (one_le_primePowThresholdExp (p := 3) (q := 5) (by decide) (by decide))
private lemma pow_two_five_eq : 2 ^ (primePowThresholdExp 2 5 + 1) = 8 := by
  rw [thresh_two_five]; decide
private lemma pow_three_five_eq : 3 ^ (primePowThresholdExp 3 5 + 1) = 9 := by
  rw [thresh_three_five]; decide

private lemma allowedResiduesCharSumInt_five (χ : DirichletCharacter ℂ (modulusQ 5)) :
    let _ := Classical.propDecidable (charThreeFive χ = 1)
    let _ := Classical.propDecidable (charThreeFive χ ^ 2 = 1)
    allowedResiduesCharSumInt 5 χ =
      (if charThreeFive χ = 1 then (6 : ℤ) else 0) -
        (if charThreeFive χ ^ 2 = 1 then (3 : ℤ) else 0) + 1 := by
  classical
  have hsum := sum_allowedResidues_char_eq_int 5 χ
  have hpb : (Finset.univ : Finset (Nat.primesBelow 5)) = {⟨2, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨p, hp⟩
    have h5 : Nat.primesBelow 5 = {2, 3} := by decide
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rwa [h5, Finset.mem_insert, Finset.mem_singleton] at hp
  rw [sum_allowedResidues_eq_prod, hpb, Finset.prod_pair (by decide),
    sum_allowedUnitModPrimePow_two_char, one_mul, ← charThreeFive_def,
    sum_allowedUnitModPrimePow_char Nat.prime_three (charThreeFive χ)] at hsum
  simp only [thresh_three_five, pow_one, Nat.reduceSub, Nat.reduceMul] at hsum
  exact_mod_cast hsum.symm

private lemma castHom_8_crt_three (u : (ZMod (3 ^ (primePowThresholdExp 3 5 + 1)))ˣ) :
    ZMod.castHom eight_dvd_Q5 (ZMod 8)
      ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)).val = 1 := by
  have h2m : (2 : ℕ) ∈ Nat.primesBelow 5 := by decide
  have h2 := crtUnitsEquiv_apply_val 5
    ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)) ⟨2, h2m⟩
  rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_of_ne (fun h ↦ by cases h), Units.val_one] at h2
  have hc := RingHom.congr_fun (RingHom.ext_zmod
    ((ZMod.ringEquivCongr pow_two_five_eq).toRingHom.comp
      (ZMod.castHom (primePow_dvd_modulusQ h2m) (ZMod _)))
    (ZMod.castHom eight_dvd_Q5 (ZMod 8)))
    ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)).val
  rw [← hc, RingHom.comp_apply]; dsimp only at h2 ⊢; rw [← h2, map_one]

private lemma castHom_3_crt_three (u : (ZMod (3 ^ (primePowThresholdExp 3 5 + 1)))ˣ) :
    let hd3 : 3 ∣ 3 ^ (primePowThresholdExp 3 5 + 1) := by rw [pow_three_five_eq]; decide
    ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24)
      ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)).val) =
      ZMod.castHom hd3 (ZMod 3) u.val := by
  have h3m : (3 : ℕ) ∈ Nat.primesBelow 5 := by decide
  have hd3 : 3 ∣ 3 ^ (primePowThresholdExp 3 5 + 1) := by rw [pow_three_five_eq]; decide
  have h3 := crtUnitsEquiv_apply_val 5
    ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)) ⟨3, h3m⟩
  rw [MulEquiv.apply_symm_apply, Pi.mulSingle_eq_same] at h3
  have hc := RingHom.congr_fun (RingHom.ext_zmod
    ((ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3)).comp (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24)))
    ((ZMod.castHom hd3 (ZMod 3)).comp (ZMod.castHom (primePow_dvd_modulusQ h3m) (ZMod _))))
    ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)).val
  simpa only [RingHom.comp_apply, ← h3] using hc

private lemma castHom_24_crt_three_sq (u : (ZMod (3 ^ (primePowThresholdExp 3 5 + 1)))ˣ) :
    ZMod.castHom twentyFour_dvd_Q5 (ZMod 24)
      ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) (u ^ 2))).val =
      1 := by
  set w := ((crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) (u ^ 2))).val
  have hy8 : ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8)
      (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24) w) = 1 :=
    (RingHom.congr_fun (RingHom.ext_zmod
      ((ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8)).comp (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24)))
      (ZMod.castHom eight_dvd_Q5 (ZMod 8))) w).trans (castHom_8_crt_three (u ^ 2))
  have hy3 : ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3)
      (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24) w) = 1 := by
    rw [castHom_3_crt_three (u ^ 2), Units.val_pow_eq_pow_val, map_pow]
    exact (by decide : ∀ x : ZMod 3, IsUnit x → x ^ 2 = 1) _ (u.isUnit.map _)
  exact (by decide : ∀ x : ZMod 24, ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8) x = 1 →
    ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) x = 1 → x = 1) _ hy8 hy3

private lemma card_range_changeLevel {d : ℕ} [NeZero d] (hd : d ∣ modulusQ 5)
    [DecidablePred (· ∈ (DirichletCharacter.changeLevel (R := ℂ) hd).range)] :
    (Finset.univ.filter fun ψ : DirichletCharacter ℂ (modulusQ 5) ↦
      ψ ∈ (DirichletCharacter.changeLevel (R := ℂ) hd).range).card = d.totient := by
  have hbij : (Finset.univ.filter fun ψ : DirichletCharacter ℂ (modulusQ 5) ↦
      ψ ∈ (DirichletCharacter.changeLevel (R := ℂ) hd).range).card =
      Fintype.card (DirichletCharacter ℂ d) := by
    symm; refine Finset.card_bij (fun η _ ↦ DirichletCharacter.changeLevel hd η)
      (fun η _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨η, rfl⟩⟩)
      (fun _ _ _ _ h ↦ DirichletCharacter.changeLevel_injective hd h)
      fun ψ hψ ↦ by
        rcases (Finset.mem_filter.mp hψ).2 with ⟨η, rfl⟩; exact ⟨η, Finset.mem_univ _, rfl⟩
  rw [hbij, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d]

private lemma charThreeFive_eq_one_iff_range (χ : DirichletCharacter ℂ (modulusQ 5)) :
    charThreeFive χ = 1 ↔
      χ ∈ (DirichletCharacter.changeLevel (R := ℂ) eight_dvd_Q5).range := by
  classical
  let S := Finset.univ.filter (· ∈ (DirichletCharacter.changeLevel (R := ℂ) eight_dvd_Q5).range)
  let T := Finset.univ.filter fun ψ : DirichletCharacter ℂ (modulusQ 5) ↦ charThreeFive ψ = 1
  have hsub : S ⊆ T := fun ψ hψ ↦ by
    rcases (Finset.mem_filter.mp hψ).2 with ⟨η, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext u
    rw [charThreeFive_def, charComponent_apply_unit, MulChar.one_apply_coe,
      DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom]
    change η (ZMod.castHom eight_dvd_Q5 (ZMod 8) _) = 1; rw [castHom_8_crt_three u, map_one]
  have hle : T.card ≤ S.card := by
    rw [show S.card = (8 : ℕ).totient from card_range_changeLevel eight_dvd_Q5]
    have hinj : Set.InjOn (fun ψ : DirichletCharacter ℂ (modulusQ 5) ↦
        charComponent 5 ψ ⟨2, by decide⟩) T := fun ψ₁ h₁ ψ₂ h₂ hf ↦ by
      apply (charComponentEquiv 5).injective; ext ⟨p, hp⟩ u
      have h5 : Nat.primesBelow 5 = {2, 3} := by decide
      rw [h5, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl
      · simp only [charComponentEquiv_apply]; exact congrArg (fun η ↦ η (u : ZMod _)) hf
      · simp only [charComponentEquiv_apply, ← charThreeFive_def,
          (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2]
    have hc := Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _, pow_two_five_eq] at hc
  have heq : χ ∈ T ↔ χ ∈ S := by rw [Finset.eq_of_subset_of_card_le hsub hle]
  simpa [S, T] using heq

private lemma charThreeFive_sq_eq_one_iff_range (χ : DirichletCharacter ℂ (modulusQ 5)) :
    charThreeFive χ ^ 2 = 1 ↔
      χ ∈ (DirichletCharacter.changeLevel (R := ℂ) twentyFour_dvd_Q5).range := by
  classical
  let S := Finset.univ.filter
    (· ∈ (DirichletCharacter.changeLevel (R := ℂ) twentyFour_dvd_Q5).range)
  let T := Finset.univ.filter fun ψ : DirichletCharacter ℂ (modulusQ 5) ↦ charThreeFive ψ ^ 2 = 1
  have hsub : S ⊆ T := fun ψ hψ ↦ by
    rcases (Finset.mem_filter.mp hψ).2 with ⟨η, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, charThreeFive_def, ← map_pow,
      ← Units.val_pow_eq_pow_val, charComponent_apply_unit, DirichletCharacter.changeLevel_def,
      MulChar.ofUnitHom_coe, MonoidHom.comp_apply, MulChar.coe_toUnitHom]
    change η (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24) _) = 1
    rw [castHom_24_crt_three_sq u, map_one]
  have hle : T.card ≤ S.card := by
    rw [show S.card = (24 : ℕ).totient from card_range_changeLevel twentyFour_dvd_Q5]
    let g2 : ZMod (3 ^ (primePowThresholdExp 3 5 + 1)) := 2
    let f : DirichletCharacter ℂ (modulusQ 5) →
        DirichletCharacter ℂ (2 ^ (primePowThresholdExp 2 5 + 1)) × ℂ :=
      fun ψ ↦ (charComponent 5 ψ ⟨2, by decide⟩, charThreeFive ψ g2)
    let U : Finset (DirichletCharacter ℂ (2 ^ (primePowThresholdExp 2 5 + 1)) × ℂ) :=
      Finset.univ ×ˢ ({1, -1} : Finset ℂ)
    have hmaps : Set.MapsTo f T U := fun ψ hψ ↦ by
      rw [Finset.mem_coe, show U = Finset.univ ×ˢ ({1, -1} : Finset ℂ) from rfl, Finset.mem_product]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h2u : IsUnit g2 := by
        have h := (by decide : IsUnit (2 : ZMod 9)).map
          (ZMod.ringEquivCongr pow_three_five_eq).symm.toMonoidHom
        have heq : (ZMod.ringEquivCongr pow_three_five_eq).symm.toMonoidHom (2 : ZMod 9) = g2 :=
          map_ofNat (ZMod.ringEquivCongr pow_three_five_eq).symm 2
        rwa [heq] at h
      have hval : (charThreeFive ψ g2) ^ 2 = 1 := by
        have := MulChar.pow_apply_coe (charThreeFive ψ) 2 h2u.unit
        rw [(Finset.mem_filter.mp hψ).2, MulChar.one_apply_coe] at this
        simpa [h2u.unit_spec] using this.symm
      rcases sq_eq_one_iff.mp hval with h | h <;> simp [f, h]
    have hinj : Set.InjOn f T := fun ψ₁ _ ψ₂ _ hf ↦ by
      apply (charComponentEquiv 5).injective; ext ⟨p, hp⟩ u
      have h5 : Nat.primesBelow 5 = {2, 3} := by decide
      rw [h5, Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl
      · simp only [charComponentEquiv_apply]
        exact congrArg (fun η ↦ η (u : ZMod _)) (congrArg Prod.fst hf)
      · obtain ⟨k, _, hk⟩ := (by decide : ∀ x : ZMod 9, IsUnit x → ∃ k < 6, (2 : ZMod 9) ^ k = x)
          _ (u.isUnit.map (ZMod.ringEquivCongr pow_three_five_eq))
        have huk : g2 ^ k = (u : ZMod _) := (ZMod.ringEquivCongr pow_three_five_eq).injective (by
          rw [map_pow, show ZMod.ringEquivCongr pow_three_five_eq g2 = 2 from map_ofNat _ 2]
          exact hk)
        have hsnd : charThreeFive ψ₁ g2 = charThreeFive ψ₂ g2 := congrArg Prod.snd hf
        simp only [charComponentEquiv_apply, ← charThreeFive_def, ← huk, map_pow, hsnd]
    have hc := Finset.card_le_card_of_injOn f hmaps hinj
    rw [show U.card = (Finset.univ : Finset (DirichletCharacter ℂ _)).card *
        ({1, -1} : Finset ℂ).card from Finset.card_product _ _, Finset.card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ _,
      pow_two_five_eq, Finset.card_pair (by norm_num : (1 : ℂ) ≠ -1)] at hc
    exact hc.trans (by decide)
  have heq : χ ∈ T ↔ χ ∈ S := by rw [Finset.eq_of_subset_of_card_le hsub hle]
  simpa [S, T] using heq

/-! ### 2. Repaired `Lemma 8.1` and real $24$-th root Euler product -/

/-- Repaired local Euler factor of $A_{\mathcal{B}_5}(s)$ (`Lemma 8.1`),
with the corrected exponent $-12$ on $1 - p^{-2s}$ for $p \equiv 41, 65 \pmod{72}$. -/
noncomputable def eulerFactorFive (p : ℕ) (s : ℂ) : ℂ :=
  let r := p % 72
  if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 12
  else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
    (1 - (p : ℂ) ^ (-6 * s)) ^ 4
  else if r = 41 ∨ r = 65 then (1 - (p : ℂ) ^ (-6 * s)) ^ 4 * ((1 - (p : ℂ) ^ (-2 * s)) ^ 12)⁻¹
  else if r = 25 ∨ r = 49 then (1 - (p : ℂ) ^ (-3 * s)) ^ 8 else 1

/-- Definitional unfolding of `eulerFactorFive`. -/
theorem eulerFactorFive_def (p : ℕ) (s : ℂ) : eulerFactorFive p s =
    let r := p % 72
    if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 12
    else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
      (1 - (p : ℂ) ^ (-6 * s)) ^ 4
    else if r = 41 ∨ r = 65 then (1 - (p : ℂ) ^ (-6 * s)) ^ 4 * ((1 - (p : ℂ) ^ (-2 * s)) ^ 12)⁻¹
    else if r = 25 ∨ r = 49 then (1 - (p : ℂ) ^ (-3 * s)) ^ 8 else 1 := by rfl

private def ordMod8 (r : ℕ) : ℕ := if r % 8 = 1 then 1 else 2
private def ordMod24 (r : ℕ) : ℕ := if r % 24 = 1 then 1 else 2
private def ordMod72 (r : ℕ) : ℕ :=
  if r % 72 = 1 then 1 else if (r * r) % 72 = 1 then 2 else if (r ^ 3) % 72 = 1 then 3 else 6

private lemma orderOf_unit_mod72_dvd {M p k : ℕ} (hM : M ∣ 72) (hp : p.Coprime M)
    (hk : 0 < k) (hpow : (p % 72) ^ k % M = 1 % M)
    (hmin : ∀ d ∈ Finset.Ico 1 k, (p % 72) ^ d % M ≠ 1 % M) :
    orderOf (ZMod.unitOfCoprime p hp) = k := by
  have hcast (n : ℕ) : (ZMod.unitOfCoprime p hp ^ n = 1) ↔ (p % 72) ^ n % M = 1 % M := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one,
      ← Nat.cast_pow, ← Nat.cast_one (R := ZMod M), ZMod.natCast_eq_natCast_iff]
    change p ^ n % M = 1 % M ↔ _; rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd p hM, ← Nat.pow_mod]
  exact le_antisymm (Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one ((hcast k).mpr hpow)))
    (not_lt.mp fun hlt ↦ hmin _ (Finset.mem_Ico.mpr ⟨orderOf_pos _, hlt⟩)
      ((hcast _).mp (pow_orderOf_eq_one _)))

private lemma ordMod_specs : ∀ r : Fin 72, Nat.Coprime r.1 72 →
    (0 < ordMod8 r.1 ∧ r.1 ^ ordMod8 r.1 % 8 = 1 % 8 ∧
      ∀ d ∈ Finset.Ico 1 (ordMod8 r.1), r.1 ^ d % 8 ≠ 1 % 8) ∧
    (0 < ordMod24 r.1 ∧ r.1 ^ ordMod24 r.1 % 24 = 1 % 24 ∧
      ∀ d ∈ Finset.Ico 1 (ordMod24 r.1), r.1 ^ d % 24 ≠ 1 % 24) ∧
    (0 < ordMod72 r.1 ∧ r.1 ^ ordMod72 r.1 % 72 = 1 % 72 ∧
      ∀ d ∈ Finset.Ico 1 (ordMod72 r.1), r.1 ^ d % 72 ≠ 1 % 72) := by decide

private lemma coprime72_cases : ∀ r : Fin 72, Nat.Coprime r.1 72 →
    (r.1 = 1 ∧ ordMod8 r.1 = 1 ∧ ordMod24 r.1 = 1 ∧ ordMod72 r.1 = 1) ∨
    (r.1 = 17 ∧ ordMod8 r.1 = 1 ∧ ordMod24 r.1 = 2 ∧ ordMod72 r.1 = 2) ∨
    ((r.1 = 41 ∨ r.1 = 65) ∧ ordMod8 r.1 = 1 ∧ ordMod24 r.1 = 2 ∧ ordMod72 r.1 = 6) ∨
    ((r.1 = 25 ∨ r.1 = 49) ∧ ordMod8 r.1 = 1 ∧ ordMod24 r.1 = 1 ∧ ordMod72 r.1 = 3) ∨
    (r.1 ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) ∧ r.1 ∉ ({1, 17, 41, 65} : Finset ℕ) ∧
      ordMod8 r.1 = 2 ∧ ordMod24 r.1 = 2 ∧ ordMod72 r.1 = 2) ∨
    (r.1 ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) ∧
      r.1 ∉ ({1, 17, 41, 65} : Finset ℕ) ∧ r.1 ∉ ({19, 35, 37, 53, 55, 71} : Finset ℕ) ∧
      ordMod8 r.1 = 2 ∧ ordMod24 r.1 = 2 ∧ ordMod72 r.1 = 6) := by decide

private lemma one_sub_prime_cpow_ne_zero {p : Nat.Primes} {s : ℂ} (hs : 0 < s.re)
    {m : ℕ} (hm : 0 < m) : 1 - ((p : ℕ) : ℂ) ^ (-(m : ℂ) * s) ≠ 0 := fun h ↦ by
  have hnorm : ‖((p : ℕ) : ℂ) ^ (-(m : ℂ) * s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
  rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, show (-(m : ℂ) * s).re = -(m : ℝ) * s.re by simp]
    at hnorm
  have hlt : ((p : ℕ) : ℝ) ^ (-(m : ℝ) * s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt)
      (by nlinarith [show (0 : ℝ) < m from Nat.cast_pos.mpr hm])
  linarith

private lemma exp_residuePrimeCorrectionLogTerm_five {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    Complex.exp
        (DirichletCharacter.residuePrimeCorrectionLogTerm (modulusQ 5) (allowedResidues 5) s p) =
      eulerFactorFive p s := by
  classical
  rw [DirichletCharacter.exp_residuePrimeCorrectionLogTerm_of_int (allowedResidues 5)
    (allowedResiduesCharSumInt 5) (residueCharSum_allowedResidues_eq_int 5) hs p]
  by_cases hp72 : (p : ℕ) ∣ modulusQ 5
  · rw [modulusQ_five] at hp72
    have hnotB : ¬∃ u ∈ allowedResidues 5,
        (u : ZMod (modulusQ 5)) = ((p : ℕ) : ZMod (modulusQ 5)) := fun ⟨u, _, hu⟩ ↦ by
      have hcop : (p : ℕ).Coprime 72 := by
        rw [← modulusQ_five, ← ZMod.isUnit_iff_coprime, ← hu]; exact u.isUnit
      have h1 := Nat.dvd_gcd (dvd_refl (p : ℕ)) hp72
      rw [hcop] at h1; exact p.prop.ne_one (Nat.dvd_one.mp h1)
    have hnu : ¬IsUnit ((p : ℕ) : ZMod (modulusQ 5)) :=
      (ZMod.isUnit_prime_iff_not_dvd p.prop).not.mpr (not_not.mpr (by rwa [modulusQ_five]))
    have hprod1 : ∏ χ : DirichletCharacter ℂ (modulusQ 5),
        (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) ^ allowedResiduesCharSumInt 5 χ = 1 :=
      Finset.prod_eq_one fun χ _ ↦ by rw [MulChar.map_nonunit χ hnu, zero_mul, sub_zero, one_zpow]
    have hp_val : (p : ℕ) = 2 ∨ (p : ℕ) = 3 := by
      rcases p.prop.dvd_mul.mp (show (p : ℕ) ∣ 2 ^ 3 * 3 ^ 2 from hp72) with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp
          (p.prop.dvd_of_dvd_pow h2))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_three).mp
          (p.prop.dvd_of_dvd_pow h3))
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnotB), hprod1, one_mul, eulerFactorFive_def]
    rcases hp_val with h | h <;> simp [h]
  · have htot72 : (modulusQ 5).totient = 24 := by rw [modulusQ_five]; decide
    have hp72' : ¬((p : ℕ) ∣ 72) := by rwa [modulusQ_five] at hp72
    have hp8 : ¬((p : ℕ) ∣ 8) := fun h ↦ hp72' (dvd_trans h (by decide))
    have hp24 : ¬((p : ℕ) ∣ 24) := fun h ↦ hp72' (dvd_trans h (by decide))
    let R8 := (DirichletCharacter.changeLevel (R := ℂ) eight_dvd_Q5).range
    let R24 := (DirichletCharacter.changeLevel (R := ℂ) twentyFour_dvd_Q5).range
    have hprod_split : ∏ χ : DirichletCharacter ℂ (modulusQ 5),
          (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) ^ allowedResiduesCharSumInt 5 χ =
        (∏ χ ∈ Finset.univ.filter (· ∈ R8), (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) ^ (6 : ℤ) *
        (∏ χ ∈ Finset.univ.filter (· ∈ R24), (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) ^ (-3 : ℤ) *
        (∏ χ : DirichletCharacter ℂ (modulusQ 5), (1 - χ (p : ℕ) * (p : ℂ) ^ (-s))) := by
      have hterm (χ : DirichletCharacter ℂ (modulusQ 5)) :
          (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) ^ allowedResiduesCharSumInt 5 χ =
            ((if χ ∈ R8 then (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) else 1) ^ (6 : ℤ)) *
            ((if χ ∈ R24 then (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) else 1) ^ (-3 : ℤ)) *
            (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) := by
        have hne : 1 - χ (p : ℕ) * (p : ℂ) ^ (-s) ≠ 0 := fun h ↦ by
          have hnorm : ‖χ (p : ℕ) * ((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by
            rw [← sub_eq_zero.mp h, norm_one]
          rw [norm_mul, Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re] at hnorm
          have hχ1 : ‖χ (p : ℕ)‖ = 1 := by
            have hpow : (χ (p : ℕ)) ^ Fintype.card (ZMod (modulusQ 5))ˣ = 1 := by
              rw [← ZMod.coe_unitOfCoprime _ (p.prop.coprime_iff_not_dvd.mpr hp72),
                ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
            exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
              (by rw [← norm_pow, hpow, norm_one])
          rw [hχ1, one_mul] at hnorm
          have hlt : ((p : ℕ) : ℝ) ^ (-s.re) < 1 :=
            Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (neg_lt_zero.mpr hs)
          linarith
        rw [allowedResiduesCharSumInt_five χ, charThreeFive_eq_one_iff_range,
          charThreeFive_sq_eq_one_iff_range]
        split_ifs <;> norm_num [zpow_neg, zpow_natCast] <;> field_simp [hne]
      rw [Finset.prod_congr rfl fun χ _ ↦ hterm χ, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
        Finset.prod_zpow, Finset.prod_zpow, Finset.prod_ite, Finset.prod_ite,
        Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one]
    rw [hprod_split, prod_range_changeLevel_one_sub_cpow eight_dvd_Q5 p.prop hp72 s,
      prod_range_changeLevel_one_sub_cpow twentyFour_dvd_Q5 p.prop hp72 s,
      prod_dirichletChar_one_sub_cpow p.prop hp8 s, prod_dirichletChar_one_sub_cpow p.prop hp24 s,
      prod_dirichletChar_one_sub_cpow p.prop hp72 s]
    set r : Fin 72 := ⟨(p : ℕ) % 72, Nat.mod_lt _ (by decide)⟩
    have hcop_r : Nat.Coprime r.1 72 := by
      have h := (p.prop.coprime_iff_not_dvd.mpr hp72').symm; rwa [Nat.Coprime, Nat.gcd_rec] at h
    obtain ⟨⟨h8p, h8e, h8m⟩, ⟨h24p, h24e, h24m⟩, ⟨h72p, h72e, h72m⟩⟩ := ordMod_specs r hcop_r
    have hord8 := orderOf_unit_mod72_dvd (by decide : 8 ∣ 72)
      (p.prop.coprime_iff_not_dvd.mpr hp8) h8p h8e h8m
    have hord24 := orderOf_unit_mod72_dvd (by decide : 24 ∣ 72)
      (p.prop.coprime_iff_not_dvd.mpr hp24) h24p h24e h24m
    have hord72 : orderOf (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp72)) =
        ordMod72 r.1 := by
      rw [← MulEquiv.orderOf_eq (Units.mapEquiv (ZMod.ringEquivCongr modulusQ_five).toMulEquiv)]
      have heq : Units.map (ZMod.ringEquivCongr modulusQ_five).toMonoidHom
          (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp72)) =
          ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp72') := Units.ext (by
        change ZMod.ringEquivCongr modulusQ_five ((p : ℕ) : ZMod (modulusQ 5)) = ((p : ℕ) : ZMod 72)
        rw [map_natCast])
      exact (congrArg orderOf heq).trans (orderOf_unit_mod72_dvd (dvd_refl 72) _ h72p h72e h72m)
    have hmemB :
        (∃ u ∈ allowedResidues 5, (u : ZMod (modulusQ 5)) = ((p : ℕ) : ZMod (modulusQ 5))) ↔
          r.1 ∈ ({1, 17, 41, 65} : Finset ℕ) := by
      let u0 := ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp72)
      have hu0 : (u0 : ZMod (modulusQ 5)) = ((p : ℕ) : ZMod (modulusQ 5)) :=
        ZMod.coe_unitOfCoprime _ _
      rw [show (∃ u ∈ allowedResidues 5, (u : ZMod (modulusQ 5)) = ((p : ℕ) : ZMod (modulusQ 5))) ↔
          u0 ∈ allowedResidues 5 from
        ⟨fun ⟨u, huB, hu⟩ ↦ by rwa [show u0 = u from Units.ext (hu0.trans hu.symm)],
          fun h ↦ ⟨u0, h, hu0⟩⟩, mem_allowedResidues_five_iff, hu0, map_natCast,
        show ((p : ℕ) : ZMod 72) = (r.1 : ZMod 72) from
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm]
      exact (by decide : ∀ x : Fin 72,
        ((x.1 : ZMod 72) ∈ ({1, 17, 41, 65} : Finset (ZMod 72))) ↔
          x.1 ∈ ({1, 17, 41, 65} : Finset ℕ)) r
    rw [hord8, hord24, hord72, htot72, show (8 : ℕ).totient = 4 by decide,
      show (24 : ℕ).totient = 8 by decide, eulerFactorFive_def]
    have hne1 : 1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
      simpa using one_sub_prime_cpow_ne_zero (p := p) hs (m := 1) (by decide)
    have hne2 : 1 - ((p : ℕ) : ℂ) ^ (-2 * s) ≠ 0 := by
      simpa using one_sub_prime_cpow_ne_zero (p := p) hs (m := 2) (by decide)
    have hne2' : 1 - ((p : ℕ) : ℂ) ^ (-(s * 2)) ≠ 0 := by rwa [show -(s * 2) = -2 * s by ring]
    have hne2'' : 1 - ((p : ℕ) : ℂ) ^ (-(2 * s)) ≠ 0 := by rwa [show -(2 * s) = -2 * s by ring]
    have hrmod : (p : ℕ) % 72 = r.1 := rfl
    dsimp only; simp only [hrmod, hmemB]
    rcases coprime72_cases r hcop_r with
      ⟨hr, h1, h2, h3⟩ | ⟨hr, h1, h2, h3⟩ | ⟨hr, h1, h2, h3⟩ |
      ⟨hr, h1, h2, h3⟩ | ⟨hr, hnb, h1, h2, h3⟩ | ⟨hr, hnb, hn1, h1, h2, h3⟩
    · rw [h1, h2, h3]; simp only [hr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        Nat.reduceEqDiff, or_self, true_or, Nat.cast_one, Nat.reduceDiv, zpow_neg, zpow_ofNat,
        zpow_natCast]; field_simp [hne1]
    · rw [h1, h2, h3]; simp only [hr, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
        Nat.reduceEqDiff, or_self, or_true, true_or, Nat.cast_one, Nat.cast_ofNat, Nat.reduceDiv,
        zpow_neg, zpow_ofNat]; field_simp [hne1, hne2, hne2', hne2'']
    · rw [h1, h2, h3]; rcases hr with hr | hr <;> simp only [hr, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, Nat.reduceEqDiff, or_self, or_true, true_or, Nat.cast_one,
        Nat.cast_ofNat, Nat.reduceDiv, zpow_neg, zpow_ofNat] <;>
        field_simp [hne1, hne2, hne2', hne2'']
    · rw [h1, h2, h3]; rcases hr with hr | hr <;> (simp only [hr, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton, Nat.reduceEqDiff, or_self, or_true, true_or, Nat.cast_one,
        Nat.cast_ofNat, one_mul, Nat.reduceDiv, zpow_neg, zpow_ofNat]; field_simp [hne1])
    · rw [h1, h2, h3]; simp only [hnb, hr, ↓reduceIte, Nat.cast_ofNat, one_mul, Nat.reduceDiv,
        zpow_neg, zpow_ofNat]; field_simp [hne2, hne2', hne2'']
    · rw [h1, h2, h3]; simp only [hnb, hn1, hr, ↓reduceIte, Nat.cast_ofNat, one_mul, Nat.reduceDiv,
        zpow_neg, zpow_ofNat]; field_simp [hne2, hne2', hne2'']

/-- **Repaired `Lemma 8.1`**, `HasProd` form: for $\mathrm{Re}(s) > 1/2$,
$A_{\mathcal{B}_5}(s)$ equals the convergent Euler product of `eulerFactorFive p s`. -/
theorem hasProd_residuePrimeCorrection_five {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFive p s)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) s) :=
  (DirichletCharacter.hasProd_residuePrimeCorrection (allowedResidues 5) hs).congr_fun
    fun p ↦ (exp_residuePrimeCorrectionLogTerm_five (by linarith) p).symm

/-- **Repaired `Lemma 8.1`**: for $\mathrm{Re}(s) > 1/2$,
$A_{\mathcal{B}_5}(s) = \prod_p \mathrm{eulerFactorFive}(p, s)$. -/
theorem residuePrimeCorrection_five_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) s =
      ∏' p : Nat.Primes, eulerFactorFive p s :=
  (hasProd_residuePrimeCorrection_five hs).tprod_eq.symm

/-- Repaired real $24$-th root local Euler factor at $s = 1$, with exponent $-1/2$ on
$1 - p^{-2}$ at $p \equiv 41, 65 \pmod{72}$. -/
noncomputable def eulerFactorFiveRootReal (p : ℕ) : ℝ :=
  let r := p % 72
  if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
  else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
  else if r = 41 ∨ r = 65 then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * ((1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ))⁻¹
  else if r = 25 ∨ r = 49 then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ) else 1

/-- Definitional unfolding of `eulerFactorFiveRootReal`. -/
theorem eulerFactorFiveRootReal_def (p : ℕ) : eulerFactorFiveRootReal p =
    let r := p % 72
    if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
    else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
      (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
    else if r = 41 ∨ r = 65 then
      (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * ((1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ))⁻¹
    else if r = 25 ∨ r = 49 then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ) else 1 := by rfl

/-- The repaired real $24$-th root Euler product $A_{\mathcal{B}_5}(1)^{1/24}$. -/
noncomputable def eulerProdMod72RootOne : ℝ := ∏' p : Nat.Primes, eulerFactorFiveRootReal p

/-- Definitional unfolding of `eulerProdMod72RootOne`. -/
theorem eulerProdMod72RootOne_def :
    eulerProdMod72RootOne = ∏' p : Nat.Primes, eulerFactorFiveRootReal p := by rfl

private lemma one_sub_inv_pow_pos {p : Nat.Primes} {k : ℕ} (hk : 0 < k) :
    0 < 1 - (((p : ℕ) : ℝ) ^ k)⁻¹ := by
  have hp : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.prop.one_lt
  linarith [inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp hk.ne')]

private lemma eulerFactorFiveRootReal_pos (p : Nat.Primes) : 0 < eulerFactorFiveRootReal p := by
  rw [eulerFactorFiveRootReal_def]
  have h2 := one_sub_inv_pow_pos (p := p) (k := 2) (by decide)
  have h3 := one_sub_inv_pow_pos (p := p) (k := 3) (by decide)
  have h6 := one_sub_inv_pow_pos (p := p) (k := 6) (by decide)
  dsimp only; split_ifs <;> positivity

private lemma cpow_neg_ofNat_one (p k : ℕ) :
    ((p : ℂ) ^ ((-(k : ℂ)) * 1)) = ((((p : ℝ) ^ k)⁻¹ : ℝ) : ℂ) := by
  rw [mul_one, show (-(k : ℂ)) = ((-(k : ℤ) : ℤ) : ℂ) by simp, Complex.cpow_intCast, zpow_neg,
    zpow_natCast]; push_cast; rfl

private lemma rpow_pow_24 {x : ℝ} (hx : 0 ≤ x) {a : ℝ} {n : ℕ} (ha : a * 24 = n) :
    (x ^ a) ^ (24 : ℕ) = x ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((24 : ℕ) : ℝ) = 24 by norm_num, ha,
    Real.rpow_natCast]

private lemma eulerFactorFiveRootReal_pow_24 (p : Nat.Primes) :
    ((eulerFactorFiveRootReal p ^ 24 : ℝ) : ℂ) = eulerFactorFive p 1 := by
  rw [eulerFactorFiveRootReal_def, eulerFactorFive_def]
  have hrp2 := rpow_pow_24 (one_sub_inv_pow_pos (p := p) (k := 2) (by decide)).le
    (a := 1 / 2) (n := 12) (by norm_num)
  have hrp3 := rpow_pow_24 (one_sub_inv_pow_pos (p := p) (k := 3) (by decide)).le
    (a := 1 / 3) (n := 8) (by norm_num)
  have hrp6 := rpow_pow_24 (one_sub_inv_pow_pos (p := p) (k := 6) (by decide)).le
    (a := 1 / 6) (n := 4) (by norm_num)
  have hc2 : ((p : ℕ) : ℂ) ^ (-2 * (1 : ℂ)) = ((((p : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) := by
    simpa using cpow_neg_ofNat_one (p : ℕ) 2
  have hc3 : ((p : ℕ) : ℂ) ^ (-3 * (1 : ℂ)) = ((((p : ℕ) : ℝ) ^ 3)⁻¹ : ℝ) := by
    simpa using cpow_neg_ofNat_one (p : ℕ) 3
  have hc6 : ((p : ℕ) : ℂ) ^ (-6 * (1 : ℂ)) = ((((p : ℕ) : ℝ) ^ 6)⁻¹ : ℝ) := by
    simpa using cpow_neg_ofNat_one (p : ℕ) 6
  dsimp only; split_ifs
  · rw [hrp2, hc2]; push_cast; rfl
  · rw [hrp6, hc6]; push_cast; rfl
  · rw [mul_pow, inv_pow, hrp6, hrp2, hc6, hc2]; push_cast; rfl
  · rw [hrp3, hc3]; push_cast; rfl
  · simp

private lemma re_residuePrimeCorrection_five_one_pos :
    0 < (DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re := by
  simpa using DirichletCharacter.re_residuePrimeCorrection_ofReal_pos (allowedResidues 5)
    (σ := 1) (by norm_num)

private lemma hasProd_eulerFactorFiveRootReal_rpow :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFiveRootReal p)
      ((DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re ^
        (1 / 24 : ℝ)) := by
  have hreal : ((DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re :
      ℂ) = DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1 := by
    simpa using (DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 5)
      (σ := 1) (by norm_num)).symm
  have hR24 : HasProd (fun p : Nat.Primes ↦ eulerFactorFiveRootReal p ^ 24)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re :=
    hasProd_of_ofReal (by
      rw [hreal]
      exact (hasProd_residuePrimeCorrection_five (s := 1) (by norm_num)).congr_fun
        fun p ↦ eulerFactorFiveRootReal_pow_24 p)
  refine (hasProd_rpow_of_pos hR24 re_residuePrimeCorrection_five_one_pos
    (fun p ↦ pow_nonneg (eulerFactorFiveRootReal_pos p).le 24) (1 / 24 : ℝ)).congr_fun fun p ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (eulerFactorFiveRootReal_pos p).le]; norm_num

/-- `HasProd` convergence of `eulerProdMod72RootOne`. -/
theorem hasProd_eulerProdMod72RootOne :
    HasProd (fun p : Nat.Primes ↦ eulerFactorFiveRootReal p) eulerProdMod72RootOne := by
  have h := hasProd_eulerFactorFiveRootReal_rpow; rwa [eulerProdMod72RootOne_def, h.tprod_eq]

/-- `eulerProdMod72RootOne` is strictly positive. -/
theorem eulerProdMod72RootOne_pos : 0 < eulerProdMod72RootOne := by
  rw [eulerProdMod72RootOne_def, hasProd_eulerFactorFiveRootReal_rpow.tprod_eq]
  exact Real.rpow_pos_of_pos re_residuePrimeCorrection_five_one_pos _

/-- Exact $24$-th power identity: `eulerProdMod72RootOne ^ 24 = (A_{\mathcal{B}_5}(1)).re`. -/
theorem eulerProdMod72RootOne_pow_24_eq : eulerProdMod72RootOne ^ 24 =
    (DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re := by
  rw [eulerProdMod72RootOne_def, hasProd_eulerFactorFiveRootReal_rpow.tprod_eq,
    ← Real.rpow_natCast, ← Real.rpow_mul re_residuePrimeCorrection_five_one_pos.le]; norm_num

/-! ### 3. Counterexamples to the printed $p \equiv 41, 65 \pmod{72}$ Euler factor -/

/-- Printed local Euler factor in `Lemma 8.1`, carrying $+12$ instead of $-12$ at
$p \equiv 41, 65 \pmod{72}$. -/
noncomputable def printedEulerFactorFive (p : ℕ) (s : ℂ) : ℂ :=
  let r := p % 72
  if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 12
  else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
    (1 - (p : ℂ) ^ (-6 * s)) ^ 4
  else if r = 41 ∨ r = 65 then (1 - (p : ℂ) ^ (-6 * s)) ^ 4 * (1 - (p : ℂ) ^ (-2 * s)) ^ 12
  else if r = 25 ∨ r = 49 then (1 - (p : ℂ) ^ (-3 * s)) ^ 8 else 1

/-- Definitional unfolding of `printedEulerFactorFive`. -/
theorem printedEulerFactorFive_def (p : ℕ) (s : ℂ) : printedEulerFactorFive p s =
    let r := p % 72
    if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - (p : ℂ) ^ (-2 * s)) ^ 12
    else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
      (1 - (p : ℂ) ^ (-6 * s)) ^ 4
    else if r = 41 ∨ r = 65 then (1 - (p : ℂ) ^ (-6 * s)) ^ 4 * (1 - (p : ℂ) ^ (-2 * s)) ^ 12
    else if r = 25 ∨ r = 49 then (1 - (p : ℂ) ^ (-3 * s)) ^ 8 else 1 := by rfl

/-- Printed real $24$-th root local Euler factor in eq. `(1.3)` and Section 8, carrying $+1/2$
instead of $-1/2$ at $p \equiv 41, 65 \pmod{72}$. -/
noncomputable def printedEulerFactorFiveRootReal (p : ℕ) : ℝ :=
  let r := p % 72
  if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
  else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
  else if r = 41 ∨ r = 65 then
    (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
  else if r = 25 ∨ r = 49 then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ) else 1

/-- Definitional unfolding of `printedEulerFactorFiveRootReal`. -/
theorem printedEulerFactorFiveRootReal_def (p : ℕ) : printedEulerFactorFiveRootReal p =
    let r := p % 72
    if r ∈ ({19, 35, 37, 53, 55, 71} : Finset ℕ) then (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
    else if r ∈ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) then
      (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ)
    else if r = 41 ∨ r = 65 then
      (1 - ((p : ℝ) ^ 6)⁻¹) ^ (1 / 6 : ℝ) * (1 - ((p : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ)
    else if r = 25 ∨ r = 49 then (1 - ((p : ℝ) ^ 3)⁻¹) ^ (1 / 3 : ℝ) else 1 := by rfl

/-- The printed real $24$-th root Euler product from eq. `(1.3)` and Section 8. -/
noncomputable def printedEulerProdMod72RootOne : ℝ :=
  ∏' p : Nat.Primes, printedEulerFactorFiveRootReal p

/-- Definitional unfolding of `printedEulerProdMod72RootOne`. -/
theorem printedEulerProdMod72RootOne_def :
    printedEulerProdMod72RootOne = ∏' p : Nat.Primes, printedEulerFactorFiveRootReal p := by rfl

/-- Local counterexample at $p = 41, s = 1$: the real part of the printed local factor in
`Lemma 8.1` is strictly less than the true local factor. -/
theorem printedEulerFactorFive_41_re_lt :
    (printedEulerFactorFive 41 1).re < (eulerFactorFive 41 1).re := by
  rw [printedEulerFactorFive_def, eulerFactorFive_def]
  have h1 : (41 % 72 : ℕ) ∉ ({19, 35, 37, 53, 55, 71} : Finset ℕ) := by decide
  have h2 : (41 % 72 : ℕ) ∉ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) := by decide
  have hc2 : ((41 : ℕ) : ℂ) ^ (-2 * (1 : ℂ)) = ((((41 : ℕ) : ℝ) ^ 2)⁻¹ : ℝ) := by
    simpa using cpow_neg_ofNat_one 41 2
  have hc6 : ((41 : ℕ) : ℂ) ^ (-6 * (1 : ℂ)) = ((((41 : ℕ) : ℝ) ^ 6)⁻¹ : ℝ) := by
    simpa using cpow_neg_ofNat_one 41 6
  dsimp only; simp only [h1, h2, ↓reduceIte, hc2, hc6]
  norm_cast; exact mul_lt_mul_of_pos_left (by norm_num) (by norm_num)

/-- Local counterexample at $p = 41, s = 1$: printed `Lemma 8.1` disagrees with the true factor. -/
theorem printedEulerFactorFive_41_ne : printedEulerFactorFive 41 1 ≠ eulerFactorFive 41 1 :=
  fun h ↦ ne_of_lt printedEulerFactorFive_41_re_lt (congrArg Complex.re h)

private noncomputable def ratioFactor41_65 (p : Nat.Primes) : ℝ :=
  if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then 1 - (((p : ℕ) : ℝ) ^ 2)⁻¹ else 1

private lemma ratioFactor41_65_bounds (p : Nat.Primes) :
    (1 / 2 : ℝ) ≤ ratioFactor41_65 p ∧ ratioFactor41_65 p ≤ 1 := by
  simp only [ratioFactor41_65]; split_ifs
  · have hp2 : (4 : ℝ) ≤ ((p : ℕ) : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
      nlinarith
    have hinv : (((p : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (((p : ℕ) : ℝ) ^ 2)⁻¹ by positivity]⟩
  · exact ⟨by norm_num, le_rfl⟩

private lemma printedEulerFactorFiveRootReal_eq_mul_ratio (p : Nat.Primes) :
    printedEulerFactorFiveRootReal p = eulerFactorFiveRootReal p * ratioFactor41_65 p := by
  rw [printedEulerFactorFiveRootReal_def, eulerFactorFiveRootReal_def, ratioFactor41_65]
  have h2 := one_sub_inv_pow_pos (p := p) (k := 2) (by decide)
  have hsq : ((1 - (((p : ℕ) : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ))⁻¹ * (1 - (((p : ℕ) : ℝ) ^ 2)⁻¹) =
      (1 - (((p : ℕ) : ℝ) ^ 2)⁻¹) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_neg h2.le]; nth_rw 2 [← Real.rpow_one (1 - (((p : ℕ) : ℝ) ^ 2)⁻¹)]
    rw [← Real.rpow_add h2]; norm_num
  dsimp only; by_cases h41 : (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65
  · have hnot1 : (p : ℕ) % 72 ∉ ({19, 35, 37, 53, 55, 71} : Finset ℕ) := by
      rcases h41 with h | h <;> simp [h]
    have hnot2 : (p : ℕ) % 72 ∉ ({5, 7, 11, 13, 23, 29, 31, 43, 47, 59, 61, 67} : Finset ℕ) := by
      rcases h41 with h | h <;> simp [h]
    simp only [hnot1, hnot2, h41, ↓reduceIte, mul_assoc, hsq]
  · simp only [h41, ↓reduceIte, mul_one]

private lemma sum_Icc_inv_sq_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases eq_or_ne N 0 with rfl | hN
    · simp
    · linarith [h N (Nat.pos_of_ne_zero hN), show (0 : ℝ) < 1 / (N : ℝ) by positivity]
  intro n hn; induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      push_cast; rw [div_sub_div _ _ hm_pos.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    push_cast at hstep ⊢; linarith

private lemma sum_inv_sq_41_65_le (s : Finset Nat.Primes) :
    ∑ p ∈ s, (if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤
      1 / 600 := by
  classical
  have hsplit : ∑ p ∈ s,
      (if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0) =
      (∑ p ∈ s.filter (fun p : Nat.Primes ↦ (p : ℕ) % 72 = 41), (((p : ℕ) : ℝ) ^ 2)⁻¹) +
      (∑ p ∈ s.filter (fun p : Nat.Primes ↦ (p : ℕ) % 72 = 65), (((p : ℕ) : ℝ) ^ 2)⁻¹) := by
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by omega),
      ← Finset.sum_filter]
    exact Finset.sum_congr (by ext p; simp only [Finset.mem_filter, Finset.mem_union]; tauto)
      fun _ _ ↦ rfl
  have hbound (r : ℕ) (t : Finset Nat.Primes) (ht : ∀ p ∈ t, (p : ℕ) % 72 = r) :
      ∑ p ∈ t, (((p : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((r : ℝ) ^ 2)⁻¹ + 2 / 5184 := by
    let N := t.sup (fun p : Nat.Primes ↦ (p : ℕ) / 72)
    let g : ℕ → ℝ := fun k ↦ if k = 0 then ((r : ℝ) ^ 2)⁻¹ else (1 / 5184 : ℝ) * (1 / (k : ℝ) ^ 2)
    have hinj : Set.InjOn (fun p : Nat.Primes ↦ (p : ℕ) / 72) t := fun p hp q hq hdiv ↦ by
      apply Subtype.ext; have := ht p hp; have := ht q hq; dsimp only at hdiv; omega
    calc ∑ p ∈ t, (((p : ℕ) : ℝ) ^ 2)⁻¹
        ≤ ∑ p ∈ t, g ((p : ℕ) / 72) := Finset.sum_le_sum fun p hp ↦ by
          have hp_eq : (p : ℕ) = 72 * ((p : ℕ) / 72) + r := by
            have := (Nat.div_add_mod (p : ℕ) 72).symm; rwa [ht p hp] at this
          dsimp only [g]; split_ifs with h0
          · rw [hp_eq, h0]; simp
          · have hk_pos : (0 : ℝ) < ((p : ℕ) / 72 : ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
            have hleN : 72 * ((p : ℕ) / 72) ≤ (p : ℕ) := by omega
            have hle : (72 : ℝ) * ((p : ℕ) / 72 : ℕ) ≤ (p : ℕ) := by exact_mod_cast hleN
            have hinv := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
            rwa [show (((72 : ℝ) * ((p : ℕ) / 72 : ℕ)) ^ 2)⁻¹ =
              (1 / 5184 : ℝ) * (1 / (((p : ℕ) / 72 : ℕ) : ℝ) ^ 2) by
                field_simp [hk_pos.ne']; ring] at hinv
      _ = ∑ k ∈ t.image (fun p : Nat.Primes ↦ (p : ℕ) / 72), g k :=
          (Finset.sum_image (f := g) (g := fun p : Nat.Primes ↦ (p : ℕ) / 72)
            fun p hp q hq h ↦ hinj hp hq h).symm
      _ ≤ ∑ k ∈ insert 0 (Finset.Icc 1 N), g k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
            (fun k _ _ ↦ by dsimp only [g]; split_ifs <;> positivity)
          rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
          have hle : (p : ℕ) / 72 ≤ N := Finset.le_sup (f := fun q : Nat.Primes ↦ (q : ℕ) / 72) hp
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      _ = ((r : ℝ) ^ 2)⁻¹ + (1 / 5184 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_insert (by simp), Finset.mul_sum]; dsimp only [g]; simp only [↓reduceIte]
          congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [ite_eq_right_iff.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)]
      _ ≤ ((r : ℝ) ^ 2)⁻¹ + 2 / 5184 := by linarith [sum_Icc_inv_sq_le N]
  rw [hsplit]
  have h41 := hbound 41 (s.filter fun p : Nat.Primes ↦ (p : ℕ) % 72 = 41)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have h65 := hbound 65 (s.filter fun p : Nat.Primes ↦ (p : ℕ) % 72 = 65)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  norm_num at h41 h65 ⊢; linarith

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h0 := ha0 i (Finset.mem_insert_self i s); have h1 := ha1 i (Finset.mem_insert_self i s)
    have hs := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hsum0 : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj)
    nlinarith

private lemma multipliable_ratioFactor41_65 : Multipliable ratioFactor41_65 := by
  have hpos (p : Nat.Primes) : 0 < ratioFactor41_65 p := by linarith [(ratioFactor41_65_bounds p).1]
  have hsumm_neg : Summable (fun p : Nat.Primes ↦ -Real.log (ratioFactor41_65 p)) := by
    refine summable_of_sum_le (c := 2 / 600)
      (fun p ↦ neg_nonneg.mpr (Real.log_nonpos (hpos p).le (ratioFactor41_65_bounds p).2))
      fun s ↦ ?_
    have hterm (p : Nat.Primes) : -Real.log (ratioFactor41_65 p) ≤
        2 * (if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
      have h1 : -Real.log (ratioFactor41_65 p) = Real.log (ratioFactor41_65 p)⁻¹ :=
        (Real.log_inv _).symm
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (hpos p))
      have h3 : (ratioFactor41_65 p)⁻¹ - 1 ≤ 2 * (1 - ratioFactor41_65 p) := by
        have hp := hpos p; obtain ⟨hh, hle⟩ := ratioFactor41_65_bounds p
        rw [inv_eq_one_div, div_sub_one hp.ne', div_le_iff₀ hp]; nlinarith
      have h4 : 1 - ratioFactor41_65 p =
          if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0 := by
        simp only [ratioFactor41_65]; split_ifs <;> ring
      linarith
    calc ∑ p ∈ s, -Real.log (ratioFactor41_65 p)
        ≤ 2 * ∑ p ∈ s, (if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65
            then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun p _ ↦ hterm p
      _ ≤ 2 / 600 := by linarith [sum_inv_sq_41_65_le s]
  exact Real.multipliable_of_summable_log hpos (by simpa using hsumm_neg.neg)

private lemma tprod_ratioFactor41_65_bounds :
    (599 / 600 : ℝ) ≤ ∏' p : Nat.Primes, ratioFactor41_65 p ∧
      ∏' p : Nat.Primes, ratioFactor41_65 p < 1 := by
  have hprod := multipliable_ratioFactor41_65.hasProd
  refine ⟨ge_of_tendsto hprod (Filter.Eventually.of_forall fun s ↦ ?_), ?_⟩
  · have hbern := one_sub_sum_le_prod_one_sub s
      (fun p ↦ if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65 then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0)
      (fun p _ ↦ by split_ifs <;> positivity) (fun p _ ↦ by
        split_ifs
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast p.prop.one_lt.le))
        · norm_num)
    rw [show ∏ p ∈ s, (1 - if (p : ℕ) % 72 = 41 ∨ (p : ℕ) % 72 = 65
        then (((p : ℕ) : ℝ) ^ 2)⁻¹ else 0) = ∏ p ∈ s, ratioFactor41_65 p from
      Finset.prod_congr rfl fun p _ ↦ by simp only [ratioFactor41_65]; split_ifs <;> ring] at hbern
    linarith [sum_inv_sq_41_65_le s]
  · let p41 : Nat.Primes := ⟨41, by decide⟩
    have hprod_le1 (t : Finset Nat.Primes) : ∏ p ∈ t, ratioFactor41_65 p ≤ 1 := by
      classical induction t using Finset.induction_on with
      | empty => simp
      | insert q t hq ih =>
        rw [Finset.prod_insert hq]
        have hnn : 0 ≤ ∏ p ∈ t, ratioFactor41_65 p :=
          Finset.prod_nonneg fun p _ ↦ by linarith [(ratioFactor41_65_bounds p).1]
        nlinarith [ratioFactor41_65_bounds q]
    have hle : ∏' p : Nat.Primes, ratioFactor41_65 p ≤ ratioFactor41_65 p41 := by
      refine le_of_tendsto hprod (Filter.eventually_atTop.mpr ⟨{p41}, fun s hs ↦ ?_⟩)
      rw [← Finset.mul_prod_erase s _ (hs (Finset.mem_singleton_self p41))]
      nlinarith [(ratioFactor41_65_bounds p41).1, hprod_le1 (s.erase p41)]
    have h41_lt : ratioFactor41_65 p41 < 1 := by
      simp only [ratioFactor41_65, show (p41 : ℕ) % 72 = 41 by decide, true_or, ↓reduceIte, p41]
      norm_num
    linarith

private lemma printedEulerProdMod72RootOne_eq_mul_ratio :
    printedEulerProdMod72RootOne =
      eulerProdMod72RootOne * ∏' p : Nat.Primes, ratioFactor41_65 p := by
  have h := (hasProd_eulerProdMod72RootOne.mul multipliable_ratioFactor41_65.hasProd).congr_fun
    printedEulerFactorFiveRootReal_eq_mul_ratio
  rw [printedEulerProdMod72RootOne_def, h.tprod_eq]

/-- `HasProd` convergence of `printedEulerProdMod72RootOne`. -/
theorem hasProd_printedEulerProdMod72RootOne :
    HasProd (fun p : Nat.Primes ↦ printedEulerFactorFiveRootReal p)
      printedEulerProdMod72RootOne := by
  rw [printedEulerProdMod72RootOne_eq_mul_ratio]
  exact (hasProd_eulerProdMod72RootOne.mul multipliable_ratioFactor41_65.hasProd).congr_fun
    printedEulerFactorFiveRootReal_eq_mul_ratio

/-- `printedEulerProdMod72RootOne` is strictly positive. -/
theorem printedEulerProdMod72RootOne_pos : 0 < printedEulerProdMod72RootOne := by
  rw [printedEulerProdMod72RootOne_eq_mul_ratio]
  exact mul_pos eulerProdMod72RootOne_pos
    (lt_of_lt_of_le (by norm_num) tprod_ratioFactor41_65_bounds.1)

/-- Global counterexample at $s = 1$: the printed $24$-th root Euler product is strictly less than
`eulerProdMod72RootOne`. -/
theorem printedEulerProdMod72RootOne_lt_eulerProdMod72RootOne :
    printedEulerProdMod72RootOne < eulerProdMod72RootOne := by
  rw [printedEulerProdMod72RootOne_eq_mul_ratio]
  nlinarith [eulerProdMod72RootOne_pos, tprod_ratioFactor41_65_bounds.2]

/-- Global counterexample refuting printed `Lemma 8.1` at $s = 1$: the $24$-th power of the
printed Euler product is strictly less than $\mathrm{Re}\,A_{\mathcal{B}_5}(1)$. -/
theorem printedEulerProdMod72RootOne_pow_24_lt_re_residuePrimeCorrection :
    printedEulerProdMod72RootOne ^ 24 <
      (DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1).re := by
  rw [← eulerProdMod72RootOne_pow_24_eq]
  exact pow_lt_pow_left₀ printedEulerProdMod72RootOne_lt_eulerProdMod72RootOne
    printedEulerProdMod72RootOne_pos.le (by decide)

/-! ### 4. Exact repaired $G_{\mathcal{B}_5}(1)$ and $C_5$ (`Theorem 1.4` for $q = 5$) -/

private lemma charThreeFive_inv (χ : DirichletCharacter ℂ (modulusQ 5)) :
    charThreeFive χ⁻¹ = (charThreeFive χ)⁻¹ := charComponent_inv 5 χ ⟨3, by decide⟩

private lemma prod_LFunction_one_pos_real_sets :
    (0 < (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).im = 0) ∧
    (0 < (∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).im = 0) ∧
    (0 < (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re ∧
      (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).im = 0) ∧
    (0 < (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re ∧
      (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).im = 0) ∧
    (0 < (∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).re ∧
      (∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).im = 0) :=
  ⟨prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
      rw [mem_charsMod72TrivThree] at hχ ⊢
      exact ⟨inv_ne_one.mpr hχ.1, by rw [charThreeFive_inv, hχ.2, inv_one]⟩,
    prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
      rw [mem_charsMod72QuadThree] at hχ ⊢
      exact ⟨inv_ne_one.mpr hχ.1, by rw [charThreeFive_inv, inv_pow, hχ.2, inv_one]⟩,
    prod_LFunction_one_pos_real _ (by simp [charThreeFive_def]) fun χ hχ ↦ by
      rw [mem_charsMod72QuadThreeDisj] at hχ ⊢
      exact ⟨by rw [charThreeFive_inv]; exact inv_ne_one.mpr hχ.1,
        by rw [charThreeFive_inv, inv_pow, hχ.2, inv_one]⟩,
    prod_LFunction_one_pos_real _ (by simp) fun χ hχ ↦ by
      rw [mem_charsMod72Nonprincipal] at hχ ⊢; exact inv_ne_one.mpr hχ,
    prod_LFunction_one_pos_real _ (by simp [charThreeFive_def]) fun χ hχ ↦ by
      rw [mem_charsMod72NonQuadThree] at hχ ⊢
      rw [charThreeFive_inv, inv_pow]; exact inv_ne_one.mpr hχ⟩

private lemma prod_LFunction_re_quadThree_eq :
    (∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re =
      (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re *
        (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re := by
  classical
  obtain ⟨⟨_, hi1⟩, _, ⟨_, hi2d⟩, _, _⟩ := prod_LFunction_one_pos_real_sets
  have hunion : charsMod72QuadThree = charsMod72TrivThree ∪ charsMod72QuadThreeDisj := by
    ext χ; simp only [Finset.mem_union, mem_charsMod72QuadThree, mem_charsMod72TrivThree,
      mem_charsMod72QuadThreeDisj]
    exact ⟨fun ⟨h1, hsq⟩ ↦ by
        by_cases h3 : charThreeFive χ = 1 <;> [exact Or.inl ⟨h1, h3⟩; exact Or.inr ⟨h3, hsq⟩],
      fun h ↦ h.elim (fun ⟨h1, h3⟩ ↦ ⟨h1, by rw [h3, one_pow]⟩)
        (fun ⟨h3, hsq⟩ ↦ ⟨fun h1 ↦ h3 (by rw [h1, charThreeFive_def, charComponent_one]), hsq⟩)⟩
  have hdisj : Disjoint charsMod72TrivThree charsMod72QuadThreeDisj := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (mem_charsMod72QuadThreeDisj.mp h2).1 (mem_charsMod72TrivThree.mp h1).2
  rw [hunion, Finset.prod_union hdisj, Complex.mul_re, hi1, hi2d]; ring

private lemma prod_LFunction_re_nonprincipal_eq :
    (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re =
      (∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re *
        (∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).re := by
  classical
  obtain ⟨_, ⟨_, hi2⟩, _, _, ⟨_, hi3d⟩⟩ := prod_LFunction_one_pos_real_sets
  have hunion : charsMod72Nonprincipal = charsMod72QuadThree ∪ charsMod72NonQuadThree := by
    ext χ; simp only [Finset.mem_union, mem_charsMod72Nonprincipal, mem_charsMod72QuadThree,
      mem_charsMod72NonQuadThree]
    exact ⟨fun h1 ↦ by
        by_cases hsq : charThreeFive χ ^ 2 = 1 <;> [exact Or.inl ⟨h1, hsq⟩; exact Or.inr hsq],
      fun h ↦ h.elim (fun ⟨h1, _⟩ ↦ h1)
        (fun hsq h1 ↦ hsq (by rw [h1, charThreeFive_def, charComponent_one, one_pow]))⟩
  have hdisj : Disjoint charsMod72QuadThree charsMod72NonQuadThree := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ (mem_charsMod72NonQuadThree.mp h2) (mem_charsMod72QuadThree.mp h1).2
  rw [hunion, Finset.prod_union hdisj, Complex.mul_re, hi2, hi3d]; ring

private lemma primeFactors_modulusQ_five : (modulusQ 5).primeFactors = {2, 3} := by
  rw [modulusQ_five, show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by decide,
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two,
    Nat.primeFactors_prime_pow (by decide) Nat.prime_three]; rfl

private lemma residuePrimeCofactorOne_five_pow_24 :
    (DirichletCharacter.residuePrimeCofactorOne (modulusQ 5) (allowedResidues 5)) ^ 24 =
      3 ^ (-4 : ℤ) * ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ 6 *
        (((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ 3)⁻¹ *
        (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re * eulerProdMod72RootOne ^ 24 := by
  classical
  have hpow := residuePrimeCofactorOne_allowedResidues_pow_totient 5
  have htot : (modulusQ 5).totient = 24 := by rw [modulusQ_five]; decide
  have hprime : ∏ p ∈ (modulusQ 5).primeFactors, (1 - (p : ℂ)⁻¹) ^ residueCountB 5 =
      ((3 ^ (-4 : ℤ) : ℝ) : ℂ) := by
    rw [primeFactors_modulusQ_five, residueCountB_five, Finset.prod_pair (by decide)]
    norm_num [zpow_neg]
  have hchar : ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 5)),
        (χ.LFunction 1) ^ (allowedResiduesCharSumInt 5 χ) =
      (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1) ^ (6 : ℤ) *
      (∏ χ ∈ charsMod72QuadThree, χ.LFunction 1) ^ (-3 : ℤ) *
      (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1) := by
    have hterm : ∀ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 5)),
        (χ.LFunction 1) ^ (allowedResiduesCharSumInt 5 χ) =
          ((if χ ∈ charsMod72TrivThree then χ.LFunction 1 else 1) ^ (6 : ℤ)) *
          ((if χ ∈ charsMod72QuadThree then χ.LFunction 1 else 1) ^ (-3 : ℤ)) *
          χ.LFunction 1 := fun χ hχ ↦ by
      have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      have hne : χ.LFunction 1 ≠ 0 := by
        rw [← DirichletCharacter.exp_eulerLogAtOne hχ1]; exact Complex.exp_ne_zero _
      by_cases h3 : charThreeFive χ = 1
      · have hm1 : χ ∈ charsMod72TrivThree := mem_charsMod72TrivThree.mpr ⟨hχ1, h3⟩
        have hm2 : χ ∈ charsMod72QuadThree := mem_charsMod72QuadThree.mpr ⟨hχ1, by rw [h3, one_pow]⟩
        simp only [allowedResiduesCharSumInt_five, h3, hm1, hm2, ↓reduceIte]
        norm_num [zpow_neg]; field_simp [hne]
      · by_cases hsq : charThreeFive χ ^ 2 = 1
        · have hm1 : χ ∉ charsMod72TrivThree := fun h ↦ h3 (mem_charsMod72TrivThree.mp h).2
          have hm2 : χ ∈ charsMod72QuadThree := mem_charsMod72QuadThree.mpr ⟨hχ1, hsq⟩
          simp only [allowedResiduesCharSumInt_five, h3, hsq, hm1, hm2, ↓reduceIte]
          norm_num [zpow_neg]; field_simp [hne]
        · have hm1 : χ ∉ charsMod72TrivThree := fun h ↦ h3 (mem_charsMod72TrivThree.mp h).2
          have hm2 : χ ∉ charsMod72QuadThree := fun h ↦ hsq (mem_charsMod72QuadThree.mp h).2
          simp only [allowedResiduesCharSumInt_five, h3, hsq, hm1, hm2, ↓reduceIte]; norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_zpow, Finset.prod_zpow, Finset.prod_ite, Finset.prod_ite,
      Finset.prod_const_one, Finset.prod_const_one, mul_one, mul_one,
      show (Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 5))).filter
        (· ∈ charsMod72TrivThree) = charsMod72TrivThree from by
          ext χ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_charsMod72TrivThree.mp h).1, h⟩⟩,
      show (Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 5))).filter
        (· ∈ charsMod72QuadThree) = charsMod72QuadThree from by
          ext χ; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_charsMod72QuadThree.mp h).1, h⟩⟩,
      show Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 5)) = charsMod72Nonprincipal from
        by ext χ; simp [mem_charsMod72Nonprincipal]]
  rw [htot, hprime, hchar] at hpow
  obtain ⟨⟨_, hi1⟩, ⟨_, hi2⟩, _, ⟨_, hi3⟩, _⟩ := prod_LFunction_one_pos_real_sets
  have hA : DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1 =
      ((eulerProdMod72RootOne ^ 24 : ℝ) : ℂ) := by
    have hreal : ((DirichletCharacter.residuePrimeCorrection (modulusQ 5)
        (allowedResidues 5) 1).re : ℂ) =
        DirichletCharacter.residuePrimeCorrection (modulusQ 5) (allowedResidues 5) 1 := by
      simpa using (DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 5)
        (σ := 1) (by norm_num)).symm
    rw [eulerProdMod72RootOne_pow_24_eq, hreal]
  have hre1 : ∏ χ ∈ charsMod72TrivThree, χ.LFunction 1 =
      (((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hi1])
  have hre2 : ∏ χ ∈ charsMod72QuadThree, χ.LFunction 1 =
      (((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hi2])
  have hre3 : ∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1 =
      (((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re : ℝ) : ℂ) :=
    Complex.ext rfl (by simp [hi3])
  rw [hA, hre1, hre2, hre3] at hpow
  have hre := congrArg Complex.re hpow; simp only [zpow_neg] at hre; norm_cast at hre
  rw [hre]; ring

/-- **Repaired Section 8 evaluation of $G_{\mathcal{B}_5}(1)$ (overlapping form)**:
with overlapping character sets and exponents $(1/4, -1/8, 1/24)$. -/
theorem residuePrimeCofactorOne_five_eq :
    DirichletCharacter.residuePrimeCofactorOne (modulusQ 5) (allowedResidues 5) =
      3 ^ (-(1 / 6 : ℝ)) *
        ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 4 : ℝ) *
        ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 8 : ℝ)) *
        ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
        eulerProdMod72RootOne := by
  obtain ⟨⟨hp1, _⟩, ⟨hp2, _⟩, _, ⟨hp3, _⟩, _⟩ := prod_LFunction_one_pos_real_sets
  have hG := DirichletCharacter.residuePrimeCofactorOne_pos (modulusQ 5) (allowedResidues 5)
  have hE := eulerProdMod72RootOne_pos
  refine (pow_left_inj₀ hG.le (by positivity) (by decide : 24 ≠ 0)).mp ?_
  rw [residuePrimeCofactorOne_five_pow_24]; simp only [mul_pow]
  rw [show (3 ^ (-(1 / 6 : ℝ))) ^ (24 : ℕ) = (3 : ℝ) ^ (-4 : ℤ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [zpow_neg, Real.rpow_neg],
    rpow_pow_24 hp1.le (a := 1 / 4) (n := 6) (by norm_num),
    show (((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 8 : ℝ))) ^ (24 : ℕ) =
      (((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ 3)⁻¹ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp2.le]; norm_num [Real.rpow_neg hp2.le],
    show (((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ)) ^ (24 : ℕ) =
      (∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp3.le]; norm_num]

/-- **Repaired Section 8 evaluation of $G_{\mathcal{B}_5}(1)$ (disjoint form)**:
over pairwise disjoint sets with exponents $(1/6, -1/12, 1/24)$. -/
theorem residuePrimeCofactorOne_five_disjoint_eq :
    DirichletCharacter.residuePrimeCofactorOne (modulusQ 5) (allowedResidues 5) =
      3 ^ (-(1 / 6 : ℝ)) *
        ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
        ((∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
        ((∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
        eulerProdMod72RootOne := by
  obtain ⟨⟨hp1, _⟩, _, ⟨hp2d, _⟩, _, ⟨hp3d, _⟩⟩ := prod_LFunction_one_pos_real_sets
  rw [residuePrimeCofactorOne_five_eq, prod_LFunction_re_nonprincipal_eq,
    prod_LFunction_re_quadThree_eq, Real.mul_rpow (mul_pos hp1 hp2d).le hp3d.le,
    Real.mul_rpow hp1.le hp2d.le, Real.mul_rpow hp1.le hp2d.le]
  set x1 := (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re
  set x2 := (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re
  have ha1 : x1 ^ (1 / 4 : ℝ) * x1 ^ (-(1 / 8 : ℝ)) * x1 ^ (1 / 24 : ℝ) = x1 ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_add hp1, ← Real.rpow_add hp1]; norm_num
  have ha2 : x2 ^ (-(1 / 8 : ℝ)) * x2 ^ (1 / 24 : ℝ) = x2 ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hp2d]; norm_num
  calc _ = 3 ^ (-(1 / 6 : ℝ)) * (x1 ^ (1 / 4 : ℝ) * x1 ^ (-(1 / 8 : ℝ)) * x1 ^ (1 / 24 : ℝ)) *
          (x2 ^ (-(1 / 8 : ℝ)) * x2 ^ (1 / 24 : ℝ)) *
          ((∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
          eulerProdMod72RootOne := by ring
    _ = _ := by rw [ha1, ha2]

private lemma three_mul_rpow_neg_one_sixth :
    (3 : ℝ) * (3 : ℝ) ^ (-(1 / 6 : ℝ)) = (3 : ℝ) ^ (5 / 6 : ℝ) := by
  have h := Real.rpow_add (by norm_num : (0 : ℝ) < 3) 1 (-(1 / 6 : ℝ))
  rw [Real.rpow_one] at h; norm_num at h; exact h.symm

/-- **Repaired `Theorem 1.4` for $q = 5$ (overlapping form)**: exact evaluation of $C_5$ with
overlapping character sets, exponents $(1/4, -1/8, 1/24)$, and `eulerProdMod72RootOne`. -/
theorem leadingConst_five_eq : leadingConst 5 =
    3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
      ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 4 : ℝ) *
      ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 8 : ℝ)) *
      ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
      eulerProdMod72RootOne := by
  rw [leadingConst_def, exponentBeta_five, residuePrimeCofactorOne_five_eq,
    ← three_mul_rpow_neg_one_sixth]; ring

/-- **Repaired `Theorem 1.4` for $q = 5$ (disjoint form)**: exact evaluation of $C_5$ with
pairwise disjoint character sets, exponents $(1/6, -1/12, 1/24)$, and `eulerProdMod72RootOne`. -/
theorem leadingConst_five_disjoint_eq : leadingConst 5 =
    3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
      ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
      ((∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
      ((∏ χ ∈ charsMod72NonQuadThree, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
      eulerProdMod72RootOne := by
  rw [leadingConst_def, exponentBeta_five, residuePrimeCofactorOne_five_disjoint_eq,
    ← three_mul_rpow_neg_one_sixth]; ring

/-! ### 5. Overlapping-exponent and combined printed eq. `(1.3)` counterexamples -/

/-- Printed overlapping-exponent character product $(1/6, -1/12, 1/24)$ combined with the repaired
Euler product `eulerProdMod72RootOne`. -/
noncomputable def printedOverlappingLeadingConstFive : ℝ :=
  3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
    ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
    ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
    ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) * eulerProdMod72RootOne

/-- Definitional unfolding of `printedOverlappingLeadingConstFive`. -/
theorem printedOverlappingLeadingConstFive_def : printedOverlappingLeadingConstFive =
    3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
      ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
      ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
      ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
      eulerProdMod72RootOne := by rfl

/-- Full printed eq. `(1.3)` expression for $C_5$, combining both the printed
overlapping exponents $(1/6, -1/12, 1/24)$ and `printedEulerProdMod72RootOne`. -/
noncomputable def printedLeadingConstFive : ℝ :=
  3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
    ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
    ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
    ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
    printedEulerProdMod72RootOne

/-- Definitional unfolding of `printedLeadingConstFive`. -/
theorem printedLeadingConstFive_def : printedLeadingConstFive =
    3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
      ((∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 6 : ℝ) *
      ((∏ χ ∈ charsMod72QuadThree, χ.LFunction 1).re) ^ (-(1 / 12 : ℝ)) *
      ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
      printedEulerProdMod72RootOne := by rfl

private lemma charThreeFive_changeLevel_quadChar24_eq_one_iff (a b c : Bool) :
    charThreeFive (DirichletCharacter.changeLevel twentyFour_dvd_Q5
        (quadChar24 a b c)) = 1 ↔ c = false := by
  constructor
  · intro h1; cases c
    · rfl
    · exfalso
      let u2 := Units.map (ZMod.ringEquivCongr pow_three_five_eq).symm.toMonoidHom
        (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 9))
      set w := (crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u2)
      set x : ZMod 24 := ZMod.castHom twentyFour_dvd_Q5 (ZMod 24) w.val
      have hx8 : ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8) x = 1 :=
        (RingHom.congr_fun (RingHom.ext_zmod ((ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8)).comp
          (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24))) (ZMod.castHom eight_dvd_Q5 (ZMod 8)))
          w.val).trans (castHom_8_crt_three u2)
      have hx3 : ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) x = 2 := by
        rw [castHom_3_crt_three u2]
        have hu2 : u2.val = (2 : ZMod _) := map_ofNat (ZMod.ringEquivCongr pow_three_five_eq).symm 2
        rw [hu2, map_ofNat]
      have hx17 : x = 17 := (by decide : ∀ y : ZMod 24,
        ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8) y = 1 →
        ZMod.castHom (by decide : 3 ∣ 24) (ZMod 3) y = 2 → y = 17) x hx8 hx3
      have heval := congrArg (fun η : DirichletCharacter ℂ _ ↦ η u2.val) h1
      rw [charThreeFive_def, charComponent_apply_unit, MulChar.one_apply_coe,
        DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        MulChar.coe_toUnitHom] at heval
      change quadChar24 a b true x = 1 at heval
      rw [hx17, show (17 : ZMod 24) = ((17 : ℕ) : ZMod 24) from rfl,
        quadChar24_apply_nat, quadChar24Sign_def] at heval; norm_num at heval
  · rintro rfl; ext u
    rw [charThreeFive_def, charComponent_apply_unit, MulChar.one_apply_coe,
      DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
      MulChar.coe_toUnitHom]
    set w := (crtUnitsEquiv 5).symm (Pi.mulSingle (⟨3, by decide⟩ : Nat.primesBelow 5) u)
    set x : ZMod 24 := ZMod.castHom twentyFour_dvd_Q5 (ZMod 24) w.val
    have hx_cop : Nat.Coprime x.val 24 := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact w.isUnit.map _
    have hx8 : x.val % 8 = 1 := by
      have hx8' : ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8) x = 1 :=
        (RingHom.congr_fun (RingHom.ext_zmod ((ZMod.castHom (by decide : 8 ∣ 24) (ZMod 8)).comp
          (ZMod.castHom twentyFour_dvd_Q5 (ZMod 24))) (ZMod.castHom eight_dvd_Q5 (ZMod 8)))
          w.val).trans (castHom_8_crt_three u)
      rwa [← ZMod.natCast_zmod_val x, map_natCast, ← Nat.cast_one (R := ZMod 8),
        ZMod.natCast_eq_natCast_iff] at hx8'
    have hx17 : x.val = 1 ∨ x.val = 17 := by
      have := x.val_lt
      have h9 : x.val ≠ 9 := fun h ↦ by rw [h] at hx_cop; exact absurd hx_cop (by decide)
      omega
    change quadChar24 a b false x = 1
    rw [← ZMod.natCast_zmod_val x, quadChar24_apply_nat, quadChar24Sign_def]
    rcases hx17 with h | h <;> simp [h]

private lemma LFunction_one_changeLevel_quadChar24 {a b c : Bool}
    (hne : a ≠ false ∨ b ≠ false ∨ c ≠ false) :
    (DirichletCharacter.changeLevel twentyFour_dvd_Q5 (quadChar24 a b c)).LFunction 1 =
      (quadChar24 a b c).LFunction 1 := by
  have hχ : quadChar24 a b c ≠ 1 := fun h ↦ by
    have ⟨_, _, _⟩ := (quadChar24_eq_one_iff a b c).mp h
    rcases hne with h' | h' | h' <;> exact h' (by assumption)
  have hcl := DirichletCharacter.LFunction_changeLevel twentyFour_dvd_Q5
    (quadChar24 a b c) (s := 1) (Or.inl hχ)
  have h2 : quadChar24 a b c (2 : ℕ) = 0 := by rw [quadChar24_apply_nat, quadChar24Sign_def]; simp
  have h3 : quadChar24 a b c (3 : ℕ) = 0 := by rw [quadChar24_apply_nat, quadChar24Sign_def]; simp
  rw [primeFactors_modulusQ_five, Finset.prod_pair (by decide), h2, h3] at hcl; simpa using hcl

private lemma prod_LFunction_re_trivThree_lt_margin :
    (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re <
      (19 / 20 : ℝ) * (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re := by
  classical
  let lift : Bool × Bool × Bool → DirichletCharacter ℂ (modulusQ 5) :=
    fun t ↦ DirichletCharacter.changeLevel twentyFour_dvd_Q5 (quadChar24 t.1 t.2.1 t.2.2)
  have hlift_inj : Function.Injective lift :=
    (DirichletCharacter.changeLevel_injective twentyFour_dvd_Q5).comp quadChar24_injective
  have hS1 : charsMod72TrivThree =
      Finset.image lift {(false, true, false), (true, false, false), (true, true, false)} := by
    ext χ; simp only [mem_charsMod72TrivThree, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h1, h3⟩ ↦ ?_, fun ⟨⟨a, b, c⟩, hm, hr⟩ ↦ ?_⟩
    · rcases (charThreeFive_sq_eq_one_iff_range χ).mp (by rw [h3, one_pow]) with ⟨ψ, rfl⟩
      obtain ⟨⟨a, b, c⟩, rfl⟩ := quadChar24_surjective ψ; dsimp only at h1 h3
      obtain rfl := (charThreeFive_changeLevel_quadChar24_eq_one_iff a b c).mp h3
      have hab : a ≠ false ∨ b ≠ false := by
        by_contra h; push Not at h
        exact h1 (by rw [h.1, h.2, (quadChar24_eq_one_iff _ _ _).mpr ⟨rfl, rfl, rfl⟩, map_one])
      refine ⟨(a, b, false), ?_, rfl⟩; cases a <;> cases b <;> simp_all
    · subst hr
      have hc : c = false := by rcases hm with h | h | h <;> cases h <;> rfl
      have hab : a ≠ false ∨ b ≠ false := by rcases hm with h | h | h <;> cases h <;> decide
      refine ⟨fun h ↦ ?_, (charThreeFive_changeLevel_quadChar24_eq_one_iff a b c).mpr hc⟩
      have ⟨_, _, _⟩ := (quadChar24_eq_one_iff a b c).mp
        ((DirichletCharacter.changeLevel_eq_one_iff twentyFour_dvd_Q5).mp h)
      rcases hab with h' | h' <;> exact h' (by assumption)
  have hS2d : charsMod72QuadThreeDisj = Finset.image lift
      {(false, false, true), (false, true, true), (true, false, true), (true, true, true)} := by
    ext χ; simp only [mem_charsMod72QuadThreeDisj, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨h3, hsq⟩ ↦ ?_, fun ⟨⟨a, b, c⟩, hm, hr⟩ ↦ ?_⟩
    · rcases (charThreeFive_sq_eq_one_iff_range χ).mp hsq with ⟨ψ, rfl⟩
      obtain ⟨⟨a, b, c⟩, rfl⟩ := quadChar24_surjective ψ; dsimp only at h3
      cases c
      · exact absurd ((charThreeFive_changeLevel_quadChar24_eq_one_iff a b false).mpr rfl) h3
      · refine ⟨(a, b, true), ?_, rfl⟩; cases a <;> cases b <;> simp
    · subst hr
      have hc : c = true := by rcases hm with h | h | h | h <;> cases h <;> rfl
      refine ⟨fun h ↦ ?_, (charThreeFive_sq_eq_one_iff_range _).mpr ⟨quadChar24 a b c, rfl⟩⟩
      have := (charThreeFive_changeLevel_quadChar24_eq_one_iff a b c).mp h
      rw [hc] at this; exact Bool.noConfusion this
  have hreal_quad (a b c : Bool) (hne : a ≠ false ∨ b ≠ false ∨ c ≠ false) :
      ((quadChar24 a b c).LFunction 1).im = 0 := by
    have hχ : quadChar24 a b c ≠ 1 := fun h ↦ by
      have ⟨_, _, _⟩ := (quadChar24_eq_one_iff a b c).mp h
      rcases hne with h' | h' | h' <;> exact h' (by assumption)
    have hinv : (quadChar24 a b c)⁻¹ = quadChar24 a b c := by
      ext u; rw [MulChar.inv_apply_eq_inv]
      have hu2 : u ^ 2 = 1 := by revert u; decide
      have hsq : (quadChar24 a b c (u : ZMod 24)) ^ 2 = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hu2, Units.val_one, map_one]
      rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
    simpa using (prod_LFunction_one_pos_real ({quadChar24 a b c} : Finset _) (by simp [hχ.symm])
      (fun ψ hψ ↦ by simp only [Finset.mem_singleton] at hψ ⊢; rw [hψ, hinv])).2
  have hP1 : (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re =
      ((quadChar24 false true false).LFunction 1).re *
        ((quadChar24 true false false).LFunction 1).re *
        ((quadChar24 true true false).LFunction 1).re := by
    rw [hS1, Finset.prod_image (fun _ _ _ _ h ↦ hlift_inj h), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton,
      LFunction_one_changeLevel_quadChar24 (by decide),
      LFunction_one_changeLevel_quadChar24 (by decide),
      LFunction_one_changeLevel_quadChar24 (by decide)]
    simp only [Complex.mul_re, Complex.mul_im, hreal_quad false true false (by decide),
      hreal_quad true false false (by decide), hreal_quad true true false (by decide)]; ring
  have hP2d : (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re =
      ((quadChar24 false false true).LFunction 1).re *
        ((quadChar24 false true true).LFunction 1).re *
        ((quadChar24 true false true).LFunction 1).re *
        ((quadChar24 true true true).LFunction 1).re := by
    rw [hS2d, Finset.prod_image (fun _ _ _ _ h ↦ hlift_inj h), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      LFunction_one_changeLevel_quadChar24 (by decide),
      LFunction_one_changeLevel_quadChar24 (by decide),
      LFunction_one_changeLevel_quadChar24 (by decide),
      LFunction_one_changeLevel_quadChar24 (by decide)]
    simp only [Complex.mul_re, Complex.mul_im, hreal_quad false false true (by decide),
      hreal_quad false true true (by decide), hreal_quad true false true (by decide),
      hreal_quad true true true (by decide)]; ring
  rw [hP1, hP2d]; exact quadChar24_mod24_ratio_lt

private lemma printedOverlapping_eq_leadingConst_mul :
    printedOverlappingLeadingConstFive = leadingConst 5 *
      (((∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re /
        (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 24 : ℝ)) := by
  obtain ⟨⟨hp1, _⟩, _, ⟨hp2d, _⟩, _, _⟩ := prod_LFunction_one_pos_real_sets
  rw [printedOverlappingLeadingConstFive_def, leadingConst_five_eq, prod_LFunction_re_quadThree_eq,
    Real.mul_rpow hp1.le hp2d.le, Real.mul_rpow hp1.le hp2d.le, Real.div_rpow hp2d.le hp1.le]
  set x1 := (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re
  set x2 := (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re
  rw [show x2 ^ (1 / 24 : ℝ) / x1 ^ (1 / 24 : ℝ) = x2 ^ (1 / 24 : ℝ) * x1 ^ (-(1 / 24 : ℝ)) by
    rw [div_eq_mul_inv, ← Real.rpow_neg hp1.le]]
  have ha1 : x1 ^ (1 / 4 : ℝ) * x1 ^ (-(1 / 8 : ℝ)) * x1 ^ (-(1 / 24 : ℝ)) =
      x1 ^ (1 / 6 : ℝ) * x1 ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hp1, ← Real.rpow_add hp1, ← Real.rpow_add hp1]; norm_num
  have ha2 : x2 ^ (-(1 / 8 : ℝ)) * x2 ^ (1 / 24 : ℝ) = x2 ^ (-(1 / 12 : ℝ)) := by
    rw [← Real.rpow_add hp2d]; norm_num
  calc _ = 3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
          (x1 ^ (1 / 6 : ℝ) * x1 ^ (-(1 / 12 : ℝ))) * x2 ^ (-(1 / 12 : ℝ)) *
          ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
          eulerProdMod72RootOne := by ring
    _ = 3 ^ (5 / 6 : ℝ) / (2 * Real.Gamma (1 / 6)) *
          (x1 ^ (1 / 4 : ℝ) * x1 ^ (-(1 / 8 : ℝ)) * x1 ^ (-(1 / 24 : ℝ))) *
          (x2 ^ (-(1 / 8 : ℝ)) * x2 ^ (1 / 24 : ℝ)) *
          ((∏ χ ∈ charsMod72Nonprincipal, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
          eulerProdMod72RootOne := by rw [← ha1, ← ha2]
    _ = _ := by ring

/-- **Isolated overlapping-exponent counterexample for $q = 5$**: the printed overlapping
character exponents $(1/6, -1/12, 1/24)$ multiplied by `eulerProdMod72RootOne` strictly exceed
`leadingConst 5`. -/
theorem leadingConst_five_lt_printedOverlapping :
    leadingConst 5 < printedOverlappingLeadingConstFive := by
  obtain ⟨⟨hp1, _⟩, _, _, _, _⟩ := prod_LFunction_one_pos_real_sets
  rw [printedOverlapping_eq_leadingConst_mul]
  have hratio : (1 : ℝ) < (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re /
      (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re := by
    rw [one_lt_div hp1]; linarith [prod_LFunction_re_trivThree_lt_margin]
  nlinarith [leadingConst_pos 5, Real.one_lt_rpow hratio (by norm_num : (0 : ℝ) < 1 / 24)]

/-- **Full printed eq. `(1.3)` counterexample**: combining BOTH the printed
overlapping exponents $(1/6, -1/12, 1/24)$ and the printed $+1/2$ Euler factor at
$p \equiv 41, 65 \pmod{72}$ still strictly exceeds `leadingConst 5`. -/
theorem leadingConst_five_lt_printedLeadingConstFive :
    leadingConst 5 < printedLeadingConstFive := by
  obtain ⟨⟨hp1, _⟩, _, ⟨hp2d, _⟩, _, _⟩ := prod_LFunction_one_pos_real_sets
  set R : ℝ := ((∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re /
      (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) ^ (1 / 24 : ℝ) *
    ∏' p : Nat.Primes, ratioFactor41_65 p
  have hfact : printedLeadingConstFive = leadingConst 5 * R := by
    have hstep : printedLeadingConstFive =
        printedOverlappingLeadingConstFive * ∏' p : Nat.Primes, ratioFactor41_65 p := by
      rw [printedLeadingConstFive_def, printedOverlappingLeadingConstFive_def,
        printedEulerProdMod72RootOne_eq_mul_ratio]; ring
    rw [hstep, printedOverlapping_eq_leadingConst_mul]; ring
  have hR_pos : 0 < R := mul_pos (Real.rpow_pos_of_pos (div_pos hp2d hp1) _)
    (lt_of_lt_of_le (by norm_num) tprod_ratioFactor41_65_bounds.1)
  have hR24 : 1 < R ^ 24 := by
    rw [show R ^ 24 = ((∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re /
        (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re) *
        (∏' p : Nat.Primes, ratioFactor41_65 p) ^ 24 by
      dsimp only [R]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hp2d hp1).le]
      norm_num]
    have hchar : (20 / 19 : ℝ) < (∏ χ ∈ charsMod72QuadThreeDisj, χ.LFunction 1).re /
        (∏ χ ∈ charsMod72TrivThree, χ.LFunction 1).re := by
      rw [div_lt_div_iff₀ (by norm_num) hp1]; linarith [prod_LFunction_re_trivThree_lt_margin]
    have heuler : (19 / 20 : ℝ) < (∏' p : Nat.Primes, ratioFactor41_65 p) ^ 24 :=
      lt_of_lt_of_le (by norm_num)
        (pow_le_pow_left₀ (by norm_num) tprod_ratioFactor41_65_bounds.1 24)
    linarith [mul_lt_mul'' hchar heuler (by norm_num) (by norm_num)]
  have hR_gt : 1 < R := by
    by_contra hle; push Not at hle; linarith [pow_le_one₀ hR_pos.le hle (n := 24)]
  rw [hfact]; nlinarith [leadingConst_pos 5]

end Papers.arxiv_2403_02548

end
