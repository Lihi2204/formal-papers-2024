module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Rajagopal, "The Proportion of
   Irreducible p-adic Polynomials", arXiv:2408.10534, https://arxiv.org/abs/2408.10534. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges
public import Papers.arxiv_2408_10534.PreliminaryBounds
public import Papers.arxiv_2408_10534.QuarticHenselClaims
public import Papers.arxiv_2408_10534.SlopeHalfAmbiguous
public import Papers.arxiv_2408_10534.SlopeHalfCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Irreducible Proportion of Slope-`-1/2` Traceless Quartics Over `ℤ_[p]`

This module formalizes `Lemma \ref{lemmaSlope0.5}` in Section 4 of `arXiv:2408.10534`:

* `Papers.arxiv_2408_10534.slopeHalfQuarticSet`: the set of traceless monic quartic
  coefficient tuples `c : Fin 3 → ℤ_[p]` (`X^4 + c 2 * X^2 + c 1 * X + c 0`) whose Newton
  polygon is the single segment from `(0, 2)` to `(4, 0)` (`p^2 ∣ c 0`, `¬ p^3 ∣ c 0`,
  `p^2 ∣ c 1`, `p ∣ c 2`).
* `Papers.arxiv_2408_10534.padicIntPiHaar_slopeHalfQuarticSet`: exact Haar measure
  `(p - 1) * p⁻¹ ^ 6` of `slopeHalfQuarticSet p`.
* `Papers.arxiv_2408_10534.padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet`:
  exact real Haar measure `(p - 1) * (p^2 + 3 * p + 1) / (2 * p^7 * (p + 1))` of the
  irreducible locus inside `slopeHalfQuarticSet p` for odd prime `p ≠ 2`.
* `Papers.arxiv_2408_10534.lemmaSlope0_5` and
  `Papers.arxiv_2408_10534.lemmaSlope0_5_alt`: conditional irreducible proportion
  `(p^2 + 3 * p + 1) / (2 * p * (p + 1)) = (p + 2) / (2 * (p + 1)) + 1 / (2 * p)`.

## Source correspondence

* `new.tex` (`\label{sectionquartics}`, `Lemma \ref{lemmaSlope0.5}`):
  `slopeHalfQuarticSet`, `padicIntPiHaar_slopeHalfQuarticSet`,
  `padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet`, `lemmaSlope0_5`,
  `lemmaSlope0_5_alt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

open SlopeHalfCounting

/-! ### 1. The Slope-`-1/2` Traceless Quartic Set and Its Haar Measure -/

section SlopeHalfSet

/-- Set of traceless quartic coefficient tuples `c : Fin 3 → ℤ_[p]` (`c 0 = c₀`, `c 1 = c₁`,
`c 2 = c₂`) whose Newton polygon is the single segment from `(0, 2)` to `(4, 0)`:
`p^2 ∣ c 0`, `¬ p^3 ∣ c 0`, `p^2 ∣ c 1`, and `p ∣ c 2`. -/
def slopeHalfQuarticSet (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  {c | ((p : ℤ_[p]) ^ 2 ∣ c 0 ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ c 0) ∧
    (p : ℤ_[p]) ^ 2 ∣ c 1 ∧ (p : ℤ_[p]) ∣ c 2}

@[simp]
theorem mem_slopeHalfQuarticSet {p : ℕ} [Fact p.Prime] {c : Fin 3 → ℤ_[p]} :
    c ∈ slopeHalfQuarticSet p ↔
      ((p : ℤ_[p]) ^ 2 ∣ c 0 ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ c 0) ∧
        (p : ℤ_[p]) ^ 2 ∣ c 1 ∧ (p : ℤ_[p]) ∣ c 2 :=
  Iff.rfl

private def slopeHalfBox (p : ℕ) [Fact p.Prime] (i : Fin 3) : Set ℤ_[p] :=
  match i with
  | ⟨0, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x}
  | ⟨1, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x}
  | ⟨2, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x}

private theorem slopeHalfQuarticSet_eq_pi (p : ℕ) [Fact p.Prime] :
    slopeHalfQuarticSet p = Set.univ.pi (slopeHalfBox p) := by
  ext c
  simp only [mem_slopeHalfQuarticSet, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, slopeHalfBox, pow_one, Set.mem_ofPred_eq]
  rfl

private theorem measurableSet_dvd_pow_padic (p k : ℕ) [Fact p.Prime] :
    MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  have heq : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = PadicInt.toZModPow k ⁻¹' {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [heq]
  exact measurableSet_toZModPow_preimage_singleton k 0

/-- `slopeHalfQuarticSet p` is Borel measurable in `Fin 3 → ℤ_[p]`. -/
theorem measurableSet_slopeHalfQuarticSet (p : ℕ) [Fact p.Prime] :
    MeasurableSet (slopeHalfQuarticSet p) := by
  rw [slopeHalfQuarticSet_eq_pi]
  refine MeasurableSet.univ_pi fun i ↦ ?_
  fin_cases i
  · exact (measurableSet_dvd_pow_padic p 2).diff (measurableSet_dvd_pow_padic p 3)
  · exact measurableSet_dvd_pow_padic p 2
  · exact measurableSet_dvd_pow_padic p 1

/-- Haar measure of `slopeHalfQuarticSet p` in `Fin 3 → ℤ_[p]`: `(p - 1) * p⁻¹ ^ 6`. -/
theorem padicIntPiHaar_slopeHalfQuarticSet (p : ℕ) [Fact p.Prime] :
    padicIntPiHaar p 3 (slopeHalfQuarticSet p) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 6 := by
  rw [slopeHalfQuarticSet_eq_pi, padicIntPiHaar_def, Measure.pi_pi,
    Fin.prod_univ_three]
  change padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x} =
    ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 6
  rw [padicIntHaar_exact_pow_dvd 2, padicIntHaar_dvd_pow 2, padicIntHaar_dvd_pow 1]
  ring

end SlopeHalfSet

/-! ### 2. Factorization and Hensel Reducibility Bridges on `Fin 3 → ℤ_[p]` -/

section FactorizationBridges

private noncomputable def redPi (p m : ℕ) [Fact p.Prime] (c : Fin 3 → ℤ_[p]) :
    Fin 3 → ZMod (p ^ m) :=
  fun i ↦ PadicInt.toZModPow m (c i)

private theorem measurableSet_redPi_preimage (p m : ℕ) [Fact p.Prime]
    (S : Finset (Fin 3 → ZMod (p ^ m))) :
    MeasurableSet (redPi p m ⁻¹' (S : Set (Fin 3 → ZMod (p ^ m)))) := by
  have hunion : redPi p m ⁻¹' (S : Set (Fin 3 → ZMod (p ^ m))) =
      ⋃ r ∈ S, {c : Fin 3 → ℤ_[p] | (fun i ↦ PadicInt.toZModPow m (c i)) = r} := by
    ext c
    simp only [Set.mem_preimage, Finset.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      exists_eq_right']
    rfl
  rw [hunion]
  exact Finset.measurableSet_biUnion S fun r _ ↦ measurableSet_cylinder m r

private theorem padicIntPiHaar_redPi_preimage (p m : ℕ) [Fact p.Prime]
    (S : Finset (Fin 3 → ZMod (p ^ m))) :
    padicIntPiHaar p 3 (redPi p m ⁻¹' (S : Set (Fin 3 → ZMod (p ^ m)))) =
      (S.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (3 * m) :=
  padicIntPiHaar_preimage_toZModPow m S

private theorem projPi_redPi {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    (c : Fin 3 → ℤ_[p]) :
    projPi h (redPi p n c) = redPi p m c := by
  ext i
  simp [projPi, redPi, ZMod.castHom_apply, PadicInt.cast_toZModPow m n h]

private theorem tracelessMonicOfCoeff_redPi {p m : ℕ} [Fact p.Prime]
    (c : Fin 3 → ℤ_[p]) :
    tracelessMonicOfCoeff 4 (redPi p m c) =
      (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow m) := by
  rw [map_tracelessMonicOfCoeff]
  rfl

private theorem dvd_padic_of_toZModPow_dvd {p m k : ℕ} [Fact p.Prime] (hk : k ≤ m)
    {x y : ℤ_[p]}
    (h : PadicInt.toZModPow m x = PadicInt.toZModPow m y)
    (hy : (p : ℤ_[p]) ^ k ∣ y) :
    (p : ℤ_[p]) ^ k ∣ x := by
  have hsub : (p : ℤ_[p]) ^ m ∣ (x - y) := by
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at h
    exact h
  simpa using dvd_add ((pow_dvd_pow (p : ℤ_[p]) hk).trans hsub) hy

private theorem not_dvd_padic_of_toZModPow_not_dvd {p m k : ℕ} [Fact p.Prime] (hk : k ≤ m)
    {x y : ℤ_[p]}
    (h : PadicInt.toZModPow m x = PadicInt.toZModPow m y)
    (hy : ¬ (p : ℤ_[p]) ^ k ∣ y) :
    ¬ (p : ℤ_[p]) ^ k ∣ x :=
  fun hx ↦ hy (dvd_padic_of_toZModPow_dvd hk h.symm hx)

private theorem not_irreducible_of_map_diffSq_case1 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin 3 → ℤ_[p]) {k : ℕ} {A B C' : ℤ_[p]}
    (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2))
    (hB : (p : ℤ_[p]) ^ k ∣ B) (hC : (p : ℤ_[p]) ^ k ∣ C')
    (hC_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 4)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 4))) :
    ¬ Irreducible (tracelessMonicOfCoeff 4 c) := by
  set β := A + C'
  set γ := A - C'
  have hfac : A ^ 2 - C' ^ 2 = β * γ := by dsimp only [β, γ]; ring
  have hβ : ¬ (p : ℤ_[p]) ∣ β := fun h ↦ hAC (hfac ▸ dvd_mul_of_dvd_left h γ)
  have hβγ_eq : β - γ = 2 * C' := by dsimp only [β, γ]; ring
  have hβγ_dvd : (p : ℤ_[p]) ^ k ∣ (β - γ) := by
    rw [hβγ_eq]
    exact dvd_mul_of_dvd_right hC 2
  have hβγ_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ) := by
    rw [hβγ_eq]
    intro hdvd
    exact hC_not ((isUnit_two_padicInt hp2).dvd_mul_left.mp hdvd)
  rw [← quarticDiffSqPoly_params p 0 A B C'] at hcongr
  exact claim3_case1 hp2 hβ hB hβγ_dvd hβγ_not (monic_tracelessMonicOfCoeff 4 c)
    (natDegree_tracelessMonicOfCoeff 4 c) hcongr

private theorem not_irreducible_of_map_diffSq_case2 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : Fin 3 → ℤ_[p]) {k : ℕ} {A B C' : ℤ_[p]}
    (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2))
    (hB : (p : ℤ_[p]) ^ k ∣ B) (hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B)
    (hC : (p : ℤ_[p]) ^ (k + 1) ∣ C')
    (hcongr : (tracelessMonicOfCoeff 4 c).map (PadicInt.toZModPow (2 * k + 5)) =
      (quarticDiffSqPoly p 0 A B C').map (PadicInt.toZModPow (2 * k + 5))) :
    ¬ Irreducible (tracelessMonicOfCoeff 4 c) := by
  set β := A + C'
  set γ := A - C'
  have hfac : A ^ 2 - C' ^ 2 = β * γ := by dsimp only [β, γ]; ring
  have hβ : ¬ (p : ℤ_[p]) ∣ β := fun h ↦ hAC (hfac ▸ dvd_mul_of_dvd_left h γ)
  have hβγ_eq : β - γ = 2 * C' := by dsimp only [β, γ]; ring
  have hβγ_dvd1 : (p : ℤ_[p]) ^ (k + 1) ∣ (β - γ) := by
    rw [hβγ_eq]
    exact dvd_mul_of_dvd_right hC 2
  rw [← quarticDiffSqPoly_params p 0 A B C'] at hcongr
  exact claim3_case2 hp2 hβ hB hβγ_dvd1 hB_not (monic_tracelessMonicOfCoeff 4 c)
    (natDegree_tracelessMonicOfCoeff 4 c) hcongr

private theorem exists_diffSq_of_not_irreducible_slopeHalf {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c : Fin 3 → ℤ_[p]} (hc : c ∈ slopeHalfQuarticSet p)
    (hred : ¬ Irreducible (tracelessMonicOfCoeff 4 c)) :
    ∃ A B C' : ℤ_[p],
      ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2) ∧
      tracelessMonicOfCoeff 4 c = quarticDiffSqPoly p 0 A B C' := by
  set f := tracelessMonicOfCoeff 4 c
  have hf_monic : f.Monic := monic_tracelessMonicOfCoeff 4 c
  have hf_deg : f.natDegree = 4 := natDegree_tracelessMonicOfCoeff 4 c
  have hf3 : f.coeff 3 = 0 := coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) c
  have hf2 : f.coeff 2 = c 2 := coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩
  have hf1 : f.coeff 1 = c 1 := coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨1, by decide⟩
  have hf0 : f.coeff 0 = c 0 := coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩
  obtain ⟨α, β, γ, hβ, hγ, hfac⟩ := quartic_slopeHalf_factorization hf_monic hf_deg hf3
    (hf0 ▸ hc.1.1) (hf0 ▸ hc.1.2) (hf1 ▸ hc.2.1) (hf2 ▸ hc.2.2) hred
  have hdq : f = quarticDoubleQuadPoly p 0 α β γ := by
    rw [hfac, quarticDoubleQuadPoly_def]
    simp only [add_zero]
  obtain ⟨A, B, C', hadd, hsub, _, hdiff⟩ := exists_quarticDiffSqPoly_params hp2 0 α β γ
  refine ⟨A, B, C', ?_, hdq.trans hdiff⟩
  have hprod : A ^ 2 - C' ^ 2 = β * γ := by rw [← hadd, ← hsub]; ring
  rw [hprod]
  intro hdvd
  rcases PadicInt.prime_p.dvd_or_dvd hdvd with h | h
  · exact hβ h
  · exact hγ h

private theorem inter_eq_sdiff_of_sdiff {α : Type*} {A B C : Set α} (h : A \ B = C) :
    B ∩ A = A \ C := by
  rw [← h]
  ext c
  simp only [Set.mem_inter_iff, Set.mem_sdiff]
  tauto

private theorem tracelessMonicOfCoeff_projPi_map {p m n : ℕ} [Fact p.Prime] (h : m ≤ n)
    {r : Fin 3 → ZMod (p ^ n)} {f : ℤ_[p][X]}
    (hpoly : tracelessMonicOfCoeff 4 r = f.map (PadicInt.toZModPow n)) :
    tracelessMonicOfCoeff 4 (projPi h r) = f.map (PadicInt.toZModPow m) := by
  choose d hd using fun i : Fin 3 ↦ ZMod.ringHom_surjective (PadicInt.toZModPow n) (r i)
  have hrd : redPi p n d = r := funext hd
  rw [← hrd, projPi_redPi, tracelessMonicOfCoeff_redPi]
  rw [← hrd, tracelessMonicOfCoeff_redPi] at hpoly
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map,
    ← Polynomial.map_map, hpoly]

private theorem slopeHalf_c0_c1_of_toZModPow {p m : ℕ} [Fact p.Prime] (hm : 3 ≤ m)
    (c : Fin 3 → ℤ_[p]) {A B C' : ℤ_[p]} (hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2))
    (h0 : PadicInt.toZModPow m (c 0) =
      PadicInt.toZModPow m ((p : ℤ_[p]) ^ 2 * (A ^ 2 - C' ^ 2)))
    (h1 : PadicInt.toZModPow m (c 1) =
      PadicInt.toZModPow m (-2 * (p : ℤ_[p]) ^ 2 * B * C')) :
    (p : ℤ_[p]) ^ 2 ∣ c 0 ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ c 0 ∧ (p : ℤ_[p]) ^ 2 ∣ c 1 := by
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨dvd_padic_of_toZModPow_dvd (by omega : 2 ≤ m) h0 (dvd_mul_right _ _), ?_, ?_⟩
  · refine not_dvd_padic_of_toZModPow_not_dvd hm h0 ?_
    rintro ⟨v, hv⟩
    apply hAC
    rw [show (p : ℤ_[p]) ^ 3 = (p : ℤ_[p]) ^ 2 * p by ring, mul_assoc] at hv
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero 2 hp0) hv⟩
  · refine dvd_padic_of_toZModPow_dvd (by omega : 2 ≤ m) h1 ?_
    rw [show -2 * (p : ℤ_[p]) ^ 2 * B * C' = (p : ℤ_[p]) ^ 2 * (-2 * B * C') by ring]
    exact dvd_mul_right _ _

private theorem not_dvd_A_of_mem_nonzeroSlopePart {p : ℕ} [Fact p.Prime]
    {c : Fin 3 → ℤ_[p]} (hc : ¬ (p : ℤ_[p]) ^ 2 ∣ c 2) {A B C' : ℤ_[p]}
    (hpoly : tracelessMonicOfCoeff 4 c = quarticDiffSqPoly p 0 A B C') :
    ¬ (p : ℤ_[p]) ∣ A := by
  rintro ⟨a₁, rfl⟩
  apply hc
  have hc2 : (tracelessMonicOfCoeff 4 c).coeff 2 = c 2 :=
    coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩
  rw [hpoly, (coeff_quarticDiffSqPoly_zero ((p : ℤ_[p]) * a₁) B C').1] at hc2
  change (p : ℤ_[p]) ^ 2 ∣ c 2
  rw [← hc2, show 2 * (p : ℤ_[p]) * ((p : ℤ_[p]) * a₁) - (p : ℤ_[p]) ^ 2 * B ^ 2 =
    (p : ℤ_[p]) ^ 2 * (2 * a₁ - B ^ 2) by ring]
  exact dvd_mul_right _ _

private theorem not_dvd_sq_sub_of_dvd {p : ℕ} [Fact p.Prime] {A C' : ℤ_[p]}
    (hA : ¬ (p : ℤ_[p]) ∣ A) (hC' : (p : ℤ_[p]) ∣ C') :
    ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2) := by
  intro hdvd
  apply hA
  have hC'_sq : (p : ℤ_[p]) ∣ C' ^ 2 := dvd_pow hC' two_ne_zero
  have hA_sq : (p : ℤ_[p]) ∣ A ^ 2 := by simpa using dvd_add hdvd hC'_sq
  exact PadicInt.prime_p.dvd_of_dvd_pow hA_sq

private theorem map_toZModPow_of_le {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    {f g : ℤ_[p][X]}
    (hcongr : f.map (PadicInt.toZModPow n) = g.map (PadicInt.toZModPow n)) :
    f.map (PadicInt.toZModPow m) = g.map (PadicInt.toZModPow m) := by
  rw [← PadicInt.zmod_cast_comp_toZModPow m n h, ← Polynomial.map_map, ← Polynomial.map_map,
    hcongr]

private theorem nat_half_sub_one_real {p t : ℕ} [Fact p.Prime] (ht : p - 1 = 2 * t) :
    (t : ℝ) = ((p : ℝ) - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hcast : ((p - 1 : ℕ) : ℝ) = (2 : ℝ) * (t : ℝ) := by exact_mod_cast ht
  rw [Nat.cast_pred hp.pos] at hcast
  linarith

end FactorizationBridges

/-! ### 3. Splitting Into `zeroSlopePart` and `nonzeroSlopePart` -/

section ZeroAndNonzeroSlopeParts

private def zeroSlopePart (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  slopeHalfQuarticSet p ∩ {c | (p : ℤ_[p]) ^ 2 ∣ c 2}

private def nonzeroSlopePart (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  slopeHalfQuarticSet p \ {c | (p : ℤ_[p]) ^ 2 ∣ c 2}

private theorem measurableSet_zeroSlopePart (p : ℕ) [Fact p.Prime] :
    MeasurableSet (zeroSlopePart p) := by
  refine (measurableSet_slopeHalfQuarticSet p).inter ?_
  have heq : {c : Fin 3 → ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ c 2} =
      (fun c : Fin 3 → ℤ_[p] ↦ c 2) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} := rfl
  rw [heq]
  exact (measurableSet_dvd_pow_padic p 2).preimage (continuous_apply 2).measurable

private theorem measurableSet_nonzeroSlopePart (p : ℕ) [Fact p.Prime] :
    MeasurableSet (nonzeroSlopePart p) := by
  refine (measurableSet_slopeHalfQuarticSet p).diff ?_
  have heq : {c : Fin 3 → ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ c 2} =
      (fun c : Fin 3 → ℤ_[p] ↦ c 2) ⁻¹' {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} := rfl
  rw [heq]
  exact (measurableSet_dvd_pow_padic p 2).preimage (continuous_apply 2).measurable

private theorem slopeHalfQuarticSet_eq_zero_union_nonzero (p : ℕ) [Fact p.Prime] :
    slopeHalfQuarticSet p = zeroSlopePart p ∪ nonzeroSlopePart p := by
  ext c
  simp only [zeroSlopePart, nonzeroSlopePart, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  tauto

private theorem disjoint_zeroSlopePart_nonzeroSlopePart (p : ℕ) [Fact p.Prime] :
    Disjoint (zeroSlopePart p) (nonzeroSlopePart p) := by
  rw [Set.disjoint_left]
  intro c hc0 hc1
  exact hc1.2 hc0.2

private def zeroSlopeBox (p : ℕ) [Fact p.Prime] (i : Fin 3) : Set ℤ_[p] :=
  match i with
  | ⟨0, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x}
  | ⟨1, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x}
  | ⟨2, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x}

private theorem zeroSlopePart_eq_pi (p : ℕ) [Fact p.Prime] :
    zeroSlopePart p = Set.univ.pi (zeroSlopeBox p) := by
  ext c
  simp only [zeroSlopePart, Set.mem_inter_iff, mem_slopeHalfQuarticSet, Set.mem_univ_pi,
    Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, zeroSlopeBox, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, h1, _⟩, h2⟩
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, h1, (dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans h2⟩, h2⟩

private theorem padicIntPiHaar_zeroSlopePart (p : ℕ) [Fact p.Prime] :
    padicIntPiHaar p 3 (zeroSlopePart p) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 7 := by
  rw [zeroSlopePart_eq_pi, padicIntPiHaar_def, Measure.pi_pi, Fin.prod_univ_three]
  change padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} =
    ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ 7
  rw [padicIntHaar_exact_pow_dvd 2, padicIntHaar_dvd_pow 2]
  ring

private def nonzeroSlopeBox (p : ℕ) [Fact p.Prime] (i : Fin 3) : Set ℤ_[p] :=
  match i with
  | ⟨0, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x}
  | ⟨1, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x}
  | ⟨2, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ x}

private theorem nonzeroSlopePart_eq_pi (p : ℕ) [Fact p.Prime] :
    nonzeroSlopePart p = Set.univ.pi (nonzeroSlopeBox p) := by
  ext c
  simp only [nonzeroSlopePart, Set.mem_sdiff, mem_slopeHalfQuarticSet, Set.mem_univ_pi,
    Fin.forall_fin_succ, Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    IsEmpty.forall_iff, and_true, nonzeroSlopeBox, pow_one, Set.mem_ofPred_eq]
  tauto

private theorem padicIntPiHaar_nonzeroSlopePart (p : ℕ) [Fact p.Prime] :
    padicIntPiHaar p 3 (nonzeroSlopePart p) =
      ((p - 1 : ℕ) : ℝ≥0∞) ^ 2 * (p : ℝ≥0∞)⁻¹ ^ 7 := by
  rw [nonzeroSlopePart_eq_pi, padicIntPiHaar_def, Measure.pi_pi, Fin.prod_univ_three]
  change padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 3 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 2 ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ 1 ∣ x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ x} =
    ((p - 1 : ℕ) : ℝ≥0∞) ^ 2 * (p : ℝ≥0∞)⁻¹ ^ 7
  rw [padicIntHaar_exact_pow_dvd 2, padicIntHaar_dvd_pow 2, padicIntHaar_exact_pow_dvd 1]
  ring

private noncomputable def zeroSlopeRedFinset (p : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ 3)) :=
  case1Finset p 0 1 (fun _ ↦ {0})

private noncomputable def zeroSlopeRedSet (p : ℕ) [Fact p.Prime] :
    Set (Fin 3 → ℤ_[p]) :=
  redPi p 3 ⁻¹' (zeroSlopeRedFinset p : Set (Fin 3 → ZMod (p ^ 3)))

private theorem zeroSlopeRedSet_subset (p : ℕ) [Fact p.Prime] :
    zeroSlopeRedSet p ⊆ zeroSlopePart p := by
  intro c hc
  rw [zeroSlopeRedSet, Set.mem_preimage, Finset.mem_coe, zeroSlopeRedFinset,
    mem_case1Finset_iff (by decide : 1 ≤ 1) _ (fun _ _ _ ↦ rfl)] at hc
  obtain ⟨A, b, c', hc'_not, hA0, hpoly⟩ := hc
  simp only [pow_zero, one_mul] at hpoly
  rw [Finset.mem_singleton, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, pow_one] at hA0
  rw [tracelessMonicOfCoeff_redPi, tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hpoly
  obtain ⟨h0, h1, h2⟩ := hpoly
  have hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - c' ^ 2) := by
    intro hdvd
    apply hc'_not
    have hA_sq : (p : ℤ_[p]) ∣ A ^ 2 := dvd_pow hA0 two_ne_zero
    have hc'_sq : (p : ℤ_[p]) ∣ c' ^ 2 := by simpa using dvd_sub hA_sq hdvd
    exact PadicInt.prime_p.dvd_of_dvd_pow hc'_sq
  obtain ⟨hc0_dvd, hc0_not, hc1_dvd⟩ := slopeHalf_c0_c1_of_toZModPow le_rfl c hAC h0 h1
  have hc2_dvd : (p : ℤ_[p]) ^ 2 ∣ c 2 := by
    refine dvd_padic_of_toZModPow_dvd (by decide : 2 ≤ 3) h2 ?_
    obtain ⟨a₁, rfl⟩ := hA0
    rw [show 2 * (p : ℤ_[p]) * ((p : ℤ_[p]) * a₁) - (p : ℤ_[p]) ^ 2 * b ^ 2 =
      (p : ℤ_[p]) ^ 2 * (2 * a₁ - b ^ 2) by ring]
    exact dvd_mul_right _ _
  exact ⟨⟨⟨hc0_dvd, hc0_not⟩, hc1_dvd, (dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans hc2_dvd⟩,
    hc2_dvd⟩

private theorem zeroSlopePart_diff_irr_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    zeroSlopePart p \ tracelessIrreducibleMonicSet p 4 = zeroSlopeRedSet p := by
  ext c
  rw [Set.mem_sdiff, mem_tracelessIrreducibleMonicSet]
  constructor
  · rintro ⟨hc0, hred⟩
    obtain ⟨A, B, C', hAC, hpoly⟩ :=
      exists_diffSq_of_not_irreducible_slopeHalf hp2 hc0.1 hred
    have hA_dvd : (p : ℤ_[p]) ∣ A := by
      have hc2 : (tracelessMonicOfCoeff 4 c).coeff 2 = c 2 :=
        coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩
      rw [hpoly, (coeff_quarticDiffSqPoly_zero A B C').1] at hc2
      have hdvd : (p : ℤ_[p]) ^ 2 ∣ 2 * (p : ℤ_[p]) * (A - 0) := by
        have hsum := dvd_add hc0.2 (dvd_mul_right ((p : ℤ_[p]) ^ 2) (B ^ 2))
        simpa [← hc2] using hsum
      exact pow_one (p : ℤ_[p]) ▸ by simpa using pow_2k_add_dvd_sub_padic hp2 1 hdvd
    have hC'_not : ¬ (p : ℤ_[p]) ∣ C' := by
      intro hC'
      exact hAC (dvd_sub (dvd_pow hA_dvd two_ne_zero) (dvd_pow hC' two_ne_zero))
    have hA1 : PadicInt.toZModPow 1 A ∈ ({0} : Finset (ZMod (p ^ 1))) := by
      rw [Finset.mem_singleton, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton, pow_one]
      exact hA_dvd
    rw [zeroSlopeRedSet, Set.mem_preimage, Finset.mem_coe, zeroSlopeRedFinset,
      mem_case1Finset_iff (by decide : 1 ≤ 1) _ (fun _ _ _ ↦ rfl)]
    refine ⟨A, B, C', hC'_not, hA1, ?_⟩
    rw [tracelessMonicOfCoeff_redPi, hpoly]
    simp only [pow_zero, one_mul]
  · intro hc_red
    refine ⟨zeroSlopeRedSet_subset p hc_red, ?_⟩
    rw [zeroSlopeRedSet, Set.mem_preimage, Finset.mem_coe, zeroSlopeRedFinset] at hc_red
    have hproj : projPi (by decide : 3 ≤ 4) (redPi p 4 c) ∈
        case1Finset p 0 1 (fun _ ↦ {0}) := by
      rw [projPi_redPi]
      exact hc_red
    have hmem4 : redPi p 4 c ∈ case1Finset p 0 2 (fun _ ↦ {0}) := by
      refine mem_of_projPi_mem_of_card (by decide : 3 ≤ 4) _ _ (fun r hr ↦ ?_)
        (card_case1Finset_two_eq_cube_mul_one hp2 _ fun _ _ ↦ Finset.card_singleton 0) hproj
      rw [mem_case1Finset_iff (by decide : 1 ≤ 2) _ (fun _ _ _ ↦ rfl)] at hr
      rw [mem_case1Finset_iff (by decide : 1 ≤ 1) _ (fun _ _ _ ↦ rfl)]
      obtain ⟨A, b, c', hc'_not, hA1, hpoly⟩ := hr
      exact ⟨A, b, c', hc'_not, hA1, tracelessMonicOfCoeff_projPi_map (by decide) hpoly⟩
    rw [mem_case1Finset_iff (by decide : 1 ≤ 2) _ (fun _ _ _ ↦ rfl)] at hmem4
    obtain ⟨A, b, c', hc'_not, hA1, hpoly⟩ := hmem4
    rw [Finset.mem_singleton, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton, pow_one] at hA1
    have hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - c' ^ 2) := by
      intro hdvd
      apply hc'_not
      have hA_sq : (p : ℤ_[p]) ∣ A ^ 2 := dvd_pow hA1 two_ne_zero
      have hc'_sq : (p : ℤ_[p]) ∣ c' ^ 2 := by simpa using dvd_sub hA_sq hdvd
      exact PadicInt.prime_p.dvd_of_dvd_pow hc'_sq
    rw [tracelessMonicOfCoeff_redPi] at hpoly
    simp only [pow_zero, one_mul] at hpoly
    have hc'_not1 : ¬ (p : ℤ_[p]) ^ (0 + 1) ∣ c' := by simpa using hc'_not
    exact not_irreducible_of_map_diffSq_case1 hp2 c (k := 0) hAC (by simp) (by simp) hc'_not1
      hpoly

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_zeroSlopePart
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ zeroSlopePart p)).toReal =
      ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 7) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter := inter_eq_sdiff_of_sdiff (zeroSlopePart_diff_irr_eq hp2)
  rw [hinter, measure_sdiff (zeroSlopeRedSet_subset p)
    (measurableSet_redPi_preimage p 3 _).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (zeroSlopeRedSet_subset p)) (measure_ne_top _ _),
    padicIntPiHaar_zeroSlopePart, zeroSlopeRedSet, padicIntPiHaar_redPi_preimage,
    zeroSlopeRedFinset, card_case1Finset hp2 (Or.inl rfl) _ (fun _ _ ↦ Finset.card_singleton 0),
    card_case1QuadImage_one hp2]
  obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
  have h1 : p * (p - 1) / 2 = p * t := by
    rw [ht, show p * (2 * t) = 2 * (p * t) by ring, Nat.mul_div_cancel_left _ two_pos]
  rw [h1, show 2 * 0 + 1 = 1 by decide, pow_one, mul_one,
    show p * t * p = p ^ 2 * t by ring]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Nat.cast_mul, Nat.cast_pow, inv_pow]
  rw [Nat.cast_pred hp.pos, nat_half_sub_one_real ht]
  field_simp [hp_pos.ne']
  ring

end ZeroAndNonzeroSlopeParts

/-! ### 4. Ambiguous Locus, Annulus Decomposition, and Case 1 / Case 2 Counting -/

section NonzeroSlopeAnnuli

private theorem ambigSlopeSet_eq_redPi_preimage {p j : ℕ} [Fact p.Prime] (hj : 2 ≤ j) :
    ambigSlopeSet p j =
      redPi p j ⁻¹' (ambigSlopeFinset p j : Set (Fin 3 → ZMod (p ^ j))) := by
  ext c
  rw [Set.mem_preimage, Finset.mem_coe, mem_ambigSlopeFinset_iff hj, tracelessMonicOfCoeff_redPi]
  rfl

private theorem measurableSet_ambigSlopeSet {p j : ℕ} [Fact p.Prime] (hj : 2 ≤ j) :
    MeasurableSet (ambigSlopeSet p j) := by
  rw [ambigSlopeSet_eq_redPi_preimage hj]
  exact measurableSet_redPi_preimage p j _

private theorem padicIntPiHaar_ambigSlopeSet {p j : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hj : 2 ≤ j) :
    padicIntPiHaar p 3 (ambigSlopeSet p j) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (2 * j + 2) := by
  have hp : p.Prime := Fact.out
  have hpinv : (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hp.ne_zero) (ENNReal.natCast_ne_top p)
  rw [ambigSlopeSet_eq_redPi_preimage hj, padicIntPiHaar_redPi_preimage,
    card_ambigSlopeFinset hp2 hj, Nat.cast_mul, Nat.cast_pow]
  have h3j : 3 * j = (j - 2) + (2 * j + 2) := by omega
  calc ((p : ℝ≥0∞) ^ (j - 2) * ((p - 1 : ℕ) : ℝ≥0∞)) * (p : ℝ≥0∞)⁻¹ ^ (3 * j)
      = ((p - 1 : ℕ) : ℝ≥0∞) *
          (((p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹) ^ (j - 2) * (p : ℝ≥0∞)⁻¹ ^ (2 * j + 2)) := by
        rw [h3j, pow_add, mul_pow]
        ring
    _ = ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (2 * j + 2) := by
        rw [hpinv, one_pow, one_mul]

private theorem ambigSlopeSet_subset_nonzeroSlopePart {p j : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hj : 3 ≤ j) :
    ambigSlopeSet p j ⊆ nonzeroSlopePart p := by
  refine (ambigSlopeSet_antitone hj).trans ?_
  rintro c ⟨A, hA, hpoly⟩
  rw [tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hpoly
  obtain ⟨h0, h1, h2⟩ := hpoly
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, mul_zero]
    at h2
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - (0 : ℤ_[p]) ^ 2) := by
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] using
      fun h ↦ hA (PadicInt.prime_p.dvd_of_dvd_pow h)
  obtain ⟨hc0_dvd, hc0_not, hc1_dvd⟩ := slopeHalf_c0_c1_of_toZModPow le_rfl c hAC h0 h1
  have hc2_dvd : (p : ℤ_[p]) ∣ c 2 := by
    have hdvd : (p : ℤ_[p]) ^ 1 ∣ c 2 := by
      refine dvd_padic_of_toZModPow_dvd (by decide : 1 ≤ 3) h2 ?_
      rw [show 2 * (p : ℤ_[p]) * A = (p : ℤ_[p]) ^ 1 * (2 * A) by ring]
      exact dvd_mul_right _ _
    simpa using hdvd
  have hc2_not : ¬ (p : ℤ_[p]) ^ 2 ∣ c 2 := by
    refine not_dvd_padic_of_toZModPow_not_dvd (by decide : 2 ≤ 3) h2 ?_
    rintro ⟨v, hv⟩
    apply hA
    rw [show 2 * (p : ℤ_[p]) * A = (p : ℤ_[p]) * (2 * A) by ring, sq, mul_assoc] at hv
    exact (isUnit_two_padicInt hp2).dvd_mul_left.mp ⟨v, mul_left_cancel₀ hp0 hv⟩
  exact ⟨⟨⟨hc0_dvd, hc0_not⟩, hc1_dvd, hc2_dvd⟩, hc2_not⟩

private def annulusSeq (p : ℕ) [Fact p.Prime] : ℕ → Set (Fin 3 → ℤ_[p])
  | 0 => nonzeroSlopePart p
  | k + 1 => ambigSlopeSet p (k + 3)

private theorem measurableSet_annulusSeq (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MeasurableSet (annulusSeq p n) := by
  cases n with
  | zero => exact measurableSet_nonzeroSlopePart p
  | succ k => exact measurableSet_ambigSlopeSet (by omega : 2 ≤ k + 3)

private theorem annulusSeq_antitone {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Antitone (annulusSeq p) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  cases n with
  | zero => exact ambigSlopeSet_subset_nonzeroSlopePart hp2 le_rfl
  | succ k => exact ambigSlopeSet_antitone (by omega : k + 3 ≤ k + 4)

private def annulusSet (p : ℕ) [Fact p.Prime] (n : ℕ) : Set (Fin 3 → ℤ_[p]) :=
  annulusSeq p n \ annulusSeq p (n + 1)

private theorem measurableSet_annulusSet (p : ℕ) [Fact p.Prime] (n : ℕ) :
    MeasurableSet (annulusSet p n) :=
  (measurableSet_annulusSeq p n).diff (measurableSet_annulusSeq p (n + 1))

private theorem annulusSet_subset_nonzeroSlopePart {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n : ℕ) :
    annulusSet p n ⊆ nonzeroSlopePart p :=
  Set.sdiff_subset.trans (annulusSeq_antitone hp2 (Nat.zero_le n))

private theorem pairwiseDisjoint_annulusSet {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Pairwise (fun m n ↦ Disjoint (annulusSet p m) (annulusSet p n)) := by
  intro m n hne
  wlog hmn : m < n
  · exact (this hp2 hne.symm (lt_of_le_of_ne (not_lt.mp hmn) hne.symm)).symm
  rw [Set.disjoint_left]
  intro c hm hn
  exact hm.2 (annulusSeq_antitone hp2 (Nat.succ_le_of_lt hmn) hn.1)

private theorem not_forall_mem_annulusSeq_of_irreducible {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {c : Fin 3 → ℤ_[p]} (hc : c ∈ nonzeroSlopePart p)
    (hirr : Irreducible (tracelessMonicOfCoeff 4 c)) :
    ¬ ∀ n : ℕ, c ∈ annulusSeq p n := by
  intro hall
  have hc1_zero : c 1 = 0 := by
    refine eq_zero_of_forall_pow_dvd_padic fun j ↦ ?_
    obtain ⟨A, _, hpoly⟩ := hall (j + 1)
    rw [tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hpoly
    have h1 := hpoly.2.1
    simp only [mul_zero] at h1
    have hdvd : (p : ℤ_[p]) ^ (j + 3) ∣ c 1 := by
      rw [← sub_zero (c 1), ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
        RingHom.mem_ker, map_sub, sub_eq_zero]
      exact h1
    exact (pow_dvd_pow (p : ℤ_[p]) (by omega : j ≤ j + 3)).trans hdvd
  have hdisc_zero : 4 * c 0 - c 2 ^ 2 = 0 := by
    refine eq_zero_of_forall_pow_dvd_padic fun j ↦ ?_
    obtain ⟨A, _, hpoly⟩ := hall (j + 1)
    rw [tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hpoly
    obtain ⟨h0, _, h2⟩ := hpoly
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      at h0 h2
    have hcongr : PadicInt.toZModPow (j + 3) (4 * c 0 - c 2 ^ 2) = 0 := by
      rw [map_sub, map_mul, map_pow, h0, h2, ← map_pow, ← map_mul, ← map_sub]
      have hid : 4 * ((p : ℤ_[p]) ^ 2 * A ^ 2) - (2 * (p : ℤ_[p]) * A) ^ 2 = 0 := by ring
      rw [hid, map_zero]
    have hdvd : (p : ℤ_[p]) ^ (j + 3) ∣ (4 * c 0 - c 2 ^ 2) := by
      rwa [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hcongr
    exact (pow_dvd_pow (p : ℤ_[p]) (by omega : j ≤ j + 3)).trans hdvd
  obtain ⟨u, hu⟩ := hc.1.2.2
  set A : ℤ_[p] := u * Ring.inverse (2 : ℤ_[p])
  have h2_inv : 2 * Ring.inverse (2 : ℤ_[p]) = 1 :=
    mul_comm (Ring.inverse (2 : ℤ_[p])) 2 ▸
      Ring.inverse_mul_cancel (2 : ℤ_[p]) (isUnit_two_padicInt hp2)
  have hc2_eq : c 2 = 2 * (p : ℤ_[p]) * A := by
    dsimp only [A]
    calc c 2 = (p : ℤ_[p]) * u := hu
      _ = (p : ℤ_[p]) * (u * (2 * Ring.inverse (2 : ℤ_[p]))) := by rw [h2_inv, mul_one]
      _ = 2 * (p : ℤ_[p]) * (u * Ring.inverse (2 : ℤ_[p])) := by ring
  have hc0_eq : c 0 = (p : ℤ_[p]) ^ 2 * A ^ 2 := by
    have h4 : 4 * c 0 = 4 * ((p : ℤ_[p]) ^ 2 * A ^ 2) := by
      calc 4 * c 0 = c 2 ^ 2 := sub_eq_zero.mp hdisc_zero
        _ = (2 * (p : ℤ_[p]) * A) ^ 2 := by rw [hc2_eq]
        _ = 4 * ((p : ℤ_[p]) ^ 2 * A ^ 2) := by ring
    have h4_unit : IsUnit (4 : ℤ_[p]) := by
      rw [show (4 : ℤ_[p]) = 2 * 2 by ring]
      exact (isUnit_two_padicInt hp2).mul (isUnit_two_padicInt hp2)
    exact h4_unit.mul_left_cancel h4
  have hfac : tracelessMonicOfCoeff 4 c =
      (X ^ 2 + C ((p : ℤ_[p]) * A)) * (X ^ 2 + C ((p : ℤ_[p]) * A)) := by
    have hsq : (X ^ 2 + C ((p : ℤ_[p]) * A)) * (X ^ 2 + C ((p : ℤ_[p]) * A)) =
        quarticDiffSqPoly p 0 A 0 0 := by
      simpa [quarticDoubleQuadPoly_def] using quarticDiffSqPoly_params p 0 A 0 0
    rw [hsq]
    ext n
    rcases lt_or_ge n 3 with hn3 | hn3
    · interval_cases n
      · rw [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩,
          (coeff_quarticDiffSqPoly_zero A 0 0).2.2]
        simp [hc0_eq]
      · rw [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨1, by decide⟩,
          (coeff_quarticDiffSqPoly_zero A 0 0).2.1]
        simp [hc1_zero]
      · rw [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩,
          (coeff_quarticDiffSqPoly_zero A 0 0).1]
        simp [hc2_eq]
    · rw [coeff_tracelessMonicOfCoeff_four_ge_three c hn3,
        coeff_quarticDiffSqPoly_ge_three 0 A 0 0 hn3]
  have hdeg2 : (X ^ 2 + C ((p : ℤ_[p]) * A)).natDegree = 2 := natDegree_X_pow_add_C
  have hnot_unit : ¬ IsUnit (X ^ 2 + C ((p : ℤ_[p]) * A)) := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
  · exact hnot_unit hu1
  · exact hnot_unit hu2

private theorem tracelessIrreducibleMonicSet_inter_nonzeroSlopePart_eq_iUnion
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p =
      ⋃ n : ℕ, (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p n) := by
  ext c
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨hirr_mem, hc_nz⟩
    have hirr : Irreducible (tracelessMonicOfCoeff 4 c) :=
      mem_tracelessIrreducibleMonicSet.mp hirr_mem
    classical
    have hex : ∃ n : ℕ, c ∉ annulusSeq p n :=
      not_forall.mp (not_forall_mem_annulusSeq_of_irreducible hp2 hc_nz hirr)
    let m := Nat.find hex
    have hm_spec : c ∉ annulusSeq p m := Nat.find_spec hex
    have hm_pos : 0 < m :=
      Nat.pos_of_ne_zero fun hm0 ↦ hm_spec (by simpa [m, hm0, annulusSeq] using hc_nz)
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm_pos).symm⟩
    have hn_mem : c ∈ annulusSeq p n := by
      by_contra hnot
      exact Nat.find_min hex (show n < m by rw [hn]; exact Nat.lt_succ_self n) hnot
    exact ⟨n, hirr_mem, hn_mem, hn ▸ hm_spec⟩
  · rintro ⟨n, hirr_mem, hn_mem⟩
    exact ⟨hirr_mem, annulusSet_subset_nonzeroSlopePart hp2 n hn_mem⟩

private noncomputable def annulus0RedFinset (p : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ 3)) :=
  case1Finset p 0 1 (case1NonZeroU p)

private noncomputable def annulus0RedSet (p : ℕ) [Fact p.Prime] :
    Set (Fin 3 → ℤ_[p]) :=
  redPi p 3 ⁻¹' (annulus0RedFinset p : Set (Fin 3 → ZMod (p ^ 3)))

private theorem annulus0RedSet_subset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    annulus0RedSet p ⊆ annulusSet p 0 := by
  intro c hc
  rw [annulus0RedSet, Set.mem_preimage, Finset.mem_coe, annulus0RedFinset,
    mem_case1Finset_iff (by decide : 1 ≤ 1) (case1NonZeroU p) (case1NonZeroU_sq (p := p))] at hc
  obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hc
  simp only [pow_zero, one_mul] at hpoly
  rw [mem_case1NonZeroU_iff] at hA_mem
  obtain ⟨hA_not, hAC⟩ := hA_mem
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpoly' := hpoly
  rw [tracelessMonicOfCoeff_redPi, tracelessMonicOfCoeff_four_map_eq_diffSq_iff] at hpoly'
  obtain ⟨h0, h1, h2⟩ := hpoly'
  obtain ⟨hc0_dvd, hc0_not, hc1_dvd⟩ := slopeHalf_c0_c1_of_toZModPow le_rfl c hAC h0 h1
  have hc2_dvd : (p : ℤ_[p]) ∣ c 2 := by
    have hdvd : (p : ℤ_[p]) ^ 1 ∣ c 2 := by
      refine dvd_padic_of_toZModPow_dvd (by decide : 1 ≤ 3) h2 ?_
      rw [show 2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * b ^ 2 =
        (p : ℤ_[p]) ^ 1 * (2 * A - p * b ^ 2) by ring]
      exact dvd_mul_right _ _
    simpa using hdvd
  have hc2_not : ¬ (p : ℤ_[p]) ^ 2 ∣ c 2 := by
    refine not_dvd_padic_of_toZModPow_not_dvd (by decide : 2 ≤ 3) h2 ?_
    rintro ⟨v, hv⟩
    apply hA_not
    have hdvd2 : (p : ℤ_[p]) ^ 2 ∣ 2 * (p : ℤ_[p]) * (A - 0) := by
      rw [show 2 * (p : ℤ_[p]) * (A - 0) =
        (2 * (p : ℤ_[p]) * A - (p : ℤ_[p]) ^ 2 * b ^ 2) + (p : ℤ_[p]) ^ 2 * b ^ 2 by ring, hv]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    exact pow_one (p : ℤ_[p]) ▸ by simpa using pow_2k_add_dvd_sub_padic hp2 1 hdvd2
  refine ⟨⟨⟨⟨hc0_dvd, hc0_not⟩, hc1_dvd, hc2_dvd⟩, hc2_not⟩, ?_⟩
  rw [tracelessMonicOfCoeff_redPi] at hpoly
  exact not_mem_ambigSlopeSet_case1 hp2 c 0 (by simp) (by simp)
    (by simpa using hc'_not) hpoly

private theorem annulus0_diff_irr_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    annulusSet p 0 \ tracelessIrreducibleMonicSet p 4 = annulus0RedSet p := by
  ext c
  rw [Set.mem_sdiff, mem_tracelessIrreducibleMonicSet]
  constructor
  · rintro ⟨⟨hc_nz, hc_not_amb⟩, hred⟩
    obtain ⟨A, B, C', hAC, hpoly⟩ :=
      exists_diffSq_of_not_irreducible_slopeHalf hp2 hc_nz.1 hred
    have hA_not : ¬ (p : ℤ_[p]) ∣ A := not_dvd_A_of_mem_nonzeroSlopePart hc_nz.2 hpoly
    have hC'_not : ¬ (p : ℤ_[p]) ∣ C' := by
      intro hC'_dvd
      apply hc_not_amb
      exact ambigSlopeSet_of_dvd_BC hp2 c 0 hA_not (by simp) (by simpa using hC'_dvd)
        (congrArg (Polynomial.map (PadicInt.toZModPow 3)) hpoly)
    rw [annulus0RedSet, Set.mem_preimage, Finset.mem_coe, annulus0RedFinset,
      mem_case1Finset_iff (by decide : 1 ≤ 1) (case1NonZeroU p) (case1NonZeroU_sq (p := p))]
    refine ⟨A, B, C', hC'_not, (mem_case1NonZeroU_iff A C').mpr ⟨hA_not, hAC⟩, ?_⟩
    rw [tracelessMonicOfCoeff_redPi, hpoly]
    simp only [pow_zero, one_mul]
  · intro hc_red
    refine ⟨annulus0RedSet_subset hp2 hc_red, ?_⟩
    rw [annulus0RedSet, Set.mem_preimage, Finset.mem_coe, annulus0RedFinset] at hc_red
    have hproj : projPi (by decide : 3 ≤ 4) (redPi p 4 c) ∈
        case1Finset p 0 1 (case1NonZeroU p) := by
      rw [projPi_redPi]
      exact hc_red
    have hmem4 : redPi p 4 c ∈ case1Finset p 0 2 (case1NonZeroU p) := by
      refine mem_of_projPi_mem_of_card (by decide : 3 ≤ 4) _ _ (fun r hr ↦ ?_)
        (card_case1Finset_two_eq_cube_mul_one hp2 (case1NonZeroU p)
          (fun _ hc₀ ↦ card_case1NonZeroU hp2 hc₀)) hproj
      rw [mem_case1Finset_iff (by decide : 1 ≤ 2) (case1NonZeroU p)
        (case1NonZeroU_sq (p := p))] at hr
      rw [mem_case1Finset_iff (by decide : 1 ≤ 1) (case1NonZeroU p)
        (case1NonZeroU_sq (p := p))]
      obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hr
      exact ⟨A, b, c', hc'_not, hA_mem, tracelessMonicOfCoeff_projPi_map (by decide) hpoly⟩
    rw [mem_case1Finset_iff (by decide : 1 ≤ 2) (case1NonZeroU p)
      (case1NonZeroU_sq (p := p))] at hmem4
    obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hmem4
    rw [mem_case1NonZeroU_iff] at hA_mem
    rw [tracelessMonicOfCoeff_redPi] at hpoly
    simp only [pow_zero, one_mul] at hpoly
    have hc'_not1 : ¬ (p : ℤ_[p]) ^ (0 + 1) ∣ c' := by simpa using hc'_not
    exact not_irreducible_of_map_diffSq_case1 hp2 c (k := 0) hA_mem.2 (by simp) (by simp) hc'_not1
      hpoly

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulus0
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p 0)).toReal =
      ((p : ℝ) - 1) ^ 2 * (p : ℝ)⁻¹ ^ 7 - ((p : ℝ) - 1) * (p : ℝ)⁻¹ ^ 8 -
        ((p : ℝ) ^ 2 * ((p : ℝ) - 1) * ((p : ℝ) - 3) / 2) * (p : ℝ)⁻¹ ^ 9 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter := inter_eq_sdiff_of_sdiff (annulus0_diff_irr_eq hp2)
  have hle_ann0 :
      padicIntPiHaar p 3 (ambigSlopeSet p 3) ≤ padicIntPiHaar p 3 (nonzeroSlopePart p) :=
    measure_mono (ambigSlopeSet_subset_nonzeroSlopePart hp2 le_rfl)
  have hann0_toReal :
      (padicIntPiHaar p 3 (annulusSet p 0)).toReal =
        ((p : ℝ) - 1) ^ 2 * (p : ℝ)⁻¹ ^ 7 - ((p : ℝ) - 1) * (p : ℝ)⁻¹ ^ 8 := by
    rw [annulusSet, annulusSeq, annulusSeq,
      measure_sdiff (ambigSlopeSet_subset_nonzeroSlopePart hp2 le_rfl)
        (measurableSet_ambigSlopeSet (by decide : 2 ≤ 3)).nullMeasurableSet
        (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le hle_ann0 (measure_ne_top _ _),
      padicIntPiHaar_nonzeroSlopePart, padicIntPiHaar_ambigSlopeSet hp2 (by decide : 2 ≤ 3)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
      Nat.cast_pred hp.pos]
  rw [hinter, measure_sdiff (annulus0RedSet_subset hp2)
    (measurableSet_redPi_preimage p 3 _).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (annulus0RedSet_subset hp2)) (measure_ne_top _ _),
    hann0_toReal]
  rw [annulus0RedSet, padicIntPiHaar_redPi_preimage, annulus0RedFinset,
    card_case1Finset hp2 (Or.inl rfl) (case1NonZeroU p) (fun _ hc₀ ↦ card_case1NonZeroU hp2 hc₀),
    card_case1QuadImage_one hp2]
  obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
  have h1 : p * (p - 1) / 2 = p * t := by
    rw [ht, show p * (2 * t) = 2 * (p * t) by ring, Nat.mul_div_cancel_left _ two_pos]
  rw [h1, show 2 * 0 + 1 = 1 by decide, pow_one,
    show p * t * (p * (p - 3)) = p ^ 2 * t * (p - 3) by ring]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Nat.cast_mul, Nat.cast_pow, inv_pow]
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp.two_le hp2.symm
  have hp_sub3 : ((p - 3 : ℕ) : ℝ) = (p : ℝ) - 3 := Nat.cast_sub hp3
  rw [hp_sub3, nat_half_sub_one_real ht]
  field_simp [hp_pos.ne']
  ring

private theorem annulusSet_succ_toReal {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    (padicIntPiHaar p 3 (annulusSet p (m + 1))).toReal =
      ((p : ℝ) - 1) * (p : ℝ)⁻¹ ^ (2 * m + 8) -
        ((p : ℝ) - 1) * (p : ℝ)⁻¹ ^ (2 * m + 10) := by
  have hp : p.Prime := Fact.out
  have hsub : ambigSlopeSet p (m + 4) ⊆ ambigSlopeSet p (m + 3) :=
    ambigSlopeSet_antitone (by omega)
  rw [annulusSet, annulusSeq, annulusSeq,
    measure_sdiff hsub (measurableSet_ambigSlopeSet (by omega : 2 ≤ m + 4)).nullMeasurableSet
      (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _),
    padicIntPiHaar_ambigSlopeSet hp2 (by omega : 2 ≤ m + 3),
    padicIntPiHaar_ambigSlopeSet hp2 (by omega : 2 ≤ m + 4)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Nat.cast_pred hp.pos, show 2 * (m + 3) + 2 = 2 * m + 8 by omega,
    show 2 * (m + 4) + 2 = 2 * m + 10 by omega]

private noncomputable def annulusOddRedFinset (p k : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ (2 * k + 2 + 2))) :=
  case2Finset p k 2

private noncomputable def annulusOddRedSet (p k : ℕ) [Fact p.Prime] :
    Set (Fin 3 → ℤ_[p]) :=
  redPi p (2 * k + 2 + 2) ⁻¹'
    (annulusOddRedFinset p k : Set (Fin 3 → ZMod (p ^ (2 * k + 2 + 2))))

private theorem annulusOddRedSet_subset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    annulusOddRedSet p k ⊆ annulusSet p (2 * k + 1) := by
  intro c hc
  rw [annulusOddRedSet, Set.mem_preimage, Finset.mem_coe, annulusOddRedFinset,
    mem_case2Finset_iff (Or.inl rfl)] at hc
  obtain ⟨A, B, C', hA, hB, hB_not, hC, hpoly⟩ := hc
  rw [tracelessMonicOfCoeff_redPi] at hpoly
  refine ⟨?_, ?_⟩
  · exact ambigSlopeSet_of_dvd_BC hp2 c k hA hB hC
      (map_toZModPow_of_le (by omega : 2 * k + 3 ≤ 2 * k + 2 + 2) hpoly)
  · exact not_mem_ambigSlopeSet_case2 hp2 c k hA hB hB_not hC
      (map_toZModPow_of_le (by omega : 2 * k + 4 ≤ 2 * k + 2 + 2) hpoly)

private theorem annulusOdd_diff_irr_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    annulusSet p (2 * k + 1) \ tracelessIrreducibleMonicSet p 4 = annulusOddRedSet p k := by
  ext c
  rw [Set.mem_sdiff, mem_tracelessIrreducibleMonicSet]
  constructor
  · rintro ⟨⟨hc_amb, hc_not_amb⟩, hred⟩
    have hc_nz : c ∈ nonzeroSlopePart p :=
      ambigSlopeSet_subset_nonzeroSlopePart hp2 (by omega : 3 ≤ 2 * k + 3) hc_amb
    obtain ⟨A, B, C', _, hpoly⟩ :=
      exists_diffSq_of_not_irreducible_slopeHalf hp2 hc_nz.1 hred
    have hA : ¬ (p : ℤ_[p]) ∣ A := not_dvd_A_of_mem_nonzeroSlopePart hc_nz.2 hpoly
    obtain ⟨hB, hC⟩ := dvd_BC_of_mem_ambigSlopeSet_odd hp2 k hc_amb hA hpoly
    have hB_not : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ B := by
      intro hB1
      apply hc_not_amb
      exact ambigSlopeSet_add_four_of_dvd_BC c k hA hB1 hC
        (congrArg (Polynomial.map (PadicInt.toZModPow (2 * k + 4))) hpoly)
    rw [annulusOddRedSet, Set.mem_preimage, Finset.mem_coe, annulusOddRedFinset,
      mem_case2Finset_iff (Or.inl rfl)]
    exact ⟨A, B, C', hA, hB, hB_not, hC,
      by rw [tracelessMonicOfCoeff_redPi, hpoly]⟩
  · intro hc_red
    refine ⟨annulusOddRedSet_subset hp2 k hc_red, ?_⟩
    rw [annulusOddRedSet, Set.mem_preimage, Finset.mem_coe, annulusOddRedFinset] at hc_red
    have hle : 2 * k + 2 + 2 ≤ 2 * k + 2 + 3 := by omega
    have hproj : projPi hle (redPi p (2 * k + 2 + 3) c) ∈ case2Finset p k 2 := by
      rw [projPi_redPi]
      exact hc_red
    have hcard : (case2Finset p k 3).card =
        p ^ (3 * ((2 * k + 2 + 3) - (2 * k + 2 + 2))) * (case2Finset p k 2).card := by
      rw [card_case2Finset_three hp2,
        show 3 * ((2 * k + 2 + 3) - (2 * k + 2 + 2)) = 3 by omega]
    have hmem : redPi p (2 * k + 2 + 3) c ∈ case2Finset p k 3 := by
      refine mem_of_projPi_mem_of_card hle _ _ (fun r hr ↦ ?_) hcard hproj
      rw [mem_case2Finset_iff (Or.inr rfl)] at hr
      rw [mem_case2Finset_iff (Or.inl rfl)]
      obtain ⟨A, B, C', hA, hB, hB_not, hC, hpoly⟩ := hr
      exact ⟨A, B, C', hA, hB, hB_not, hC, tracelessMonicOfCoeff_projPi_map hle hpoly⟩
    rw [mem_case2Finset_iff (Or.inr rfl)] at hmem
    obtain ⟨A, B, C', hA, hB, hB_not, hC, hpoly⟩ := hmem
    rw [tracelessMonicOfCoeff_redPi] at hpoly
    have hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - C' ^ 2) :=
      not_dvd_sq_sub_of_dvd hA ((dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero k)).trans hC)
    exact not_irreducible_of_map_diffSq_case2 hp2 c hAC hB hB_not hC
      (map_toZModPow_of_le (by omega : 2 * k + 5 ≤ 2 * k + 2 + 3) hpoly)

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulusOdd
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (padicIntPiHaar p 3
      (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p (2 * k + 1))).toReal =
      (((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 2) / (2 * (p : ℝ) ^ 10)) *
        ((p : ℝ)⁻¹ ^ 2) ^ (2 * k) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter := inter_eq_sdiff_of_sdiff (annulusOdd_diff_irr_eq hp2 k)
  rw [hinter, measure_sdiff (annulusOddRedSet_subset hp2 k)
    (measurableSet_redPi_preimage p (2 * k + 2 + 2) _).nullMeasurableSet (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (annulusOddRedSet_subset hp2 k)) (measure_ne_top _ _),
    annulusSet_succ_toReal hp2 (2 * k),
    annulusOddRedSet, padicIntPiHaar_redPi_preimage, annulusOddRedFinset,
    card_case2Finset_two hp2]
  obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
  have h1 : p ^ (2 * k + 3) * (p - 1) ^ 2 / 2 = p ^ (2 * k + 3) * (2 * t ^ 2) := by
    rw [ht, show p ^ (2 * k + 3) * (2 * t) ^ 2 = 2 * (p ^ (2 * k + 3) * (2 * t ^ 2)) by ring,
      Nat.mul_div_cancel_left _ two_pos]
  rw [h1]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  rw [nat_half_sub_one_real ht, show 2 * (2 * k) + 8 = 4 * k + 8 by omega,
    show 2 * (2 * k) + 10 = 4 * k + 10 by omega,
    show 3 * (2 * k + 2 + 2) = 6 * k + 12 by omega,
    pow_add, pow_add, pow_add, pow_add]
  have hpow4 : ((p : ℝ) ^ (4 * k)) = ((p : ℝ) ^ (2 * k)) ^ 2 := by
    rw [← pow_mul, show 2 * k * 2 = 4 * k by omega]
  have hpow6 : ((p : ℝ) ^ (6 * k)) = ((p : ℝ) ^ (2 * k)) ^ 3 := by
    rw [← pow_mul, show 2 * k * 3 = 6 * k by omega]
  have hp2k_ne : (p : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  rw [hpow4, hpow6, show ((p : ℝ) ^ 2) ^ (2 * k) = ((p : ℝ) ^ (2 * k)) ^ 2 by
    rw [← pow_mul, ← pow_mul, mul_comm 2 (2 * k)]]
  field_simp [hp_pos.ne', hp2k_ne]
  ring

private noncomputable def annulusEvenRedFinset (p k : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ (2 * (k + 1) + 2 + 1))) :=
  case1Finset p (k + 1) 1 (case1UnitU p)

private noncomputable def annulusEvenRedSet (p k : ℕ) [Fact p.Prime] :
    Set (Fin 3 → ℤ_[p]) :=
  redPi p (2 * (k + 1) + 2 + 1) ⁻¹'
    (annulusEvenRedFinset p k : Set (Fin 3 → ZMod (p ^ (2 * (k + 1) + 2 + 1))))

private theorem annulusEvenRedSet_subset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    annulusEvenRedSet p k ⊆ annulusSet p (2 * k + 2) := by
  intro c hc
  rw [annulusEvenRedSet, Set.mem_preimage, Finset.mem_coe, annulusEvenRedFinset,
    mem_case1Finset_iff (by decide : 1 ≤ 1) (case1UnitU p) (fun _ _ _ ↦ rfl)] at hc
  obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hc
  rw [mem_case1UnitU_iff] at hA_mem
  rw [tracelessMonicOfCoeff_redPi] at hpoly
  have hc'_not' : ¬ (p : ℤ_[p]) ^ (k + 1 + 1) ∣ (p : ℤ_[p]) ^ (k + 1) * c' := by
    rintro ⟨v, hv⟩
    apply hc'_not
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [pow_succ _ (k + 1), mul_assoc] at hv
    exact ⟨v, mul_left_cancel₀ (pow_ne_zero (k + 1) hp0) hv⟩
  refine ⟨?_, ?_⟩
  · exact ambigSlopeSet_add_four_of_dvd_BC c k hA_mem (dvd_mul_right _ _) (dvd_mul_right _ _)
      (map_toZModPow_of_le (by omega : 2 * k + 4 ≤ 2 * (k + 1) + 2 + 1) hpoly)
  · exact not_mem_ambigSlopeSet_case1 hp2 c (k + 1) (dvd_mul_right _ _)
      (dvd_mul_right _ _) hc'_not'
      (map_toZModPow_of_le (by omega : 2 * (k + 1) + 3 ≤ 2 * (k + 1) + 2 + 1) hpoly)

private theorem annulusEven_diff_irr_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    annulusSet p (2 * k + 2) \ tracelessIrreducibleMonicSet p 4 = annulusEvenRedSet p k := by
  ext c
  rw [Set.mem_sdiff, mem_tracelessIrreducibleMonicSet]
  constructor
  · rintro ⟨⟨hc_amb, hc_not_amb⟩, hred⟩
    have hc_nz : c ∈ nonzeroSlopePart p :=
      ambigSlopeSet_subset_nonzeroSlopePart hp2 (by omega : 3 ≤ 2 * k + 4) hc_amb
    obtain ⟨A, B, C', _, hpoly⟩ :=
      exists_diffSq_of_not_irreducible_slopeHalf hp2 hc_nz.1 hred
    have hA : ¬ (p : ℤ_[p]) ∣ A := not_dvd_A_of_mem_nonzeroSlopePart hc_nz.2 hpoly
    have hc_amb' : c ∈ ambigSlopeSet p (2 * (k + 1) + 2) := by
      simpa [annulusSeq, show (2 * k + 1) + 3 = 2 * (k + 1) + 2 by omega] using hc_amb
    obtain ⟨⟨b, rfl⟩, ⟨c', rfl⟩⟩ := dvd_BC_of_mem_ambigSlopeSet_even hp2 (k + 1) hc_amb' hA hpoly
    have hc'_not : ¬ (p : ℤ_[p]) ∣ c' := by
      rintro ⟨v, hv⟩
      apply hc_not_amb
      have hC_dvd : (p : ℤ_[p]) ^ (k + 1 + 1) ∣ (p : ℤ_[p]) ^ (k + 1) * c' :=
        ⟨v, by rw [hv, pow_succ]; ring⟩
      exact ambigSlopeSet_of_dvd_BC hp2 c (k + 1) hA (dvd_mul_right _ _) hC_dvd
        (congrArg (Polynomial.map (PadicInt.toZModPow (2 * (k + 1) + 3))) hpoly)
    rw [annulusEvenRedSet, Set.mem_preimage, Finset.mem_coe, annulusEvenRedFinset,
      mem_case1Finset_iff (by decide : 1 ≤ 1) (case1UnitU p) (fun _ _ _ ↦ rfl)]
    exact ⟨A, b, c', hc'_not, (mem_case1UnitU_iff A _).mpr hA,
      by rw [tracelessMonicOfCoeff_redPi, hpoly]⟩
  · intro hc_red
    refine ⟨annulusEvenRedSet_subset hp2 k hc_red, ?_⟩
    rw [annulusEvenRedSet, Set.mem_preimage, Finset.mem_coe, annulusEvenRedFinset] at hc_red
    have hle : 2 * (k + 1) + 2 + 1 ≤ 2 * (k + 1) + 2 + 2 := by omega
    have hproj : projPi hle (redPi p (2 * (k + 1) + 2 + 2) c) ∈
        case1Finset p (k + 1) 1 (case1UnitU p) := by
      rw [projPi_redPi]
      exact hc_red
    have hcard : (case1Finset p (k + 1) 2 (case1UnitU p)).card =
        p ^ (3 * ((2 * (k + 1) + 2 + 2) - (2 * (k + 1) + 2 + 1))) *
          (case1Finset p (k + 1) 1 (case1UnitU p)).card := by
      rw [card_case1Finset_two_eq_cube_mul_one hp2 (case1UnitU p) (fun _ _ ↦ card_case1UnitU _),
        show 3 * ((2 * (k + 1) + 2 + 2) - (2 * (k + 1) + 2 + 1)) = 3 by omega]
    have hmem : redPi p (2 * (k + 1) + 2 + 2) c ∈ case1Finset p (k + 1) 2 (case1UnitU p) := by
      refine mem_of_projPi_mem_of_card hle _ _ (fun r hr ↦ ?_) hcard hproj
      rw [mem_case1Finset_iff (by decide : 1 ≤ 2) (case1UnitU p) (fun _ _ _ ↦ rfl)] at hr
      rw [mem_case1Finset_iff (by decide : 1 ≤ 1) (case1UnitU p) (fun _ _ _ ↦ rfl)]
      obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hr
      exact ⟨A, b, c', hc'_not, hA_mem, tracelessMonicOfCoeff_projPi_map hle hpoly⟩
    rw [mem_case1Finset_iff (by decide : 1 ≤ 2) (case1UnitU p) (fun _ _ _ ↦ rfl)] at hmem
    obtain ⟨A, b, c', hc'_not, hA_mem, hpoly⟩ := hmem
    rw [mem_case1UnitU_iff] at hA_mem
    rw [tracelessMonicOfCoeff_redPi] at hpoly
    have hAC : ¬ (p : ℤ_[p]) ∣ (A ^ 2 - ((p : ℤ_[p]) ^ (k + 1) * c') ^ 2) :=
      not_dvd_sq_sub_of_dvd hA_mem
        ((dvd_pow_self (p : ℤ_[p]) (Nat.succ_ne_zero k)).trans (dvd_mul_right _ _))
    have hc'_not' : ¬ (p : ℤ_[p]) ^ (k + 1 + 1) ∣ (p : ℤ_[p]) ^ (k + 1) * c' := by
      rintro ⟨v, hv⟩
      apply hc'_not
      have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [pow_succ _ (k + 1), mul_assoc] at hv
      exact ⟨v, mul_left_cancel₀ (pow_ne_zero (k + 1) hp0) hv⟩
    exact not_irreducible_of_map_diffSq_case1 hp2 c hAC (dvd_mul_right _ _)
      (dvd_mul_right _ _) hc'_not'
      (map_toZModPow_of_le (by omega : 2 * (k + 1) + 4 ≤ 2 * (k + 1) + 2 + 2) hpoly)

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulusEven
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) :
    (padicIntPiHaar p 3
      (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p (2 * k + 2))).toReal =
      (((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 2) / (2 * (p : ℝ) ^ 10)) *
        ((p : ℝ)⁻¹ ^ 2) ^ (2 * k + 1) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter := inter_eq_sdiff_of_sdiff (annulusEven_diff_irr_eq hp2 k)
  rw [hinter, measure_sdiff (annulusEvenRedSet_subset hp2 k)
    (measurableSet_redPi_preimage p (2 * (k + 1) + 2 + 1) _).nullMeasurableSet
    (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono (annulusEvenRedSet_subset hp2 k))
      (measure_ne_top _ _),
    annulusSet_succ_toReal hp2 (2 * k + 1),
    annulusEvenRedSet, padicIntPiHaar_redPi_preimage, annulusEvenRedFinset,
    card_case1Finset hp2 (Or.inl rfl) (case1UnitU p) (fun _ _ ↦ card_case1UnitU _),
    card_case1QuadImage_one hp2]
  obtain ⟨t, ht⟩ := two_dvd_prime_sub_one hp2
  have h1 : p * (p - 1) / 2 = p * t := by
    rw [ht, show p * (2 * t) = 2 * (p * t) by ring, Nat.mul_div_cancel_left _ two_pos]
  have h2_eq : p * t * (p ^ (2 * (k + 1) + 1) * (2 * t)) = p ^ (2 * k + 4) * (2 * t ^ 2) := by
    rw [show 2 * k + 4 = 1 + (2 * (k + 1) + 1) by omega, pow_add, pow_one]
    ring
  rw [h1, ht, h2_eq]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  rw [nat_half_sub_one_real ht, show 2 * (2 * k + 1) + 8 = 4 * k + 10 by omega,
    show 2 * (2 * k + 1) + 10 = 4 * k + 12 by omega,
    show 3 * (2 * (k + 1) + 2 + 1) = 6 * k + 15 by omega,
    pow_add, pow_add, pow_add, pow_add]
  have hpow4 : ((p : ℝ) ^ (4 * k)) = ((p : ℝ) ^ (2 * k)) ^ 2 := by
    rw [← pow_mul, show 2 * k * 2 = 4 * k by omega]
  have hpow6 : ((p : ℝ) ^ (6 * k)) = ((p : ℝ) ^ (2 * k)) ^ 3 := by
    rw [← pow_mul, show 2 * k * 3 = 6 * k by omega]
  have hp2k_ne : (p : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ hp_pos.ne'
  rw [hpow4, hpow6, show ((p : ℝ) ^ 2) ^ (2 * k + 1) =
    (p : ℝ) ^ 2 * ((p : ℝ) ^ (2 * k)) ^ 2 by
      rw [pow_succ', ← pow_mul, ← pow_mul, mul_comm 2 (2 * k)]]
  field_simp [hp_pos.ne', hp2k_ne]
  ring

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulus_succ
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ) :
    (padicIntPiHaar p 3
      (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p (m + 1))).toReal =
      (((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 2) / (2 * (p : ℝ) ^ 10)) *
        ((p : ℝ)⁻¹ ^ 2) ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · exact padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulusOdd hp2 k
  · exact padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulusEven hp2 k

end NonzeroSlopeAnnuli

/-! ### 5. Exact Haar Measure and `Lemma \ref{lemmaSlope0.5}` -/

section MainTheorems

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_nonzeroSlopePart
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p)).toReal =
      ((p : ℝ) - 1) * ((p : ℝ) + 2) / (2 * (p : ℝ) ^ 6 * ((p : ℝ) + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  let f : ℕ → ℝ≥0∞ := fun n ↦
    padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ annulusSet p n)
  have hmeas_union :
      padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p) =
        ∑' n : ℕ, f n := by
    rw [tracelessIrreducibleMonicSet_inter_nonzeroSlopePart_eq_iUnion hp2,
      measure_iUnion]
    · intro m n hne
      exact (pairwiseDisjoint_annulusSet hp2 hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro n
      exact (measurableSet_tracelessIrreducibleMonicSet p 4).inter (measurableSet_annulusSet p n)
  let C : ℝ := ((p : ℝ) - 1) ^ 2 * ((p : ℝ) + 2) / (2 * (p : ℝ) ^ 10)
  let r : ℝ := (p : ℝ)⁻¹ ^ 2
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt1 : r < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp_gt1) (by decide)
  have hshift_eq : ∀ m : ℕ, (f (m + 1)).toReal = C * r ^ m :=
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulus_succ hp2
  have hsum_shift : Summable (fun m : ℕ ↦ (f (m + 1)).toReal) := by
    simp_rw [hshift_eq]
    exact (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left C
  have hsum_f : Summable (fun n : ℕ ↦ (f n).toReal) :=
    (summable_nat_add_iff 1).mp hsum_shift
  have htsum_eq : (∑' n : ℕ, f n) = ENNReal.ofReal (∑' n : ℕ, (f n).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) hsum_f]
    refine tsum_congr fun n ↦ ?_
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hmeas_union, htsum_eq, ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    hsum_f.tsum_eq_zero_add]
  change (f 0).toReal + ∑' m : ℕ, (f (m + 1)).toReal = _
  rw [padicIntPiHaar_tracelessIrreducibleMonicSet_inter_annulus0 hp2]
  simp_rw [hshift_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1]
  have hr_ne1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hpsub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
  have hp2_1_ne : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hp2_sub1_ne : -1 + (p : ℝ) ^ 2 ≠ 0 := fun h ↦ hp2_1_ne (by linarith)
  dsimp only [C, r] at hr_ne1 ⊢
  field_simp [hp_pos.ne', hp1_ne, hpsub_ne, hr_ne1, hp2_1_ne, hp2_sub1_ne]
  ring

/-- Exact Haar measure in `Fin 3 → ℤ_[p]` of
`tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p` for any odd prime `p ≠ 2`. -/
theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p)).toReal =
      ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + 3 * (p : ℝ) + 1) /
        (2 * (p : ℝ) ^ 7 * ((p : ℝ) + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter_eq :
      tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p =
        (tracelessIrreducibleMonicSet p 4 ∩ zeroSlopePart p) ∪
          (tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p) := by
    rw [slopeHalfQuarticSet_eq_zero_union_nonzero p, Set.inter_union_distrib_left]
  have hdisj :
      Disjoint (tracelessIrreducibleMonicSet p 4 ∩ zeroSlopePart p)
        (tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p) :=
    (disjoint_zeroSlopePart_nonzeroSlopePart p).mono Set.inter_subset_right
      Set.inter_subset_right
  have hmeas_nz :
      MeasurableSet (tracelessIrreducibleMonicSet p 4 ∩ nonzeroSlopePart p) :=
    (measurableSet_tracelessIrreducibleMonicSet p 4).inter (measurableSet_nonzeroSlopePart p)
  rw [hinter_eq, measure_union hdisj hmeas_nz,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_zeroSlopePart hp2,
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_nonzeroSlopePart hp2]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hp_pos.ne', hp1_ne]
  ring

/-- **Slope `-1 / 2` irreducible quartic proportion lemma**: for any odd prime `p ≠ 2`, the
conditional Haar proportion of irreducible polynomials inside `slopeHalfQuarticSet p` equals
`(p ^ 2 + 3 * p + 1) / (2 * p * (p + 1))`. -/
theorem lemmaSlope0_5 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p)).toReal /
      (padicIntPiHaar p 3 (slopeHalfQuarticSet p)).toReal =
      ((p : ℝ) ^ 2 + 3 * (p : ℝ) + 1) / (2 * (p : ℝ) * ((p : ℝ) + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet hp2,
    padicIntPiHaar_slopeHalfQuarticSet]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv,
    Nat.cast_pred hp.pos]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hpsub_ne : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
  field_simp [hp_pos.ne', hp1_ne, hpsub_ne]

/-- Alternative decomposed form of `lemmaSlope0_5` matching
`(p + 2) / (2 * (p + 1)) + 1 / (2 * p)`. -/
theorem lemmaSlope0_5_alt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p)).toReal /
      (padicIntPiHaar p 3 (slopeHalfQuarticSet p)).toReal =
      ((p : ℝ) + 2) / (2 * ((p : ℝ) + 1)) + 1 / (2 * (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  rw [lemmaSlope0_5 hp2]
  field_simp [hp_pos.ne', hp1_ne]
  ring

end MainTheorems

end Papers.arxiv_2408_10534
