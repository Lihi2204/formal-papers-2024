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

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Papers.arxiv_2408_10534.DoubleQuadratics
public import Papers.arxiv_2408_10534.HaarMeasure
public import Papers.arxiv_2408_10534.HenselBridges
public import Papers.arxiv_2408_10534.PreliminaryBounds
public import Papers.arxiv_2408_10534.PrimeDegree
public import Papers.arxiv_2408_10534.SlopeHalfQuartics

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import TauCeti.RingTheory.Polynomial.Factors

/-!
# Exact Irreducible Proportion for Quartic `p`-adic Polynomials

This module completes the formalization of Section 4 of `arXiv:2408.10534` by combining:

* `Lemma \ref{lemmaS}` (`lemmaS`) and `Lemma \ref{lemmaSrThesis}` (`lemmaSrThesis_int`),
* Hensel Form 2 (`not_irreducible_of_map_toZMod_eq_mul_isCoprime`) and the Vieta root-norm bound
  (`norm_coeff_pow_le_of_irreducible`),
* `Lemma \ref{lemmaDoubleQUadratics}`
  (`padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet`), and
* `Lemma \ref{lemmaSlope0.5}`
  (`padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet`),

to establish the exact rational-function formula `theoremquartics` for the proportion
`irreducibleMonicProportion p 4` when `p ≠ 2`.

## Source correspondence

* `new.tex` (`\label{sectionquartics}`,
  `Theorem \ref{theoremquartics}`): `theoremquartics`.

## Formalization Notes

* Line 268 of `new.tex` informally writes `"no x^4 term"` where the text throughout Section 4
  eliminates the `x^3` trace term (`f.coeff 3 = 0` via `lemmatrace`); our formalization eliminates
  the `x^3` coefficient faithfully.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ArithmeticFunction.Moebius ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

/-! ### 1. Partition Components Below the Newton Diagonal for Quartics -/

section QuarticPartition

private def zmod4OneEquiv (p : ℕ) : ZMod (p ^ 1) ≃+* ZMod p :=
  ZMod.ringEquivCongr (pow_one p)

private theorem zmod4OneEquiv_toZModPow_one {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    zmod4OneEquiv p (PadicInt.toZModPow 1 x) = PadicInt.toZMod x := by
  have h1 : x - (x.appr 1 : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    simpa only [pow_one] using PadicInt.appr_spec 1 x
  have hcongr := PadicInt.zmod_congr_of_sub_mem_max_ideal x (x.appr 1) x.zmodRepr h1
    (PadicInt.sub_zmodRepr_mem x)
  have htoZMod : PadicInt.toZMod x = (x.zmodRepr : ZMod p) := rfl
  have hpow : PadicInt.toZModPow 1 x = (x.appr 1 : ZMod (p ^ 1)) := rfl
  rw [htoZMod, hpow, map_natCast, hcongr]

private theorem toZMod_eq_zero_iff_dvd4 {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h2
  rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at h2
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)

private theorem coprime_four_prime {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Nat.Coprime 4 p := by
  have hp : p.Prime := Fact.out
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h2sq : p ∣ 2 ^ 2 := (show (4 : ℕ) = 2 ^ 2 by decide) ▸ hdvd
  have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h2sq
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)

private def modIrreducibleTraceless4Set (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  {c | Irreducible ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod)}

private noncomputable def modIrred4Finset (p : ℕ) [Fact p.Prime] :
    Finset (Fin 3 → ZMod (p ^ 1)) := by
  classical
  exact Finset.univ.filter fun u ↦
    Irreducible (tracelessMonicOfCoeff 4 (fun i ↦ zmod4OneEquiv p (u i)))

private theorem mem_modIrred4Finset {p : ℕ} [Fact p.Prime] (u : Fin 3 → ZMod (p ^ 1)) :
    u ∈ modIrred4Finset p ↔
      Irreducible (tracelessMonicOfCoeff 4 (fun i ↦ zmod4OneEquiv p (u i))) := by
  classical
  simp [modIrred4Finset]

private theorem modIrreducibleTraceless4Set_eq_preimage (p : ℕ) [Fact p.Prime] :
    modIrreducibleTraceless4Set p =
      (fun (c : Fin 3 → ℤ_[p]) (i : Fin 3) ↦ PadicInt.toZModPow 1 (c i)) ⁻¹'
        (modIrred4Finset p : Set (Fin 3 → ZMod (p ^ 1))) := by
  ext c
  simp only [modIrreducibleTraceless4Set, Set.mem_preimage, Set.mem_ofPred_eq,
    Finset.mem_coe, mem_modIrred4Finset, map_tracelessMonicOfCoeff, zmod4OneEquiv_toZModPow_one]

private theorem measurableSet_modIrreducibleTraceless4Set (p : ℕ) [Fact p.Prime] :
    MeasurableSet (modIrreducibleTraceless4Set p) := by
  have hunion : modIrreducibleTraceless4Set p =
      ⋃ u ∈ modIrred4Finset p,
        {c : Fin 3 → ℤ_[p] | (fun i ↦ PadicInt.toZModPow 1 (c i)) = u} := by
    rw [modIrreducibleTraceless4Set_eq_preimage]
    ext c
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion (modIrred4Finset p) fun u _ ↦ measurableSet_cylinder 1 u

private theorem card_modIrred4Finset (p : ℕ) [Fact p.Prime] :
    (modIrred4Finset p).card = tracelessMonicIrreducibleCount p 4 := by
  rw [tracelessMonicIrreducibleCount_def]
  refine Finset.card_bij
    (fun u _ ↦ tracelessMonicOfCoeff 4 fun i ↦ zmod4OneEquiv p (u i))
    (fun u hu ↦ ?_) (fun u₁ _ u₂ _ h ↦ ?_) (fun g hg ↦ ?_)
  · rw [mem_modIrred4Finset] at hu
    exact mem_tracelessMonicIrreduciblesFinset.mpr
      ⟨monic_tracelessMonicOfCoeff 4 _, hu, natDegree_tracelessMonicOfCoeff 4 _,
        coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4) _⟩
  · ext i
    apply (zmod4OneEquiv p).injective
    have hi := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (i : ℕ)) h
    simpa only [coeff_tracelessMonicOfCoeff_lt] using hi
  · obtain ⟨hg_mon, hg_irr, hg_deg, hg_tr⟩ := mem_tracelessMonicIrreduciblesFinset.mp hg
    have hg_eq : tracelessMonicOfCoeff 4 (fun i : Fin 3 ↦ g.coeff (i : ℕ)) = g := by
      ext m
      rcases lt_trichotomy m 3 with hm | rfl | hm
      · exact coeff_tracelessMonicOfCoeff_lt _ ⟨m, hm⟩
      · rw [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4), hg_tr]
      · rcases eq_or_lt_of_le (show 4 ≤ m by omega) with rfl | hm4
        · rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, ← hg_deg, hg_mon.coeff_natDegree]
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_tracelessMonicOfCoeff 4 _).trans_lt hm4),
            coeff_eq_zero_of_natDegree_lt (hg_deg.symm ▸ hm4)]
    let u : Fin 3 → ZMod (p ^ 1) := fun i ↦ (zmod4OneEquiv p).symm (g.coeff (i : ℕ))
    have hu_eq : (fun i : Fin 3 ↦ zmod4OneEquiv p (u i)) =
        fun (i : Fin 3) ↦ g.coeff (i : ℕ) := by
      ext i
      exact (zmod4OneEquiv p).apply_symm_apply _
    refine ⟨u, (mem_modIrred4Finset u).mpr ?_, ?_⟩
    · rwa [hu_eq, hg_eq]
    · rw [hu_eq, hg_eq]

private theorem padicIntPiHaar_modIrreducibleTraceless4Set {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (modIrreducibleTraceless4Set p)).toReal =
      ((p : ℝ) ^ 4 - (p : ℝ) ^ 2) / (4 * (p : ℝ) ^ 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [modIrreducibleTraceless4Set_eq_preimage, padicIntPiHaar_preimage_toZModPow 1,
    card_modIrred4Finset, mul_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hmul_int := lemmaSrThesis_int (p := p) (n := 4) (coprime_four_prime hp2)
  have hdiv4 : (4 : ℕ).divisors = {1, 2, 4} := by decide
  have hmu4 : μ (4 / 1) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun h ↦
    absurd (Nat.isUnit_iff.mp (h 2 (by decide))) (by decide)
  have hmu2 : μ (4 / 2) = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu1 : μ (4 / 4) = 1 := ArithmeticFunction.moebius_apply_one
  rw [hdiv4, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, hmu4, hmu2, hmu1] at hmul_int
  have hmul_real : 4 * (p : ℝ) * (tracelessMonicIrreducibleCount p 4 : ℝ) =
      (p : ℝ) ^ 4 - (p : ℝ) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hmul_int
    push_cast at h
    linarith
  have hcnt : (tracelessMonicIrreducibleCount p 4 : ℝ) =
      ((p : ℝ) ^ 4 - (p : ℝ) ^ 2) / (4 * (p : ℝ)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hp_pos.ne')]
    linarith
  rw [hcnt]
  field_simp [hp_pos.ne']

private noncomputable def liftZMod (p : ℕ) [Fact p.Prime] (z : ZMod p) : ℤ_[p] :=
  Classical.choose (ZMod.ringHom_surjective PadicInt.toZMod z)

private theorem toZMod_liftZMod {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    PadicInt.toZMod (liftZMod p z) = z :=
  Classical.choose_spec (ZMod.ringHom_surjective PadicInt.toZMod z)

private noncomputable def inertQuadFinset (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter fun z ↦ Irreducible (X ^ 2 + C z : (ZMod p)[X])

private theorem mem_inertQuadFinset {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    z ∈ inertQuadFinset p ↔ Irreducible (X ^ 2 + C z : (ZMod p)[X]) := by
  classical
  simp [inertQuadFinset]

private theorem card_inertQuadFinset {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((inertQuadFinset p).card : ℝ) = ((p : ℝ) - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hcard : (inertQuadFinset p).card = tracelessMonicIrreducibleCount p 2 := by
    rw [tracelessMonicIrreducibleCount_def]
    refine Finset.card_bij (fun z _ ↦ (X ^ 2 + C z : (ZMod p)[X]))
      (fun z hz ↦ ?_) (fun z₁ _ z₂ _ h ↦ ?_) (fun g hg ↦ ?_)
    · rw [mem_inertQuadFinset] at hz
      refine mem_tracelessMonicIrreduciblesFinset.mpr
        ⟨monic_X_pow_add_C z (by decide : 2 ≠ 0), hz, natDegree_X_pow_add_C, ?_⟩
      simp
    · have h0 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) h
      simpa using h0
    · obtain ⟨hg_mon, hg_irr, hg_deg, hg_tr⟩ := mem_tracelessMonicIrreduciblesFinset.mp hg
      have hg_eq : g = X ^ 2 + C (g.coeff 0) := by
        ext m
        rcases lt_trichotomy m 2 with hm | rfl | hm
        · interval_cases m
          · simp
          · simpa using hg_tr
        · simp [hg_deg ▸ hg_mon.coeff_natDegree]
        · rw [coeff_eq_zero_of_natDegree_lt (hg_deg ▸ hm)]
          have hdeg_rhs : (X ^ 2 + C (g.coeff 0)).natDegree ≤ 2 := natDegree_X_pow_add_C.le
          rw [coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hm)]
      exact ⟨g.coeff 0, (mem_inertQuadFinset _).mpr (hg_eq ▸ hg_irr), hg_eq.symm⟩
  have hcop2 : Nat.Coprime 2 p :=
    (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hp.ne_one)))
  have hmul_int := lemmaSrThesis_int (p := p) (n := 2) hcop2
  have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
  have hmu2 : μ (2 / 1) = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu1 : μ (2 / 2) = 1 := ArithmeticFunction.moebius_apply_one
  rw [hdiv2, Finset.sum_insert (by decide), Finset.sum_singleton, hmu2, hmu1] at hmul_int
  have hmul_real : (p : ℝ) * (2 * ((inertQuadFinset p).card : ℝ)) = (p : ℝ) * ((p : ℝ) - 1) := by
    rw [← hcard] at hmul_int
    have h := congrArg (Int.cast : ℤ → ℝ) hmul_int
    push_cast at h
    linarith [show (p : ℝ) * (2 * ((inertQuadFinset p).card : ℝ)) =
        2 * (p : ℝ) * ((inertQuadFinset p).card : ℝ) by ring,
      show (p : ℝ) * ((p : ℝ) - 1) = -1 * (p : ℝ) ^ 1 + 1 * (p : ℝ) ^ 2 by ring]
  have h2 : 2 * ((inertQuadFinset p).card : ℝ) = (p : ℝ) - 1 :=
    mul_left_cancel₀ hp_pos.ne' hmul_real
  linarith

private noncomputable def doubleQuadUnionSet (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  ⋃ z ∈ inertQuadFinset p, doubleQuadTracelessSet p (liftZMod p z)

private theorem measurableSet_doubleQuadUnionSet (p : ℕ) [Fact p.Prime] :
    MeasurableSet (doubleQuadUnionSet p) :=
  Finset.measurableSet_biUnion (inertQuadFinset p) fun z _ ↦
    measurableSet_doubleQuadTracelessSet p (liftZMod p z)

private theorem pairwiseDisjoint_doubleQuad {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (inertQuadFinset p : Set (ZMod p)).PairwiseDisjoint
      (fun z ↦ doubleQuadTracelessSet p (liftZMod p z)) := by
  intro z₁ _ z₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro c hc₁ hc₂
  rw [mem_doubleQuadTracelessSet] at hc₁ hc₂
  have heq : ((X ^ 2 + C (liftZMod p z₁)) ^ 2).map PadicInt.toZMod =
      ((X ^ 2 + C (liftZMod p z₂)) ^ 2).map PadicInt.toZMod :=
    hc₁.symm.trans hc₂
  simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    toZMod_liftZMod] at heq
  have h2 := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 2) heq
  have hc2 : ∀ z : ZMod p, ((X ^ 2 + C z) ^ 2).coeff 2 = 2 * z := fun z ↦ by
    rw [show (X ^ 2 + C z) ^ 2 = X ^ 4 + C (2 * z) * X ^ 2 + C (z ^ 2) by
      simp only [map_mul, map_pow, map_ofNat]; ring]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C]
    norm_num
  rw [hc2 z₁, hc2 z₂] at h2
  exact hne (mul_left_cancel₀ (two_ne_zero_zmod hp2) h2)

private theorem padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadUnionSet
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (padicIntPiHaar p 3 (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadUnionSet p)).toReal =
      ((p : ℝ) - 1) * (2 * (p : ℝ) ^ 2 + 1) / (4 * (p : ℝ) ^ 3 * ((p : ℝ) ^ 2 + 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hinter : tracelessIrreducibleMonicSet p 4 ∩ doubleQuadUnionSet p =
      ⋃ z ∈ inertQuadFinset p,
        tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p (liftZMod p z) := by
    simp only [doubleQuadUnionSet, Set.inter_iUnion]
  have hdisj : (inertQuadFinset p : Set (ZMod p)).PairwiseDisjoint
      (fun z ↦ tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p (liftZMod p z)) :=
    fun z₁ hz₁ z₂ hz₂ hne ↦
      (pairwiseDisjoint_doubleQuad hp2 hz₁ hz₂ hne).mono Set.inter_subset_right
        Set.inter_subset_right
  have hmeas : ∀ z ∈ inertQuadFinset p,
      MeasurableSet (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p (liftZMod p z)) :=
    fun z _ ↦ (measurableSet_tracelessIrreducibleMonicSet p 4).inter
      (measurableSet_doubleQuadTracelessSet p (liftZMod p z))
  have hne_top : ∀ z ∈ inertQuadFinset p,
      padicIntPiHaar p 3
        (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p (liftZMod p z)) ≠ ∞ :=
    fun z _ ↦ measure_ne_top _ _
  rw [hinter, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum hne_top]
  have hterm : ∀ z ∈ inertQuadFinset p,
      (padicIntPiHaar p 3
        (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadTracelessSet p (liftZMod p z))).toReal =
        (2 * (p : ℝ) ^ 2 + 1) / (2 * (p : ℝ) ^ 3 * ((p : ℝ) ^ 2 + 1)) := by
    intro z hz
    rw [mem_inertQuadFinset] at hz
    have hζ : Irreducible (X ^ 2 + C (PadicInt.toZMod (liftZMod p z)) : (ZMod p)[X]) := by
      simpa only [toZMod_liftZMod] using hz
    exact padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadTracelessSet hp2 hζ
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_inertQuadFinset hp2]
  have hp2_1_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hp_pos.ne', hp2_1_ne]
  ring

private def singleSlopeFour1Set (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  {c | ((p : ℤ_[p]) ∣ c 0 ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ c 0) ∧
    (p : ℤ_[p]) ∣ c 1 ∧ (p : ℤ_[p]) ∣ c 2}

private def singleSlopeFour3Set (p : ℕ) [Fact p.Prime] : Set (Fin 3 → ℤ_[p]) :=
  {c | ((p : ℤ_[p]) ^ 3 ∣ c 0 ∧ ¬ (p : ℤ_[p]) ^ 4 ∣ c 0) ∧
    (p : ℤ_[p]) ^ 3 ∣ c 1 ∧ (p : ℤ_[p]) ^ 2 ∣ c 2}

private def fourBox (p e₁ e₂ : ℕ) [Fact p.Prime] (i : Fin 3) : Set ℤ_[p] :=
  match i with
  | ⟨0, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ e₁ ∣ x ∧ ¬ (p : ℤ_[p]) ^ (e₁ + 1) ∣ x}
  | ⟨1, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ e₁ ∣ x}
  | ⟨2, _⟩ => {x : ℤ_[p] | (p : ℤ_[p]) ^ e₂ ∣ x}

private theorem singleSlopeFour1Set_eq_pi (p : ℕ) [Fact p.Prime] :
    singleSlopeFour1Set p = Set.univ.pi (fourBox p 1 1) := by
  ext c
  simp only [singleSlopeFour1Set, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, fourBox, pow_one, Set.mem_ofPred_eq]
  rfl

private theorem singleSlopeFour3Set_eq_pi (p : ℕ) [Fact p.Prime] :
    singleSlopeFour3Set p = Set.univ.pi (fourBox p 3 2) := by
  ext c
  simp only [singleSlopeFour3Set, Set.mem_univ_pi, Fin.forall_fin_succ, Fin.isValue,
    IsEmpty.forall_iff, and_true, fourBox, Set.mem_ofPred_eq]
  rfl

private theorem measurableSet_dvd_pow4 (p k : ℕ) [Fact p.Prime] :
    MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} := by
  have heq : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = PadicInt.toZModPow k ⁻¹' {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [heq]
  exact measurableSet_toZModPow_preimage_singleton k 0

private theorem measurableSet_fourBox (p e₁ e₂ : ℕ) [Fact p.Prime] (i : Fin 3) :
    MeasurableSet (fourBox p e₁ e₂ i) := by
  fin_cases i
  · exact (measurableSet_dvd_pow4 p e₁).diff (measurableSet_dvd_pow4 p (e₁ + 1))
  · exact measurableSet_dvd_pow4 p e₁
  · exact measurableSet_dvd_pow4 p e₂

private theorem padicIntPiHaar_fourBox (p e₁ e₂ : ℕ) [Fact p.Prime] :
    padicIntPiHaar p 3 (Set.univ.pi (fourBox p e₁ e₂)) =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (2 * e₁ + e₂ + 1) := by
  rw [padicIntPiHaar_def, Measure.pi_pi, Fin.prod_univ_three]
  change padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ e₁ ∣ x ∧ ¬ (p : ℤ_[p]) ^ (e₁ + 1) ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ e₁ ∣ x} *
      padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ e₂ ∣ x} =
    ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (2 * e₁ + e₂ + 1)
  rw [padicIntHaar_exact_pow_dvd e₁, padicIntHaar_dvd_pow e₁, padicIntHaar_dvd_pow e₂,
    mul_assoc, mul_assoc, ← pow_add, ← pow_add,
    show e₁ + 1 + (e₁ + e₂) = 2 * e₁ + e₂ + 1 by omega]

private theorem measurableSet_singleSlopeFour1Set (p : ℕ) [Fact p.Prime] :
    MeasurableSet (singleSlopeFour1Set p) := by
  rw [singleSlopeFour1Set_eq_pi]
  exact MeasurableSet.univ_pi (measurableSet_fourBox p 1 1)

private theorem measurableSet_singleSlopeFour3Set (p : ℕ) [Fact p.Prime] :
    MeasurableSet (singleSlopeFour3Set p) := by
  rw [singleSlopeFour3Set_eq_pi]
  exact MeasurableSet.univ_pi (measurableSet_fourBox p 3 2)

private theorem padicIntPiHaar_singleSlopeFour1Set (p : ℕ) [Fact p.Prime] :
    (padicIntPiHaar p 3 (singleSlopeFour1Set p)).toReal =
      ((p : ℝ) - 1) / (p : ℝ) ^ 4 := by
  have hp : p.Prime := Fact.out
  rw [singleSlopeFour1Set_eq_pi, padicIntPiHaar_fourBox,
    show 2 * 1 + 1 + 1 = 4 by decide, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pred hp.pos,
    inv_pow, div_eq_mul_inv]

private theorem padicIntPiHaar_singleSlopeFour3Set (p : ℕ) [Fact p.Prime] :
    (padicIntPiHaar p 3 (singleSlopeFour3Set p)).toReal =
      ((p : ℝ) - 1) / (p : ℝ) ^ 9 := by
  have hp : p.Prime := Fact.out
  rw [singleSlopeFour3Set_eq_pi, padicIntPiHaar_fourBox,
    show 2 * 3 + 2 + 1 = 9 by decide, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pred hp.pos,
    inv_pow, div_eq_mul_inv]

private theorem irreducible_of_mem_singleSlopeFour1Set {p : ℕ} [Fact p.Prime]
    {c : Fin 3 → ℤ_[p]} (hc : c ∈ singleSlopeFour1Set p) :
    Irreducible (tracelessMonicOfCoeff 4 c) := by
  have h0 : (p : ℤ_[p]) ^ 1 ∣ (tracelessMonicOfCoeff 4 c).coeff 0 := by
    simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩] using hc.1.1
  have h0_not : ¬ (p : ℤ_[p]) ^ (1 + 1) ∣ (tracelessMonicOfCoeff 4 c).coeff 0 := by
    simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩] using hc.1.2
  refine irreducible_of_single_slope_coprime (monic_tracelessMonicOfCoeff 4 c)
    (natDegree_tracelessMonicOfCoeff 4 c) (by decide) le_rfl (by decide) h0 h0_not
    fun i hi ↦ ?_
  interval_cases i
  · exact ⟨1, h0, by decide⟩
  · exact ⟨1, by simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨1, by decide⟩] using hc.2.1,
      by decide⟩
  · exact ⟨1, by simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩] using hc.2.2,
      by decide⟩
  · exact ⟨1, by simp [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4)], by decide⟩

private theorem irreducible_of_mem_singleSlopeFour3Set {p : ℕ} [Fact p.Prime]
    {c : Fin 3 → ℤ_[p]} (hc : c ∈ singleSlopeFour3Set p) :
    Irreducible (tracelessMonicOfCoeff 4 c) := by
  have h0 : (p : ℤ_[p]) ^ 3 ∣ (tracelessMonicOfCoeff 4 c).coeff 0 := by
    simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩] using hc.1.1
  have h0_not : ¬ (p : ℤ_[p]) ^ (3 + 1) ∣ (tracelessMonicOfCoeff 4 c).coeff 0 := by
    simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩] using hc.1.2
  refine irreducible_of_single_slope_coprime (monic_tracelessMonicOfCoeff 4 c)
    (natDegree_tracelessMonicOfCoeff 4 c) (by decide) (by decide) (by decide) h0 h0_not
    fun i hi ↦ ?_
  interval_cases i
  · exact ⟨3, h0, by decide⟩
  · exact ⟨3, by simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨1, by decide⟩] using hc.2.1,
      by decide⟩
  · exact ⟨2, by simpa [coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨2, by decide⟩] using hc.2.2,
      by decide⟩
  · exact ⟨1, by simp [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4)], by decide⟩

end QuarticPartition

/-! ### 2. Exact Classification and `Theorem \ref{theoremquartics}` -/

section TheoremQuartics

private theorem pow_dvd_of_norm_pow_four_le {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {m k : ℕ}
    (h : ‖x‖ ^ 4 ≤ (p : ℝ) ^ (-(m : ℤ))) (hmk : 4 * k ≤ m + 3) :
    (p : ℤ_[p]) ^ k ∣ x := by
  by_cases hx0 : x = 0
  · subst hx0
    exact dvd_zero _
  · have hp : p.Prime := Fact.out
    have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hxQ0 : (x : ℚ_[p]) ≠ 0 := fun h0 ↦ hx0 (Subtype.ext h0)
    set v : ℤ := (x : ℚ_[p]).valuation
    have hval : ‖x‖ = (p : ℝ) ^ (-v) := by
      rw [PadicInt.norm_def]
      exact Padic.norm_eq_zpow_neg_valuation hxQ0
    rw [hval, ← zpow_natCast ((p : ℝ) ^ (-v)) 4, ← zpow_mul] at h
    have hexp : -v * (4 : ℤ) ≤ -(m : ℤ) := (zpow_le_zpow_iff_right₀ hp_gt1).mp h
    have hvk : (k : ℤ) ≤ v := by omega
    rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, hval]
    exact zpow_le_zpow_right₀ hp_gt1.le (by omega)

private theorem padicInt_norm_eq_zpow_neg_iff4 {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} {k : ℕ} :
    ‖x‖ = (p : ℝ) ^ (-(k : ℤ)) ↔ (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x := by
  have hp : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt1
  simp only [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, not_le]
  refine ⟨fun hx ↦ ⟨hx.le, hx ▸ zpow_lt_zpow_right₀ hp_gt1 (by omega)⟩, fun ⟨hle, hgt⟩ ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := (zpow_pos hp_pos _).trans hgt
  have hx0 : (x : ℚ_[p]) ≠ 0 := fun h0 ↦ by
    have hn0 : ‖x‖ = 0 := by simp [PadicInt.norm_def, h0]
    linarith
  have hnorm_val : ‖x‖ = (p : ℝ) ^ (-(x : ℚ_[p]).valuation) := by
    rw [PadicInt.norm_def]
    exact Padic.norm_eq_zpow_neg_valuation hx0
  rw [hnorm_val] at hle hgt ⊢
  have h1 : -((k + 1 : ℕ) : ℤ) < -(x : ℚ_[p]).valuation :=
    (zpow_lt_zpow_iff_right₀ hp_gt1).mp hgt
  have h2 : -(x : ℚ_[p]).valuation ≤ -(k : ℤ) :=
    (zpow_le_zpow_iff_right₀ hp_gt1).mp hle
  have hexp : -(x : ℚ_[p]).valuation = -(k : ℤ) := by omega
  rw [hexp]

private theorem exists_coprime_or_primePow_four {K : Type*} [Field K] {f₀ : K[X]}
    (hf₀ : f₀.Monic) (hf₀_deg : f₀.natDegree = 4) (hnot : ¬ Irreducible f₀) :
    (∃ g₀ h₀ : K[X], g₀.Monic ∧ h₀.Monic ∧ IsCoprime g₀ h₀ ∧
      1 ≤ g₀.natDegree ∧ 1 ≤ h₀.natDegree ∧ f₀ = g₀ * h₀) ∨
      (∃ π₀ : K[X], π₀.Monic ∧ Irreducible π₀ ∧
        ((π₀.natDegree = 2 ∧ f₀ = π₀ ^ 2) ∨ (π₀.natDegree = 1 ∧ f₀ = π₀ ^ 4))) := by
  classical
  let _ := Classical.decEq K
  by_cases hsub : Subsingleton f₀.Factors
  · refine Or.inr ?_
    have hnu : ¬ IsUnit f₀ := fun hu ↦ by
      have h0 := natDegree_eq_zero_of_isUnit hu
      omega
    obtain ⟨q, hq, e, hqf⟩ := Factors.subsingleton_iff_exists_associated_pow.mp hsub
    obtain ⟨π⟩ := Factors.nonempty hnu
    set π₀ : K[X] := (π : K[X])
    have hπ₀_mon : π₀.Monic := π.monic
    have hπ₀_irr : Irreducible π₀ := π.irreducible
    have hπq : π₀ ∣ q := π.prime.dvd_of_dvd_pow (π.dvd.trans hqf.symm.dvd)
    have hpow_assoc : Associated (π₀ ^ e) f₀ := by
      have hassoc : Associated π₀ q := hπ₀_irr.associated_of_dvd hq hπq
      have hpow : ∀ m : ℕ, Associated (π₀ ^ m) (q ^ m) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul_mul hassoc
      exact (hpow e).trans hqf
    have hf₀_eq : π₀ ^ e = f₀ := eq_of_monic_of_associated (hπ₀_mon.pow e) hf₀ hpow_assoc
    have hed : e * π₀.natDegree = 4 := by
      rw [← hf₀_deg, ← hf₀_eq, natDegree_pow']
      simp [hπ₀_mon.leadingCoeff]
    have hπ₀_pos : 1 ≤ π₀.natDegree := hπ₀_irr.natDegree_pos
    have he1 : e ≠ 1 := by
      rintro rfl
      rw [pow_one] at hf₀_eq
      exact hnot (hf₀_eq ▸ hπ₀_irr)
    refine ⟨π₀, hπ₀_mon, hπ₀_irr, ?_⟩
    have he_pos : 1 ≤ e := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hed
    have hed_le : e ≤ 4 := by nlinarith
    have hdeg_le : π₀.natDegree ≤ 4 := by nlinarith
    interval_cases e
    · exact absurd rfl he1
    · exact Or.inl ⟨by omega, hf₀_eq.symm⟩
    · exfalso; omega
    · exact Or.inr ⟨by omega, hf₀_eq.symm⟩
  · classical
    let M := UniqueFactorizationMonoid.normalizedFactors f₀
    have hnt : Nontrivial f₀.Factors := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨π₁, π₂, hne⟩ := exists_pair_ne f₀.Factors
    let p₁ : K[X] := (π₁ : K[X])
    let p₂ : K[X] := (π₂ : K[X])
    have hp₁M : p₁ ∈ M :=
      (Polynomial.mem_normalizedFactors_iff hf₀.ne_zero).mpr ⟨π₁.irreducible, π₁.monic, π₁.dvd⟩
    have hp₂M : p₂ ∈ M :=
      (Polynomial.mem_normalizedFactors_iff hf₀.ne_zero).mpr ⟨π₂.irreducible, π₂.monic, π₂.dvd⟩
    let M₁ := M.filter (· = p₁)
    let M₂ := M.filter (· ≠ p₁)
    have hM_mon : ∀ q ∈ M, q.Monic := fun q hq ↦
      (Polynomial.normalize_eq_self_iff_monic
        (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor q hq)
    have hprod_mon : ∀ s : Multiset K[X], (∀ q ∈ s, q.Monic) → s.prod.Monic := fun s hs ↦ by
      induction s using Multiset.induction with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.prod_cons]
        exact (hs a (Multiset.mem_cons_self a s)).mul
          (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))
    have hg : M₁.prod.Monic := hprod_mon M₁ fun q hq ↦ hM_mon q (Multiset.mem_filter.mp hq).1
    have hh : M₂.prod.Monic := hprod_mon M₂ fun q hq ↦ hM_mon q (Multiset.mem_filter.mp hq).1
    have hprod_eq : M.prod = f₀ := eq_of_monic_of_associated (hprod_mon M hM_mon) hf₀
      (UniqueFactorizationMonoid.prod_normalizedFactors hf₀.ne_zero)
    have hfgh : f₀ = M₁.prod * M₂.prod := by
      rw [← Multiset.prod_add, Multiset.filter_add_not, hprod_eq]
    have hp₁_dvd : p₁ ∣ M₁.prod := Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hp₁M, rfl⟩)
    have hp₂_dvd : p₂ ∣ M₂.prod := Multiset.dvd_prod
      (Multiset.mem_filter.mpr ⟨hp₂M, fun heq ↦ hne (Subtype.ext heq.symm)⟩)
    have hp₁_ndvd : ¬ (p₁ ∣ M₂.prod) := by
      intro hdvd
      obtain ⟨q, hqM₂, hp₁q⟩ := π₁.prime.exists_mem_multiset_dvd hdvd
      have hqM := (Multiset.mem_filter.mp hqM₂).1
      exact (Multiset.mem_filter.mp hqM₂).2 (eq_of_monic_of_associated π₁.monic (hM_mon q hqM)
        (π₁.irreducible.associated_of_dvd
          (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hqM) hp₁q)).symm
    have hM₁_sub : ∀ a ∈ M₁, a = p₁ := fun a ha ↦ (Multiset.mem_filter.mp ha).2
    have hcop_prod : ∀ s : Multiset K[X], (∀ a ∈ s, a = p₁) → IsCoprime s.prod M₂.prod := by
      have hcop1 : IsCoprime p₁ M₂.prod := π₁.irreducible.coprime_iff_not_dvd.mpr hp₁_ndvd
      intro s hs
      induction s using Multiset.induction with
      | empty => simpa using isCoprime_one_left
      | cons a s ih =>
        rw [Multiset.prod_cons]
        have ha : a = p₁ := hs a (Multiset.mem_cons_self a s)
        exact (ha ▸ hcop1).mul_left (ih fun q hq ↦ hs q (Multiset.mem_cons_of_mem hq))
    have hcop_M₁ : IsCoprime M₁.prod M₂.prod := hcop_prod M₁ hM₁_sub
    exact Or.inl ⟨M₁.prod, M₂.prod, hg, hh, hcop_M₁,
      π₁.irreducible.natDegree_pos.trans_le (Polynomial.natDegree_le_of_dvd hp₁_dvd hg.ne_zero),
      π₂.irreducible.natDegree_pos.trans_le (Polynomial.natDegree_le_of_dvd hp₂_dvd hh.ne_zero),
      hfgh⟩

private theorem map_toZMod_eq_of_traceless_quartic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c : Fin 3 → ℤ_[p]} (hirr : Irreducible (tracelessMonicOfCoeff 4 c))
    (hnot_mod : ¬ Irreducible ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod)) :
    (∃ z ∈ inertQuadFinset p, c ∈ doubleQuadTracelessSet p (liftZMod p z)) ∨
      (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod = X ^ 4 := by
  set f := tracelessMonicOfCoeff 4 c
  have hf : f.Monic := monic_tracelessMonicOfCoeff 4 c
  have hf_deg : f.natDegree = 4 := natDegree_tracelessMonicOfCoeff 4 c
  set f₀ : (ZMod p)[X] := f.map PadicInt.toZMod
  have hf₀ : f₀.Monic := hf.map PadicInt.toZMod
  have hf₀_deg : f₀.natDegree = 4 := by rw [hf.natDegree_map, hf_deg]
  have hf₀_tr : f₀.coeff 3 = 0 := by
    dsimp only [f₀, f]
    rw [coeff_map, coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4), map_zero]
  rcases exists_coprime_or_primePow_four hf₀ hf₀_deg hnot_mod with
    ⟨g₀, h₀, hg₀, hh₀, hcop₀, hg₀1, hh₀1, hfac⟩ |
    ⟨π₀, hπ₀_mon, hπ₀_irr, ⟨hπ₀_deg, hf₀_eq⟩ | ⟨hπ₀_deg, hf₀_eq⟩⟩
  · exact absurd hirr
      (not_irreducible_of_map_toZMod_eq_mul_isCoprime hf hg₀ hh₀ hcop₀ hg₀1 hh₀1 hfac)
  · refine Or.inl ?_
    have hπ₀_eq : π₀ = X ^ 2 + C (π₀.coeff 1) * X + C (π₀.coeff 0) := by
      ext m
      rcases lt_trichotomy m 2 with hm | rfl | hm
      · interval_cases m <;> simp
      · simp [hπ₀_deg ▸ hπ₀_mon.coeff_natDegree]
      · rw [coeff_eq_zero_of_natDegree_lt (hπ₀_deg ▸ hm)]
        have hdeg_rhs : (X ^ 2 + C (π₀.coeff 1) * X + C (π₀.coeff 0)).natDegree ≤ 2 := by
          compute_degree!
        rw [coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hm)]
    have hcoeff3 : ((π₀ ^ 2).coeff 3) = 2 * π₀.coeff 1 := by
      conv_lhs => rw [hπ₀_eq]
      have hexp : (X ^ 2 + C (π₀.coeff 1) * X + C (π₀.coeff 0)) ^ 2 =
          X ^ 4 + C (2 * π₀.coeff 1) * X ^ 3 +
            C (2 * π₀.coeff 0 + π₀.coeff 1 ^ 2) * X ^ 2 +
            C (2 * π₀.coeff 1 * π₀.coeff 0) * X + C (π₀.coeff 0 ^ 2) := by
        simp only [map_add, map_mul, map_pow, map_ofNat]
        ring
      rw [hexp]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hπ₁_zero : π₀.coeff 1 = 0 := by
      have h0 : 2 * π₀.coeff 1 = 0 := by rw [← hcoeff3, ← hf₀_eq, hf₀_tr]
      exact (mul_eq_zero.mp h0).resolve_left (two_ne_zero_zmod hp2)
    have hπ_quad : π₀ = X ^ 2 + C (π₀.coeff 0) := by
      conv_lhs => rw [hπ₀_eq]
      rw [hπ₁_zero, map_zero, zero_mul, add_zero]
    refine ⟨π₀.coeff 0, (mem_inertQuadFinset _).mpr (hπ_quad ▸ hπ₀_irr), ?_⟩
    have hmap_dq : ((X ^ 2 + C (liftZMod p (π₀.coeff 0))) ^ 2).map PadicInt.toZMod =
        π₀ ^ 2 := by
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        toZMod_liftZMod, ← hπ_quad]
    rw [mem_doubleQuadTracelessSet, hmap_dq]
    exact hf₀_eq
  · refine Or.inr ?_
    have hπ₀_eq : π₀ = X + C (π₀.coeff 0) := by
      ext m
      rcases lt_trichotomy m 1 with hm | rfl | hm
      · obtain rfl : m = 0 := by omega
        simp
      · simp [hπ₀_deg ▸ hπ₀_mon.coeff_natDegree]
      · rw [coeff_eq_zero_of_natDegree_lt (hπ₀_deg ▸ hm)]
        have hdeg_rhs : (X + C (π₀.coeff 0)).natDegree ≤ 1 := by compute_degree!
        rw [coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hm)]
    have hcoeff3 : ((π₀ ^ 4).coeff 3) = 4 * π₀.coeff 0 := by
      conv_lhs => rw [hπ₀_eq]
      have hexp : (X + C (π₀.coeff 0)) ^ 4 =
          X ^ 4 + C (4 * π₀.coeff 0) * X ^ 3 + C (6 * π₀.coeff 0 ^ 2) * X ^ 2 +
            C (4 * π₀.coeff 0 ^ 3) * X + C (π₀.coeff 0 ^ 4) := by
        simp only [map_mul, map_pow, map_ofNat]
        ring
      rw [hexp]
      simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have h4_ne : (4 : ZMod p) ≠ 0 := by
      rw [show (4 : ZMod p) = 2 * 2 by ring]
      exact mul_ne_zero (two_ne_zero_zmod hp2) (two_ne_zero_zmod hp2)
    have hπ₀_c0 : π₀.coeff 0 = 0 := by
      have h0 : 4 * π₀.coeff 0 = 0 := by rw [← hcoeff3, ← hf₀_eq, hf₀_tr]
      exact (mul_eq_zero.mp h0).resolve_left h4_ne
    rw [hf₀_eq, hπ₀_eq, hπ₀_c0, map_zero, add_zero]

private theorem not_dvd_c0_of_mem_doubleQuadUnionSet {p : ℕ} [Fact p.Prime] {c : Fin 3 → ℤ_[p]}
    (hc : c ∈ doubleQuadUnionSet p) : ¬ (p : ℤ_[p]) ∣ c 0 := by
  simp only [doubleQuadUnionSet, Set.mem_iUnion, exists_prop] at hc
  obtain ⟨z, hz, hc_z⟩ := hc
  rw [mem_inertQuadFinset] at hz
  intro hc0_dvd
  have hc0_map : PadicInt.toZMod (c 0) = 0 := (toZMod_eq_zero_iff_dvd4 _).mpr hc0_dvd
  have h0_eq := congrArg (fun q : (ZMod p)[X] ↦ q.coeff 0) (mem_doubleQuadTracelessSet.mp hc_z)
  have hlhs : ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod).coeff 0 = 0 := by
    rw [coeff_map]
    simpa [hc0_map] using congrArg PadicInt.toZMod (coeff_tracelessMonicOfCoeff_lt (n := 4) c 0)
  simp only [hlhs, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
    toZMod_liftZMod, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C,
    zero_pow two_ne_zero, zero_add] at h0_eq
  have hz0 : z = 0 := sq_eq_zero_iff.mp h0_eq.symm
  have hX2 : Irreducible (X ^ 2 : (ZMod p)[X]) := by simpa [hz0] using hz
  exact not_irreducible_pow (by decide) hX2

private theorem irreducible_of_modIrred4_contr {p : ℕ} [Fact p.Prime] {c : Fin 3 → ℤ_[p]}
    (hmod : c ∈ modIrreducibleTraceless4Set p) (hdvd0 : (p : ℤ_[p]) ∣ c 0)
    (hdvd1 : (p : ℤ_[p]) ∣ c 1) (hdvd2 : (p : ℤ_[p]) ∣ c 2) : False := by
  have hmap_zero : (fun j : Fin 3 ↦ PadicInt.toZMod (c j)) = fun _ ↦ 0 := by
    ext j
    rw [toZMod_eq_zero_iff_dvd4]
    fin_cases j <;> assumption
  have hmap_X4 : (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod = X ^ 4 := by
    rw [map_tracelessMonicOfCoeff, hmap_zero]
    ext m
    rcases lt_trichotomy m 3 with hm | rfl | hm
    · rw [coeff_tracelessMonicOfCoeff_lt _ ⟨m, hm⟩, coeff_X_pow]; simp [show m ≠ 4 by omega]
    · rw [coeff_tracelessMonicOfCoeff_sub_one (by decide : 1 ≤ 4), coeff_X_pow]; simp
    · rcases eq_or_lt_of_le (show 4 ≤ m by omega) with rfl | hm4
      · rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, coeff_X_pow]; simp
      · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_tracelessMonicOfCoeff 4 _).trans_lt hm4),
          coeff_X_pow]; simp [show m ≠ 4 by omega]
  change Irreducible ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod) at hmod
  rw [hmap_X4] at hmod
  exact not_irreducible_pow (by decide) hmod

private theorem sdiff_aboveNewtonDiagonalSet_four_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    tracelessIrreducibleMonicSet p 4 \ aboveNewtonDiagonalSet p 4 =
      modIrreducibleTraceless4Set p ∪
        (tracelessIrreducibleMonicSet p 4 ∩ doubleQuadUnionSet p) ∪
        (tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p) ∪
        singleSlopeFour1Set p ∪
        singleSlopeFour3Set p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  ext c
  constructor
  · rintro ⟨hc_irr, hc_not_above⟩
    have hirr : Irreducible (tracelessMonicOfCoeff 4 c) :=
      mem_tracelessIrreducibleMonicSet.mp hc_irr
    by_cases hmod : Irreducible ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hmod)))
    · rcases map_toZMod_eq_of_traceless_quartic hp2 hirr hmod with
        ⟨z, hz, hc_dq⟩ | hmap_X4
      · exact Or.inl (Or.inl (Or.inl (Or.inr
          ⟨hc_irr, Set.mem_biUnion hz hc_dq⟩)))
      · have hp_dvd : ∀ i : Fin 3, (p : ℤ_[p]) ∣ c i := fun i ↦ by
          rw [← toZMod_eq_zero_iff_dvd4]
          have hi := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (i : ℕ)) hmap_X4
          rw [coeff_map, coeff_tracelessMonicOfCoeff_lt, coeff_X_pow] at hi
          have hi_ne : (i : ℕ) ≠ 4 := by omega
          simpa [hi_ne] using hi
        have hc0_ne : c 0 ≠ 0 := by
          intro hc0_eq
          have hf0_eq : (tracelessMonicOfCoeff 4 c).coeff 0 = 0 := by
            simpa [hc0_eq] using coeff_tracelessMonicOfCoeff_lt (n := 4) c 0
          obtain ⟨q, hq⟩ := X_dvd_iff.mpr hf0_eq
          rcases hirr.isUnit_or_isUnit hq with hXu | hqu
          · have h0 := natDegree_eq_zero_of_isUnit hXu
            simp at h0
          · have hq0 := natDegree_eq_zero_of_isUnit hqu
            have hq_ne : q ≠ 0 := by
              rintro rfl
              rw [mul_zero] at hq
              have hdeg := congrArg natDegree hq
              rw [natDegree_tracelessMonicOfCoeff, natDegree_zero] at hdeg
              omega
            have hdeg_mul : (tracelessMonicOfCoeff 4 c).natDegree = q.natDegree + 1 := by
              rw [hq, natDegree_X_mul hq_ne]
            rw [natDegree_tracelessMonicOfCoeff, hq0] at hdeg_mul
            omega
        have hc0_Q : (c 0 : ℚ_[p]) ≠ 0 := fun h0 ↦ hc0_ne (Subtype.ext h0)
        have hc0_lt1 : ‖c 0‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr (hp_dvd 0)
        have hc0_val_eq : ‖c 0‖ = (p : ℝ) ^ (-(c 0 : ℚ_[p]).valuation) := by
          rw [PadicInt.norm_def]
          exact Padic.norm_eq_zpow_neg_valuation hc0_Q
        have hc0_val_pos : 0 < (c 0 : ℚ_[p]).valuation := by
          rw [hc0_val_eq] at hc0_lt1
          have h1 : -(c 0 : ℚ_[p]).valuation < 0 :=
            (zpow_lt_one_iff_right₀ hp_gt1).mp hc0_lt1
          omega
        let e : ℕ := (c 0 : ℚ_[p]).valuation.natAbs
        have he_pos : 1 ≤ e := by omega
        have he_cast : ((e : ℕ) : ℤ) = (c 0 : ℚ_[p]).valuation :=
          Int.natAbs_of_nonneg (by omega)
        have hc0_norm_e : ‖c 0‖ = (p : ℝ) ^ (-(e : ℤ)) := by
          rw [hc0_val_eq, ← he_cast]
        have hc0_exact := padicInt_norm_eq_zpow_neg_iff4.mp hc0_norm_e
        have hvieta : ∀ (j : Fin 3),
            ‖c j‖ ^ 4 ≤ (p : ℝ) ^ (-((e * (4 - (j : ℕ)) : ℕ) : ℤ)) := fun j ↦ by
          have hj_lt : (j : ℕ) < 4 := by omega
          have h1 := norm_coeff_pow_le_of_irreducible (by decide : 1 ≤ 4)
            (monic_tracelessMonicOfCoeff 4 c) (natDegree_tracelessMonicOfCoeff 4 c)
            hirr (j : ℕ) hj_lt
          rw [coeff_tracelessMonicOfCoeff_lt (n := 4) c j,
            coeff_tracelessMonicOfCoeff_lt (n := 4) c ⟨0, by decide⟩] at h1
          have hc0_norm : ‖(c 0 : ℚ_[p])‖ = (p : ℝ) ^ (-(e : ℤ)) := hc0_norm_e
          change ‖c j‖ ^ 4 ≤ ‖(c 0 : ℚ_[p])‖ ^ (4 - (j : ℕ)) at h1
          rw [hc0_norm, ← zpow_natCast ((p : ℝ) ^ (-(e : ℤ))) (4 - (j : ℕ)),
            ← zpow_mul] at h1
          refine h1.trans_eq ?_
          congr 1
          push_cast
          ring
        have he_lt4 : e < 4 := by
          by_contra hge
          have he4 : 4 ≤ e := not_lt.mp hge
          apply hc_not_above
          intro j
          refine pow_dvd_of_norm_pow_four_le (hvieta j) ?_
          nlinarith [j.2]
        interval_cases e
        · exact Or.inl (Or.inr ⟨⟨by simpa using hc0_exact.1, hc0_exact.2⟩,
            hp_dvd 1, hp_dvd 2⟩)
        · have hc1 : (p : ℤ_[p]) ^ 2 ∣ c 1 :=
            pow_dvd_of_norm_pow_four_le (hvieta 1) (by decide)
          have hc2 : (p : ℤ_[p]) ∣ c 2 := by
            simpa using hp_dvd 2
          exact Or.inl (Or.inl (Or.inr ⟨hc_irr, ⟨hc0_exact, hc1, hc2⟩⟩))
        · have hc1 : (p : ℤ_[p]) ^ 3 ∣ c 1 :=
            pow_dvd_of_norm_pow_four_le (hvieta 1) (by decide)
          have hc2 : (p : ℤ_[p]) ^ 2 ∣ c 2 :=
            pow_dvd_of_norm_pow_four_le (hvieta 2) (by decide)
          exact Or.inr ⟨hc0_exact, hc1, hc2⟩
  · have not_above_of_not_p4 : ∀ {c : Fin 3 → ℤ_[p]}, ¬ (p : ℤ_[p]) ^ 4 ∣ c 0 →
        c ∉ aboveNewtonDiagonalSet p 4 := fun hnot habove ↦ hnot (by simpa using habove 0)
    rintro ((((hmod | ⟨hc_irr, hc_dq⟩) | ⟨hc_irr, hc_sh⟩) | hc1) | hc3)
    · have hirr_f : Irreducible (tracelessMonicOfCoeff 4 c) := by
        by_contra hred
        obtain ⟨g, h, hg, hh, hg1, hh1, hgh⟩ :=
          (not_irreducible_iff_exists_monic_mul (monic_tracelessMonicOfCoeff 4 c)
            (by rw [natDegree_tracelessMonicOfCoeff]; decide)).mp hred
        have hmap_gh : (tracelessMonicOfCoeff 4 c).map PadicInt.toZMod =
            g.map PadicInt.toZMod * h.map PadicInt.toZMod := by
          rw [← hgh, Polynomial.map_mul]
        rcases hmod.isUnit_or_isUnit hmap_gh with hu | hu
        · have h0 := natDegree_eq_zero_of_isUnit hu; rw [hg.natDegree_map] at h0; omega
        · have h0 := natDegree_eq_zero_of_isUnit hu; rw [hh.natDegree_map] at h0; omega
      refine ⟨hirr_f, fun habove ↦ irreducible_of_modIrred4_contr hmod ?_ ?_ ?_⟩
      · simpa using (pow_dvd_pow (p : ℤ_[p]) (by decide : 1 ≤ 4)).trans (by simpa using habove 0)
      · simpa using (pow_dvd_pow (p : ℤ_[p]) (by decide : 1 ≤ 3)).trans (by simpa using habove 1)
      · simpa using (pow_dvd_pow (p : ℤ_[p]) (by decide : 1 ≤ 2)).trans (by simpa using habove 2)
    · refine ⟨hc_irr, fun habove ↦ not_dvd_c0_of_mem_doubleQuadUnionSet hc_dq ?_⟩
      simpa using (pow_dvd_pow (p : ℤ_[p]) (by decide : 1 ≤ 4)).trans (by simpa using habove 0)
    · exact ⟨hc_irr, not_above_of_not_p4 fun h4 ↦ hc_sh.1.2
        ((pow_dvd_pow (p : ℤ_[p]) (by decide : 3 ≤ 4)).trans h4)⟩
    · exact ⟨irreducible_of_mem_singleSlopeFour1Set hc1, not_above_of_not_p4 fun h4 ↦ hc1.1.2
        ((pow_dvd_pow (p : ℤ_[p]) (by decide : 2 ≤ 4)).trans h4)⟩
    · exact ⟨irreducible_of_mem_singleSlopeFour3Set hc3, not_above_of_not_p4 hc3.1.2⟩

/-- **Quartic irreducible proportion theorem**: for any odd prime `p ≠ 2`, the Haar proportion of
monic quartic polynomials in `ℤ_[p][X]` which are irreducible equals
`(p^12 + p^11 + 2*p^10 + 4*p^9 - 2*p^8 + p^7 + 3*p^6 - 6*p^5 + 6*p^4 - 4*p^3 - 2*p^2 - 4) /`
`(4 * (p + 1) * (p^2 + 1) * (p^9 - 1))`. -/
theorem theoremquartics {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    irreducibleMonicProportion p 4 =
      ((p : ℝ) ^ 12 + (p : ℝ) ^ 11 + 2 * (p : ℝ) ^ 10 + 4 * (p : ℝ) ^ 9 -
          2 * (p : ℝ) ^ 8 + (p : ℝ) ^ 7 + 3 * (p : ℝ) ^ 6 - 6 * (p : ℝ) ^ 5 +
          6 * (p : ℝ) ^ 4 - 4 * (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - 4) /
        (4 * ((p : ℝ) + 1) * ((p : ℝ) ^ 2 + 1) * ((p : ℝ) ^ 9 - 1)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [lemmaS (by decide : 2 ≤ 4) (coprime_four_prime hp2),
    sdiff_aboveNewtonDiagonalSet_four_eq hp2,
    padicIntPiHaar_compl_aboveNewtonDiagonalSet (by decide : 2 ≤ 4)]
  set A₁ := modIrreducibleTraceless4Set p
  set A₂ := tracelessIrreducibleMonicSet p 4 ∩ doubleQuadUnionSet p
  set A₃ := tracelessIrreducibleMonicSet p 4 ∩ slopeHalfQuarticSet p
  set A₄ := singleSlopeFour1Set p
  set A₅ := singleSlopeFour3Set p
  have hmeas₁ : MeasurableSet A₁ := measurableSet_modIrreducibleTraceless4Set p
  have hmeas₂ : MeasurableSet A₂ :=
    (measurableSet_tracelessIrreducibleMonicSet p 4).inter (measurableSet_doubleQuadUnionSet p)
  have hmeas₃ : MeasurableSet A₃ :=
    (measurableSet_tracelessIrreducibleMonicSet p 4).inter (measurableSet_slopeHalfQuarticSet p)
  have hmeas₄ : MeasurableSet A₄ := measurableSet_singleSlopeFour1Set p
  have hmeas₅ : MeasurableSet A₅ := measurableSet_singleSlopeFour3Set p
  have hdisj₁₂ : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    intro c h1 ⟨_, h2⟩
    simp only [doubleQuadUnionSet, Set.mem_iUnion, exists_prop] at h2
    obtain ⟨z, _, hc_z⟩ := h2
    have hsq : ((tracelessMonicOfCoeff 4 c).map PadicInt.toZMod) =
        (X ^ 2 + C z) * (X ^ 2 + C z) := by
      rw [← sq]
      simpa only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
        toZMod_liftZMod] using mem_doubleQuadTracelessSet.mp hc_z
    rcases h1.isUnit_or_isUnit hsq with hu | hu <;>
      · have h0 := natDegree_eq_zero_of_isUnit hu
        rw [natDegree_X_pow_add_C] at h0
        omega
  have hdisj₁₂₃ : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Set.disjoint_left]
    rintro c (h1 | ⟨_, h2⟩) ⟨_, h3⟩
    · exact irreducible_of_modIrred4_contr h1
        ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans h3.1.1)
        ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans h3.2.1) h3.2.2
    · exact not_dvd_c0_of_mem_doubleQuadUnionSet h2
        ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans h3.1.1)
  have hdisj₁₂₃₄ : Disjoint (A₁ ∪ A₂ ∪ A₃) A₄ := by
    rw [Set.disjoint_left]
    rintro c ((h1 | ⟨_, h2⟩) | ⟨_, h3⟩) h4
    · exact irreducible_of_modIrred4_contr h1 h4.1.1 h4.2.1 h4.2.2
    · exact not_dvd_c0_of_mem_doubleQuadUnionSet h2 h4.1.1
    · exact h4.1.2 h3.1.1
  have hdisj₁₂₃₄₅ : Disjoint (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅ := by
    rw [Set.disjoint_left]
    rintro c (((h1 | ⟨_, h2⟩) | ⟨_, h3⟩) | h4) h5
    · exact irreducible_of_modIrred4_contr h1
        ((dvd_pow_self (p : ℤ_[p]) (by decide : 3 ≠ 0)).trans h5.1.1)
        ((dvd_pow_self (p : ℤ_[p]) (by decide : 3 ≠ 0)).trans h5.2.1)
        ((dvd_pow_self (p : ℤ_[p]) two_ne_zero).trans h5.2.2)
    · exact not_dvd_c0_of_mem_doubleQuadUnionSet h2
        ((dvd_pow_self (p : ℤ_[p]) (by decide : 3 ≠ 0)).trans h5.1.1)
    · exact h3.1.2 h5.1.1
    · exact h4.1.2 ((pow_dvd_pow (p : ℤ_[p]) (by decide : 2 ≤ 3)).trans h5.1.1)
  have hnum_meas :
      padicIntPiHaar p 3 (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) =
        padicIntPiHaar p 3 A₁ + padicIntPiHaar p 3 A₂ +
          padicIntPiHaar p 3 A₃ + padicIntPiHaar p 3 A₄ + padicIntPiHaar p 3 A₅ := by
    rw [measure_union hdisj₁₂₃₄₅ hmeas₅, measure_union hdisj₁₂₃₄ hmeas₄,
      measure_union hdisj₁₂₃ hmeas₃, measure_union hdisj₁₂ hmeas₂]
  have hnum_real :
      (padicIntPiHaar p 3 (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅)).toReal =
        (padicIntPiHaar p 3 A₁).toReal + (padicIntPiHaar p 3 A₂).toReal +
          (padicIntPiHaar p 3 A₃).toReal + (padicIntPiHaar p 3 A₄).toReal +
          (padicIntPiHaar p 3 A₅).toReal := by
    rw [hnum_meas, ENNReal.toReal_add (by simp [measure_ne_top]) (measure_ne_top _ _),
      ENNReal.toReal_add (by simp [measure_ne_top]) (measure_ne_top _ _),
      ENNReal.toReal_add (by simp [measure_ne_top]) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  have hden_le : (p : ℝ≥0∞)⁻¹ ^ (4 * (4 + 1) / 2 - 1) ≤ 1 :=
    pow_le_one' (ENNReal.inv_le_one.mpr (by exact_mod_cast hp.one_le)) _
  have hden_real :
      (1 - (p : ℝ≥0∞)⁻¹ ^ (4 * (4 + 1) / 2 - 1)).toReal = 1 - (p : ℝ)⁻¹ ^ 9 := by
    rw [show 4 * (4 + 1) / 2 - 1 = 9 by decide,
      ENNReal.toReal_sub_of_le hden_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [hnum_real, hden_real,
    padicIntPiHaar_modIrreducibleTraceless4Set hp2,
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_doubleQuadUnionSet hp2,
    padicIntPiHaar_tracelessIrreducibleMonicSet_inter_slopeHalfQuarticSet hp2,
    padicIntPiHaar_singleSlopeFour1Set,
    padicIntPiHaar_singleSlopeFour3Set]
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hp2_1_ne : (p : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have hp9_ne : (p : ℝ) ^ 9 - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hp_gt1 (by decide)).ne'
  have hden_ne : 1 - (p : ℝ)⁻¹ ^ 9 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ (inv_nonneg.mpr hp_pos.le)
      (inv_lt_one_of_one_lt₀ hp_gt1) (by decide)).ne'
  field_simp [hp_pos.ne', hp1_ne, hp2_1_ne, hp9_ne, hden_ne]
  ring

end TheoremQuartics

end Papers.arxiv_2408_10534
