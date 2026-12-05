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
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Haar Measure, Cylinder Decomposition, and Trace Reduction on `p`-adic Polynomials

This module establishes the Borel probability Haar measure on `ℤ_[p]` and `Fin n → ℤ_[p]`,
identifies monic polynomials of degree `n` over `ℤ_[p]` with their lower coefficient tuples via
`TauCeti.Polynomial.monicOfCoeff`, proves exact cylinder-set measure identities and openness of the
irreducible locus, and formalizes the shift and trace-elimination results of `arXiv:2408.10534`
(Section 2):

* `Papers.arxiv_2408_10534.lemmaMap`: shift invariance of irreducibility and Borel Haar measure
  under `f(X) ↦ f(X + a)`.
* `Papers.arxiv_2408_10534.lemmatrace`: equality of the irreducible proportion among all monic
  degree-`n` polynomials and among traceless monic degree-`n` polynomials when `Nat.Coprime n p`.
* `Papers.arxiv_2408_10534.lemmaSrThesis`: Möbius inversion formula for the number of traceless
  monic irreducible degree-`n` polynomials over `ZMod p` when `Nat.Coprime n p` (with the
  typographical `q^d` in display `(2)` read as `p^d` per `ν'(n) = ν(n) / p`).

## Source correspondence

* `new.tex`:
  * `Lemma \ref{lemmaMap}`: `lemmaMap`.
  * `Corollary \ref{lemmatrace}`: `lemmatrace`.
  * `Lemma \ref{lemmaSrThesis}`: `lemmaSrThesis_int`, `lemmaSrThesis`.

## Formalization Notes

* Display `(2)` in `Lemma \ref{lemmaSrThesis}` (`new.tex`, line 175) prints `q^d` where `p^d` is
  intended (matching display `(1)` and `\nu'(n) = \nu(n) / p`); `lemmaSrThesis_int` and
  `lemmaSrThesis` formalize the formula with `(p : ℤ) ^ d` and `(p : ℝ) ^ d`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial TauCeti TauCeti.Polynomial
open scoped ArithmeticFunction.Moebius ENNReal Pointwise Topology

namespace Papers.arxiv_2408_10534

/-! ### 1. Borel Structure and Normalized Probability Haar Measure -/

section HaarMeasure

/-- Borel measurable space on `ℤ_[p]`. -/
@[implicit_reducible]
noncomputable def padicIntMeasurableSpace (p : ℕ) [Fact p.Prime] : MeasurableSpace ℤ_[p] :=
  borel ℤ_[p]

/-- Scoped Borel measurable space instance on `ℤ_[p]`. -/
noncomputable scoped instance instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace ℤ_[p] :=
  padicIntMeasurableSpace p

/-- Scoped `BorelSpace` instance on `ℤ_[p]`. -/
scoped instance instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] :
    BorelSpace ℤ_[p] :=
  ⟨rfl⟩

/-- Normalized probability Haar measure on `ℤ_[p]`, assigning measure `1` to `Set.univ`. -/
noncomputable def padicIntHaar (p : ℕ) [Fact p.Prime] : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

/-- Definitional unfolding lemma for `padicIntHaar`. -/
theorem padicIntHaar_def (p : ℕ) [Fact p.Prime] :
    padicIntHaar p = Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p]) :=
  rfl

/-- `padicIntHaar p` is an additive Haar measure on `ℤ_[p]`. -/
scoped instance instIsAddHaarMeasurePadicIntHaar (p : ℕ) [Fact p.Prime] :
    (padicIntHaar p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `padicIntHaar p` is a probability measure on `ℤ_[p]`. -/
scoped instance instIsProbabilityMeasurePadicIntHaar (p : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (padicIntHaar p) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- Normalized product Haar probability measure on `Fin n → ℤ_[p]`. -/
noncomputable def padicIntPiHaar (p n : ℕ) [Fact p.Prime] : Measure (Fin n → ℤ_[p]) :=
  Measure.pi fun _ : Fin n ↦ padicIntHaar p

/-- Definitional unfolding lemma for `padicIntPiHaar`. -/
theorem padicIntPiHaar_def (p n : ℕ) [Fact p.Prime] :
    padicIntPiHaar p n = Measure.pi fun _ : Fin n ↦ padicIntHaar p :=
  rfl

/-- `padicIntPiHaar p n` is a probability measure on `Fin n → ℤ_[p]`. -/
scoped instance instIsProbabilityMeasurePadicIntPiHaar (p n : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (padicIntPiHaar p n) :=
  Measure.pi.instIsProbabilityMeasure _

/-- `padicIntPiHaar p n` is left-translation invariant on `Fin n → ℤ_[p]`. -/
scoped instance instIsAddLeftInvariantPadicIntPiHaar (p n : ℕ) [Fact p.Prime] :
    (padicIntPiHaar p n).IsAddLeftInvariant :=
  ⟨fun y ↦ by
    change Measure.map (fun (a : Fin n → ℤ_[p]) (i : Fin n) ↦ y i + a i) (padicIntPiHaar p n) =
      padicIntPiHaar p n
    rw [padicIntPiHaar_def,
      Measure.pi_map_pi (fun i ↦ (measurable_const_add (y i)).aemeasurable)]
    exact congrArg Measure.pi (funext fun i ↦ map_add_left_eq_self (padicIntHaar p) (y i))⟩

end HaarMeasure

/-! ### 2. Monic Polynomials, Traceless Monics, and Gauss's Lemma -/

section MonicSets

/-- Extend `c : Fin (n - 1) → R` to `Fin n → R` by placing `0` in the `X ^ (n - 1)` slot. -/
def tracelessLift {R : Type*} [Zero R] (n : ℕ) (c : Fin (n - 1) → R) : Fin n → R :=
  fun i ↦ if h : (i : ℕ) < n - 1 then c ⟨i, h⟩ else 0

@[simp]
theorem tracelessLift_lt {R : Type*} [Zero R] {n : ℕ} (c : Fin (n - 1) → R)
    {i : Fin n} (hi : (i : ℕ) < n - 1) :
    tracelessLift n c i = c ⟨i, hi⟩ := by
  simp [tracelessLift, hi]

@[simp]
theorem tracelessLift_self {R : Type*} [Zero R] {n : ℕ} (hn : 1 ≤ n) (c : Fin (n - 1) → R) :
    tracelessLift n c ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0 := by
  simp [tracelessLift]

/-- The monic degree-`n` polynomial over `R` with prescribed lower coefficients
`c : Fin (n - 1) → R` and vanishing `X ^ (n - 1)` coefficient (for `n ≥ 2`, and `X` for `n = 1`).
-/
noncomputable def tracelessMonicOfCoeff {R : Type*} [CommSemiring R] (n : ℕ)
    (c : Fin (n - 1) → R) : R[X] :=
  monicOfCoeff (tracelessLift n c)

/-- Definitional unfolding for `tracelessMonicOfCoeff`. -/
theorem tracelessMonicOfCoeff_def {R : Type*} [CommSemiring R] (n : ℕ)
    (c : Fin (n - 1) → R) :
    tracelessMonicOfCoeff n c = monicOfCoeff (tracelessLift n c) :=
  rfl

@[simp]
theorem monic_tracelessMonicOfCoeff {R : Type*} [CommSemiring R] (n : ℕ)
    (c : Fin (n - 1) → R) :
    (tracelessMonicOfCoeff n c).Monic :=
  monic_monicOfCoeff _

@[simp]
theorem natDegree_tracelessMonicOfCoeff {R : Type*} [CommSemiring R] [Nontrivial R] (n : ℕ)
    (c : Fin (n - 1) → R) :
    (tracelessMonicOfCoeff n c).natDegree = n :=
  natDegree_monicOfCoeff _

@[simp]
theorem coeff_tracelessMonicOfCoeff_lt {R : Type*} [CommSemiring R] {n : ℕ}
    (c : Fin (n - 1) → R) (j : Fin (n - 1)) :
    (tracelessMonicOfCoeff n c).coeff (j : ℕ) = c j := by
  have hj : (j : ℕ) < n := lt_of_lt_of_le j.2 (Nat.sub_le n 1)
  simpa [tracelessMonicOfCoeff_def, j.2] using coeff_monicOfCoeff (tracelessLift n c) ⟨j, hj⟩

@[simp]
theorem coeff_tracelessMonicOfCoeff_sub_one {R : Type*} [CommSemiring R] {n : ℕ} (hn : 1 ≤ n)
    (c : Fin (n - 1) → R) :
    (tracelessMonicOfCoeff n c).coeff (n - 1) = 0 := by
  have hlt : n - 1 < n := Nat.sub_lt hn Nat.one_pos
  rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff (tracelessLift n c) ⟨n - 1, hlt⟩]
  exact tracelessLift_self hn c

@[simp]
theorem map_tracelessMonicOfCoeff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (n : ℕ) (c : Fin (n - 1) → R) :
    (tracelessMonicOfCoeff n c).map φ = tracelessMonicOfCoeff n (fun j ↦ φ (c j)) := by
  rw [tracelessMonicOfCoeff_def, map_monicOfCoeff, tracelessMonicOfCoeff_def]
  congr 1
  ext i
  by_cases hi : (i : ℕ) < n - 1
  · simp [hi]
  · simp [tracelessLift, hi]

/-- Set of coefficient tuples `c : Fin n → ℤ_[p]` whose monic polynomial `monicOfCoeff c` is
irreducible in `ℤ_[p][X]`. -/
def irreducibleMonicSet (p n : ℕ) [Fact p.Prime] : Set (Fin n → ℤ_[p]) :=
  {c | Irreducible (monicOfCoeff c)}

@[simp]
theorem mem_irreducibleMonicSet {p n : ℕ} [Fact p.Prime] {c : Fin n → ℤ_[p]} :
    c ∈ irreducibleMonicSet p n ↔ Irreducible (monicOfCoeff c) :=
  Iff.rfl

/-- Proportion (Haar measure in `Fin n → ℤ_[p]`) of monic degree-`n` polynomials in `ℤ_[p][X]`
which are irreducible. -/
noncomputable def irreducibleMonicProportion (p n : ℕ) [Fact p.Prime] : ℝ :=
  (padicIntPiHaar p n (irreducibleMonicSet p n)).toReal

/-- Definitional unfolding for `irreducibleMonicProportion`. -/
theorem irreducibleMonicProportion_def (p n : ℕ) [Fact p.Prime] :
    irreducibleMonicProportion p n = (padicIntPiHaar p n (irreducibleMonicSet p n)).toReal :=
  rfl

/-- Set of coefficient tuples `c : Fin (n - 1) → ℤ_[p]` whose traceless monic degree-`n`
polynomial `tracelessMonicOfCoeff n c` is irreducible in `ℤ_[p][X]`. -/
def tracelessIrreducibleMonicSet (p n : ℕ) [Fact p.Prime] : Set (Fin (n - 1) → ℤ_[p]) :=
  {c | Irreducible (tracelessMonicOfCoeff n c)}

@[simp]
theorem mem_tracelessIrreducibleMonicSet {p n : ℕ} [Fact p.Prime] {c : Fin (n - 1) → ℤ_[p]} :
    c ∈ tracelessIrreducibleMonicSet p n ↔ Irreducible (tracelessMonicOfCoeff n c) :=
  Iff.rfl

/-- Proportion (Haar measure in `Fin (n - 1) → ℤ_[p]`) of traceless monic degree-`n` polynomials
in `ℤ_[p][X]` which are irreducible. -/
noncomputable def tracelessIrreducibleMonicProportion (p n : ℕ) [Fact p.Prime] : ℝ :=
  (padicIntPiHaar p (n - 1) (tracelessIrreducibleMonicSet p n)).toReal

/-- Definitional unfolding for `tracelessIrreducibleMonicProportion`. -/
theorem tracelessIrreducibleMonicProportion_def (p n : ℕ) [Fact p.Prime] :
    tracelessIrreducibleMonicProportion p n =
      (padicIntPiHaar p (n - 1) (tracelessIrreducibleMonicSet p n)).toReal :=
  rfl

/-- **Gauss's Lemma** for monic polynomials over `ℤ_[p]`: irreducibility in `ℤ_[p][X]` is
equivalent to irreducibility in `ℚ_[p][X]`. -/
theorem irreducible_iff_irreducible_map_padic {p : ℕ} [Fact p.Prime] {f : ℤ_[p][X]}
    (hf : f.Monic) :
    Irreducible f ↔ Irreducible (f.map (algebraMap ℤ_[p] ℚ_[p])) :=
  hf.irreducible_iff_irreducible_map_fraction_map

/-- Over an integral domain, a monic polynomial of positive degree is reducible iff it factors as
a product of two monic polynomials of positive degrees. -/
theorem not_irreducible_iff_exists_monic_mul {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (hf : f.Monic) (hdeg : 1 ≤ f.natDegree) :
    ¬ Irreducible f ↔ ∃ g h : R[X], g.Monic ∧ h.Monic ∧
      1 ≤ g.natDegree ∧ 1 ≤ h.natDegree ∧ g * h = f := by
  refine ⟨fun hnot ↦ ?_, fun ⟨g, h, hg, hh, hg1, hh1, hgh⟩ hirr ↦ ?_⟩
  · have hnu : ¬ IsUnit f := fun hu ↦ by linarith [natDegree_eq_zero_of_isUnit hu]
    rw [irreducible_iff, not_and_or, not_not] at hnot
    have hex : ¬ ∀ a b : R[X], f = a * b → IsUnit a ∨ IsUnit b := hnot.resolve_left hnu
    push Not at hex
    obtain ⟨a, b, hab, hna, hnb⟩ := hex
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hf.leadingCoeff]
    let u : Rˣ := Units.mkOfMulEqOne a.leadingCoeff b.leadingCoeff hlead
    let g : R[X] := C ((u⁻¹ : Rˣ) : R) * a
    let h : R[X] := C (u : R) * b
    have hg : g.Monic := by
      change (C ((u⁻¹ : Rˣ) : R) * a).leadingCoeff = 1
      have ha0 : a ≠ 0 := fun h0 ↦ hf.ne_zero (by rw [hab, h0, zero_mul])
      rw [leadingCoeff_mul' (by
        rw [leadingCoeff_C]; exact mul_ne_zero (Units.ne_zero u⁻¹) (leadingCoeff_ne_zero.mpr ha0)),
        leadingCoeff_C]
      exact u.inv_mul
    have hh : h.Monic := by
      change (C (u : R) * b).leadingCoeff = 1
      have hb0 : b ≠ 0 := fun h0 ↦ hf.ne_zero (by rw [hab, h0, mul_zero])
      rw [leadingCoeff_mul' (by
        rw [leadingCoeff_C]; exact mul_ne_zero (Units.ne_zero u) (leadingCoeff_ne_zero.mpr hb0)),
        leadingCoeff_C]
      exact u.mul_inv
    have hgh : g * h = f := by
      calc g * h = C (((u⁻¹ : Rˣ) : R) * u) * (a * b) := by simp only [g, h, map_mul]; ring
        _ = f := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul, ← hab]
    have hg1 : 1 ≤ g.natDegree := by
      refine Nat.pos_of_ne_zero fun hg0 ↦ hna ?_
      have hg_eq : g = 1 := by
        rw [eq_C_of_natDegree_eq_zero hg0, ← hg0, ← leadingCoeff, hg.leadingCoeff, map_one]
      have ha_eq : a = C (u : R) := by
        calc a = C (u : R) * g := by
              simp only [g, ← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel,
                Units.val_one, map_one, one_mul]
          _ = C (u : R) := by rw [hg_eq, mul_one]
      rw [ha_eq]
      exact u.isUnit.map C
    have hh1 : 1 ≤ h.natDegree := by
      refine Nat.pos_of_ne_zero fun hh0 ↦ hnb ?_
      have hh_eq : h = 1 := by
        rw [eq_C_of_natDegree_eq_zero hh0, ← hh0, ← leadingCoeff, hh.leadingCoeff, map_one]
      have hb_eq : b = C ((u⁻¹ : Rˣ) : R) := by
        calc b = C ((u⁻¹ : Rˣ) : R) * h := by
              simp only [h, ← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, map_one, one_mul]
          _ = C ((u⁻¹ : Rˣ) : R) := by rw [hh_eq, mul_one]
      rw [hb_eq]
      exact u⁻¹.isUnit.map C
    exact ⟨g, h, hg, hh, hg1, hh1, hgh⟩
  · rcases hirr.isUnit_or_isUnit hgh.symm with hug | huh
    · linarith [natDegree_eq_zero_of_isUnit hug]
    · linarith [natDegree_eq_zero_of_isUnit huh]

end MonicSets

/-! ### 3. Cylinder Sets, Haar Measure Formulas, and Measure-Preserving Maps -/

section CylinderMeasures

/-- Kernel of `PadicInt.toZModPow k : ℤ_[p] →+ ZMod (p ^ k)` as an additive subgroup. -/
private noncomputable def toZModPowKer (p k : ℕ) [Fact p.Prime] : AddSubgroup ℤ_[p] :=
  (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toAddMonoidHom.ker

private theorem coe_toZModPowKer (p k : ℕ) [Fact p.Prime] :
    (toZModPowKer p k : Set ℤ_[p]) = {x : ℤ_[p] | ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ))} := by
  ext x
  simp only [toZModPowKer, SetLike.mem_coe, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    PadicInt.norm_le_pow_iff_mem_span_pow, Set.mem_ofPred_eq]

private theorem isClosed_toZModPowKer (p k : ℕ) [Fact p.Prime] :
    IsClosed (toZModPowKer p k : Set ℤ_[p]) := by
  rw [coe_toZModPowKer]
  exact isClosed_le continuous_norm continuous_const

private theorem measurableSet_toZModPowKer (p k : ℕ) [Fact p.Prime] :
    MeasurableSet (toZModPowKer p k : Set ℤ_[p]) :=
  (isClosed_toZModPowKer p k).measurableSet

private theorem index_toZModPowKer (p k : ℕ) [Fact p.Prime] :
    (toZModPowKer p k).index = p ^ k := by
  rw [AddSubgroup.index_eq_card]
  have hsurj :
      Function.Surjective (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toAddMonoidHom :=
    ZMod.ringHom_surjective (PadicInt.toZModPow k)
  change Nat.card (ℤ_[p] ⧸ (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)).toAddMonoidHom.ker) =
    p ^ k
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv,
    Nat.card_zmod]

private theorem finiteIndex_toZModPowKer (p k : ℕ) [Fact p.Prime] :
    (toZModPowKer p k).FiniteIndex :=
  ⟨by rw [index_toZModPowKer]; exact pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩

/-- Each residue class `PadicInt.toZModPow k ⁻¹' {r}` in `ℤ_[p]` is closed and measurable. -/
theorem measurableSet_toZModPow_preimage_singleton {p : ℕ} [Fact p.Prime] (k : ℕ)
    (r : ZMod (p ^ k)) :
    MeasurableSet (PadicInt.toZModPow k ⁻¹' {r}) := by
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow k) r
  have hcoset : PadicInt.toZModPow k ⁻¹' {PadicInt.toZModPow k a} =
      a +ᵥ (toZModPowKer p k : Set ℤ_[p]) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add,
      SetLike.mem_coe, toZModPowKer, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass]
    constructor
    · intro hx
      exact ⟨x - a, by rw [map_sub, hx, sub_self], add_sub_cancel a x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [map_add, hy, add_zero]
  rw [hcoset]
  exact (measurableSet_toZModPowKer p k).const_vadd a

/-- Each residue class `PadicInt.toZModPow k ⁻¹' {r}` in `ℤ_[p]` has Haar measure `p⁻¹ ^ k`. -/
theorem padicIntHaar_toZModPow_singleton {p : ℕ} [Fact p.Prime] (k : ℕ) (r : ZMod (p ^ k)) :
    padicIntHaar p (PadicInt.toZModPow k ⁻¹' {r}) = (p : ℝ≥0∞)⁻¹ ^ k := by
  have hfin := finiteIndex_toZModPowKer p k
  have hmul := MeasureTheory.AddSubgroup.index_mul_measure (toZModPowKer p k)
    (measurableSet_toZModPowKer p k) (padicIntHaar p)
  rw [index_toZModPowKer, measure_univ, Nat.cast_pow] at hmul
  have hp0 : (p : ℝ≥0∞) ^ k ≠ 0 :=
    pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hptop : (p : ℝ≥0∞) ^ k ≠ ∞ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
  have hker_meas : padicIntHaar p (toZModPowKer p k : Set ℤ_[p]) = (p : ℝ≥0∞)⁻¹ ^ k := by
    rw [← ENNReal.mul_left_inj hp0 hptop, mul_comm _ ((p : ℝ≥0∞) ^ k), hmul, ← mul_pow,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (ENNReal.natCast_ne_top p),
      one_pow]
  obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow k) r
  have hcoset : PadicInt.toZModPow k ⁻¹' {PadicInt.toZModPow k a} =
      a +ᵥ (toZModPowKer p k : Set ℤ_[p]) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_vadd_set, vadd_eq_add,
      SetLike.mem_coe, toZModPowKer, AddMonoidHom.mem_ker, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass]
    constructor
    · intro hx
      exact ⟨x - a, by rw [map_sub, hx, sub_self], add_sub_cancel a x⟩
    · rintro ⟨y, hy, rfl⟩
      rw [map_add, hy, add_zero]
  rw [hcoset, measure_vadd, hker_meas]

/-- The preimage in `ℤ_[p]` of a finite subset `T : Finset (ZMod (p ^ k))` has Haar measure
`T.card * p⁻¹ ^ k`. -/
theorem padicIntHaar_preimage_toZModPow {p : ℕ} [Fact p.Prime] (k : ℕ) (T : Finset (ZMod (p ^ k))) :
    padicIntHaar p (PadicInt.toZModPow k ⁻¹' (T : Set (ZMod (p ^ k)))) =
      (T.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ k := by
  have hunion : PadicInt.toZModPow k ⁻¹' (T : Set (ZMod (p ^ k))) =
      ⋃ r ∈ T, PadicInt.toZModPow k ⁻¹' {r} := by
    ext x; simp
  rw [hunion, measure_biUnion_finset]
  · simp [padicIntHaar_toZModPow_singleton]
  · intro r₁ _ r₂ _ hne
    exact Set.disjoint_left.mpr fun x h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  · intro r _
    exact measurableSet_toZModPow_preimage_singleton k r

/-- The ideal `(p ^ k) ℤ_[p]` has Haar measure `p⁻¹ ^ k` in `ℤ_[p]`. -/
theorem padicIntHaar_dvd_pow {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = (p : ℝ≥0∞)⁻¹ ^ k := by
  have heq : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} = PadicInt.toZModPow k ⁻¹' {0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rw [heq, padicIntHaar_toZModPow_singleton]

/-- The annulus `{x : ℤ_[p] | p ^ k ∣ x ∧ ¬ p ^ (k + 1) ∣ x}` has Haar measure
`(p - 1) * p⁻¹ ^ (k + 1)` in `ℤ_[p]`. -/
theorem padicIntHaar_exact_pow_dvd {p : ℕ} [Fact p.Prime] (k : ℕ) :
    padicIntHaar p {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x} =
      ((p - 1 : ℕ) : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (k + 1) := by
  have hsdiff : {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x ∧ ¬ (p : ℤ_[p]) ^ (k + 1) ∣ x} =
      {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} \ {x : ℤ_[p] | (p : ℤ_[p]) ^ (k + 1) ∣ x} := rfl
  have hsub : {x : ℤ_[p] | (p : ℤ_[p]) ^ (k + 1) ∣ x} ⊆ {x : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ x} :=
    fun x hx ↦ (pow_dvd_pow (p : ℤ_[p]) (Nat.le_succ k)).trans hx
  have hmeas : MeasurableSet {x : ℤ_[p] | (p : ℤ_[p]) ^ (k + 1) ∣ x} := by
    have heq : {x : ℤ_[p] | (p : ℤ_[p]) ^ (k + 1) ∣ x} =
        PadicInt.toZModPow (k + 1) ⁻¹' {0} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, ← RingHom.mem_ker,
        PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    rw [heq]
    exact measurableSet_toZModPow_preimage_singleton (k + 1) 0
  have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [hsdiff, measure_sdiff hsub hmeas.nullMeasurableSet (by simp [padicIntHaar_dvd_pow, hp_ne]),
    padicIntHaar_dvd_pow k, padicIntHaar_dvd_pow (k + 1)]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have h1 : (p : ℝ≥0∞)⁻¹ ^ k = (p : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (k + 1) := by
    rw [pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel hp0 hptop, one_mul]
  have hsub_cast : (p : ℝ≥0∞) - 1 = ((p - 1 : ℕ) : ℝ≥0∞) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_ne
    simp
  rw [h1]
  conv_lhs =>
    arg 2
    rw [← one_mul ((p : ℝ≥0∞)⁻¹ ^ (k + 1))]
  rw [← ENNReal.sub_mul (fun _ _ ↦ ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hp0)), hsub_cast]

/-- Product box of residue subsets at coordinate-dependent levels `k : Fin n → ℕ` has Haar
measure `∏ i, (T i).card * p⁻¹ ^ (k i)`. -/
theorem padicIntPiHaar_pi_toZModPow {p n : ℕ} [Fact p.Prime] (k : Fin n → ℕ)
    (T : ∀ i : Fin n, Finset (ZMod (p ^ (k i)))) :
    padicIntPiHaar p n
        (Set.univ.pi fun i : Fin n ↦ PadicInt.toZModPow (k i) ⁻¹' (T i : Set (ZMod (p ^ (k i))))) =
      ∏ i : Fin n, ((T i).card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (k i) := by
  rw [padicIntPiHaar_def, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ padicIntHaar_preimage_toZModPow (k i) (T i)

/-- Every uniform-level cylinder `{c | (fun i ↦ PadicInt.toZModPow k (c i)) = r}` is open and
measurable in `Fin n → ℤ_[p]`. -/
theorem isOpen_cylinder {p n : ℕ} [Fact p.Prime] (k : ℕ) (r : Fin n → ZMod (p ^ k)) :
    IsOpen {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} := by
  have heq : {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} =
      Set.univ.pi fun i : Fin n ↦ PadicInt.toZModPow k ⁻¹' {r i} := by
    ext c; simp [funext_iff]
  rw [heq]
  refine isOpen_set_pi Set.finite_univ fun i _ ↦ Metric.isOpen_iff.mpr fun x hx ↦ ?_
  refine ⟨(p : ℝ) ^ (-(k : ℤ)), zpow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _,
    fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hker : y - x ∈ RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    exact hy.le
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at hker
  exact hker.trans hx

/-- Every uniform-level cylinder in `Fin n → ℤ_[p]` is measurable. -/
theorem measurableSet_cylinder {p n : ℕ} [Fact p.Prime] (k : ℕ) (r : Fin n → ZMod (p ^ k)) :
    MeasurableSet {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} :=
  (isOpen_cylinder k r).measurableSet

/-- A single uniform-level cylinder in `Fin n → ℤ_[p]` has Haar measure `p⁻¹ ^ (n * k)`. -/
theorem padicIntPiHaar_cylinder {p n : ℕ} [Fact p.Prime] (k : ℕ)
    (r : Fin n → ZMod (p ^ k)) :
    padicIntPiHaar p n {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} =
      (p : ℝ≥0∞)⁻¹ ^ (n * k) := by
  have heq : {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} =
      Set.univ.pi fun i : Fin n ↦ PadicInt.toZModPow k ⁻¹' ({r i} : Finset (ZMod (p ^ k))) := by
    ext c
    simp [funext_iff]
  rw [heq, padicIntPiHaar_pi_toZModPow]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- A finite union of uniform-level cylinders `S : Finset (Fin n → ZMod (p ^ k))` has Haar
measure `S.card * p⁻¹ ^ (n * k)`. -/
theorem padicIntPiHaar_preimage_toZModPow {p n : ℕ} [Fact p.Prime] (k : ℕ)
    (S : Finset (Fin n → ZMod (p ^ k))) :
    padicIntPiHaar p n ((fun (c : Fin n → ℤ_[p]) (i : Fin n) ↦ PadicInt.toZModPow k (c i)) ⁻¹'
        (S : Set (Fin n → ZMod (p ^ k)))) =
      (S.card : ℝ≥0∞) * (p : ℝ≥0∞)⁻¹ ^ (n * k) := by
  have hunion : ((fun (c : Fin n → ℤ_[p]) (i : Fin n) ↦ PadicInt.toZModPow k (c i)) ⁻¹'
      (S : Set (Fin n → ZMod (p ^ k)))) =
      ⋃ r ∈ S, {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} := by
    ext c; simp
  rw [hunion, measure_biUnion_finset]
  · simp [padicIntPiHaar_cylinder]
  · intro r₁ _ r₂ _ hne
    exact Set.disjoint_left.mpr fun c h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  · intro r _
    exact measurableSet_cylinder k r

/-- The family of uniform-level cylinders in `Fin n → ℤ_[p]` forms a topological basis. -/
private theorem isTopologicalBasis_cylinders (p n : ℕ) [Fact p.Prime] :
    TopologicalSpace.IsTopologicalBasis
      {s : Set (Fin n → ℤ_[p]) | ∃ (k : ℕ) (r : Fin n → ZMod (p ^ k)),
        s = {c | (fun i ↦ PadicInt.toZModPow k (c i)) = r}} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro s ⟨k, r, rfl⟩
    exact isOpen_cylinder k r
  · intro c U hc hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU c hc
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨{d | (fun i ↦ PadicInt.toZModPow k (d i)) = fun i ↦ PadicInt.toZModPow k (c i)},
      ⟨k, fun i ↦ PadicInt.toZModPow k (c i), rfl⟩, rfl, fun d hd ↦ hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    have hi : PadicInt.toZModPow k (d i) = PadicInt.toZModPow k (c i) := congrFun hd i
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm] at hi
    exact hi.trans_lt hk

/-- Any continuous self-map of `Fin n → ℤ_[p]` descending to equivalences on `Fin n → ZMod (p ^ k)`
for every `k` preserves the normalized Haar probability measure `padicIntPiHaar p n`. -/
theorem measurePreserving_of_zmodPowEquiv {p n : ℕ} [Fact p.Prime]
    (F : (Fin n → ℤ_[p]) → (Fin n → ℤ_[p])) (hcont : Continuous F)
    (e : ∀ k : ℕ, (Fin n → ZMod (p ^ k)) ≃ (Fin n → ZMod (p ^ k)))
    (hcomm : ∀ (k : ℕ) (c : Fin n → ℤ_[p]),
      (fun i ↦ PadicInt.toZModPow k (F c i)) = e k (fun i ↦ PadicInt.toZModPow k (c i))) :
    MeasurePreserving F (padicIntPiHaar p n) (padicIntPiHaar p n) := by
  refine ⟨hcont.measurable, ?_⟩
  let C : Set (Set (Fin n → ℤ_[p])) :=
    {s | ∃ (k : ℕ) (r : Fin n → ZMod (p ^ k)),
      s = {c | (fun i ↦ PadicInt.toZModPow k (c i)) = r}}
  have hgen : (@MeasurableSpace.pi (Fin n) (fun _ ↦ ℤ_[p]) (fun _ ↦ padicIntMeasurableSpace p)) =
      MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans (isTopologicalBasis_cylinders p n).borel_eq_generateFrom
  have hpi : IsPiSystem C := by
    rintro s₁ ⟨k₁, r₁, rfl⟩ s₂ ⟨k₂, r₂, rfl⟩ ⟨c, hc₁, hc₂⟩
    rcases le_total k₁ k₂ with hk | hk
    · refine ⟨k₂, r₂, ?_⟩
      ext d
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro hd₂
      funext i
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))) (congrFun hd₂ i)
      have h2 := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₁))) (congrFun hc₂ i)
      simp only [ZMod.castHom_apply] at h1 h2
      rw [PadicInt.cast_toZModPow k₁ k₂ hk] at h1 h2
      exact h1.trans (h2.symm.trans (congrFun hc₁ i))
    · refine ⟨k₁, r₁, ?_⟩
      ext d
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hd₁
      funext i
      have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₂))) (congrFun hd₁ i)
      have h2 := congrArg (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k₂))) (congrFun hc₁ i)
      simp only [ZMod.castHom_apply] at h1 h2
      rw [PadicInt.cast_toZModPow k₂ k₁ hk] at h1 h2
      exact h1.trans (h2.symm.trans (congrFun hc₂ i))
  refine MeasureTheory.ext_of_generate_finite C hgen hpi ?_ (by simp)
  rintro s ⟨k, r, rfl⟩
  rw [Measure.map_apply hcont.measurable (measurableSet_cylinder k r)]
  have hpre : F ⁻¹' {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = r} =
      {c : Fin n → ℤ_[p] | (fun i ↦ PadicInt.toZModPow k (c i)) = (e k).symm r} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hcomm k c]
    exact (e k).eq_symm_apply.symm
  rw [hpre, padicIntPiHaar_cylinder, padicIntPiHaar_cylinder]

end CylinderMeasures

/-! ### 4. Openness and Measurability of Irreducible Monic Polynomials -/

section Openness

/-- Extract lower `n` coefficients of a polynomial in `R[X]`. -/
private def lowerCoeffs {R : Type*} [Semiring R] (n : ℕ) (f : R[X]) : Fin n → R :=
  fun i ↦ f.coeff (i : ℕ)

private theorem continuous_lowerCoeffs (p n : ℕ) [Fact p.Prime] (k : ℕ) :
    Continuous (fun ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]) ↦
      lowerCoeffs n (monicOfCoeff ab.1 * monicOfCoeff ab.2)) := by
  refine continuous_pi fun i ↦ ?_
  have hmul : ∀ ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]),
      lowerCoeffs n (monicOfCoeff ab.1 * monicOfCoeff ab.2) i =
        ∑ x ∈ Finset.antidiagonal (i : ℕ),
          (monicOfCoeff ab.1).coeff x.1 * (monicOfCoeff ab.2).coeff x.2 :=
    fun ab ↦ coeff_mul _ _ (i : ℕ)
  simp_rw [hmul]
  refine continuous_finsetSum _ fun x _ ↦ Continuous.mul ?_ ?_
  · by_cases hx : x.1 < k
    · have hcoeff : ∀ ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]),
          (monicOfCoeff ab.1).coeff x.1 = ab.1 ⟨x.1, hx⟩ :=
        fun ab ↦ coeff_monicOfCoeff ab.1 ⟨x.1, hx⟩
      simp_rw [hcoeff]
      exact (continuous_apply (⟨x.1, hx⟩ : Fin k)).comp continuous_fst
    · by_cases hxeq : x.1 = k
      · rw [hxeq]
        simp_rw [coeff_monicOfCoeff_self]
        exact continuous_const
      · have hgt : k < x.1 := lt_of_le_of_ne (not_lt.mp hx) (Ne.symm hxeq)
        have hzero : ∀ ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]),
            (monicOfCoeff ab.1).coeff x.1 = 0 :=
          fun ab ↦ coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff ab.1).trans_lt hgt)
        simp_rw [hzero]
        exact continuous_const
  · by_cases hx : x.2 < n - k
    · have hcoeff : ∀ ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]),
          (monicOfCoeff ab.2).coeff x.2 = ab.2 ⟨x.2, hx⟩ :=
        fun ab ↦ coeff_monicOfCoeff ab.2 ⟨x.2, hx⟩
      simp_rw [hcoeff]
      exact (continuous_apply (⟨x.2, hx⟩ : Fin (n - k))).comp continuous_snd
    · by_cases hxeq : x.2 = n - k
      · rw [hxeq]
        simp_rw [coeff_monicOfCoeff_self]
        exact continuous_const
      · have hgt : n - k < x.2 := lt_of_le_of_ne (not_lt.mp hx) (Ne.symm hxeq)
        have hzero : ∀ ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]),
            (monicOfCoeff ab.2).coeff x.2 = 0 :=
          fun ab ↦ coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff ab.2).trans_lt hgt)
        simp_rw [hzero]
        exact continuous_const

/-- The set of coefficient tuples `c : Fin n → ℤ_[p]` whose monic polynomial `monicOfCoeff c` is
irreducible in `ℤ_[p][X]` is open in `Fin n → ℤ_[p]`. -/
theorem isOpen_irreducibleMonicSet (p n : ℕ) [Fact p.Prime] :
    IsOpen (irreducibleMonicSet p n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : irreducibleMonicSet p 0 = ∅ := by
      ext c
      simp only [mem_irreducibleMonicSet, Set.mem_empty_iff_false, iff_false]
      have h1 : monicOfCoeff c = 1 := by
        rw [eq_C_of_natDegree_eq_zero (natDegree_monicOfCoeff c)]
        have hc0 : (monicOfCoeff c).coeff 0 = 1 := coeff_monicOfCoeff_self c
        rw [hc0, map_one]
      rw [h1]
      exact not_irreducible_one
    rw [hemp]
    exact isOpen_empty
  · rw [← isClosed_compl_iff]
    have hcomp : (irreducibleMonicSet p n)ᶜ =
        ⋃ k ∈ Finset.Icc 1 (n - 1),
          Set.range (fun ab : (Fin k → ℤ_[p]) × (Fin (n - k) → ℤ_[p]) ↦
            lowerCoeffs n (monicOfCoeff ab.1 * monicOfCoeff ab.2)) := by
      ext c
      simp only [Set.mem_compl_iff, mem_irreducibleMonicSet, Set.mem_iUnion, Finset.mem_Icc,
        Set.mem_range, exists_prop]
      rw [not_irreducible_iff_exists_monic_mul (monic_monicOfCoeff c)
        ((natDegree_monicOfCoeff c).symm ▸ hn)]
      constructor
      · rintro ⟨g, h, hg, hh, hg1, hh1, hgh⟩
        have hdeg_sum : g.natDegree + h.natDegree = n := by
          rw [← hg.natDegree_mul hh, hgh, natDegree_monicOfCoeff]
        have hh_deg : h.natDegree = n - g.natDegree := by omega
        refine ⟨g.natDegree, ⟨hg1, by omega⟩, ⟨lowerCoeffs g.natDegree g,
          lowerCoeffs (n - g.natDegree) h⟩, ?_⟩
        unfold lowerCoeffs
        rw [monicOfCoeff_coeff hg rfl, monicOfCoeff_coeff hh hh_deg, hgh]
        exact funext fun i ↦ coeff_monicOfCoeff c i
      · rintro ⟨k, ⟨hk1, hkn⟩, ⟨a, b⟩, hab⟩
        have hmon : (monicOfCoeff a * monicOfCoeff b).Monic :=
          (monic_monicOfCoeff a).mul (monic_monicOfCoeff b)
        have hdeg : (monicOfCoeff a * monicOfCoeff b).natDegree = n := by
          rw [(monic_monicOfCoeff a).natDegree_mul (monic_monicOfCoeff b), natDegree_monicOfCoeff,
            natDegree_monicOfCoeff]
          omega
        have heq : monicOfCoeff a * monicOfCoeff b = monicOfCoeff c := by
          rw [← monicOfCoeff_coeff hmon hdeg]
          exact congrArg monicOfCoeff hab
        exact ⟨monicOfCoeff a, monicOfCoeff b, monic_monicOfCoeff a, monic_monicOfCoeff b,
          by simpa using hk1, by rw [natDegree_monicOfCoeff]; omega, heq⟩
    rw [hcomp]
    refine isClosed_biUnion_finset fun k _ ↦ ?_
    exact (isCompact_range (continuous_lowerCoeffs p n k)).isClosed

/-- The set of irreducible monic degree-`n` polynomials in `Fin n → ℤ_[p]` is Borel measurable. -/
theorem measurableSet_irreducibleMonicSet (p n : ℕ) [Fact p.Prime] :
    MeasurableSet (irreducibleMonicSet p n) :=
  (isOpen_irreducibleMonicSet p n).measurableSet

/-- The map `tracelessLift n : (Fin (n - 1) → ℤ_[p]) → (Fin n → ℤ_[p])` is continuous. -/
theorem continuous_tracelessLift (p n : ℕ) [Fact p.Prime] :
    Continuous (tracelessLift n : (Fin (n - 1) → ℤ_[p]) → (Fin n → ℤ_[p])) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : (i : ℕ) < n - 1
  · simp_rw [tracelessLift_lt _ hi]
    exact continuous_apply (⟨i, hi⟩ : Fin (n - 1))
  · have hzero : ∀ c : Fin (n - 1) → ℤ_[p], tracelessLift n c i = 0 :=
      fun c ↦ by simp [tracelessLift, hi]
    simp_rw [hzero]
    exact continuous_const

/-- The set of traceless irreducible monic degree-`n` polynomials is open in `Fin (n - 1) → ℤ_[p]`.
-/
theorem isOpen_tracelessIrreducibleMonicSet (p n : ℕ) [Fact p.Prime] :
    IsOpen (tracelessIrreducibleMonicSet p n) := by
  have hpre : tracelessIrreducibleMonicSet p n =
      (tracelessLift n) ⁻¹' irreducibleMonicSet p n := by
    ext c
    simp [tracelessIrreducibleMonicSet, irreducibleMonicSet, tracelessMonicOfCoeff_def]
  rw [hpre]
  exact (isOpen_irreducibleMonicSet p n).preimage (continuous_tracelessLift p n)

/-- The set of traceless irreducible monic degree-`n` polynomials is Borel measurable. -/
theorem measurableSet_tracelessIrreducibleMonicSet (p n : ℕ) [Fact p.Prime] :
    MeasurableSet (tracelessIrreducibleMonicSet p n) :=
  (isOpen_tracelessIrreducibleMonicSet p n).measurableSet

end Openness

/-! ### 5. Shift Invariance (`lemmaMap`), Trace Elimination (`lemmatrace`), and `lemmaSrThesis` -/

section ShiftAndTrace

/-- Polynomial shift `f(X) ↦ f(X + a)`. -/
noncomputable def shiftPoly {R : Type*} [CommRing R] (a : R) (f : R[X]) : R[X] :=
  f.comp (X + C a)

theorem shiftPoly_def {R : Type*} [CommRing R] (a : R) (f : R[X]) :
    shiftPoly a f = f.comp (X + C a) :=
  rfl

@[simp]
theorem shiftPoly_add {R : Type*} [CommRing R] (a b : R) (f : R[X]) :
    shiftPoly a (shiftPoly b f) = shiftPoly (b + a) f := by
  rw [shiftPoly, shiftPoly, shiftPoly, comp_assoc, add_comp, X_comp, C_comp, add_assoc, C_add,
    add_comm (C a) (C b)]

@[simp]
theorem shiftPoly_zero {R : Type*} [CommRing R] (f : R[X]) :
    shiftPoly 0 f = f := by
  simp [shiftPoly]

@[simp]
theorem shiftPoly_one {R : Type*} [CommRing R] (a : R) :
    shiftPoly a (1 : R[X]) = 1 := by
  simp [shiftPoly]

@[simp]
theorem shiftPoly_mul {R : Type*} [CommRing R] (a : R) (f g : R[X]) :
    shiftPoly a (f * g) = shiftPoly a f * shiftPoly a g := by
  simp [shiftPoly, mul_comp]

@[simp]
theorem map_shiftPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : R) (f : R[X]) :
    (shiftPoly a f).map φ = shiftPoly (φ a) (f.map φ) := by
  simp [shiftPoly, map_comp]

theorem monic_shiftPoly {R : Type*} [CommRing R] (a : R) {f : R[X]} (hf : f.Monic) :
    (shiftPoly a f).Monic :=
  hf.comp_X_add_C a

theorem natDegree_shiftPoly {R : Type*} [CommRing R] [Nontrivial R] (a : R) (f : R[X]) :
    (shiftPoly a f).natDegree = f.natDegree := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [shiftPoly]
  · rw [shiftPoly, natDegree_comp_eq_of_mul_ne_zero]
    · rw [natDegree_X_add_C, mul_one]
    · rw [leadingCoeff_X_add_C, one_pow, mul_one]
      exact leadingCoeff_ne_zero.mpr hf

theorem isUnit_shiftPoly_iff {R : Type*} [CommRing R] (a : R) {f : R[X]} :
    IsUnit (shiftPoly a f) ↔ IsUnit f := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨⟨shiftPoly (-a) (u : R[X]), shiftPoly (-a) ((u⁻¹ : R[X]ˣ) : R[X]),
    by rw [← shiftPoly_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, shiftPoly_one],
    by rw [← shiftPoly_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, shiftPoly_one]⟩, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨⟨shiftPoly a (u : R[X]), shiftPoly a ((u⁻¹ : R[X]ˣ) : R[X]),
      by rw [← shiftPoly_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, shiftPoly_one],
      by rw [← shiftPoly_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, shiftPoly_one]⟩, ?_⟩⟩
  · change shiftPoly (-a) (u : R[X]) = f
    rw [hu, shiftPoly_add, add_neg_cancel, shiftPoly_zero]
  · change shiftPoly a (u : R[X]) = shiftPoly a f
    rw [hu]

/-- Shifting `f(X) ↦ f(X + a)` preserves irreducibility over any commutative ring. -/
theorem irreducible_shiftPoly_iff {R : Type*} [CommRing R] (a : R) {f : R[X]} :
    Irreducible (shiftPoly a f) ↔ Irreducible f := by
  suffices h : ∀ (b : R) (g : R[X]), Irreducible g → Irreducible (shiftPoly b g) from
    ⟨fun hg ↦ by simpa using h (-a) (shiftPoly a f) hg, h a f⟩
  intro b g hg
  refine ⟨(isUnit_shiftPoly_iff b).not.mpr hg.not_isUnit, fun p q hpq ↦ ?_⟩
  have hg_eq : g = shiftPoly (-b) p * shiftPoly (-b) q := by
    rw [← shiftPoly_mul, ← hpq, shiftPoly_add, add_neg_cancel, shiftPoly_zero]
  exact (hg.isUnit_or_isUnit hg_eq).imp (isUnit_shiftPoly_iff (-b)).mp
    (isUnit_shiftPoly_iff (-b)).mp

private theorem coeff_X_add_C_pow_eq {R : Type*} [CommRing R] (a : R) (k m : ℕ) :
    ((X + C a : R[X]) ^ k).coeff m =
      if m ≤ k then (Nat.choose k m : R) * a ^ (k - m) else 0 := by
  rw [add_pow, finsetSum_coeff]
  have hterm : ∀ x : ℕ, (X ^ x * C a ^ (k - x) * (k.choose x : R[X])).coeff m =
      if x = m then (Nat.choose k m : R) * a ^ (k - m) else 0 := by
    intro x
    have hcast : ((Nat.choose k x : ℕ) : R[X]) = C (Nat.choose k x : R) :=
      (map_natCast (C : R →+* R[X]) _).symm
    have heq : (X ^ x * C a ^ (k - x) * (k.choose x : R[X])) =
        C ((Nat.choose k x : R) * a ^ (k - x)) * X ^ x := by
      rw [hcast, ← C_pow, mul_assoc, ← map_mul, mul_comm (X ^ x), mul_comm (a ^ (k - x))]
    rw [heq, coeff_C_mul_X_pow]
    by_cases hxm : m = x
    · subst hxm; simp
    · have hmx : x ≠ m := fun h ↦ hxm h.symm
      simp [hxm, hmx]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]

private theorem coeff_shiftPoly_of_natDegree_le {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (a : R) (m : ℕ) :
    (shiftPoly a f).coeff m =
      ∑ k ∈ Finset.range (n + 1), f.coeff k * ((X + C a : R[X]) ^ k).coeff m := by
  have hsum : f = ∑ k ∈ Finset.range (n + 1), C (f.coeff k) * X ^ k :=
    as_sum_range_C_mul_X_pow' f (Nat.lt_succ_of_le hdeg)
  conv_lhs => rw [hsum, shiftPoly, sum_comp, finsetSum_coeff]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [C_comp, pow_comp]

private theorem coeff_shiftPoly_self_of_monic {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (hcn : f.coeff n = 1) (a : R) :
    (shiftPoly a f).coeff n = 1 := by
  rw [coeff_shiftPoly_of_natDegree_le hdeg a n,
    Finset.sum_eq_single n (fun k hk _ ↦ ?_) (by simp)]
  · simp [hcn, coeff_X_add_C_pow_eq]
  · rw [Finset.mem_range] at hk
    simp [coeff_X_add_C_pow_eq, show ¬ n ≤ k by omega]

private theorem coeff_shiftPoly_eq_zero_of_lt {R : Type*} [CommRing R] {f : R[X]} {n : ℕ}
    (hdeg : f.natDegree ≤ n) (a : R) {m : ℕ} (hm : n < m) :
    (shiftPoly a f).coeff m = 0 := by
  rw [coeff_shiftPoly_of_natDegree_le hdeg a m]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  simp [coeff_X_add_C_pow_eq, show ¬ m ≤ k by omega]

private theorem coeff_shiftPoly_sub_one_of_natDegree_le {R : Type*} [CommRing R] {f : R[X]}
    {n : ℕ} (hn : 1 ≤ n) (hdeg : f.natDegree ≤ n) (a : R) :
    (shiftPoly a f).coeff (n - 1) = f.coeff (n - 1) + (n : R) * a * f.coeff n := by
  rw [coeff_shiftPoly_of_natDegree_le hdeg a (n - 1), Finset.sum_range_succ, add_comm]
  have hsum : ∑ k ∈ Finset.range n, f.coeff k * ((X + C a : R[X]) ^ k).coeff (n - 1) =
      f.coeff (n - 1) * ((X + C a : R[X]) ^ (n - 1)).coeff (n - 1) := by
    rw [Finset.sum_eq_single (n - 1) (fun k hk _ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.sub_lt hn one_pos)) h)]
    rw [Finset.mem_range] at hk
    simp [coeff_X_add_C_pow_eq, show ¬ n - 1 ≤ k by omega]
  have hsub : n - (n - 1) = 1 := by omega
  have hchoose : n.choose (n - 1) = n := by
    rw [Nat.choose_symm hn, Nat.choose_one_right]
  rw [hsum]
  simp only [coeff_X_add_C_pow_eq, le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, tsub_self,
    pow_zero, mul_one, Nat.sub_le n 1, hsub, hchoose, pow_one]
  ring

/-- Action of the shift `f(X) ↦ f(X + a)` on lower coefficient tuples `Fin n → R` of monic
degree-`n` polynomials. -/
noncomputable def shiftCoeffs {R : Type*} [CommRing R] (n : ℕ) (a : R) (c : Fin n → R) :
    Fin n → R :=
  fun i ↦ (shiftPoly a (monicOfCoeff c)).coeff (i : ℕ)

theorem shiftCoeffs_def {R : Type*} [CommRing R] (n : ℕ) (a : R) (c : Fin n → R) :
    shiftCoeffs n a c = fun i : Fin n ↦ (shiftPoly a (monicOfCoeff c)).coeff (i : ℕ) :=
  rfl

private theorem natDegree_monicOfCoeff_le {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    (monicOfCoeff c).natDegree ≤ n := by
  nontriviality R
  exact (natDegree_monicOfCoeff c).le

@[simp]
theorem monicOfCoeff_shiftCoeffs {R : Type*} [CommRing R] (n : ℕ) (a : R) (c : Fin n → R) :
    monicOfCoeff (shiftCoeffs n a c) = shiftPoly a (monicOfCoeff c) := by
  ext m
  rcases lt_trichotomy m n with hm | rfl | hm
  · exact coeff_monicOfCoeff (shiftCoeffs n a c) ⟨m, hm⟩
  · rw [coeff_monicOfCoeff_self, coeff_shiftPoly_self_of_monic (natDegree_monicOfCoeff_le c)
      (coeff_monicOfCoeff_self c) a]
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff_le _).trans_lt hm),
      coeff_shiftPoly_eq_zero_of_lt (natDegree_monicOfCoeff_le c) a hm]

@[simp]
theorem shiftCoeffs_add {R : Type*} [CommRing R] (n : ℕ) (a b : R) (c : Fin n → R) :
    shiftCoeffs n a (shiftCoeffs n b c) = shiftCoeffs n (b + a) c := by
  ext i
  rw [shiftCoeffs_def, monicOfCoeff_shiftCoeffs, shiftPoly_add, ← shiftCoeffs_def]

@[simp]
theorem shiftCoeffs_zero {R : Type*} [CommRing R] (n : ℕ) (c : Fin n → R) :
    shiftCoeffs n 0 c = c := by
  ext i
  rw [shiftCoeffs_def, shiftPoly_zero]
  exact coeff_monicOfCoeff c i

theorem map_shiftCoeffs {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ) (a : R)
    (c : Fin n → R) :
    (fun i ↦ φ (shiftCoeffs n a c i)) = shiftCoeffs n (φ a) (fun i ↦ φ (c i)) := by
  ext i
  dsimp only [shiftCoeffs_def]
  rw [← coeff_map, map_shiftPoly, map_monicOfCoeff]

theorem continuous_shiftCoeffs (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    Continuous (shiftCoeffs n a) := by
  refine continuous_pi fun i ↦ ?_
  have hcoeff : ∀ c : Fin n → ℤ_[p],
      shiftCoeffs n a c i =
        ∑ k ∈ Finset.range (n + 1),
          (monicOfCoeff c).coeff k * ((X + C a : ℤ_[p][X]) ^ k).coeff (i : ℕ) :=
    fun c ↦ coeff_shiftPoly_of_natDegree_le (natDegree_monicOfCoeff_le c) a (i : ℕ)
  simp_rw [hcoeff]
  refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ continuous_const
  by_cases hk : k < n
  · have hc : ∀ c : Fin n → ℤ_[p], (monicOfCoeff c).coeff k = c ⟨k, hk⟩ :=
      fun c ↦ coeff_monicOfCoeff c ⟨k, hk⟩
    simp_rw [hc]
    exact continuous_apply (⟨k, hk⟩ : Fin n)
  · by_cases hkeq : k = n
    · subst hkeq
      simp_rw [coeff_monicOfCoeff_self]
      exact continuous_const
    · have hc : ∀ c : Fin n → ℤ_[p], (monicOfCoeff c).coeff k = 0 :=
        fun c ↦ coeff_eq_zero_of_natDegree_lt
          ((natDegree_monicOfCoeff c).trans_lt (lt_of_le_of_ne (not_lt.mp hk) (Ne.symm hkeq)))
      simp_rw [hc]
      exact continuous_const

/-- The shift `f(X) ↦ f(X + a)` as a homeomorphism on `Fin n → ℤ_[p]`. -/
noncomputable def shiftCoeffsHomeomorph (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    (Fin n → ℤ_[p]) ≃ₜ (Fin n → ℤ_[p]) where
  toFun := shiftCoeffs n a
  invFun := shiftCoeffs n (-a)
  left_inv c := by rw [shiftCoeffs_add, add_neg_cancel, shiftCoeffs_zero]
  right_inv c := by rw [shiftCoeffs_add, neg_add_cancel, shiftCoeffs_zero]
  continuous_toFun := continuous_shiftCoeffs p n a
  continuous_invFun := continuous_shiftCoeffs p n (-a)

/-- Shifting `f(X) ↦ f(X + a)` preserves the Borel Haar probability measure `padicIntPiHaar p n`.
-/
theorem measurePreserving_shiftCoeffs (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    MeasurePreserving (shiftCoeffs n a) (padicIntPiHaar p n) (padicIntPiHaar p n) := by
  refine measurePreserving_of_zmodPowEquiv (shiftCoeffs n a) (continuous_shiftCoeffs p n a)
    (fun k ↦ {
      toFun := shiftCoeffs n (PadicInt.toZModPow k a)
      invFun := shiftCoeffs n (-PadicInt.toZModPow k a)
      left_inv := fun r ↦ by rw [shiftCoeffs_add, add_neg_cancel, shiftCoeffs_zero]
      right_inv := fun r ↦ by rw [shiftCoeffs_add, neg_add_cancel, shiftCoeffs_zero]
    }) (fun k c ↦ map_shiftCoeffs (PadicInt.toZModPow k) n a c)

/-- For every `a : ℤ_[p]`, the translation `f(X) ↦ f(X + a)` is a homeomorphism on
`Fin n → ℤ_[p]` that preserves irreducibility and preserves the Borel Haar probability measure
of all open (and measurable) sets. -/
theorem lemmaMap (p n : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    (∀ f : ℤ_[p][X], Irreducible (shiftPoly a f) ↔ Irreducible f) ∧
      (∀ c : Fin n → ℤ_[p],
        shiftCoeffs n a c ∈ irreducibleMonicSet p n ↔ c ∈ irreducibleMonicSet p n) ∧
      (∀ s : Set (Fin n → ℤ_[p]), IsOpen s →
        padicIntPiHaar p n (shiftCoeffs n a ⁻¹' s) = padicIntPiHaar p n s) ∧
      (∀ s : Set (Fin n → ℤ_[p]), IsOpen s →
        padicIntPiHaar p n (shiftCoeffs n a '' s) = padicIntPiHaar p n s) := by
  refine ⟨fun f ↦ irreducible_shiftPoly_iff a, fun c ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp only [mem_irreducibleMonicSet, monicOfCoeff_shiftCoeffs, irreducible_shiftPoly_iff]
  · exact (measurePreserving_shiftCoeffs p n a).measure_preimage hs.measurableSet.nullMeasurableSet
  · have himg : shiftCoeffs n a '' s = shiftCoeffs n (-a) ⁻¹' s := by
      ext c
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨d, hd, rfl⟩
        rwa [shiftCoeffs_add, add_neg_cancel, shiftCoeffs_zero]
      · intro hc
        exact ⟨shiftCoeffs n (-a) c, hc, by rw [shiftCoeffs_add, neg_add_cancel, shiftCoeffs_zero]⟩
    rw [himg]
    exact (measurePreserving_shiftCoeffs p n (-a)).measure_preimage
      hs.measurableSet.nullMeasurableSet

private noncomputable def splitTraceR {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (u : Rˣ) (c : Fin n → R) : Fin n → R :=
  let d : Fin (n - 1) → R := fun j ↦ c ⟨j, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  let a : R := ((u⁻¹ : Rˣ) : R) * c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
  shiftCoeffs n a (tracelessLift n d)

private noncomputable def unsplitTraceR {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (u : Rˣ) (c : Fin n → R) : Fin n → R :=
  let a : R := ((u⁻¹ : Rˣ) : R) * c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
  fun i ↦ if _ : (i : ℕ) < n - 1 then (shiftPoly (-a) (monicOfCoeff c)).coeff (i : ℕ) else
    c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩

private theorem unsplitTraceR_splitTraceR {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (u : Rˣ) (hu : (u : R) = n) (c : Fin n → R) :
    unsplitTraceR hn u (splitTraceR hn u c) = c := by
  set d : Fin (n - 1) → R := fun j ↦ c ⟨j, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  set c_last : R := c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
  set a : R := ((u⁻¹ : Rˣ) : R) * c_last
  set c' : Fin n → R := shiftCoeffs n a (tracelessLift n d)
  have hdeg_tr : (tracelessMonicOfCoeff n d).natDegree ≤ n := by
    nontriviality R
    exact (natDegree_tracelessMonicOfCoeff n d).le
  have hc'_last : c' ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ = c_last := by
    change (shiftPoly a (tracelessMonicOfCoeff n d)).coeff (n - 1) = c_last
    rw [coeff_shiftPoly_sub_one_of_natDegree_le (n := n) (by omega) hdeg_tr a,
      coeff_tracelessMonicOfCoeff_sub_one (by omega), zero_add,
      tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self, mul_one, ← hu, ← mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have ha' : ((u⁻¹ : Rˣ) : R) * c' ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ = a := by
    rw [hc'_last]
  ext i
  dsimp only [unsplitTraceR, splitTraceR]
  rw [ha']
  split_ifs with hi
  · change (shiftPoly (-a) (monicOfCoeff c')).coeff (i : ℕ) = c i
    rw [show c' = shiftCoeffs n a (tracelessLift n d) from rfl, monicOfCoeff_shiftCoeffs,
      shiftPoly_add, add_neg_cancel, shiftPoly_zero, coeff_monicOfCoeff, tracelessLift_lt _ hi]
  · have hi_lt : (i : ℕ) < n := i.2
    have hieq : i = ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ :=
      Fin.ext (show (i : ℕ) = n - 1 by omega)
    rw [hieq]
    exact hc'_last

private theorem splitTraceR_unsplitTraceR {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (u : Rˣ) (hu : (u : R) = n) (c : Fin n → R) :
    splitTraceR hn u (unsplitTraceR hn u c) = c := by
  set c_last : R := c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
  set a : R := ((u⁻¹ : Rˣ) : R) * c_last
  have ha_def : a = ((u⁻¹ : Rˣ) : R) * c_last := rfl
  set d'' : Fin (n - 1) → R :=
    fun j ↦ (unsplitTraceR hn u c) ⟨j, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  have hc''_last : unsplitTraceR hn u c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩ = c_last := by
    dsimp only [unsplitTraceR]
    split_ifs with h
    · exact absurd h (lt_irrefl _)
    · rfl
  have htrace_eq : tracelessMonicOfCoeff n d'' = shiftPoly (-a) (monicOfCoeff c) := by
    ext m
    rcases lt_trichotomy m (n - 1) with hm | rfl | hm
    · rw [coeff_tracelessMonicOfCoeff_lt d'' ⟨m, hm⟩]
      dsimp only [d'', unsplitTraceR]
      split_ifs with h
      · rfl
      · exact absurd hm h
    · rw [coeff_tracelessMonicOfCoeff_sub_one (by omega),
        coeff_shiftPoly_sub_one_of_natDegree_le (n := n) (by omega)
          (natDegree_monicOfCoeff_le _) (-a),
        coeff_monicOfCoeff c ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩,
        coeff_monicOfCoeff_self, mul_one, ← hu, ha_def]
      change 0 = c_last + (u : R) * (-(((u⁻¹ : Rˣ) : R) * c_last))
      rw [mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        add_neg_cancel]
    · rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl | hnm
      · have hmon_last : (monicOfCoeff c).coeff n = 1 := coeff_monicOfCoeff_self c
        rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self,
          coeff_shiftPoly_self_of_monic (natDegree_monicOfCoeff_le _) hmon_last (-a)]
      · rw [tracelessMonicOfCoeff_def,
          coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff_le _).trans_lt hnm),
          coeff_shiftPoly_eq_zero_of_lt (natDegree_monicOfCoeff_le _) (-a) hnm]
  ext i
  dsimp only [splitTraceR]
  rw [hc''_last]
  change (shiftPoly a (monicOfCoeff (tracelessLift n d''))).coeff (i : ℕ) = c i
  rw [← tracelessMonicOfCoeff_def, htrace_eq, shiftPoly_add, neg_add_cancel,
    shiftPoly_zero, coeff_monicOfCoeff]

private theorem map_splitTraceR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hn : 2 ≤ n) (u : Rˣ) (c : Fin n → R) :
    (fun i ↦ φ (splitTraceR hn u c i)) =
      splitTraceR hn (Units.map φ.toMonoidHom u) (fun i ↦ φ (c i)) := by
  ext i
  dsimp only [splitTraceR]
  rw [congrFun (map_shiftCoeffs φ n _ _) i]
  congr 2
  · simp
  · ext j
    by_cases hj : (j : ℕ) < n - 1
    · simp [hj]
    · simp [tracelessLift, hj]

private theorem continuous_splitTraceR (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) (u : ℤ_[p]ˣ) :
    Continuous (splitTraceR hn u) := by
  let idxLast : Fin n := ⟨n - 1, Nat.sub_lt (by omega) one_pos⟩
  let idxInit : Fin (n - 1) → Fin n := fun j ↦ ⟨j, lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩
  have hcomp : splitTraceR hn u =
      fun c : Fin n → ℤ_[p] ↦
        shiftCoeffs n (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast)
          (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j))) :=
    rfl
  rw [hcomp]
  refine continuous_pi fun i ↦ ?_
  have hcoeff : ∀ c : Fin n → ℤ_[p],
      shiftCoeffs n (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast)
        (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j))) i =
        ∑ k ∈ Finset.range (n + 1),
          (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff k *
          ((X + C (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast) : ℤ_[p][X]) ^ k).coeff (i : ℕ) :=
    fun c ↦ coeff_shiftPoly_of_natDegree_le (natDegree_monicOfCoeff_le _) _ (i : ℕ)
  have hfn_eq : (fun c : Fin n → ℤ_[p] ↦
      shiftCoeffs n (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast)
        (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j))) i) =
      fun c ↦ ∑ k ∈ Finset.range (n + 1),
        (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff k *
        ((X + C (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast) : ℤ_[p][X]) ^ k).coeff (i : ℕ) :=
    funext hcoeff
  rw [hfn_eq]
  refine continuous_finsetSum _ fun k _ ↦ Continuous.mul ?_ ?_
  · by_cases hk : k < n - 1
    · have hc : (fun c : Fin n → ℤ_[p] ↦
          (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff k) =
            fun c ↦ c (idxInit ⟨k, hk⟩) := by
        refine funext fun c ↦ ?_
        rw [← tracelessMonicOfCoeff_def (n := n)]
        exact coeff_tracelessMonicOfCoeff_lt _ (⟨k, hk⟩ : Fin (n - 1))
      rw [hc]
      exact continuous_apply (idxInit ⟨k, hk⟩)
    · by_cases hk1 : k = n - 1
      · rw [hk1]
        have hc : (fun c : Fin n → ℤ_[p] ↦
            (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff (n - 1)) =
              fun _ ↦ (0 : ℤ_[p]) := by
          refine funext fun c ↦ ?_
          rw [← tracelessMonicOfCoeff_def (n := n)]
          exact coeff_tracelessMonicOfCoeff_sub_one (by omega : 1 ≤ n) _
        rw [hc]
        exact continuous_const
      · by_cases hkn : k = n
        · rw [hkn]
          have hc : (fun c : Fin n → ℤ_[p] ↦
              (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff n) =
                fun _ ↦ (1 : ℤ_[p]) := by
            refine funext fun c ↦ ?_
            exact coeff_monicOfCoeff_self _
          rw [hc]
          exact continuous_const
        · have hc : (fun c : Fin n → ℤ_[p] ↦
              (monicOfCoeff (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).coeff k) =
                fun _ ↦ (0 : ℤ_[p]) := by
            refine funext fun c ↦ ?_
            exact coeff_eq_zero_of_natDegree_lt
              ((natDegree_monicOfCoeff (n := n)
                (tracelessLift n (fun j : Fin (n - 1) ↦ c (idxInit j)))).trans_lt (by omega))
          rw [hc]
          exact continuous_const
  · have hterm_cont : ∀ i' k' : ℕ, Continuous (fun c : Fin n → ℤ_[p] ↦
        ((X + C (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * c idxLast) : ℤ_[p][X]) ^ k').coeff i') := by
      intro i' k'
      simp_rw [coeff_X_add_C_pow_eq]
      by_cases hik : i' ≤ k'
      · simp only [hik, ↓reduceIte]
        exact continuous_const.mul
          ((continuous_const.mul (continuous_apply idxLast)).pow (k' - i'))
      · simp only [hik, ↓reduceIte]
        exact continuous_const
    exact hterm_cont (i : ℕ) k

private theorem measurePreserving_initCoords (p n : ℕ) [Fact p.Prime] :
    MeasurePreserving
      (fun (c : Fin (n + 1) → ℤ_[p]) (j : Fin n) ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩)
      (padicIntPiHaar p (n + 1)) (padicIntPiHaar p n) := by
  let e : (Fin (n + 1) → ℤ_[p]) ≃ᵐ ℤ_[p] × (Fin n → ℤ_[p]) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℤ_[p]) (Fin.last n)
  have hmp_e : MeasurePreserving e (padicIntPiHaar p (n + 1))
      ((padicIntHaar p).prod (padicIntPiHaar p n)) :=
    MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ padicIntHaar p) (Fin.last n)
  have hcomp : (fun (c : Fin (n + 1) → ℤ_[p]) (j : Fin n) ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩) =
      Prod.snd ∘ e := by
    refine funext fun c ↦ funext fun j ↦ ?_
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply, Fin.succAbove_last]
    exact congrArg c (Fin.ext rfl)
  rw [hcomp]
  exact MeasureTheory.measurePreserving_snd.comp hmp_e

/-- When `Nat.Coprime n p`, the proportion of monic degree-`n` polynomials in `ℤ_[p][X]` that are
irreducible equals the proportion of traceless monic degree-`n` polynomials in `ℤ_[p][X]` that
are irreducible. -/
theorem lemmatrace {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    irreducibleMonicProportion p n = tracelessIrreducibleMonicProportion p n := by
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  rcases eq_or_lt_of_le (show 1 ≤ n from hn_pos) with rfl | hn2
  · have h1 : irreducibleMonicSet p 1 = Set.univ := by
      ext c
      simp only [mem_irreducibleMonicSet, Set.mem_univ, iff_true]
      have hpoly : monicOfCoeff c = X - C (-c 0) := by
        ext m : 2
        rcases lt_trichotomy m 1 with hm | rfl | hm
        · obtain rfl : m = 0 := by omega
          simpa using coeff_monicOfCoeff c 0
        · rw [coeff_monicOfCoeff_self]
          simp
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_monicOfCoeff c).trans_lt hm),
            coeff_eq_zero_of_natDegree_lt ((natDegree_X_sub_C (-c 0)).symm ▸ hm)]
      rw [hpoly]
      exact irreducible_X_sub_C (-c 0)
    have h2 : tracelessIrreducibleMonicSet p 1 = Set.univ := by
      ext d
      simp only [mem_tracelessIrreducibleMonicSet, Set.mem_univ, iff_true]
      have hpoly : tracelessMonicOfCoeff 1 d = X := by
        ext m : 2
        rcases lt_trichotomy m 1 with hm | rfl | hm
        · obtain rfl : m = 0 := by omega
          have h0 := coeff_tracelessMonicOfCoeff_sub_one (R := ℤ_[p]) (n := 1) le_rfl d
          simpa using h0
        · rw [tracelessMonicOfCoeff_def, coeff_monicOfCoeff_self]
          simp
        · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_tracelessMonicOfCoeff 1 d).trans_lt hm),
            coeff_eq_zero_of_natDegree_lt ((natDegree_X (R := ℤ_[p])).symm ▸ hm)]
      rw [hpoly]
      exact irreducible_X
    simp [irreducibleMonicProportion_def, tracelessIrreducibleMonicProportion_def, h1, h2]
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn_pos).symm⟩
    subst hm
    have hm2 : 2 ≤ m + 1 := by omega
    have hnot_dvd : ¬ (p : ℤ_[p]) ∣ ((m + 1 : ℕ) : ℤ_[p]) := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_natCast_lt_one_iff]
      intro hdvd
      exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd dvd_rfl)
    obtain ⟨u, hu⟩ : IsUnit ((m + 1 : ℕ) : ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr ((PadicInt.norm_le_one _).antisymm
        (not_lt.mp fun hlt ↦ hnot_dvd ((PadicInt.norm_lt_one_iff_dvd _).mp hlt)))
    have hmp_split : MeasurePreserving (splitTraceR hm2 u)
        (padicIntPiHaar p (m + 1)) (padicIntPiHaar p (m + 1)) := by
      refine measurePreserving_of_zmodPowEquiv (splitTraceR hm2 u)
        (continuous_splitTraceR p (m + 1) hm2 u) (fun k ↦ {
          toFun := splitTraceR hm2 (Units.map (PadicInt.toZModPow k).toMonoidHom u)
          invFun := unsplitTraceR hm2 (Units.map (PadicInt.toZModPow k).toMonoidHom u)
          left_inv := unsplitTraceR_splitTraceR hm2 _ (by simp [hu])
          right_inv := splitTraceR_unsplitTraceR hm2 _ (by simp [hu])
        }) (fun k c ↦ map_splitTraceR (PadicInt.toZModPow k) hm2 u c)
    let proj : (Fin (m + 1) → ℤ_[p]) → (Fin m → ℤ_[p]) :=
      fun c j ↦ c ⟨j, Nat.lt_succ_of_lt j.2⟩
    have hpre_split : splitTraceR hm2 u ⁻¹' irreducibleMonicSet p (m + 1) =
        proj ⁻¹' tracelessIrreducibleMonicSet p (m + 1) := by
      ext c
      simp only [Set.mem_preimage, mem_irreducibleMonicSet,
        splitTraceR, monicOfCoeff_shiftCoeffs, irreducible_shiftPoly_iff]
      rfl
    have hmeas1 : padicIntPiHaar p (m + 1) (irreducibleMonicSet p (m + 1)) =
        padicIntPiHaar p m (tracelessIrreducibleMonicSet p (m + 1)) := by
      rw [← hmp_split.measure_preimage
        (measurableSet_irreducibleMonicSet p (m + 1)).nullMeasurableSet, hpre_split,
        (measurePreserving_initCoords p m).measure_preimage
          (measurableSet_tracelessIrreducibleMonicSet p (m + 1)).nullMeasurableSet]
    have hmeas2 : padicIntPiHaar p (m + 1 - 1) (tracelessIrreducibleMonicSet p (m + 1)) =
        padicIntPiHaar p m (tracelessIrreducibleMonicSet p (m + 1)) := rfl
    rw [irreducibleMonicProportion_def, tracelessIrreducibleMonicProportion_def, hmeas2, hmeas1]

/-- Finite set of traceless monic irreducible degree-`n` polynomials in `(ZMod p)[X]`. -/
noncomputable def tracelessMonicIrreduciblesFinset (p n : ℕ) [Fact p.Prime] :
    Finset (ZMod p)[X] :=
  (monicIrreduciblesFinset (ZMod p) n).filter fun f ↦ f.coeff (n - 1) = 0

/-- Number `ν'(n)` of traceless monic irreducible degree-`n` polynomials in `(ZMod p)[X]`. -/
noncomputable def tracelessMonicIrreducibleCount (p n : ℕ) [Fact p.Prime] : ℕ :=
  (tracelessMonicIrreduciblesFinset p n).card

theorem tracelessMonicIrreducibleCount_def (p n : ℕ) [Fact p.Prime] :
    tracelessMonicIrreducibleCount p n = (tracelessMonicIrreduciblesFinset p n).card :=
  rfl

theorem mem_tracelessMonicIrreduciblesFinset {p n : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} :
    f ∈ tracelessMonicIrreduciblesFinset p n ↔
      f.Monic ∧ Irreducible f ∧ f.natDegree = n ∧ f.coeff (n - 1) = 0 := by
  simp [tracelessMonicIrreduciblesFinset, and_assoc]

theorem tracelessMonicIrreducibleCount_mul_eq {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    tracelessMonicIrreducibleCount p n * p = monicIrreducibleCount (ZMod p) n := by
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  obtain ⟨u, hu⟩ : IsUnit (n : ZMod p) := (ZMod.isUnit_iff_coprime n p).mpr hcop
  rw [tracelessMonicIrreducibleCount_def, ← card_monicIrreduciblesFinset (ZMod p) n]
  have hprod : (tracelessMonicIrreduciblesFinset p n).card * p =
      (tracelessMonicIrreduciblesFinset p n ×ˢ (Finset.univ : Finset (ZMod p))).card := by
    rw [Finset.card_product, Finset.card_univ, ZMod.card]
  rw [hprod]
  refine Finset.card_bij (fun (fa : (ZMod p)[X] × ZMod p) _ ↦ shiftPoly fa.2 fa.1)
    (fun ⟨f, a⟩ hfa ↦ ?_) (fun ⟨f₁, a₁⟩ h₁ ⟨f₂, a₂⟩ h₂ h ↦ ?_) (fun g hg ↦ ?_)
  · obtain ⟨hmon, hirr, hdeg, _⟩ :=
      mem_tracelessMonicIrreduciblesFinset.mp (Finset.mem_product.mp hfa).1
    exact mem_monicIrreduciblesFinset.mpr
      ⟨monic_shiftPoly a hmon, (irreducible_shiftPoly_iff a).mpr hirr,
        by rw [natDegree_shiftPoly, hdeg]⟩
  · obtain ⟨hmon₁, _, hdeg₁, htr₁⟩ :=
      mem_tracelessMonicIrreduciblesFinset.mp (Finset.mem_product.mp h₁).1
    obtain ⟨hmon₂, _, hdeg₂, htr₂⟩ :=
      mem_tracelessMonicIrreduciblesFinset.mp (Finset.mem_product.mp h₂).1
    have hcoeff := congrArg (fun q : (ZMod p)[X] ↦ q.coeff (n - 1)) h
    dsimp only at hcoeff
    have h1n : f₁.coeff n = 1 := hdeg₁ ▸ hmon₁.coeff_natDegree
    have h2n : f₂.coeff n = 1 := hdeg₂ ▸ hmon₂.coeff_natDegree
    rw [coeff_shiftPoly_sub_one_of_natDegree_le hn_pos hdeg₁.le a₁,
      coeff_shiftPoly_sub_one_of_natDegree_le hn_pos hdeg₂.le a₂,
      htr₁, htr₂, h1n, h2n, zero_add, zero_add, mul_one, mul_one, ← hu] at hcoeff
    have ha : a₁ = a₂ := by
      have h' := congrArg (fun x : ZMod p ↦ ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x) hcoeff
      simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] using h'
    subst ha
    have hf : f₁ = f₂ := by
      calc f₁ = shiftPoly (-a₁) (shiftPoly a₁ f₁) := by
            rw [shiftPoly_add, add_neg_cancel, shiftPoly_zero]
        _ = shiftPoly (-a₁) (shiftPoly a₁ f₂) := by rw [h]
        _ = f₂ := by rw [shiftPoly_add, add_neg_cancel, shiftPoly_zero]
    exact Prod.ext hf rfl
  · obtain ⟨hmon, hirr, hdeg⟩ := mem_monicIrreduciblesFinset.mp hg
    let a : ZMod p := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * g.coeff (n - 1)
    let f : (ZMod p)[X] := shiftPoly (-a) g
    have hf_tr : f.coeff (n - 1) = 0 := by
      have hgn : g.coeff n = 1 := hdeg ▸ hmon.coeff_natDegree
      rw [coeff_shiftPoly_sub_one_of_natDegree_le hn_pos hdeg.le (-a), hgn, mul_one, ← hu]
      change g.coeff (n - 1) +
        (u : ZMod p) * -(((u⁻¹ : (ZMod p)ˣ) : ZMod p) * g.coeff (n - 1)) = 0
      rw [mul_neg, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
        add_neg_cancel]
    refine ⟨⟨f, a⟩, Finset.mem_product.mpr ⟨mem_tracelessMonicIrreduciblesFinset.mpr
      ⟨monic_shiftPoly (-a) hmon, (irreducible_shiftPoly_iff (-a)).mpr hirr,
        by rw [natDegree_shiftPoly, hdeg], hf_tr⟩, Finset.mem_univ a⟩, ?_⟩
    change shiftPoly a (shiftPoly (-a) g) = g
    rw [shiftPoly_add, neg_add_cancel, shiftPoly_zero]

/-- Integer Möbius inversion identity for traceless monics: for `Nat.Coprime n p`,
`n * p * ν'(n) = ∑ d ∣ n, μ(n / d) * p ^ d`. -/
theorem lemmaSrThesis_int {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    ((n * p : ℕ) : ℤ) * (tracelessMonicIrreducibleCount p n : ℤ) =
      ∑ d ∈ n.divisors, μ (n / d) * (p : ℤ) ^ d := by
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  have hmul' : ((n * p : ℕ) : ℤ) * (tracelessMonicIrreducibleCount p n : ℤ) =
      (n : ℤ) * (monicIrreducibleCount (ZMod p) n : ℤ) := by
    push_cast
    rw [mul_assoc, mul_comm (p : ℤ), ← Nat.cast_mul, tracelessMonicIrreducibleCount_mul_eq hcop]
  have hmoeb := mul_monicIrreducibleCount_eq_sum_moebius_divisors (ZMod p) hn_pos
  rw [Nat.card_zmod] at hmoeb
  exact hmul'.trans hmoeb

/-- Real Möbius inversion formula for traceless monics: for `Nat.Coprime n p`, the number
`ν'(n)` of traceless monic irreducible degree-`n` polynomials in `(ZMod p)[X]` equals
`(1 / (n * p)) * ∑ d ∣ n, μ(n / d) * p^d`. -/
theorem lemmaSrThesis {p n : ℕ} [Fact p.Prime] (hcop : Nat.Coprime n p) :
    (tracelessMonicIrreducibleCount p n : ℝ) =
      ((n : ℝ) * p)⁻¹ * ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * (p : ℝ) ^ d := by
  have hp : p.Prime := Fact.out
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.coprime_zero_left] at hcop
    exact hp.ne_one hcop
  have hnp_ne : ((n : ℝ) * p) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hint := congrArg (Int.cast : ℤ → ℝ) (lemmaSrThesis_int hcop)
  push_cast at hint
  rw [← hint, ← mul_assoc, inv_mul_cancel₀ hnp_ne, one_mul]

end ShiftAndTrace

end Papers.arxiv_2408_10534
