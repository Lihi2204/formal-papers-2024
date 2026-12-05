module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Kölsch, Lucas Krompholz, Gohar M.
   Kyureghyan, "Factorization and irreducibility of composed products", arXiv:2402.14613 (v1),
   https://arxiv.org/abs/2402.14613v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14613.Orbits

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.MinpolyOrbit
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Factorization and Irreducibility of Composed Products

This module formalizes the first part of Section 2 (`conjugate-cancellation.tex` lines 198–321)
of Kölsch, Krompholz, and Kyureghyan (*Factorization and irreducibility of composed products*,
`arXiv:2402.14613v1`): Mills's orbit-factorization observation, Theorem 2.5,
Corollary 2.6, and Theorem 2.7.
Intermediate-field Frobenius factorizations (Lemma 2.8, Theorem 2.9, Corollary 2.10) live in
`Papers.arxiv_2402_14613.ExtensionFactorization`, and the non-coprime decomposition (Eq. (2.8),
Lemma 2.11, Theorem 2.12, Corollary 2.13) lives in `Papers.arxiv_2402_14613.Decomposition`.

## Main declarations

- `Papers.arxiv_2402_14613.minpoly_frobZPow`, `minpoly_pow_natCard_pow`, `frobeniusPow_eq_iff`,
  `natDegree_minpoly_dvd_of_pow_natCard_pow_eq`, `eq_frobeniusPow_finrank_of_finiteDimensional`,
  `adjoin_pair_primitiveElements_eq_frobeniusPow_lcm`,
  `eq_C_mul_minpoly_of_irreducible_of_mem_roots`,
  `composedProduct_eq_composedProduct_minpoly_of_irreducible`: helper API for Frobenius-orbit
  minimal polynomials and composed products.
- `Papers.arxiv_2402_14613.irreducible_dvd_composedProduct_minpoly_iff`,
  `ncard_monic_irreducible_dvd_composedProduct_le_gcd`,
  `natDegree_irreducible_dvd_composedProduct_dvd_lcm`: Mills's orbit factorization observation.
- `Papers.arxiv_2402_14613.satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm`,
  `satisfiesConjugateCancellationFor_iff_adjoin_eq`: Theorem 2.5.
- `Papers.arxiv_2402_14613.satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul`:
  Corollary 2.6.
- `Papers.arxiv_2402_14613.general_brawley_carlitz_tfae`,
  `mem_primitiveElements_mul_iff_coprime_and_cc`:
  Theorem 2.7.

## Formalization Notes

None in this module.
-/

public section

open scoped IntermediateField Polynomial
open Polynomial

namespace Papers.arxiv_2402_14613

/-! ### 1. Field-Extension and Minimal-Polynomial Helpers -/

section Helpers

/-- Integer-power Frobenius automorphisms preserve minimal polynomials over `F`. -/
theorem minpoly_frobZPow {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k : ℤ) (x : K) : minpoly F (frobZPow F K k x) = minpoly F x :=
  minpoly.algEquiv_eq (frobZPow F K k) x

/-- Natural-power Frobenius iterates preserve minimal polynomials over `F`. -/
theorem minpoly_pow_natCard_pow {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (k : ℕ) (x : K) : minpoly F (x ^ Nat.card F ^ k) = minpoly F x := by
  rw [← frobZPow_natCast]; exact minpoly_frobZPow (k : ℤ) x

/-- Frobenius-power subfields of positive exponents coincide iff their exponents are equal. -/
theorem frobeniusPow_eq_iff {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IntermediateField.frobeniusPow F K a = IntermediateField.frobeniusPow F K b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hfin := congrArg (fun E : IntermediateField F K ↦ Module.finrank F ↥E) h
  rwa [finrank_frobeniusPow_eq ha, finrank_frobeniusPow_eq hb] at hfin

/-- If `x ^ Nat.card F ^ d = x` for `0 < d`, then `(minpoly F x).natDegree ∣ d`. -/
theorem natDegree_minpoly_dvd_of_pow_natCard_pow_eq
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {d : ℕ} (hd : 0 < d) {x : K}
    (hx : x ^ Nat.card F ^ d = x) : (minpoly F x).natDegree ∣ d := by
  have hint := (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral
  have hfd := finiteDimensional_frobeniusPow_of_pos F K hd
  have hdvd := IntermediateField.finrank_dvd_of_le_right (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_frobeniusPow.mpr hx)))
  rwa [IntermediateField.adjoin.finrank hint, finrank_frobeniusPow_eq hd] at hdvd

/-- Every finite-dimensional intermediate field `M` equals `frobeniusPow F K (finrank F M)`. -/
theorem eq_frobeniusPow_finrank_of_finiteDimensional {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K]
    (M : IntermediateField F K) [FiniteDimensional F M] :
    M = IntermediateField.frobeniusPow F K (Module.finrank F M) := by
  have _ : Finite M := Module.finite_of_finite F
  let _ : Fintype M := Fintype.ofFinite M
  have hm : 0 < Module.finrank F M := Module.finrank_pos
  have hfd := finiteDimensional_frobeniusPow_of_pos F K hm
  refine IntermediateField.eq_of_le_of_finrank_eq (fun x hx ↦ ?_) (finrank_frobeniusPow_eq hm).symm
  rw [IntermediateField.mem_frobeniusPow]
  have hcard : Fintype.card M = Nat.card F ^ Module.finrank F M := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := M)]
  simpa [hcard] using congrArg (fun y : M ↦ (y : K)) (FiniteField.pow_card (⟨x, hx⟩ : M))

/-- The simple adjunction `F(x, y)` of primitive elements of degrees `a, b > 0` equals
`IntermediateField.frobeniusPow F K (Nat.lcm a b)`. -/
theorem adjoin_pair_primitiveElements_eq_frobeniusPow_lcm
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x y : K} (hx : x ∈ primitiveElements F K a) (hy : y ∈ primitiveElements F K b) :
    IntermediateField.adjoin F {x, y} = IntermediateField.frobeniusPow F K (Nat.lcm a b) := by
  have hxy : ({x, y} : Set K) = {x} ∪ {y} := by
    ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
  rw [hxy, IntermediateField.adjoin_union,
    (mem_primitiveElements.mp hx).2, (mem_primitiveElements.mp hy).2]
  set E := IntermediateField.frobeniusPow F K a ⊔ IntermediateField.frobeniusPow F K b
  set L := IntermediateField.frobeniusPow F K (Nat.lcm a b)
  refine le_antisymm (sup_le (IntermediateField.frobeniusPow_le_of_dvd (Nat.dvd_lcm_left a b))
    (IntermediateField.frobeniusPow_le_of_dvd (Nat.dvd_lcm_right a b))) ?_
  have _ : Finite L := finite_frobeniusPow_of_pos F K (Nat.lcm_pos ha hb)
  have hfinL : Module.finrank F L = Nat.lcm a b :=
    finrank_frobeniusPow_eq (Nat.lcm_pos ha hb)
  have ha_dvd : a ∣ Module.finrank F L := hfinL ▸ Nat.dvd_lcm_left a b
  have hb_dvd : b ∣ Module.finrank F L := hfinL ▸ Nat.dvd_lcm_right a b
  have hsup_top :
      IntermediateField.frobeniusPow F L a ⊔ IntermediateField.frobeniusPow F L b = ⊤ := by
    apply IntermediateField.eq_of_le_of_finrank_eq le_top
    rw [IntermediateField.finrank_sup_eq_lcm,
      IntermediateField.finrank_frobeniusPow_of_dvd ha_dvd,
      IntermediateField.finrank_frobeniusPow_of_dvd hb_dvd,
      IntermediateField.finrank_top', hfinL]
  let EL : IntermediateField F L :=
    { carrier := {z : L | (z : K) ∈ E}
      zero_mem' := zero_mem E
      one_mem' := one_mem E
      add_mem' := fun {a b} ha hb ↦ show ((a + b : L) : K) ∈ E from add_mem ha hb
      mul_mem' := fun {a b} ha hb ↦ show ((a * b : L) : K) ∈ E from mul_mem ha hb
      inv_mem' := fun x hx ↦ show ((x⁻¹ : L) : K) ∈ E by
        rw [IntermediateField.coe_inv]; exact inv_mem hx
      algebraMap_mem' := fun r ↦ algebraMap_mem E r }
  have hEL : ⊤ ≤ EL := by
    rw [← hsup_top]
    refine sup_le ?_ ?_
    · intro z hz
      rw [IntermediateField.mem_frobeniusPow] at hz
      exact le_sup_left (a := IntermediateField.frobeniusPow F K a)
        (IntermediateField.mem_frobeniusPow.mpr (by simpa using congrArg Subtype.val hz))
    · intro z hz
      rw [IntermediateField.mem_frobeniusPow] at hz
      exact le_sup_right (b := IntermediateField.frobeniusPow F K b)
        (IntermediateField.mem_frobeniusPow.mpr (by simpa using congrArg Subtype.val hz))
  intro z hz
  exact hEL (IntermediateField.mem_top : (⟨z, hz⟩ : L) ∈ ⊤)

private lemma monic_irreducible_normalize {F : Type*} [Field F] {p : F[X]} (hp : Irreducible p) :
    (Polynomial.C p.leadingCoeff⁻¹ * p).Monic ∧
      Irreducible (Polynomial.C p.leadingCoeff⁻¹ * p) := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp.ne_zero
  refine ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc], ?_⟩
  exact (Associated.irreducible_iff
    ⟨(Polynomial.isUnit_C.mpr (Ne.isUnit (inv_ne_zero hlc))).unit, by simp [mul_comm]⟩).mp hp

/-- Any irreducible `f : F[X]` with root `α : K` equals `C f.leadingCoeff * minpoly F α`. -/
theorem eq_C_mul_minpoly_of_irreducible_of_mem_roots
    {F K : Type*} [Field F] [Field K] [Algebra F K] {f : F[X]} (hf : Irreducible f)
    {α : K} (hα : α ∈ (f.map (algebraMap F K)).roots) :
    f = Polynomial.C f.leadingCoeff * minpoly F α ∧
      (f.map (algebraMap F K)).roots = ((minpoly F α).map (algebraMap F K)).roots := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf.ne_zero
  have haev : Polynomial.aeval α f = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def]
    exact (Polynomial.mem_roots (Polynomial.map_ne_zero hf.ne_zero)).mp hα
  obtain ⟨hf'_mon, hf'_irr⟩ := monic_irreducible_normalize hf
  have hfeq : f = Polynomial.C f.leadingCoeff * minpoly F α := by
    rw [← minpoly.eq_of_irreducible_of_monic hf'_irr (by simp [haev]) hf'_mon]
    simp [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc]
  refine ⟨hfeq, ?_⟩
  conv_lhs => rw [hfeq]
  rw [Polynomial.map_mul, Polynomial.map_C,
    Polynomial.roots_C_mul _ ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hlc)]

/-- For irreducible `f, g : F[X]` with roots `α, β : K`, `composedProduct F K op f g` equals
`composedProduct F K op (minpoly F α) (minpoly F β)`. -/
theorem composedProduct_eq_composedProduct_minpoly_of_irreducible
    {F K : Type*} [Field F] [Field K] [Algebra F K] (op : K → K → K)
    {f g : F[X]} (hf : Irreducible f) (hg : Irreducible g)
    {α β : K} (hα : α ∈ (f.map (algebraMap F K)).roots)
    (hβ : β ∈ (g.map (algebraMap F K)).roots) :
    composedProduct F K op f g = composedProduct F K op (minpoly F α) (minpoly F β) := by
  have hover : composedProductOver F K op f g =
      composedProductOver F K op (minpoly F α) (minpoly F β) := by
    rw [composedProductOver_def, composedProductOver_def,
      (eq_C_mul_minpoly_of_irreducible_of_mem_roots hf hα).2,
      (eq_C_mul_minpoly_of_irreducible_of_mem_roots hg hβ).2]
  rw [composedProduct_def, composedProduct_def, hover]

private lemma exists_root_of_deg_pos {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] {f : F[X]} (hf0 : f ≠ 0) (hfdeg : 0 < f.natDegree) :
    ∃ α : K, α ∈ (f.map (algebraMap F K)).roots := by
  have hdeg : (f.map (algebraMap F K)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf0), Polynomial.natDegree_map]
    exact_mod_cast hfdeg.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap F K)) hdeg
  exact ⟨α, (Polynomial.mem_roots (Polynomial.map_ne_zero hf0)).mpr hα⟩

private lemma roots_minpoly_subset_slice
    {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] [IsAlgClosed K] {A : Set K} (hA : IsFrobeniusInvariant F K A)
    {m : ℕ} (hm : 0 < m) {α : K} (hα : α ∈ primitiveSlice F K A m) :
    ∀ x ∈ ((minpoly F α).map (algebraMap F K)).roots, x ∈ primitiveSlice F K A m := by
  intro x hx
  rw [roots_minpoly_of_mem_primitiveElements hm (mem_primitiveSlice.mp hα).2,
    Multiset.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩; exact (hA.primitiveSlice m).pow_natCard_pow hα i

end Helpers

/-! ### 2. Orbit Factorization of Minimal-Polynomial Composed Products (Mills's Observation) -/

section MillsObservation

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

/-- **Mills / Orbit-Factorization Observation**: a monic polynomial `p : F[X]` is irreducible and
divides `composedProduct F K op (minpoly F α) (minpoly F β)` iff
`p = minpoly F (op α (β ^ Nat.card F ^ j))` for some `j < Nat.gcd m n`. -/
theorem irreducible_dvd_composedProduct_minpoly_iff
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n)
    {p : F[X]} (hp : p.Monic) :
    Irreducible p ∧ p ∣ composedProduct F K op (minpoly F α) (minpoly F β) ↔
      ∃ j < Nat.gcd m n, p = minpoly F (op α (β ^ Nat.card F ^ j)) := by
  have hα_mem := mem_primitiveSlice.mp hα; have hβ_mem := mem_primitiveSlice.mp hβ
  have hmap := map_composedProduct_minpoly hA hB hop hm hn hα_mem.1 hβ_mem.1 hα_mem.2 hβ_mem.2
  have hcomp0 := (monic_composedProduct F K op (minpoly F α) (minpoly F β)).ne_zero
  constructor
  · rintro ⟨hpirr, hpdvd⟩
    obtain ⟨γ, hγ_mem_p⟩ := exists_root_of_deg_pos (K := K) hp.ne_zero hpirr.natDegree_pos
    have hγ_root := (Polynomial.mem_roots (Polynomial.map_ne_zero hp.ne_zero)).mp hγ_mem_p
    have hp_eq : p = minpoly F γ := minpoly.eq_of_irreducible_of_monic hpirr
      (by rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Polynomial.IsRoot.def]) hp
    have hdvdK := Polynomial.map_dvd (algebraMap F K) hpdvd; rw [hmap] at hdvdK
    have hγ_mem : γ ∈ (∏ i ∈ Finset.range m, ∏ j ∈ Finset.range n,
        (Polynomial.X - Polynomial.C (op (α ^ Nat.card F ^ i) (β ^ Nat.card F ^ j)))).roots := by
      rw [Polynomial.mem_roots (by rw [← hmap]; exact Polynomial.map_ne_zero hcomp0),
        Polynomial.IsRoot.def]
      obtain ⟨q, hq⟩ := hdvdK
      rw [hq, Polynomial.eval_mul, Polynomial.IsRoot.def.mp hγ_root, zero_mul]
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _),
      Multiset.mem_bind] at hγ_mem
    obtain ⟨i, _, hγ_mem⟩ := hγ_mem
    rw [Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _),
      Multiset.mem_bind] at hγ_mem
    obtain ⟨k, _, hγ_mem⟩ := hγ_mem
    rw [Polynomial.roots_X_sub_C, Multiset.mem_singleton] at hγ_mem
    obtain ⟨r, ⟨hr_lt, horb⟩, _⟩ := orbit_rep_zero_left hm hn hα_mem.2 hβ_mem.2 (i : ℤ) (k : ℤ)
    rw [sameOrbit_def] at horb; obtain ⟨t, ht1, ht2⟩ := horb; rw [frobZPow_zero] at ht1
    have hγ_orb : frobZPow F K t γ = op α (β ^ Nat.card F ^ r) := by
      rw [hγ_mem, ← frobZPow_natCast F K i α, ← frobZPow_natCast F K k β,
        frobZPow_op hA hB hop (hA.frobZPow_mem hα_mem.1 i) (hB.frobZPow_mem hβ_mem.1 k) t,
        ht1, ht2, frobZPow_natCast]
    exact ⟨r, hr_lt, by rw [hp_eq, ← minpoly_frobZPow t γ, hγ_orb]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨minpoly.irreducible (Algebra.IsAlgebraic.isAlgebraic (R := F) _).isIntegral, ?_⟩
    refine minpoly.dvd F (op α (β ^ Nat.card F ^ j)) ?_
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hmap, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero
      (Finset.mem_range.mpr (lt_of_lt_of_le hj (Nat.gcd_le_right m hn))) ?_
    simp

/-- `composedProduct F K op (minpoly F α) (minpoly F β)` has at most `Nat.gcd m n` monic
irreducible divisors over `F`. -/
theorem ncard_monic_irreducible_dvd_composedProduct_le_gcd
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    {p : F[X] | p.Monic ∧ Irreducible p ∧
        p ∣ composedProduct F K op (minpoly F α) (minpoly F β)}.Finite ∧
      {p : F[X] | p.Monic ∧ Irreducible p ∧
        p ∣ composedProduct F K op (minpoly F α) (minpoly F β)}.ncard ≤ Nat.gcd m n := by
  let f : Fin (Nat.gcd m n) → F[X] := fun j ↦ minpoly F (op α (β ^ Nat.card F ^ (j : ℕ)))
  have hsub : {p : F[X] | p.Monic ∧ Irreducible p ∧
      p ∣ composedProduct F K op (minpoly F α) (minpoly F β)} ⊆ Set.range f := fun p hp ↦ by
    obtain ⟨j, hj, rfl⟩ :=
      (irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ hp.1).mp ⟨hp.2.1, hp.2.2⟩
    exact ⟨⟨j, hj⟩, rfl⟩
  refine ⟨(Set.finite_range f).subset hsub, ?_⟩
  calc _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.finite_range f)
    _ = (f '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin (Nat.gcd m n))).ncard := Set.ncard_image_le
    _ = Nat.gcd m n := by simp

/-- Every irreducible factor `p : F[X]` of `composedProduct F K op (minpoly F α) (minpoly F β)` has
degree dividing `Nat.lcm m n` (and at most `Nat.lcm m n`). -/
theorem natDegree_irreducible_dvd_composedProduct_dvd_lcm
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n)
    {p : F[X]} (hpirr : Irreducible p)
    (hpdvd : p ∣ composedProduct F K op (minpoly F α) (minpoly F β)) :
    p.natDegree ∣ Nat.lcm m n ∧ p.natDegree ≤ Nat.lcm m n := by
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpirr.ne_zero
  obtain ⟨hp'_mon, hp'_irr⟩ := monic_irreducible_normalize hpirr
  obtain ⟨j, _, hp'_eq⟩ :=
    (irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ hp'_mon).mp
      ⟨hp'_irr, dvd_trans ⟨Polynomial.C p.leadingCoeff, by
        rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ hlc, map_one, one_mul]⟩ hpdvd⟩
  have hmem_lcm := op_mem_frobeniusPow_lcm hA hB hop
    (primitiveSlice_subset_subfieldSlice F K A m hα)
    (primitiveSlice_subset_subfieldSlice F K B n ((hB.primitiveSlice n).pow_natCard_pow hβ j))
  have hdvd : p.natDegree ∣ Nat.lcm m n := by
    rw [show p.natDegree = (minpoly F (op α (β ^ Nat.card F ^ j))).natDegree by
      rw [← hp'_eq, Polynomial.natDegree_C_mul (inv_ne_zero hlc)]]
    exact natDegree_minpoly_dvd_of_pow_natCard_pow_eq (Nat.lcm_pos hm hn)
      (IntermediateField.mem_frobeniusPow.mp hmem_lcm)
  exact ⟨hdvd, Nat.le_of_dvd (Nat.lcm_pos hm hn) hdvd⟩

end MillsObservation

/-! ### 3. Conjugate Cancellation Criteria (Theorem 2.5, Corollary 2.6, Theorem 2.7) -/

section ConjugateCancellationCriteria

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
  [Algebra.IsAlgebraic F K] [IsAlgClosed K]

private lemma satisfiesConjugateCancellationFor_iff_orbit_reps
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    SatisfiesConjugateCancellationFor F K op m n α β ↔
      ∀ j < Nat.gcd m n, ∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
        let βj := β ^ Nat.card F ^ j
        (op α βj = op (frobZPow F K k α) βj → α = frobZPow F K k α) ∧
        (op α βj = op α (frobZPow F K k βj) → βj = frobZPow F K k βj) := by
  have hα_mem := mem_primitiveSlice.mp hα; have hβ_mem := mem_primitiveSlice.mp hβ
  rw [satisfiesConjugateCancellationFor_def, satisfiesConjugateCancellation_def]
  refine ⟨fun hcc j hj k hk ↦ hcc k hk (mem_primitiveSlice.mpr ⟨⟨0, by simp⟩, hα_mem.2⟩)
      (mem_primitiveSlice.mpr ⟨⟨j, rfl⟩,
        (isFrobeniusInvariant_primitiveElements F K n).pow_natCard_pow hβ_mem.2 j⟩), ?_⟩
  intro hrep k hk α' hα' β' hβ'
  rcases (mem_primitiveSlice.mp hα').1 with ⟨u, rfl⟩
  rcases (mem_primitiveSlice.mp hβ').1 with ⟨v, rfl⟩
  obtain ⟨j, ⟨hj, horb⟩, _⟩ := orbit_rep_zero_left hm hn hα_mem.2 hβ_mem.2 (u : ℤ) (v : ℤ)
  rw [sameOrbit_def] at horb; obtain ⟨t, ht1, ht2⟩ := horb; rw [frobZPow_zero] at ht1
  set s := -t
  have ht1' : frobZPow F K s α = α ^ Nat.card F ^ u := by
    calc frobZPow F K s α
        = frobZPow F K (-t) (frobZPow F K t (frobZPow F K (u : ℤ) α)) := by rw [ht1]
      _ = frobZPow F K (-t + t) (frobZPow F K (u : ℤ) α) := (frobZPow_add _ _ _ _ _).symm
      _ = α ^ Nat.card F ^ u := by rw [neg_add_cancel, frobZPow_zero, frobZPow_natCast]
  have ht2' : frobZPow F K s (β ^ Nat.card F ^ j) = β ^ Nat.card F ^ v := by
    calc frobZPow F K s (β ^ Nat.card F ^ j)
        = frobZPow F K s (frobZPow F K (j : ℤ) β) := by rw [frobZPow_natCast]
      _ = frobZPow F K (-t) (frobZPow F K t (frobZPow F K (v : ℤ) β)) := by rw [ht2]
      _ = frobZPow F K (-t + t) (frobZPow F K (v : ℤ) β) := (frobZPow_add _ _ _ _ _).symm
      _ = β ^ Nat.card F ^ v := by rw [neg_add_cancel, frobZPow_zero, frobZPow_natCast]
  have hβjB := hB.pow_natCard_pow hβ_mem.1 j
  have hcomm_l : ∀ z : ℤ,
      frobZPow F K s (op (frobZPow F K z α) (β ^ Nat.card F ^ j)) =
        op (frobZPow F K z (α ^ Nat.card F ^ u)) (β ^ Nat.card F ^ v) := fun z ↦ by
    rw [frobZPow_op hA hB hop (hA.frobZPow_mem hα_mem.1 z) hβjB s,
      ← frobZPow_add, add_comm s z, frobZPow_add, ht1', ht2']
  have hcomm_r : ∀ z : ℤ,
      frobZPow F K s (op α (frobZPow F K z (β ^ Nat.card F ^ j))) =
        op (α ^ Nat.card F ^ u) (frobZPow F K z (β ^ Nat.card F ^ v)) := fun z ↦ by
    rw [frobZPow_op hA hB hop hα_mem.1 (hB.frobZPow_mem hβjB z) s,
      ht1', ← frobZPow_add, add_comm s z, frobZPow_add, ht2']
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · dsimp only at heq ⊢
    have h0 := hcomm_l 0; rw [frobZPow_zero, frobZPow_zero] at h0
    have h2 := (hrep j hj k hk).1
      ((frobZPow F K s).injective (h0.trans (heq.trans (hcomm_l k).symm)))
    conv_lhs =>
      rw [← ht1', congrArg (frobZPow F K s) h2, ← frobZPow_add, add_comm, frobZPow_add, ht1']
  · dsimp only at heq ⊢
    have h0 := hcomm_r 0; rw [frobZPow_zero, frobZPow_zero] at h0
    have h2 := (hrep j hj k hk).2
      ((frobZPow F K s).injective (h0.trans (heq.trans (hcomm_r k).symm)))
    conv_lhs =>
      rw [← ht2', congrArg (frobZPow F K s) h2, ← frobZPow_add, add_comm, frobZPow_add, ht2']

private lemma orbit_rep_left_cc_iff_dvd
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hαA : α ∈ A) (hβB : β ∈ B)
    (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) :
    (∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
      op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ↔
      m ∣ Nat.lcm n (minpoly F (op α β)).natDegree := by
  let γ := op α β; let r := (minpoly F γ).natDegree
  have hr_pos : 0 < r :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := F) γ).isIntegral
  have hγ_prim : γ ∈ primitiveElements F K r :=
    (mem_primitiveElements_iff_natDegree_minpoly r γ).mpr rfl
  have hstep : ∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
      (op α β = op (frobZPow F K k α) β ↔ (Nat.gcd m (Nat.lcm n r) : ℤ) ∣ k) := by
    intro k hk; constructor
    · intro heq
      have horb := (sameOrbit_iff hm hn hα hβ (k : ℤ) 0 0 0).mpr (by simpa using hk)
      rw [sameOrbit_def] at horb; obtain ⟨t, ht1, ht2⟩ := horb; rw [frobZPow_zero] at ht1 ht2
      have hγt : γ = frobZPow F K t γ := by
        dsimp [γ]; rw [frobZPow_op hA hB hop hαA hβB t, ht1, ht2, heq]
      conv_lhs at hγt => rw [← frobZPow_zero F K γ]
      have htr : t ≡ 0 [ZMOD r] := (frobZPow_eq_iff_modEq hr_pos hγ_prim t 0).mp hγt.symm
      conv_rhs at ht2 => rw [← frobZPow_zero F K β]
      have htn : t ≡ 0 [ZMOD n] := (frobZPow_eq_iff_modEq hn hβ t 0).mp ht2
      simpa using (Int.exists_modEq_and_modEq_iff_gcd_dvd k 0 m (Nat.lcm n r)).mp
        ⟨t, (frobZPow_eq_iff_modEq hm hα t k).mp ht1,
          (Int.modEq_and_modEq_iff_modEq_lcm_nat t 0 n r).mp ⟨htn, htr⟩⟩
    · intro hdvd
      obtain ⟨t, htm, htnr⟩ :=
        (Int.exists_modEq_and_modEq_iff_gcd_dvd k 0 m (Nat.lcm n r)).mpr (by simpa using hdvd)
      obtain ⟨htn, htr⟩ := (Int.modEq_and_modEq_iff_modEq_lcm_nat t 0 n r).mpr htnr
      calc op α β = frobZPow F K t γ := by
            symm; simpa [frobZPow_zero] using (frobZPow_eq_iff_modEq hr_pos hγ_prim t 0).mpr htr
        _ = op (frobZPow F K t α) (frobZPow F K t β) := frobZPow_op hA hB hop hαA hβB t
        _ = op (frobZPow F K k α) β := by
            rw [(frobZPow_eq_iff_modEq hm hα t k).mpr htm,
              (frobZPow_eq_iff_modEq hn hβ t 0).mpr htn, frobZPow_zero]
  constructor
  · intro hforall; let g := Nat.gcd m (Nat.lcm n r)
    have hgcd_dvd : (Nat.gcd m n : ℤ) ∣ (g : ℤ) := Int.natCast_dvd_natCast.mpr
      (Nat.dvd_gcd (Nat.gcd_dvd_left m n)
        (dvd_trans (Nat.gcd_dvd_right m n) (Nat.dvd_lcm_left n r)))
    have hfix : frobZPow F K 0 α = frobZPow F K (g : ℤ) α := by
      rw [frobZPow_zero]; exact hforall (g : ℤ) hgcd_dvd ((hstep (g : ℤ) hgcd_dvd).mpr dvd_rfl)
    have hmod := (frobZPow_eq_iff_modEq hm hα 0 (g : ℤ)).mp hfix
    exact dvd_trans (Int.natCast_dvd_natCast.mp (Int.modEq_zero_iff_dvd.mp hmod.symm))
      (Nat.gcd_dvd_right m (Nat.lcm n r))
  · intro hm_dvd k hk heq
    have hmk : (m : ℤ) ∣ k :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.dvd_gcd dvd_rfl hm_dvd)) ((hstep k hk).mp heq)
    symm
    simpa [frobZPow_zero] using
      (frobZPow_eq_iff_modEq hm hα k 0).mpr (Int.modEq_zero_iff_dvd.mpr hmk)

private lemma orbit_rep_cc_iff_lcm_eq
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hαA : α ∈ A) (hβB : β ∈ B)
    (hα : α ∈ primitiveElements F K m) (hβ : β ∈ primitiveElements F K n) :
    ((∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
        (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
        (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β))) ↔
      ∃ r : ℕ, op α β ∈ primitiveElements F K r ∧
        Nat.lcm m n = Nat.lcm n r ∧ Nat.lcm n r = Nat.lcm m r := by
  let γ := op α β; let r := (minpoly F γ).natDegree
  have hγ_prim : γ ∈ primitiveElements F K r :=
    (mem_primitiveElements_iff_natDegree_minpoly r γ).mpr rfl
  have hr_dvd_lcm : r ∣ Nat.lcm m n :=
    natDegree_minpoly_dvd_of_pow_natCard_pow_eq (Nat.lcm_pos hm hn)
      (IntermediateField.mem_frobeniusPow.mp (op_mem_frobeniusPow_lcm hA hB hop
        (mem_subfieldSlice.mpr ⟨hαA, (mem_primitiveElements.mp hα).1⟩)
        (mem_subfieldSlice.mpr ⟨hβB, (mem_primitiveElements.mp hβ).1⟩)))
  have hleft := orbit_rep_left_cc_iff_dvd hA hB hop hm hn hαA hβB hα hβ
  have hright := orbit_rep_left_cc_iff_dvd (op := fun x y ↦ op y x) hB hA
    (isDiamondProduct_iff.mpr fun b hb a ha ↦ (isDiamondProduct_iff.mp hop) ha hb)
    hn hm hβB hαA hβ hα
  rw [Nat.gcd_comm n m] at hright
  have hcombine :
      ((∀ k : ℤ, (Nat.gcd m n : ℤ) ∣ k →
          (op α β = op (frobZPow F K k α) β → α = frobZPow F K k α) ∧
          (op α β = op α (frobZPow F K k β) → β = frobZPow F K k β))) ↔
        (m ∣ Nat.lcm n r ∧ n ∣ Nat.lcm m r) := by
    rw [← hleft, ← hright]
    exact ⟨fun h ↦ ⟨fun k hk ↦ (h k hk).1, fun k hk ↦ (h k hk).2⟩,
      fun ⟨hl, hr⟩ k hk ↦ ⟨hl k hk, hr k hk⟩⟩
  rw [hcombine]; constructor
  · rintro ⟨hm_dvd, hn_dvd⟩
    have hlcm_nr : Nat.lcm n r = Nat.lcm m n := Nat.dvd_antisymm
      (Nat.lcm_dvd (Nat.dvd_lcm_right m n) hr_dvd_lcm) (Nat.lcm_dvd hm_dvd (Nat.dvd_lcm_left n r))
    have hlcm_mr : Nat.lcm m r = Nat.lcm m n := Nat.dvd_antisymm
      (Nat.lcm_dvd (Nat.dvd_lcm_left m n) hr_dvd_lcm) (Nat.lcm_dvd (Nat.dvd_lcm_left m r) hn_dvd)
    exact ⟨r, hγ_prim, hlcm_nr.symm, hlcm_nr.trans hlcm_mr.symm⟩
  · rintro ⟨r', hγ_prim', h1, h2⟩
    have hr'_eq : r' = r := ((mem_primitiveElements_iff_natDegree_minpoly r' γ).mp hγ_prim').symm
    rw [← hr'_eq]; exact ⟨h1 ▸ Nat.dvd_lcm_left m n, (h1.trans h2) ▸ Nat.dvd_lcm_right m n⟩

/-- **Theorem 2.5, degree characterization**: conjugate cancellation holds
for `(α, β)` iff for every `j < Nat.gcd m n`, `op α (β ^ Nat.card F ^ j) ∈ primitiveElements F K r`
for some `r` with `Nat.lcm m n = Nat.lcm n r = Nat.lcm m r`. -/
theorem satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    SatisfiesConjugateCancellationFor F K op m n α β ↔
      ∀ j < Nat.gcd m n, ∃ r : ℕ,
        op α (β ^ Nat.card F ^ j) ∈ primitiveElements F K r ∧
          Nat.lcm m n = Nat.lcm n r ∧ Nat.lcm n r = Nat.lcm m r := by
  have hα_mem := mem_primitiveSlice.mp hα; have hβ_mem := mem_primitiveSlice.mp hβ
  rw [satisfiesConjugateCancellationFor_iff_orbit_reps hA hB hop hm hn hα hβ]
  exact forall_congr' fun j ↦ imp_congr_right fun _ ↦
    orbit_rep_cc_iff_lcm_eq hA hB hop hm hn hα_mem.1 (hB.pow_natCard_pow hβ_mem.1 j)
      hα_mem.2 ((isFrobeniusInvariant_primitiveElements F K n).pow_natCard_pow hβ_mem.2 j)

/-- **Theorem 2.5, intermediate-field characterization**: conjugate
cancellation holds for `(α, β)` iff `F(α, α ⋄ β^{q^j}) = F(β, α ⋄ β^{q^j}) = F(α, β)` for every
`j < Nat.gcd m n`. -/
theorem satisfiesConjugateCancellationFor_iff_adjoin_eq
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    SatisfiesConjugateCancellationFor F K op m n α β ↔
      ∀ j < Nat.gcd m n,
        IntermediateField.adjoin F {α, op α (β ^ Nat.card F ^ j)} =
          IntermediateField.adjoin F {β, op α (β ^ Nat.card F ^ j)} ∧
        IntermediateField.adjoin F {β, op α (β ^ Nat.card F ^ j)} =
          IntermediateField.adjoin F {α, β} := by
  have hα_mem := mem_primitiveSlice.mp hα; have hβ_mem := mem_primitiveSlice.mp hβ
  rw [satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm hA hB hop hm hn hα hβ]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
  let γj := op α (β ^ Nat.card F ^ j); let r := (minpoly F γj).natDegree
  have hr_pos : 0 < r :=
    minpoly.natDegree_pos (Algebra.IsAlgebraic.isAlgebraic (R := F) γj).isIntegral
  have hγ_prim : γj ∈ primitiveElements F K r :=
    (mem_primitiveElements_iff_natDegree_minpoly r γj).mpr rfl
  rw [adjoin_pair_primitiveElements_eq_frobeniusPow_lcm hm hr_pos hα_mem.2 hγ_prim,
    adjoin_pair_primitiveElements_eq_frobeniusPow_lcm hn hr_pos hβ_mem.2 hγ_prim,
    adjoin_pair_primitiveElements_eq_frobeniusPow_lcm hm hn hα_mem.2 hβ_mem.2,
    frobeniusPow_eq_iff (Nat.lcm_pos hm hr_pos) (Nat.lcm_pos hn hr_pos),
    frobeniusPow_eq_iff (Nat.lcm_pos hn hr_pos) (Nat.lcm_pos hm hn)]
  refine ⟨fun ⟨r', hγ_prim', h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨r, hγ_prim, h2.symm, h1.symm⟩⟩
  have hr'_eq : r' = r := ((mem_primitiveElements_iff_natDegree_minpoly r' γj).mp hγ_prim').symm
  rw [hr'_eq] at h1 h2; exact ⟨h2.symm, h1.symm⟩

/-- **Corollary 2.6**: when `Nat.Coprime m n`, conjugate cancellation holds
for `(α, β)` iff `op α β ∈ primitiveElements F K (m * n)`. -/
theorem satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) {α β : K}
    (hα : α ∈ primitiveSlice F K A m) (hβ : β ∈ primitiveSlice F K B n) :
    SatisfiesConjugateCancellationFor F K op m n α β ↔
      op α β ∈ primitiveElements F K (m * n) := by
  rw [satisfiesConjugateCancellationFor_iff_exists_primitiveElements_lcm hA hB hop hm hn hα hβ]
  simp only [hcop.gcd_eq_one, Nat.lt_one_iff, forall_eq, pow_zero, pow_one, hcop.lcm_eq_mul]
  have hn_lcm : Nat.lcm n (m * n) = m * n :=
    Nat.dvd_antisymm (Nat.lcm_dvd (dvd_mul_left n m) dvd_rfl) (Nat.dvd_lcm_right n (m * n))
  have hm_lcm : Nat.lcm m (m * n) = m * n :=
    Nat.dvd_antisymm (Nat.lcm_dvd (dvd_mul_right m n) dvd_rfl) (Nat.dvd_lcm_right m (m * n))
  refine ⟨fun ⟨r, hγ, h1, h2⟩ ↦ ?_, fun hγ ↦ ⟨m * n, hγ, hn_lcm.symm, hn_lcm.trans hm_lcm.symm⟩⟩
  have hm_dvd := hcop.dvd_of_dvd_mul_left ((h1 ▸ dvd_mul_right m n).trans (Nat.lcm_dvd_mul n r))
  have hn_dvd := hcop.symm.dvd_of_dvd_mul_left
    (((h1.trans h2) ▸ dvd_mul_left n m).trans (Nat.lcm_dvd_mul m r))
  rwa [Nat.dvd_antisymm (h1 ▸ Nat.dvd_lcm_right n r) (hcop.mul_dvd_of_dvd_of_dvd hm_dvd hn_dvd)]
    at hγ

/-- **Theorem 2.7 (, Generalized Brawley–Carlitz Theorem)**:
for positive `m, n` with nonempty primitive slices, primitive outputs of degree `m * n`,
irreducibility of composed products, and coprimality with conjugate cancellation are equivalent. -/
theorem general_brawley_carlitz_tfae
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hAm : (primitiveSlice F K A m).Nonempty) (hBn : (primitiveSlice F K B n).Nonempty) :
    List.TFAE
      [∀ α ∈ primitiveSlice F K A m, ∀ β ∈ primitiveSlice F K B n,
        op α β ∈ primitiveElements F K (m * n),
       ∀ f g : F[X], Irreducible f → Irreducible g →
        (∀ α ∈ (f.map (algebraMap F K)).roots, α ∈ primitiveSlice F K A m) →
        (∀ β ∈ (g.map (algebraMap F K)).roots, β ∈ primitiveSlice F K B n) →
        Irreducible (composedProduct F K op f g),
       Nat.Coprime m n ∧ SatisfiesConjugateCancellation F K A B op m n] := by
  have hdeg_comp : ∀ {α β : K}, α ∈ primitiveSlice F K A m → β ∈ primitiveSlice F K B n →
      (composedProduct F K op (minpoly F α) (minpoly F β)).natDegree = m * n := fun hα hβ ↦ by
    rw [natDegree_composedProduct hop (IsAlgClosed.splits _) (IsAlgClosed.splits _)
      (fun x hx ↦ (mem_primitiveSlice.mp (roots_minpoly_subset_slice hA hm hα x hx)).1)
      (fun y hy ↦ (mem_primitiveSlice.mp (roots_minpoly_subset_slice hB hn hβ y hy)).1),
      (mem_primitiveElements_iff_natDegree_minpoly m _).mp (mem_primitiveSlice.mp hα).2,
      (mem_primitiveElements_iff_natDegree_minpoly n _).mp (mem_primitiveSlice.mp hβ).2]
  tfae_have 1 → 2 := by
    intro h1 f g hfirr hgirr hfA hgB
    obtain ⟨α, hα_mem⟩ := exists_root_of_deg_pos (K := K) hfirr.ne_zero hfirr.natDegree_pos
    obtain ⟨β, hβ_mem⟩ := exists_root_of_deg_pos (K := K) hgirr.ne_zero hgirr.natDegree_pos
    have hα_sl := hfA α hα_mem; have hβ_sl := hgB β hβ_mem
    rw [composedProduct_eq_composedProduct_minpoly_of_irreducible op hfirr hgirr hα_mem hβ_mem]
    have hintγ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α β)).isIntegral
    have hmin_dvd := ((irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα_sl hβ_sl
      (minpoly.monic hintγ)).mpr ⟨0, Nat.gcd_pos_of_pos_left n hm, by simp⟩).2
    rw [Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hintγ)
      (monic_composedProduct F K op _ _) hmin_dvd
      (by rw [hdeg_comp hα_sl hβ_sl,
        (mem_primitiveElements_iff_natDegree_minpoly (m * n) (op α β)).mp (h1 α hα_sl β hβ_sl)])]
    exact minpoly.irreducible hintγ
  tfae_have 2 → 1 := by
    intro h2 α hα β hβ
    have hintα := (Algebra.IsAlgebraic.isAlgebraic (R := F) α).isIntegral
    have hintβ := (Algebra.IsAlgebraic.isAlgebraic (R := F) β).isIntegral
    have hintγ := (Algebra.IsAlgebraic.isAlgebraic (R := F) (op α β)).isIntegral
    have hcomp_irr := h2 (minpoly F α) (minpoly F β)
      (minpoly.irreducible hintα) (minpoly.irreducible hintβ)
      (roots_minpoly_subset_slice hA hm hα) (roots_minpoly_subset_slice hB hn hβ)
    have hmin_dvd := ((irreducible_dvd_composedProduct_minpoly_iff hA hB hop hm hn hα hβ
      (minpoly.monic hintγ)).mpr ⟨0, Nat.gcd_pos_of_pos_left n hm, by simp⟩).2
    have hcomp_eq := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (monic_composedProduct F K op _ _) (minpoly.monic hintγ)
      ((minpoly.irreducible hintγ).dvd_symm hcomp_irr hmin_dvd)
      (Polynomial.natDegree_le_of_dvd hmin_dvd (monic_composedProduct F K op _ _).ne_zero)
    exact (mem_primitiveElements_iff_natDegree_minpoly (m * n) (op α β)).mpr
      (by rw [hcomp_eq, hdeg_comp hα hβ])
  tfae_have 1 → 3 := by
    intro h1; obtain ⟨α₀, hα₀⟩ := hAm; obtain ⟨β₀, hβ₀⟩ := hBn
    have hle : IntermediateField.frobeniusPow F K (m * n) ≤
        IntermediateField.frobeniusPow F K (Nat.lcm m n) := by
      rw [← (mem_primitiveElements.mp (h1 α₀ hα₀ β₀ hβ₀)).2]
      exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (op_mem_frobeniusPow_lcm hA hB hop (primitiveSlice_subset_subfieldSlice F K A m hα₀)
          (primitiveSlice_subset_subfieldSlice F K B n hβ₀)))
    have hfd_lcm := finiteDimensional_frobeniusPow_of_pos F K (Nat.lcm_pos hm hn)
    have hfin_le := finrank_le_of_intermediateField_le hle
    rw [finrank_frobeniusPow_eq (Nat.mul_pos hm hn), finrank_frobeniusPow_eq (Nat.lcm_pos hm hn)]
      at hfin_le
    have hgcd_lcm := Nat.gcd_mul_lcm m n
    have hcop : Nat.Coprime m n := by
      rw [Nat.Coprime]; nlinarith [Nat.gcd_pos_of_pos_left n hm, Nat.lcm_pos hm hn]
    exact ⟨hcop, (satisfiesConjugateCancellation_iff_for hA hB op m n).mpr fun α hα β hβ ↦
      (satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
        hA hB hop hm hn hcop hα hβ).mpr (h1 α hα β hβ)⟩
  tfae_have 3 → 1 := fun ⟨hcop, hcc⟩ α hα β hβ ↦
    (satisfiesConjugateCancellationFor_iff_mem_primitiveElements_mul
      hA hB hop hm hn hcop hα hβ).mp
      ((satisfiesConjugateCancellation_iff_for hA hB op m n).mp hcc hα hβ)
  tfae_finish

/-- Pairwise equivalence `(1) ↔ (3)` of Theorem 2.7 (`general_brawley_carlitz_tfae`). -/
theorem mem_primitiveElements_mul_iff_coprime_and_cc
    {A B : Set K} (hA : IsFrobeniusInvariant F K A) (hB : IsFrobeniusInvariant F K B)
    {op : K → K → K} (hop : IsDiamondProduct F K A B op)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hAm : (primitiveSlice F K A m).Nonempty) (hBn : (primitiveSlice F K B n).Nonempty) :
    (∀ α ∈ primitiveSlice F K A m, ∀ β ∈ primitiveSlice F K B n,
        op α β ∈ primitiveElements F K (m * n)) ↔
      Nat.Coprime m n ∧ SatisfiesConjugateCancellation F K A B op m n :=
  (general_brawley_carlitz_tfae hA hB hop hm hn hAm hBn).out 1 3

end ConjugateCancellationCriteria

end Papers.arxiv_2402_14613
