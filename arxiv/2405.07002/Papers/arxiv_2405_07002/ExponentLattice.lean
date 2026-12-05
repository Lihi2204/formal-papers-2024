module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v2, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Ideal.Colon
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2405_07002.Preliminaries

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Exponent Lattices in Finitely Generated $\mathbb{Z}$-Algebras (`arXiv:2405.07002`, Section 3)

Formalizes Section 3 of Martin Kreuzer and Florian Walsh, *Computing the unit group of a
commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`): exponent lattices of unit tuples,
ideal splitting via saturation, strong Gröbner basis leading-coefficient LCM splitting into
rational and finite-characteristic components, Hensel lifting of exponent lattices modulo prime
powers $p^e \to p^{e+1}$, and correctness of the exponent-lattice reduction algorithm.

## Main declarations

* `Papers.«arxiv-2405.07002».exponentLattice`, `mem_exponentLattice_iff`,
  `exponentLattice_map_of_injective`, `exponentLattice_map_ringEquiv`,
  `exponentLattice_quotient_inf`, `exponentLattice_quotient_iInf`,
  `exponentLattice_quotient_le_of_le`: exponent lattices and functoriality / intersection laws.
* `Papers.«arxiv-2405.07002».ideal_eq_colon_inf_sup`, `exists_pow_elemSaturation_eq_colon`:
  saturation splitting $I = (I : f^m) \cap (I + \langle f^m \rangle)$ and Noetherian stabilization.
* `Papers.«arxiv-2405.07002».leadingCoeffLcm`, `ratMap`,
  `ideal_rat_extension_comap_eq_torsion`, `ideal_rat_extension_comap_eq_elemSaturation`,
  `strong_groebner_lcm_splitting`, `ideal_inter_int_eq_bot_iff_rank_pos`,
  `torsionExponent_splitting`, `torsionExponent_dvd_of_rat_comap_le_colon`: rational contraction,
  strong Gröbner basis LCM splitting, rank criterion, and torsion-exponent splitting.
* `Papers.«arxiv-2405.07002».exists_hensel_witness`, `hensel_lifting_exponentLattice_general`,
  `hensel_lifting_exponentLattice`, `colon_pow_le_sup_of_colon_eq_self`: Hensel lifting modulo
  $(I : p^e) + \langle p \rangle$ and specialization to $I + \langle p \rangle$.
* `Papers.«arxiv-2405.07002».baseChangeQuotientEquiv`, `rat_baseChange_exponentLattice`,
  `exponentLattice_split_zero`, `exponentLattice_eq_rat_of_lcm_eq_one`,
  `exponentLattice_split_torsionExponent`, `ideal_eq_iInf_prime_powers`,
  `exponentLattice_split_prime_powers`, `zmod_baseChange_exponentLattice`,
  `exponentLattice_prime_power_step_eq`: base-change isomorphisms and algorithm correctness.

## Source correspondence

* `unit_group_paper.tex`, Section 3 (`arXiv:2405.07002`):
  * Definition (lines 304–310): `exponentLattice`, `mem_exponentLattice_iff`.
  * Lemma (`\label{lemma:splitting}`, lines 335–344): `ideal_eq_colon_inf_sup`.
  * Proposition (`\label{prop:gb_lcm}`, lines 350–365): `leadingCoeffLcm`, `ratMap`,
    `ideal_rat_extension_comap_eq_elemSaturation`, `exists_pow_elemSaturation_eq_colon`,
    `strong_groebner_lcm_splitting`.
  * Proposition (`\label{prop:hensel_lifting}`, lines 393–429): `exists_hensel_witness`,
    `hensel_lifting_exponentLattice_general`, `hensel_lifting_exponentLattice`.
  * Algorithm (`\label{alg:exp_lattice_z-algebra}`, lines 459–514): `baseChangeQuotientEquiv`,
    `rat_baseChange_exponentLattice`, `exponentLattice_split_zero`,
    `exponentLattice_eq_rat_of_lcm_eq_one`, `ideal_eq_iInf_prime_powers`,
    `exponentLattice_split_prime_powers`, `zmod_baseChange_exponentLattice`,
    `exponentLattice_prime_power_step_eq`.
  * Remark (`\label{rem:impl_exp_lattice}`(a, b), lines 520–535):
    `ideal_inter_int_eq_bot_iff_rank_pos`, `torsionExponent_splitting`,
    `torsionExponent_dvd_of_rat_comap_le_colon`, `exponentLattice_split_torsionExponent`.

## Formalization notes

Two statements in Section 3 of `arXiv:2405.07002` require refined formulations:
* In `\label{prop:gb_lcm}` (lines 350–361) and `\label{alg:exp_lattice_z-algebra}` (lines 469–476),
  $N = \mathrm{lcm}(\mathrm{LC}(g_i))$ requires a saturation power $N^m$ with
  $(I : N^\infty) = (I : N^m)$ (or the torsion exponent $\tau$ for finite $\mathbb{Z}$-algebras).
* In `\label{prop:hensel_lifting}` (lines 393–415) and `\label{alg:exp_lattice_z-algebra}`
  (lines 484–493), $I \cap \mathbb{Z} = \{0\}$ does not exclude $p$-torsion in $P/I$; in general
  the linear equation holds modulo $(I : p^e) + \langle p \rangle$ and specializes to
  $I + \langle p \rangle$ when $(I : p^e) \subseteq I + \langle p \rangle$.
-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped MonomialOrder TensorProduct

/-! ### Exponent lattices and functoriality -/

section ExponentLatticeBasic

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The **exponent lattice** of a `k`-tuple of units `f : Fin k → Rˣ` in a commutative ring `R`:
the `ℤ`-submodule `{a : Fin k → ℤ | ∏ i, f i ^ a i = 1}` of `Fin k → ℤ`. -/
def exponentLattice {k : ℕ} (f : Fin k → Rˣ) : Submodule ℤ (Fin k → ℤ) where
  carrier := {a : Fin k → ℤ | ∏ i, f i ^ a i = 1}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∏ i, f i ^ (a i + b i) = 1
    simp_rw [zpow_add]
    rw [Finset.prod_mul_distrib, ha, hb, mul_one]
  smul_mem' c {a} ha := by
    change ∏ i, f i ^ (c * a i) = 1
    simp_rw [mul_comm c, zpow_mul]
    rw [Finset.prod_zpow, ha, one_zpow]

@[simp]
theorem mem_exponentLattice_iff {k : ℕ} (f : Fin k → Rˣ) (a : Fin k → ℤ) :
    a ∈ exponentLattice f ↔ ∏ i, f i ^ a i = 1 :=
  Iff.rfl

private lemma units_map_prod_zpow {k : ℕ} (φ : R →+* S) (f : Fin k → Rˣ) (a : Fin k → ℤ) :
    ∏ i, Units.map φ.toMonoidHom (f i) ^ a i = Units.map φ.toMonoidHom (∏ i, f i ^ a i) := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (map_zpow _ _ _).symm

/-- Any ring homomorphism induces an inclusion of exponent lattices. -/
theorem exponentLattice_le_map {k : ℕ} (φ : R →+* S) (f : Fin k → Rˣ) :
    exponentLattice f ≤ exponentLattice (Units.map φ.toMonoidHom ∘ f) := by
  intro a ha
  rw [mem_exponentLattice_iff] at ha ⊢
  change ∏ i, Units.map φ.toMonoidHom (f i) ^ a i = 1
  rw [units_map_prod_zpow, ha, map_one]

/-- An injective ring homomorphism preserves the exponent lattice of any tuple of units. -/
theorem exponentLattice_map_of_injective {k : ℕ} (φ : R →+* S) (hφ : Function.Injective φ)
    (f : Fin k → Rˣ) :
    exponentLattice (Units.map φ.toMonoidHom ∘ f) = exponentLattice f := by
  refine le_antisymm ?_ (exponentLattice_le_map φ f)
  intro a ha
  rw [mem_exponentLattice_iff] at ha ⊢
  change ∏ i, Units.map φ.toMonoidHom (f i) ^ a i = 1 at ha
  rw [units_map_prod_zpow] at ha
  apply Units.ext
  apply hφ
  have hval : φ ((∏ i, f i ^ a i : Rˣ) : R) = 1 := by
    have h1 := congrArg Units.val ha
    rw [Units.coe_map, Units.val_one] at h1
    exact h1
  rw [Units.val_one, map_one]
  exact hval

/-- A ring isomorphism preserves the exponent lattice of any tuple of units. -/
theorem exponentLattice_map_ringEquiv {k : ℕ} (e : R ≃+* S) (f : Fin k → Rˣ) :
    exponentLattice (Units.map e.toRingHom.toMonoidHom ∘ f) = exponentLattice f :=
  exponentLattice_map_of_injective e.toRingHom e.injective f

/-- If `I ≤ J`, the exponent lattice modulo `I` is contained in the exponent lattice modulo `J`. -/
theorem exponentLattice_quotient_le_of_le {k : ℕ} {I J : Ideal R} (h : I ≤ J)
    (f : Fin k → (R ⧸ I)ˣ) :
    exponentLattice f ≤ exponentLattice (Units.map (Ideal.Quotient.factor h).toMonoidHom ∘ f) :=
  exponentLattice_le_map (Ideal.Quotient.factor h) f

private lemma mem_exponentLattice_factor_iff {k : ℕ} {I J : Ideal R} (h : I ≤ J)
    (f : Fin k → (R ⧸ I)ˣ) (a : Fin k → ℤ) {r : R}
    (hr : Ideal.Quotient.mk I r = (∏ i, f i ^ a i : (R ⧸ I)ˣ)) :
    a ∈ exponentLattice (Units.map (Ideal.Quotient.factor h).toMonoidHom ∘ f) ↔ r - 1 ∈ J := by
  rw [mem_exponentLattice_iff]
  change ∏ i, Units.map (Ideal.Quotient.factor h).toMonoidHom (f i) ^ a i = 1 ↔ r - 1 ∈ J
  rw [units_map_prod_zpow, ← Units.val_inj, Units.coe_map, Units.val_one, ← hr]
  change Ideal.Quotient.factor h (Ideal.Quotient.mk I r) = 1 ↔ r - 1 ∈ J
  rw [Ideal.Quotient.factor_mk, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The exponent lattice modulo `I₁ ⊓ I₂` equals the infimum of the exponent lattices modulo `I₁`
and `I₂`. -/
theorem exponentLattice_quotient_inf {k : ℕ} (I₁ I₂ : Ideal R)
    (f : Fin k → (R ⧸ (I₁ ⊓ I₂))ˣ) :
    exponentLattice f =
      exponentLattice (Units.map (Ideal.Quotient.factor inf_le_left).toMonoidHom ∘ f) ⊓
        exponentLattice (Units.map (Ideal.Quotient.factor inf_le_right).toMonoidHom ∘ f) := by
  refine le_antisymm (le_inf (exponentLattice_quotient_le_of_le inf_le_left f)
    (exponentLattice_quotient_le_of_le inf_le_right f)) fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp ha
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((∏ i, f i ^ a i : (R ⧸ (I₁ ⊓ I₂))ˣ) : R ⧸ (I₁ ⊓ I₂))
  have h12 : r - 1 ∈ I₁ ⊓ I₂ :=
    ⟨(mem_exponentLattice_factor_iff inf_le_left f a hr).mp h1,
      (mem_exponentLattice_factor_iff inf_le_right f a hr).mp h2⟩
  rw [mem_exponentLattice_iff, ← Units.val_inj, Units.val_one, ← hr, ← sub_eq_zero,
    ← map_one (Ideal.Quotient.mk _), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h12

/-- If `I = I₁ ⊓ I₂`, the exponent lattice modulo `I` equals the intersection of the exponent
lattices modulo `I₁` and `I₂`. -/
theorem exponentLattice_quotient_eq_inf_of_eq_inf {k : ℕ} {I I₁ I₂ : Ideal R} (h : I = I₁ ⊓ I₂)
    (f : Fin k → (R ⧸ I)ˣ) :
    exponentLattice f =
      exponentLattice
          (Units.map (Ideal.Quotient.factor (h.le.trans inf_le_left)).toMonoidHom ∘ f) ⊓
        exponentLattice
          (Units.map (Ideal.Quotient.factor (h.le.trans inf_le_right)).toMonoidHom ∘ f) := by
  subst h
  exact exponentLattice_quotient_inf I₁ I₂ f

/-- The exponent lattice modulo an indexed intersection `⨅ i, I i` equals the indexed intersection
of the exponent lattices modulo each `I i`. -/
theorem exponentLattice_quotient_iInf {ι : Type*} {k : ℕ} (I : ι → Ideal R)
    (f : Fin k → (R ⧸ ⨅ i, I i)ˣ) :
    exponentLattice f =
      ⨅ i, exponentLattice (Units.map (Ideal.Quotient.factor (iInf_le I i)).toMonoidHom ∘ f) := by
  refine le_antisymm (le_iInf fun i ↦ exponentLattice_quotient_le_of_le (iInf_le I i) f) fun a ha ↦
    ?_
  rw [Submodule.mem_iInf] at ha
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((∏ j, f j ^ a j : (R ⧸ ⨅ i, I i)ˣ) : R ⧸ ⨅ i, I i)
  have hmem : r - 1 ∈ ⨅ i, I i :=
    Ideal.mem_iInf.mpr fun i ↦ (mem_exponentLattice_factor_iff (iInf_le I i) f a hr).mp (ha i)
  rw [mem_exponentLattice_iff, ← Units.val_inj, Units.val_one, ← hr, ← sub_eq_zero,
    ← map_one (Ideal.Quotient.mk _), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

end ExponentLatticeBasic

/-! ### Ideal splitting via saturation -/

section IdealSplitting

/-- **Ideal splitting lemma.** Over any commutative ring `R`, if the principal saturation
`I.elemSaturation f` stabilizes at exponent `m`, then `I = (I : f^m) ⊓ (I ⊔ span {f ^ m})`. -/
theorem ideal_eq_colon_inf_sup {R : Type*} [CommRing R] (I : Ideal R) (f : R) {m : ℕ}
    (hm : I.elemSaturation f = I.colon ((Ideal.span {f ^ m} : Ideal R) : Set R)) :
    I = I.colon ((Ideal.span {f ^ m} : Ideal R) : Set R) ⊓ (I ⊔ Ideal.span {f ^ m}) := by
  refine le_antisymm (le_inf Ideal.le_colon le_sup_left) fun x hx ↦ ?_
  obtain ⟨hx_col, hx_sup⟩ := Ideal.mem_inf.mp hx
  rcases Submodule.mem_sup.mp hx_sup with ⟨u, hu, v, hv, rfl⟩
  rcases Ideal.mem_span_singleton.mp hv with ⟨r, rfl⟩
  have hxf : (u + f ^ m * r) * f ^ m ∈ I :=
    Ideal.mem_colon_set_iff.mp hx_col (f ^ m) (Ideal.mem_span_singleton_self _)
  have hsub : f ^ (m + m) * r ∈ I := by
    have heq : f ^ (m + m) * r = (u + f ^ m * r) * f ^ m - u * f ^ m := by
      rw [pow_add]
      ring
    exact heq ▸ I.sub_mem hxf (I.mul_mem_right (f ^ m) hu)
  have hsat : r ∈ I.colon ((Ideal.span {f ^ m} : Ideal R) : Set R) :=
    hm ▸ Ideal.mem_elemSaturation_iff.mpr ⟨m + m, hsub⟩
  have hrf : f ^ m * r ∈ I :=
    mul_comm r (f ^ m) ▸ Ideal.mem_colon_set_iff.mp hsat (f ^ m) (Ideal.mem_span_singleton_self _)
  exact I.add_mem hu hrf

/-- Over a Noetherian commutative ring `R`, the principal saturation `I.elemSaturation a`
stabilizes at some finite power `a ^ m`. -/
theorem exists_pow_elemSaturation_eq_colon {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (a : R) :
    ∃ m : ℕ, I.elemSaturation a = I.colon ((Ideal.span {a ^ m} : Ideal R) : Set R) := by
  obtain ⟨m, hm⟩ := Ideal.exists_colon_pow_eq_idealSaturation I (Ideal.span {a})
  refine ⟨m, ?_⟩
  rw [Ideal.elemSaturation_def, ← hm m le_rfl, Ideal.span_singleton_pow]

end IdealSplitting

/-! ### Strong Gröbner basis LCM splitting and torsion exponent -/

section GroebnerLcmSplitting

/-- Least common multiple of the absolute values of the `σ`-leading coefficients of `G`. -/
noncomputable def leadingCoeffLcm {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) ℤ)) : ℕ :=
  G.lcm (fun g ↦ (σ.leadingCoeff g).natAbs)

theorem leadingCoeffLcm_def {n : ℕ} (σ : MonomialOrder (Fin n))
    (G : Finset (MvPolynomial (Fin n) ℤ)) :
    leadingCoeffLcm σ G = G.lcm (fun g ↦ (σ.leadingCoeff g).natAbs) := by
  rfl

/-- Every polynomial in `G` has `σ`-leading coefficient dividing `leadingCoeffLcm σ G` in `ℤ`. -/
theorem leadingCoeff_dvd_leadingCoeffLcm {n : ℕ} (σ : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) ℤ)} {g : MvPolynomial (Fin n) ℤ} (hg : g ∈ G) :
    σ.leadingCoeff g ∣ (leadingCoeffLcm σ G : ℤ) :=
  Int.natAbs_dvd.mp (Int.ofNat_dvd.mpr (Finset.dvd_lcm hg))

/-- If `0 ∉ G`, then `leadingCoeffLcm σ G` is strictly positive. -/
theorem leadingCoeffLcm_pos_of_zero_notMem {n : ℕ} (σ : MonomialOrder (Fin n))
    {G : Finset (MvPolynomial (Fin n) ℤ)} (h0 : (0 : MvPolynomial (Fin n) ℤ) ∉ G) :
    0 < leadingCoeffLcm σ G := by
  refine Nat.pos_of_ne_zero fun hz ↦ ?_
  rw [leadingCoeffLcm_def, Finset.lcm_eq_zero_iff] at hz
  rcases hz with ⟨g, hgG, hglc⟩
  exact h0 ((σ.leadingCoeff_eq_zero_iff.mp (Int.natAbs_eq_zero.mp hglc)) ▸ hgG)

/-- The canonical embedding `ℤ[x_1, ..., x_n] →+* ℚ[x_1, ..., x_n]`. -/
noncomputable def ratMap (n : ℕ) : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

theorem ratMap_def (n : ℕ) : ratMap n = MvPolynomial.map (Int.castRingHom ℚ) := by rfl

theorem ratMap_C (n : ℕ) (c : ℤ) : ratMap n (C c) = C (c : ℚ) := by simp [ratMap]

@[simp]
theorem ratMap_X (n : ℕ) (i : Fin n) : ratMap n (X i) = X i := by simp [ratMap]

/-- The canonical map `ℤ[x_1, ..., x_n] →+* ℚ[x_1, ..., x_n]` is injective. -/
theorem ratMap_injective (n : ℕ) : Function.Injective (ratMap n) :=
  MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

private lemma exists_rat_poly_clear_den {n : ℕ} (q : MvPolynomial (Fin n) ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ p : MvPolynomial (Fin n) ℤ, C (d : ℚ) * q = ratMap n p := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨(r.den : ℤ), Int.ofNat_ne_zero.mpr r.den_nz, C r.num, ?_⟩
    rw [ratMap_C, ← map_mul]
    congr 1
    have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hdef : r = (r.num : ℚ) / (r.den : ℚ) := by
      simpa [Rat.cast_id] using (Rat.cast_def (K := ℚ) r)
    calc
      ((r.den : ℤ) : ℚ) * r = (r.den : ℚ) * ((r.num : ℚ) / (r.den : ℚ)) := by
        rw [Int.cast_natCast, ← hdef]
      _ = (r.num : ℚ) := mul_div_cancel₀ _ hden
  | add q₁ q₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁, p₁, hp₁⟩
    rcases ih₂ with ⟨d₂, hd₂, p₂, hp₂⟩
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, C d₂ * p₁ + C d₁ * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, ratMap_C, ratMap_C, ← hp₁, ← hp₂, Int.cast_mul, map_mul]
    ring
  | mul_X q i ih =>
    rcases ih with ⟨d, hd, p, hp⟩
    exact ⟨d, hd, p * X i, by rw [map_mul, ratMap_X, ← hp, mul_assoc]⟩

/-- An integer polynomial lies in `Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n]` if and only if some
nonzero integer multiple of it belongs to `I`. -/
theorem ideal_rat_extension_comap_eq_torsion {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    (f : MvPolynomial (Fin n) ℤ) :
    f ∈ Ideal.comap (ratMap n) (I.map (ratMap n)) ↔ ∃ d : ℤ, d ≠ 0 ∧ C d * f ∈ I := by
  constructor
  · intro hf
    have hclear : ∀ p ∈ Ideal.span (ratMap n '' (I : Set (MvPolynomial (Fin n) ℤ))),
        ∃ d : ℤ, d ≠ 0 ∧ ∃ g ∈ I, C (d : ℚ) * p = ratMap n g := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem _ hx => rcases hx with ⟨g, hgI, rfl⟩; exact ⟨1, one_ne_zero, g, hgI, by simp⟩
      | zero => exact ⟨1, one_ne_zero, 0, I.zero_mem, by simp⟩
      | add _ _ _ _ ihx ihy =>
        rcases ihx with ⟨d₁, hd₁, g₁, hg₁, h₁⟩
        rcases ihy with ⟨d₂, hd₂, g₂, hg₂, h₂⟩
        refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, C d₂ * g₁ + C d₁ * g₂,
          I.add_mem (I.mul_mem_left _ hg₁) (I.mul_mem_left _ hg₂), ?_⟩
        rw [map_add, map_mul, map_mul, ratMap_C, ratMap_C, ← h₁, ← h₂, Int.cast_mul, map_mul]
        ring
      | smul q _ _ ihx =>
        rcases exists_rat_poly_clear_den q with ⟨m, hm, q₀, hq₀⟩
        rcases ihx with ⟨d, hd, g, hg, hxg⟩
        refine ⟨m * d, mul_ne_zero hm hd, q₀ * g, I.mul_mem_left _ hg, ?_⟩
        rw [smul_eq_mul, map_mul, ← hq₀, ← hxg, Int.cast_mul, map_mul]
        ring
    rcases hclear (ratMap n f) hf with ⟨d, hd, g, hgI, hdg⟩
    have hdg' : ratMap n (C d * f) = ratMap n g := by
      rw [map_mul, ratMap_C]
      exact hdg
    exact ⟨d, hd, (ratMap_injective n hdg') ▸ hgI⟩
  · rintro ⟨d, hd, hdf⟩
    have hmul : C ((d : ℚ)⁻¹) * ratMap n (C d * f) ∈ I.map (ratMap n) :=
      Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (ratMap n) hdf)
    have hsimp : C ((d : ℚ)⁻¹) * ratMap n (C d * f) = ratMap n f := by
      rw [map_mul, ratMap_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hd),
        map_one, one_mul]
    rw [Ideal.mem_comap, ← hsimp]
    exact hmul

/-- For any finite strong `σ`-Gröbner basis `G` of `I ⊆ ℤ[x_1, ..., x_n]` with `0 ∉ G`, the
contraction `Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n]` equals
`I.elemSaturation (C (leadingCoeffLcm σ G : ℤ))`. -/
theorem ideal_rat_extension_comap_eq_elemSaturation {n : ℕ} {σ : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℤ)} {G : Finset (MvPolynomial (Fin n) ℤ)}
    (hG : IsStrongGroebnerBasis σ (G : Set (MvPolynomial (Fin n) ℤ)) I)
    (h0 : (0 : MvPolynomial (Fin n) ℤ) ∉ G) :
    Ideal.comap (ratMap n) (I.map (ratMap n)) =
      I.elemSaturation (C (leadingCoeffLcm σ G : ℤ)) := by
  set N : ℕ := leadingCoeffLcm σ G
  have hNz : (N : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (leadingCoeffLcm_pos_of_zero_notMem σ h0))
  rcases (isStrongGroebnerBasis_iff σ (G : Set (MvPolynomial (Fin n) ℤ)) I).mp hG with
    ⟨hGsub, hGdiv⟩
  refine le_antisymm ?_ ?_
  · have hind : ∀ (d : WithBot σ.syn) (f : MvPolynomial (Fin n) ℤ),
        σ.toWithBotSyn (σ.withBotDegree f) ≤ d →
        f ∈ Ideal.comap (ratMap n) (I.map (ratMap n)) → f ∈ I.elemSaturation (C (N : ℤ)) := by
      intro d
      induction d using WellFoundedLT.induction with
      | ind d ih =>
        intro f hfd hf
        rcases eq_or_ne f 0 with rfl | hf0
        · exact Ideal.zero_mem _
        rcases (ideal_rat_extension_comap_eq_torsion I f).mp hf with ⟨c, hc0, hcfI⟩
        have hCc0 : (C c : MvPolynomial (Fin n) ℤ) ≠ 0 := by simpa using hc0
        rcases hGdiv (C c * f) hcfI (mul_ne_zero hCc0 hf0) with ⟨g, hgG, hg0, hdeg_cf, _⟩
        rw [σ.degree_mul hCc0 hf0, σ.degree_C, zero_add] at hdeg_cf
        rcases leadingCoeff_dvd_leadingCoeffLcm σ hgG with ⟨q, hq⟩
        set a : ℤ := σ.leadingCoeff f
        set u : Fin n →₀ ℕ := σ.degree f - σ.degree g
        set f₁ : MvPolynomial (Fin n) ℤ := C (N : ℤ) * f - monomial u (a * q) * g
        have hCN0 : (C (N : ℤ) : MvPolynomial (Fin n) ℤ) ≠ 0 := by simpa using hNz
        have hNf0 : C (N : ℤ) * f ≠ 0 := mul_ne_zero hCN0 hf0
        have hq0 : q ≠ 0 := fun hqz ↦ hNz (by rw [hqz, mul_zero] at hq; exact hq)
        have haq0 : a * q ≠ 0 := mul_ne_zero (σ.leadingCoeff_ne_zero_iff.mpr hf0) hq0
        have hmon0 : (monomial u (a * q) : MvPolynomial (Fin n) ℤ) ≠ 0 := by simpa using haq0
        have hmg0 : monomial u (a * q) * g ≠ 0 := mul_ne_zero hmon0 hg0
        have hdeg_Nf : σ.degree (C (N : ℤ) * f) = σ.degree f := by
          rw [σ.degree_mul hCN0 hf0, σ.degree_C, zero_add]
        have hdeg_mg : σ.degree (monomial u (a * q) * g) = σ.degree f := by
          rw [σ.degree_mul hmon0 hg0, σ.degree_monomial,
            ite_eq_right_iff.mpr (fun h ↦ absurd h haq0), tsub_add_cancel_of_le hdeg_cf]
        have hwb_Nf : σ.withBotDegree (C (N : ℤ) * f) = σ.withBotDegree f := by
          rw [(σ.withBotDegree_eq_coe_degree_iff _).mpr hNf0,
            (σ.withBotDegree_eq_coe_degree_iff _).mpr hf0, hdeg_Nf]
        have hwb_le : σ.toWithBotSyn (σ.withBotDegree (monomial u (a * q) * g)) ≤
            σ.toWithBotSyn (σ.withBotDegree (C (N : ℤ) * f)) := by
          rw [(σ.withBotDegree_eq_coe_degree_iff _).mpr hmg0,
            (σ.withBotDegree_eq_coe_degree_iff _).mpr hNf0, hdeg_mg, hdeg_Nf]
        have hlc_eq : σ.leadingCoeff (C (N : ℤ) * f) =
            σ.leadingCoeff (monomial u (a * q) * g) := by
          rw [σ.leadingCoeff_mul, σ.leadingCoeff_C, σ.leadingCoeff_mul,
            σ.leadingCoeff_monomial, hq]
          ring
        have hcoeff_eq : (monomial u (a * q) * g).coeff (σ.degree (C (N : ℤ) * f)) =
            σ.leadingCoeff (C (N : ℤ) * f) := by
          rw [hdeg_Nf, ← hdeg_mg]
          exact hlc_eq.symm
        have hlt : σ.toWithBotSyn (σ.withBotDegree f₁) < d :=
          lt_of_lt_of_le (σ.withBotDegree_sub_lt hNf0 hwb_le hcoeff_eq) (hwb_Nf.symm ▸ hfd)
        have hgI : g ∈ I := hGsub hgG
        have hf₁_sat := ih _ hlt f₁ le_rfl
          (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hf)
            (Ideal.mul_mem_left _ _ (Ideal.le_comap_map hgI)))
        rcases Ideal.mem_elemSaturation_iff.mp hf₁_sat with ⟨k, hk⟩
        refine Ideal.mem_elemSaturation_iff.mpr ⟨k + 1, ?_⟩
        have hsplit : C (N : ℤ) ^ (k + 1) * f =
            C (N : ℤ) ^ k * f₁ + (C (N : ℤ) ^ k * monomial u (a * q)) * g := by
          simp only [f₁, pow_succ]
          ring
        exact hsplit ▸ I.add_mem hk (I.mul_mem_left _ hgI)
    exact fun f hf ↦ hind _ f le_rfl hf
  · intro f hf
    rcases Ideal.mem_elemSaturation_iff.mp hf with ⟨k, hk⟩
    exact (ideal_rat_extension_comap_eq_torsion I f).mpr
      ⟨(N : ℤ) ^ k, pow_ne_zero k hNz, by simpa [map_pow] using hk⟩

/-- **Strong Gröbner basis LCM splitting.** For a finite minimal strong `σ`-Gröbner basis `G` of
`I`, `N = leadingCoeffLcm σ G`, and a stabilization exponent `m` with
`I.elemSaturation (C N) = I.colon (span {C N ^ m})`:
1. `I = (I : C N ^ m) ⊓ (I ⊔ span {C N ^ m})`, and
2. `Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n] = (I : C N ^ m)`. -/
theorem strong_groebner_lcm_splitting {n : ℕ} {σ : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℤ)} {G : Finset (MvPolynomial (Fin n) ℤ)}
    (hG : IsMinimalStrongGroebnerBasis σ (G : Set (MvPolynomial (Fin n) ℤ)) I) {m : ℕ}
    (hm : I.elemSaturation (C (leadingCoeffLcm σ G : ℤ)) =
      I.colon ((Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ))) :
    I = I.colon ((Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m} : Ideal (MvPolynomial (Fin n) ℤ)) :
          Set (MvPolynomial (Fin n) ℤ)) ⊓
          (I ⊔ Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m}) ∧
      Ideal.comap (ratMap n) (I.map (ratMap n)) =
        I.colon ((Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m} : Ideal (MvPolynomial (Fin n) ℤ)) :
          Set (MvPolynomial (Fin n) ℤ)) :=
  ⟨ideal_eq_colon_inf_sup I (C (leadingCoeffLcm σ G : ℤ)) hm,
    (ideal_rat_extension_comap_eq_elemSaturation hG.isStrongGroebnerBasis hG.zero_notMem).trans hm⟩

/-- For a finite `ℤ`-algebra `R = ℤ[x_1, ..., x_n] ⧸ I`, the contraction `I ∩ ℤ` is zero if and
only if the torsion-free rank `Module.finrank ℤ (R ⧸ Submodule.torsion ℤ R)` is positive. -/
theorem ideal_inter_int_eq_bot_iff_rank_pos {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    I.comap (C : ℤ →+* MvPolynomial (Fin n) ℤ) = ⊥ ↔
      0 < Module.finrank ℤ ((MvPolynomial (Fin n) ℤ ⧸ I) ⧸
        Submodule.torsion ℤ (MvPolynomial (Fin n) ℤ ⧸ I)) := by
  set R := MvPolynomial (Fin n) ℤ ⧸ I
  have : StrongRankCondition ℤ := StrongRankCondition.of_isNoetherian
  have : Module.IsTorsionFree ℤ (R ⧸ Submodule.torsion ℤ R) :=
    Submodule.isTorsionFree_iff_torsion_eq_bot.mpr Submodule.QuotientTorsion.torsion_eq_bot
  rw [Module.finrank_pos_iff, Submodule.Quotient.nontrivial_iff]
  constructor
  · intro hbot htop
    rcases (htop ▸ Submodule.mem_top : (1 : R) ∈ Submodule.torsion ℤ R) with ⟨⟨c, hc0⟩, hc1⟩
    have hcI : C c ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa [zsmul_eq_mul, mul_one] using hc1)
    have hc_mem : c ∈ I.comap (C : ℤ →+* MvPolynomial (Fin n) ℤ) := hcI
    rw [hbot, Ideal.mem_bot] at hc_mem
    exact nonZeroDivisors.ne_zero hc0 hc_mem
  · intro hne
    rw [Submodule.eq_bot_iff]
    intro c hc
    by_contra hc0
    refine hne (eq_top_iff.mpr fun x _ ↦ ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩)
    have hcR : (c : R) = 0 := by
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_comap.mp hc)
    change c • x = 0
    rw [zsmul_eq_mul, hcR, zero_mul]

/-- For a finite `ℤ`-algebra `R = ℤ[x_1, ..., x_n] ⧸ I` with torsion exponent
`τ = torsionExponent R`, `I.colon (span {C τ}) = Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n]` and
`I = I.colon (span {C τ}) ⊓ (I ⊔ span {C τ})`. -/
theorem torsionExponent_splitting {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)] :
    let τ : ℕ := torsionExponent (MvPolynomial (Fin n) ℤ ⧸ I)
    I.colon ((Ideal.span {C (τ : ℤ)} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ)) = Ideal.comap (ratMap n) (I.map (ratMap n)) ∧
      I = I.colon ((Ideal.span {C (τ : ℤ)} : Ideal (MvPolynomial (Fin n) ℤ)) :
            Set (MvPolynomial (Fin n) ℤ)) ⊓ (I ⊔ Ideal.span {C (τ : ℤ)}) := by
  intro τ
  have hτz : (τ : ℤ) ≠ 0 :=
    Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (torsionExponent_pos (MvPolynomial (Fin n) ℤ ⧸ I)))
  have hcol_eq : I.colon ((Ideal.span {C (τ : ℤ)} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ)) =
      Ideal.comap (ratMap n) (I.map (ratMap n)) := by
    refine le_antisymm (fun f hf ↦ (ideal_rat_extension_comap_eq_torsion I f).mpr
      ⟨(τ : ℤ), hτz, mul_comm f (C (τ : ℤ)) ▸
        Ideal.mem_colon_set_iff.mp hf (C (τ : ℤ)) (Ideal.mem_span_singleton_self _)⟩) fun f hf ↦ ?_
    rcases (ideal_rat_extension_comap_eq_torsion I f).mp hf with ⟨d, hd0, hdf⟩
    have htor : Ideal.Quotient.mk I f ∈ Submodule.torsion ℤ (MvPolynomial (Fin n) ℤ ⧸ I) :=
      ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd0⟩,
        by simpa [map_mul, zsmul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hdf⟩
    have hmem : C (τ : ℤ) * f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa [map_mul, zsmul_eq_mul] using torsionExponent_smul_eq_zero htor)
    rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    exact hmem
  have hsat : I.elemSaturation (C (τ : ℤ)) =
      I.colon ((Ideal.span {C (τ : ℤ) ^ 1} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ)) := by
    rw [pow_one]
    refine le_antisymm (fun f hf ↦ ?_) (Ideal.colon_le_idealSaturation I _)
    rw [hcol_eq]
    rcases Ideal.mem_elemSaturation_iff.mp hf with ⟨k, hk⟩
    exact (ideal_rat_extension_comap_eq_torsion I f).mpr
      ⟨(τ : ℤ) ^ k, pow_ne_zero k hτz, by simpa [map_pow] using hk⟩
  exact ⟨hcol_eq, by simpa [pow_one] using ideal_eq_colon_inf_sup I (C (τ : ℤ)) hsat⟩

/-- Any natural number `M` satisfying `Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n] ≤ (I : C M)` is
divisible by `torsionExponent (ℤ[x_1, ..., x_n] ⧸ I)`. -/
theorem torsionExponent_dvd_of_rat_comap_le_colon {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    {M : ℕ}
    (hM : Ideal.comap (ratMap n) (I.map (ratMap n)) ≤
      I.colon ((Ideal.span {C (M : ℤ)} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ))) :
    torsionExponent (MvPolynomial (Fin n) ℤ ⧸ I) ∣ M := by
  refine torsionExponent_dvd_of_forall_smul_eq_zero fun x hx ↦ ?_
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rcases hx with ⟨⟨d, hd0⟩, hdf⟩
  have hmem : C d * f ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
    (by simpa [map_mul, zsmul_eq_mul] using hdf)
  have hrat := (ideal_rat_extension_comap_eq_torsion I f).mpr
    ⟨d, nonZeroDivisors.ne_zero hd0, hmem⟩
  have hMf : C (M : ℤ) * f ∈ I := mul_comm f (C (M : ℤ)) ▸
    Ideal.mem_colon_set_iff.mp (hM hrat) (C (M : ℤ)) (Ideal.mem_span_singleton_self _)
  simpa [map_mul, zsmul_eq_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hMf

end GroebnerLcmSplitting

/-! ### Hensel lifting for exponent lattices modulo prime powers -/

section HenselLifting

private lemma one_add_pow_of_mul_self_eq_zero {S : Type*} [CommRing S] {x : S} (hx : x * x = 0) :
    ∀ n : ℕ, (1 + x) ^ n = 1 + (n : S) * x
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, one_add_pow_of_mul_self_eq_zero hx n]
    have : (1 + (n : S) * x) * (1 + x) = 1 + ((n : S) + 1) * x + (n : S) * (x * x) := by ring
    rw [this, hx, mul_zero, add_zero, Nat.cast_succ]

private lemma unit_zpow_val_of_one_add_sq_zero {S : Type*} [CommRing S] {u : Sˣ} {x : S}
    (hu : (u : S) = 1 + x) (hx : x * x = 0) (a : ℤ) :
    ((u ^ a : Sˣ) : S) = 1 + a • x := by
  have hinv : ((u⁻¹ : Sˣ) : S) = 1 - x := by
    have hmul : (u : S) * (1 - x) = 1 := by
      have : (1 + x) * (1 - x) = 1 - x * x := by ring
      rw [hu, this, hx, sub_zero]
    simpa [← mul_assoc] using (congrArg (((u⁻¹ : Sˣ) : S) * ·) hmul).symm
  cases a with
  | ofNat n =>
    simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu, one_add_pow_of_mul_self_eq_zero hx,
      Int.ofNat_eq_natCast, natCast_zsmul, nsmul_eq_mul]
  | negSucc n =>
    have hval : ((u⁻¹ : Sˣ) : S) = 1 + (-x) := by rw [hinv, sub_eq_add_neg]
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hval,
      one_add_pow_of_mul_self_eq_zero (by simp [hx]), negSucc_zsmul, ← natCast_zsmul,
      zsmul_eq_mul, Int.cast_natCast, mul_neg]

private lemma zpow_finset_sum {G ι : Type*} [CommGroup G] (s : Finset ι) (x : G) (f : ι → ℤ) :
    x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

private lemma finset_prod_one_add_of_pairwise_mul_zero {S ι : Type*} [CommRing S]
    (s : Finset ι) (x : ι → S) (hxy : ∀ i j, x i * x j = 0) :
    ∏ i ∈ s, (1 + x i) = 1 + ∑ i ∈ s, x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
    have hmul : x a * ∑ i ∈ s, x i = 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ ↦ hxy a i
    calc
      (1 + x a) * (1 + ∑ i ∈ s, x i) = 1 + (x a + ∑ i ∈ s, x i) + x a * ∑ i ∈ s, x i := by ring
      _ = 1 + (x a + ∑ i ∈ s, x i) := by rw [hmul, add_zero]

/-- If `b : Fin k → ℤ` lies in the exponent lattice of `f` modulo `I ⊔ span {C (p ^ e)}`, then
there exists `h : ℤ[x_1, ..., x_n]` with `∏ j, f j ^ b j = 1 + (p : ℤ) ^ e • mk I h` in
`ℤ[x_1, ..., x_n] ⧸ I`. -/
theorem exists_hensel_witness {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) (p e : ℕ)
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) {b : Fin k → ℤ}
    (hb : b ∈ exponentLattice (Units.map (Ideal.Quotient.factor
      (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ e)})).toMonoidHom ∘ f)) :
    ∃ h : MvPolynomial (Fin n) ℤ,
      ((∏ j, f j ^ b j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ e) • Ideal.Quotient.mk I h := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
    ((∏ j, f j ^ b j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I)
  have hg1 := (mem_exponentLattice_factor_iff
    (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ e)}) f b hg).mp hb
  rcases Submodule.mem_sup.mp hg1 with ⟨u, huI, v, hv, huv⟩
  rcases Ideal.mem_span_singleton.mp hv with ⟨h, rfl⟩
  refine ⟨h, ?_⟩
  have hg_eq : g = 1 + u + C ((p : ℤ) ^ e) * h := by
    rw [eq_add_of_sub_eq huv.symm]; ring
  rw [← hg, hg_eq, map_add, map_add, map_one, Ideal.Quotient.eq_zero_iff_mem.mpr huI, add_zero,
    map_mul, zsmul_eq_mul]
  simp

/-- **General Hensel lifting for exponent lattices.** For `1 ≤ e`, if `b : Fin m → Fin k → ℤ` and
`h : Fin m → ℤ[x_1, ..., x_n]` satisfy `∏ j, f j ^ b i j = 1 + (p : ℤ) ^ e • mk I (h i)` in
`ℤ[x_1, ..., x_n] ⧸ I`, then `∑ i, a i • b i` lies in the exponent lattice of `f` modulo
`I ⊔ span {C (p ^ (e + 1))}` if and only if
`∑ i, a i • mk ((I : C (p ^ e)) ⊔ span {C p}) (h i) = 0`. -/
theorem hensel_lifting_exponentLattice_general {n k m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (p : ℕ) {e : ℕ} (he : 1 ≤ e)
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (b : Fin m → Fin k → ℤ) (h : Fin m → MvPolynomial (Fin n) ℤ)
    (hh : ∀ i : Fin m,
      ((∏ j, f j ^ b i j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ e) • Ideal.Quotient.mk I (h i))
    (a : Fin m → ℤ) :
    (∑ i, a i • b i) ∈ exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (e + 1))})).toMonoidHom ∘ f) ↔
      ∑ i, a i • Ideal.Quotient.mk
        (I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
          Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)}) (h i) = 0 := by
  set Ipe1 := I ⊔ Ideal.span {C ((p : ℤ) ^ (e + 1))}
  set Q := MvPolynomial (Fin n) ℤ ⧸ Ipe1
  set J := I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
    Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)}
  set π := Ideal.Quotient.factor (le_sup_left : I ≤ Ipe1)
  set fbar : Fin k → Qˣ := Units.map π.toMonoidHom ∘ f
  set pe : Q := ((p : ℤ) ^ e : Q)
  have hpe2 : pe * pe = 0 := by
    have hmem : C ((p : ℤ) ^ (e + e)) ∈ Ipe1 := by
      have heq : (C ((p : ℤ) ^ (e + e)) : MvPolynomial (Fin n) ℤ) =
          C ((p : ℤ) ^ (e + 1)) * C ((p : ℤ) ^ (e + e - (e + 1))) := by
        rw [← map_mul, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact heq ▸ Ideal.mul_mem_right _ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    simpa [pe, pow_add, map_mul] using Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hprod_eq : (∏ j, fbar j ^ (∑ i, a i • b i) j : Qˣ) = ∏ i, (∏ j, fbar j ^ b i j) ^ a i := by
    have hinner (j : Fin k) : fbar j ^ (∑ i, a i • b i) j = ∏ i, (fbar j ^ b i j) ^ a i := by
      rw [Finset.sum_apply, zpow_finset_sum]
      exact Finset.prod_congr rfl fun i _ ↦ by
        simp [Pi.smul_apply, mul_comm (a i), zpow_mul]
    simp_rw [hinner]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_zpow _ _ _
  have hval_i (i : Fin m) : (((∏ j, fbar j ^ b i j) ^ a i : Qˣ) : Q) =
      1 + a i • (pe * Ideal.Quotient.mk Ipe1 (h i)) := by
    have hu : ((∏ j, fbar j ^ b i j : Qˣ) : Q) = 1 + pe * Ideal.Quotient.mk Ipe1 (h i) := by
      change ((∏ j, Units.map π.toMonoidHom (f j) ^ b i j : Qˣ) : Q) = _
      rw [units_map_prod_zpow π f (b i), Units.coe_map]
      change π ((∏ j, f j ^ b i j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        _
      rw [hh i, map_add, map_one, map_zsmul, Ideal.Quotient.factor_mk, zsmul_eq_mul]
      simp [pe, Ipe1]
    have hsq : (pe * Ideal.Quotient.mk Ipe1 (h i)) * (pe * Ideal.Quotient.mk Ipe1 (h i)) = 0 := by
      calc _ = (pe * pe) * (Ideal.Quotient.mk Ipe1 (h i) * Ideal.Quotient.mk Ipe1 (h i)) := by ring
        _ = 0 := by rw [hpe2, zero_mul]
    exact unit_zpow_val_of_one_add_sq_zero hu hsq (a i)
  have hprod_val : ((∏ j, fbar j ^ (∑ i, a i • b i) j : Qˣ) : Q) =
      1 + Ideal.Quotient.mk Ipe1 (C ((p : ℤ) ^ e) * ∑ i, a i • h i) := by
    rw [hprod_eq]
    change (Units.coeHom Q) (∏ i, (∏ j, fbar j ^ b i j) ^ a i) = _
    rw [map_prod]
    simp_rw [Units.coeHom_apply, hval_i]
    rw [finset_prod_one_add_of_pairwise_mul_zero]
    · congr 1
      rw [map_mul, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
      simp [pe, mul_left_comm]
    · intro i j
      rw [zsmul_eq_mul, zsmul_eq_mul]
      calc
        _ = (pe * pe) * ((a i : Q) * Ideal.Quotient.mk Ipe1 (h i) *
              ((a j : Q) * Ideal.Quotient.mk Ipe1 (h j))) := by ring
        _ = 0 := by rw [hpe2, zero_mul]
  set H : MvPolynomial (Fin n) ℤ := ∑ i, a i • h i
  have h1 : (∑ i, a i • b i) ∈ exponentLattice fbar ↔ C ((p : ℤ) ^ e) * H ∈ Ipe1 := by
    rw [mem_exponentLattice_iff, ← Units.val_inj, Units.val_one, hprod_val, add_eq_left,
      Ideal.Quotient.eq_zero_iff_mem]
  have h2 : C ((p : ℤ) ^ e) * H ∈ Ipe1 ↔ H ∈ J := by
    constructor
    · intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨u, huI, v, hv, huv⟩
      rcases Ideal.mem_span_singleton.mp hv with ⟨w, rfl⟩
      have hcol : H - C (p : ℤ) * w ∈
          I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
            Set (MvPolynomial (Fin n) ℤ)) := by
        rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul]
        have heq : (H - C (p : ℤ) * w) * C ((p : ℤ) ^ e) = u := by
          have hp :
              (C ((p : ℤ) ^ (e + 1)) : MvPolynomial (Fin n) ℤ) = C ((p : ℤ) ^ e) * C (p : ℤ) := by
            rw [pow_succ, map_mul]
          rw [hp] at huv
          rw [eq_sub_of_add_eq huv]; ring
        exact heq ▸ huI
      have hH : H = (H - C (p : ℤ) * w) + C (p : ℤ) * w := by ring
      exact hH ▸ Submodule.add_mem_sup hcol (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)
    · intro hmem
      rcases Submodule.mem_sup.mp hmem with ⟨u, hucol, v, hv, huv⟩
      rcases Ideal.mem_span_singleton.mp hv with ⟨w, rfl⟩
      rw [← huv, mul_add]
      refine Submodule.add_mem_sup (mul_comm u _ ▸ Ideal.mem_colon_set_iff.mp hucol
        (C ((p : ℤ) ^ e)) (Ideal.mem_span_singleton_self _)) ?_
      exact Ideal.mem_span_singleton.mpr ⟨w, by rw [pow_succ, map_mul, mul_assoc]⟩
  have h3 : H ∈ J ↔ ∑ i, a i • Ideal.Quotient.mk J (h i) = 0 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp [H, map_sum]
  exact h1.trans (h2.trans h3)

/-- If `I.colon (span {C p}) = I` (no `p`-torsion in `ℤ[x_1, ..., x_n] ⧸ I`), then
`I.colon (span {C (p ^ e)}) ≤ I ⊔ span {C p}` for every `e : ℕ`. -/
theorem colon_pow_le_sup_of_colon_eq_self {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) (p e : ℕ)
    (h : I.colon ((Ideal.span {C (p : ℤ)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) = I) :
    I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) ≤ I ⊔ Ideal.span {C (p : ℤ)} := by
  have hpow : I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) = I := by
    rw [map_pow, ← Ideal.span_singleton_pow]
    exact Ideal.colon_pow_eq_self_of_colon_eq_self h e
  rw [hpow]
  exact le_sup_left

/-- **Specialized Hensel lifting for exponent lattices.** Whenever
`I.colon (span {C (p ^ e)}) ≤ I ⊔ span {C p}`:
1. Each Hensel witness residue class `mk (I ⊔ span {C p}) (h i)` is uniquely determined, and
2. `∑ i, a i • b i` lies in the exponent lattice of `f` modulo `I ⊔ span {C (p ^ (e + 1))}` if
   and only if `∑ i, a i • mk (I ⊔ span {C p}) (h i) = 0`. -/
theorem hensel_lifting_exponentLattice {n k m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (p : ℕ) {e : ℕ} (he : 1 ≤ e)
    (hcol : I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) ≤ I ⊔ Ideal.span {C (p : ℤ)})
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (b : Fin m → Fin k → ℤ) (h : Fin m → MvPolynomial (Fin n) ℤ)
    (hh : ∀ i : Fin m,
      ((∏ j, f j ^ b i j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ e) • Ideal.Quotient.mk I (h i)) :
    (∀ (i : Fin m) (h' : MvPolynomial (Fin n) ℤ),
      ((∏ j, f j ^ b i j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ e) • Ideal.Quotient.mk I h' →
      Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) h' =
        Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (h i)) ∧
    (∀ a : Fin m → ℤ,
      (∑ i, a i • b i) ∈ exponentLattice (Units.map (Ideal.Quotient.factor
          (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (e + 1))})).toMonoidHom ∘ f) ↔
        ∑ i, a i • Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (h i) = 0) := by
  have hJ : I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)} = I ⊔ Ideal.span {C (p : ℤ)} :=
    le_antisymm (sup_le hcol le_sup_right) (sup_le_sup_right Ideal.le_colon _)
  refine ⟨fun i h' hh' ↦ ?_, fun a ↦ ?_⟩
  · have hdiff : ((p : ℤ) ^ e) • Ideal.Quotient.mk I (h' - h i) = 0 := by
      rw [map_sub, smul_sub, sub_eq_zero]
      exact (add_right_inj _).mp ((hh i).symm.trans hh').symm
    have hmem : C ((p : ℤ) ^ e) * (h' - h i) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp
      (by simpa [map_mul, zsmul_eq_mul] using hdiff)
    have hsub_col : h' - h i ∈
        I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
          Set (MvPolynomial (Fin n) ℤ)) := by
      rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hmem
    exact Ideal.Quotient.eq.mpr (hcol hsub_col)
  · rw [hensel_lifting_exponentLattice_general I p he f b h hh a]
    have hsum1 : ∑ i, a i • Ideal.Quotient.mk
        (I.colon ((Ideal.span {C ((p : ℤ) ^ e)} : Ideal (MvPolynomial (Fin n) ℤ)) :
          Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)}) (h i) =
        Ideal.Quotient.mk _ (∑ i, a i • h i) := by
      simp [map_sum]
    have hsum2 : ∑ i, a i • Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (h i) =
        Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (∑ i, a i • h i) := by
      simp [map_sum]
    rw [hsum1, hsum2, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, hJ]

end HenselLifting

/-! ### Base change and algorithm correctness -/

section AlgorithmCorrectness

/-- Canonical ring isomorphism
`K ⊗[ℤ] (ℤ[x_1, ..., x_n] ⧸ I) ≃+* K[x_1, ..., x_n] ⧸ I K[x_1, ..., x_n]` for any commutative
ring `K`. -/
noncomputable def baseChangeQuotientEquiv {n : ℕ} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial (Fin n) ℤ)) :
    (K ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) ≃+*
      (MvPolynomial (Fin n) K ⧸ I.map (MvPolynomial.map (Int.castRingHom K))) := by
  let φK : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (Int.castRingHom K)
  let Q := MvPolynomial (Fin n) K ⧸ I.map φK
  let fL : K →ₐ[ℤ] Q := ((Ideal.Quotient.mk (I.map φK)).comp MvPolynomial.C).toIntAlgHom
  let fR : (MvPolynomial (Fin n) ℤ ⧸ I) →ₐ[ℤ] Q :=
    (Ideal.quotientMap (I.map φK) φK Ideal.le_comap_map).toIntAlgHom
  let fwd : (K ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) →+* Q :=
    (Algebra.TensorProduct.lift fL fR fun _ _ ↦ mul_comm _ _).toRingHom
  have hfwd_tmul (r : K) (y : MvPolynomial (Fin n) ℤ ⧸ I) :
      fwd (r ⊗ₜ[ℤ] y) = fL r * fR y :=
    Algebra.TensorProduct.lift_tmul fL fR (fun _ _ ↦ mul_comm _ _) r y
  let bwd0 : MvPolynomial (Fin n) K →+* (K ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) :=
    MvPolynomial.eval₂Hom
      (Algebra.TensorProduct.includeLeftRingHom : K →+* K ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I))
      (fun i : Fin n ↦ (1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk I (X i))
  have hbwd0_map (p : MvPolynomial (Fin n) ℤ) :
      bwd0 (φK p) = (1 : K) ⊗ₜ[ℤ] Ideal.Quotient.mk I p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h1 : bwd0 (φK (C c)) = (c : K) ⊗ₜ[ℤ] (1 : MvPolynomial (Fin n) ℤ ⧸ I) := by
        dsimp only [φK, bwd0]
        rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
        rfl
      rw [h1, ← mul_one (c : K), ← zsmul_eq_mul, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one]
      have h2 : (c : MvPolynomial (Fin n) ℤ ⧸ I) = Ideal.Quotient.mk I (C c) := by
        rw [← map_intCast (Ideal.Quotient.mk I) c]
        rfl
      rw [h2]
    | add _ _ ihp ihq => simp only [map_add, ihp, ihq, TensorProduct.tmul_add]
    | mul_X _ i ihp =>
      simp only [φK, bwd0, map_mul, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', ihp,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hbwd0_ker : I.map φK ≤ RingHom.ker bwd0 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hpI
    rw [Ideal.mem_comap, RingHom.mem_ker, hbwd0_map, Ideal.Quotient.eq_zero_iff_mem.mpr hpI,
      TensorProduct.tmul_zero]
  let bwd : Q →+* (K ⊗[ℤ] (MvPolynomial (Fin n) ℤ ⧸ I)) :=
    Ideal.Quotient.lift (I.map φK) bwd0 fun p hp ↦ hbwd0_ker hp
  exact RingEquiv.ofRingHom fwd bwd (RingHom.ext fun x ↦ by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fwd (bwd0 q) = Ideal.Quotient.mk (I.map φK) q
    induction q using MvPolynomial.induction_on with
    | C r =>
      have hC : bwd0 (C r) = r ⊗ₜ[ℤ] (1 : MvPolynomial (Fin n) ℤ ⧸ I) := by
        simp [bwd0]
      rw [hC, hfwd_tmul, map_one, mul_one]
      rfl
    | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
    | mul_X _ i ih =>
      simp only [bwd0, map_mul, MvPolynomial.eval₂Hom_X', ih]
      congr 1
      rw [hfwd_tmul, map_one, one_mul]
      change Ideal.quotientMap (I.map φK) φK Ideal.le_comap_map (Ideal.Quotient.mk I (X i)) = _
      rw [Ideal.quotientMap_mk]
      simp [φK]) (RingHom.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul r y =>
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
      change bwd (fwd (r ⊗ₜ[ℤ] Ideal.Quotient.mk I p)) = r ⊗ₜ[ℤ] Ideal.Quotient.mk I p
      rw [hfwd_tmul, map_mul]
      change bwd0 (MvPolynomial.C r) * bwd0 (φK p) = r ⊗ₜ[ℤ] Ideal.Quotient.mk I p
      rw [hbwd0_map]
      have hC : bwd0 (C r) = r ⊗ₜ[ℤ] (1 : MvPolynomial (Fin n) ℤ ⧸ I) := by
        simp [bwd0]
      rw [hC, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add _ _ ihx ihy => simp only [map_add, RingHom.id_apply] at ihx ihy ⊢; rw [ihx, ihy])

/-- Under `baseChangeQuotientEquiv`, `includeRight` corresponds to the quotient map
`ℤ[x_1, ..., x_n] ⧸ I →+* K[x_1, ..., x_n] ⧸ I K[x_1, ..., x_n]`. -/
theorem baseChangeQuotientEquiv_includeRight {n : ℕ} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (x : MvPolynomial (Fin n) ℤ ⧸ I) :
    baseChangeQuotientEquiv K I
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := K) x) =
      Ideal.quotientMap (I.map (MvPolynomial.map (Int.castRingHom K)))
        (MvPolynomial.map (Int.castRingHom K)) Ideal.le_comap_map x := by
  let φK : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) K :=
    MvPolynomial.map (Int.castRingHom K)
  let Q := MvPolynomial (Fin n) K ⧸ I.map φK
  let fL : K →ₐ[ℤ] Q := ((Ideal.Quotient.mk (I.map φK)).comp MvPolynomial.C).toIntAlgHom
  let fR : (MvPolynomial (Fin n) ℤ ⧸ I) →ₐ[ℤ] Q :=
    (Ideal.quotientMap (I.map φK) φK Ideal.le_comap_map).toIntAlgHom
  have h := Algebra.TensorProduct.lift_tmul fL fR (fun _ _ ↦ mul_comm _ _) (1 : K) x
  rw [map_one, one_mul] at h
  exact h

private lemma baseChange_exponentLattice_eq {n k : ℕ} (K : Type*) [CommRing K]
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := K)
        (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) =
      exponentLattice (Units.map (Ideal.Quotient.factor (Ideal.le_comap_map
        (f := MvPolynomial.map (Int.castRingHom K)) (I := I))).toMonoidHom ∘ f) := by
  set φK : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) K := MvPolynomial.map (Int.castRingHom K)
  let e := baseChangeQuotientEquiv K I
  let ι := Ideal.quotientMap (I.map φK) φK le_rfl
  have hcomp : e.toRingHom.comp (Algebra.TensorProduct.includeRight (R := ℤ) (A := K)
      (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom =
      ι.comp (Ideal.Quotient.factor (Ideal.le_comap_map (f := φK) (I := I))) := by
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact baseChangeQuotientEquiv_includeRight K I (Ideal.Quotient.mk I p)
  rw [← exponentLattice_map_ringEquiv e,
    ← exponentLattice_map_of_injective ι Ideal.quotientMap_injective]
  congr 1
  ext i
  simpa [RingHom.comp_apply] using RingHom.congr_fun hcomp (f i : MvPolynomial (Fin n) ℤ ⧸ I)

/-- The exponent lattice of `f` after base change to `ℚ ⊗[ℤ] (ℤ[x_1, ..., x_n] ⧸ I)` equals its
exponent lattice modulo `Iℚ[x_1, ..., x_n] ∩ ℤ[x_1, ..., x_n]`. -/
theorem rat_baseChange_exponentLattice {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
        (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) =
      exponentLattice (Units.map (Ideal.Quotient.factor
        (Ideal.le_comap_map (f := ratMap n) (I := I))).toMonoidHom ∘ f) :=
  baseChange_exponentLattice_eq ℚ I f

/-- Correctness of the `I ∩ ℤ = {0}` splitting step using a minimal strong `σ`-Gröbner basis `G`
and stabilization exponent `m` for `N = leadingCoeffLcm σ G`. -/
theorem exponentLattice_split_zero {n k : ℕ} {σ : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℤ)} {G : Finset (MvPolynomial (Fin n) ℤ)}
    (hG : IsMinimalStrongGroebnerBasis σ (G : Set (MvPolynomial (Fin n) ℤ)) I) {m : ℕ}
    (hm : I.elemSaturation (C (leadingCoeffLcm σ G : ℤ)) =
      I.colon ((Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ)))
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice f =
      exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
          (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) ⊓
        exponentLattice (Units.map (Ideal.Quotient.factor (le_sup_left :
          I ≤ I ⊔ Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m})).toMonoidHom ∘ f) := by
  obtain ⟨hsplit, hrat⟩ := strong_groebner_lcm_splitting hG hm
  rw [rat_baseChange_exponentLattice I f]
  have hsplit' : I = Ideal.comap (ratMap n) (I.map (ratMap n)) ⊓
      (I ⊔ Ideal.span {C (leadingCoeffLcm σ G : ℤ) ^ m}) := hrat ▸ hsplit
  simpa using exponentLattice_quotient_eq_inf_of_eq_inf hsplit' f

/-- When `leadingCoeffLcm σ G = 1`, the exponent lattice of `f` in `ℤ[x_1, ..., x_n] ⧸ I` already
equals its exponent lattice in `ℚ ⊗[ℤ] (ℤ[x_1, ..., x_n] ⧸ I)`. -/
theorem exponentLattice_eq_rat_of_lcm_eq_one {n k : ℕ} {σ : MonomialOrder (Fin n)}
    {I : Ideal (MvPolynomial (Fin n) ℤ)} {G : Finset (MvPolynomial (Fin n) ℤ)}
    (hG : IsMinimalStrongGroebnerBasis σ (G : Set (MvPolynomial (Fin n) ℤ)) I)
    (h1 : leadingCoeffLcm σ G = 1) (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice f = exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ)
      (A := ℚ) (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) := by
  have hrat : Ideal.comap (ratMap n) (I.map (ratMap n)) = I := by
    rw [ideal_rat_extension_comap_eq_elemSaturation hG.isStrongGroebnerBasis hG.zero_notMem, h1,
      Nat.cast_one, map_one, Ideal.elemSaturation_def, Ideal.span_singleton_one,
      Ideal.idealSaturation_top]
  rw [rat_baseChange_exponentLattice I f]
  have hinj : Function.Injective
      (Ideal.Quotient.factor (Ideal.le_comap_map (f := ratMap n) (I := I))) := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, hrat] at hxy
    exact Ideal.Quotient.eq.mpr hxy
  exact (exponentLattice_map_of_injective _ hinj f).symm

/-- For a finite `ℤ`-algebra `R = ℤ[x_1, ..., x_n] ⧸ I` with torsion exponent `τ`, the exponent
lattice of `f` in `R` equals the intersection of its exponent lattices in `ℚ ⊗[ℤ] R` and modulo
`I ⊔ span {C τ}`. -/
theorem exponentLattice_split_torsionExponent {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ))
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    let τ : ℕ := torsionExponent (MvPolynomial (Fin n) ℤ ⧸ I)
    exponentLattice f =
      exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ)
          (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) ⊓
        exponentLattice (Units.map (Ideal.Quotient.factor
          (le_sup_left : I ≤ I ⊔ Ideal.span {C (τ : ℤ)})).toMonoidHom ∘ f) := by
  intro τ
  obtain ⟨hcol, hsplit⟩ := torsionExponent_splitting I
  rw [rat_baseChange_exponentLattice I f]
  have hsplit' : I = Ideal.comap (ratMap n) (I.map (ratMap n)) ⊓ (I ⊔ Ideal.span {C (τ : ℤ)}) :=
    hcol ▸ hsplit
  simpa using exponentLattice_quotient_eq_inf_of_eq_inf hsplit' f

private lemma ideal_sup_nat_inf_sup_nat_of_coprime {R : Type*} [CommRing R] (I : Ideal R)
    {a b : ℕ} (hab : Nat.Coprime a b) :
    (I ⊔ Ideal.span {(a : R)}) ⊓ (I ⊔ Ideal.span {(b : R)}) =
      I ⊔ Ideal.span {((a * b : ℕ) : R)} := by
  refine le_antisymm ?_ (le_inf
    (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (by rw [Nat.cast_mul]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, rfl⟩))))
    (sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (by
        rw [Nat.cast_mul]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨_, mul_comm _ _⟩)))))
  have hcop : IsCoprime (a : R) (b : R) := by
    simpa using (Nat.isCoprime_iff_coprime.mpr hab).map (Int.castRingHom R)
  rcases hcop with ⟨u, v, huv⟩
  intro x hx
  obtain ⟨hxa, hxb⟩ := Ideal.mem_inf.mp hx
  rcases Submodule.mem_sup.mp hxa with ⟨i₁, hi₁, v₁, hv₁, hx₁⟩
  rcases Submodule.mem_sup.mp hxb with ⟨i₂, hi₂, v₂, hv₂, hx₂⟩
  rcases Ideal.mem_span_singleton.mp hv₁ with ⟨r₁, rfl⟩
  rcases Ideal.mem_span_singleton.mp hv₂ with ⟨r₂, rfl⟩
  have hx_eq : x = (u * (a : R) * i₂ + v * (b : R) * i₁) +
      ((a * b : ℕ) : R) * (u * r₂ + v * r₁) := by
    calc
      x = (u * (a : R) + v * (b : R)) * x := by rw [huv, one_mul]
      _ = u * (a : R) * x + v * (b : R) * x := by rw [add_mul]
      _ = u * (a : R) * (i₂ + (b : R) * r₂) + v * (b : R) * (i₁ + (a : R) * r₁) := by
        rw [hx₂, hx₁]
      _ = (u * (a : R) * i₂ + v * (b : R) * i₁) + ((a * b : ℕ) : R) * (u * r₂ + v * r₁) := by
        rw [Nat.cast_mul]
        ring
  exact hx_eq ▸ Submodule.add_mem_sup (I.add_mem (I.mul_mem_left _ hi₂) (I.mul_mem_left _ hi₁))
    (Ideal.mem_span_singleton.mpr ⟨u * r₂ + v * r₁, rfl⟩)

/-- Chinese remainder splitting of an ideal containing a nonzero integer `q`:
`I = ⨅ p ∈ q.primeFactors, (I ⊔ span {C (p ^ q.factorization p)})`. -/
theorem ideal_eq_iInf_prime_powers {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) {q : ℕ}
    (hq : q ≠ 0) (hqI : C (q : ℤ) ∈ I) :
    I = ⨅ p ∈ q.primeFactors, (I ⊔ Ideal.span {C ((p : ℤ) ^ (q.factorization p))}) := by
  have hfinset : ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
      (⨅ p ∈ s, (I ⊔ Ideal.span {((p ^ (q.factorization p) : ℕ) : MvPolynomial (Fin n) ℤ)})) =
        I ⊔ Ideal.span {((∏ p ∈ s, p ^ (q.factorization p) : ℕ) : MvPolynomial (Fin n) ℤ)} := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => simp [Ideal.span_singleton_one]
    | insert p s hps ih =>
      have hp := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ r ∈ s, Nat.Prime r := fun r hr ↦ hs r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime (p ^ (q.factorization p)) (∏ r ∈ s, r ^ (q.factorization r)) :=
        Nat.Coprime.prod_right fun r hr ↦
          ((Nat.coprime_primes hp (hs' r hr)).mpr fun hpr ↦ hps (hpr ▸ hr)).pow _ _
      rw [Finset.iInf_insert, ih hs', ideal_sup_nat_inf_sup_nat_of_coprime I hcop,
        Finset.prod_insert hps]
  have hmain := hfinset q.primeFactors (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
  rw [← Nat.prod_primeFactors_pow_factorization hq] at hmain
  have hcast (p : ℕ) : ((p ^ (q.factorization p) : ℕ) : MvPolynomial (Fin n) ℤ) =
      C ((p : ℤ) ^ (q.factorization p)) := by simp
  simp_rw [hcast] at hmain
  have hqC : ((q : ℕ) : MvPolynomial (Fin n) ℤ) = C (q : ℤ) := by simp
  rw [hqC, sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hqI)] at hmain
  exact hmain.symm

/-- Prime-power splitting of the exponent lattice modulo an ideal `I` containing `C (q : ℤ)`
(`q ≠ 0`). -/
theorem exponentLattice_split_prime_powers {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) {q : ℕ}
    (hq : q ≠ 0) (hqI : C (q : ℤ) ∈ I) (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice f =
      ⨅ p ∈ q.primeFactors, exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left :
          I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (q.factorization p))})).toMonoidHom ∘ f) := by
  refine le_antisymm
    (le_iInf fun _ ↦ le_iInf fun _ ↦ exponentLattice_quotient_le_of_le le_sup_left f) fun a ha ↦ ?_
  rw [Submodule.mem_iInf] at ha
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((∏ j, f j ^ a j : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I)
  have hmem : r - 1 ∈ I := by
    rw [ideal_eq_iInf_prime_powers I hq hqI, Ideal.mem_iInf]
    intro p
    rw [Ideal.mem_iInf]
    intro hp
    exact (mem_exponentLattice_factor_iff le_sup_left f a hr).mp
      ((Submodule.mem_iInf _).mp (ha p) hp)
  rw [mem_exponentLattice_iff, ← Units.val_inj, Units.val_one, ← hr, ← sub_eq_zero,
    ← map_one (Ideal.Quotient.mk _), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem

private lemma ker_map_zmod {n : ℕ} (p : ℕ) :
    RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p)) :
      MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p)) = Ideal.span {C (p : ℤ)} := by
  refine le_antisymm (fun g hg ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).mpr (by rw [RingHom.mem_ker, MvPolynomial.map_C]; simp))
  rw [RingHom.mem_ker] at hg
  have hdvd (d : Fin n →₀ ℕ) : (p : ℤ) ∣ g.coeff d :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (g.coeff d) p).mp
      (by simpa [MvPolynomial.coeff_map] using congrArg (fun q ↦ q.coeff d) hg)
  refine Ideal.mem_span_singleton.mpr ⟨∑ d ∈ g.support, monomial d (g.coeff d / (p : ℤ)), ?_⟩
  ext d
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hds : d ∈ g.support
  · rw [Finset.sum_eq_single d (fun _ _ hbd ↦ by simp [hbd]) (fun h ↦ absurd hds h)]
    simp [Int.mul_ediv_cancel' (hdvd d)]
  · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ d from fun h ↦ hds (h ▸ hb)], mul_zero]
    exact MvPolynomial.notMem_support_iff.mp hds

/-- The exponent lattice of `f` after base change to `ZMod p ⊗[ℤ] (ℤ[x_1, ..., x_n] ⧸ I)` equals
its exponent lattice modulo `I ⊔ span {C p}`. -/
theorem zmod_baseChange_exponentLattice {n k : ℕ} (I : Ideal (MvPolynomial (Fin n) ℤ)) (p : ℕ)
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) :
    exponentLattice (Units.map (Algebra.TensorProduct.includeRight (R := ℤ) (A := ZMod p)
        (B := MvPolynomial (Fin n) ℤ ⧸ I)).toRingHom.toMonoidHom ∘ f) =
      exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C (p : ℤ)})).toMonoidHom ∘ f) := by
  set φp : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p))
  have hcomap : Ideal.comap φp (I.map φp) = I ⊔ Ideal.span {C (p : ℤ)} := by
    rw [Ideal.comap_map_of_surjective' φp
      (MvPolynomial.map_surjective _ ZMod.intCast_surjective) I, ker_map_zmod p]
  rw [baseChange_exponentLattice_eq (ZMod p) I f]
  ext a
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    ((∏ i, f i ^ a i : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I)
  rw [mem_exponentLattice_factor_iff _ f a hr, mem_exponentLattice_factor_iff _ f a hr, hcomap]

/-- **Correctness of the prime-power Hensel loop step.** For `1 ≤ j`, if `b : Fin m → Fin k → ℤ`
generates the exponent lattice of `f` modulo `I ⊔ span {C (p ^ j)}` and `h` gives Hensel witnesses,
then the exponent lattice modulo `I ⊔ span {C (p ^ (j + 1))}` is the image under
`Fintype.linearCombination ℤ b` of the solution lattice modulo `(I : C (p ^ j)) ⊔ span {C p}`. -/
theorem exponentLattice_prime_power_step_eq {n k m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (p : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (b : Fin m → Fin k → ℤ) (h : Fin m → MvPolynomial (Fin n) ℤ)
    (hb : Submodule.span ℤ (Set.range b) = exponentLattice (Units.map (Ideal.Quotient.factor
      (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ j)})).toMonoidHom ∘ f))
    (hh : ∀ s : Fin m,
      ((∏ r, f r ^ b s r : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ j) • Ideal.Quotient.mk I (h s)) :
    exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (j + 1))})).toMonoidHom ∘ f) =
      (LinearMap.ker (Fintype.linearCombination ℤ (fun s : Fin m ↦
        Ideal.Quotient.mk
          (I.colon ((Ideal.span {C ((p : ℤ) ^ j)} : Ideal (MvPolynomial (Fin n) ℤ)) :
            Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)})
          (h s)))).map (Fintype.linearCombination ℤ b) := by
  have hle_ideal : I ⊔ Ideal.span {C ((p : ℤ) ^ (j + 1))} ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ j)} :=
    sup_le le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr
      (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨C (p : ℤ), by rw [pow_succ, map_mul]⟩)))
  have hle_lat : exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (j + 1))})).toMonoidHom ∘ f) ≤
      exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ j)})).toMonoidHom ∘ f) := by
    intro a ha
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
      ((∏ i, f i ^ a i : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I)
    exact (mem_exponentLattice_factor_iff _ f a hr).mpr
      (hle_ideal ((mem_exponentLattice_factor_iff _ f a hr).mp ha))
  ext c
  rw [Submodule.mem_map]
  constructor
  · intro hc
    rcases (Fintype.range_linearCombination ℤ b ▸ hb ▸ hle_lat hc) with ⟨a, rfl⟩
    refine ⟨a, ?_, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    exact (hensel_lifting_exponentLattice_general I p hj f b h hh a).mp
      (by simpa [Fintype.linearCombination_apply] using hc)
  · rintro ⟨a, ha, rfl⟩
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at ha
    rw [Fintype.linearCombination_apply]
    exact (hensel_lifting_exponentLattice_general I p hj f b h hh a).mpr ha

/-- Specialization of the prime-power Hensel loop step when
`I.colon (span {C (p ^ j)}) ≤ I ⊔ span {C p}`: the linear equation holds directly modulo
`I ⊔ span {C p}`. -/
theorem exponentLattice_prime_power_step_eq_of_colon_le {n k m : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ)) (p : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (hcol : I.colon ((Ideal.span {C ((p : ℤ) ^ j)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) ≤ I ⊔ Ideal.span {C (p : ℤ)})
    (f : Fin k → (MvPolynomial (Fin n) ℤ ⧸ I)ˣ)
    (b : Fin m → Fin k → ℤ) (h : Fin m → MvPolynomial (Fin n) ℤ)
    (hb : Submodule.span ℤ (Set.range b) = exponentLattice (Units.map (Ideal.Quotient.factor
      (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ j)})).toMonoidHom ∘ f))
    (hh : ∀ s : Fin m,
      ((∏ r, f r ^ b s r : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ) : MvPolynomial (Fin n) ℤ ⧸ I) =
        1 + ((p : ℤ) ^ j) • Ideal.Quotient.mk I (h s)) :
    exponentLattice (Units.map (Ideal.Quotient.factor
        (le_sup_left : I ≤ I ⊔ Ideal.span {C ((p : ℤ) ^ (j + 1))})).toMonoidHom ∘ f) =
      (LinearMap.ker (Fintype.linearCombination ℤ (fun s : Fin m ↦
        Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (h s)))).map
        (Fintype.linearCombination ℤ b) := by
  have hJ : I.colon ((Ideal.span {C ((p : ℤ) ^ j)} : Ideal (MvPolynomial (Fin n) ℤ)) :
      Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)} = I ⊔ Ideal.span {C (p : ℤ)} :=
    le_antisymm (sup_le hcol le_sup_right) (sup_le_sup_right Ideal.le_colon _)
  rw [exponentLattice_prime_power_step_eq I p hj f b h hb hh]
  congr 1
  ext a
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply]
  have h1 : ∑ i, a i • Ideal.Quotient.mk
      (I.colon ((Ideal.span {C ((p : ℤ) ^ j)} : Ideal (MvPolynomial (Fin n) ℤ)) :
        Set (MvPolynomial (Fin n) ℤ)) ⊔ Ideal.span {C (p : ℤ)}) (h i) =
      Ideal.Quotient.mk _ (∑ i, a i • h i) := by
    simp [map_sum]
  have h2 : ∑ i, a i • Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (h i) =
      Ideal.Quotient.mk (I ⊔ Ideal.span {C (p : ℤ)}) (∑ i, a i • h i) := by
    simp [map_sum]
  rw [h1, h2, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, hJ]

end AlgorithmCorrectness

end Papers.arxiv_2405_07002
