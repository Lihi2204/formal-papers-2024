module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias C. Relyea, "The Quadratic and Cubic
   Characters of 2", arXiv:2410.21646, https://arxiv.org/abs/2410.21646, DOI:
   https://doi.org/10.1080/0025570X.2025.2574223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Tactic.Ring

/-!
# Multiplicative Characters, Gauss Sums, and Jacobi Sums

Formalization of the multiplicative-character, Gauss-sum, and Jacobi-sum subsections of Section 3
("Preliminaries: Multiplicative Characters" and "Gauss and Jacobi Sums") of Matias C. Relyea,
*The Quadratic and Cubic Characters of 2*, `arXiv:2410.21646` (published in *Mathematics
Magazine*, DOI `10.1080/0025570X.2025.2574223`), verified under standard Lean axioms.

All results are formulated on canonical `Mathlib` carriers (`MulChar`, `ZMod.stdAddChar`,
`gaussSum`, and `jacobiSum`), together with explicit bridges for the classical convention
(following Ireland and Rosen) in which the trivial character evaluates to `1` at `0` while every
nontrivial character evaluates to `0` at `0`.

## Source correspondence

- Finite-field unit group cyclicity and Fermat's Little Theorem on `(ZMod p)ˣ` (`main.tex`
  lines 669–673): `isCyclic_units_finiteField`, `isCyclic_units_zmod`,
  `zmod_units_pow_sub_one_eq_one`, `zmod_pow_sub_one_eq_one`.
- Multiplicative characters and cyclicity of `MulChar F ℂ` (`main.tex` lines 676–692):
  `mulCharUnitEquiv`, `mulCharUnitEquiv_map_mul`, `mulCharUnitEquiv_one_apply`,
  `nonempty_mulChar_mulEquiv_units`, `isCyclic_mulChar_complex`,
  `natCard_mulChar_zmod`, `exists_mulChar_zmod_orderOf`, `mulChar_apply_one`,
  `mulChar_unit_pow_sub_one`, `norm_mulChar_unit`, `mulChar_unit_inv_and_conj`.
- Extended character evaluation `charEval` and character orthogonality over `𝔽_p` (`main.tex`
  lines 695–707): `charEval`, `sum_charEval_zmod_one`, `sum_charEval_zmod_of_ne_one`,
  `sum_mulChar_zmod_of_ne_one`, `sum_charEval_eq`.
- Gauss sums, shift conjugate scaling, trivial-character vanishing, exponential sums, and the
  Kronecker-delta identity (`main.tex` lines 714–768): `zetaP`, `charGaussSum`,
  `charGaussSum_of_ne_one`, `charGaussSum_one_arg_of_ne_one`, `charGaussSum_eq_sum_range`,
  `charGaussSum_eq_conj_mul`, `charGaussSum_trivial_eq_zero`, `sum_zetaP_pow`,
  `inv_prime_mul_sum_zetaP_sub`, `inv_prime_mul_sum_stdAddChar_sub`.
- Jacobi sums, relation `J(χ, λ) = g(χ) g(λ) / g(χλ)`, norm identity `|g(χ)|² = p`, and
  `|J(χ, λ)| = √p` (`main.tex` lines 771–864): `charJacobiSum`, `charJacobiSum_of_ne_one`,
  `charJacobiSum_eq_sum_filter_add_eq_one`, `charJacobiSum_eq_charGaussSum_mul_div`,
  `jacobiSum_eq_gaussSum_stdAddChar_div`, `sum_charGaussSum_mul_conj_eq_card_sub_one_mul_norm_sq`,
  `sum_charGaussSum_mul_conj_eq_prime_mul_sub_one`, `norm_sq_gaussSum_stdAddChar`,
  `norm_jacobiSum_eq_sqrt`, and intended-domain witnesses at `p = 7`
  (`exists_quadratic_and_cubic_mulChar_mod_seven`).
-/

public section

namespace Papers.arxiv_2410_21646

/-! ### Finite field unit groups and multiplicative characters -/

/-- The multiplicative group `Fˣ` of any finite field `F` is cyclic. -/
theorem isCyclic_units_finiteField (F : Type*) [Field F] [Finite F] : IsCyclic Fˣ :=
  inferInstance

/-- For a prime `p`, the multiplicative group `(ZMod p)ˣ` is cyclic of cardinality `p - 1`. -/
theorem isCyclic_units_zmod (p : ℕ) [Fact p.Prime] :
    IsCyclic (ZMod p)ˣ ∧ Nat.card (ZMod p)ˣ = p - 1 := by
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units p]

/-- Every unit `a` of `ZMod p` satisfies `a ^ (p - 1) = 1` as a consequence of `(ZMod p)ˣ` having
order `p - 1`. -/
theorem zmod_units_pow_sub_one_eq_one {p : ℕ} [Fact p.Prime] (a : (ZMod p)ˣ) :
    a ^ (p - 1) = 1 := by
  rw [← (isCyclic_units_zmod p).2, Nat.card_eq_fintype_card]
  exact pow_card_eq_one

/-- Every nonzero residue class `a` in `ZMod p` satisfies `a ^ (p - 1) = 1`. -/
theorem zmod_pow_sub_one_eq_one {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p - 1) = 1 :=
  ZMod.pow_card_sub_one_eq_one ha

/-- Canonical multiplicative isomorphism identifying complex-valued multiplicative characters on
`F` with group homomorphisms `Fˣ →* ℂˣ`. -/
noncomputable def mulCharUnitEquiv (F : Type*) [Field F] : MulChar F ℂ ≃* (Fˣ →* ℂˣ) :=
  MulChar.mulEquivToUnitHom

/-- Unapplied definitional equation for `mulCharUnitEquiv`. -/
theorem mulCharUnitEquiv_def (F : Type*) [Field F] :
    mulCharUnitEquiv F = MulChar.mulEquivToUnitHom := by
  rfl

/-- Evaluation of `mulCharUnitEquiv` on a character `χ` and unit `a` recovers `χ a` in `ℂ`. -/
@[simp]
theorem mulCharUnitEquiv_apply {F : Type*} [Field F] (χ : MulChar F ℂ) (a : Fˣ) :
    ((mulCharUnitEquiv F χ a : ℂˣ) : ℂ) = χ a := by
  rfl

/-- Multiplicativity `χ(a b) = χ(a) χ(b)` of a complex multiplicative character on `Fˣ` via
`mulCharUnitEquiv`. -/
theorem mulCharUnitEquiv_map_mul {F : Type*} [Field F] (χ : MulChar F ℂ) (a b : Fˣ) :
    ((mulCharUnitEquiv F χ (a * b) : ℂˣ) : ℂ) = χ a * χ b := by
  rw [map_mul, Units.val_mul, mulCharUnitEquiv_apply, mulCharUnitEquiv_apply]

/-- The trivial multiplicative character `1 : MulChar F ℂ` maps every unit of `F` to `1`. -/
theorem mulCharUnitEquiv_one_apply {F : Type*} [Field F] (a : Fˣ) :
    ((mulCharUnitEquiv F 1 a : ℂˣ) : ℂ) = 1 := by
  rw [mulCharUnitEquiv_apply, MulChar.one_apply_coe]

/-- For any finite field `F`, the group `MulChar F ℂ` of complex multiplicative characters is
noncanonically isomorphic to the unit group `Fˣ`. -/
theorem nonempty_mulChar_mulEquiv_units (F : Type*) [Field F] [Finite F] :
    Nonempty (MulChar F ℂ ≃* Fˣ) := by
  have : NeZero ((Monoid.exponent Fˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  exact MulChar.mulEquiv_units F ℂ

/-- The group `MulChar F ℂ` of complex multiplicative characters on a finite field `F` is
cyclic. -/
theorem isCyclic_mulChar_complex (F : Type*) [Field F] [Finite F] :
    IsCyclic (MulChar F ℂ) := by
  obtain ⟨e⟩ := nonempty_mulChar_mulEquiv_units F
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- Cardinality of the complex character group `MulChar F ℂ` equals `Nat.card Fˣ`. -/
theorem natCard_mulChar_complex (F : Type*) [Field F] [Finite F] :
    Nat.card (MulChar F ℂ) = Nat.card Fˣ := by
  obtain ⟨e⟩ := nonempty_mulChar_mulEquiv_units F
  exact Nat.card_congr e.toEquiv

/-- For a prime `p`, the cyclic group `MulChar (ZMod p) ℂ` has cardinality `p - 1`. -/
theorem natCard_mulChar_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (MulChar (ZMod p) ℂ) = p - 1 := by
  rw [natCard_mulChar_complex, (isCyclic_units_zmod p).2]

/-- For a prime `p` and any divisor `n` of `p - 1`, there exists a complex multiplicative
character on `ZMod p` of exact order `n`. -/
theorem exists_mulChar_zmod_orderOf {p n : ℕ} [Fact p.Prime] (hn : n ∣ p - 1) :
    ∃ χ : MulChar (ZMod p) ℂ, orderOf χ = n := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hp1.ne' (zero_dvd_iff.mp hn)
  have hcard : n ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card p]
    exact hn
  exact MulChar.exists_mulChar_orderOf (ZMod p) hcard (Complex.isPrimitiveRoot_exp n hn0)

/-- Every multiplicative character maps the multiplicative identity `1` to `1`. -/
theorem mulChar_apply_one {p : ℕ} (χ : MulChar (ZMod p) ℂ) : χ 1 = 1 :=
  χ.map_one

/-- Every value `χ a` on a unit `a : (ZMod p)ˣ` is a `(p - 1)`-st root of unity in `ℂ`. -/
theorem mulChar_unit_pow_sub_one {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (a : (ZMod p)ˣ) : χ a ^ (p - 1) = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, zmod_units_pow_sub_one_eq_one, Units.val_one,
    χ.map_one]

/-- Every value `χ a` on a unit `a : (ZMod p)ˣ` lies on the complex unit circle. -/
theorem norm_mulChar_unit {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) (a : (ZMod p)ˣ) :
    ‖χ a‖ = 1 := by
  have hp1 : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'
  exact Complex.norm_eq_one_of_pow_eq_one (mulChar_unit_pow_sub_one χ a) hp1

/-- On `(ZMod p)ˣ`, a complex multiplicative character maps inverses to reciprocals, which agree
with complex conjugates since `χ a` has unit norm. -/
theorem mulChar_unit_inv_and_conj {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (a : (ZMod p)ˣ) :
    χ ((a⁻¹ : (ZMod p)ˣ) : ZMod p) = (χ a)⁻¹ ∧ (χ a)⁻¹ = star (χ a) := by
  refine ⟨?_, ?_⟩
  · rw [Units.val_inv_eq_inv_val, ← MulChar.inv_apply', MulChar.inv_apply_eq_inv']
  · rw [← MulChar.inv_apply_eq_inv', MulChar.star_apply']

/-! ### Classical extended character evaluation and character orthogonality -/

/-- Classical evaluation of a complex multiplicative character `χ` on all of `R`, extending the
trivial character `1` by `1` at every element (including `0`) while agreeing with `χ` for every
nontrivial character `χ ≠ 1`. -/
noncomputable def charEval {R : Type*} [CommMonoidWithZero R] (χ : MulChar R ℂ) (t : R) : ℂ :=
  by classical exact if χ = 1 then 1 else χ t

/-- Unapplied definitional equation for `charEval`. -/
theorem charEval_def {R : Type*} [CommMonoidWithZero R] :
    charEval (R := R) = fun χ t ↦ by classical exact if χ = 1 then 1 else χ t := by
  rfl

/-- Pointwise conditional formula for `charEval`. -/
theorem charEval_apply {R : Type*} [CommMonoidWithZero R] (χ : MulChar R ℂ) (t : R) :
    charEval χ t = by classical exact if χ = 1 then 1 else χ t := by
  rfl

/-- Under the classical convention, the trivial character `1` evaluates to `1` on all elements,
including `0`. -/
@[simp]
theorem charEval_one {R : Type*} [CommMonoidWithZero R] (t : R) :
    charEval (1 : MulChar R ℂ) t = 1 := by
  rw [charEval_apply]
  simp

/-- For a nontrivial character `χ ≠ 1`, `charEval χ` agrees everywhere with `χ`. -/
@[simp]
theorem charEval_of_ne_one {R : Type*} [CommMonoidWithZero R] {χ : MulChar R ℂ} (hχ : χ ≠ 1)
    (t : R) : charEval χ t = χ t := by
  rw [charEval_apply]
  simp [hχ]

/-- On units of `R`, `charEval χ` agrees with `χ` for every character `χ` (trivial or
nontrivial). -/
theorem charEval_coe_unit {R : Type*} [CommMonoidWithZero R] (χ : MulChar R ℂ) (u : Rˣ) :
    charEval χ u = χ u := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [charEval_one, MulChar.one_apply_coe]
  · exact charEval_of_ne_one hχ u

/-- Extended character evaluation `charEval χ` is completely multiplicative on all of `R`. -/
theorem charEval_mul {R : Type*} [CommMonoidWithZero R] (χ : MulChar R ℂ) (x y : R) :
    charEval χ (x * y) = charEval χ x * charEval χ y := by
  by_cases hχ : χ = 1
  · subst hχ
    simp
  · simp [hχ, map_mul]

/-- Extended character evaluation maps `1` to `1` for every character `χ`. -/
@[simp]
theorem charEval_one_right {R : Type*} [CommMonoidWithZero R] (χ : MulChar R ℂ) :
    charEval χ 1 = 1 := by
  by_cases hχ : χ = 1
  · subst hχ
    simp
  · simp [hχ]

/-- For a nontrivial character `χ ≠ 1` on a nontrivial monoid with zero, `charEval χ 0 = 0`. -/
theorem charEval_zero_of_ne_one {R : Type*} [CommMonoidWithZero R] [Nontrivial R]
    {χ : MulChar R ℂ} (hχ : χ ≠ 1) : charEval χ 0 = 0 := by
  rw [charEval_of_ne_one hχ, MulChar.map_zero]

/-- On any nonzero element of `ZMod p`, `charEval χ x * star (charEval χ x) = 1`. -/
theorem charEval_mul_star_of_ne_zero {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    {x : ZMod p} (hx : x ≠ 0) : charEval χ x * star (charEval χ x) = 1 := by
  let u : (ZMod p)ˣ := Units.mk0 x hx
  have hu : (u : ZMod p) = x := rfl
  rw [← hu, charEval_coe_unit, ← (mulChar_unit_inv_and_conj χ u).2,
    mul_inv_cancel₀ (u.isUnit.map χ).ne_zero]

/-- Summing the trivial extended character over `ZMod p` yields `p`. -/
theorem sum_charEval_zmod_one {p : ℕ} [Fact p.Prime] :
    (∑ t : ZMod p, charEval (1 : MulChar (ZMod p) ℂ) t) = p := by
  simp [ZMod.card p]

/-- Summing a nontrivial extended character `χ ≠ 1` over `ZMod p` yields `0`, proved by
multiplying the sum by `χ a` for a unit `a` with `χ a ≠ 1` and re-indexing `t ↦ a * t`. -/
theorem sum_charEval_zmod_of_ne_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : (∑ t : ZMod p, charEval χ t) = 0 := by
  obtain ⟨a, ha⟩ := MulChar.ne_one_iff.mp hχ
  set T : ℂ := ∑ t : ZMod p, charEval χ t
  have hmul : χ a * T = T := calc
    χ a * T = ∑ t : ZMod p, charEval χ a * charEval χ t := by
      rw [Finset.mul_sum, charEval_coe_unit]
    _ = ∑ t : ZMod p, charEval χ ((a : ZMod p) * t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [charEval_mul]
    _ = T := Fintype.sum_bijective _ a.mulLeft_bijective _ _ fun _ ↦ rfl
  have hzero : T * (χ a - 1) = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr ha)

/-- Summing a nontrivial `MulChar (ZMod p) ℂ` over `ZMod p` yields `0`. -/
theorem sum_mulChar_zmod_of_ne_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : (∑ t : ZMod p, χ t) = 0 := by
  simpa [hχ] using sum_charEval_zmod_of_ne_one hχ

/-- Complete evaluation of `∑ t : ZMod p, charEval χ t`: `p` if `χ = 1`, and `0` otherwise. -/
theorem sum_charEval_eq {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ) :
    (∑ t : ZMod p, charEval χ t) = by classical exact if χ = 1 then (p : ℂ) else 0 := by
  classical
  split_ifs with hχ
  · subst hχ
    exact sum_charEval_zmod_one
  · exact sum_charEval_zmod_of_ne_one hχ

/-! ### Primitive `p`-th root of unity, Gauss sums, and exponential-sum orthogonality -/

/-- The canonical complex `p`-th root of unity `ζ_p = exp(2πi / p)`. -/
noncomputable def zetaP (p : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / p)

/-- Unapplied definitional equation for `zetaP`. -/
theorem zetaP_def : zetaP = fun p : ℕ ↦ Complex.exp (2 * Real.pi * Complex.I / p) := by
  rfl

/-- Pointwise exponential formula for `zetaP`. -/
theorem zetaP_apply (p : ℕ) : zetaP p = Complex.exp (2 * Real.pi * Complex.I / p) := by
  rfl

/-- For `p ≠ 0`, `zetaP p` is a primitive `p`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zetaP (p : ℕ) [NeZero p] : IsPrimitiveRoot (zetaP p) p := by
  simpa [zetaP_apply, mul_div_assoc] using Complex.isPrimitiveRoot_exp p (NeZero.ne p)

/-- Integer powers of `zetaP p` match the standard additive character `ZMod.stdAddChar` on
`ZMod p`. -/
@[simp]
theorem zetaP_zpow (p : ℕ) [NeZero p] (k : ℤ) :
    zetaP p ^ k = ZMod.stdAddChar (k : ZMod p) := by
  rw [zetaP_apply, ← Complex.exp_int_mul, ZMod.stdAddChar_coe]
  congr 1
  ring

/-- Natural-number powers of `zetaP p` match `ZMod.stdAddChar` on `ZMod p`. -/
@[simp]
theorem zetaP_pow_nat (p : ℕ) [NeZero p] (t : ℕ) :
    zetaP p ^ t = ZMod.stdAddChar (t : ZMod p) := by
  simpa using zetaP_zpow p (t : ℤ)

/-- Raising `zetaP p` to the `p`-th power yields `1`. -/
theorem zetaP_pow_self (p : ℕ) [NeZero p] : zetaP p ^ p = 1 :=
  (isPrimitiveRoot_zetaP p).pow_eq_one

/-- Classical Gauss sum `g_a(χ) = ∑_{t ∈ 𝔽_p} χ(t) ζ_p^{at}` on `ZMod p` associated to a
parameter `a : ZMod p` and multiplicative character `χ` using `charEval`. -/
noncomputable def charGaussSum {p : ℕ} [NeZero p] (a : ZMod p) (χ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ t : ZMod p, charEval χ t * ZMod.stdAddChar (a * t)

/-- Unapplied definitional equation for `charGaussSum`. -/
theorem charGaussSum_def {p : ℕ} [NeZero p] :
    charGaussSum (p := p) =
      fun a χ ↦ ∑ t : ZMod p, charEval χ t * ZMod.stdAddChar (a * t) := by
  rfl

/-- Pointwise sum formula for `charGaussSum`. -/
theorem charGaussSum_apply {p : ℕ} [NeZero p] (a : ZMod p) (χ : MulChar (ZMod p) ℂ) :
    charGaussSum a χ = ∑ t : ZMod p, charEval χ t * ZMod.stdAddChar (a * t) := by
  rfl

/-- For a nontrivial character `χ ≠ 1`, `charGaussSum a χ` coincides with the canonical Mathlib
`gaussSum` for the shifted additive character `ZMod.stdAddChar.mulShift a`. -/
@[simp]
theorem charGaussSum_of_ne_one {p : ℕ} [NeZero p] (a : ZMod p) {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : charGaussSum a χ = gaussSum χ (ZMod.stdAddChar.mulShift a) := by
  rw [charGaussSum_apply, gaussSum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [charEval_of_ne_one hχ, AddChar.mulShift_apply]

/-- For a nontrivial character `χ ≠ 1`, `charGaussSum 1 χ` coincides with the canonical Mathlib
Gauss sum `gaussSum χ ZMod.stdAddChar`. -/
theorem charGaussSum_one_arg_of_ne_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : charGaussSum 1 χ = gaussSum χ ZMod.stdAddChar := by
  rw [charGaussSum_of_ne_one 1 hχ, AddChar.mulShift_one]

/-- Explicit range-sum formula `g_a(χ) = ∑_{t=0}^{p-1} χ(t) ζ_p^{a t}` in terms of `zetaP p`. -/
theorem charGaussSum_eq_sum_range {p : ℕ} [NeZero p] (a : ZMod p) (χ : MulChar (ZMod p) ℂ) :
    charGaussSum a χ =
      ∑ t ∈ Finset.range p, charEval χ (t : ZMod p) * zetaP p ^ (a.val * t) := by
  rw [charGaussSum_apply]
  refine Finset.sum_bij (fun (t : ZMod p) _ ↦ t.val) ?_ ?_ ?_ ?_
  · intro t _
    exact Finset.mem_range.mpr (ZMod.val_lt t)
  · intro t₁ _ t₂ _ h
    exact ZMod.val_injective p h
  · intro b hb
    exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
  · intro t _
    rw [ZMod.natCast_zmod_val, zetaP_pow_nat, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]

/-- At `a = 0`, the Gauss sum `charGaussSum 0 χ` of a nontrivial character `χ ≠ 1` vanishes. -/
theorem charGaussSum_zero_of_ne_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : charGaussSum 0 χ = 0 := by
  rw [charGaussSum_apply]
  simpa [hχ] using sum_mulChar_zmod_of_ne_one hχ

/-- Multiplying `charGaussSum a χ` by `χ a` for `a ≠ 0` and `χ ≠ 1` re-indexes `t ↦ a * t` to
recover `charGaussSum 1 χ`. -/
theorem mul_charGaussSum_eq_one_arg {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    χ a * charGaussSum a χ = charGaussSum 1 χ := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hu : (u : ZMod p) = a := rfl
  calc
    χ a * charGaussSum a χ
      = ∑ t : ZMod p, χ (a * t) * ZMod.stdAddChar (a * t) := by
          rw [charGaussSum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [charEval_of_ne_one hχ, ← mul_assoc, ← map_mul]
    _ = ∑ s : ZMod p, χ s * ZMod.stdAddChar s := by
          rw [← hu]
          exact Fintype.sum_bijective _ u.mulLeft_bijective _ _ fun _ ↦ rfl
    _ = charGaussSum 1 χ := by
          rw [charGaussSum_apply]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [charEval_of_ne_one hχ, one_mul]

/-- For `a ≠ 0` and a nontrivial character `χ ≠ 1`, `g_a(χ) = conj(χ(a)) g_1(χ)`. -/
theorem charGaussSum_eq_conj_mul {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0)
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    charGaussSum a χ = star (χ a) * charGaussSum 1 χ := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hu : (u : ZMod p) = a := rfl
  have hne : χ a ≠ 0 := by
    rw [← hu]
    exact (u.isUnit.map χ).ne_zero
  rw [← mul_charGaussSum_eq_one_arg ha hχ, ← hu, ← (mulChar_unit_inv_and_conj χ u).2, hu,
    inv_mul_cancel_left₀ hne]

/-- Canonical `gaussSum` counterpart of `charGaussSum_eq_conj_mul`: shifting `ZMod.stdAddChar` by
`a ≠ 0` scales the Gauss sum by `star (χ a)`. -/
theorem gaussSum_mulShift_stdAddChar_eq_conj_mul {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) (χ : MulChar (ZMod p) ℂ) :
    gaussSum χ (ZMod.stdAddChar.mulShift a) = star (χ a) * gaussSum χ ZMod.stdAddChar := by
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have hu : (u : ZMod p) = a := rfl
  rw [← hu, gaussSum_mulShift_eq, MulChar.star_apply']

/-- Complete evaluation of the exponential sum `∑_{t=0}^{p-1} ζ_p^{a t}`: equals `p` if
`a ≡ 0 (mod p)` and `0` otherwise, proved via the finite geometric series formula. -/
theorem sum_zetaP_pow {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (∑ t ∈ Finset.range p, zetaP p ^ (a * (t : ℤ))) =
      if a ≡ 0 [ZMOD p] then (p : ℂ) else 0 := by
  have hterm : ∀ t : ℕ, zetaP p ^ (a * (t : ℤ)) = (zetaP p ^ a) ^ t := fun t ↦ by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hterm]
  split_ifs with ha
  · have ha0 : (a : ZMod p) = 0 := by
      simpa using (ZMod.intCast_eq_intCast_iff a 0 p).mpr ha
    have hr : zetaP p ^ a = 1 := by
      rw [zetaP_zpow, ha0, AddChar.map_zero_eq_one]
    simp [hr]
  · have ha0 : (a : ZMod p) ≠ 0 := by
      intro h
      apply ha
      exact (ZMod.intCast_eq_intCast_iff a 0 p).mp (by simpa using h)
    have hr_ne : zetaP p ^ a ≠ 1 := by
      rw [zetaP_zpow]
      intro h
      apply ha0
      exact ZMod.injective_stdAddChar (by rw [h, AddChar.map_zero_eq_one])
    have hrp : (zetaP p ^ a) ^ p = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm a (p : ℤ), zpow_mul, zpow_natCast,
        zetaP_pow_self, one_zpow]
    rw [geom_sum_eq hr_ne, hrp, sub_self, zero_div]

/-- For `a ≠ 0` in `ZMod p`, the classical Gauss sum `g_a(ε)` of the trivial character
vanishes. -/
theorem charGaussSum_trivial_eq_zero {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    charGaussSum a 1 = 0 := by
  rw [charGaussSum_eq_sum_range]
  have hcongr : ¬((a.val : ℤ) ≡ 0 [ZMOD p]) := by
    intro h
    apply ha
    have hz : ((a.val : ℤ) : ZMod p) = 0 := by
      simpa using (ZMod.intCast_eq_intCast_iff (a.val : ℤ) 0 p).mpr h
    simpa [ZMod.natCast_zmod_val] using hz
  have hsum := sum_zetaP_pow (p := p) (a.val : ℤ)
  simp only [hcongr, ↓reduceIte] at hsum
  refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) hsum
  rw [charEval_one, one_mul, ← zpow_natCast (zetaP p), Nat.cast_mul]

/-- Normalized exponential-sum orthogonality over `{0, ..., p - 1}` yielding the Kronecker delta
modulo `p`. -/
theorem inv_prime_mul_sum_zetaP_sub {p : ℕ} [Fact p.Prime] (x y : ℤ) :
    (p : ℂ)⁻¹ * (∑ t ∈ Finset.range p, zetaP p ^ ((t : ℤ) * (x - y))) =
      if x ≡ y [ZMOD p] then 1 else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hcomm : (∑ t ∈ Finset.range p, zetaP p ^ ((t : ℤ) * (x - y))) =
      ∑ t ∈ Finset.range p, zetaP p ^ ((x - y) * (t : ℤ)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm]
  have hiff : (x - y ≡ 0 [ZMOD p]) ↔ x ≡ y [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.intCast_eq_intCast_iff, Int.cast_sub,
      Int.cast_zero, sub_eq_zero]
  rw [hcomm, sum_zetaP_pow]
  by_cases hxy : x ≡ y [ZMOD p]
  · have h0 : x - y ≡ 0 [ZMOD p] := hiff.mpr hxy
    simp [hxy, h0, inv_mul_cancel₀ hp0]
  · have h0 : ¬(x - y ≡ 0 [ZMOD p]) := fun h ↦ hxy (hiff.mp h)
    simp [hxy, h0]

/-- Normalized `ZMod.stdAddChar` orthogonality over `ZMod p` yielding the Kronecker delta on
`ZMod p`. -/
theorem inv_prime_mul_sum_stdAddChar_sub {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    (p : ℂ)⁻¹ * (∑ t : ZMod p, ZMod.stdAddChar (t * (x - y))) =
      if x = y then 1 else 0 := by
  have hsum : (∑ t : ZMod p, ZMod.stdAddChar (t * (x - y))) =
      ∑ t ∈ Finset.range p, zetaP p ^ ((t : ℤ) * ((x.val : ℤ) - (y.val : ℤ))) := by
    refine Finset.sum_bij (fun (t : ZMod p) _ ↦ t.val) ?_ ?_ ?_ ?_
    · intro t _
      exact Finset.mem_range.mpr (ZMod.val_lt t)
    · intro t₁ _ t₂ _ h
      exact ZMod.val_injective p h
    · intro b hb
      exact ⟨(b : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)⟩
    · intro t _
      rw [zetaP_zpow]
      congr 1
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hiff : ((x.val : ℤ) ≡ (y.val : ℤ) [ZMOD p]) ↔ x = y := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp
  rw [hsum, inv_prime_mul_sum_zetaP_sub]
  by_cases hxy : x = y
  · subst hxy
    simp only [Int.ModEq.refl, ↓reduceIte]
  · have h0 : ¬((x.val : ℤ) ≡ (y.val : ℤ) [ZMOD p]) := fun h ↦ hxy (hiff.mp h)
    simp only [hxy, h0, ↓reduceIte]

/-! ### Jacobi sums, Gauss–Jacobi identity, and norm evaluations -/

/-- Classical Jacobi sum `J(χ, φ) = ∑_{t ∈ 𝔽_p} χ(t) φ(1 - t)` on `ZMod p` using `charEval`. -/
noncomputable def charJacobiSum {p : ℕ} [NeZero p] (χ φ : MulChar (ZMod p) ℂ) : ℂ :=
  ∑ t : ZMod p, charEval χ t * charEval φ (1 - t)

/-- Unapplied definitional equation for `charJacobiSum`. -/
theorem charJacobiSum_def {p : ℕ} [NeZero p] :
    charJacobiSum (p := p) =
      fun χ φ ↦ ∑ t : ZMod p, charEval χ t * charEval φ (1 - t) := by
  rfl

/-- Pointwise single-sum formula for `charJacobiSum`. -/
theorem charJacobiSum_apply {p : ℕ} [NeZero p] (χ φ : MulChar (ZMod p) ℂ) :
    charJacobiSum χ φ = ∑ t : ZMod p, charEval χ t * charEval φ (1 - t) := by
  rfl

/-- Equivalence of the single-parameter definition of `charJacobiSum` with the pair sum
`∑_{a + b = 1} χ(a) φ(b)` over `ZMod p × ZMod p`. -/
theorem charJacobiSum_eq_sum_filter_add_eq_one {p : ℕ} [NeZero p]
    (χ φ : MulChar (ZMod p) ℂ) :
    charJacobiSum χ φ =
      ∑ ab ∈ Finset.univ.filter (fun ab : ZMod p × ZMod p ↦ ab.1 + ab.2 = 1),
        charEval χ ab.1 * charEval φ ab.2 := by
  rw [charJacobiSum_apply]
  refine Finset.sum_bij (fun (t : ZMod p) _ ↦ (t, 1 - t)) ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro t₁ _ t₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact ⟨a, Finset.mem_univ _, Prod.ext rfl (eq_sub_of_add_eq' hab).symm⟩
  · intro t _
    rfl

/-- For nontrivial characters `χ ≠ 1` and `φ ≠ 1`, `charJacobiSum χ φ` coincides with the
canonical Mathlib `jacobiSum χ φ`. -/
@[simp]
theorem charJacobiSum_of_ne_one {p : ℕ} [NeZero p] {χ φ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) (hφ : φ ≠ 1) : charJacobiSum χ φ = jacobiSum χ φ := by
  rw [charJacobiSum_apply, jacobiSum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [charEval_of_ne_one hχ, charEval_of_ne_one hφ]

/-- Convolution expansion of `charGaussSum 1 χ * charGaussSum 1 φ` grouping pairs `(x, y)` by
their sum `t = x + y` in `ZMod p`. -/
theorem charGaussSum_one_mul_eq_sum_conv {p : ℕ} [Fact p.Prime]
    (χ φ : MulChar (ZMod p) ℂ) :
    charGaussSum 1 χ * charGaussSum 1 φ =
      ∑ t : ZMod p, (∑ x : ZMod p, charEval χ x * charEval φ (t - x)) * ZMod.stdAddChar t := by
  rw [charGaussSum_apply, charGaussSum_apply, Finset.sum_mul_sum]
  have hinner : ∀ x : ZMod p,
      (∑ y : ZMod p, charEval χ x * ZMod.stdAddChar (1 * x) *
          (charEval φ y * ZMod.stdAddChar (1 * y))) =
        ∑ t : ZMod p, charEval χ x * charEval φ (t - x) * ZMod.stdAddChar t := by
    intro x
    refine Finset.sum_bij (fun y _ ↦ x + y) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h
      exact add_left_cancel h
    · intro t _
      exact ⟨t - x, Finset.mem_univ _, add_sub_cancel x t⟩
    · intro y _
      rw [one_mul, one_mul, add_sub_cancel_left, ZMod.stdAddChar.map_add_eq_mul]
      ring
  rw [Finset.sum_congr rfl fun x _ ↦ hinner x, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_mul]

/-- Multiplicative-product relation `g_1(χ) g_1(φ) = J(χ, φ) g_1(χφ)` when `χ ≠ 1`, `φ ≠ 1`,
and `χ * φ ≠ 1`, proved by separating the `t = 0` slice from the `t ≠ 0` slices and rescaling
`x = t * x'`. -/
theorem charGaussSum_one_mul_eq_charJacobiSum_mul {p : ℕ} [Fact p.Prime]
    {χ φ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    charGaussSum 1 χ * charGaussSum 1 φ =
      charJacobiSum χ φ * charGaussSum 1 (χ * φ) := by
  rw [charGaussSum_one_mul_eq_sum_conv]
  have hslice : ∀ t : ZMod p,
      (∑ x : ZMod p, charEval χ x * charEval φ (t - x)) =
        charEval (χ * φ) t * charJacobiSum χ φ := by
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [charEval_zero_of_ne_one hχφ, zero_mul]
      calc
        (∑ x : ZMod p, charEval χ x * charEval φ (0 - x))
          = ∑ x : ZMod p, φ (-1) * (χ * φ) x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [charEval_of_ne_one hχ, charEval_of_ne_one hφ, zero_sub,
                neg_eq_neg_one_mul x, map_mul, MulChar.mul_apply]
              ring
        _ = φ (-1) * ∑ x : ZMod p, (χ * φ) x := by rw [← Finset.mul_sum]
        _ = 0 := by rw [sum_mulChar_zmod_of_ne_one hχφ, mul_zero]
    · let u : (ZMod p)ˣ := Units.mk0 t ht
      have hu : (u : ZMod p) = t := rfl
      calc
        (∑ x : ZMod p, charEval χ x * charEval φ (t - x))
          = ∑ x' : ZMod p, charEval χ (t * x') * charEval φ (t - t * x') := by
              rw [← hu]
              exact (Fintype.sum_bijective _ u.mulLeft_bijective _ _ fun _ ↦ rfl).symm
        _ = ∑ x' : ZMod p, charEval (χ * φ) t * (charEval χ x' * charEval φ (1 - x')) := by
              refine Finset.sum_congr rfl fun x' _ ↦ ?_
              rw [← mul_one_sub, charEval_of_ne_one hχ, charEval_of_ne_one hφ,
                charEval_of_ne_one hχφ, charEval_of_ne_one hχ, charEval_of_ne_one hφ,
                map_mul, map_mul, MulChar.mul_apply]
              ring
        _ = charEval (χ * φ) t * charJacobiSum χ φ := by
              rw [← Finset.mul_sum, charJacobiSum_apply]
  calc
    (∑ t : ZMod p, (∑ x : ZMod p, charEval χ x * charEval φ (t - x)) * ZMod.stdAddChar t)
      = ∑ t : ZMod p, charJacobiSum χ φ * (charEval (χ * φ) t * ZMod.stdAddChar (1 * t)) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [hslice t, one_mul]
          ring
    _ = charJacobiSum χ φ * charGaussSum 1 (χ * φ) := by
          rw [← Finset.mul_sum, charGaussSum_apply]

/-- First evaluation of `∑_{a ∈ 𝔽_p} g_a(χ) conj(g_a(χ))` for a nontrivial character `χ ≠ 1`:
each of the `p - 1` nonzero shifts contributes `‖g_1(χ)‖²`. -/
theorem sum_charGaussSum_mul_conj_eq_card_sub_one_mul_norm_sq {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    (∑ a : ZMod p, charGaussSum a χ * star (charGaussSum a χ)) =
      ((p : ℂ) - 1) * (‖charGaussSum 1 χ‖ : ℂ) ^ 2 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    charGaussSum_zero_of_ne_one hχ, zero_mul, zero_add]
  have hterm : ∀ a ∈ Finset.univ.erase (0 : ZMod p),
      charGaussSum a χ * star (charGaussSum a χ) = (‖charGaussSum 1 χ‖ : ℂ) ^ 2 := by
    intro a ha
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let u : (ZMod p)ˣ := Units.mk0 a ha0
    have hu : (u : ZMod p) = a := rfl
    have hunit : χ a * star (χ a) = 1 := by
      rw [← hu, ← (mulChar_unit_inv_and_conj χ u).2, mul_inv_cancel₀ (u.isUnit.map χ).ne_zero]
    calc
      charGaussSum a χ * star (charGaussSum a χ)
        = (star (χ a) * charGaussSum 1 χ) * (χ a * star (charGaussSum 1 χ)) := by
            rw [charGaussSum_eq_conj_mul ha0 hχ, star_mul', star_star, mul_comm (star _)]
      _ = (χ a * star (χ a)) * (charGaussSum 1 χ * star (charGaussSum 1 χ)) := by ring
      _ = (‖charGaussSum 1 χ‖ : ℂ) ^ 2 := by
            rw [hunit, one_mul, ← starRingEnd_apply, RCLike.mul_conj]
            norm_cast
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card p,
    nsmul_eq_mul, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]

/-- Double-sum expansion of `g_a(χ) conj(g_a(χ))` over `(x, y) ∈ 𝔽_p × 𝔽_p`. -/
theorem charGaussSum_mul_conj_eq_double_sum {p : ℕ} [Fact p.Prime] (a : ZMod p)
    (χ : MulChar (ZMod p) ℂ) :
    charGaussSum a χ * star (charGaussSum a χ) =
      ∑ x : ZMod p, ∑ y : ZMod p,
        charEval χ x * star (charEval χ y) * ZMod.stdAddChar (a * (x - y)) := by
  have hchar_pos : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n p]
    exact (Fact.out : p.Prime).pos
  rw [charGaussSum_apply, ← starRingEnd_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hpsi : star (ZMod.stdAddChar (a * y)) = ZMod.stdAddChar (-(a * y)) := by
    rw [← starRingEnd_apply, AddChar.starComp_apply hchar_pos, AddChar.inv_apply]
  calc
    charEval χ x * ZMod.stdAddChar (a * x) *
        (starRingEnd ℂ) (charEval χ y * ZMod.stdAddChar (a * y))
      = charEval χ x * star (charEval χ y) *
          (ZMod.stdAddChar (a * x) * star (ZMod.stdAddChar (a * y))) := by
            rw [starRingEnd_apply, star_mul']
            ring
    _ = charEval χ x * star (charEval χ y) * ZMod.stdAddChar (a * (x - y)) := by
          rw [hpsi, ← ZMod.stdAddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg]

/-- Second evaluation of `∑_{a ∈ 𝔽_p} g_a(χ) conj(g_a(χ))` for `χ ≠ 1` by summing over `a`
first via the Kronecker-delta identity, yielding `p (p - 1)`. -/
theorem sum_charGaussSum_mul_conj_eq_prime_mul_sub_one {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) :
    (∑ a : ZMod p, charGaussSum a χ * star (charGaussSum a χ)) =
      (p : ℂ) * ((p : ℂ) - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp_rw [charGaussSum_mul_conj_eq_double_sum]
  rw [Finset.sum_comm]
  have hx : ∀ x : ZMod p,
      (∑ a : ZMod p, ∑ y : ZMod p,
          charEval χ x * star (charEval χ y) * ZMod.stdAddChar (a * (x - y))) =
        ∑ y : ZMod p, charEval χ x * star (charEval χ y) *
          if x = y then (p : ℂ) else 0 := by
    intro x
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum]
    have hdelta := inv_prime_mul_sum_stdAddChar_sub x y
    have hsum_a : (∑ a : ZMod p, ZMod.stdAddChar (a * (x - y))) =
        if x = y then (p : ℂ) else 0 := by
      calc
        (∑ a : ZMod p, ZMod.stdAddChar (a * (x - y)))
          = (p : ℂ) * ((p : ℂ)⁻¹ * ∑ a : ZMod p, ZMod.stdAddChar (a * (x - y))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
        _ = if x = y then (p : ℂ) else 0 := by
              rw [hdelta]
              split_ifs <;> simp
    rw [hsum_a]
  rw [Finset.sum_congr rfl fun x _ ↦ hx x]
  have hy : ∀ x : ZMod p,
      (∑ y : ZMod p, charEval χ x * star (charEval χ y) * if x = y then (p : ℂ) else 0) =
        (p : ℂ) * (charEval χ x * star (charEval χ x)) := by
    intro x
    have hite : ∀ y : ZMod p,
        charEval χ x * star (charEval χ y) * (if x = y then (p : ℂ) else 0) =
          if y = x then (p : ℂ) * (charEval χ x * star (charEval χ x)) else 0 := by
      intro y
      by_cases hyx : y = x
      · subst hyx
        simp [mul_comm]
      · have hxy : x ≠ y := Ne.symm hyx
        simp [hyx, hxy]
    simp_rw [hite]
    simp
  rw [Finset.sum_congr rfl fun x _ ↦ hy x, ← Finset.mul_sum]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)),
    charEval_zero_of_ne_one hχ, zero_mul, zero_add]
  have hnorm1 : ∀ x ∈ Finset.univ.erase (0 : ZMod p),
      charEval χ x * star (charEval χ x) = 1 :=
    fun x hx ↦ charEval_mul_star_of_ne_zero χ (Finset.mem_erase.mp hx).1
  rw [Finset.sum_congr rfl hnorm1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card p,
    nsmul_eq_mul, mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]

/-- For any nontrivial character `χ ≠ 1` on `ZMod p`, the squared norm of `charGaussSum 1 χ`
equals `p`. -/
theorem norm_sq_charGaussSum_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : ‖charGaussSum 1 χ‖ ^ 2 = p := by
  have hp1_ne : (p : ℂ) - 1 ≠ 0 := by
    have hgt : (1 : ℂ) ≠ (p : ℂ) := by
      exact_mod_cast (Fact.out : p.Prime).one_lt.ne
    exact sub_ne_zero.mpr hgt.symm
  have heq : ((p : ℂ) - 1) * (‖charGaussSum 1 χ‖ : ℂ) ^ 2 = ((p : ℂ) - 1) * (p : ℂ) := by
    calc
      ((p : ℂ) - 1) * (‖charGaussSum 1 χ‖ : ℂ) ^ 2
        = ∑ a : ZMod p, charGaussSum a χ * star (charGaussSum a χ) :=
            (sum_charGaussSum_mul_conj_eq_card_sub_one_mul_norm_sq hχ).symm
      _ = (p : ℂ) * ((p : ℂ) - 1) := sum_charGaussSum_mul_conj_eq_prime_mul_sub_one hχ
      _ = ((p : ℂ) - 1) * (p : ℂ) := mul_comm _ _
  have hcast : ((‖charGaussSum 1 χ‖ ^ 2 : ℝ) : ℂ) = ((p : ℝ) : ℂ) := by
    simpa using mul_left_cancel₀ hp1_ne heq
  exact Complex.ofReal_injective hcast

/-- For any nontrivial character `χ ≠ 1` on `ZMod p`, `‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = p`. -/
theorem norm_sq_gaussSum_stdAddChar {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = p := by
  rw [← charGaussSum_one_arg_of_ne_one hχ]
  exact norm_sq_charGaussSum_one hχ

/-- For any nontrivial character `χ ≠ 1` on `ZMod p`, `‖charGaussSum 1 χ‖ = √p`. -/
theorem norm_charGaussSum_one {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : ‖charGaussSum 1 χ‖ = Real.sqrt p := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_charGaussSum_one hχ]

/-- For any nontrivial character `χ ≠ 1` on `ZMod p`, `‖gaussSum χ ZMod.stdAddChar‖ = √p`. -/
theorem norm_gaussSum_stdAddChar {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  rw [← charGaussSum_one_arg_of_ne_one hχ]
  exact norm_charGaussSum_one hχ

/-- The Gauss sum `charGaussSum 1 χ` of a nontrivial character `χ ≠ 1` on `ZMod p` is nonzero. -/
theorem charGaussSum_one_ne_zero {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : charGaussSum 1 χ ≠ 0 := by
  intro h0
  have hsq := norm_sq_charGaussSum_one hχ
  rw [h0, norm_zero, sq, mul_zero] at hsq
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hsq.symm

/-- The canonical Gauss sum `gaussSum χ ZMod.stdAddChar` of a nontrivial character `χ ≠ 1` on
`ZMod p` is nonzero. -/
theorem gaussSum_stdAddChar_ne_zero {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : gaussSum χ ZMod.stdAddChar ≠ 0 := by
  rw [← charGaussSum_one_arg_of_ne_one hχ]
  exact charGaussSum_one_ne_zero hχ

/-- Gauss–Jacobi sum quotient formula `J(χ, φ) = g_1(χ) g_1(φ) / g_1(χφ)` for nontrivial
characters `χ, φ` with nontrivial product `χ * φ ≠ 1`. -/
theorem charJacobiSum_eq_charGaussSum_mul_div {p : ℕ} [Fact p.Prime]
    {χ φ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    charJacobiSum χ φ =
      charGaussSum 1 χ * charGaussSum 1 φ / charGaussSum 1 (χ * φ) := by
  rw [eq_div_iff (charGaussSum_one_ne_zero hχφ)]
  exact (charGaussSum_one_mul_eq_charJacobiSum_mul hχ hφ hχφ).symm

/-- Canonical `jacobiSum` and `gaussSum` quotient formula
`jacobiSum χ φ = gaussSum χ ZMod.stdAddChar * gaussSum φ ZMod.stdAddChar /
  gaussSum (χ * φ) ZMod.stdAddChar`
for nontrivial characters `χ, φ` on `ZMod p` with nontrivial product `χ * φ ≠ 1`. -/
theorem jacobiSum_eq_gaussSum_stdAddChar_div {p : ℕ} [Fact p.Prime]
    {χ φ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    jacobiSum χ φ =
      gaussSum χ ZMod.stdAddChar * gaussSum φ ZMod.stdAddChar /
        gaussSum (χ * φ) ZMod.stdAddChar := by
  rw [← charJacobiSum_of_ne_one hχ hφ, ← charGaussSum_one_arg_of_ne_one hχ,
    ← charGaussSum_one_arg_of_ne_one hφ, ← charGaussSum_one_arg_of_ne_one hχφ]
  exact charJacobiSum_eq_charGaussSum_mul_div hχ hφ hχφ

/-- For nontrivial characters `χ ≠ 1` and `φ ≠ 1` on `ZMod p` whose product `χ * φ` is also
nontrivial, the Jacobi sum `jacobiSum χ φ` has complex norm `√p`. -/
theorem norm_jacobiSum_eq_sqrt {p : ℕ} [Fact p.Prime] {χ φ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    ‖jacobiSum χ φ‖ = Real.sqrt p := by
  have hsqrt_ne : Real.sqrt p ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  rw [jacobiSum_eq_gaussSum_stdAddChar_div hχ hφ hχφ, norm_div, norm_mul,
    norm_gaussSum_stdAddChar hχ, norm_gaussSum_stdAddChar hφ,
    norm_gaussSum_stdAddChar hχφ, mul_div_cancel_right₀ _ hsqrt_ne]

/-- Classical `charJacobiSum` counterpart of `norm_jacobiSum_eq_sqrt`: `‖J(χ, φ)‖ = √p` whenever
`χ ≠ 1`, `φ ≠ 1`, and `χ * φ ≠ 1`. -/
theorem norm_charJacobiSum_eq_sqrt {p : ℕ} [Fact p.Prime] {χ φ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) (hφ : φ ≠ 1) (hχφ : χ * φ ≠ 1) :
    ‖charJacobiSum χ φ‖ = Real.sqrt p := by
  rw [charJacobiSum_of_ne_one hχ hφ]
  exact norm_jacobiSum_eq_sqrt hχ hφ hχφ

/-! ### Non-vacuity witness on `ZMod 7` -/

/-- Intended-domain witness at `p = 7` exhibiting nontrivial quadratic and cubic multiplicative
characters `χ₂, χ₃ : MulChar (ZMod 7) ℂ` (of orders `2` and `3`) with `χ₂ ≠ 1`, `χ₃ ≠ 1`,
`χ₂ * χ₃ ≠ 1`, and `χ₃ * χ₃ ≠ 1`, satisfying `‖gaussSum χ₃ ZMod.stdAddChar‖ ^ 2 = 7`,
`‖jacobiSum χ₂ χ₃‖ = √7`, and `‖jacobiSum χ₃ χ₃‖ = √7`. -/
theorem exists_quadratic_and_cubic_mulChar_mod_seven :
    ∃ χ₂ χ₃ : MulChar (ZMod 7) ℂ,
      orderOf χ₂ = 2 ∧ orderOf χ₃ = 3 ∧
      χ₂ ≠ 1 ∧ χ₃ ≠ 1 ∧ χ₂ * χ₃ ≠ 1 ∧ χ₃ * χ₃ ≠ 1 ∧
      ‖gaussSum χ₃ ZMod.stdAddChar‖ ^ 2 = 7 ∧
      ‖jacobiSum χ₂ χ₃‖ = Real.sqrt 7 ∧
      ‖jacobiSum χ₃ χ₃‖ = Real.sqrt 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨χ₂, h₂⟩ := exists_mulChar_zmod_orderOf (p := 7) (n := 2) (by decide)
  obtain ⟨χ₃, h₃⟩ := exists_mulChar_zmod_orderOf (p := 7) (n := 3) (by decide)
  have hχ₂ : χ₂ ≠ 1 := by
    rintro rfl
    simp at h₂
  have hχ₃ : χ₃ ≠ 1 := by
    rintro rfl
    simp at h₃
  have hχ₂₃ : χ₂ * χ₃ ≠ 1 := by
    intro hprod
    have hsq : (χ₂ * χ₃) ^ 2 = 1 := by rw [hprod, one_pow]
    have h₂_sq : χ₂ ^ 2 = 1 := by rw [← h₂, pow_orderOf_eq_one]
    rw [mul_pow, h₂_sq, one_mul] at hsq
    have hdvd : orderOf χ₃ ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [h₃] at hdvd
    omega
  have hχ₃₃ : χ₃ * χ₃ ≠ 1 := by
    intro hprod
    have hsq : χ₃ ^ 2 = 1 := by
      rw [sq]
      exact hprod
    have hdvd : orderOf χ₃ ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rw [h₃] at hdvd
    omega
  exact ⟨χ₂, χ₃, h₂, h₃, hχ₂, hχ₃, hχ₂₃, hχ₃₃,
    mod_cast norm_sq_gaussSum_stdAddChar hχ₃,
    mod_cast norm_jacobiSum_eq_sqrt hχ₂ hχ₃ hχ₂₃,
    mod_cast norm_jacobiSum_eq_sqrt hχ₃ hχ₃ hχ₃₃⟩

end Papers.arxiv_2410_21646

end
