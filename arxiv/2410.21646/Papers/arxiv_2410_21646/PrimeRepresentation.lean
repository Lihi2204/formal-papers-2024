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

public import PaperLib.NumberTheory.Cyclotomic.EisensteinInteger
public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Papers.arxiv_2410_21646.GaussJacobiSums

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Three.JacobiSum

/-!
# Eisenstein Integers and Prime Representations

Formalization of the Eisenstein-integer preliminaries and the cubic Jacobi-sum prime
representation subsections of Section 3 of Matias C. Relyea, *The Quadratic and Cubic Characters
of 2*, `arXiv:2410.21646` (published in *Mathematics Magazine*, DOI
`10.1080/0025570X.2025.2574223`), verified under standard Lean axioms.

All arithmetic results are stated on the canonical cyclotomic integer carrier
`𝓞 (CyclotomicField 3 ℚ)` (and universe-polymorphic third cyclotomic rings of integers `𝓞 K`),
reusing `EisensteinInt`, `eisensteinIntEquiv`, `conj`, `TauCeti.IsPrimaryEisenstein`, and
`EisensteinInt.omegaComplex`.

## Source correspondence

- Eisenstein integers, complex cube root of unity `ω = -1/2 + i√3/2`, complex embedding, norm
  `N(a + bω) = (a + bω)(a + bω²) = a² - ab + b²`, unique factorization, Euclidean division, unit
  classification, and `1 + ω + ω² = 0` (`main.tex` lines 654–660, Footnote 2): `omegaComplex_sq`,
  `omegaComplex_cube`, `one_add_omegaComplex_add_sq`, `isPrimitiveRoot_omegaComplex`,
  `omegaComplex_eq_zetaP`, `one_add_omega_add_sq`, `eisensteinToComplex`,
  `eisensteinToComplex_injective`, `existsUnique_coords_eisensteinToComplex`,
  `star_eisensteinToComplex`, `eisenstein_mul_star_eq_norm_coords`, `norm_sq_eisensteinToComplex`,
  `uniqueFactorizationMonoid_eisenstein`, `nonempty_euclideanDomain_eisenstein`,
  `isUnit_iff_coords_eq_one`, `isUnit_iff_mem_six_units`.
- Jacobi-sum existence proof of `p = a² - ab + b²` for primes `p ≡ 1 (mod 3)` (`main.tex`
  lines 867–883): `exists_cubic_mulChar_eisenstein`, `mulChar_cubic_mem_cube_roots`,
  `jacobiSum_self_eq_sum_filter_mul`, `exists_sq_sub_mul_add_sq_eq_prime`.
- Concrete norm example at `p = 61` (`main.tex` lines 885–887):
  `example_sixty_one_eisenstein_norm`.
- Primary congruence of the cubic Jacobi sum `J(χ, χ) = a + bω` modulo `3` (`main.tex`
  lines 889–891): `jacobiSum_cubic_coords_mod_three`, `exists_strictPrimary_norm_eq_prime`.
- Non-uniqueness of `a² - ab + b²`, fourfold norm identities, modulo-`3` divisibility analysis,
  and existence and uniqueness up to sign of `4p = A² + 27B²` for primes `p ≡ 1 (mod 3)`
  (`main.tex` lines 895–918): `eisenstein_norm_nonunique_identities`,
  `example_sixty_one_positive_norm_nonunique`, `four_mul_eisenstein_norm_identities`,
  `three_dvd_sq_sub_mul_add_sq_of_mod_three`, `three_dvd_sub_of_prime_mod_three`,
  `three_dvd_cases_of_prime_mod_three`, `exists_four_mul_prime_eq_sq_add_twenty_seven_sq`,
  `four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign`,
  `exists_unique_up_to_sign_four_mul_prime`.
- Concrete `4p = A² + 27B²` example at `p = 61` (`main.tex` lines 920–922):
  `example_sixty_one_four_mul_representation`.
-/

public section

namespace Papers.arxiv_2410_21646

open scoped NumberField
open IsCyclotomicExtension.Rat.Three

/-! ### Complex primitive cube root of unity and Eisenstein integer embedding -/

/-- The primitive cube root of unity `ω = -1/2 + i√3/2` in `ℂ`. -/
noncomputable def omegaComplex : ℂ :=
  ⟨-1 / 2, Real.sqrt 3 / 2⟩

@[simp]
private theorem omegaComplex_re : omegaComplex.re = -1 / 2 := rfl

@[simp]
private theorem omegaComplex_im : omegaComplex.im = Real.sqrt 3 / 2 := rfl

private theorem omegaComplex_sq_add_omegaComplex_add_one :
    omegaComplex ^ 2 + omegaComplex + 1 = 0 := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re,
      omegaComplex_re, omegaComplex_im]
    have h3 : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith [show Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = (Real.sqrt 3 * Real.sqrt 3) / 4 by ring]
    linarith
  · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, sq, Complex.mul_im,
      omegaComplex_re, omegaComplex_im]
    ring

/-- Quadratic relation `ω² = -1 - ω` satisfied by `omegaComplex`. -/
theorem omegaComplex_sq :
    omegaComplex ^ 2 = -1 - omegaComplex := by
  linear_combination omegaComplex_sq_add_omegaComplex_add_one

/-- Cube-root-of-unity relation `ω³ = 1` for `omegaComplex`. -/
theorem omegaComplex_cube : omegaComplex ^ 3 = 1 := by
  linear_combination
    (omegaComplex - 1) * omegaComplex_sq_add_omegaComplex_add_one

/-- Cyclotomic sum identity `1 + ω + ω² = 0` for `omegaComplex`. -/
theorem one_add_omegaComplex_add_sq :
    1 + omegaComplex + omegaComplex ^ 2 = 0 := by
  linear_combination omegaComplex_sq_add_omegaComplex_add_one

/-- `omegaComplex` coincides with the exponential cube root of unity
`zetaP 3 = exp(2πi / 3)`. -/
theorem omegaComplex_eq_zetaP : omegaComplex = zetaP 3 := by
  rw [zetaP_apply]
  have hexp : (2 * Real.pi * Complex.I / (3 : ℕ) : ℂ) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, sub_zero, Complex.I_im, zero_mul, add_zero,
      omegaComplex_re]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, zero_mul, add_zero, zero_add,
      omegaComplex_im]

/-- `omegaComplex` is a primitive cube root of unity in `ℂ`. -/
theorem isPrimitiveRoot_omegaComplex : IsPrimitiveRoot omegaComplex 3 := by
  rw [omegaComplex_eq_zetaP]
  exact isPrimitiveRoot_zetaP 3

/-- Cyclotomic sum identity `1 + ω + ω² = 0` for the integral primitive cube root of unity in any
field `K`. -/
theorem one_add_omega_add_sq {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) :
    1 + hζ.toInteger + hζ.toInteger ^ 2 = 0 := by
  have h := eta_sq hζ
  rw [coe_eta] at h
  linear_combination h

/-- Canonical ring homomorphism embedding `EisensteinInt` into `ℂ` via
`a + bω ↦ a + b * omegaComplex`. -/
noncomputable def eisensteinIntToComplex : EisensteinInt →+* ℂ where
  toFun z := (z.re : ℂ) + (z.im : ℂ) * omegaComplex
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    push_cast
    linear_combination -(x.im : ℂ) * (y.im : ℂ) * omegaComplex_sq
  map_zero' := by simp [QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
  map_add' x y := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma eisensteinIntToComplex_injective : Function.Injective eisensteinIntToComplex := by
  intro x y hxy
  have him : (x.im : ℝ) * (Real.sqrt 3 / 2) = (y.im : ℝ) * (Real.sqrt 3 / 2) := by
    have h := congrArg Complex.im hxy
    simpa [eisensteinIntToComplex, omegaComplex_re, omegaComplex_im] using h
  have hsqrt : Real.sqrt 3 / 2 ≠ 0 := by positivity
  have him_eq : x.im = y.im := by
    exact_mod_cast mul_right_cancel₀ hsqrt him
  have hre : (x.re : ℝ) + (x.im : ℝ) * (-1 / 2) = (y.re : ℝ) + (y.im : ℝ) * (-1 / 2) := by
    have h := congrArg Complex.re hxy
    simpa [eisensteinIntToComplex, omegaComplex_re, omegaComplex_im] using h
  have hre_eq : x.re = y.re := by
    have hre_r : (x.re : ℝ) = (y.re : ℝ) := by
      rw [him_eq] at hre
      linarith
    exact_mod_cast hre_r
  ext
  · exact hre_eq
  · exact him_eq

/-- Canonical ring homomorphism embedding the ring of Eisenstein integers
`𝓞 (CyclotomicField 3 ℚ)` into `ℂ` by composing `eisensteinIntToComplex` with
`(eisensteinIntEquiv (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))).symm`. -/
noncomputable def eisensteinToComplex : 𝓞 (CyclotomicField 3 ℚ) →+* ℂ :=
  eisensteinIntToComplex.comp
    (eisensteinIntEquiv
      (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))).symm.toRingHom

/-- Unapplied definitional equation for `eisensteinToComplex`. -/
theorem eisensteinToComplex_def :
    eisensteinToComplex =
      eisensteinIntToComplex.comp
        (eisensteinIntEquiv
          (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))).symm.toRingHom := by
  unfold eisensteinToComplex
  rfl

/-- Pointwise evaluation of `eisensteinToComplex` via `eisensteinIntToComplex`. -/
@[simp]
theorem eisensteinToComplex_apply (x : 𝓞 (CyclotomicField 3 ℚ)) :
    eisensteinToComplex x =
      eisensteinIntToComplex
        ((eisensteinIntEquiv
          (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))).symm x) := by
  rw [eisensteinToComplex_def]
  rfl

/-- `eisensteinToComplex` maps the distinguished primitive cube root of unity in
`𝓞 (CyclotomicField 3 ℚ)` to `omegaComplex`. -/
theorem eisensteinToComplex_toInteger :
    eisensteinToComplex
      (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)).toInteger =
      omegaComplex := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [eisensteinToComplex_apply,
    show hζ₀.toInteger = ((0 : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (1 : ℤ) * hζ₀.toInteger by simp,
    eisensteinIntEquiv_symm_add_mul]
  simp [eisensteinIntToComplex]

/-- `eisensteinToComplex` preserves integer casts. -/
theorem eisensteinToComplex_intCast (a : ℤ) :
    eisensteinToComplex (a : 𝓞 (CyclotomicField 3 ℚ)) = (a : ℂ) :=
  map_intCast eisensteinToComplex a

/-- `eisensteinToComplex` preserves natural-number casts. -/
theorem eisensteinToComplex_natCast (n : ℕ) :
    eisensteinToComplex (n : 𝓞 (CyclotomicField 3 ℚ)) = (n : ℂ) :=
  map_natCast eisensteinToComplex n

/-- Injectivity of the complex embedding `eisensteinToComplex`. -/
theorem eisensteinToComplex_injective : Function.Injective eisensteinToComplex := by
  intro x y hxy
  rw [eisensteinToComplex_apply, eisensteinToComplex_apply] at hxy
  exact (eisensteinIntEquiv _).symm.injective (eisensteinIntToComplex_injective hxy)

/-- Every embedded Eisenstein integer `eisensteinToComplex x` admits a unique integer pair
`(a, b) ∈ ℤ × ℤ` such that `eisensteinToComplex x = a + b · omegaComplex`. -/
theorem existsUnique_coords_eisensteinToComplex (x : 𝓞 (CyclotomicField 3 ℚ)) :
    ∃! ab : ℤ × ℤ,
      eisensteinToComplex x = (ab.1 : ℂ) + (ab.2 : ℂ) * omegaComplex := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set z := (eisensteinIntEquiv hζ₀).symm x
  refine ⟨(z.re, z.im), ?_, ?_⟩
  · rw [eisensteinToComplex_apply]
    rfl
  · rintro ⟨a, b⟩ hab
    have h' : eisensteinIntToComplex z = eisensteinIntToComplex ⟨a, b⟩ := by
      rw [← eisensteinToComplex_apply, hab]
      rfl
    have hz := eisensteinIntToComplex_injective h'
    exact Prod.ext (congrArg QuadraticAlgebra.re hz).symm
      (congrArg QuadraticAlgebra.im hz).symm

private lemma star_omegaComplex :
    star omegaComplex = -1 - omegaComplex := by
  apply Complex.ext
  · simp [omegaComplex_re]
    norm_num
  · simp [omegaComplex_im]

/-- Complex conjugation intertwines `eisensteinToComplex` with Galois conjugation `conj` on
`𝓞 (CyclotomicField 3 ℚ)`. -/
theorem star_eisensteinToComplex (x : 𝓞 (CyclotomicField 3 ℚ)) :
    star (eisensteinToComplex x) =
      eisensteinToComplex (conj (CyclotomicField 3 ℚ) x) := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  rw [eisensteinToComplex_apply, eisensteinToComplex_apply, eisensteinIntEquiv_symm_conj hζ₀ x]
  set z := (eisensteinIntEquiv hζ₀).symm x
  simp only [eisensteinIntToComplex, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, star_add, star_mul', star_intCast,
    star_omegaComplex]
  push_cast
  ring

/-- Complex conjugate product expansion
`(a + bω) conj(a + bω) = (a + bω)(a + bω²) = a² - ab + b²` for
`ω = omegaComplex`. -/
theorem eisenstein_mul_star_eq_norm_coords (a b : ℤ) :
    ((a : ℂ) + (b : ℂ) * omegaComplex) *
        star ((a : ℂ) + (b : ℂ) * omegaComplex) =
      ((a : ℂ) + (b : ℂ) * omegaComplex) *
        ((a : ℂ) + (b : ℂ) * omegaComplex ^ 2) ∧
    ((a : ℂ) + (b : ℂ) * omegaComplex) *
        ((a : ℂ) + (b : ℂ) * omegaComplex ^ 2) =
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℂ) := by
  refine ⟨?_, ?_⟩
  · rw [star_add, star_mul', star_intCast, star_intCast, star_omegaComplex, omegaComplex_sq]
  · rw [omegaComplex_sq]
    push_cast
    linear_combination -(b : ℂ) ^ 2 * omegaComplex_sq

/-- The squared complex norm of `eisensteinToComplex x` equals the algebraic norm
`Algebra.norm ℤ x` over `ℤ`. -/
theorem norm_sq_eisensteinToComplex (x : 𝓞 (CyclotomicField 3 ℚ)) :
    ‖eisensteinToComplex x‖ ^ 2 = (Algebra.norm ℤ x : ℝ) := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  set z := (eisensteinIntEquiv hζ₀).symm x
  have hmul : eisensteinToComplex x * star (eisensteinToComplex x) =
      ((Algebra.norm ℤ x : ℝ) : ℂ) := by
    rw [eisensteinToComplex_apply]
    have h1 := (eisenstein_mul_star_eq_norm_coords z.re z.im).1
    have h2 := (eisenstein_mul_star_eq_norm_coords z.re z.im).2
    change ((z.re : ℂ) + (z.im : ℂ) * omegaComplex) *
        star ((z.re : ℂ) + (z.im : ℂ) * omegaComplex) = _
    rw [h1, h2, ← EisensteinInt.eisensteinNorm_def, eisensteinNorm_eisensteinIntEquiv_symm hζ₀ x]
    norm_cast
  have hnorm : ((‖eisensteinToComplex x‖ ^ 2 : ℝ) : ℂ) = ((Algebra.norm ℤ x : ℝ) : ℂ) := by
    rw [← hmul, ← starRingEnd_apply, RCLike.mul_conj]
    norm_cast
  exact Complex.ofReal_injective hnorm

/-! ### Unique factorization, Euclidean division, and Eisenstein units -/

/-- The ring of integers `𝓞 K` of any third cyclotomic extension `K / ℚ` is a unique
factorization domain. -/
theorem uniqueFactorizationMonoid_eisenstein (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : UniqueFactorizationMonoid (𝓞 K) := by
  have := IsCyclotomicExtension.Rat.three_pid K
  infer_instance

/-- The ring of Eisenstein integers `𝓞 K` of any third cyclotomic extension `K / ℚ` admits a
norm-Euclidean domain structure with respect to `(Algebra.norm ℤ ·).natAbs`. -/
theorem nonempty_euclideanDomain_eisenstein (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] : Nonempty (EuclideanDomain (𝓞 K)) := by
  classical
  let divFn (x y : 𝓞 K) : 𝓞 K :=
    if hy : y = 0 then 0 else (exists_norm_lt_div_mod x hy).choose
  let modFn (x y : 𝓞 K) : 𝓞 K :=
    if hy : y = 0 then x else (exists_norm_lt_div_mod x hy).choose_spec.choose
  refine ⟨{
    quotient := divFn
    quotient_zero := fun a ↦ by simp [divFn]
    remainder := modFn
    quotient_mul_add_remainder_eq := fun x y ↦ by
      by_cases hy : y = 0
      · simp [divFn, modFn, hy]
      · simp only [divFn, modFn, hy, ↓reduceDIte]
        exact (exists_norm_lt_div_mod x hy).choose_spec.choose_spec.1.symm
    r := fun a b ↦ (Algebra.norm ℤ a).natAbs < (Algebra.norm ℤ b).natAbs
    r_wellFounded := InvImage.wf (fun a : 𝓞 K ↦ (Algebra.norm ℤ a).natAbs) wellFounded_lt
    remainder_lt := fun x y hy ↦ by
      simp only [modFn, hy, ↓reduceDIte]
      have hlt := (exists_norm_lt_div_mod x hy).choose_spec.choose_spec.2
      have hr0 := norm_nonneg (exists_norm_lt_div_mod x hy).choose_spec.choose
      have hy0 := norm_nonneg y
      omega
    mul_left_not_lt := fun a b hb ↦ by
      rw [map_mul, Int.natAbs_mul]
      have hb_pos : 0 < (Algebra.norm ℤ b).natAbs :=
        Int.natAbs_pos.mpr ((norm_eq_zero_iff b).not.mpr hb)
      exact Nat.not_lt.mpr (Nat.le_mul_of_pos_right _ hb_pos) }⟩

/-- An Eisenstein integer `x ∈ 𝓞 K` is a unit if and only if its `{1, ω}`-coordinates `(a, b)`
satisfy `a² - ab + b² = 1`. -/
theorem isUnit_iff_coords_eq_one {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    IsUnit x ↔
      ((eisensteinIntEquiv hζ).symm x).re ^ 2 -
        ((eisensteinIntEquiv hζ).symm x).re * ((eisensteinIntEquiv hζ).symm x).im +
        ((eisensteinIntEquiv hζ).symm x).im ^ 2 = 1 := by
  rw [isUnit_iff_norm_eq_one, ← eisensteinNorm_eisensteinIntEquiv_symm hζ x,
    EisensteinInt.eisensteinNorm_def]

/-- Explicit classification of the six units `{±1, ±ω, ±ω²}` of the ring of Eisenstein integers
`𝓞 K`. -/
theorem isUnit_iff_mem_six_units {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (x : 𝓞 K) :
    IsUnit x ↔
      x ∈ ({1, -1, hζ.toInteger, -hζ.toInteger, hζ.toInteger ^ 2, -hζ.toInteger ^ 2} :
        Set (𝓞 K)) :=
  IsCyclotomicExtension.Rat.Three.isUnit_iff_mem_six_units hζ x

/-! ### Representation `p = a² - ab + b²` via cubic Jacobi sums -/

/-- For any rational prime `p ≡ 1 (mod 3)`, `ZMod p` admits a multiplicative character `χ` taking
values in `𝓞 (CyclotomicField 3 ℚ)` of exact order `3`, satisfying `χ ^ 3 = 1`, `χ ≠ 1`, and
`χ * χ ≠ 1`. -/
theorem exists_cubic_mulChar_eisenstein {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ χ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ)),
      orderOf χ = 3 ∧ χ ^ 3 = 1 ∧ χ ≠ 1 ∧ χ * χ ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hcard : 3 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card p]
    omega
  obtain ⟨χ, hord⟩ :=
    MulChar.exists_mulChar_orderOf (ZMod p) hcard hζ₀.toInteger_isPrimitiveRoot
  have hχ3 : χ ^ 3 = 1 := by
    have hpow := pow_orderOf_eq_one χ
    rwa [hord] at hpow
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    simp at hord
  have hχ2 : χ * χ ≠ 1 := by
    intro hsq
    have hdvd : orderOf χ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hsq)
    rw [hord] at hdvd
    omega
  exact ⟨χ, hord, hχ3, hχ1, hχ2⟩

/-- Any multiplicative character `χ : MulChar (ZMod p) (𝓞 K)` satisfying `χ ^ 3 = 1` maps every
unit of `ZMod p` to one of the three cube roots of unity `{1, ω, ω²}` and every element of
`ZMod p` into `{0, 1, ω, ω²}`. -/
theorem mulChar_cubic_mem_cube_roots {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {p : ℕ} [Fact p.Prime] {χ : MulChar (ZMod p) (𝓞 K)} (hχ3 : χ ^ 3 = 1) :
    (∀ u : (ZMod p)ˣ, χ u ∈ ({1, hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K))) ∧
      ∀ x : ZMod p, χ x ∈ ({0, 1, hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K)) := by
  have hsq : hζ.toInteger ^ 2 = -1 - hζ.toInteger := by
    linear_combination one_add_omega_add_sq hζ
  have hunit : ∀ u : (ZMod p)ˣ, χ u ∈ ({1, hζ.toInteger, hζ.toInteger ^ 2} : Set (𝓞 K)) := by
    intro u
    have hcube : χ u ^ 3 = 1 := by
      rw [← MulChar.pow_apply_coe, hχ3, MulChar.one_apply_coe]
    have hfac : (χ u - 1) * (χ u - hζ.toInteger) * (χ u - hζ.toInteger ^ 2) = 0 := by
      calc
        (χ u - 1) * (χ u - hζ.toInteger) * (χ u - hζ.toInteger ^ 2)
          = (χ u - 1) * ((χ u - hζ.toInteger) * (χ u - (-1 - hζ.toInteger))) := by
              rw [hsq]
              ring
        _ = (χ u - 1) * (χ u ^ 2 + χ u + 1 - (hζ.toInteger ^ 2 + hζ.toInteger + 1)) := by ring
        _ = (χ u - 1) * (χ u ^ 2 + χ u + 1) := by
              rw [hsq]
              ring
        _ = χ u ^ 3 - 1 := by ring
        _ = 0 := by rw [hcube, sub_self]
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (Set.mem_singleton_iff.mpr (sub_eq_zero.mp h3)))
  refine ⟨hunit, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    exact Or.inl (MulChar.map_zero χ)
  · exact Or.inr (hunit (Units.mk0 x hx))

/-- Pair-sum product formula `J(χ, χ) = ∑_{u + v = 1} χ(uv)` for the diagonal Jacobi sum of a
multiplicative character on `ZMod p`. -/
theorem jacobiSum_self_eq_sum_filter_mul {p : ℕ} [NeZero p] {R : Type*} [CommRing R]
    (χ : MulChar (ZMod p) R) :
    jacobiSum χ χ =
      ∑ uv ∈ Finset.univ.filter (fun uv : ZMod p × ZMod p ↦ uv.1 + uv.2 = 1),
        χ (uv.1 * uv.2) := by
  rw [jacobiSum]
  refine Finset.sum_bij (fun (u : ZMod p) _ ↦ (u, 1 - u)) ?_ ?_ ?_ ?_
  · intro u _
    simp
  · intro u₁ _ u₂ _ h
    exact congrArg Prod.fst h
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    exact ⟨u, Finset.mem_univ _, Prod.ext rfl (eq_sub_of_add_eq' huv).symm⟩
  · intro u _
    rw [map_mul]

private lemma ringHomComp_eisensteinToComplex_ne_one {p : ℕ}
    {χ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ))} (hχ : χ ≠ 1) :
    χ.ringHomComp eisensteinToComplex ≠ 1 := by
  intro h1
  apply hχ
  ext1 u
  apply eisensteinToComplex_injective
  have hu := congrArg (fun φ : MulChar (ZMod p) ℂ ↦ φ u) h1
  rw [MulChar.ringHomComp_apply, MulChar.one_apply_coe] at hu
  rw [MulChar.one_apply_coe, map_one]
  exact hu

private lemma eisensteinToComplex_jacobiSum {p : ℕ} [NeZero p]
    (χ φ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ))) :
    eisensteinToComplex (jacobiSum χ φ) =
      jacobiSum (χ.ringHomComp eisensteinToComplex) (φ.ringHomComp eisensteinToComplex) := by
  rw [jacobiSum, jacobiSum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply]

private lemma norm_jacobiSum_cubic_eq_prime {p : ℕ} [Fact p.Prime]
    {χ : MulChar (ZMod p) (𝓞 (CyclotomicField 3 ℚ))} (hχ1 : χ ≠ 1) (hχ2 : χ * χ ≠ 1) :
    Algebra.norm ℤ (jacobiSum χ χ) = (p : ℤ) := by
  set χℂ : MulChar (ZMod p) ℂ := χ.ringHomComp eisensteinToComplex
  have hχℂ1 : χℂ ≠ 1 := ringHomComp_eisensteinToComplex_ne_one hχ1
  have hχℂ2 : χℂ * χℂ ≠ 1 := by
    have hcomp : χℂ * χℂ = (χ * χ).ringHomComp eisensteinToComplex := by
      ext1 u
      rw [MulChar.mul_apply, MulChar.ringHomComp_apply, MulChar.ringHomComp_apply,
        MulChar.mul_apply, map_mul]
    rw [hcomp]
    exact ringHomComp_eisensteinToComplex_ne_one hχ2
  have hnorm_jacobi : ‖eisensteinToComplex (jacobiSum χ χ)‖ = Real.sqrt p := by
    rw [eisensteinToComplex_jacobiSum]
    exact norm_jacobiSum_eq_sqrt hχℂ1 hχℂ1 hχℂ2
  have hnorm_sq : (Algebra.norm ℤ (jacobiSum χ χ) : ℝ) = (p : ℝ) := by
    rw [← norm_sq_eisensteinToComplex, hnorm_jacobi, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact_mod_cast hnorm_sq

/-- Every rational prime `p ≡ 1 (mod 3)` can be written as `p = a² - ab + b²` for integers
`a, b ∈ ℤ`, proved by evaluating the complex norm of the Eisenstein Jacobi sum `J(χ, χ)` of an
order-`3` multiplicative character `χ` on `ZMod p`. -/
theorem exists_sq_sub_mul_add_sq_eq_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨χ, -, -, hχ1, hχ2⟩ := exists_cubic_mulChar_eisenstein hp hp3
  have hnorm_int : Algebra.norm ℤ (jacobiSum χ χ) = (p : ℤ) :=
    norm_jacobiSum_cubic_eq_prime hχ1 hχ2
  refine ⟨((eisensteinIntEquiv hζ₀).symm (jacobiSum χ χ)).re,
    ((eisensteinIntEquiv hζ₀).symm (jacobiSum χ χ)).im, ?_⟩
  rw [← hnorm_int, ← eisensteinNorm_eisensteinIntEquiv_symm hζ₀, EisensteinInt.eisensteinNorm_def]

/-- Concrete verification at `p = 61`: `61` is prime, `61 ≡ 1 (mod 3)`, and
`9² - 9 · 5 + 5² = 61`. -/
theorem example_sixty_one_eisenstein_norm :
    Nat.Prime 61 ∧ 61 % 3 = 1 ∧ (9 : ℤ) ^ 2 - 9 * 5 + 5 ^ 2 = 61 := by
  decide

/-! ### Congruence modulo `3` of cubic Jacobi sums and primary prime witnesses -/

/-- For a rational prime `p ≡ 1 (mod 3)` and a multiplicative character `χ` on `ZMod p` satisfying
`χ ^ 3 = 1`, the `{1, ω}`-coordinates of `J(χ, χ) = a + bω` satisfy `a ≡ -1 (mod 3)` and
`b ≡ 0 (mod 3)`. -/
theorem jacobiSum_cubic_coords_mod_three {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {ζ : K} (hζ : IsPrimitiveRoot ζ 3) {p : ℕ} [Fact p.Prime]
    (hp3 : p % 3 = 1) {χ : MulChar (ZMod p) (𝓞 K)} (hχ3 : χ ^ 3 = 1) :
    ((eisensteinIntEquiv hζ).symm (jacobiSum χ χ)).re ≡ -1 [ZMOD 3] ∧
      ((eisensteinIntEquiv hζ).symm (jacobiSum χ χ)).im ≡ 0 [ZMOD 3] := by
  by_cases hχ1 : χ = 1
  · subst hχ1
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    have hsum : jacobiSum (1 : MulChar (ZMod p) (𝓞 K)) 1 = (((p : ℤ) - 2 : ℤ) : 𝓞 K) := by
      rw [jacobiSum]
      have hterm : ∀ t : ZMod p,
          (1 : MulChar (ZMod p) (𝓞 K)) t * (1 : MulChar (ZMod p) (𝓞 K)) (1 - t) =
            if t = 0 ∨ t = 1 then 0 else 1 := by
        intro t
        by_cases ht0 : t = 0
        · simp [ht0, MulChar.map_zero]
        · by_cases ht1 : t = 1
          · simp [ht1, MulChar.map_zero]
          · have hu1 : IsUnit t := isUnit_iff_ne_zero.mpr ht0
            have hu2 : IsUnit (1 - t) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ht1))
            simp [ht0, ht1, MulChar.one_apply hu1, MulChar.one_apply hu2]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      simp only [true_or, ↓reduceIte, or_true, zero_add]
      have hones :
          ∑ x ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
              (if x = 0 ∨ x = 1 then (0 : 𝓞 K) else 1) =
            ∑ _x ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (1 : 𝓞 K) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx1 : x ≠ 1 := (Finset.mem_erase.mp hx).1
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hx0, hx1]
      rw [hones, Finset.sum_const, nsmul_one, Finset.card_erase_of_mem h1mem,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card p]
      have hnat : (p - 1 - 1 : ℕ) = p - 2 := by omega
      rw [hnat, ← Int.cast_natCast, Int.ofNat_sub hp2]
      norm_num
    rw [hsum, map_intCast]
    simp only [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast, Int.cast_id,
      Int.ModEq.refl, and_true]
    rw [Int.ModEq]
    omega
  · have hord : orderOf χ = 3 := by
      have hdvd : orderOf χ ∣ 3 := orderOf_dvd_of_pow_eq_one hχ3
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hχ1
      · exact h3
    have hprim : TauCeti.IsPrimaryEisenstein (jacobiSum χ χ) :=
      TauCeti.isPrimaryEisenstein_jacobiSum hord
    have hprim' : TauCeti.IsPrimaryEisenstein
        ((((eisensteinIntEquiv hζ).symm (jacobiSum χ χ)).re : 𝓞 K) +
          ((eisensteinIntEquiv hζ).symm (jacobiSum χ χ)).im * hζ.toInteger) := by
      rwa [← eq_eisensteinIntEquiv_symm_coords hζ (jacobiSum χ χ)]
    obtain ⟨ha, hb⟩ := (hζ.isPrimaryEisenstein_add_mul_iff).mp hprim'
    exact ⟨ha.trans (by decide), hb⟩

/-- Every rational prime `p ≡ 1 (mod 3)` is the norm of a primary Eisenstein prime
`π = a + bω ∈ 𝓞 (CyclotomicField 3 ℚ)` satisfying `a ≡ -1 (mod 3)` and `3 ∣ b`. -/
theorem exists_strictPrimary_norm_eq_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    ∃ π : 𝓞 (CyclotomicField 3 ℚ),
      Prime π ∧ TauCeti.IsPrimaryEisenstein π ∧ Algebra.norm ℤ π = p ∧
        ((eisensteinIntEquiv hζ₀).symm π).re ≡ -1 [ZMOD 3] ∧
        3 ∣ ((eisensteinIntEquiv hζ₀).symm π).im := by
  dsimp only
  have : Fact p.Prime := ⟨hp⟩
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨χ, hord, hχ3, hχ1, hχ2⟩ := exists_cubic_mulChar_eisenstein hp hp3
  have hprim : TauCeti.IsPrimaryEisenstein (jacobiSum χ χ) :=
    TauCeti.isPrimaryEisenstein_jacobiSum hord
  have hnorm : Algebra.norm ℤ (jacobiSum χ χ) = (p : ℤ) :=
    norm_jacobiSum_cubic_eq_prime hχ1 hχ2
  have hprime : Prime (jacobiSum χ χ) :=
    prime_of_norm_natAbs_prime (by rw [hnorm, Int.natAbs_natCast]; exact hp)
  obtain ⟨ha, hb⟩ := jacobiSum_cubic_coords_mod_three hζ₀ hp3 hχ3
  exact ⟨jacobiSum χ χ, hprime, hprim, hnorm, ha, Int.modEq_zero_iff_dvd.mp hb⟩

/-! ### Existence and uniqueness up to sign of `4p = A² + 27B²` -/

/-- Algebraic identities exhibiting alternate integer representations of `a² - ab + b²` via
`(b - a, b)` and `(a, a - b)`. -/
theorem eisenstein_norm_nonunique_identities (a b : ℤ) :
    a ^ 2 - a * b + b ^ 2 = (b - a) ^ 2 - (b - a) * b + b ^ 2 ∧
      a ^ 2 - a * b + b ^ 2 = a ^ 2 - a * (a - b) + (a - b) ^ 2 := by
  exact ⟨by ring, by ring⟩

/-- Concrete non-uniqueness of positive integer representations `p = a² - ab + b²` at `p = 61`:
both `(9, 5)` and `(9, 4)` consist of strictly positive integers with distinct second coordinates
and yield `61`. -/
theorem example_sixty_one_positive_norm_nonunique :
    (0 : ℤ) < 9 ∧ (0 : ℤ) < 5 ∧ (0 : ℤ) < 4 ∧ (5 : ℤ) ≠ 4 ∧
      (9 : ℤ) ^ 2 - 9 * 5 + 5 ^ 2 = 61 ∧ (9 : ℤ) ^ 2 - 9 * 4 + 4 ^ 2 = 61 := by
  decide

/-- Fourfold completion-of-the-square identities expressing `4(a² - ab + b²)` as `(2a - b)² + 3b²`,
`(2b - a)² + 3a²`, and `(a + b)² + 3(a - b)²`. -/
theorem four_mul_eisenstein_norm_identities (a b : ℤ) :
    4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 ∧
      (2 * a - b) ^ 2 + 3 * b ^ 2 = (2 * b - a) ^ 2 + 3 * a ^ 2 ∧
      (2 * b - a) ^ 2 + 3 * a ^ 2 = (a + b) ^ 2 + 3 * (a - b) ^ 2 := by
  exact ⟨by ring, by ring, by ring⟩

/-- Whenever `(a, b)` satisfies `a ≡ 1 (mod 3), b ≡ 2 (mod 3)` or `a ≡ 2 (mod 3), b ≡ 1 (mod 3)`,
the quadratic form `a² - ab + b²` is divisible by `3`. -/
theorem three_dvd_sq_sub_mul_add_sq_of_mod_three {a b : ℤ}
    (h : (a ≡ 1 [ZMOD 3] ∧ b ≡ 2 [ZMOD 3]) ∨ (a ≡ 2 [ZMOD 3] ∧ b ≡ 1 [ZMOD 3])) :
    (3 : ℤ) ∣ a ^ 2 - a * b + b ^ 2 := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha.symm
    obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hb.symm
    refine ⟨3 * k ^ 2 - 3 * k * l - l + 3 * l ^ 2 + 4 * l + 1, ?_⟩
    rw [show a = 3 * k + 1 by omega, show b = 3 * l + 2 by omega]
    ring
  · obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ha.symm
    obtain ⟨l, hl⟩ := Int.modEq_iff_dvd.mp hb.symm
    refine ⟨3 * k ^ 2 - 3 * k * l + 3 * k + 3 * l ^ 2 + 1, ?_⟩
    rw [show a = 3 * k + 2 by omega, show b = 3 * l + 1 by omega]
    ring

/-- If `p = a² - ab + b²` with `p ≡ 1 (mod 3)` and neither `a` nor `b` is divisible by `3`, then
`3` divides `a - b`. -/
theorem three_dvd_sub_of_prime_mod_three {p : ℕ} (hp3 : p % 3 = 1) {a b : ℤ}
    (hpab : (p : ℤ) = a ^ 2 - a * b + b ^ 2) (ha : ¬(3 : ℤ) ∣ a) (hb : ¬(3 : ℤ) ∣ b) :
    (3 : ℤ) ∣ a - b := by
  by_contra hab
  have hcases : (a ≡ 1 [ZMOD 3] ∧ b ≡ 2 [ZMOD 3]) ∨ (a ≡ 2 [ZMOD 3] ∧ b ≡ 1 [ZMOD 3]) := by
    simp only [Int.ModEq]
    omega
  have hdvd : (3 : ℤ) ∣ (p : ℤ) := hpab ▸ three_dvd_sq_sub_mul_add_sq_of_mod_three hcases
  omega

/-- If `p = a² - ab + b²` with `p ≡ 1 (mod 3)`, then at least one of `a`, `b`, or `a - b` is a
multiple of `3`. -/
theorem three_dvd_cases_of_prime_mod_three {p : ℕ} (hp3 : p % 3 = 1) {a b : ℤ}
    (hpab : (p : ℤ) = a ^ 2 - a * b + b ^ 2) :
    (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ b ∨ (3 : ℤ) ∣ a - b := by
  by_cases ha : (3 : ℤ) ∣ a
  · exact Or.inl ha
  · by_cases hb : (3 : ℤ) ∣ b
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr (three_dvd_sub_of_prime_mod_three hp3 hpab ha hb))

/-- Existence of integers `A, B ∈ ℤ` satisfying `4p = A² + 27B²` for any rational prime
`p ≡ 1 (mod 3)`, deduced from `p = a² - ab + b²` and the fourfold norm identities. -/
theorem exists_four_mul_prime_eq_sq_add_twenty_seven_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 3 = 1) : ∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 := by
  obtain ⟨a, b, hpab⟩ := exists_sq_sub_mul_add_sq_eq_prime hp hp3
  obtain ⟨h1, h2, h3⟩ := four_mul_eisenstein_norm_identities a b
  rcases three_dvd_cases_of_prime_mod_three hp3 hpab with ⟨B, rfl⟩ | ⟨B, rfl⟩ | ⟨B, hsub⟩
  · refine ⟨2 * b - 3 * B, B, ?_⟩
    rw [hpab, h1, h2]
    ring
  · refine ⟨2 * a - 3 * B, B, ?_⟩
    rw [hpab, h1]
    ring
  · refine ⟨a + b, B, ?_⟩
    rw [hpab, h1, h2, h3, hsub]
    ring

private lemma primary_witness_of_four_mul_prime {p : ℕ} (hp : p.Prime) {A B : ℤ}
    (hAB : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) :
    let hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
    ∃ π : 𝓞 (CyclotomicField 3 ℚ),
      Prime π ∧ (TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π)) ∧
        Algebra.norm ℤ π = p ∧
        2 * ((eisensteinIntEquiv hζ₀).symm π).re - ((eisensteinIntEquiv hζ₀).symm π).im = A ∧
        ((eisensteinIntEquiv hζ₀).symm π).im = 3 * B := by
  dsimp only
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  have hnot3A : ¬(3 : ℤ) ∣ A := by
    rintro ⟨k, rfl⟩
    have h9 : 9 ∣ 4 * p := by
      have hz : (9 : ℤ) ∣ 4 * (p : ℤ) := ⟨k ^ 2 + 3 * B ^ 2, by linarith⟩
      exact_mod_cast hz
    have h9p : 9 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 9 4) h9
    have hle : 9 ≤ p := Nat.le_of_dvd hp.pos h9p
    rcases (Nat.dvd_prime hp).mp (dvd_trans (by decide : 3 ∣ 9) h9p) with h31 | h3p <;> omega
  have hpar : (A + 3 * B) % 2 = 0 := by
    have heven : (A ^ 2 + 27 * B ^ 2) % 2 = 0 := by omega
    have hmod : (A + 3 * B) ^ 2 % 2 = 0 := by
      rw [show (A + 3 * B) ^ 2 = A ^ 2 + 27 * B ^ 2 + 2 * (3 * A * B - 9 * B ^ 2) by ring]
      omega
    rcases Int.emod_two_eq_zero_or_one (A + 3 * B) with h0 | h1
    · exact h0
    · exfalso
      rw [sq, Int.mul_emod, h1] at hmod
      norm_num at hmod
  set a : ℤ := (A + 3 * B) / 2
  set b : ℤ := 3 * B
  have h2a : 2 * a = A + 3 * B := by omega
  have hA_eq : 2 * a - b = A := by omega
  set π : 𝓞 (CyclotomicField 3 ℚ) := (a : 𝓞 (CyclotomicField 3 ℚ)) + b * hζ₀.toInteger
  have hnorm4 : 4 * Algebra.norm ℤ π = 4 * (p : ℤ) := by
    rw [hζ₀.norm_intCast_add_intCast_mul_toInteger_of_three,
      (four_mul_eisenstein_norm_identities a b).1, hA_eq]
    calc
      A ^ 2 + 3 * (3 * B) ^ 2 = A ^ 2 + 27 * B ^ 2 := by ring
      _ = 4 * (p : ℤ) := hAB.symm
  have hnorm : Algebra.norm ℤ π = (p : ℤ) := by omega
  have hprime : Prime π := prime_of_norm_natAbs_prime (by rw [hnorm, Int.natAbs_natCast]; exact hp)
  have hnot3a : ¬(3 : ℤ) ∣ a := by
    intro ⟨m, hm⟩
    apply hnot3A
    exact ⟨2 * m - B, by omega⟩
  have hprim : TauCeti.IsPrimaryEisenstein π ∨ TauCeti.IsPrimaryEisenstein (-π) := by
    rcases (by omega : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2) with ha0 | ha1 | ha2
    · exact absurd ⟨a / 3, by omega⟩ hnot3a
    · refine Or.inr ?_
      have hneg : -π = ((-a : ℤ) : 𝓞 (CyclotomicField 3 ℚ)) + (-b : ℤ) * hζ₀.toInteger := by
        dsimp only [π]
        push_cast
        ring
      rw [hneg, hζ₀.isPrimaryEisenstein_add_mul_iff]
      exact ⟨by rw [Int.ModEq]; omega, by rw [Int.ModEq]; omega⟩
    · refine Or.inl ?_
      rw [show π = (a : 𝓞 (CyclotomicField 3 ℚ)) + b * hζ₀.toInteger from rfl,
        hζ₀.isPrimaryEisenstein_add_mul_iff]
      exact ⟨by rw [Int.ModEq]; omega, by rw [Int.ModEq]; omega⟩
  have hsymm : (eisensteinIntEquiv hζ₀).symm π = ⟨a, b⟩ :=
    eisensteinIntEquiv_symm_add_mul hζ₀ a b
  refine ⟨π, hprime, hprim, hnorm, ?_, ?_⟩
  · rw [hsymm]
    exact hA_eq
  · rw [hsymm]

private lemma eq_or_neg_of_associated_isPrimary {K : Type*} [Field K] [NumberField K]
    [IsCyclotomicExtension {3} ℚ K] {π₁ π₂ : 𝓞 K} (hassoc : Associated π₁ π₂)
    (h₁ : TauCeti.IsPrimaryEisenstein π₁ ∨ TauCeti.IsPrimaryEisenstein (-π₁))
    (h₂ : TauCeti.IsPrimaryEisenstein π₂ ∨ TauCeti.IsPrimaryEisenstein (-π₂)) :
    π₁ = π₂ ∨ π₁ = -π₂ := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (eq_of_associated_of_isPrimaryEisenstein hassoc h₁ h₂)
  · refine Or.inr ?_
    exact eq_of_associated_of_isPrimaryEisenstein (hassoc.trans ⟨-1, by simp⟩) h₁ h₂
  · refine Or.inr ?_
    have heq := eq_of_associated_of_isPrimaryEisenstein
      ((Associated.symm ⟨-1, by simp⟩).trans hassoc) h₁ h₂
    linear_combination -heq
  · refine Or.inl ?_
    have heq := eq_of_associated_of_isPrimaryEisenstein
      (((Associated.symm ⟨-1, by simp⟩).trans hassoc).trans ⟨-1, by simp⟩) h₁ h₂
    linear_combination -heq

/-- Uniqueness up to sign of the integer representation `4p = A² + 27B²` for any rational prime
`p`: if `4p = A² + 27B² = A'² + 27B'²`, then `A' = ±A` and `B' = ±B`. -/
theorem four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign {p : ℕ} (hp : p.Prime)
    {A B A' B' : ℤ} (hAB : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2)
    (hA'B' : 4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2) :
    (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B) := by
  set hζ₀ := IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ)
  obtain ⟨π, hπ_prime, hπ, hnorm, hA, hB⟩ := primary_witness_of_four_mul_prime hp hAB
  obtain ⟨π', hπ'_prime, hπ', hnorm', hA', hB'⟩ := primary_witness_of_four_mul_prime hp hA'B'
  have hdvd_prod : π' ∣ π * conj (CyclotomicField 3 ℚ) π := by
    rw [mul_conj_eq_norm π, hnorm, ← hnorm', ← mul_conj_eq_norm π']
    exact dvd_mul_right π' _
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have assoc_of_dvd : ∀ {q : 𝓞 (CyclotomicField 3 ℚ)},
      Algebra.norm ℤ q = p → π' ∣ q → Associated π' q := by
    intro q hnq ⟨u, hu⟩
    have hnu : Algebra.norm ℤ u = 1 := by
      have hm : (p : ℤ) = (p : ℤ) * Algebra.norm ℤ u := by
        calc
          (p : ℤ) = Algebra.norm ℤ q := hnq.symm
          _ = Algebra.norm ℤ π' * Algebra.norm ℤ u := by rw [hu, map_mul]
          _ = (p : ℤ) * Algebra.norm ℤ u := by rw [hnorm']
      nlinarith
    exact ⟨((isUnit_iff_norm_eq_one u).mpr hnu).unit, hu.symm⟩
  rcases hπ'_prime.dvd_or_dvd hdvd_prod with h1 | h2
  · rcases eq_or_neg_of_associated_isPrimary (assoc_of_dvd hnorm h1) hπ' hπ with rfl | rfl
    · exact ⟨Or.inl (hA'.symm.trans hA), Or.inl (by omega)⟩
    · simp only [map_neg, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg] at hA' hB'
      exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · have hnorm_conj : Algebra.norm ℤ (conj (CyclotomicField 3 ℚ) π) = (p : ℤ) := by
      rw [norm_conj, hnorm]
    have hπ_conj :
        TauCeti.IsPrimaryEisenstein (conj (CyclotomicField 3 ℚ) π) ∨
          TauCeti.IsPrimaryEisenstein (-(conj (CyclotomicField 3 ℚ) π)) := by
      rw [← map_neg (conj (CyclotomicField 3 ℚ)) π, isPrimaryEisenstein_conj_iff,
        isPrimaryEisenstein_conj_iff]
      exact hπ
    rcases eq_or_neg_of_associated_isPrimary (assoc_of_dvd hnorm_conj h2) hπ' hπ_conj with
      rfl | rfl
    · simp only [eisensteinIntEquiv_symm_conj hζ₀, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star] at hA' hB'
      exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
    · simp only [map_neg, eisensteinIntEquiv_symm_conj hζ₀, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at hA' hB'
      exact ⟨Or.inr (by omega), Or.inl (by omega)⟩

private lemma ne_zero_of_four_mul_prime_eq_sq_add_twenty_seven_sq {p : ℕ} (hp : p.Prime)
    {A B : ℤ} (hAB : 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2) : A ≠ 0 ∧ B ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    have h27 : 27 ∣ 4 * p := by
      have hz : (27 : ℤ) ∣ 4 * (p : ℤ) := ⟨B ^ 2, by linarith⟩
      exact_mod_cast hz
    have h27p : 27 ∣ p := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 27 4) h27
    have hle : 27 ≤ p := Nat.le_of_dvd hp.pos h27p
    rcases (Nat.dvd_prime hp).mp (dvd_trans (by decide : 3 ∣ 27) h27p) with h31 | h3p <;> omega
  · rintro rfl
    have heven : A % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one A with h0 | h1
      · exact h0
      · exfalso
        have hmod : A ^ 2 % 2 = 0 := by omega
        rw [sq, Int.mul_emod, h1] at hmod
        norm_num at hmod
    set k : ℤ := A / 2
    have hA2 : A = 2 * k := by omega
    have hpk : (p : ℤ) = k ^ 2 := by
      rw [hA2] at hAB
      linarith
    have hp_sq : p = k.natAbs * k.natAbs := by
      have h1 : (p : ℤ) = (k.natAbs : ℤ) * (k.natAbs : ℤ) := by
        rw [Int.natAbs_mul_self', ← sq, hpk]
      exact_mod_cast h1
    rcases (Nat.dvd_prime hp).mp ⟨k.natAbs, hp_sq⟩ with hk1 | hkp
    · rw [hk1] at hp_sq
      have := hp.two_le
      omega
    · rw [hkp] at hp_sq
      have := hp.two_le
      nlinarith

/-- For every rational prime `p ≡ 1 (mod 3)`, there exist integers `A` and `B`, unique up to
independent sign changes, such that `4p = A² + 27B²`; equivalently, there exists a unique pair of
positive natural numbers `(A, B)` satisfying `4p = A² + 27B²`. -/
theorem exists_unique_up_to_sign_four_mul_prime {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    (∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
      ∀ A' B' : ℤ, 4 * (p : ℤ) = A' ^ 2 + 27 * B' ^ 2 →
        (A' = A ∨ A' = -A) ∧ (B' = B ∨ B' = -B)) ∧
    ∃! AB : ℕ × ℕ, 0 < AB.1 ∧ 0 < AB.2 ∧ 4 * p = AB.1 ^ 2 + 27 * AB.2 ^ 2 := by
  obtain ⟨A, B, hAB⟩ := exists_four_mul_prime_eq_sq_add_twenty_seven_sq hp hp3
  refine ⟨⟨A, B, hAB, fun A' B' hA'B' ↦
    four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp hAB hA'B'⟩, ?_⟩
  obtain ⟨hA0, hB0⟩ := ne_zero_of_four_mul_prime_eq_sq_add_twenty_seven_sq hp hAB
  have hnat : 4 * p = A.natAbs ^ 2 + 27 * B.natAbs ^ 2 := by
    have hz : (4 * (p : ℤ)) = (A.natAbs : ℤ) ^ 2 + 27 * (B.natAbs : ℤ) ^ 2 := by
      simpa [sq, Int.natAbs_mul_self'] using hAB
    exact_mod_cast hz
  refine ⟨(A.natAbs, B.natAbs), ⟨Int.natAbs_pos.mpr hA0, Int.natAbs_pos.mpr hB0, hnat⟩, ?_⟩
  rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
  have huv_int : 4 * (p : ℤ) = (u : ℤ) ^ 2 + 27 * (v : ℤ) ^ 2 := by
    exact_mod_cast huv
  have hpos_int : 4 * (p : ℤ) = (A.natAbs : ℤ) ^ 2 + 27 * (B.natAbs : ℤ) ^ 2 := by
    exact_mod_cast hnat
  obtain ⟨hu_eq, hv_eq⟩ :=
    four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign hp hpos_int huv_int
  exact Prod.ext (by omega) (by omega)

/-- Concrete verification at `p = 61`: `4 · 61 = 1² + 27 · 3²`, and every integer solution `(A, B)`
to `4 · 61 = A² + 27B²` satisfies `A = ±1` and `B = ±3`. -/
theorem example_sixty_one_four_mul_representation :
    4 * (61 : ℤ) = 1 ^ 2 + 27 * 3 ^ 2 ∧
      ∀ A B : ℤ, 4 * (61 : ℤ) = A ^ 2 + 27 * B ^ 2 →
        (A = 1 ∨ A = -1) ∧ (B = 3 ∨ B = -3) := by
  refine ⟨by norm_num, fun A B hAB ↦ ?_⟩
  exact four_mul_prime_eq_sq_add_twenty_seven_sq_unique_up_to_sign
    (by decide : Nat.Prime 61) (by norm_num : 4 * (61 : ℤ) = 1 ^ 2 + 27 * 3 ^ 2) hAB

end Papers.arxiv_2410_21646

end
