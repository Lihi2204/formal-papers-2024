module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A review of Pythagorean
   triples from both classical and modern viewpoints", arXiv:2403.17966 (v1),
   https://arxiv.org/abs/2403.17966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.PythagoreanTriples
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Classical, Galois-Cohomological, and Recursive Aspects of Pythagorean Triples

This module formalizes the classical parametrization, Hilbert's Theorem 90 derivation,
Fibonacci/odd-square and Stifel recursive generators, and Gaussian-integer Pythagorean pairs
from Ali Taghavi's survey *A review of Pythagorean triples from both classical and modern
viewpoints* (`arXiv:2403.17966v1`). All results are proved under standard Lean axioms.

## Main Definitions and Theorems

* `pythagoreanTriple_iff`, `pythagoreanTriple_scale`, `IsPrimitivePT`, `euclidTriple`,
  `euclidTriple_isPrimitivePT`, and `exists_euclid_of_isPrimitivePT`: the Pythagorean equation,
  scaling, primitivity, and Euclid's parametrization.
* `hilbert90_cyclic`, `hilbert90_h1_trivial`, `GaussianRat`, `gaussianRat_isGalois`,
  `gaussianRat_galois_cyclic`, and `euclid_parametrization_of_hilbert90`: Hilbert's Theorem 90
  and its derivation of Euclid's parametrization via `ℚ ⊂ ℚ(i)`.
* `sum_odd_eq_sq`, `oddSquareTriple`, `fibonacciTriple`, and `stifelTriple`: recursive and
  continued-fraction generators of Pythagorean triples.
* `IsPythagoreanPair`, `gaussianInt_sq_isPythagoreanPair`, and
  `gaussianInt_mul_pow_two_pow_isPythagoreanPair`: Gaussian integer Pythagorean pairs.
-/

public section

namespace Papers.arxiv_2403_17966

/-! ### Classical Pythagorean Triples and Euclid's Formula -/

section Classical

/-- The Pythagorean Diophantine equation `a ^ 2 + b ^ 2 = c ^ 2`. -/
theorem pythagoreanTriple_iff (a b c : ℤ) :
    PythagoreanTriple a b c ↔ a ^ 2 + b ^ 2 = c ^ 2 := by
  simp [PythagoreanTriple, sq]

/-- Scaling any Pythagorean triple `(a, b, c)` by an integer `k` yields a Pythagorean triple. -/
theorem pythagoreanTriple_scale {a b c : ℤ} (h : PythagoreanTriple a b c) (k : ℤ) :
    PythagoreanTriple (k * a) (k * b) (k * c) :=
  h.mul k

/-- A primitive Pythagorean triple is a Pythagorean triple `(a, b, c)` whose entries are
pairwise coprime (`gcd(a, b) = gcd(a, c) = gcd(b, c) = 1`). -/
@[expose] def IsPrimitivePT (a b c : ℤ) : Prop :=
  PythagoreanTriple a b c ∧ Int.gcd a b = 1 ∧ Int.gcd a c = 1 ∧ Int.gcd b c = 1

/-- Definitional unfolding of `IsPrimitivePT`. -/
theorem isPrimitivePT_def :
    IsPrimitivePT = fun a b c ↦
      PythagoreanTriple a b c ∧ Int.gcd a b = 1 ∧ Int.gcd a c = 1 ∧ Int.gcd b c = 1 :=
  rfl

private theorem eq_one_of_forall_prime_not_dvd {n : ℕ} (h : ∀ p : ℕ, p.Prime → ¬ p ∣ n) :
    n = 1 := by
  by_contra hn
  exact h n.minFac (Nat.minFac_prime hn) (Nat.minFac_dvd n)

private theorem gcd_eq_one_of_sq_add_sq {x y z : ℤ} (h : x ^ 2 + y ^ 2 = z ^ 2)
    (hxy : Int.gcd x y = 1) : Int.gcd x z = 1 := by
  refine eq_one_of_forall_prime_not_dvd fun p hp hdp ↦ ?_
  have hpx : (p : ℤ) ∣ x := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_left _ _))
  have hpz : (p : ℤ) ∣ z := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_right _ _))
  have hpy2 : (p : ℤ) ∣ y ^ 2 := by
    have heq : y ^ 2 = z ^ 2 - x ^ 2 := by linear_combination h
    rw [heq]
    exact dvd_sub (dvd_pow hpz two_ne_zero) (dvd_pow hpx two_ne_zero)
  have hpy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp hpy2
  have hpdvd : p ∣ Int.gcd x y :=
    Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpx) (Int.ofNat_dvd_left.mp hpy)
  rw [hxy] at hpdvd
  exact hp.not_dvd_one hpdvd

/-- A Pythagorean triple is primitive if and only if its two legs are coprime. -/
@[simp, grind =]
theorem isPrimitivePT_iff (a b c : ℤ) :
    IsPrimitivePT a b c ↔ PythagoreanTriple a b c ∧ Int.gcd a b = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨hpt, hab⟩ ↦ ?_⟩
  have hsq : a ^ 2 + b ^ 2 = c ^ 2 := (pythagoreanTriple_iff a b c).mp hpt
  have hac : Int.gcd a c = 1 := gcd_eq_one_of_sq_add_sq hsq hab
  have hbc : Int.gcd b c = 1 :=
    gcd_eq_one_of_sq_add_sq (by rw [add_comm]; exact hsq) (by rwa [Int.gcd_comm])
  exact ⟨hpt, hab, hac, hbc⟩

/-- Euclid's parametrization `(r ^ 2 - s ^ 2, 2 * r * s, r ^ 2 + s ^ 2)`. -/
@[expose] def euclidTriple (r s : ℤ) : ℤ × ℤ × ℤ :=
  (r ^ 2 - s ^ 2, 2 * r * s, r ^ 2 + s ^ 2)

/-- Definitional formula for `euclidTriple`. -/
theorem euclidTriple_def :
    euclidTriple = fun r s ↦ (r ^ 2 - s ^ 2, 2 * r * s, r ^ 2 + s ^ 2) :=
  rfl

/-- Evaluation of `euclidTriple`. -/
@[simp, grind =]
theorem euclidTriple_apply (r s : ℤ) :
    euclidTriple r s = (r ^ 2 - s ^ 2, 2 * r * s, r ^ 2 + s ^ 2) :=
  rfl

/-- Euclid's formula always produces a Pythagorean triple. -/
theorem euclidTriple_pythagoreanTriple (r s : ℤ) :
    PythagoreanTriple (euclidTriple r s).1 (euclidTriple r s).2.1 (euclidTriple r s).2.2 := by
  simp only [euclidTriple_apply, pythagoreanTriple_iff]
  ring

/-- For coprime integers `r, s` of opposite parity, Euclid's formula yields a primitive
Pythagorean triple. -/
theorem euclidTriple_isPrimitivePT {r s : ℤ} (hcop : Int.gcd r s = 1)
    (hpar : r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0) :
    IsPrimitivePT (euclidTriple r s).1 (euclidTriple r s).2.1 (euclidTriple r s).2.2 := by
  rw [euclidTriple_apply, isPrimitivePT_iff]
  exact PythagoreanTriple.coprime_classification.mpr
    ⟨r, s, Or.inl ⟨rfl, rfl⟩, Or.inl rfl, hcop, hpar⟩

/-- Every primitive Pythagorean triple `(a, b, c)` with positive hypotenuse `c > 0` equals
`(r ^ 2 - s ^ 2, 2 * r * s, r ^ 2 + s ^ 2)` up to swapping the legs `a` and `b`, for coprime
integers `r, s` of opposite parity. -/
theorem exists_euclid_of_isPrimitivePT {a b c : ℤ} (h : IsPrimitivePT a b c) (hc : 0 < c) :
    ∃ r s : ℤ, Int.gcd r s = 1 ∧ (r % 2 = 0 ∧ s % 2 = 1 ∨ r % 2 = 1 ∧ s % 2 = 0) ∧
      ((a, b, c) = euclidTriple r s ∨ (b, a, c) = euclidTriple r s) := by
  obtain ⟨r, s, hab, hc_eq, hcop, hpar⟩ :=
    PythagoreanTriple.coprime_classification.mp ((isPrimitivePT_iff a b c).mp h)
  have hc_pos : c = r ^ 2 + s ^ 2 := by
    rcases hc_eq with h1 | h2
    · exact h1
    · exfalso
      have : 0 ≤ r ^ 2 + s ^ 2 := by positivity
      linarith
  refine ⟨r, s, hcop, hpar, ?_⟩
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    simp [euclidTriple_apply, ha, hb, hc_pos]
  · right
    simp [euclidTriple_apply, ha, hb, hc_pos]

end Classical

/-! ### Hilbert's Theorem 90 and Derivation of Euclid's Formula -/

section Hilbert90

/-- **Hilbert's Theorem 90 (cyclic Galois case)**: if `L / K` is a finite cyclic Galois extension
with Galois group generated by `σ`, and `a ∈ L` has relative norm `N_{L/K}(a) = 1`, then there
exists a nonzero `b ∈ L` such that `a = σ(b) / b`. -/
theorem hilbert90_cyclic {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] {σ : Gal(L/K)} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {a : L} (ha : Algebra.norm K a = 1) :
    ∃ b : L, b ≠ 0 ∧ a = σ b / b := by
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ ha
  refine ⟨(y⁻¹ : Lˣ).1, Units.ne_zero _, ?_⟩
  rw [← hy, Units.val_inv_eq_inv_val, map_inv₀, inv_div_inv]

/-- **Cohomological Hilbert's Theorem 90**: for any finite field extension `L / K`, the first
Galois cohomology group `H¹(Aut_K(L), Lˣ)` is trivial (unique `0` element). -/
noncomputable abbrev hilbert90_h1_trivial (K L : Type) [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] :
    Unique (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
  inferInstance

/-- Subsingleton statement for `H¹(Aut_K(L), Lˣ)`. -/
theorem hilbert90_h1_subsingleton (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    Subsingleton (groupCohomology.H1 (Rep.ofAlgebraAutOnUnits K L)) :=
  inferInstance

/-- The quadratic field extension `ℚ(i) = ℚ[X]/(X^2 + 1)`, modeled via
`QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussianRat : Type :=
  QuadraticAlgebra ℚ (-1) 0

private theorem not_isSquare_neg_one_rat : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r, hr⟩
  nlinarith [sq_nonneg r]

local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨not_isSquare_neg_one_rat⟩

/-- The imaginary unit `i` in `GaussianRat`. -/
@[expose] def gaussianRatI : GaussianRat :=
  QuadraticAlgebra.omega

/-- Definitional characterization of `gaussianRatI`. -/
theorem gaussianRatI_def : gaussianRatI = QuadraticAlgebra.omega :=
  rfl

/-- `i ^ 2 = -1` in `GaussianRat`. -/
@[simp, grind =]
theorem gaussianRatI_sq : gaussianRatI ^ 2 = -1 := by
  rw [sq, gaussianRatI_def, QuadraticAlgebra.omega_mul_omega_eq_mk]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- Conjugation automorphism `σ(x + y i) = x - y i` on `GaussianRat`. -/
@[expose] def gaussianRatConj : GaussianRat ≃ₐ[ℚ] GaussianRat :=
  QuadraticAlgebra.starAlgEquiv

/-- Definitional characterization of `gaussianRatConj`. -/
theorem gaussianRatConj_def : gaussianRatConj = QuadraticAlgebra.starAlgEquiv :=
  rfl

/-- Conjugation sends `i` to `-i`. -/
@[simp, grind =]
theorem gaussianRatConj_gaussianRatI : gaussianRatConj gaussianRatI = -gaussianRatI := by
  ext <;> simp [gaussianRatConj_def, gaussianRatI_def]

/-- Evaluation of `gaussianRatConj` on `x + y i`. -/
theorem gaussianRatConj_apply (x y : ℚ) :
    gaussianRatConj (algebraMap ℚ GaussianRat x + algebraMap ℚ GaussianRat y * gaussianRatI) =
      algebraMap ℚ GaussianRat x - algebraMap ℚ GaussianRat y * gaussianRatI := by
  ext <;> simp [gaussianRatConj_def, gaussianRatI_def]

/-- Relative norm `N_{ℚ(i)/ℚ}(x + y i) = x ^ 2 + y ^ 2`. -/
theorem norm_gaussianRat_apply (x y : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ GaussianRat x + algebraMap ℚ GaussianRat y * gaussianRatI) =
      x ^ 2 + y ^ 2 := by
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def]
  simp [gaussianRatI_def]
  ring

private theorem mul_gaussianRat_re (x y : ℚ) (z : GaussianRat) :
    ((algebraMap ℚ GaussianRat x + algebraMap ℚ GaussianRat y * gaussianRatI) * z).re =
      x * z.re - y * z.im := by
  simp [gaussianRatI_def]
  ring

private theorem mul_gaussianRat_im (x y : ℚ) (z : GaussianRat) :
    ((algebraMap ℚ GaussianRat x + algebraMap ℚ GaussianRat y * gaussianRatI) * z).im =
      x * z.im + y * z.re := by
  simp [gaussianRatI_def]

private theorem gaussianRatConj_mul_self : gaussianRatConj * gaussianRatConj = 1 := by
  apply AlgEquiv.ext
  intro z
  ext <;> simp [gaussianRatConj_def]

private theorem gaussianRatConj_ne_one : gaussianRatConj ≠ 1 := by
  intro h
  have him := congrArg (fun f : GaussianRat ≃ₐ[ℚ] GaussianRat ↦ (f gaussianRatI).im) h
  simp [gaussianRatConj_def, gaussianRatI_def] at him
  norm_num at him

private theorem mem_one_or_conj_of_mem_zpowers (g : Subgroup.zpowers gaussianRatConj) :
    g.1 = 1 ∨ g.1 = gaussianRatConj := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
  rw [← hk]
  have hsq : gaussianRatConj ^ (2 : ℤ) = 1 := by
    rw [zpow_two]
    exact gaussianRatConj_mul_self
  rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
  · left
    obtain ⟨m, rfl⟩ := Int.dvd_of_emod_eq_zero hk0
    rw [zpow_mul, hsq, one_zpow]
  · right
    have hk_eq : k = 2 * (k / 2) + 1 := by
      linarith [Int.mul_ediv_add_emod k 2]
    rw [hk_eq, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]

/-- The quadratic extension `ℚ(i) / ℚ` is Galois. -/
theorem gaussianRat_isGalois : IsGalois ℚ GaussianRat := by
  classical
  let G : Subgroup Gal(GaussianRat/ℚ) := Subgroup.zpowers gaussianRatConj
  have hG_fin : Finite G := by
    refine Finite.of_injective (fun g : G ↦ decide (g.1 = gaussianRatConj)) ?_
    intro g₁ g₂ h
    have h1 := mem_one_or_conj_of_mem_zpowers g₁
    have h2 := mem_one_or_conj_of_mem_zpowers g₂
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · exfalso
      simp only [h1, h2, gaussianRatConj_ne_one.symm, decide_false, decide_true,
        Bool.false_eq_true] at h
    · exfalso
      simp only [h1, h2, gaussianRatConj_ne_one.symm, decide_true, decide_false,
        Bool.true_eq_false] at h
    · exact Subtype.ext (h1.trans h2.symm)
  have hG_gal : IsGaloisGroup G ℚ GaussianRat :=
    { faithful := ⟨fun h ↦ Subtype.ext (AlgEquiv.ext fun z ↦ h z)⟩
      commutes := ⟨fun g r a ↦ by
        simp only [Subgroup.smul_def, AlgEquiv.smul_def, Algebra.smul_def, map_mul,
          AlgEquiv.commutes]⟩
      isInvariant := ⟨fun z hz ↦ by
        refine ⟨z.re, ?_⟩
        have hconj := congrArg QuadraticAlgebra.im
          (hz ⟨gaussianRatConj, Subgroup.mem_zpowers gaussianRatConj⟩)
        simp only [Subgroup.smul_def, AlgEquiv.smul_def, gaussianRatConj_def,
          QuadraticAlgebra.starAlgEquiv_apply, QuadraticAlgebra.im_star] at hconj
        have hzim : z.im = 0 := by linarith
        ext <;> simp [hzim]⟩ }
  exact IsGaloisGroup.isGalois G ℚ GaussianRat

/-- The Galois group `Gal(ℚ(i)/ℚ)` has order `2`, is cyclic, and is generated by conjugation. -/
theorem gaussianRat_galois_cyclic :
    Nat.card Gal(GaussianRat/ℚ) = 2 ∧ IsCyclic Gal(GaussianRat/ℚ) ∧
      ∀ τ : Gal(GaussianRat/ℚ), τ ∈ Subgroup.zpowers gaussianRatConj := by
  have hfin : FiniteDimensional ℚ GaussianRat :=
    Module.finite_of_finrank_eq_succ (QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0)
  have hgal : IsGalois ℚ GaussianRat := gaussianRat_isGalois
  have hcard : Nat.card Gal(GaussianRat/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, QuadraticAlgebra.finrank_eq_two]
  have hcyc : IsCyclic Gal(GaussianRat/ℚ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact isCyclic_of_prime_card hcard
  have hord_dvd : orderOf gaussianRatConj ∣ 2 := by
    rw [← hcard]
    exact orderOf_dvd_natCard gaussianRatConj
  have hord_ne : orderOf gaussianRatConj ≠ 1 := by
    rw [ne_eq, orderOf_eq_one_iff]
    exact gaussianRatConj_ne_one
  have hord_pos : 0 < orderOf gaussianRatConj := orderOf_pos gaussianRatConj
  have hord : orderOf gaussianRatConj = 2 := by
    have hle := Nat.le_of_dvd (by decide) hord_dvd
    omega
  have htop : Subgroup.zpowers gaussianRatConj = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ ?_
    rw [Nat.card_zpowers, hord, hcard]
  exact ⟨hcard, hcyc, fun τ ↦ htop ▸ Subgroup.mem_top τ⟩

private theorem clear_denom_coprime (u v : ℚ) (huv : u ≠ 0 ∨ v ≠ 0) :
    ∃ (c d : ℤ) (q : ℚ), q ≠ 0 ∧ Int.gcd c d = 1 ∧ (c ≠ 0 ∨ d ≠ 0) ∧
      u = q * (c : ℚ) ∧ v = q * (d : ℚ) := by
  let m : ℕ := u.den * v.den
  have hm_pos : 0 < m := Nat.mul_pos u.pos v.pos
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let c₀ : ℤ := u.num * (v.den : ℤ)
  let d₀ : ℤ := v.num * (u.den : ℤ)
  have hc₀ : (c₀ : ℚ) = (m : ℚ) * u := by
    simp only [c₀, m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_comm (u.den : ℚ), mul_assoc, mul_comm (u.den : ℚ) u, Rat.mul_den_eq_num, mul_comm]
  have hd₀ : (d₀ : ℚ) = (m : ℚ) * v := by
    simp only [d₀, m, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [mul_assoc, mul_comm (v.den : ℚ) v, Rat.mul_den_eq_num, mul_comm]
  have hcd₀ : c₀ ≠ 0 ∨ d₀ ≠ 0 := by
    rcases huv with hu | hv
    · left
      intro h
      apply mul_ne_zero hm_ne hu
      rw [← hc₀, h, Int.cast_zero]
    · right
      intro h
      apply mul_ne_zero hm_ne hv
      rw [← hd₀, h, Int.cast_zero]
  let g : ℕ := Int.gcd c₀ d₀
  have hg_pos : 0 < g := by
    rcases hcd₀ with hc | hd
    · exact Nat.pos_of_ne_zero (fun h ↦ hc (Int.gcd_eq_zero_iff.mp h).1)
    · exact Nat.pos_of_ne_zero (fun h ↦ hd (Int.gcd_eq_zero_iff.mp h).2)
  have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  refine ⟨c₀ / (g : ℤ), d₀ / (g : ℤ), (g : ℚ) / (m : ℚ), div_ne_zero hg_ne hm_ne,
    Int.gcd_div_gcd_div_gcd hg_pos, ?_, ?_, ?_⟩
  · rcases hcd₀ with hc | hd
    · left
      intro h
      apply hc
      have hmul := Int.mul_ediv_cancel' (Int.gcd_dvd_left c₀ d₀)
      rw [← hmul, h, mul_zero]
    · right
      intro h
      apply hd
      have hmul := Int.mul_ediv_cancel' (Int.gcd_dvd_right c₀ d₀)
      rw [← hmul, h, mul_zero]
  · have hmul : (g : ℤ) * (c₀ / (g : ℤ)) = c₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_left c₀ d₀)
    have hmulq : ((g : ℚ) * ((c₀ / (g : ℤ) : ℤ) : ℚ)) = (c₀ : ℚ) := by
      exact_mod_cast hmul
    rw [hc₀] at hmulq
    field_simp [hm_ne] at hmulq ⊢
    linarith
  · have hmul : (g : ℤ) * (d₀ / (g : ℤ)) = d₀ := Int.mul_ediv_cancel' (Int.gcd_dvd_right c₀ d₀)
    have hmulq : ((g : ℚ) * ((d₀ / (g : ℤ) : ℤ) : ℚ)) = (d₀ : ℚ) := by
      exact_mod_cast hmul
    rw [hd₀] at hmulq
    field_simp [hm_ne] at hmulq ⊢
    linarith

private theorem eq_of_mul_eq_mul_of_coprime {a b c d : ℤ} (hb : 0 < b) (hd : 0 < d)
    (hab : Int.gcd a b = 1) (hcd : Int.gcd c d = 1) (heq : a * d = c * b) :
    a = c ∧ b = d := by
  have hb_dvd_d : b ∣ d := by
    have h1 : b ∣ c * b := dvd_mul_left b c
    rw [← heq] at h1
    exact IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hab).symm h1
  have hd_dvd_b : d ∣ b := by
    have h1 : d ∣ a * d := dvd_mul_left d a
    rw [heq] at h1
    exact IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hcd).symm h1
  have hbd : b = d := Int.dvd_antisymm hb.le hd.le hb_dvd_d hd_dvd_b
  subst hbd
  exact ⟨mul_right_cancel₀ hb.ne' heq, rfl⟩

/-- **Derivation of Euclid's parametrization from Hilbert's Theorem 90**:
1. Every rational point `(x, y)` on the unit circle `x ^ 2 + y ^ 2 = 1` arises via Hilbert's
   Theorem 90 on `ℚ ⊂ ℚ(i)` from coprime integers `c, d` (not both zero) as
   `x = (c ^ 2 - d ^ 2) / (c ^ 2 + d ^ 2)` and `y = (-2 * c * d) / (c ^ 2 + d ^ 2)`.
2. Consequently, every primitive Pythagorean triple `(u, v, w)` with `0 < w` equals
   `euclidTriple r s` up to swapping `u` and `v` for coprime integers `r, s`. -/
theorem euclid_parametrization_of_hilbert90 :
    (∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 →
      ∃ c d : ℤ, Int.gcd c d = 1 ∧ (c ≠ 0 ∨ d ≠ 0) ∧
        x = ((c : ℚ) ^ 2 - (d : ℚ) ^ 2) / ((c : ℚ) ^ 2 + (d : ℚ) ^ 2) ∧
        y = (-2 * (c : ℚ) * (d : ℚ)) / ((c : ℚ) ^ 2 + (d : ℚ) ^ 2)) ∧
    (∀ u v w : ℤ, IsPrimitivePT u v w → 0 < w →
      ∃ r s : ℤ, Int.gcd r s = 1 ∧
        ((u, v, w) = euclidTriple r s ∨ (v, u, w) = euclidTriple r s)) := by
  have hcircle : ∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 →
      ∃ c d : ℤ, Int.gcd c d = 1 ∧ (c ≠ 0 ∨ d ≠ 0) ∧
        x = ((c : ℚ) ^ 2 - (d : ℚ) ^ 2) / ((c : ℚ) ^ 2 + (d : ℚ) ^ 2) ∧
        y = (-2 * (c : ℚ) * (d : ℚ)) / ((c : ℚ) ^ 2 + (d : ℚ) ^ 2) := by
    intro x y hxy
    have hfin : FiniteDimensional ℚ GaussianRat :=
      Module.finite_of_finrank_eq_succ (QuadraticAlgebra.finrank_eq_two (-1 : ℚ) 0)
    have hgal : IsGalois ℚ GaussianRat := gaussianRat_isGalois
    obtain ⟨_, hcyc, hgen⟩ := gaussianRat_galois_cyclic
    let α : GaussianRat := algebraMap ℚ GaussianRat x + algebraMap ℚ GaussianRat y * gaussianRatI
    have hnorm : Algebra.norm ℚ α = 1 := by
      simp only [α, norm_gaussianRat_apply, hxy]
    obtain ⟨β, hβ_ne, hα_eq⟩ := hilbert90_cyclic hgen hnorm
    have hβ_parts : β.re ≠ 0 ∨ β.im ≠ 0 := by
      by_contra h
      push Not at h
      apply hβ_ne
      ext <;> simp [h.1, h.2]
    obtain ⟨c, d, q, hq_ne, hcd_cop, hcd_ne, hre, him⟩ := clear_denom_coprime β.re β.im hβ_parts
    have hdenom : (c : ℚ) ^ 2 + (d : ℚ) ^ 2 ≠ 0 := by
      rcases hcd_ne with hc | hd
      · have : (0 : ℚ) < (c : ℚ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc)
        have : (0 : ℚ) ≤ (d : ℚ) ^ 2 := sq_nonneg _
        linarith
      · have : (0 : ℚ) < (d : ℚ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hd)
        have : (0 : ℚ) ≤ (c : ℚ) ^ 2 := sq_nonneg _
        linarith
    have hmul : α * β = gaussianRatConj β := (eq_div_iff hβ_ne).mp hα_eq
    have hre_eq : x * β.re - y * β.im = β.re := by
      have h := congrArg QuadraticAlgebra.re hmul
      rw [mul_gaussianRat_re] at h
      simpa [gaussianRatConj_def] using h
    have him_eq : x * β.im + y * β.re = -β.im := by
      have h := congrArg QuadraticAlgebra.im hmul
      rw [mul_gaussianRat_im] at h
      simpa [gaussianRatConj_def] using h
    rw [hre, him] at hre_eq him_eq
    have hre_c : x * (c : ℚ) - y * (d : ℚ) = (c : ℚ) :=
      mul_left_cancel₀ hq_ne (by linear_combination hre_eq)
    have him_c : x * (d : ℚ) + y * (c : ℚ) = -(d : ℚ) :=
      mul_left_cancel₀ hq_ne (by linear_combination him_eq)
    refine ⟨c, d, hcd_cop, hcd_ne, ?_, ?_⟩
    · rw [eq_div_iff hdenom]
      linear_combination (c : ℚ) * hre_c + (d : ℚ) * him_c
    · rw [eq_div_iff hdenom]
      linear_combination -(d : ℚ) * hre_c + (c : ℚ) * him_c
  refine ⟨hcircle, fun u v w hprim hw ↦ ?_⟩
  obtain ⟨hpt, _, huw_cop, hvw_cop⟩ := hprim
  have hw_ne : (w : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw.ne'
  have hunit : ((u : ℚ) / (w : ℚ)) ^ 2 + ((v : ℚ) / (w : ℚ)) ^ 2 = 1 := by
    have hsq : (u : ℚ) ^ 2 + (v : ℚ) ^ 2 = (w : ℚ) ^ 2 := by
      exact_mod_cast (pythagoreanTriple_iff u v w).mp hpt
    field_simp [hw_ne]
    exact hsq
  obtain ⟨r, d, hrd_cop, hrd_ne, hx_eq, hy_eq⟩ :=
    hcircle ((u : ℚ) / (w : ℚ)) ((v : ℚ) / (w : ℚ)) hunit
  let s : ℤ := -d
  have hrs_cop : Int.gcd r s = 1 := by simpa [s, Int.gcd] using hrd_cop
  have hrs_pos : 0 < r ^ 2 + s ^ 2 := by
    rcases hrd_ne with hr | hd
    · have : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      have : 0 ≤ s ^ 2 := sq_nonneg s
      linarith
    · have : 0 < s ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hd)
      have : 0 ≤ r ^ 2 := sq_nonneg r
      linarith
  have hden_q : (r : ℚ) ^ 2 + (s : ℚ) ^ 2 ≠ 0 := by
    have : (0 : ℚ) < (r : ℚ) ^ 2 + (s : ℚ) ^ 2 := by exact_mod_cast hrs_pos
    linarith
  have hu_cross : u * (r ^ 2 + s ^ 2) = (r ^ 2 - s ^ 2) * w := by
    have hq : (u : ℚ) * ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) = ((r : ℚ) ^ 2 - (s : ℚ) ^ 2) * (w : ℚ) := by
      have hx' : (u : ℚ) / (w : ℚ) = ((r : ℚ) ^ 2 - (s : ℚ) ^ 2) / ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) := by
        simpa [s] using hx_eq
      field_simp [hw_ne, hden_q] at hx'
      linarith
    exact_mod_cast hq
  have hv_cross : v * (r ^ 2 + s ^ 2) = (2 * r * s) * w := by
    have hq : (v : ℚ) * ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) = (2 * (r : ℚ) * (s : ℚ)) * (w : ℚ) := by
      have hy' : (v : ℚ) / (w : ℚ) = (2 * (r : ℚ) * (s : ℚ)) / ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) := by
        convert hy_eq using 2 <;> simp [s]
      field_simp [hw_ne, hden_q] at hy'
      linarith
    exact_mod_cast hq
  rcases Int.emod_two_eq_zero_or_one r with hr2 | hr2 <;>
    rcases Int.emod_two_eq_zero_or_one s with hs2 | hs2
  · exfalso
    apply Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) _ _ hrs_cop
    · exact Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hr2)
    · exact Int.ofNat_dvd_left.mp (Int.dvd_of_emod_eq_zero hs2)
  · have hprim_rs := euclidTriple_isPrimitivePT hrs_cop (Or.inl ⟨hr2, hs2⟩)
    simp only [euclidTriple_apply] at hprim_rs
    obtain ⟨hu_eq, hw_eq⟩ := eq_of_mul_eq_mul_of_coprime hw hrs_pos huw_cop hprim_rs.2.2.1 hu_cross
    obtain ⟨hv_eq, _⟩ := eq_of_mul_eq_mul_of_coprime hw hrs_pos hvw_cop hprim_rs.2.2.2 hv_cross
    exact ⟨r, s, hrs_cop, Or.inl (by simp [euclidTriple_apply, hu_eq, hv_eq, hw_eq])⟩
  · have hprim_rs := euclidTriple_isPrimitivePT hrs_cop (Or.inr ⟨hr2, hs2⟩)
    simp only [euclidTriple_apply] at hprim_rs
    obtain ⟨hu_eq, hw_eq⟩ := eq_of_mul_eq_mul_of_coprime hw hrs_pos huw_cop hprim_rs.2.2.1 hu_cross
    obtain ⟨hv_eq, _⟩ := eq_of_mul_eq_mul_of_coprime hw hrs_pos hvw_cop hprim_rs.2.2.2 hv_cross
    exact ⟨r, s, hrs_cop, Or.inl (by simp [euclidTriple_apply, hu_eq, hv_eq, hw_eq])⟩
  · dsimp only [s] at *
    let r' : ℤ := (r + -d) / 2
    let s' : ℤ := (r - -d) / 2
    have hr'_mul : 2 * r' = r + -d := Int.mul_ediv_cancel' (by omega)
    have hs'_mul : 2 * s' = r - -d := Int.mul_ediv_cancel' (by omega)
    have hr_sum : r = r' + s' := by omega
    have hs_sub : -d = r' - s' := by omega
    have hr's'_cop : Int.gcd r' s' = 1 := by
      refine eq_one_of_forall_prime_not_dvd fun p hp hdp ↦ ?_
      have hpr' : (p : ℤ) ∣ r' := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_left _ _))
      have hps' : (p : ℤ) ∣ s' := Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_right _ _))
      have hpr : (p : ℤ) ∣ r := by rw [hr_sum]; exact dvd_add hpr' hps'
      have hps : (p : ℤ) ∣ -d := by rw [hs_sub]; exact dvd_sub hpr' hps'
      have hpdvd : p ∣ Int.gcd r (-d) :=
        Nat.dvd_gcd (Int.ofNat_dvd_left.mp hpr) (Int.ofNat_dvd_left.mp hps)
      rw [hrs_cop] at hpdvd
      exact hp.not_dvd_one hpdvd
    have hr's'_par : r' % 2 = 0 ∧ s' % 2 = 1 ∨ r' % 2 = 1 ∧ s' % 2 = 0 := by omega
    have hprim_rs' := euclidTriple_isPrimitivePT hr's'_cop hr's'_par
    simp only [euclidTriple_apply] at hprim_rs'
    have hid1 : 2 * (r' ^ 2 + s' ^ 2) = r ^ 2 + (-d) ^ 2 := by
      rw [hr_sum, hs_sub]; ring
    have hr's'_pos : 0 < r' ^ 2 + s' ^ 2 := by linarith
    have hu_cross' : u * (r' ^ 2 + s' ^ 2) = (2 * r' * s') * w := by
      have hid2 : 2 * (2 * r' * s') = r ^ 2 - (-d) ^ 2 := by
        rw [hr_sum, hs_sub]; ring
      rw [← hid1, ← hid2] at hu_cross
      have h2 : 2 * (u * (r' ^ 2 + s' ^ 2)) = 2 * ((2 * r' * s') * w) := by
        linear_combination hu_cross
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
    have hv_cross' : v * (r' ^ 2 + s' ^ 2) = (r' ^ 2 - s' ^ 2) * w := by
      have hid2 : 2 * (r' ^ 2 - s' ^ 2) = 2 * r * (-d) := by
        rw [hr_sum, hs_sub]; ring
      rw [← hid1, ← hid2] at hv_cross
      have h2 : 2 * (v * (r' ^ 2 + s' ^ 2)) = 2 * ((r' ^ 2 - s' ^ 2) * w) := by
        linear_combination hv_cross
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2
    obtain ⟨hu_eq, hw_eq⟩ :=
      eq_of_mul_eq_mul_of_coprime hw hr's'_pos huw_cop hprim_rs'.2.2.2 hu_cross'
    obtain ⟨hv_eq, _⟩ :=
      eq_of_mul_eq_mul_of_coprime hw hr's'_pos hvw_cop hprim_rs'.2.2.1 hv_cross'
    exact ⟨r', s', hr's'_cop, Or.inr (by simp [euclidTriple_apply, hu_eq, hv_eq, hw_eq])⟩

end Hilbert90

/-! ### Fibonacci, Odd-Square, and Stifel Recursive Generators -/

section RecursiveGenerators

/-- The sum of the first `n` positive odd integers equals `n ^ 2`. -/
theorem sum_odd_eq_sq (n : ℕ) : (∑ j ∈ Finset.range n, (2 * j + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- The odd-square Pythagorean triple `(2 * m + 1, 2 * m * (m + 1), 2 * m * (m + 1) + 1)`
generated from an odd square `a ^ 2 = (2 * m + 1) ^ 2`. -/
@[expose] def oddSquareTriple (m : ℤ) : ℤ × ℤ × ℤ :=
  (2 * m + 1, 2 * m * (m + 1), 2 * m * (m + 1) + 1)

/-- Definitional formula for `oddSquareTriple`. -/
theorem oddSquareTriple_def :
    oddSquareTriple = fun m ↦ (2 * m + 1, 2 * m * (m + 1), 2 * m * (m + 1) + 1) :=
  rfl

/-- Evaluation of `oddSquareTriple`. -/
@[simp, grind =]
theorem oddSquareTriple_apply (m : ℤ) :
    oddSquareTriple m = (2 * m + 1, 2 * m * (m + 1), 2 * m * (m + 1) + 1) :=
  rfl

/-- Every odd-square triple is a primitive Pythagorean triple. -/
theorem oddSquareTriple_isPrimitivePT (m : ℤ) :
    IsPrimitivePT (oddSquareTriple m).1 (oddSquareTriple m).2.1 (oddSquareTriple m).2.2 := by
  rw [oddSquareTriple_apply, isPrimitivePT_iff]
  refine ⟨by rw [pythagoreanTriple_iff]; ring, ?_⟩
  refine eq_one_of_forall_prime_not_dvd fun p hp hdp ↦ ?_
  have hp1 : (p : ℤ) ∣ 2 * m + 1 :=
    Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_left _ _))
  have hp2 : (p : ℤ) ∣ 2 * m * (m + 1) :=
    Int.ofNat_dvd_left.mpr (Nat.dvd_trans hdp (Nat.gcd_dvd_right _ _))
  have hpone : (p : ℤ) ∣ 1 := by
    have hid : (1 : ℤ) = (2 * m + 1) ^ 2 - 2 * (2 * m * (m + 1)) := by ring
    rw [hid]
    exact dvd_sub (dvd_pow hp1 two_ne_zero) (dvd_mul_of_dvd_right hp2 2)
  exact hp.not_dvd_one (Int.ofNat_dvd_left.mp hpone)

/-- The Fibonacci Pythagorean triple
`(F_n * F_{n + 3}, 2 * F_{n + 1} * F_{n + 2}, F_{n + 1} ^ 2 + F_{n + 2} ^ 2)`. -/
@[expose] def fibonacciTriple (n : ℕ) : ℤ × ℤ × ℤ :=
  ((Nat.fib n : ℤ) * Nat.fib (n + 3), 2 * (Nat.fib (n + 1) : ℤ) * Nat.fib (n + 2),
    (Nat.fib (n + 1) : ℤ) ^ 2 + (Nat.fib (n + 2) : ℤ) ^ 2)

/-- Definitional formula for `fibonacciTriple`. -/
theorem fibonacciTriple_def :
    fibonacciTriple = fun n ↦
      ((Nat.fib n : ℤ) * Nat.fib (n + 3), 2 * (Nat.fib (n + 1) : ℤ) * Nat.fib (n + 2),
        (Nat.fib (n + 1) : ℤ) ^ 2 + (Nat.fib (n + 2) : ℤ) ^ 2) :=
  rfl

/-- Evaluation of `fibonacciTriple`. -/
@[simp, grind =]
theorem fibonacciTriple_apply (n : ℕ) :
    fibonacciTriple n =
      ((Nat.fib n : ℤ) * Nat.fib (n + 3), 2 * (Nat.fib (n + 1) : ℤ) * Nat.fib (n + 2),
        (Nat.fib (n + 1) : ℤ) ^ 2 + (Nat.fib (n + 2) : ℤ) ^ 2) :=
  rfl

/-- `fibonacciTriple n` coincides with Euclid's triple at `(r, s) = (F_{n + 2}, F_{n + 1})`. -/
theorem fibonacciTriple_eq_euclidTriple (n : ℕ) :
    fibonacciTriple n = euclidTriple (Nat.fib (n + 2)) (Nat.fib (n + 1)) := by
  have hf2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := n)
  have hf3 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
    exact_mod_cast Nat.fib_add_two (n := n + 1)
  have hf0 : (Nat.fib n : ℤ) = (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) := by
    linarith
  simp only [fibonacciTriple_apply, euclidTriple_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hf0, hf3]
    ring
  · ring
  · ring

/-- Every Fibonacci triple is a Pythagorean triple. -/
theorem fibonacciTriple_pythagoreanTriple (n : ℕ) :
    PythagoreanTriple (fibonacciTriple n).1 (fibonacciTriple n).2.1 (fibonacciTriple n).2.2 := by
  rw [fibonacciTriple_eq_euclidTriple]
  exact euclidTriple_pythagoreanTriple _ _

/-- Stifel's Pythagorean triple `(2 * n + 1, 2 * n * (n + 1), 2 * n * (n + 1) + 1)` derived from
the mixed number `n + n / (2 * n + 1) = (2 * n * (n + 1)) / (2 * n + 1)`. -/
@[expose] def stifelTriple (n : ℕ) : ℤ × ℤ × ℤ :=
  (2 * (n : ℤ) + 1, 2 * (n : ℤ) * ((n : ℤ) + 1), 2 * (n : ℤ) * ((n : ℤ) + 1) + 1)

/-- Definitional formula for `stifelTriple`. -/
theorem stifelTriple_def :
    stifelTriple = fun n : ℕ ↦
      (2 * (n : ℤ) + 1, 2 * (n : ℤ) * ((n : ℤ) + 1), 2 * (n : ℤ) * ((n : ℤ) + 1) + 1) :=
  rfl

/-- Evaluation of `stifelTriple`. -/
@[simp, grind =]
theorem stifelTriple_apply (n : ℕ) :
    stifelTriple n =
      (2 * (n : ℤ) + 1, 2 * (n : ℤ) * ((n : ℤ) + 1), 2 * (n : ℤ) * ((n : ℤ) + 1) + 1) :=
  rfl

/-- Every Stifel triple is a primitive Pythagorean triple. -/
theorem stifelTriple_isPrimitivePT (n : ℕ) :
    IsPrimitivePT (stifelTriple n).1 (stifelTriple n).2.1 (stifelTriple n).2.2 :=
  oddSquareTriple_isPrimitivePT (n : ℤ)

/-- Stifel's mixed-number identity `n + n / (2 * n + 1) = b / a`. -/
theorem stifel_mixed_number_eq (n : ℕ) :
    (n : ℚ) + (n : ℚ) / (2 * (n : ℚ) + 1) =
      ((stifelTriple n).2.1 : ℚ) / ((stifelTriple n).1 : ℚ) := by
  have hne : (2 * (n : ℚ) + 1) ≠ 0 := by positivity
  simp only [stifelTriple_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    Int.cast_one]
  field_simp [hne]
  ring

end RecursiveGenerators

/-! ### Gaussian Integers and Pythagorean Pairs -/

section GaussianPairs

/-- A pair `(m, n)` of integers is a Pythagorean pair if `m ^ 2 + n ^ 2 = c ^ 2` for some
integer `c`. -/
@[expose] def IsPythagoreanPair (m n : ℤ) : Prop :=
  ∃ c : ℤ, m ^ 2 + n ^ 2 = c ^ 2

/-- Definitional unfolding of `IsPythagoreanPair`. -/
theorem isPythagoreanPair_def :
    IsPythagoreanPair = fun m n ↦ ∃ c : ℤ, m ^ 2 + n ^ 2 = c ^ 2 :=
  rfl

/-- Characterization of `IsPythagoreanPair`. -/
@[simp, grind =]
theorem isPythagoreanPair_iff (m n : ℤ) :
    IsPythagoreanPair m n ↔ ∃ c : ℤ, m ^ 2 + n ^ 2 = c ^ 2 :=
  Iff.rfl

/-- Squaring a Gaussian integer `z = m + n i` produces a Pythagorean pair
`((z ^ 2).re, (z ^ 2).im)`, recovering Euclid's parametrization. -/
theorem gaussianInt_sq_isPythagoreanPair (z : GaussianInt) :
    IsPythagoreanPair (z ^ 2).re (z ^ 2).im := by
  refine ⟨z.re ^ 2 + z.im ^ 2, ?_⟩
  simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

/-- For every integer `k` and every exponent `n ≥ 1`, the monomial `k * z ^ (2 ^ n)` maps the
Gaussian integers `ℤ[i]` into Pythagorean pairs. -/
theorem gaussianInt_mul_pow_two_pow_isPythagoreanPair (z : GaussianInt) (k : ℤ) (n : ℕ)
    (hn : 1 ≤ n) :
    IsPythagoreanPair ((k : GaussianInt) * z ^ (2 ^ n)).re
      ((k : GaussianInt) * z ^ (2 ^ n)).im := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  let w : GaussianInt := z ^ (2 ^ m)
  obtain ⟨c, hc⟩ := gaussianInt_sq_isPythagoreanPair w
  have hpow : z ^ (2 ^ (m + 1)) = w ^ 2 := by
    rw [pow_succ, pow_mul]
  refine ⟨k * c, ?_⟩
  rw [hpow]
  simp only [Zsqrtd.re_intCast, Zsqrtd.im_intCast, Zsqrtd.re_mul, Zsqrtd.im_mul, zero_mul,
    add_zero]
  linear_combination k ^ 2 * hc

end GaussianPairs

end Papers.arxiv_2403_17966
