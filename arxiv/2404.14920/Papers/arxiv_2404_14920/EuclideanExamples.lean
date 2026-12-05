module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thaynara Arielly de Lima, Andréia Borges
   Avelar, André Luiz Galdino, Mauricio Ayala-Rincón, "Formalizing Factorization on Euclidean
   Domains and Abstract Euclidean Algorithms", arXiv:2404.14920 (v1),
   https://arxiv.org/abs/2404.14920v1, DOI: https://doi.org/10.4204/EPTCS.402.5. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2404_14920.EuclideanRings
public import Papers.arxiv_2404_14920.UniqueFactorization

/-!
# Factorization on Euclidean Domains and Concrete Algorithms over $\mathbb{Z}$ and $\mathbb{Z}[i]$

This module establishes that every Euclidean domain is a unique factorization domain (and hence
every field is a unique factorization domain), parameterizes the abstract recursive Euclidean
greatest common divisor algorithm for the ring of integers $\mathbb{Z}$ and the ring of Gaussian
integers $\mathbb{Z}[i]$ (both as the subring of $\mathbb{C}$ with integer real and imaginary parts
and via the canonically isomorphic type `GaussianInt`), proves their admissibility and greatest
common divisor correctness, and verifies concrete non-degenerate evaluations on negative integers
and non-real Gaussian integers, under standard Lean axioms.

## Main declarations

* Unique factorization on Euclidean domains and fields:
  `isUniqueFactorizationDomain_of_isEuclideanDomain`, `field_isUniqueFactorizationDomain`.
* Euclidean norm, division-remainder, and greatest common divisor algorithm over $\mathbb{Z}$:
  `phiZ`, `phiZ_def`, `phiZ_apply`, `phiZ_pos`, `fPhiZ`, `fPhiZ_def`, `fPhiZ_zero_left`,
  `fPhiZ_snd_nonneg`, `fPhiZ_snd_lt`, `fPhiZ_div_add_rem`, `phiZ_isEuclideanPair`,
  `phiZ_and_fPhiZ_ok`, `euclidean_gcd_alg_correctness_in_Z`,
  `natAbs_euclideanGcdAlgorithm_int_eq_gcd`, `euclideanGcdAlgorithm_neg42_neg30_eq`,
  `natAbs_euclideanGcdAlgorithm_neg42_neg30`.
* Nearest-integer division with remainder on $\mathbb{Z}$:
  `divRemAppx`, `divRemAppx_def`, `divRemAppx_zero_left`, `div_rem_appx_two_mul_natAbs_le`,
  `div_rem_appx_correctness`, `div_rem_appx_abs_real_le`.
* Complex Gaussian integer subring $\mathbb{Z}[i] \subseteq \mathbb{C}$ and isomorphism with
  `GaussianInt`:
  `ziSet`, `ziSet_def`, `mem_ziSet_iff`, `ziSubring`, `coe_ziSubring`, `mem_ziSubring_iff`,
  `zi_is_ring`, `zi_is_integral_domain_w_one`, `gaussianIntRingEquivZi`,
  `coe_gaussianIntRingEquivZi_apply`, `gaussianIntRingEquivZi_symm_apply`.
* Computable specialization on `GaussianInt` and concrete non-degenerate Gaussian witnesses:
  `phiGaussianInt`, `phiGaussianInt_def`, `phiGaussianInt_apply`, `phiGaussianInt_pos`,
  `phiGaussianInt_is_multiplicative`, `fPhiGaussianInt`, `fPhiGaussianInt_def`,
  `fPhiGaussianInt_zero_left`, `phiGaussianInt_isEuclideanPair`,
  `phiGaussianInt_and_fPhiGaussianInt_ok`, `gaussianInt_isEuclideanDomain`,
  `gaussianInt_isUniqueFactorizationDomain`, `euclidean_gcd_alg_in_gaussianInt`,
  `isRingGcd_gaussianInt_example`, `euclideanGcdAlgorithm_gaussianInt_example_associates`,
  `euclideanGcdAlgorithm_gaussianInt_example_eq`.
* Euclidean norm, division-remainder, Euclidean domain, unique factorization, and greatest common
  divisor algorithm on `ziSubring`:
  `phiZi`, `phiZi_def`, `phiZi_apply`, `phiZi_pos`, `phiZi_eq_sq_add_sq`, `phiZi_coe_complex`,
  `phiZi_coe_real`, `phiZi_is_multiplicative`, `fPhiZi`, `fPhiZi_def`, `fPhiZi_zero_left`,
  `phiZi_isEuclideanPair`, `phiZi_and_fPhiZi_ok`, `zi_isEuclideanDomain`,
  `zi_isUniqueFactorizationDomain`, `euclidean_gcd_alg_in_Zi`,
  `euclideanGcdAlgorithm_zi_example_associates`.

## Source correspondence

* `PostProc_LSFA2023Eucl_Domains.tex`, Abstract / Section 1 (line 120) and Section 2.3 ("Euclidean
  Rings", Theorem 2.4 `\label{theo:Euclidean_ring_principal_ideal}`, part 2, lines 352–356):
  - Euclidean domains (and fields) are unique factorization domains:
    `isUniqueFactorizationDomain_of_isEuclideanDomain`, `field_isUniqueFactorizationDomain`.
  - $\mathbb{Z}[i]$ is a Euclidean domain and a unique factorization domain:
    `zi_isEuclideanDomain`, `zi_isUniqueFactorizationDomain`, `gaussianInt_isEuclideanDomain`,
    `gaussianInt_isUniqueFactorizationDomain`.
* `PostProc_LSFA2023Eucl_Domains.tex`, Section 3 ("Formalization of gcd Algorithm for Euclidean
  Domains"):
  - Specification 8 (`code:gcdCorrectnessZ`, lines 474–500):
    `phiZ`, `fPhiZ`, `phiZ_and_fPhiZ_ok`, `euclidean_gcd_alg_correctness_in_Z`, plus Mathlib
    `Int.gcd` bridge `natAbs_euclideanGcdAlgorithm_int_eq_gcd` and negative-integer witness
    `euclideanGcdAlgorithm_neg42_neg30_eq`.
  - Specification 9 (`code:gcdCorrectnessZi`, lines 503–566):
    `ziSet`, `ziSubring`, `zi_is_ring`, `zi_is_integral_domain_w_one`, `gaussianIntRingEquivZi`,
    `phiZi`, `phiZi_coe_complex`, `phiZi_is_multiplicative`, `divRemAppx`,
    `div_rem_appx_correctness`, `div_rem_appx_abs_real_le`, `fPhiZi`, `phiZi_and_fPhiZi_ok`,
    `euclidean_gcd_alg_in_Zi`, together with the isomorphic `GaussianInt` specialization and
    non-real Gaussian integer evaluation witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_14920

/-! ### Euclidean Domains Are Unique Factorization Domains -/

/-- Every Euclidean domain is a unique factorization domain. -/
theorem isUniqueFactorizationDomain_of_isEuclideanDomain {R : Type*} [CommRing R]
    (hR : IsEuclideanDomain R) : IsUniqueFactorizationDomain R := by
  have : IsDomain R := hR.isDomain
  have : IsPrincipalIdealRing R := isPrincipalIdealRing_of_isEuclideanRing hR.isEuclideanRing
  exact isUniqueFactorizationDomain_of_isPrincipalIdealRing R

/-- Every field is a unique factorization domain. -/
theorem field_isUniqueFactorizationDomain (F : Type*) [Field F] :
    IsUniqueFactorizationDomain F :=
  isUniqueFactorizationDomain_of_isEuclideanDomain (field_isEuclideanDomain F)

/-! ### Euclidean Algorithm Instantiation for the Ring of Integers $\mathbb{Z}$ -/

/-- Absolute-value Euclidean norm on nonzero integers `i : {x : ℤ // x ≠ 0}`. -/
def phiZ (i : {x : ℤ // x ≠ 0}) : ℕ :=
  i.1.natAbs

/-- Definitional unfolding of `phiZ`. -/
lemma phiZ_def (i : {x : ℤ // x ≠ 0}) : phiZ i = i.1.natAbs := by
  rfl

/-- Evaluation of `phiZ` as `Int.natAbs`. -/
@[simp, grind =]
theorem phiZ_apply (i : {x : ℤ // x ≠ 0}) : phiZ i = i.1.natAbs := by
  rfl

/-- `phiZ` takes strictly positive natural values on all nonzero integers. -/
theorem phiZ_pos (i : {x : ℤ // x ≠ 0}) : 0 < phiZ i :=
  Int.natAbs_pos.mpr i.2

/-- Euclidean division-remainder function on `ℤ` with nonnegative remainder strictly bounded by
`|j|`. -/
def fPhiZ (i : ℤ) (j : {x : ℤ // x ≠ 0}) : ℤ × ℤ :=
  (if 0 < j.1 then i / j.1 else -(i / -j.1), i % (j.1.natAbs : ℤ))

/-- Definitional unfolding of `fPhiZ`. -/
lemma fPhiZ_def (i : ℤ) (j : {x : ℤ // x ≠ 0}) :
    fPhiZ i j = (if 0 < j.1 then i / j.1 else -(i / -j.1), i % (j.1.natAbs : ℤ)) := by
  rfl

/-- `fPhiZ` maps `0` on the left to `(0, 0)`. -/
@[simp]
theorem fPhiZ_zero_left (j : {x : ℤ // x ≠ 0}) : fPhiZ 0 j = (0, 0) := by
  rw [fPhiZ_def]
  split_ifs <;> simp

/-- The remainder produced by `fPhiZ i j` is always nonnegative. -/
theorem fPhiZ_snd_nonneg (i : ℤ) (j : {x : ℤ // x ≠ 0}) : 0 ≤ (fPhiZ i j).2 := by
  rw [fPhiZ_def]
  exact Int.emod_nonneg i (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr j.2))

/-- The remainder produced by `fPhiZ i j` is strictly less than `(j.1.natAbs : ℤ)`. -/
theorem fPhiZ_snd_lt (i : ℤ) (j : {x : ℤ // x ≠ 0}) : (fPhiZ i j).2 < (j.1.natAbs : ℤ) := by
  rw [fPhiZ_def]
  exact Int.emod_lt_of_pos i (Nat.cast_pos.mpr (Int.natAbs_pos.mpr j.2))

/-- Division-with-remainder identity `i = (fPhiZ i j).1 * j + (fPhiZ i j).2` over `ℤ`. -/
theorem fPhiZ_div_add_rem (i : ℤ) (j : {x : ℤ // x ≠ 0}) :
    i = (fPhiZ i j).1 * j.1 + (fPhiZ i j).2 := by
  rw [fPhiZ_def]
  dsimp only
  split_ifs with hj
  · have hnat : (j.1.natAbs : ℤ) = j.1 := Int.natAbs_of_nonneg hj.le
    rw [hnat]
    exact (Int.ediv_mul_add_emod i j.1).symm
  · have hjneg : j.1 < 0 := lt_of_le_of_ne (not_lt.mp hj) j.2
    have hnat : (j.1.natAbs : ℤ) = -j.1 := by omega
    rw [hnat]
    have hdiv := Int.ediv_mul_add_emod i (-j.1)
    linarith

/-- `phiZ` is a valid Euclidean norm on `ℤ`. -/
theorem phiZ_isEuclideanPair : IsEuclideanPair phiZ := by
  rw [isEuclideanPair_iff]
  intro a b
  refine ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩
  · simp only [phiZ_apply, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right a.natAbs (Int.natAbs_pos.mpr (right_ne_zero_of_mul hab))
  · let j : {x : ℤ // x ≠ 0} := ⟨b, hb⟩
    refine ⟨(fPhiZ a j).1, (fPhiZ a j).2, fPhiZ_div_add_rem a j, ?_⟩
    rcases eq_or_ne (fPhiZ a j).2 0 with hr0 | hr0
    · exact Or.inl hr0
    · refine Or.inr ⟨hr0, ?_⟩
      simp only [phiZ_apply]
      have hnn := fPhiZ_snd_nonneg a j
      have hlt := fPhiZ_snd_lt a j
      have hj : j.1 = b := rfl
      rw [hj] at hlt
      omega

/-- Admissibility of the pair `(phiZ, fPhiZ)` for the abstract Euclidean algorithm on `ℤ`. -/
theorem phiZ_and_fPhiZ_ok : IsEuclideanFPhi phiZ fPhiZ := by
  rw [isEuclideanFPhi_iff]
  refine ⟨phiZ_isEuclideanPair, fun i j ↦ ⟨fun hi ↦ by simp [hi], fun _ ↦ ?_⟩⟩
  refine ⟨fPhiZ_div_add_rem i j, ?_⟩
  rcases eq_or_ne (fPhiZ i j).2 0 with hr0 | hr0
  · exact Or.inl hr0
  · refine Or.inr ⟨hr0, ?_⟩
    simp only [phiZ_apply]
    have hnn := fPhiZ_snd_nonneg i j
    have hlt := fPhiZ_snd_lt i j
    omega

/-- Correctness of the parameterized abstract Euclidean greatest common divisor algorithm on `ℤ`.
-/
theorem euclidean_gcd_alg_correctness_in_Z (i : ℤ) (j : {x : ℤ // x ≠ 0}) :
    IsRingGcd {x : ℤ | x = i ∨ x = j.1}
      (euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok i j) :=
  euclidean_gcd_alg_correctness phiZ fPhiZ phiZ_and_fPhiZ_ok i j

/-- The absolute value of `euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok i j` coincides with
`Int.gcd i j.1`. -/
theorem natAbs_euclideanGcdAlgorithm_int_eq_gcd (i : ℤ) (j : {x : ℤ // x ≠ 0}) :
    (euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok i j).1.natAbs = Int.gcd i j.1 := by
  let g := euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok i j
  have hg : IsRingGcd {x : ℤ | x = i ∨ x = j.1} g :=
    euclidean_gcd_alg_correctness_in_Z i j
  apply Nat.dvd_antisymm
  · have hgi : g.1 ∣ i := (hg.ringDivides (Or.inl rfl)).dvd
    have hgj : g.1 ∣ j.1 := (hg.ringDivides (Or.inr rfl)).dvd
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.dvd_coe_gcd hgi hgj)
  · have hd0 : (Int.gcd i j.1 : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.gcd_ne_zero_right j.2)
    have hgcd_dvd : ∀ a ∈ {x : ℤ | x = i ∨ x = j.1}, RingDivides (Int.gcd i j.1 : ℤ) a := by
      rintro a (ha | ha)
      · rw [ha]
        exact ringDivides_iff_ne_zero_and_dvd.mpr ⟨hd0, Int.gcd_dvd_left i j.1⟩
      · rw [ha]
        exact ringDivides_iff_ne_zero_and_dvd.mpr ⟨hd0, Int.gcd_dvd_right i j.1⟩
    have hdvd_g : (Int.gcd i j.1 : ℤ) ∣ g.1 := (hg.greatest ⟨_, hd0⟩ hgcd_dvd).dvd
    simpa using Int.natAbs_dvd_natAbs.mpr hdvd_g

/-- Concrete evaluation of `euclideanGcdAlgorithm` over `ℤ` on negative inputs `(-42, -30)`. -/
theorem euclideanGcdAlgorithm_neg42_neg30_eq :
    (euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok (-42) ⟨-30, by decide⟩).1 = 6 := by
  have h1 : euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok (-42) ⟨-30, by decide⟩ =
      euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok (-30) ⟨18, by decide⟩ := by
    rw [euclideanGcdAlgorithm_of_ge_of_rem_ne_zero phiZ fPhiZ phiZ_and_fPhiZ_ok
      (a := -42) (by decide) ⟨-30, by decide⟩ (by decide) (by decide)]
    rfl
  have h2 : euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok (-30) ⟨18, by decide⟩ =
      euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok 18 ⟨6, by decide⟩ := by
    rw [euclideanGcdAlgorithm_of_ge_of_rem_ne_zero phiZ fPhiZ phiZ_and_fPhiZ_ok
      (a := -30) (by decide) ⟨18, by decide⟩ (by decide) (by decide)]
    rfl
  have h3 : euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok 18 ⟨6, by decide⟩ =
      ⟨6, by decide⟩ :=
    euclideanGcdAlgorithm_of_ge_of_rem_eq_zero phiZ fPhiZ phiZ_and_fPhiZ_ok
      (a := 18) (by decide) ⟨6, by decide⟩ (by decide) (by decide)
  rw [h1, h2, h3]

/-- Concrete check that the Euclidean algorithm on `(-42, -30)` has absolute value `6`. -/
theorem natAbs_euclideanGcdAlgorithm_neg42_neg30 :
    (euclideanGcdAlgorithm phiZ fPhiZ phiZ_and_fPhiZ_ok (-42) ⟨-30, by decide⟩).1.natAbs = 6 := by
  rw [euclideanGcdAlgorithm_neg42_neg30_eq]
  rfl

/-! ### Nearest-Integer Division with Remainder on $\mathbb{Z}$ -/

/-- Nearest-integer Euclidean division on `ℤ`: for `a : ℤ` and `b : {x : ℤ // x ≠ 0}`, returns a
pair `(q, r)` satisfying `a = b * q + r` and `|r| ≤ |b| / 2`. -/
def divRemAppx (a : ℤ) (b : {x : ℤ // x ≠ 0}) : ℤ × ℤ :=
  let r : ℤ := a % (b.1.natAbs : ℤ)
  let q : ℤ := if 0 < b.1 then a / b.1 else -(a / -b.1)
  if r ≤ (b.1.natAbs : ℤ) / 2 then (q, r)
  else if 0 < b.1 then (q + 1, r - (b.1.natAbs : ℤ))
  else (q - 1, r - (b.1.natAbs : ℤ))

/-- Definitional unfolding of `divRemAppx`. -/
lemma divRemAppx_def (a : ℤ) (b : {x : ℤ // x ≠ 0}) :
    divRemAppx a b =
      let r : ℤ := a % (b.1.natAbs : ℤ)
      let q : ℤ := if 0 < b.1 then a / b.1 else -(a / -b.1)
      if r ≤ (b.1.natAbs : ℤ) / 2 then (q, r)
      else if 0 < b.1 then (q + 1, r - (b.1.natAbs : ℤ))
      else (q - 1, r - (b.1.natAbs : ℤ)) := by
  rfl

/-- `divRemAppx` maps `0` on the left to `(0, 0)`. -/
@[simp]
theorem divRemAppx_zero_left (b : {x : ℤ // x ≠ 0}) : divRemAppx 0 b = (0, 0) := by
  rw [divRemAppx_def]
  dsimp only
  have hbpos : (0 : ℤ) ≤ (b.1.natAbs : ℤ) / 2 := by positivity
  have hq : (if 0 < b.1 then (0 : ℤ) / b.1 else -((0 : ℤ) / -b.1)) = 0 := by
    split_ifs <;> simp
  rw [Int.zero_emod, hq]
  split_ifs
  rfl

/-- Exact integer bound `2 * |r| ≤ |b|` for the remainder of `divRemAppx a b`. -/
theorem div_rem_appx_two_mul_natAbs_le (a : ℤ) (b : {x : ℤ // x ≠ 0}) :
    2 * (divRemAppx a b).2.natAbs ≤ b.1.natAbs := by
  rw [divRemAppx_def]
  have hb_pos : (0 : ℤ) < (b.1.natAbs : ℤ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr b.2)
  have hr_nn : 0 ≤ a % (b.1.natAbs : ℤ) := Int.emod_nonneg a hb_pos.ne'
  have hr_lt : a % (b.1.natAbs : ℤ) < (b.1.natAbs : ℤ) := Int.emod_lt_of_pos a hb_pos
  dsimp only
  split_ifs with hle hb0 <;> omega

/-- Correctness of `divRemAppx`: `|(divRemAppx a b).2| ≤ |b.1| / 2` and
`a = b.1 * (divRemAppx a b).1 + (divRemAppx a b).2`. -/
theorem div_rem_appx_correctness (a : ℤ) (b : {x : ℤ // x ≠ 0}) :
    |(divRemAppx a b).2| ≤ |b.1| / 2 ∧
      a = b.1 * (divRemAppx a b).1 + (divRemAppx a b).2 := by
  constructor
  · rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    have h2 := div_rem_appx_two_mul_natAbs_le a b
    omega
  · have hbase : a = (fPhiZ a b).1 * b.1 + (fPhiZ a b).2 := fPhiZ_div_add_rem a b
    have hpair : divRemAppx a b =
        if (fPhiZ a b).2 ≤ (b.1.natAbs : ℤ) / 2 then ((fPhiZ a b).1, (fPhiZ a b).2)
        else if 0 < b.1 then ((fPhiZ a b).1 + 1, (fPhiZ a b).2 - (b.1.natAbs : ℤ))
        else ((fPhiZ a b).1 - 1, (fPhiZ a b).2 - (b.1.natAbs : ℤ)) := rfl
    rw [hpair]
    split_ifs with hle hb0
    · dsimp only
      linarith
    · dsimp only
      have hnat : (b.1.natAbs : ℤ) = b.1 := Int.natAbs_of_nonneg hb0.le
      rw [hnat]
      linarith
    · dsimp only
      have hbneg : b.1 < 0 := lt_of_le_of_ne (not_lt.mp hb0) b.2
      have hnat : (b.1.natAbs : ℤ) = -b.1 := by omega
      rw [hnat]
      linarith

/-- Real-division remainder bound `|((divRemAppx a b).2 : ℝ)| ≤ |(b.1 : ℝ)| / 2`. -/
theorem div_rem_appx_abs_real_le (a : ℤ) (b : {x : ℤ // x ≠ 0}) :
    |((divRemAppx a b).2 : ℝ)| ≤ |(b.1 : ℝ)| / 2 := by
  have h2z : 2 * |(divRemAppx a b).2| ≤ |b.1| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    have := div_rem_appx_two_mul_natAbs_le a b
    omega
  have h2r : 2 * |((divRemAppx a b).2 : ℝ)| ≤ |(b.1 : ℝ)| := by
    exact_mod_cast h2z
  linarith

/-! ### Complex Gaussian Integer Subring $\mathbb{Z}[i] \subseteq \mathbb{C}$ and Isomorphism -/

/-- The subset of `ℂ` consisting of complex numbers whose real and imaginary parts are integers. -/
def ziSet : Set ℂ :=
  {z : ℂ | ∃ a b : ℤ, (a : ℝ) = z.re ∧ (b : ℝ) = z.im}

/-- Definitional unfolding of `ziSet`. -/
lemma ziSet_def : ziSet = {z : ℂ | ∃ a b : ℤ, (a : ℝ) = z.re ∧ (b : ℝ) = z.im} := by
  rfl

/-- Membership characterization for `ziSet`. -/
@[simp, grind =]
theorem mem_ziSet_iff {z : ℂ} :
    z ∈ ziSet ↔ ∃ a b : ℤ, (a : ℝ) = z.re ∧ (b : ℝ) = z.im := by
  rfl

/-- The subring `ℤ[i]` of `ℂ` with underlying carrier `ziSet`. -/
def ziSubring : Subring ℂ where
  carrier := ziSet
  mul_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, ha₁, hb₁⟩ ⟨a₂, b₂, ha₂, hb₂⟩
    refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_, ?_⟩
    · simp [Complex.mul_re, ← ha₁, ← hb₁, ← ha₂, ← hb₂]
    · simp [Complex.mul_im, ← ha₁, ← hb₁, ← ha₂, ← hb₂]
  one_mem' := ⟨1, 0, by simp, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨a₁, b₁, ha₁, hb₁⟩ ⟨a₂, b₂, ha₂, hb₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [← ha₁, ← ha₂], by simp [← hb₁, ← hb₂]⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro z ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [← ha], by simp [← hb]⟩

/-- The underlying set of `ziSubring` is `ziSet`. -/
@[simp]
theorem coe_ziSubring : (ziSubring : Set ℂ) = ziSet := by
  rfl

/-- Membership in `ziSubring` coincides with membership in `ziSet`. -/
@[simp, grind =]
theorem mem_ziSubring_iff {z : ℂ} : z ∈ ziSubring ↔ z ∈ ziSet := by
  rfl

/-- `ziSet` forms a subring of `ℂ`. -/
theorem zi_is_ring : ∃ S : Subring ℂ, (S : Set ℂ) = ziSet :=
  ⟨ziSubring, rfl⟩

/-- `ziSubring` is a nontrivial integral domain with multiplicative identity. -/
theorem zi_is_integral_domain_w_one : IsDomain ziSubring ∧ Nontrivial ziSubring :=
  ⟨inferInstance, inferInstance⟩

private lemma intCast_floor_re_ziSubring (z : ziSubring) : ((⌊z.1.re⌋ : ℤ) : ℝ) = z.1.re := by
  obtain ⟨a, _, ha, _⟩ := z.2
  rw [← ha, Int.floor_intCast]

private lemma intCast_floor_im_ziSubring (z : ziSubring) : ((⌊z.1.im⌋ : ℤ) : ℝ) = z.1.im := by
  obtain ⟨_, b, _, hb⟩ := z.2
  rw [← hb, Int.floor_intCast]

/-- Canonical ring isomorphism between `GaussianInt` (`ℤ[√-1]`) and `ziSubring` (`ℤ[i] ⊆ ℂ`). -/
noncomputable def gaussianIntRingEquivZi : GaussianInt ≃+* ziSubring where
  toFun x := ⟨GaussianInt.toComplex x, x.re, x.im,
    GaussianInt.intCast_re x, GaussianInt.intCast_im x⟩
  invFun z := ⟨⌊z.1.re⌋, ⌊z.1.im⌋⟩
  left_inv x := by
    ext <;> simp [← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext
    · simp [GaussianInt.toComplex_def, intCast_floor_re_ziSubring]
    · simp [GaussianInt.toComplex_def, intCast_floor_im_ziSubring]
  map_mul' x y := Subtype.ext (GaussianInt.toComplex.map_mul x y)
  map_add' x y := Subtype.ext (GaussianInt.toComplex.map_add x y)

/-- Coercion to `ℂ` of `gaussianIntRingEquivZi x` is `GaussianInt.toComplex x`. -/
@[simp]
theorem coe_gaussianIntRingEquivZi_apply (x : GaussianInt) :
    (gaussianIntRingEquivZi x : ℂ) = GaussianInt.toComplex x := by
  rfl

/-- Inverse evaluation of `gaussianIntRingEquivZi` extracts integer floors of real and imaginary
parts. -/
@[simp]
theorem gaussianIntRingEquivZi_symm_apply (z : ziSubring) :
    gaussianIntRingEquivZi.symm z = ⟨⌊z.1.re⌋, ⌊z.1.im⌋⟩ := by
  rfl

/-! ### Computable Euclidean Algorithm Specialization on `GaussianInt` -/

/-- Squared-modulus Euclidean norm on nonzero elements of `GaussianInt`. -/
def phiGaussianInt (x : {z : GaussianInt // z ≠ 0}) : ℕ :=
  x.1.norm.natAbs

/-- Definitional unfolding of `phiGaussianInt`. -/
lemma phiGaussianInt_def (x : {z : GaussianInt // z ≠ 0}) :
    phiGaussianInt x = x.1.norm.natAbs := by
  rfl

/-- Evaluation of `phiGaussianInt`. -/
@[simp, grind =]
theorem phiGaussianInt_apply (x : {z : GaussianInt // z ≠ 0}) :
    phiGaussianInt x = x.1.norm.natAbs := by
  rfl

/-- `phiGaussianInt` is strictly positive on every nonzero Gaussian integer. -/
theorem phiGaussianInt_pos (x : {z : GaussianInt // z ≠ 0}) : 0 < phiGaussianInt x := by
  rw [phiGaussianInt_apply]
  exact Int.natAbs_pos.mpr (ne_of_gt (GaussianInt.norm_pos.mpr x.2))

/-- Multiplicativity of `phiGaussianInt` on nonzero Gaussian integers. -/
theorem phiGaussianInt_is_multiplicative (x y : {z : GaussianInt // z ≠ 0}) :
    phiGaussianInt ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩ = phiGaussianInt x * phiGaussianInt y := by
  simp only [phiGaussianInt_apply, Zsqrtd.norm_mul, Int.natAbs_mul]

/-- Nearest-integer division-remainder function on `GaussianInt` associated to `phiGaussianInt`,
constructed via `divRemAppx` on `(y * star x).re` and `(y * star x).im` divided by `x.norm`. -/
def fPhiGaussianInt (y : GaussianInt) (x : {z : GaussianInt // z ≠ 0}) :
    GaussianInt × GaussianInt :=
  let n : {k : ℤ // k ≠ 0} :=
    ⟨(phiGaussianInt x : ℤ), Nat.cast_ne_zero.mpr (phiGaussianInt_pos x).ne'⟩
  let w : GaussianInt := y * star x.1
  let q : GaussianInt := ⟨(divRemAppx w.re n).1, (divRemAppx w.im n).1⟩
  (q, y - q * x.1)

/-- Definitional unfolding of `fPhiGaussianInt`. -/
lemma fPhiGaussianInt_def (y : GaussianInt) (x : {z : GaussianInt // z ≠ 0}) :
    fPhiGaussianInt y x =
      let n : {k : ℤ // k ≠ 0} :=
        ⟨(phiGaussianInt x : ℤ), Nat.cast_ne_zero.mpr (phiGaussianInt_pos x).ne'⟩
      let w : GaussianInt := y * star x.1
      let q : GaussianInt := ⟨(divRemAppx w.re n).1, (divRemAppx w.im n).1⟩
      (q, y - q * x.1) := by
  rfl

/-- `fPhiGaussianInt` maps `0` on the left to `(0, 0)`. -/
@[simp]
theorem fPhiGaussianInt_zero_left (x : {z : GaussianInt // z ≠ 0}) :
    fPhiGaussianInt 0 x = (0, 0) := by
  rw [fPhiGaussianInt_def]
  simp only [zero_mul]
  have hre : (0 : GaussianInt).re = 0 := rfl
  have him : (0 : GaussianInt).im = 0 := rfl
  rw [hre, him, divRemAppx_zero_left]
  ext <;> simp

private lemma fPhiGaussianInt_div_add_rem (y : GaussianInt) (x : {z : GaussianInt // z ≠ 0}) :
    y = (fPhiGaussianInt y x).1 * x.1 + (fPhiGaussianInt y x).2 := by
  rw [fPhiGaussianInt_def]
  dsimp only
  ring

private lemma fPhiGaussianInt_rem_lt (y : GaussianInt) (x : {z : GaussianInt // z ≠ 0})
    (hr : (fPhiGaussianInt y x).2 ≠ 0) :
    phiGaussianInt ⟨(fPhiGaussianInt y x).2, hr⟩ < phiGaussianInt x := by
  let N : ℕ := phiGaussianInt x
  have hN_pos : 0 < N := phiGaussianInt_pos x
  let n : {k : ℤ // k ≠ 0} := ⟨(N : ℤ), Nat.cast_ne_zero.mpr hN_pos.ne'⟩
  let w : GaussianInt := y * star x.1
  let q₁ : ℤ := (divRemAppx w.re n).1
  let r₁ : ℤ := (divRemAppx w.re n).2
  let q₂ : ℤ := (divRemAppx w.im n).1
  let r₂ : ℤ := (divRemAppx w.im n).2
  let q : GaussianInt := ⟨q₁, q₂⟩
  let r : GaussianInt := (fPhiGaussianInt y x).2
  have hr_eq : r = y - q * x.1 := rfl
  have hN_int : (N : ℤ) = x.1.norm := GaussianInt.abs_natCast_norm x.1
  have hx_conj : x.1 * star x.1 = ⟨(N : ℤ), 0⟩ := by
    ext
    · simp [hN_int, Zsqrtd.norm]
    · simp
      ring
  have hr_conj : r * star x.1 = ⟨r₁, r₂⟩ := by
    have h1 : r * star x.1 = w - q * (x.1 * star x.1) := by
      change (y - q * x.1) * star x.1 = y * star x.1 - q * (x.1 * star x.1)
      ring
    have hre_div := (div_rem_appx_correctness w.re n).2
    have him_div := (div_rem_appx_correctness w.im n).2
    rw [h1, hx_conj]
    ext
    · change w.re - (q * ⟨(N : ℤ), 0⟩).re = r₁
      have hmul : (q * ⟨(N : ℤ), 0⟩).re = q₁ * (N : ℤ) := by simp [q]
      rw [hmul]
      linarith
    · change w.im - (q * ⟨(N : ℤ), 0⟩).im = r₂
      have hmul : (q * ⟨(N : ℤ), 0⟩).im = q₂ * (N : ℤ) := by simp [q]
      rw [hmul]
      linarith
  have hstar_ne : star x.1 ≠ 0 := star_ne_zero.mpr x.2
  have hrc_ne : r * star x.1 ≠ 0 := mul_ne_zero hr hstar_ne
  have hphi_star : phiGaussianInt ⟨star x.1, hstar_ne⟩ = N := by
    simp [N, phiGaussianInt_apply]
  have hmul_norm :
      phiGaussianInt ⟨r * star x.1, hrc_ne⟩ = phiGaussianInt ⟨r, hr⟩ * N := by
    rw [← hphi_star]
    exact phiGaussianInt_is_multiplicative ⟨r, hr⟩ ⟨star x.1, hstar_ne⟩
  have hrc_norm :
      phiGaussianInt ⟨r * star x.1, hrc_ne⟩ = r₁.natAbs * r₁.natAbs + r₂.natAbs * r₂.natAbs := by
    simp only [phiGaussianInt_apply, hr_conj, GaussianInt.natAbs_norm_eq]
  have hb₁ : 2 * r₁.natAbs ≤ N := by
    simpa [r₁, n] using div_rem_appx_two_mul_natAbs_le w.re n
  have hb₂ : 2 * r₂.natAbs ≤ N := by
    simpa [r₂, n] using div_rem_appx_two_mul_natAbs_le w.im n
  have hsq₁ : 4 * (r₁.natAbs * r₁.natAbs) ≤ N * N := by
    simpa [Nat.mul_mul_mul_comm] using Nat.mul_le_mul hb₁ hb₁
  have hsq₂ : 4 * (r₂.natAbs * r₂.natAbs) ≤ N * N := by
    simpa [Nat.mul_mul_mul_comm] using Nat.mul_le_mul hb₂ hb₂
  have hN_sq_pos : 0 < N * N := Nat.mul_pos hN_pos hN_pos
  have hlt_mul : phiGaussianInt ⟨r, hr⟩ * N < N * N := by
    omega
  exact Nat.lt_of_mul_lt_mul_right hlt_mul

/-- `phiGaussianInt` is a Euclidean norm on `GaussianInt`. -/
theorem phiGaussianInt_isEuclideanPair : IsEuclideanPair phiGaussianInt := by
  rw [isEuclideanPair_iff]
  intro a b
  refine ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩
  · have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [phiGaussianInt_is_multiplicative ⟨a, ha⟩ ⟨b, hb0⟩]
    exact Nat.le_mul_of_pos_right _ (phiGaussianInt_pos ⟨b, hb0⟩)
  · let x : {z : GaussianInt // z ≠ 0} := ⟨b, hb⟩
    refine ⟨(fPhiGaussianInt a x).1, (fPhiGaussianInt a x).2, fPhiGaussianInt_div_add_rem a x, ?_⟩
    rcases eq_or_ne (fPhiGaussianInt a x).2 0 with hr0 | hr0
    · exact Or.inl hr0
    · exact Or.inr ⟨hr0, fPhiGaussianInt_rem_lt a x hr0⟩

/-- Admissibility of `(phiGaussianInt, fPhiGaussianInt)` for the abstract Euclidean algorithm on
`GaussianInt`. -/
theorem phiGaussianInt_and_fPhiGaussianInt_ok :
    IsEuclideanFPhi phiGaussianInt fPhiGaussianInt := by
  rw [isEuclideanFPhi_iff]
  refine ⟨phiGaussianInt_isEuclideanPair, fun y x ↦ ⟨fun hy ↦ by simp [hy], fun _ ↦ ?_⟩⟩
  refine ⟨fPhiGaussianInt_div_add_rem y x, ?_⟩
  rcases eq_or_ne (fPhiGaussianInt y x).2 0 with hr0 | hr0
  · exact Or.inl hr0
  · exact Or.inr ⟨hr0, fPhiGaussianInt_rem_lt y x hr0⟩

/-- `GaussianInt` is a Euclidean domain in the sense of `IsEuclideanDomain`. -/
theorem gaussianInt_isEuclideanDomain : IsEuclideanDomain GaussianInt :=
  isEuclideanDomain_iff.mpr
    ⟨isEuclideanRing_iff.mpr ⟨phiGaussianInt, phiGaussianInt_isEuclideanPair⟩, inferInstance⟩

/-- `GaussianInt` is a unique factorization domain in the sense of `IsUniqueFactorizationDomain`.
-/
theorem gaussianInt_isUniqueFactorizationDomain : IsUniqueFactorizationDomain GaussianInt :=
  isUniqueFactorizationDomain_of_isEuclideanDomain gaussianInt_isEuclideanDomain

/-- Correctness of the parameterized abstract Euclidean greatest common divisor algorithm on
`GaussianInt`. -/
theorem euclidean_gcd_alg_in_gaussianInt (x : GaussianInt) (y : {z : GaussianInt // z ≠ 0}) :
    IsRingGcd {z : GaussianInt | z = x ∨ z = y.1}
      (euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok x y) :=
  euclidean_gcd_alg_correctness phiGaussianInt fPhiGaussianInt
    phiGaussianInt_and_fPhiGaussianInt_ok x y

/-- In `GaussianInt`, `1 + 2i` (`⟨1, 2⟩`) is a greatest common divisor of
`-1 + 3i = (1 + 2i)(1 + i)` and `-1 + 8i = (1 + 2i)(3 + 2i)`. -/
theorem isRingGcd_gaussianInt_example :
    IsRingGcd {z : GaussianInt | z = ⟨-1, 3⟩ ∨ z = ⟨-1, 8⟩} ⟨⟨1, 2⟩, by decide⟩ := by
  rw [isRingGcd_iff]
  refine ⟨⟨⟨-1, 3⟩, Or.inl rfl⟩, ?_, ?_⟩
  · rintro a (rfl | rfl)
    · exact ringDivides_iff.mpr ⟨by decide, ⟨1, 1⟩, by decide⟩
    · exact ringDivides_iff.mpr ⟨by decide, ⟨3, 2⟩, by decide⟩
  · intro c hc
    have hc1 : RingDivides c.1 (⟨-1, 3⟩ * (⟨-2, 0⟩ : GaussianInt)) :=
      ringDivides_mul_right (hc ⟨-1, 3⟩ (Or.inl rfl)) ⟨-2, 0⟩
    have hc2 : RingDivides c.1 (⟨-1, 8⟩ * (⟨1, 0⟩ : GaussianInt)) :=
      ringDivides_mul_right (hc ⟨-1, 8⟩ (Or.inr rfl)) ⟨1, 0⟩
    have hbezout :
        (⟨-1, 3⟩ : GaussianInt) * ⟨-2, 0⟩ + ⟨-1, 8⟩ * ⟨1, 0⟩ = ⟨1, 2⟩ := by decide
    simpa [hbezout] using ringDivides_add hc1 hc2

/-- On the non-real Gaussian integers `-1 + 3i` and `-1 + 8i`, the abstract Euclidean algorithm
computes a Gaussian integer associate to `1 + 2i`. -/
theorem euclideanGcdAlgorithm_gaussianInt_example_associates :
    RingAssociates
      (euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 3⟩ ⟨⟨-1, 8⟩, by decide⟩).1
      ⟨1, 2⟩ :=
  ringAssociates_of_isRingGcd
    (euclidean_gcd_alg_in_gaussianInt ⟨-1, 3⟩ ⟨⟨-1, 8⟩, by decide⟩)
    isRingGcd_gaussianInt_example

/-- Exact evaluation of `euclideanGcdAlgorithm` on `(-1 + 3i, -1 + 8i)` in `GaussianInt`, yielding
`-2 + i = i * (1 + 2i)`. -/
theorem euclideanGcdAlgorithm_gaussianInt_example_eq :
    (euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
      phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 3⟩ ⟨⟨-1, 8⟩, by decide⟩).1 = ⟨-2, 1⟩ := by
  have h1 :
      euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 3⟩ ⟨⟨-1, 8⟩, by decide⟩ =
      euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 8⟩ ⟨⟨-1, 3⟩, by decide⟩ :=
    euclideanGcdAlgorithm_of_lt phiGaussianInt fPhiGaussianInt
      phiGaussianInt_and_fPhiGaussianInt_ok (a := ⟨-1, 3⟩) (by decide) ⟨⟨-1, 8⟩, by decide⟩
      (by decide)
  have h2 :
      euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 8⟩ ⟨⟨-1, 3⟩, by decide⟩ =
      euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 3⟩ ⟨⟨-2, 1⟩, by decide⟩ := by
    rw [euclideanGcdAlgorithm_of_ge_of_rem_ne_zero phiGaussianInt fPhiGaussianInt
      phiGaussianInt_and_fPhiGaussianInt_ok (a := ⟨-1, 8⟩) (by decide) ⟨⟨-1, 3⟩, by decide⟩
      (by decide) (by decide)]
    rfl
  have h3 :
      euclideanGcdAlgorithm phiGaussianInt fPhiGaussianInt
        phiGaussianInt_and_fPhiGaussianInt_ok ⟨-1, 3⟩ ⟨⟨-2, 1⟩, by decide⟩ =
      ⟨⟨-2, 1⟩, by decide⟩ :=
    euclideanGcdAlgorithm_of_ge_of_rem_eq_zero phiGaussianInt fPhiGaussianInt
      phiGaussianInt_and_fPhiGaussianInt_ok (a := ⟨-1, 3⟩) (by decide) ⟨⟨-2, 1⟩, by decide⟩
      (by decide) (by decide)
  rw [h1, h2, h3]

/-! ### Euclidean Algorithm Instantiation for `ziSubring` ($\mathbb{Z}[i] \subseteq \mathbb{C}$) -/

/-- Squared-modulus Euclidean norm on nonzero elements of `ziSubring`. -/
noncomputable def phiZi (x : {z : ziSubring // z ≠ 0}) : ℕ :=
  (gaussianIntRingEquivZi.symm x.1).norm.natAbs

/-- Definitional unfolding of `phiZi`. -/
lemma phiZi_def (x : {z : ziSubring // z ≠ 0}) :
    phiZi x = (gaussianIntRingEquivZi.symm x.1).norm.natAbs := by
  rfl

/-- Evaluation of `phiZi` via `gaussianIntRingEquivZi.symm`. -/
@[simp, grind =]
theorem phiZi_apply (x : {z : ziSubring // z ≠ 0}) :
    phiZi x = (gaussianIntRingEquivZi.symm x.1).norm.natAbs := by
  rfl

/-- `phiZi` takes strictly positive values on all nonzero elements of `ziSubring`. -/
theorem phiZi_pos (x : {z : ziSubring // z ≠ 0}) : 0 < phiZi x := by
  have hx : gaussianIntRingEquivZi.symm x.1 ≠ 0 :=
    (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi.symm).mpr x.2
  exact phiGaussianInt_pos ⟨gaussianIntRingEquivZi.symm x.1, hx⟩

/-- Explicit sum-of-squares formula `phiZi x = |Re(x)|^2 + |Im(x)|^2`. -/
theorem phiZi_eq_sq_add_sq (x : {z : ziSubring // z ≠ 0}) :
    phiZi x = ⌊x.1.1.re⌋.natAbs ^ 2 + ⌊x.1.1.im⌋.natAbs ^ 2 := by
  rw [phiZi_apply, GaussianInt.natAbs_norm_eq, gaussianIntRingEquivZi_symm_apply]
  simp [sq]

/-- Over `ℂ`, `phiZi x` equals `x * conj(x)`. -/
theorem phiZi_coe_complex (x : {z : ziSubring // z ≠ 0}) :
    (phiZi x : ℂ) = x.1.1 * (starRingEnd ℂ) x.1.1 := by
  let g : GaussianInt := gaussianIntRingEquivZi.symm x.1
  have hg : x.1.1 = GaussianInt.toComplex g := by
    have h := gaussianIntRingEquivZi.apply_symm_apply x.1
    exact (congr_arg Subtype.val h).symm
  rw [phiZi_apply, GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_complex_norm, hg,
    Complex.mul_conj]

/-- Over `ℝ`, `phiZi x` equals `Complex.normSq x.1.1`. -/
theorem phiZi_coe_real (x : {z : ziSubring // z ≠ 0}) :
    (phiZi x : ℝ) = Complex.normSq x.1.1 := by
  let g : GaussianInt := gaussianIntRingEquivZi.symm x.1
  have hg : x.1.1 = GaussianInt.toComplex g := by
    have h := gaussianIntRingEquivZi.apply_symm_apply x.1
    exact (congr_arg Subtype.val h).symm
  rw [phiZi_apply, GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm, hg]

/-- Multiplicativity of `phiZi`: `phiZi (x * y) = phiZi x * phiZi y` for nonzero `x, y : ziSubring`.
-/
theorem phiZi_is_multiplicative (x y : {z : ziSubring // z ≠ 0}) :
    phiZi ⟨x.1 * y.1, mul_ne_zero x.2 y.2⟩ = phiZi x * phiZi y := by
  simp only [phiZi_apply, map_mul, Zsqrtd.norm_mul, Int.natAbs_mul]

/-- Nearest-integer division-remainder function on `ziSubring` associated to `phiZi`: divides the
integer real and imaginary parts of `y * conj(x)` by `phiZi x = x * conj(x)` using `divRemAppx` to
form `q = q₁ + q₂ * i` and `r = y - q * x`. -/
noncomputable def fPhiZi (y : ziSubring) (x : {z : ziSubring // z ≠ 0}) :
    ziSubring × ziSubring :=
  let n : {k : ℤ // k ≠ 0} := ⟨(phiZi x : ℤ), Nat.cast_ne_zero.mpr (phiZi_pos x).ne'⟩
  let w : ℂ := y.1 * (starRingEnd ℂ) x.1.1
  let q₁ : ℤ := (divRemAppx ⌊w.re⌋ n).1
  let q₂ : ℤ := (divRemAppx ⌊w.im⌋ n).1
  let q : ziSubring :=
    ⟨(q₁ : ℂ) + (q₂ : ℂ) * Complex.I,
      mem_ziSubring_iff.mpr (mem_ziSet_iff.mpr ⟨q₁, q₂, by simp, by simp⟩)⟩
  (q, y - q * x.1)

/-- Definitional unfolding of `fPhiZi`. -/
lemma fPhiZi_def (y : ziSubring) (x : {z : ziSubring // z ≠ 0}) :
    fPhiZi y x =
      let n : {k : ℤ // k ≠ 0} := ⟨(phiZi x : ℤ), Nat.cast_ne_zero.mpr (phiZi_pos x).ne'⟩
      let w : ℂ := y.1 * (starRingEnd ℂ) x.1.1
      let q₁ : ℤ := (divRemAppx ⌊w.re⌋ n).1
      let q₂ : ℤ := (divRemAppx ⌊w.im⌋ n).1
      let q : ziSubring :=
        ⟨(q₁ : ℂ) + (q₂ : ℂ) * Complex.I,
          mem_ziSubring_iff.mpr (mem_ziSet_iff.mpr ⟨q₁, q₂, by simp, by simp⟩)⟩
      (q, y - q * x.1) := by
  rfl

private lemma fPhiZi_div_add_rem (y : ziSubring) (x : {z : ziSubring // z ≠ 0}) :
    y = (fPhiZi y x).1 * x.1 + (fPhiZi y x).2 := by
  rw [fPhiZi_def]
  dsimp only
  ring

private lemma fPhiZi_eq_map_fPhiGaussianInt (y : ziSubring) (x : {z : ziSubring // z ≠ 0}) :
    let hx₀ : gaussianIntRingEquivZi.symm x.1 ≠ 0 :=
      (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi.symm).mpr x.2
    let p := fPhiGaussianInt (gaussianIntRingEquivZi.symm y) ⟨gaussianIntRingEquivZi.symm x.1, hx₀⟩
    fPhiZi y x = (gaussianIntRingEquivZi p.1, gaussianIntRingEquivZi p.2) := by
  intro hx₀ p
  let y₀ : GaussianInt := gaussianIntRingEquivZi.symm y
  let x₀ : GaussianInt := gaussianIntRingEquivZi.symm x.1
  have hy : y = gaussianIntRingEquivZi y₀ := (gaussianIntRingEquivZi.apply_symm_apply y).symm
  have hx : x.1 = gaussianIntRingEquivZi x₀ := (gaussianIntRingEquivZi.apply_symm_apply x.1).symm
  have hw : y.1 * (starRingEnd ℂ) x.1.1 = GaussianInt.toComplex (y₀ * star x₀) := by
    have hyc : y.1 = GaussianInt.toComplex y₀ := congr_arg Subtype.val hy
    have hxc : x.1.1 = GaussianInt.toComplex x₀ := congr_arg Subtype.val hx
    rw [hyc, hxc, ← GaussianInt.toComplex_star, ← GaussianInt.toComplex_mul]
  have hw_re : ⌊(y.1 * (starRingEnd ℂ) x.1.1).re⌋ = (y₀ * star x₀).re := by
    rw [hw, ← GaussianInt.intCast_re, Int.floor_intCast]
  have hw_im : ⌊(y.1 * (starRingEnd ℂ) x.1.1).im⌋ = (y₀ * star x₀).im := by
    rw [hw, ← GaussianInt.intCast_im, Int.floor_intCast]
  have hphi : phiZi x = phiGaussianInt ⟨x₀, hx₀⟩ := rfl
  have hq : (fPhiZi y x).1 = gaussianIntRingEquivZi p.1 := by
    apply Subtype.ext
    rw [coe_gaussianIntRingEquivZi_apply, GaussianInt.toComplex_def]
    simp only [fPhiZi_def, p, fPhiGaussianInt_def, hw_re, hw_im]
    rfl
  refine Prod.ext hq ?_
  calc
    (fPhiZi y x).2 = y - (fPhiZi y x).1 * x.1 := rfl
    _ = gaussianIntRingEquivZi y₀ - gaussianIntRingEquivZi p.1 * gaussianIntRingEquivZi x₀ := by
      rw [← hy, ← hx, hq]
    _ = gaussianIntRingEquivZi (y₀ - p.1 * x₀) := by simp
    _ = gaussianIntRingEquivZi p.2 := rfl

/-- `fPhiZi` maps `0` on the left to `(0, 0)`. -/
@[simp]
theorem fPhiZi_zero_left (x : {z : ziSubring // z ≠ 0}) : fPhiZi 0 x = (0, 0) := by
  rw [fPhiZi_eq_map_fPhiGaussianInt 0 x]
  simp only [map_zero, fPhiGaussianInt_zero_left]

/-- `phiZi` is a Euclidean norm on `ziSubring`. -/
theorem phiZi_isEuclideanPair : IsEuclideanPair phiZi := by
  rw [isEuclideanPair_iff]
  intro a b
  refine ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩
  · have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb0 : b ≠ 0 := right_ne_zero_of_mul hab
    rw [phiZi_is_multiplicative ⟨a, ha⟩ ⟨b, hb0⟩]
    exact Nat.le_mul_of_pos_right _ (phiZi_pos ⟨b, hb0⟩)
  · let x : {z : ziSubring // z ≠ 0} := ⟨b, hb⟩
    let hx₀ : gaussianIntRingEquivZi.symm b ≠ 0 :=
      (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi.symm).mpr hb
    let p := fPhiGaussianInt (gaussianIntRingEquivZi.symm a) ⟨gaussianIntRingEquivZi.symm b, hx₀⟩
    have hmap : fPhiZi a x = (gaussianIntRingEquivZi p.1, gaussianIntRingEquivZi p.2) :=
      fPhiZi_eq_map_fPhiGaussianInt a x
    refine ⟨(fPhiZi a x).1, (fPhiZi a x).2, fPhiZi_div_add_rem a x, ?_⟩
    rcases eq_or_ne p.2 0 with hp0 | hp0
    · left
      rw [hmap, hp0, map_zero]
    · right
      have hr : (fPhiZi a x).2 ≠ 0 := by
        rw [hmap]
        exact (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr hp0
      refine ⟨hr, ?_⟩
      have hlt := fPhiGaussianInt_rem_lt (gaussianIntRingEquivZi.symm a)
        ⟨gaussianIntRingEquivZi.symm b, hx₀⟩ hp0
      have hphi_r : phiZi ⟨(fPhiZi a x).2, hr⟩ = phiGaussianInt ⟨p.2, hp0⟩ := by
        simp [phiZi_apply, phiGaussianInt_apply, hmap]
      rw [hphi_r]
      exact hlt

/-- Admissibility of `(phiZi, fPhiZi)` for the abstract Euclidean algorithm on `ziSubring`. -/
theorem phiZi_and_fPhiZi_ok : IsEuclideanFPhi phiZi fPhiZi := by
  rw [isEuclideanFPhi_iff]
  refine ⟨phiZi_isEuclideanPair, fun y x ↦ ⟨fun hy ↦ by simp [hy], fun _ ↦ ?_⟩⟩
  let hx₀ : gaussianIntRingEquivZi.symm x.1 ≠ 0 :=
    (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi.symm).mpr x.2
  let p := fPhiGaussianInt (gaussianIntRingEquivZi.symm y) ⟨gaussianIntRingEquivZi.symm x.1, hx₀⟩
  have hmap : fPhiZi y x = (gaussianIntRingEquivZi p.1, gaussianIntRingEquivZi p.2) :=
    fPhiZi_eq_map_fPhiGaussianInt y x
  refine ⟨fPhiZi_div_add_rem y x, ?_⟩
  rcases eq_or_ne p.2 0 with hp0 | hp0
  · left
    rw [hmap, hp0, map_zero]
  · right
    have hr : (fPhiZi y x).2 ≠ 0 := by
      rw [hmap]
      exact (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr hp0
    refine ⟨hr, ?_⟩
    have hlt := fPhiGaussianInt_rem_lt (gaussianIntRingEquivZi.symm y)
      ⟨gaussianIntRingEquivZi.symm x.1, hx₀⟩ hp0
    have hphi_r : phiZi ⟨(fPhiZi y x).2, hr⟩ = phiGaussianInt ⟨p.2, hp0⟩ := by
      simp [phiZi_apply, phiGaussianInt_apply, hmap]
    rw [hphi_r]
    exact hlt

/-- The complex Gaussian integer subring `ziSubring` (`ℤ[i] ⊆ ℂ`) is a Euclidean domain. -/
theorem zi_isEuclideanDomain : IsEuclideanDomain ziSubring :=
  isEuclideanDomain_iff.mpr
    ⟨isEuclideanRing_iff.mpr ⟨phiZi, phiZi_isEuclideanPair⟩, inferInstance⟩

/-- The complex Gaussian integer subring `ziSubring` (`ℤ[i] ⊆ ℂ`) is a unique factorization domain.
-/
theorem zi_isUniqueFactorizationDomain : IsUniqueFactorizationDomain ziSubring :=
  isUniqueFactorizationDomain_of_isEuclideanDomain zi_isEuclideanDomain

/-- Correctness of the parameterized abstract Euclidean greatest common divisor algorithm on
`ziSubring` (`ℤ[i] ⊆ ℂ`). -/
theorem euclidean_gcd_alg_in_Zi (x : ziSubring) (y : {z : ziSubring // z ≠ 0}) :
    IsRingGcd {z : ziSubring | z = x ∨ z = y.1}
      (euclideanGcdAlgorithm phiZi fPhiZi phiZi_and_fPhiZi_ok x y) :=
  euclidean_gcd_alg_correctness phiZi fPhiZi phiZi_and_fPhiZi_ok x y

/-- Concrete non-degenerate greatest common divisor check in `ziSubring`: on the complex Gaussian
integers `-1 + 3i` and `-1 + 8i`, `euclideanGcdAlgorithm phiZi fPhiZi phiZi_and_fPhiZi_ok` computes
an element associate in `ziSubring` to `1 + 2i`. -/
theorem euclideanGcdAlgorithm_zi_example_associates :
    let x : ziSubring := gaussianIntRingEquivZi ⟨-1, 3⟩
    let y : {z : ziSubring // z ≠ 0} :=
      ⟨gaussianIntRingEquivZi ⟨-1, 8⟩,
        (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr (by decide)⟩
    RingAssociates
      (euclideanGcdAlgorithm phiZi fPhiZi phiZi_and_fPhiZi_ok x y).1
      (gaussianIntRingEquivZi ⟨1, 2⟩) := by
  intro x y
  have hg : IsRingGcd {z : ziSubring | z = x ∨ z = y.1}
      ⟨gaussianIntRingEquivZi ⟨1, 2⟩,
        (RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr (by decide)⟩ := by
    rw [isRingGcd_iff]
    refine ⟨⟨x, Or.inl rfl⟩, ?_, ?_⟩
    · rintro z (rfl | rfl)
      · refine ringDivides_iff.mpr
          ⟨(RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr (by decide),
            gaussianIntRingEquivZi ⟨1, 1⟩, ?_⟩
        rw [← map_mul]
        exact congr_arg gaussianIntRingEquivZi (by decide)
      · refine ringDivides_iff.mpr
          ⟨(RingEquiv.map_ne_zero_iff gaussianIntRingEquivZi).mpr (by decide),
            gaussianIntRingEquivZi ⟨3, 2⟩, ?_⟩
        rw [← map_mul]
        exact congr_arg gaussianIntRingEquivZi (by decide)
    · intro c hc
      have hc1 : RingDivides c.1 (x * gaussianIntRingEquivZi ⟨-2, 0⟩) :=
        ringDivides_mul_right (hc x (Or.inl rfl)) (gaussianIntRingEquivZi ⟨-2, 0⟩)
      have hc2 : RingDivides c.1 (y.1 * gaussianIntRingEquivZi ⟨1, 0⟩) :=
        ringDivides_mul_right (hc y.1 (Or.inr rfl)) (gaussianIntRingEquivZi ⟨1, 0⟩)
      have hbezout :
          x * gaussianIntRingEquivZi ⟨-2, 0⟩ + y.1 * gaussianIntRingEquivZi ⟨1, 0⟩ =
            gaussianIntRingEquivZi ⟨1, 2⟩ := by
        simp only [x, y, ← map_mul, ← map_add]
        exact congr_arg gaussianIntRingEquivZi (by decide)
      simpa [hbezout] using ringDivides_add hc1 hc2
  exact ringAssociates_of_isRingGcd (euclidean_gcd_alg_in_Zi x y) hg

end Papers.arxiv_2404_14920
