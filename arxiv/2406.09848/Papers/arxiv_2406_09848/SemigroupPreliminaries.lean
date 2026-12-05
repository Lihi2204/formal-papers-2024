module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubh N. Singh, Ranjan K. Ram, "On Isolated
   Gaps of Numerical Semigroups of embedding dimension two", arXiv:2406.09848,
   https://arxiv.org/abs/2406.09848v1, DOI: https://doi.org/10.1080/00927872.2024.2439500.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery

/-!
# Semigroup Preliminaries and Isolated-Gap Invariants

This module develops the numerical-semigroup preliminaries used in the study of isolated gaps
of numerical semigroups of embedding dimension two (S. N. Singh and R. K. Ram,
*On Isolated Gaps of Numerical Semigroups of embedding dimension two*, `arXiv:2406.09848v1`).

Building on the canonical numerical-semigroup API in
`TauCeti.NumberTheory.NumericalSemigroup.Basic`,
`PaperLib.NumberTheory.NumericalSemigroup.Apery`, and
`PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup`, we establish:

- The embedding dimension `embeddingDimension` and the characterization of numerical
  semigroups of embedding dimension two as `closure {a, b}` with `1 < a < b` and `a.Coprime b`.
- Exact two-generator formulas for the Frobenius number `F(⟨a, b⟩) = a b - a - b` and conductor
  `c(⟨a, b⟩) = (a - 1)(b - 1)`, symmetry of every two-generator numerical semigroup, and the
  equivalence between the conductor-genus definition of symmetry and the integer-complement
  reflection condition `F(S) - x ∈ S` for all `x ∈ ℤ \ S`.
- Rosales's integer-gap representation lemma: for `1 < a`, `1 < b` coprime, an integer `x : ℤ`
  lies outside `⟨a, b⟩` if and only if `x = a * b - l * a - k * b` for some positive natural
  numbers `l, k`.
- Isolated gaps `I(S)`, perfect numerical semigroups, sporadic elements `N(S)`, isolated dual
  elements `T(S)`, and residue-class isolated gaps `I_{i,m}(S)`, together with their finiteness,
  top-semigroup values, Frobenius-element membership, and canonical `⟨2, 3⟩` benchmarks.

## Main declarations

- `embeddingDimension`, `embeddingDimension_def`,
  `embeddingDimension_top`, `minimalGenerators_closure_pair`,
  `embeddingDimension_closure_pair`,
  `isNumericalSemigroup_and_embeddingDimension_eq_two_iff`: embedding dimension and
  two-generator numerical semigroups.
- `numericalFrobenius_closure_pair`,
  `numericalFrobenius_closure_pair_int`,
  `numericalConductor_closure_pair`, `closure_pair_ne_top`,
  `isSymmetricNumerical_closure_pair`,
  `AddSubmonoid.isSymmetricNumerical_of_embeddingDimension_eq_two`,
  `isSymmetricNumerical_iff_forall_int_sub_mem`,
  `AddSubmonoid.mem_coe_image_iff_sub_notMem`: two-generator Frobenius
  number, conductor, and symmetry characterizations.
- `notMem_coe_closure_pair_iff`, `notMem_coe_closure_pair_iff_pos`,
  `notMem_coe_closure_pair_iff_of_lt`,
  `notMem_closure_pair_iff_exists_pos`: integer complement representation for
  two-generator numerical semigroups.
- `IsIsolatedGap`, `isolatedGaps`, `IsPerfectNumerical`,
  `sporadicElements`, `isolatedDualElements`,
  `isolatedGapsMod`: isolated gaps, perfect numerical semigroups, `N(S)`, `T(S)`,
  and `I_{i,m}(S)`, together with `⟨2, 3⟩` evaluations.

## Source correspondence

Source file: `main.tex` (`arXiv:2406.09848v1`).

- Section 1 (definitions of isolated gap and perfect numerical semigroup):
  `IsIsolatedGap`, `isolatedGaps`, `IsPerfectNumerical`.
- Section 2 (definitions of `N(S)`, embedding dimension, symmetry, two-generator symmetry):
  `embeddingDimension`,
  `isNumericalSemigroup_and_embeddingDimension_eq_two_iff`,
  `numericalFrobenius_closure_pair`,
  `numericalConductor_closure_pair`,
  `isSymmetricNumerical_closure_pair`,
  `AddSubmonoid.isSymmetricNumerical_of_embeddingDimension_eq_two`,
  `isSymmetricNumerical_iff_forall_int_sub_mem`, `sporadicElements`.
- `\label{le_rosales-laa05-le1}`: `notMem_coe_closure_pair_iff`,
  `notMem_coe_closure_pair_iff_pos`,
  `notMem_coe_closure_pair_iff_of_lt`,
  `notMem_closure_pair_iff_exists_pos`.
- Section 3 (definitions of `T(S)` and `I_{i,m}(S)`):
  `isolatedDualElements`, `isolatedGapsMod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_09848

open AddSubmonoid

section EmbeddingDimension

/-- The embedding dimension of an additive submonoid `S ≤ ℕ` is the cardinality of its minimal
generating set `S.minimalGenerators`. -/
noncomputable def embeddingDimension (S : AddSubmonoid ℕ) : ℕ :=
  S.minimalGenerators.ncard

/-- Definitional unfolding of `embeddingDimension`. -/
theorem embeddingDimension_def (S : AddSubmonoid ℕ) :
    embeddingDimension S = S.minimalGenerators.ncard := by rfl

/-- The full submonoid `⊤ : AddSubmonoid ℕ` has embedding dimension `1`. -/
@[simp]
theorem embeddingDimension_top : embeddingDimension (⊤ : AddSubmonoid ℕ) = 1 := by
  rw [embeddingDimension_def, minimalGenerators_top, Set.ncard_singleton]

/-- Every element of `closure {a, b}` is an `ℕ`-linear combination of `a` and `b`; in particular,
if `1 < a < b` and `a.Coprime b`, then the minimal generating set of `closure {a, b}` is
`{a, b}`. -/
theorem minimalGenerators_closure_pair {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).minimalGenerators = {a, b} := by
  apply Set.Subset.antisymm (minimalGenerators_subset_of_closure_eq rfl)
  intro x hx
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with hxa | hxb
  · subst x
    refine ⟨subset_closure (by simp), by omega, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
    rw [mem_closure_pair] at hu hv
    obtain ⟨u₁, u₂, rfl⟩ := hu
    obtain ⟨v₁, v₂, rfl⟩ := hv
    simp only [smul_eq_mul] at hu0 hv0 huv
    have hu2 : u₂ = 0 := by
      by_contra h
      have : b ≤ u₁ * a + u₂ * b :=
        le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
      omega
    have hv2 : v₂ = 0 := by
      by_contra h
      have : b ≤ v₁ * a + v₂ * b :=
        le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
      omega
    subst hu2; subst hv2
    simp only [zero_mul, add_zero] at hu0 hv0 huv
    have hu1 : 1 ≤ u₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hu0)
    have hv1 : 1 ≤ v₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hv0)
    have : 2 * a ≤ u₁ * a + v₁ * a := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right a (by omega)
    omega
  · subst x
    refine ⟨subset_closure (by simp), by omega, fun u hu v hv hu0 hv0 huv ↦ ?_⟩
    rw [mem_closure_pair] at hu hv
    obtain ⟨u₁, u₂, rfl⟩ := hu
    obtain ⟨v₁, v₂, rfl⟩ := hv
    simp only [smul_eq_mul] at hu0 hv0 huv
    have hu2 : u₂ = 0 := by
      by_contra h
      have : b ≤ u₁ * a + u₂ * b :=
        le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
      omega
    have hv2 : v₂ = 0 := by
      by_contra h
      have : b ≤ v₁ * a + v₂ * b :=
        le_trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
      omega
    subst hu2; subst hv2
    simp only [zero_mul, add_zero] at huv
    have hdvd : a ∣ b := ⟨u₁ + v₁, by rw [huv, ← add_mul, mul_comm]⟩
    have ha1 : a ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd dvd_rfl hdvd
    have : a = 1 := Nat.dvd_one.mp ha1
    omega

/-- For coprime integers `1 < a < b`, the numerical semigroup `closure {a, b}` has embedding
dimension `2`. -/
theorem embeddingDimension_closure_pair {a b : ℕ} (ha : 1 < a) (hab : a < b) (hcop : a.Coprime b) :
    embeddingDimension (AddSubmonoid.closure ({a, b} : Set ℕ)) = 2 := by
  rw [embeddingDimension_def, minimalGenerators_closure_pair ha hab hcop,
    Set.ncard_pair (Nat.ne_of_lt hab)]

/-- A submonoid `S : AddSubmonoid ℕ` is a numerical semigroup of embedding dimension `2` if and
only if `S = closure {a, b}` for some coprime natural numbers `1 < a < b`. -/
theorem isNumericalSemigroup_and_embeddingDimension_eq_two_iff {S : AddSubmonoid ℕ} :
    S.IsNumericalSemigroup ∧ embeddingDimension S = 2 ↔
      ∃ a b : ℕ, 1 < a ∧ a < b ∧ a.Coprime b ∧ S = AddSubmonoid.closure ({a, b} : Set ℕ) := by
  constructor
  · rintro ⟨hS, hemb⟩
    rw [embeddingDimension_def] at hemb
    obtain ⟨x, y, hxy, hmin⟩ := Set.ncard_eq_two.mp hemb
    have hclos : S = AddSubmonoid.closure ({x, y} : Set ℕ) := by
      rw [← closure_minimalGenerators S, hmin]
    have hcop_xy : x.Coprime y := by
      rw [hclos, isNumericalSemigroup_closure_pair_iff] at hS
      exact hS
    have hx_min : S.IsMinimalGenerator x := by
      have : x ∈ S.minimalGenerators := by rw [hmin]; simp
      exact (mem_minimalGenerators_iff S).mp this
    have hy_min : S.IsMinimalGenerator y := by
      have : y ∈ S.minimalGenerators := by rw [hmin]; simp
      exact (mem_minimalGenerators_iff S).mp this
    have hx0 : 0 < x := ((isMinimalGenerator_iff S x).mp hx_min).2.1
    have hy0 : 0 < y := ((isMinimalGenerator_iff S y).mp hy_min).2.1
    have hx_ne1 : x ≠ 1 := by
      rintro rfl
      have htop : S = ⊤ := eq_top_iff.mpr fun n _ ↦ by
        have h1 : 1 ∈ S := ((isMinimalGenerator_iff S 1).mp hx_min).1
        simpa using nsmul_mem h1 n
      subst htop
      rw [minimalGenerators_top, Set.ncard_singleton] at hemb
      omega
    have hy_ne1 : y ≠ 1 := by
      rintro rfl
      have htop : S = ⊤ := eq_top_iff.mpr fun n _ ↦ by
        have h1 : 1 ∈ S := ((isMinimalGenerator_iff S 1).mp hy_min).1
        simpa using nsmul_mem h1 n
      subst htop
      rw [minimalGenerators_top, Set.ncard_singleton] at hemb
      omega
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨x, y, by omega, hlt, hcop_xy, hclos⟩
    · refine ⟨y, x, by omega, hgt, hcop_xy.symm, ?_⟩
      rw [hclos, Set.pair_comm]
  · rintro ⟨a, b, ha, hab, hcop, rfl⟩
    exact ⟨(isNumericalSemigroup_closure_pair_iff a b).mpr hcop,
      embeddingDimension_closure_pair ha hab hcop⟩

end EmbeddingDimension

section TwoGeneratorFrobeniusAndSymmetry

/-- **Sylvester's Frobenius number formula**: for coprime `a, b > 1`, the Frobenius number of
`closure {a, b}` equals `((a * b - a - b : ℕ) : ℤ)`. -/
theorem numericalFrobenius_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = ((a * b - a - b : ℕ) : ℤ) := by
  rw [numericalFrobenius_eq_natCast_iff]
  exact frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb)

/-- Integer form of Sylvester's Frobenius number formula: for coprime `a, b > 1`,
`(closure {a, b}).numericalFrobenius = (a : ℤ) * b - a - b`. -/
theorem numericalFrobenius_closure_pair_int {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  rw [numericalFrobenius_closure_pair ha hb hcop]
  have hle : a + b ≤ a * b := Nat.add_le_mul ha hb
  rw [Nat.sub_sub]
  zify [hle]
  ring

/-- For coprime `a, b > 1`, the conductor of `closure {a, b}` is `(a - 1) * (b - 1)`. -/
theorem numericalConductor_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalConductor = (a - 1) * (b - 1) := by
  have hadd := numericalFrobenius_add_one (AddSubmonoid.closure ({a, b} : Set ℕ))
  rw [numericalFrobenius_closure_pair_int ha hb hcop] at hadd
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  apply Nat.cast_injective (R := ℤ)
  rw [← hadd]
  zify [ha1, hb1]
  ring

/-- When `1 < a` and `1 < b`, the submonoid `closure {a, b}` does not contain `1`, hence is
strictly smaller than `⊤`. -/
theorem closure_pair_ne_top {a b : ℕ} (ha : 1 < a) (hb : 1 < b) :
    AddSubmonoid.closure ({a, b} : Set ℕ) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({a, b} : Set ℕ) := by rw [htop]; trivial
  rw [mem_closure_pair] at h1
  obtain ⟨x, y, hxy⟩ := h1
  simp only [smul_eq_mul] at hxy
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rcases Nat.eq_zero_or_pos y with rfl | hy
    · omega
    · have : b ≤ y * b := Nat.le_mul_of_pos_left b hy
      omega
  · have : a ≤ x * a := Nat.le_mul_of_pos_left a hx
    omega

/-- Every two-generator numerical semigroup `closure {a, b}` with positive coprime `a, b` is
symmetric. -/
theorem isSymmetricNumerical_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
  · have htop : AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ := eq_top_iff.mpr fun n _ ↦ by
      simpa using nsmul_mem (subset_closure (by simp : (1 : ℕ) ∈ ({1, b} : Set ℕ))) n
    rw [htop]
    exact isSymmetricNumerical_top
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb1
    · have htop : AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ := eq_top_iff.mpr fun n _ ↦ by
        simpa using nsmul_mem (subset_closure (by simp : (1 : ℕ) ∈ ({a, 1} : Set ℕ))) n
      rw [htop]
      exact isSymmetricNumerical_top
    · rw [isSymmetricNumerical_iff]
      refine ⟨(isNumericalSemigroup_closure_pair_iff a b).mpr hcop, ?_⟩
      rw [numericalConductor_closure_pair ha1 hb1 hcop, numericalGenus_closure_pair ha hb hcop]
      have heven : Even ((a - 1) * (b - 1)) := by
        by_cases hae : Even a
        · obtain ⟨k, hk⟩ := hae
          have hbodd : ¬ Even b := by
            intro hbe
            have h2 : 2 ∣ Nat.gcd a b :=
              Nat.dvd_gcd ⟨k, by omega⟩ (even_iff_two_dvd.mp hbe)
            rw [hcop.gcd_eq_one] at h2
            omega
          rw [Nat.not_even_iff_odd] at hbodd
          obtain ⟨m, hm⟩ := hbodd
          have hb2 : b - 1 = 2 * m := by omega
          exact ⟨(a - 1) * m, by rw [hb2]; ring⟩
        · rw [Nat.not_even_iff_odd] at hae
          obtain ⟨k, hk⟩ := hae
          have ha2 : a - 1 = 2 * k := by omega
          exact ⟨k * (b - 1), by rw [ha2]; ring⟩
      obtain ⟨t, ht⟩ := heven
      omega

/-- Every numerical semigroup of embedding dimension `2` is symmetric. -/
theorem isSymmetricNumerical_of_embeddingDimension_eq_two
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hemb : embeddingDimension S = 2) :
    S.IsSymmetricNumerical := by
  obtain ⟨a, b, ha, hab, hcop, rfl⟩ :=
    isNumericalSemigroup_and_embeddingDimension_eq_two_iff.mp ⟨hS, hemb⟩
  exact isSymmetricNumerical_closure_pair (by omega) (by omega) hcop

/-- Equivalence between `AddSubmonoid.IsSymmetricNumerical` and the integer-complement reflection
condition: `S` is symmetric if and only if `S` is a numerical semigroup and `F(S) - x ∈ S`
(embedded in `ℤ`) for every integer `x ∉ S`. -/
theorem isSymmetricNumerical_iff_forall_int_sub_mem {S : AddSubmonoid ℕ} :
    S.IsSymmetricNumerical ↔
      S.IsNumericalSemigroup ∧
        ∀ x : ℤ, x ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) →
          S.numericalFrobenius - x ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
  constructor
  · intro hSym
    have hS : S.IsNumericalSemigroup := (isSymmetricNumerical_iff S).mp hSym |>.1
    refine ⟨hS, fun x hx ↦ ?_⟩
    have hadd := numericalFrobenius_add_one S
    by_cases hx0 : x < 0
    · refine ⟨(S.numericalFrobenius - x).toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
      exact mem_of_numericalConductor_le hS (by omega)
    · push Not at hx0
      set n : ℕ := x.toNat with hn_def
      have hnx : (n : ℤ) = x := Int.toNat_of_nonneg hx0
      have hnNotS : n ∉ S := fun hnS ↦ hx ⟨n, hnS, hnx⟩
      have hnLt : n < S.numericalConductor :=
        numericalGaps_subset_Iio_numericalConductor hS ((mem_numericalGaps S).mpr hnNotS)
      have hdual := (isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp hSym n hnLt
      have hmem : S.numericalConductor - 1 - n ∈ S := by
        by_contra hnot
        exact hnNotS (hdual.mpr hnot)
      refine ⟨S.numericalConductor - 1 - n, hmem, ?_⟩
      omega
  · rintro ⟨hS, hfor⟩
    rw [isSymmetricNumerical_iff_forall_mem_iff_notMem hS]
    intro n hn
    have hadd := numericalFrobenius_add_one S
    constructor
    · intro hnS hsubS
      have hne : S ≠ ⊤ := by
        intro htop
        subst htop
        rw [numericalConductor_top] at hn
        omega
      have hsum : n + (S.numericalConductor - 1 - n) = S.numericalConductor - 1 := by omega
      exact numericalConductor_sub_one_notMem hS hne (hsum ▸ S.add_mem hnS hsubS)
    · intro hnot
      have hx : ((S.numericalConductor - 1 - n : ℕ) : ℤ) ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
        rintro ⟨m, hmS, hmeq⟩
        have hm : m = S.numericalConductor - 1 - n := Int.ofNat.inj hmeq
        exact hnot (hm ▸ hmS)
      obtain ⟨m, hmS, hmeq⟩ := hfor _ hx
      have hm : m = n := by omega
      exact hm ▸ hmS

/-- For a symmetric numerical semigroup `S` and any integer `x : ℤ`, `x` lies in `S` if and only
if `F(S) - x` does not lie in `S`. -/
theorem mem_coe_image_iff_sub_notMem {S : AddSubmonoid ℕ}
    (hS : S.IsSymmetricNumerical) (x : ℤ) :
    x ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ↔
      S.numericalFrobenius - x ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
  obtain ⟨hNum, hfor⟩ := isSymmetricNumerical_iff_forall_int_sub_mem.mp hS
  constructor
  · rintro ⟨a, haS, rfl⟩ ⟨b, hbS, hbe⟩
    by_cases htop : S = ⊤
    · subst htop
      rw [numericalFrobenius_top] at hbe
      omega
    · have hadd := numericalFrobenius_add_one S
      have hc : 0 < S.numericalConductor := numericalConductor_pos hNum htop
      have hsum : a + b = S.numericalConductor - 1 := by omega
      exact numericalConductor_sub_one_notMem hNum htop (hsum ▸ S.add_mem haS hbS)
  · intro hnot
    by_contra hx
    exact hnot (hfor x hx)

end TwoGeneratorFrobeniusAndSymmetry

section RosalesRepresentation

/-- **Rosales's integer-complement lemma**: for coprime natural numbers `a, b > 1`, an integer
`x : ℤ` lies outside `closure {a, b}` if and only if `x = a * b - l * a - k * b` for some
nonzero natural numbers `l, k ∈ Set.univ \ {0}`. -/
theorem notMem_coe_closure_pair_iff {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (x : ℤ) :
    x ∉ ((↑) : ℕ → ℤ) '' (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) ↔
      ∃ l ∈ (Set.univ \ ({0} : Set ℕ)), ∃ k ∈ (Set.univ \ ({0} : Set ℕ)),
        x = (a : ℤ) * b - l * a - k * b := by
  have hSym : (AddSubmonoid.closure ({a, b} : Set ℕ)).IsSymmetricNumerical :=
    isSymmetricNumerical_closure_pair (by omega) (by omega) hcop
  have hFrob := numericalFrobenius_closure_pair_int ha hb hcop
  rw [mem_coe_image_iff_sub_notMem hSym x, not_not, hFrob]
  constructor
  · rintro ⟨s, hs, hseq⟩
    rw [SetLike.mem_coe, mem_closure_pair] at hs
    obtain ⟨l', k', rfl⟩ := hs
    simp only [smul_eq_mul] at hseq
    refine ⟨l' + 1, by simp, k' + 1, by simp, ?_⟩
    push_cast at hseq ⊢
    linarith
  · rintro ⟨l, hl, k, hk, rfl⟩
    simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and] at hl hk
    have hl1 : 1 ≤ l := Nat.pos_of_ne_zero hl
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    refine ⟨(l - 1) * a + (k - 1) * b,
      (mem_closure_pair _ _ _).mpr ⟨l - 1, k - 1, by simp [smul_eq_mul]⟩, ?_⟩
    zify [hl1, hk1]
    ring

/-- Positive-integer formulation of `notMem_coe_closure_pair_iff`: for coprime `a, b > 1`,
an integer `x : ℤ` lies outside `closure {a, b}` if and only if `x = a * b - l * a - k * b` for
some `l > 0` and `k > 0`. -/
theorem notMem_coe_closure_pair_iff_pos {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (hcop : a.Coprime b)
    (x : ℤ) :
    x ∉ ((↑) : ℕ → ℤ) '' (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) ↔
      ∃ l > (0 : ℕ), ∃ k > (0 : ℕ), x = (a : ℤ) * b - l * a - k * b := by
  rw [notMem_coe_closure_pair_iff ha hb hcop x]
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and, ← Nat.pos_iff_ne_zero]

/-- Specialization of `notMem_coe_closure_pair_iff` under the standing ordering `1 < a < b`. -/
theorem notMem_coe_closure_pair_iff_of_lt {a b : ℕ} (ha : 1 < a) (hab : a < b)
    (hcop : a.Coprime b) (x : ℤ) :
    x ∉ ((↑) : ℕ → ℤ) '' (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) ↔
      ∃ l ∈ (Set.univ \ ({0} : Set ℕ)), ∃ k ∈ (Set.univ \ ({0} : Set ℕ)),
        x = (a : ℤ) * b - l * a - k * b :=
  notMem_coe_closure_pair_iff ha (lt_trans ha hab) hcop x

/-- Natural-number formulation of `notMem_coe_closure_pair_iff_pos`: for coprime `a, b > 1`,
a natural number `n : ℕ` is a gap of `closure {a, b}` if and only if
`(n : ℤ) = a * b - l * a - k * b` for some `l > 0` and `k > 0`. -/
theorem notMem_closure_pair_iff_exists_pos {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) (n : ℕ) :
    n ∉ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      ∃ l > (0 : ℕ), ∃ k > (0 : ℕ), (n : ℤ) = (a : ℤ) * b - l * a - k * b := by
  have hiff : n ∉ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      (n : ℤ) ∉ ((↑) : ℕ → ℤ) '' (AddSubmonoid.closure ({a, b} : Set ℕ) : Set ℕ) := by
    simp only [Set.mem_image, SetLike.mem_coe, Nat.cast_inj, exists_eq_right]
  rw [hiff, notMem_coe_closure_pair_iff_pos ha hb hcop]

end RosalesRepresentation

section IsolatedGapsAndDualElements

/-- A natural number `x` is an *isolated gap* of `S : AddSubmonoid ℕ` if `x ∈ S.numericalGaps`
and both `x - 1 ∈ S` and `x + 1 ∈ S`. -/
def IsIsolatedGap (S : AddSubmonoid ℕ) (x : ℕ) : Prop :=
  x ∈ S.numericalGaps ∧ x - 1 ∈ S ∧ x + 1 ∈ S

/-- Definitional unfolding of `IsIsolatedGap`. -/
theorem isIsolatedGap_def (S : AddSubmonoid ℕ) (x : ℕ) :
    IsIsolatedGap S x ↔ x ∈ S.numericalGaps ∧ x - 1 ∈ S ∧ x + 1 ∈ S := by rfl

/-- Membership characterization of `IsIsolatedGap`. -/
@[simp, grind =]
theorem isIsolatedGap_iff {S : AddSubmonoid ℕ} {x : ℕ} :
    IsIsolatedGap S x ↔ x ∉ S ∧ x - 1 ∈ S ∧ x + 1 ∈ S := by
  rw [isIsolatedGap_def, mem_numericalGaps]

/-- Zero is never an isolated gap since `0 ∈ S`. -/
theorem not_isIsolatedGap_zero (S : AddSubmonoid ℕ) : ¬ IsIsolatedGap S 0 :=
  fun h ↦ ((isIsolatedGap_iff).mp h).1 S.zero_mem

/-- Every isolated gap is positive. -/
theorem IsIsolatedGap.pos {S : AddSubmonoid ℕ} {x : ℕ} (hx : IsIsolatedGap S x) : 0 < x := by
  by_contra h
  have hx0 : x = 0 := by omega
  subst hx0
  exact not_isIsolatedGap_zero S hx

/-- Integer-embedded characterization of isolated gaps: `x : ℕ` is an isolated gap of `S` if
and only if `(x : ℤ) ∉ S` while `(x : ℤ) - 1 ∈ S` and `(x : ℤ) + 1 ∈ S`. -/
theorem isIsolatedGap_iff_int {S : AddSubmonoid ℕ} {x : ℕ} :
    IsIsolatedGap S x ↔
      (x : ℤ) ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
        (x : ℤ) - 1 ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
        (x : ℤ) + 1 ∈ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
  rw [isIsolatedGap_iff]
  constructor
  · rintro ⟨hxNot, hxSub, hxAdd⟩
    have hxpos : 0 < x := by
      by_contra h
      have hx0 : x = 0 := by omega
      exact hxNot (hx0 ▸ S.zero_mem)
    refine ⟨?_, ⟨x - 1, hxSub, by omega⟩, ⟨x + 1, hxAdd, by omega⟩⟩
    rintro ⟨m, hmS, hmeq⟩
    exact hxNot (Int.ofNat.inj hmeq ▸ hmS)
  · rintro ⟨hxNot, ⟨a, haS, haeq⟩, ⟨b, hbS, hbeq⟩⟩
    refine ⟨fun hxS ↦ hxNot ⟨x, hxS, rfl⟩, ?_, ?_⟩
    · have ha : a = x - 1 := by omega
      exact ha ▸ haS
    · have hb : b = x + 1 := by omega
      exact hb ▸ hbS

/-- The set `I(S)` of all isolated gaps of an additive submonoid `S : AddSubmonoid ℕ`. -/
def isolatedGaps (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | IsIsolatedGap S x}

/-- Definitional unfolding of `isolatedGaps`. -/
theorem isolatedGaps_def (S : AddSubmonoid ℕ) :
    isolatedGaps S = {x : ℕ | IsIsolatedGap S x} := by rfl

/-- Membership characterization of `isolatedGaps`. -/
@[simp, grind =]
theorem mem_isolatedGaps_iff {S : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ isolatedGaps S ↔ x ∉ S ∧ x - 1 ∈ S ∧ x + 1 ∈ S := by
  rw [isolatedGaps_def, Set.mem_ofPred_eq, isIsolatedGap_iff]

/-- Every isolated gap of `S` is a gap of `S`. -/
theorem isolatedGaps_subset_numericalGaps (S : AddSubmonoid ℕ) :
    isolatedGaps S ⊆ S.numericalGaps :=
  fun _ hx ↦ (mem_numericalGaps S).mpr ((mem_isolatedGaps_iff).mp hx).1

/-- A numerical semigroup has finitely many isolated gaps. -/
theorem finite_isolatedGaps {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    (isolatedGaps S).Finite :=
  hS.finite_numericalGaps.subset (isolatedGaps_subset_numericalGaps S)

/-- The full submonoid `⊤ : AddSubmonoid ℕ` has no isolated gaps. -/
@[simp]
theorem isolatedGaps_top : isolatedGaps (⊤ : AddSubmonoid ℕ) = ∅ := by
  ext x
  simp

/-- For a proper symmetric numerical semigroup `S ≠ ⊤`, its Frobenius number `F(S).toNat` is
an isolated gap of `S`. -/
theorem frobenius_toNat_mem_isolatedGaps {S : AddSubmonoid ℕ} (hS : S.IsSymmetricNumerical)
    (hne : S ≠ ⊤) :
    S.numericalFrobenius.toNat ∈ isolatedGaps S := by
  have hNum : S.IsNumericalSemigroup := (isSymmetricNumerical_iff S).mp hS |>.1
  have hadd := numericalFrobenius_add_one S
  have hc : 0 < S.numericalConductor := numericalConductor_pos hNum hne
  have htoNat : S.numericalFrobenius.toNat = S.numericalConductor - 1 := by omega
  rw [mem_isolatedGaps_iff]
  refine ⟨numericalFrobenius_toNat_notMem hNum hne, ?_,
    mem_of_numericalConductor_le hNum (by omega)⟩
  have h1not : 1 ∉ S := by
    intro h1
    apply hne
    exact eq_top_iff.mpr fun n _ ↦ by simpa using nsmul_mem h1 n
  have h1lt : 1 < S.numericalConductor :=
    numericalGaps_subset_Iio_numericalConductor hNum ((mem_numericalGaps S).mpr h1not)
  have hdual := (isSymmetricNumerical_iff_forall_mem_iff_notMem hNum).mp hS 1 h1lt
  have hsub : S.numericalFrobenius.toNat - 1 = S.numericalConductor - 1 - 1 := by omega
  rw [hsub]
  by_contra hnot
  exact h1not (hdual.mpr hnot)

/-- For a proper symmetric numerical semigroup `S ≠ ⊤`, its Frobenius number `F(S).toNat` is
the greatest element of `isolatedGaps S`. -/
theorem isGreatest_isolatedGaps_frobenius_toNat {S : AddSubmonoid ℕ} (hS : S.IsSymmetricNumerical)
    (hne : S ≠ ⊤) :
    IsGreatest (isolatedGaps S) S.numericalFrobenius.toNat := by
  have hNum : S.IsNumericalSemigroup := (isSymmetricNumerical_iff S).mp hS |>.1
  have hadd := numericalFrobenius_add_one S
  have hc : 0 < S.numericalConductor := numericalConductor_pos hNum hne
  refine ⟨frobenius_toNat_mem_isolatedGaps hS hne, fun x hx ↦ ?_⟩
  have hxLt : x < S.numericalConductor :=
    numericalGaps_subset_Iio_numericalConductor hNum (isolatedGaps_subset_numericalGaps S hx)
  omega

/-- A numerical semigroup `S : AddSubmonoid ℕ` is *perfect* if it has no isolated gaps. -/
def IsPerfectNumerical (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ isolatedGaps S = ∅

/-- Definitional unfolding of `IsPerfectNumerical`. -/
theorem isPerfectNumerical_def (S : AddSubmonoid ℕ) :
    IsPerfectNumerical S ↔ S.IsNumericalSemigroup ∧ isolatedGaps S = ∅ := by rfl

/-- Characterization of `IsPerfectNumerical`. -/
@[simp, grind =]
theorem isPerfectNumerical_iff {S : AddSubmonoid ℕ} :
    IsPerfectNumerical S ↔ S.IsNumericalSemigroup ∧ isolatedGaps S = ∅ := by rfl

/-- The full submonoid `⊤ : AddSubmonoid ℕ` is a perfect numerical semigroup. -/
theorem isPerfectNumerical_top : IsPerfectNumerical (⊤ : AddSubmonoid ℕ) :=
  ⟨isNumericalSemigroup_top, isolatedGaps_top⟩

/-- The set `N(S) = {s ∈ S | (s : ℤ) < F(S)}` of sporadic (small) elements of `S`. -/
def sporadicElements (S : AddSubmonoid ℕ) : Set ℕ :=
  {s ∈ S | (s : ℤ) < S.numericalFrobenius}

/-- Definitional unfolding of `sporadicElements`. -/
theorem sporadicElements_def (S : AddSubmonoid ℕ) :
    sporadicElements S = {s ∈ S | (s : ℤ) < S.numericalFrobenius} := by rfl

/-- Membership characterization of `sporadicElements`. -/
@[simp, grind =]
theorem mem_sporadicElements_iff {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ sporadicElements S ↔ s ∈ S ∧ (s : ℤ) < S.numericalFrobenius := by rfl

/-- Every sporadic element of `S` belongs to `S`. -/
theorem sporadicElements_subset (S : AddSubmonoid ℕ) : sporadicElements S ⊆ (S : Set ℕ) :=
  fun _ hs ↦ hs.1

/-- For every `S : AddSubmonoid ℕ`, the set `sporadicElements S` is finite. -/
theorem finite_sporadicElements (S : AddSubmonoid ℕ) : (sporadicElements S).Finite := by
  have hadd := numericalFrobenius_add_one S
  exact (Set.finite_lt_nat S.numericalConductor).subset fun s hs ↦ by
    have hlt : (s : ℤ) < S.numericalFrobenius := ((mem_sporadicElements_iff).mp hs).2
    change s < S.numericalConductor
    omega

/-- The full submonoid `⊤ : AddSubmonoid ℕ` has no sporadic elements. -/
@[simp]
theorem sporadicElements_top : sporadicElements (⊤ : AddSubmonoid ℕ) = ∅ := by
  ext s
  simp only [mem_sporadicElements_iff, mem_top, numericalFrobenius_top, true_and,
    Set.mem_empty_iff_false, iff_false]
  omega

/-- The set `T(S) = {s ∈ N(S) | s - 1 ∉ S ∧ s + 1 ∉ S}` (with `s - 1 ∉ S` interpreted in `ℤ`,
expressed over `ℕ` as `∀ t ∈ S, t + 1 ≠ s` so that `0 ∈ T(S)` whenever `0 < F(S)` and
`1 ∉ S`). -/
def isolatedDualElements (S : AddSubmonoid ℕ) : Set ℕ :=
  {s ∈ sporadicElements S | (∀ t ∈ S, t + 1 ≠ s) ∧ s + 1 ∉ S}

/-- Definitional unfolding of `isolatedDualElements`. -/
theorem isolatedDualElements_def (S : AddSubmonoid ℕ) :
    isolatedDualElements S =
      {s ∈ sporadicElements S | (∀ t ∈ S, t + 1 ≠ s) ∧ s + 1 ∉ S} := by rfl

/-- Membership characterization of `isolatedDualElements`. -/
@[simp, grind =]
theorem mem_isolatedDualElements_iff {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ isolatedDualElements S ↔
      s ∈ sporadicElements S ∧ (∀ t ∈ S, t + 1 ≠ s) ∧ s + 1 ∉ S := by rfl

/-- Integer-embedded characterization of `T(S)`: `s ∈ isolatedDualElements S` if and only if
`s ∈ sporadicElements S` and neither `(s : ℤ) - 1` nor `(s : ℤ) + 1` lies in `S`. -/
theorem mem_isolatedDualElements_iff_int {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ isolatedDualElements S ↔
      s ∈ sporadicElements S ∧
        ((s : ℤ) - 1) ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) ∧
        ((s : ℤ) + 1) ∉ ((↑) : ℕ → ℤ) '' (S : Set ℕ) := by
  rw [mem_isolatedDualElements_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor
    · rintro h ⟨t, htS, hteq⟩
      exact h t htS (by omega)
    · intro h t htS hteq
      exact h ⟨t, htS, by omega⟩
  · constructor
    · rintro h ⟨t, htS, hteq⟩
      have ht : t = s + 1 := by omega
      exact h (ht ▸ htS)
    · intro h hs1
      exact h ⟨s + 1, hs1, by omega⟩

/-- Truncated-subtraction characterization of `T(S)`: `s ∈ isolatedDualElements S` if and only if
`s ∈ sporadicElements S`, `0 < s → s - 1 ∉ S`, and `s + 1 ∉ S`. -/
theorem mem_isolatedDualElements_iff_sub {S : AddSubmonoid ℕ} {s : ℕ} :
    s ∈ isolatedDualElements S ↔
      s ∈ sporadicElements S ∧ (0 < s → s - 1 ∉ S) ∧ s + 1 ∉ S := by
  rw [mem_isolatedDualElements_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h hs0 hsub
    exact h (s - 1) hsub (by omega)
  · intro h t htS hteq
    have hst : s - 1 = t := by omega
    exact h (by omega) (hst ▸ htS)

/-- For every `S : AddSubmonoid ℕ`, the set `isolatedDualElements S` is finite. -/
theorem finite_isolatedDualElements (S : AddSubmonoid ℕ) : (isolatedDualElements S).Finite :=
  (finite_sporadicElements S).subset fun _ hs ↦ hs.1

/-- The full submonoid `⊤ : AddSubmonoid ℕ` has empty `isolatedDualElements`. -/
@[simp]
theorem isolatedDualElements_top : isolatedDualElements (⊤ : AddSubmonoid ℕ) = ∅ := by
  ext s
  simp

/-- For every proper numerical semigroup `S ≠ ⊤`, `0` lies in `isolatedDualElements S`. -/
theorem zero_mem_isolatedDualElements {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    0 ∈ isolatedDualElements S := by
  have h1not : 1 ∉ S := by
    intro h1
    apply hne
    exact eq_top_iff.mpr fun n _ ↦ by simpa using nsmul_mem h1 n
  have h1lt : 1 < S.numericalConductor :=
    numericalGaps_subset_Iio_numericalConductor hS ((mem_numericalGaps S).mpr h1not)
  have hadd := numericalFrobenius_add_one S
  rw [mem_isolatedDualElements_iff, mem_sporadicElements_iff]
  exact ⟨⟨S.zero_mem, by omega⟩, fun t _ ↦ by omega, by simpa using h1not⟩

/-- The set `I_{i,m}(S) = {s ∈ I(S) | s ≡ i [MOD m]}` of isolated gaps of `S` congruent to `i`
modulo `m`. -/
def isolatedGapsMod (S : AddSubmonoid ℕ) (i m : ℕ) : Set ℕ :=
  {s ∈ isolatedGaps S | s ≡ i [MOD m]}

/-- Definitional unfolding of `isolatedGapsMod`. -/
theorem isolatedGapsMod_def (S : AddSubmonoid ℕ) (i m : ℕ) :
    isolatedGapsMod S i m = {s ∈ isolatedGaps S | s ≡ i [MOD m]} := by rfl

/-- Membership characterization of `isolatedGapsMod`. -/
@[simp, grind =]
theorem mem_isolatedGapsMod_iff {S : AddSubmonoid ℕ} {i m s : ℕ} :
    s ∈ isolatedGapsMod S i m ↔ s ∈ isolatedGaps S ∧ s ≡ i [MOD m] := by rfl

/-- Every element of `isolatedGapsMod S i m` is an isolated gap of `S`. -/
theorem isolatedGapsMod_subset_isolatedGaps (S : AddSubmonoid ℕ) (i m : ℕ) :
    isolatedGapsMod S i m ⊆ isolatedGaps S :=
  fun _ hs ↦ hs.1

/-- A numerical semigroup has finitely many isolated gaps in any residue class modulo `m`. -/
theorem finite_isolatedGapsMod {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (i m : ℕ) :
    (isolatedGapsMod S i m).Finite :=
  (finite_isolatedGaps hS).subset (isolatedGapsMod_subset_isolatedGaps S i m)

/-- When `m ∈ S`, every multiple of `m` belongs to `S`, so `isolatedGapsMod S 0 m = ∅`. -/
theorem isolatedGapsMod_zero_of_mem {S : AddSubmonoid ℕ} {m : ℕ} (hm : m ∈ S) :
    isolatedGapsMod S 0 m = ∅ := by
  ext s
  simp only [mem_isolatedGapsMod_iff, mem_isolatedGaps_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro ⟨hsNot, _, _⟩ hmod
  have hdvd : m ∣ s := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
  obtain ⟨k, rfl⟩ := hdvd
  have hkS : m * k ∈ S := by
    rw [mul_comm]
    simpa [smul_eq_mul] using nsmul_mem hm k
  exact hsNot hkS

end IsolatedGapsAndDualElements

section Benchmarks

/-- Benchmark: the only isolated gap of `⟨2, 3⟩` is `1`. -/
theorem isolatedGaps_closure_two_three :
    isolatedGaps (AddSubmonoid.closure ({2, 3} : Set ℕ)) = {1} := by
  ext x
  simp only [mem_isolatedGaps_iff, mem_closure_two_three_iff, Set.mem_singleton_iff]
  omega

/-- Benchmark: the only element of `T(⟨2, 3⟩)` is `0`. -/
theorem isolatedDualElements_closure_two_three :
    isolatedDualElements (AddSubmonoid.closure ({2, 3} : Set ℕ)) = {0} := by
  have hfrob : (AddSubmonoid.closure ({2, 3} : Set ℕ)).numericalFrobenius = 1 := by
    have h := numericalFrobenius_closure_pair_int (a := 2) (b := 3) (by omega) (by omega)
      (by decide)
    norm_num at h
    exact h
  ext s
  simp only [mem_isolatedDualElements_iff, mem_sporadicElements_iff, mem_closure_two_three_iff,
    hfrob, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨_, hs1⟩, _, _⟩
    omega
  · rintro rfl
    exact ⟨⟨by omega, by omega⟩, fun t _ ↦ by omega, by omega⟩

end Benchmarks

end Papers.arxiv_2406_09848
