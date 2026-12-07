module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, "The number of solutions of a
   random system of polynomials over a finite field", arXiv:2409.06866v2 (2026-01-24),
   https://arxiv.org/abs/2409.06866v2. Original paper copyright (c) 2024-2026 Ritik Jain, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2409_06866.Defs

/-!
# Random Polynomial Systems over Finite Commutative Rings

This module formalizes the expectation theory for the number of common solutions of uniformly
random systems of multivariate polynomials over an arbitrary finite commutative ring `R`, sampled
from submodules of `R[X₁, …, Xₙ]` that extend `R` (or more generally contain `1`), in both the
finitely generated (`uniformCounting`) and asymptotic truncation-density (`HasTupleDensity`,
`tupleDensity`) settings, together with sharp `= 1 ↔ n = m` characterizations, level-set identities,
and concrete witnesses and counterexamples over `ZMod 4`.

## Main declarations

All declarations below live in `namespace Papers.arxiv_2409_06866`.

* `one_le_finrank_of_extendsRing`, `natCard_vanishingAt_eq_pow`,
  `cast_natCard_vanishingAt_eq_zpow`: positive rank over nontrivial rings and
  cardinality `|R|^{rank K - 1}` of `{f ∈ K | f(p) = 0}` for finitely generated `K` extending `R`.
* `uniformCounting_vanishingAt_ring_real`, `uniformCounting_allVanishingAt_of_one_mem`,
  `uniformCounting_allVanishingAt_ring_real`: point-vanishing probability `1 / |R|`
  and `m`-tuple simultaneous vanishing probability `(|R| ^ m)⁻¹` under `uniformCounting`.
* `hasTupleDensity_allVanishingAt_of_one_mem`, `hasTupleDensity_allVanishingAt_ring`,
  `tupleDensity_allVanishingAt_ring_eq`, `hasTupleDensity_vanishingAt_ring`,
  `tupleDensity_vanishingAt_ring_eq`: asymptotic tuple densities `1 / |R|` and
  `(|R| ^ m)⁻¹` of vanishing sets for arbitrary submodules extending `R`.
* `integral_solutionCount_of_one_mem`, `integral_solutionCount_ring_eq_zpow`,
  `integral_solutionCount_ring_eq_one`, `integral_solutionCount_ring_eq_one_iff`,
  `integral_degreeTrunc_solutionCount_eq_zpow`,
  `tendsto_integral_degreeTrunc_solutionCount_eq_zpow`: expected solution count
  `|R|^{n - m}` (`= 1` when `n = m`, and `= 1 ↔ n = m` over nontrivial `R`).
* `integral_solutionCount_eq_sum_mul_solutionLevelSet`,
  `sum_mul_uniformCounting_solutionLevelSet_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_of_one_mem`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_one`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_one_iff`: weighted level-set expectation
  sums `∑_{r = 0}^{|R|^n} r · μ(A_r) = |R|^{n - m}` and
  `∑_{r = 0}^{|R|^n} r · d_m(A_r) = |R|^{n - m}` (`= 1 ↔ n = m` over nontrivial `R`).
* `sum_uniformCounting_solutionLevelSet_eq_one`, `sum_tupleDensity_solutionLevelSet_eq_one`,
  `counterexampleRemark44Finite`, `counterexampleRemark44Infinite`:
  unweighted level-set partition sums equal `1`, with `ZMod 4` counterexamples to Remark 4.4.
* `nonFreeTruncExampleBasis`, `nonFreeTruncExampleSubmodule`,
  `linearIndependent_nonFreeTruncExampleBasis`, `extendsRing_nonFreeTruncExampleSubmodule`,
  `not_moduleFinite_nonFreeTruncExampleSubmodule`,
  `natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one`,
  `counterexampleDegreeTruncNotFree`: free infinitely generated `ZMod 4`-submodule
  extending `ZMod 4` whose degree-`1` truncation has cardinality `8` and is not free over `ZMod 4`.
* `zmod_four_restrictTotalDegree_two_two_witness`, `zmod_four_top_two_two_witness`,
  `zmod_four_restrictTotalDegree_two_one_witness`, `zmod_four_top_two_one_witness`:
  intended-domain instantiations on `R = ZMod 4`.

## Source correspondence

* **Abstract, Section 1**, and **Theorem 2**: `integral_solutionCount_of_one_mem`,
  `integral_solutionCount_ring_eq_zpow`, `integral_solutionCount_ring_eq_one`,
  `integral_solutionCount_ring_eq_one_iff`, `tendsto_integral_degreeTrunc_solutionCount_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`, `sum_mul_tupleDensity_solutionLevelSet_eq_one`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_one_iff`.
* **Section 2**: `nonFreeTruncExampleBasis`, `nonFreeTruncExampleSubmodule`,
  `linearIndependent_nonFreeTruncExampleBasis`,
  `natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one`, `counterexampleDegreeTruncNotFree`.
* **Section 4, Lemma 4.1**: `one_le_finrank_of_extendsRing`, `natCard_vanishingAt_eq_pow`,
  `cast_natCard_vanishingAt_eq_zpow`.
* **Section 4, Lemma 4.2**: `uniformCounting_vanishingAt_ring_real`,
  `uniformCounting_allVanishingAt_ring_real`.
* **Section 4, Lemma 4.3**: `hasTupleDensity_vanishingAt_ring`,
  `tupleDensity_vanishingAt_ring_eq`, `hasTupleDensity_allVanishingAt_ring`,
  `tupleDensity_allVanishingAt_ring_eq`, `counterexampleDegreeTruncNotFree`.
* **Section 4, Proof of Theorem 2**: `integral_solutionCount_of_one_mem`,
  `integral_solutionCount_ring_eq_zpow`, `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`.
* **Section 4, Remark 4.4**: `sum_mul_uniformCounting_solutionLevelSet_eq_zpow`,
  `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`, `sum_uniformCounting_solutionLevelSet_eq_one`,
  `sum_tupleDensity_solutionLevelSet_eq_one`, `counterexampleRemark44Finite`,
  `counterexampleRemark44Infinite`.
-/

public section

open MvPolynomial
open scoped Papers.arxiv_2409_06866

namespace Papers.arxiv_2409_06866

/-! ### Vanishing fiber cardinality for finitely generated submodules extending `R` -/

section VanishingCardinality

private lemma natCard_free_eq_pow_finrank {R M : Type*} [CommRing R] [Fintype R] [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] :
    Nat.card M = Fintype.card R ^ Module.finrank R M := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton M := Module.subsingleton R M
    have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    rw [hcardR, one_pow]
    exact Nat.card_unique
  · let b := Module.Free.chooseBasis R M
    let e : M ≃ (Module.Free.ChooseBasisIndex R M → R) :=
      b.repr.toEquiv.trans Finsupp.equivFunOnFinite
    rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.finrank_eq_card_chooseBasisIndex]

/-- Over a nontrivial commutative ring `R`, any finitely generated submodule
`K ⊆ R[X₁, …, Xₙ]` that extends `R` has `Module.finrank R K ≥ 1`. -/
theorem one_le_finrank_of_extendsRing {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K) :
    1 ≤ Module.finrank R K := by
  have : Module.Free R K := hK.free
  have : Nontrivial K := ⟨⟨0, ⟨1, hK.one_mem⟩, fun h ↦ zero_ne_one (congr_arg Subtype.val h)⟩⟩
  exact (Module.finrank_pos_iff_of_free (R := R) (M := K)).mpr inferInstance

/-- For a finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R`
and any point `p : Fin n → R`, the vanishing fiber `{f : K // eval p f.1 = 0}` has cardinality
`|R| ^ (Module.finrank R K - 1)`. -/
theorem natCard_vanishingAt_eq_pow {R : Type*} [CommRing R] [Fintype R] {n : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K)
    (p : Fin n → R) :
    Nat.card {f : K // MvPolynomial.eval p f.1 = 0} =
      Fintype.card R ^ (Module.finrank R K - 1) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton K := Module.subsingleton R K
    have : Unique {f : K // MvPolynomial.eval p f.1 = 0} :=
      { default := ⟨0, by simp⟩
        uniq := fun x ↦ Subsingleton.elim x _ }
    have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    rw [hcardR, one_pow, Nat.card_unique]
  · have : Module.Free R K := hK.free
    have h1le : 1 ≤ Module.finrank R K := one_le_finrank_of_extendsRing hK
    have hK_card : Nat.card K = Fintype.card R ^ Module.finrank R K :=
      natCard_free_eq_pow_finrank (R := R) (M := K)
    have hmul :
        Nat.card {f : K // MvPolynomial.eval p f.1 = 0} * Fintype.card R =
          Fintype.card R ^ (Module.finrank R K - 1) * Fintype.card R := by
      calc
        Nat.card {f : K // MvPolynomial.eval p f.1 = 0} * Fintype.card R =
            Nat.card {f : K // MvPolynomial.eval p f.1 = 0} * Nat.card R := by
          rw [Nat.card_eq_fintype_card (α := R)]
        _ = Nat.card K := (natCard_eq_natCard_vanishingAt_mul hK.one_mem p).symm
        _ = Fintype.card R ^ Module.finrank R K := hK_card
        _ = Fintype.card R ^ (Module.finrank R K - 1 + 1) := by rw [Nat.sub_add_cancel h1le]
        _ = Fintype.card R ^ (Module.finrank R K - 1) * Fintype.card R := pow_succ _ _
    exact Nat.mul_right_cancel Fintype.card_pos hmul

/-- Real-valued integer-power formulation of the vanishing fiber cardinality: for a finitely
generated submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R` and any point
`p : Fin n → R`, `(Nat.card {f : K // eval p f.1 = 0} : ℝ) = |R| ^ ((Module.finrank R K : ℤ) - 1)`.
-/
theorem cast_natCard_vanishingAt_eq_zpow {R : Type*} [CommRing R] [Fintype R] {n : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K)
    (p : Fin n → R) :
    (Nat.card {f : K // MvPolynomial.eval p f.1 = 0} : ℝ) =
      (Fintype.card R : ℝ) ^ ((Module.finrank R K : ℤ) - 1) := by
  rw [natCard_vanishingAt_eq_pow hK p, Nat.cast_pow]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨0, fun x ↦ Subsingleton.elim x 0⟩
    simp [hcardR]
  · have h1le : 1 ≤ Module.finrank R K := one_le_finrank_of_extendsRing hK
    rw [← zpow_natCast, Nat.cast_sub h1le, Nat.cast_one]

end VanishingCardinality

/-! ### Vanishing probabilities and asymptotic tuple densities -/

section VanishingProbabilityAndDensity

/-- Under `uniformCounting K` for a finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` extending a
finite commutative ring `R`, the probability that a random polynomial in `K` vanishes at a fixed
point `p : Fin n → R` equals `1 / |R|`. -/
theorem uniformCounting_vanishingAt_ring_real {R : Type*} [CommRing R] [Fintype R] {n : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K)
    (p : Fin n → R) :
    (uniformCounting K).real {f : K | MvPolynomial.eval p f.1 = 0} =
      1 / (Fintype.card R : ℝ) := by
  have : Finite K := Module.finite_of_finite R
  have : Module.Free R K := hK.free
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hset :
      (Nat.card ↥{f : K | MvPolynomial.eval p f.1 = 0} : ℝ) =
        (Fintype.card R : ℝ) ^ ((Module.finrank R K : ℤ) - 1) :=
    cast_natCard_vanishingAt_eq_zpow hK p
  have hK_card : (Nat.card K : ℝ) = (Fintype.card R : ℝ) ^ Module.finrank R K := by
    rw [natCard_free_eq_pow_finrank (R := R) (M := K), Nat.cast_pow]
  rw [uniformCounting_real_apply, hset, hK_card, zpow_sub₀ hR0, zpow_natCast,
    zpow_one, div_right_comm, div_self (pow_ne_zero _ hR0)]

/-- Under `uniformCounting (Fin m → L)` for any finitely generated submodule `L ⊆ R[X₁, …, Xₙ]`
over a finite commutative ring `R` with `1 ∈ L`, the probability that `m` independent random
polynomials all vanish at `p : Fin n → R` equals `((Fintype.card R : ℝ) ^ m)⁻¹`. -/
theorem uniformCounting_allVanishingAt_of_one_mem {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {L : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R L]
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ L) (p : Fin n → R) :
    (uniformCounting (Fin m → L)).real
        {f : Fin m → L | ∀ i, MvPolynomial.eval p (f i).1 = 0} =
      ((Fintype.card R : ℝ) ^ m)⁻¹ := by
  have : Finite L := Module.finite_of_finite R
  simpa [uniformCounting_vanishingAt_of_one_mem h1 p, inv_pow] using
    uniformCounting_real_pi_forall
      (fun _ : Fin m ↦ ({g : L | MvPolynomial.eval p g.1 = 0} : Set L))

/-- Under `uniformCounting (Fin m → K)` for a finitely generated submodule `K ⊆ R[X₁, …, Xₙ]`
extending a finite commutative ring `R`, the probability that `m` independent random polynomials
simultaneously vanish at `p : Fin n → R` equals `((Fintype.card R : ℝ) ^ m)⁻¹`. -/
theorem uniformCounting_allVanishingAt_ring_real {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K)
    (p : Fin n → R) :
    (uniformCounting (Fin m → K)).real
        {f : Fin m → K | ∀ i, MvPolynomial.eval p (f i).1 = 0} =
      ((Fintype.card R : ℝ) ^ m)⁻¹ := by
  have : Finite K := Module.finite_of_finite R
  simpa [uniformCounting_vanishingAt_ring_real hK p, inv_pow] using
    uniformCounting_real_pi_forall
      (fun _ : Fin m ↦ ({g : K | MvPolynomial.eval p g.1 = 0} : Set K))

/-- Over a finite commutative ring `R`, for any submodule `M ⊆ R[X₁, …, Xₙ]` containing `1`
(whether finitely or infinitely generated) and any point `p : Fin n → R`, the set of `m`-tuples in
`M^m` simultaneously vanishing at `p` has asymptotic tuple density `((Fintype.card R : ℝ) ^ m)⁻¹`.
-/
theorem hasTupleDensity_allVanishingAt_of_one_mem {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {M : Submodule R (MvPolynomial (Fin n) R)} (h1 : (1 : MvPolynomial (Fin n) R) ∈ M)
    (p : Fin n → R) :
    HasTupleDensity M m {f : Fin m → M | ∀ i, MvPolynomial.eval p (f i).1 = 0}
      (((Fintype.card R : ℝ) ^ m)⁻¹) := by
  have hconst :
      degreeTruncDensityAt M m {f : Fin m → M | ∀ i, MvPolynomial.eval p (f i).1 = 0} =
        fun _ ↦ ((Fintype.card R : ℝ) ^ m)⁻¹ := by
    ext t
    rw [degreeTruncDensityAt_def]
    exact uniformCounting_allVanishingAt_of_one_mem (one_mem_degreeTrunc h1 t) p
  rw [hasTupleDensity_def, hconst]
  exact tendsto_const_nhds

/-- Over a finite commutative ring `R`, for any submodule `M ⊆ R[X₁, …, Xₙ]` extending `R`
(including infinitely generated submodules) and any point `p : Fin n → R`, the set of `m`-tuples in
`M^m` simultaneously vanishing at `p` has asymptotic tuple density `((Fintype.card R : ℝ) ^ m)⁻¹`.
-/
theorem hasTupleDensity_allVanishingAt_ring {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {M : Submodule R (MvPolynomial (Fin n) R)} (hM : ExtendsRing M) (p : Fin n → R) :
    HasTupleDensity M m {f : Fin m → M | ∀ i, MvPolynomial.eval p (f i).1 = 0}
      (((Fintype.card R : ℝ) ^ m)⁻¹) :=
  hasTupleDensity_allVanishingAt_of_one_mem hM.one_mem p

/-- Evaluation of `tupleDensity` on the simultaneous vanishing set `{f : Fin m → M | ∀ i, f_i(p) =
0}` for any submodule `M ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R`. -/
theorem tupleDensity_allVanishingAt_ring_eq {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {M : Submodule R (MvPolynomial (Fin n) R)} (hM : ExtendsRing M) (p : Fin n → R) :
    tupleDensity M m {f : Fin m → M | ∀ i, MvPolynomial.eval p (f i).1 = 0} =
      ((Fintype.card R : ℝ) ^ m)⁻¹ :=
  (hasTupleDensity_allVanishingAt_ring hM p).tupleDensity_eq

/-- Over a finite commutative ring `R`, for any submodule `M ⊆ R[X₁, …, Xₙ]` extending `R`
(covering both finitely generated and infinitely generated submodules) and any point
`p : Fin n → R`, the vanishing set `{f : Fin 1 → M | eval p (f 0).1 = 0}` has asymptotic tuple
density `1 / |R|`. -/
theorem hasTupleDensity_vanishingAt_ring {R : Type*} [CommRing R] [Fintype R] {n : ℕ}
    {M : Submodule R (MvPolynomial (Fin n) R)} (hM : ExtendsRing M) (p : Fin n → R) :
    HasTupleDensity M 1 {f : Fin 1 → M | MvPolynomial.eval p (f 0).1 = 0}
      (1 / (Fintype.card R : ℝ)) := by
  have hset :
      ({f : Fin 1 → M | MvPolynomial.eval p (f 0).1 = 0} : Set (Fin 1 → M)) =
        {f : Fin 1 → M | ∀ i : Fin 1, MvPolynomial.eval p (f i).1 = 0} := by
    ext f; simp [Fin.forall_fin_one]
  rw [hset, one_div, ← pow_one (Fintype.card R : ℝ)]
  exact hasTupleDensity_allVanishingAt_ring hM p

/-- Over a finite commutative ring `R`, for any submodule `M ⊆ R[X₁, …, Xₙ]` extending `R`
(including infinitely generated submodules) and any point `p : Fin n → R`, `tupleDensity M 1` of
the vanishing set `{f : Fin 1 → M | eval p (f 0).1 = 0}` equals `1 / |R|`. -/
theorem tupleDensity_vanishingAt_ring_eq {R : Type*} [CommRing R] [Fintype R] {n : ℕ}
    {M : Submodule R (MvPolynomial (Fin n) R)} (hM : ExtendsRing M) (p : Fin n → R) :
    tupleDensity M 1 {f : Fin 1 → M | MvPolynomial.eval p (f 0).1 = 0} =
      1 / (Fintype.card R : ℝ) :=
  (hasTupleDensity_vanishingAt_ring hM p).tupleDensity_eq

end VanishingProbabilityAndDensity

/-! ### Expected number of common solutions over a finite commutative ring -/

section ExpectedSolutions

/-- For any finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` over a finite commutative ring `R`
containing `1` (without requiring `K` to be free), the expected number of common solutions of `m`
uniformly random polynomials in `K` equals `|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem integral_solutionCount_of_one_mem {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K]
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ K) :
    ∫ f, (solutionCount K m f : ℝ) ∂(uniformCounting (Fin m → K)) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
  have : Finite K := Module.finite_of_finite R
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [cast_solutionCount_eq_sum_indicator K m]
  rw [integral_uniformCounting_finset_sum]
  have hterm :
      ∀ p : Fin n → R,
        ∫ f, ({g : Fin m → K | ∀ i, MvPolynomial.eval p (g i).1 = 0} :
            Set (Fin m → K)).indicator (fun _ ↦ (1 : ℝ)) f
          ∂(uniformCounting (Fin m → K)) =
          ((Fintype.card R : ℝ) ^ m)⁻¹ := fun p ↦ by
    rw [integral_uniformCounting_indicator_one,
      uniformCounting_allVanishingAt_of_one_mem h1 p]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, zpow_sub₀ hR0, zpow_natCast, zpow_natCast, div_eq_mul_inv]

/-- For a finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R`,
the expected number of common solutions of `m` uniformly random polynomials in `K` equals
`|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem integral_solutionCount_ring_eq_zpow {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K) :
    ∫ f, (solutionCount K m f : ℝ) ∂(uniformCounting (Fin m → K)) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) :=
  integral_solutionCount_of_one_mem hK.one_mem

/-- When the number of equations equals the number of variables (`m = n`), a random system of `n`
polynomials from a finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative
ring `R` has expected solution count equal to `1`, regardless of `R`. -/
theorem integral_solutionCount_ring_eq_one {R : Type*} [CommRing R] [Finite R] {n : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K) :
    ∫ f, (solutionCount K n f : ℝ) ∂(uniformCounting (Fin n → K)) = 1 := by
  cases nonempty_fintype R
  rw [integral_solutionCount_ring_eq_zpow hK, sub_self, zpow_zero]

/-- Over a nontrivial finite commutative ring `R`, a random system of `m` polynomials from a
finitely generated submodule `K ⊆ R[X₁, …, Xₙ]` extending `R` has expected solution count equal to
`1` if and only if `n = m`. -/
theorem integral_solutionCount_ring_eq_one_iff {R : Type*} [CommRing R] [Finite R] [Nontrivial R]
    {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K] (hK : ExtendsRing K) :
    ∫ f, (solutionCount K m f : ℝ) ∂(uniformCounting (Fin m → K)) = 1 ↔
      n = m := by
  cases nonempty_fintype R
  rw [integral_solutionCount_ring_eq_zpow hK,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.mpr Fintype.one_lt_card.ne'),
    sub_eq_zero, Nat.cast_inj]

/-- For any submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R` and every degree
cutoff `t : ℕ`, the expected number of common solutions on the finite truncation `degreeTrunc K t`
equals `|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem integral_degreeTrunc_solutionCount_eq_zpow {R : Type*} [CommRing R] [Fintype R] {n m : ℕ}
    {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) (t : ℕ) :
    ∫ f, (solutionCount (degreeTrunc K t) m f : ℝ)
        ∂(uniformCounting (Fin m → degreeTrunc K t)) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) :=
  integral_solutionCount_of_one_mem (one_mem_degreeTrunc hK.one_mem t)

/-- For any submodule `K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R` (without any
finite-generation assumption), the expected solution counts on the total-degree truncations
`degreeTrunc K t` converge as `t → ∞` to `|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem tendsto_integral_degreeTrunc_solutionCount_eq_zpow {R : Type*} [CommRing R] [Fintype R]
    {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    Filter.Tendsto
      (fun t : ℕ ↦ ∫ f, (solutionCount (degreeTrunc K t) m f : ℝ)
        ∂(uniformCounting (Fin m → degreeTrunc K t)))
      Filter.atTop (nhds ((Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)))) := by
  simp_rw [integral_degreeTrunc_solutionCount_eq_zpow hK]
  exact tendsto_const_nhds

end ExpectedSolutions

/-! ### Level-set expectation decompositions, partition sums, and Remark 4.4 counterexamples -/

section LevelSetSumsAndRemark

/-- Over a finite commutative semiring `R`, the expectation of `solutionCount L m` on any finitely
generated submodule `L ⊆ R[X₁, …, Xₙ]` decomposes as the weighted level-set sum
`∑ r ∈ Finset.Iic (|R| ^ n), r * (uniformCounting (Fin m → L)).real (solutionLevelSet L m r)`. -/
theorem integral_solutionCount_eq_sum_mul_solutionLevelSet {R : Type*} [CommSemiring R] [Fintype R]
    {n m : ℕ} (L : Submodule R (MvPolynomial (Fin n) R)) [Module.Finite R L] :
    ∫ f, (solutionCount L m f : ℝ) ∂(uniformCounting (Fin m → L)) =
      ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) *
          (uniformCounting (Fin m → L)).real (solutionLevelSet L m r) := by
  let _ : MeasurableSpace (Fin m → L) := ⊤
  have : Finite L := Module.finite_of_finite R
  have hpt :
      ∀ f : Fin m → L,
        (solutionCount L m f : ℝ) =
          ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
            (r : ℝ) * (solutionLevelSet L m r).indicator (fun _ ↦ (1 : ℝ)) f := fun f ↦ by
    have hmem : solutionCount L m f ∈ Finset.Iic (Fintype.card R ^ n) :=
      Finset.mem_Iic.mpr (solutionCount_le_card_pow L m f)
    rw [Finset.sum_eq_single (solutionCount L m f)]
    · rw [Set.indicator_of_mem (mem_solutionLevelSet_iff.mpr rfl), mul_one]
    · intro r _ hr
      have hnot : f ∉ solutionLevelSet L m r := by
        rw [mem_solutionLevelSet_iff]
        exact hr.symm
      rw [Set.indicator_of_notMem hnot, mul_zero]
    · intro hnot
      exact False.elim (hnot hmem)
  simp_rw [hpt]
  rw [integral_uniformCounting_finset_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_uniformCounting_indicator_one]

/-- Repaired finite-module level-set expectation identity: for a finitely generated submodule
`K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R`, the weighted level-set sum
`∑ r ∈ Finset.Iic (|R| ^ n), r * μ(solutionLevelSet K m r)` equals `|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem sum_mul_uniformCounting_solutionLevelSet_eq_zpow {R : Type*} [CommRing R] [Fintype R]
    {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} [Module.Finite R K]
    (hK : ExtendsRing K) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) *
          (uniformCounting (Fin m → K)).real (solutionLevelSet K m r) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
  rw [← integral_solutionCount_eq_sum_mul_solutionLevelSet K,
    integral_solutionCount_ring_eq_zpow hK]

/-- For any submodule `K ⊆ R[X₁, …, Xₙ]` over a finite commutative ring `R` with `1 ∈ K` (without
requiring `K` to be finitely generated or free), the asymptotic-density expectation
`∑ r ∈ Finset.Iic (|R| ^ n), r * tupleDensity K m (solutionLevelSet K m r)` equals
`|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_of_one_mem {R : Type*} [CommRing R] [Fintype R]
    {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)}
    (h1 : (1 : MvPolynomial (Fin n) R) ∈ K) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) * tupleDensity K m (solutionLevelSet K m r) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) := by
  obtain ⟨T₀, hT₀⟩ := eventually_degreeTruncDensityAt_solutionLevelSet_eq_tupleDensity K m
  have hsum :
      (∑ r ∈ Finset.Iic (Fintype.card R ^ n),
          (r : ℝ) * tupleDensity K m (solutionLevelSet K m r)) =
        ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
          (r : ℝ) *
            (uniformCounting (Fin m → degreeTrunc K T₀)).real
              (solutionLevelSet (degreeTrunc K T₀) m r) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← hT₀ T₀ le_rfl r, degreeTruncDensityAt_solutionLevelSet]
  rw [hsum, ← integral_solutionCount_eq_sum_mul_solutionLevelSet (degreeTrunc K T₀),
    integral_solutionCount_of_one_mem (one_mem_degreeTrunc h1 T₀)]

/-- General and repaired infinite-module level-set expectation identity: for any submodule
`K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R` (finitely or infinitely generated), the
asymptotic-density expectation `∑ r ∈ Finset.Iic (|R| ^ n), r * tupleDensity K m (solutionLevelSet
K m r)` equals `|R| ^ ((n : ℤ) - (m : ℤ))`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_eq_zpow {R : Type*} [CommRing R] [Fintype R]
    {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) * tupleDensity K m (solutionLevelSet K m r) =
      (Fintype.card R : ℝ) ^ ((n : ℤ) - (m : ℤ)) :=
  sum_mul_tupleDensity_solutionLevelSet_of_one_mem hK.one_mem

/-- Square-system specialization (`m = n`) of the asymptotic-density expectation: for any submodule
`K ⊆ R[X₁, …, Xₙ]` extending a finite commutative ring `R`, `∑ r ∈ Finset.Iic (|R| ^ n),
r * tupleDensity K n (solutionLevelSet K n r) = 1`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_eq_one {R : Type*} [CommRing R] [Fintype R]
    {n : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) * tupleDensity K n (solutionLevelSet K n r) = 1 := by
  rw [sum_mul_tupleDensity_solutionLevelSet_eq_zpow hK, sub_self, zpow_zero]

/-- Over a nontrivial finite commutative ring `R`, for any submodule `K ⊆ R[X₁, …, Xₙ]` extending
`R`, the asymptotic-density expectation `∑ r ∈ Finset.Iic (|R| ^ n), r * tupleDensity K m
(solutionLevelSet K m r)` equals `1` if and only if `n = m`. -/
theorem sum_mul_tupleDensity_solutionLevelSet_eq_one_iff {R : Type*} [CommRing R] [Fintype R]
    [Nontrivial R] {n m : ℕ} {K : Submodule R (MvPolynomial (Fin n) R)} (hK : ExtendsRing K) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (r : ℝ) * tupleDensity K m (solutionLevelSet K m r) = 1 ↔ n = m := by
  rw [sum_mul_tupleDensity_solutionLevelSet_eq_zpow hK,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (Nat.cast_ne_one.mpr Fintype.one_lt_card.ne'),
    sub_eq_zero, Nat.cast_inj]

/-- Unweighted level-set partition identity in the finitely generated case: for any finitely
generated submodule `K ⊆ R[X₁, …, Xₙ]` over a finite commutative semiring `R`, the probabilities
`(uniformCounting (Fin m → K)).real (solutionLevelSet K m r)` for `0 ≤ r ≤ |R| ^ n` sum to `1`. -/
theorem sum_uniformCounting_solutionLevelSet_eq_one {R : Type*} [CommSemiring R] [Fintype R]
    {n m : ℕ} (K : Submodule R (MvPolynomial (Fin n) R)) [Module.Finite R K] :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        (uniformCounting (Fin m → K)).real (solutionLevelSet K m r) = 1 := by
  let _ : MeasurableSpace (Fin m → K) := ⊤
  have : Finite K := Module.finite_of_finite R
  have hdisj :
      (Finset.Iic (Fintype.card R ^ n) : Set ℕ).PairwiseDisjoint (solutionLevelSet K m) :=
    (pairwiseDisjoint_solutionLevelSet K m).subset (Set.subset_univ _)
  rw [← MeasureTheory.measureReal_biUnion_finset hdisj
      (fun _ _ ↦ MeasurableSpace.measurableSet_top),
    biUnion_Iic_solutionLevelSet K m]
  simp

/-- Unweighted level-set partition identity in the general asymptotic-density setting: for any
submodule `K ⊆ R[X₁, …, Xₙ]` over a finite commutative ring `R`, the asymptotic densities
`tupleDensity K m (solutionLevelSet K m r)` for `0 ≤ r ≤ |R| ^ n` sum to `1`. -/
theorem sum_tupleDensity_solutionLevelSet_eq_one {R : Type*} [CommRing R] [Fintype R]
    {n m : ℕ} (K : Submodule R (MvPolynomial (Fin n) R)) :
    ∑ r ∈ Finset.Iic (Fintype.card R ^ n),
        tupleDensity K m (solutionLevelSet K m r) = 1 := by
  have hdisj :
      (Finset.Iic (Fintype.card R ^ n) : Set ℕ).PairwiseDisjoint (solutionLevelSet K m) :=
    (pairwiseDisjoint_solutionLevelSet K m).subset (Set.subset_univ _)
  have hbi :
      HasTupleDensity K m (⋃ r ∈ Finset.Iic (Fintype.card R ^ n), solutionLevelSet K m r)
        (∑ r ∈ Finset.Iic (Fintype.card R ^ n), tupleDensity K m (solutionLevelSet K m r)) :=
    HasTupleDensity.finset_biUnion (Finset.Iic (Fintype.card R ^ n)) hdisj fun r _ ↦
      hasTupleDensity_solutionLevelSet K m r
  rw [biUnion_Iic_solutionLevelSet K m] at hbi
  exact hbi.unique (hasTupleDensity_univ K m)

private lemma not_isField_zmod_four : ¬ IsField (ZMod 4) := fun hF ↦ by
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel (by decide : (2 : ZMod 4) ≠ 0)
  have h := congr_arg ((2 : ZMod 4) * ·) hu
  rw [← mul_assoc, show (2 * 2 : ZMod 4) = 0 by decide, zero_mul, mul_one] at h
  exact (by decide : (0 : ZMod 4) ≠ 2) h

private lemma not_moduleFinite_top_zmod_four (k : ℕ) :
    ¬ Module.Finite (ZMod 4) (⊤ : Submodule (ZMod 4) (MvPolynomial (Fin (k + 1)) (ZMod 4))) := by
  intro hfin
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  have : Finite (MvPolynomial (Fin (k + 1)) (ZMod 4)) :=
    have : Finite (⊤ : Submodule (ZMod 4) (MvPolynomial (Fin (k + 1)) (ZMod 4))) :=
      Module.finite_of_finite (ZMod 4)
    Finite.of_equiv _ (Submodule.topEquiv (R := ZMod 4)).toEquiv
  exact Infinite.not_finite <| Finite.of_injective
    (fun d : ℕ ↦ basisMonomials (Fin (k + 1)) (ZMod 4) (Finsupp.single 0 d))
    ((basisMonomials (Fin (k + 1)) (ZMod 4)).injective.comp
      fun d₁ d₂ h ↦ by simpa using DFunLike.congr_fun h 0)

/-- Concrete finitely generated counterexample over the non-field finite commutative ring `ZMod 4`
(`n = 1, m = 1, K = restrictTotalDegree (Fin 1) (ZMod 4) 1`): `K` extends `ZMod 4` and is finitely
generated over `ZMod 4`, while the unweighted average `(|ZMod 4|^1 + 1)⁻¹ * ∑_{r=0}^{|ZMod 4|^1}
μ(solutionLevelSet K 1 r)` equals `1 / 5 ≠ |ZMod 4|^{1 - 1} = 1`. -/
theorem counterexampleRemark44Finite :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 1) (ZMod 4)) :=
      restrictTotalDegree (Fin 1) (ZMod 4) 1
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      Module.Finite (ZMod 4) K ∧
      ((Fintype.card (ZMod 4) ^ 1 + 1 : ℝ)⁻¹ *
          ∑ r ∈ Finset.Iic (Fintype.card (ZMod 4) ^ 1),
            (uniformCounting (Fin 1 → K)).real
              (solutionLevelSet K 1 r)) ≠
        (Fintype.card (ZMod 4) : ℝ) ^ ((1 : ℤ) - (1 : ℤ)) := by
  refine ⟨not_isField_zmod_four, extendsRing_restrictTotalDegree, inferInstance, ?_⟩
  rw [sum_uniformCounting_solutionLevelSet_eq_one, ZMod.card 4]
  norm_num

/-- Concrete infinitely generated counterexample over the non-field finite commutative ring `ZMod 4`
(`n = 1, m = 1, K = ⊤`): `K` extends `ZMod 4` and is not finitely generated over `ZMod 4`, while
the unweighted density average `(|ZMod 4|^1 + 1)⁻¹ * ∑_{r=0}^{|ZMod 4|^1}
tupleDensity K 1 (solutionLevelSet K 1 r)` equals `1 / 5 ≠ |ZMod 4|^{1 - 1} = 1`. -/
theorem counterexampleRemark44Infinite :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 1) (ZMod 4)) := ⊤
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      ¬ Module.Finite (ZMod 4) K ∧
      ((Fintype.card (ZMod 4) ^ 1 + 1 : ℝ)⁻¹ *
          ∑ r ∈ Finset.Iic (Fintype.card (ZMod 4) ^ 1),
            tupleDensity K 1 (solutionLevelSet K 1 r)) ≠
        (Fintype.card (ZMod 4) : ℝ) ^ ((1 : ℤ) - (1 : ℤ)) := by
  refine ⟨not_isField_zmod_four, extendsRing_top, not_moduleFinite_top_zmod_four 0, ?_⟩
  rw [sum_tupleDensity_solutionLevelSet_eq_one, ZMod.card 4]
  norm_num

end LevelSetSumsAndRemark

/-! ### Counterexample to total-degree truncation freeness over `ZMod 4` -/

section DegreeTruncCounterexample

/-- Basis family in `(ZMod 4)[X₀]` given by `1`, `X 0 + 2 * X 0 ^ 2`, and `X 0 ^ (k + 3)` for
`k : ℕ`, whose `ZMod 4`-span has a non-free total-degree-`1` truncation. -/
@[expose] noncomputable def nonFreeTruncExampleBasis : ℕ → MvPolynomial (Fin 1) (ZMod 4)
  | 0 => 1
  | 1 => X 0 + 2 * X 0 ^ 2
  | k + 2 => X 0 ^ (k + 3)

/-- Unfolding equation for `nonFreeTruncExampleBasis`. -/
theorem nonFreeTruncExampleBasis_def (i : ℕ) :
    nonFreeTruncExampleBasis i =
      match i with
      | 0 => 1
      | 1 => X 0 + 2 * X 0 ^ 2
      | k + 2 => X 0 ^ (k + 3) := by
  cases i with
  | zero => rfl
  | succ j => cases j <;> rfl

@[simp, grind =] theorem nonFreeTruncExampleBasis_zero : nonFreeTruncExampleBasis 0 = 1 := rfl
@[simp, grind =] theorem nonFreeTruncExampleBasis_one :
    nonFreeTruncExampleBasis 1 = X 0 + 2 * X 0 ^ 2 := rfl
@[simp, grind =] theorem nonFreeTruncExampleBasis_add_two (k : ℕ) :
    nonFreeTruncExampleBasis (k + 2) = X 0 ^ (k + 3) := rfl

/-- Free infinitely generated `ZMod 4`-submodule of `(ZMod 4)[X₀]` spanned by
`nonFreeTruncExampleBasis`, extending `ZMod 4` while its degree-`1` truncation is not free. -/
@[expose] noncomputable def nonFreeTruncExampleSubmodule :
    Submodule (ZMod 4) (MvPolynomial (Fin 1) (ZMod 4)) :=
  Submodule.span (ZMod 4) (Set.range nonFreeTruncExampleBasis)

/-- Unfolding equation for `nonFreeTruncExampleSubmodule`. -/
theorem nonFreeTruncExampleSubmodule_def :
    nonFreeTruncExampleSubmodule =
      Submodule.span (ZMod 4) (Set.range nonFreeTruncExampleBasis) := rfl

private lemma coeff_X_zero_pow_single (r d : ℕ) :
    (X (R := ZMod 4) (0 : Fin 1) ^ r).coeff (Finsupp.single 0 d) = if r = d then 1 else 0 := by
  rw [coeff_X_pow]
  have hinj : Finsupp.single (0 : Fin 1) r = Finsupp.single 0 d ↔ r = d :=
    ⟨fun h ↦ by simpa using DFunLike.congr_fun h 0, fun h ↦ h ▸ rfl⟩
  simp [hinj]

private lemma coeff_nonFreeTruncExampleBasis_single (i d : ℕ) :
    (nonFreeTruncExampleBasis i).coeff (Finsupp.single 0 d) =
      if i = 0 then (if 0 = d then 1 else 0)
      else if i = 1 then (if 1 = d then 1 else 0) + 2 * (if 2 = d then 1 else 0)
      else if i + 1 = d then 1 else 0 := by
  rcases i with _ | _ | k
  · rw [nonFreeTruncExampleBasis_zero, ← pow_zero (X (0 : Fin 1)), coeff_X_zero_pow_single]; simp
  · rw [nonFreeTruncExampleBasis_one, ← map_ofNat C 2]; simp [coeff_X_zero_pow_single, eq_comm]
  · rw [nonFreeTruncExampleBasis_add_two, coeff_X_zero_pow_single]; simp

/-- The polynomial family `nonFreeTruncExampleBasis` is `ZMod 4`-linearly independent in
`(ZMod 4)[X₀]`. -/
theorem linearIndependent_nonFreeTruncExampleBasis :
    LinearIndependent (ZMod 4) nonFreeTruncExampleBasis := by
  rw [linearIndependent_iff]
  intro c hc
  have hcoeff : ∀ (d i₀ : ℕ),
      (∀ j, (nonFreeTruncExampleBasis j).coeff (Finsupp.single 0 d) = if j = i₀ then 1 else 0) →
      c i₀ = 0 := fun d i₀ hji ↦ by
    have h0 : (Finsupp.linearCombination (ZMod 4) nonFreeTruncExampleBasis c).coeff
        (Finsupp.single 0 d) = 0 := by rw [hc]; simp
    rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum] at h0
    simp only [coeff_smul, smul_eq_mul, hji, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at h0
    split_ifs at h0 with h
    · exact h0
    · exact Finsupp.notMem_support_iff.mp h
  ext i
  rcases i with _ | _ | k
  · exact hcoeff 0 0 fun j ↦ by
      rw [coeff_nonFreeTruncExampleBasis_single]; rcases j with _ | _ | m <;> simp
  · exact hcoeff 1 1 fun j ↦ by
      rw [coeff_nonFreeTruncExampleBasis_single]; rcases j with _ | _ | m <;> simp
  · exact hcoeff (k + 3) (k + 2) fun j ↦ by
      rw [coeff_nonFreeTruncExampleBasis_single]; rcases j with _ | _ | m <;> simp

/-- `nonFreeTruncExampleSubmodule` is free over `ZMod 4` and contains `1`, extending `ZMod 4`. -/
theorem extendsRing_nonFreeTruncExampleSubmodule : ExtendsRing nonFreeTruncExampleSubmodule :=
  ⟨Module.Free.of_basis (Module.Basis.span linearIndependent_nonFreeTruncExampleBasis),
    Submodule.subset_span ⟨0, rfl⟩⟩

/-- `nonFreeTruncExampleSubmodule` is not finitely generated over `ZMod 4`. -/
theorem not_moduleFinite_nonFreeTruncExampleSubmodule :
    ¬ Module.Finite (ZMod 4) nonFreeTruncExampleSubmodule :=
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  Module.not_finite_of_infinite_basis (Module.Basis.span linearIndependent_nonFreeTruncExampleBasis)

private lemma two_mul_coeff_one_eq_coeff_two {p : MvPolynomial (Fin 1) (ZMod 4)}
    (hp : p ∈ nonFreeTruncExampleSubmodule) :
    (2 : ZMod 4) * p.coeff (Finsupp.single 0 1) = p.coeff (Finsupp.single 0 2) := by
  rw [nonFreeTruncExampleSubmodule_def] at hp
  induction hp using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨i, rfl⟩
    rw [coeff_nonFreeTruncExampleBasis_single, coeff_nonFreeTruncExampleBasis_single]
    rcases i with _ | _ | k <;> simp
  | zero => simp
  | add _ _ _ _ hx hy => simp [mul_add, hx, hy]
  | smul r _ _ hx =>
    simp only [coeff_smul, smul_eq_mul]; rw [← mul_assoc, mul_comm 2 r, mul_assoc, hx]

private lemma linear_mem_restrictTotalDegree_one (a b : ZMod 4) :
    C a + C b * X (0 : Fin 1) ∈ restrictTotalDegree (Fin 1) (ZMod 4) 1 := by
  have : Nontrivial (ZMod 4) := ⟨⟨0, 1, by decide⟩⟩
  exact (mem_restrictTotalDegree (Fin 1) 1 _).mpr <| (totalDegree_add _ _).trans <|
    max_le (by simp) ((totalDegree_mul _ _).trans (by simp [totalDegree_X]))

/-- The total-degree-`1` truncation `degreeTrunc nonFreeTruncExampleSubmodule 1` consists of the
`8` linear polynomials `C a + C b * X 0` with `a : ZMod 4` and `2 * b = 0` in `ZMod 4`. -/
theorem natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one :
    Nat.card (degreeTrunc nonFreeTruncExampleSubmodule 1) = 8 := by
  let e : ZMod 4 × {b : ZMod 4 // (2 : ZMod 4) * b = 0} ≃
      degreeTrunc nonFreeTruncExampleSubmodule 1 :=
    { toFun := fun ⟨a, ⟨b, hb⟩⟩ ↦ ⟨C a + C b * X 0, ⟨by
          have hlin : C a + C b * X (0 : Fin 1) =
              a • nonFreeTruncExampleBasis 0 + b • nonFreeTruncExampleBasis 1 := by
            rw [nonFreeTruncExampleBasis_zero, nonFreeTruncExampleBasis_one, smul_eq_C_mul,
              smul_eq_C_mul, mul_one, mul_add, ← map_ofNat C 2, ← mul_assoc, ← map_mul,
              mul_comm b 2, hb, map_zero, zero_mul, add_zero]
          rw [hlin, nonFreeTruncExampleSubmodule_def]
          exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)),
        linear_mem_restrictTotalDegree_one a b⟩⟩
      invFun := fun f ↦ (f.1.coeff 0, ⟨f.1.coeff (Finsupp.single 0 1), by
        rw [two_mul_coeff_one_eq_coeff_two f.2.1]
        exact coeff_eq_zero_of_mem_restrictTotalDegree f.2.2 (by simp)⟩)
      left_inv := fun ⟨a, ⟨b, _⟩⟩ ↦ by ext <;> simp [coeff_C, eq_comm]
      right_inv := fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun m ↦ by
        rw [show m = Finsupp.single 0 (m 0) from
          Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp]
        rcases m 0 with _ | _ | d
        · simp
        · simp [coeff_C, eq_comm]
        · have hdeg : 1 < (Finsupp.single (0 : Fin 1) (d + 2)).degree := by simp
          rw [coeff_eq_zero_of_mem_restrictTotalDegree (linear_mem_restrictTotalDegree_one _ _)
              hdeg, coeff_eq_zero_of_mem_restrictTotalDegree f.2.2 hdeg] }
  have hcard2 : Fintype.card {b : ZMod 4 // (2 : ZMod 4) * b = 0} = 2 := by decide
  rw [Nat.card_congr e.symm, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ZMod.card 4, hcard2]

/-- Standing-assumption-compliant counterexample over the non-field finite commutative ring
`ZMod 4`: `nonFreeTruncExampleSubmodule` is an infinitely generated submodule of `(ZMod 4)[X₀]`
that extends `ZMod 4` (hence is free over `ZMod 4` and contains `1`), whereas its total-degree-`1`
truncation `degreeTrunc nonFreeTruncExampleSubmodule 1` has cardinality `8` and is therefore
neither free over `ZMod 4` nor an extension of `ZMod 4`. -/
theorem counterexampleDegreeTruncNotFree :
    ¬ IsField (ZMod 4) ∧
    ExtendsRing nonFreeTruncExampleSubmodule ∧
    ¬ Module.Finite (ZMod 4) nonFreeTruncExampleSubmodule ∧
    Nat.card (degreeTrunc nonFreeTruncExampleSubmodule 1) = 8 ∧
    ¬ Module.Free (ZMod 4) (degreeTrunc nonFreeTruncExampleSubmodule 1) ∧
    ¬ ExtendsRing (degreeTrunc nonFreeTruncExampleSubmodule 1) := by
  have hnotFree : ¬ Module.Free (ZMod 4) (degreeTrunc nonFreeTruncExampleSubmodule 1) := by
    intro hfree
    have hcard := natCard_free_eq_pow_finrank (R := ZMod 4)
      (M := degreeTrunc nonFreeTruncExampleSubmodule 1)
    rw [natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one, ZMod.card 4] at hcard
    rcases hr : Module.finrank (ZMod 4) (degreeTrunc nonFreeTruncExampleSubmodule 1) with _ | _ | k
    · rw [hr] at hcard; norm_num at hcard
    · rw [hr] at hcard; norm_num at hcard
    · rw [hr] at hcard
      have h16 : 16 ≤ 4 ^ (k + 2) := by
        simpa [pow_add] using Nat.mul_le_mul_right 16 (Nat.one_le_pow k 4 (by omega))
      omega
  exact ⟨not_isField_zmod_four, extendsRing_nonFreeTruncExampleSubmodule,
    not_moduleFinite_nonFreeTruncExampleSubmodule,
    natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one, hnotFree, fun h ↦ hnotFree h.free⟩

end DegreeTruncCounterexample

/-! ### Concrete intended-domain witnesses over `ZMod 4` -/

section ConcreteWitnesses

/-- Concrete intended-domain witness over the non-field finite commutative ring `ZMod 4` for a
finitely generated submodule (`n = 2, m = 2, K = restrictTotalDegree (Fin 2) (ZMod 4) 3`),
establishing expected solution count `1`. -/
theorem zmod_four_restrictTotalDegree_two_two_witness :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 2) (ZMod 4)) :=
      restrictTotalDegree (Fin 2) (ZMod 4) 3
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      Module.Finite (ZMod 4) K ∧
      ∫ f, (solutionCount K 2 f : ℝ) ∂(uniformCounting (Fin 2 → K)) = 1 :=
  ⟨not_isField_zmod_four, extendsRing_restrictTotalDegree, inferInstance,
    integral_solutionCount_ring_eq_one extendsRing_restrictTotalDegree⟩

/-- Concrete intended-domain witness over the non-field finite commutative ring `ZMod 4` for the
infinitely generated full polynomial module (`n = 2, m = 2, K = ⊤`), establishing asymptotic
density expected solution count `1`. -/
theorem zmod_four_top_two_two_witness :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 2) (ZMod 4)) := ⊤
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      ¬ Module.Finite (ZMod 4) K ∧
      ∑ r ∈ Finset.Iic (Fintype.card (ZMod 4) ^ 2),
          (r : ℝ) * tupleDensity K 2 (solutionLevelSet K 2 r) = 1 :=
  ⟨not_isField_zmod_four, extendsRing_top, not_moduleFinite_top_zmod_four 1,
    sum_mul_tupleDensity_solutionLevelSet_eq_one extendsRing_top⟩

/-- Concrete intended-domain witness over the non-field finite commutative ring `ZMod 4` for an
underdetermined finitely generated polynomial system (`n = 2, m = 1, K = restrictTotalDegree
(Fin 2) (ZMod 4) 3`), establishing expected solution count `4`. -/
theorem zmod_four_restrictTotalDegree_two_one_witness :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 2) (ZMod 4)) :=
      restrictTotalDegree (Fin 2) (ZMod 4) 3
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      Module.Finite (ZMod 4) K ∧
      ∫ f, (solutionCount K 1 f : ℝ) ∂(uniformCounting (Fin 1 → K)) = 4 := by
  refine ⟨not_isField_zmod_four, extendsRing_restrictTotalDegree, inferInstance, ?_⟩
  rw [integral_solutionCount_ring_eq_zpow extendsRing_restrictTotalDegree, ZMod.card 4]
  norm_num

/-- Concrete intended-domain witness over the non-field finite commutative ring `ZMod 4` for an
underdetermined infinitely generated polynomial system (`n = 2, m = 1, K = ⊤`), establishing
asymptotic density expected solution count `4`. -/
theorem zmod_four_top_two_one_witness :
    let K : Submodule (ZMod 4) (MvPolynomial (Fin 2) (ZMod 4)) := ⊤
    ¬ IsField (ZMod 4) ∧
      ExtendsRing K ∧
      ¬ Module.Finite (ZMod 4) K ∧
      ∑ r ∈ Finset.Iic (Fintype.card (ZMod 4) ^ 2),
          (r : ℝ) * tupleDensity K 1 (solutionLevelSet K 1 r) = 4 := by
  refine ⟨not_isField_zmod_four, extendsRing_top, not_moduleFinite_top_zmod_four 1, ?_⟩
  rw [sum_mul_tupleDensity_solutionLevelSet_eq_zpow extendsRing_top, ZMod.card 4]
  norm_num

end ConcreteWitnesses

end Papers.arxiv_2409_06866
