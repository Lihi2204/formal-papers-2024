module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. M. Aldaz, H. Render, "Asympotic bounds
   for Bombieri's inequality on products of homogeneous polynomials", arXiv:2402.19153 (v1),
   https://arxiv.org/abs/2402.19153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19153.Necessity
public import Papers.arxiv_2402_19153.Sufficiency

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Complete Khavinson–Shapiro Exponent Characterization, Amenability, Examples, and Disproofs

This module synthesizes the sufficiency and necessity results of J. M. Aldaz and H. Render,
*Asympotic bounds for Bombieri's inequality on products of homogeneous polynomials*
(`arXiv:2402.19153v1`), together with the dimension and degree-one bounds, Khavinson–Shapiro
amenability, explicit bivariate examples, and counterexamples to the un-repaired Section 1
formulas, proved under standard Lean axioms:

1. **Combined main theorem, exponent criterion, extremal product dichotomy, and rank criterion**:
   - Equivalence between unit-norm and nonzero common complex zeros of
     $\{\partial^\alpha P : |\alpha| = \rho\}$ (`exists_norm_eq_one_common_zero_iff`).
   - Combined headline statement `khavinsonShapiro_main_dichotomy` uniting the explicit lower
     bound (`ksLowerConstant`) and repaired explicit upper bound (`ksUpperConstant`).
   - Sharp necessary-and-sufficient criterion `sub_le_khavinsonShapiroExponent_iff`: for nonzero
     homogeneous `P` of degree `k` and $\rho < k$, $k - \rho \le l(P)$ holds if and only if
     $\{\partial^\alpha P : |\alpha| = \rho\}$ has no nonzero common complex zero in $\mathbb{C}^d$.
   - Extremal infimum dichotomy `apolarInfProduct_dichotomy` uniting the $O(\sqrt{m^{k-\rho}})$
     lower bound and $O(\sqrt{m^{k-\rho-1}})$ upper bound on $I_m^a(P)$.
   - Rank characterization `one_le_khavinsonShapiroExponent_iff_finrank_eq`: for nonzero
     homogeneous `P` of degree $k \ge 1$, $1 \le l(P)$ holds if and only if
     $\dim_{\mathbb{C}} V_{k-1}(P) = d$.
2. **Multivariate upper bound ($d \ge 2$) and degree-one dichotomy ($k = 1$)**:
   - Every homogeneous polynomial of degree $k \ge 1$ in $d \ge 2$ complex variables has a nonzero
     complex zero (`exists_ne_zero_eval_eq_zero_of_two_le_dim`), hence $l(P) \le k - 1$
     (`khavinsonShapiroExponent_le_sub_one_of_two_le_dim`).
   - For $k = 1$, $l(P) = 0$ whenever $d \ge 2$
     (`khavinsonShapiroExponent_eq_zero_of_deg_one_of_two_le_dim`), whereas $l(P) = 1$ for every
     nonzero homogeneous linear polynomial in $d = 1$ variable
     (`khavinsonShapiroExponent_eq_one_of_dim_one_deg_one`).
3. **Khavinson–Shapiro amenability**:
   - Definition `IsAmenable` requiring coordinate-monomial partial derivatives of order $k - 1$,
     proof that amenability implies $1 \le l(P)$ (`one_le_khavinsonShapiroExponent_of_isAmenable`)
     and $\dim_{\mathbb{C}} V_{k-1}(P) = d$ (`finrank_linearDerivSubmodule_eq_of_isAmenable`), and
     strict generality of the rank criterion via `nonAmenableExample` ($x^2 + x y + y^2$).
4. **Explicit bivariate quartic examples**:
   - `examplePoly1` ($x^4 + 4 x^2 y^2 + 2 y^4$) with $l(P) = 3$
     (`khavinsonShapiroExponent_examplePoly1`).
   - `examplePoly2` ($x^4 + 2 x^2 y^2 + y^4$) having only $(0, 0)$ as a real common root of its
     first partial derivatives (`real_common_zero_partialDeriv_one_examplePoly2`), nonzero complex
     common root $(1, i)$ (`exists_complex_common_zero_partialDeriv_one_examplePoly2`), no nonzero
     complex common root of its second partial derivatives
     (`no_common_zero_partialDeriv_two_examplePoly2`), and $l(P) = 2$
     (`khavinsonShapiroExponent_examplePoly2`).
5. **Counterexamples to un-repaired Section 1 formulas**:
   - `counterexample_ksUpper_conjVec`: on $P(z_0, z_1) = (z_0 - i z_1)^2$ and the unit root
     $c = 2^{-1/2}(i, 1)$ of $\{\partial_0 P, \partial_1 P\}$, the conjugated test family
     $\langle z, \overline{c} \rangle_2^m$ violates both the literal $C_2$ inequality at $m = 2$
     and any $O(m^{(k-\rho-1)/2})$ upper bound for $m \ge 2$.
   - `counterexample_apolarSupProduct_upper`: on $P(z_0, z_1) = z_0^2$ and the nonzero root
     $c = (0, 1)$ of $\{\partial_0 P, \partial_1 P\}$, $S_m^a(P) > m$ for all $m \ge 1$, so no
     constant $C_2 > 0$ satisfies $S_m^a(P) \le C_2 \sqrt{m^{k-\rho-1}}$.

## Main declarations

- `Papers.«arxiv-2402.19153».exists_norm_eq_one_common_zero_iff`,
  `Papers.«arxiv-2402.19153».khavinsonShapiro_main_dichotomy`,
  `Papers.«arxiv-2402.19153».sub_le_khavinsonShapiroExponent_iff`,
  `Papers.«arxiv-2402.19153».apolarInfProduct_dichotomy`,
  `Papers.«arxiv-2402.19153».one_le_khavinsonShapiroExponent_iff_finrank_eq`
- `Papers.«arxiv-2402.19153».exists_ne_zero_eval_eq_zero_of_two_le_dim`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_le_sub_one_of_two_le_dim`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_eq_zero_of_deg_one_of_two_le_dim`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_eq_one_of_dim_one_deg_one`
- `Papers.«arxiv-2402.19153».IsAmenable`,
  `Papers.«arxiv-2402.19153».one_le_khavinsonShapiroExponent_of_isAmenable`,
  `Papers.«arxiv-2402.19153».finrank_linearDerivSubmodule_eq_of_isAmenable`,
  `Papers.«arxiv-2402.19153».nonAmenableExample`,
  `Papers.«arxiv-2402.19153».not_isAmenable_nonAmenableExample`
- `Papers.«arxiv-2402.19153».examplePoly1`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_examplePoly1`,
  `Papers.«arxiv-2402.19153».examplePoly2Real`, `Papers.«arxiv-2402.19153».examplePoly2`,
  `Papers.«arxiv-2402.19153».real_common_zero_partialDeriv_one_examplePoly2`,
  `Papers.«arxiv-2402.19153».exists_complex_common_zero_partialDeriv_one_examplePoly2`,
  `Papers.«arxiv-2402.19153».no_common_zero_partialDeriv_two_examplePoly2`,
  `Papers.«arxiv-2402.19153».khavinsonShapiroExponent_examplePoly2`,
  `Papers.«arxiv-2402.19153».isAmenable_examplePoly2`
- `Papers.«arxiv-2402.19153».errataPoly1`, `Papers.«arxiv-2402.19153».errataVec1`,
  `Papers.«arxiv-2402.19153».counterexample_ksUpper_conjVec`,
  `Papers.«arxiv-2402.19153».errataPoly2`, `Papers.«arxiv-2402.19153».errataVec2`,
  `Papers.«arxiv-2402.19153».counterexample_apolarSupProduct_upper`

## Source correspondence

- `main.tex`, Section 1:
  - `\label{ThmMain1}` (`lines 122–166`): `exists_norm_eq_one_common_zero_iff`,
    `khavinsonShapiro_main_dichotomy`.
  - Degree-one and dimension $d > 1$ discussion (`lines 168–172`):
    `exists_ne_zero_eval_eq_zero_of_two_le_dim`,
    `khavinsonShapiroExponent_le_sub_one_of_two_le_dim`,
    `khavinsonShapiroExponent_eq_zero_of_deg_one_of_two_le_dim`,
    `khavinsonShapiroExponent_eq_one_of_dim_one_deg_one`.
  - Necessary and sufficient criterion (`lines 118, 175–178`):
    `sub_le_khavinsonShapiroExponent_iff`.
  - Quartic examples (`lines 180–190`): `examplePoly1`, `khavinsonShapiroExponent_examplePoly1`,
    `examplePoly2Real`, `examplePoly2`, `real_common_zero_partialDeriv_one_examplePoly2`,
    `exists_complex_common_zero_partialDeriv_one_examplePoly2`,
    `no_common_zero_partialDeriv_two_examplePoly2`, `khavinsonShapiroExponent_examplePoly2`.
  - Rank characterization (`lines 193–199, 798–827`):
    `one_le_khavinsonShapiroExponent_iff_finrank_eq`.
  - Amenable polynomials (`lines 202–207`): `IsAmenable`,
    `one_le_khavinsonShapiroExponent_of_isAmenable`,
    `finrank_linearDerivSubmodule_eq_of_isAmenable`, `nonAmenableExample`,
    `not_isAmenable_nonAmenableExample`.
  - `\label{cor1}` (`lines 256–285`): `apolarInfProduct_dichotomy`.
See `README.md#formalization-notes` for details on the Section 1 counterexamples and repairs.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2402_19153

/-! ### 1. Main Dichotomy, Necessary-and-Sufficient Criterion, and Rank Characterization -/

section MainCharacterization

/-- By homogeneity of `partialDeriv α P`, existence of a unit-norm common zero `c` (`‖c‖ = 1`) of
`{∂^α P : |α| = ρ}` is equivalent to existence of a nonzero common zero `c ≠ 0`. -/
theorem exists_norm_eq_one_common_zero_iff {d k ρ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) :
    (∃ c : EuclideanSpace ℂ (Fin d), ‖c‖ = 1 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) ↔
    (∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) := by
  constructor
  · rintro ⟨c, hc_norm, hzero⟩
    refine ⟨c, fun h0 ↦ by simp [h0] at hc_norm, hzero⟩
  · rintro ⟨c, hc_ne, hzero⟩
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    let u : EuclideanSpace ℂ (Fin d) := (‖c‖⁻¹ : ℝ) • c
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne']
    refine ⟨u, hu_norm, fun α hα ↦ ?_⟩
    have hhom : (partialDeriv α P).IsHomogeneous (k - α.degree) := IsHomogeneous.partialDeriv hP α
    have hu_coe : (u : Fin d → ℂ) = (((‖c‖⁻¹ : ℝ) : ℂ) • (c : Fin d → ℂ)) := by
      ext j; simp [u, Complex.real_smul]
    rw [hu_coe, hhom.eval_smul, hzero α hα, mul_zero]

/-- **Combined Khavinson–Shapiro main theorem**: for a nonzero homogeneous polynomial `P` of degree
`k` on `ℂ^d` and `ρ < k`:
1. If `{∂^α P : |α| = ρ}` has no nonzero common complex zero in `ℂ^d`, then
   `0 < ksLowerConstant P k ρ` and
   `ksLowerConstant P k ρ * (m + d) ^ ((k - ρ) / 2) * ‖f‖_a ≤ ‖P * f‖_a` for all `m` and all
   homogeneous degree-`m` polynomials `f`.
2. Conversely, for every unit common complex zero `c` (`‖c‖ = 1`) of `{∂^α P : |α| = ρ}`,
   `0 < ksUpperConstant P c k ρ` and
   `‖P * hermitianLinearForm c ^ m‖_a ≤ ksUpperConstant P c k ρ * m ^ ((k - ρ - 1) / 2) *
   ‖hermitianLinearForm c ^ m‖_a` for all `m ≥ k`. -/
theorem khavinsonShapiro_main_dichotomy {d k ρ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k) :
    ((¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = ρ →
          MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) →
      0 < ksLowerConstant P k ρ ∧
        ∀ (m : ℕ) (f : MvPolynomial (Fin d) ℂ), f.IsHomogeneous m →
          ksLowerConstant P k ρ * ((m + d : ℝ) ^ (((k - ρ : ℕ) : ℝ) / 2)) *
            MvPolynomial.fischerNorm f ≤ MvPolynomial.fischerNorm (P * f)) ∧
    (∀ c : EuclideanSpace ℂ (Fin d), ‖c‖ = 1 →
      (∀ α : Fin d →₀ ℕ, α.degree = ρ →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) →
      0 < ksUpperConstant P c k ρ ∧
        ∀ m ≥ k, MvPolynomial.fischerNorm (P * hermitianLinearForm c ^ m) ≤
          ksUpperConstant P c k ρ * (m : ℝ) ^ (((k - ρ - 1 : ℕ) : ℝ) / 2) *
            MvPolynomial.fischerNorm (hermitianLinearForm c ^ m)) :=
  ⟨ksLowerConstant_pos_and_fischerNorm_mul_ge hP0 hP hρ,
    fun c hc hzero ↦ ⟨ksUpperConstant_pos hP hP0 hρ c,
      fun _ hm ↦ fischerNorm_mul_hermitianLinearForm_pow_le_ksUpperConstant hP hρ hc hzero hm⟩⟩

/-- **Necessary and sufficient criterion for the Khavinson–Shapiro exponent**: for a nonzero
homogeneous polynomial `P` of degree `k` on `ℂ^d` and `ρ < k`, the exponent satisfies
`k - ρ ≤ khavinsonShapiroExponent P` if and only if `{∂^α P : |α| = ρ}` has no nonzero common
complex zero in `ℂ^d`. -/
theorem sub_le_khavinsonShapiroExponent_iff {d k ρ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k) :
    k - ρ ≤ khavinsonShapiroExponent P ↔
      ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = ρ →
          MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0 := by
  have hd : 1 ≤ d := nonempty_fin_of_isHomogeneous_ne_zero hP hP0 (Nat.one_le_of_lt hρ)
  refine ⟨fun hle ⟨c, hc, hzero⟩ ↦ ?_,
    sub_le_khavinsonShapiroExponent_of_no_common_zero hd hP hρ⟩
  have hupp := khavinsonShapiroExponent_le_of_common_zero hP hρ hc hzero
  omega

/-- **Extremal lower product dichotomy**: for a nonzero homogeneous polynomial `P` of degree `k` on
`ℂ^d` and `ρ < k`:
1. If `{∂^α P : |α| = ρ}` has no nonzero common complex zero in `ℂ^d`, then there exists `C₁ > 0`
   such that `C₁ * √(m ^ (k - ρ)) ≤ apolarInfProduct m P` for all `m ≥ 1`.
2. If `{∂^α P : |α| = ρ}` has a nonzero common complex zero in `ℂ^d`, then there exists `C₂ > 0`
   such that `apolarInfProduct m P ≤ C₂ * √(m ^ (k - ρ - 1))` for all `m ≥ 1`. -/
theorem apolarInfProduct_dichotomy {d k ρ : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hρ : ρ < k) :
    ((¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = ρ →
          MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) →
      ∃ C₁ > 0, ∀ m : ℕ, m ≥ 1 → C₁ * Real.sqrt ((m : ℝ) ^ (k - ρ)) ≤ apolarInfProduct m P) ∧
    ((∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = ρ →
          MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) →
      ∃ C₂ > 0, ∀ m : ℕ, m ≥ 1 →
        apolarInfProduct m P ≤ C₂ * Real.sqrt ((m : ℝ) ^ (k - ρ - 1))) :=
  ⟨exists_apolarInfProduct_ge_of_no_common_zero hP0 hP hρ,
    exists_apolarInfProduct_le_of_common_zero hP hρ⟩

/-- **Rank characterization of positive Khavinson–Shapiro exponent**: for a nonzero homogeneous
polynomial `P` of degree `k ≥ 1` on `ℂ^d`, `1 ≤ khavinsonShapiroExponent P` holds if and only if
the complex linear span `linearDerivSubmodule P k` of order-`(k - 1)` partial derivatives has full
dimension `d`. -/
theorem one_le_khavinsonShapiroExponent_iff_finrank_eq {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP0 : P ≠ 0) (hP : P.IsHomogeneous k) (hk : 1 ≤ k) :
    1 ≤ khavinsonShapiroExponent P ↔
      Module.finrank ℂ (linearDerivSubmodule P k) = d := by
  have hd : 1 ≤ d := nonempty_fin_of_isHomogeneous_ne_zero hP hP0 hk
  have hsub : k - (k - 1) = 1 := by omega
  have hlt : k - 1 < k := by omega
  have hiff1 := sub_le_khavinsonShapiroExponent_iff hP0 hP hlt
  rw [hsub] at hiff1
  have hle_d : Module.finrank ℂ (linearDerivSubmodule P k) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (linearDerivSubmodule P k)
  have hiff2 := finrank_linearDerivSubmodule_le_iff_exists_common_zero hd hP hk
  have hzero_eq : (∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = k - 1 →
          MvPolynomial.eval (conjVec c : Fin d → ℂ) (partialDeriv α (conjCoeff P)) = 0) ↔
      (∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
        ∀ α : Fin d →₀ ℕ, α.degree = k - 1 →
          MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0) := by
    simp only [eval_conjVec_partialDeriv_conjCoeff_eq_zero_iff]
  rw [hiff1, ← hzero_eq, ← hiff2]
  omega

end MainCharacterization

/-! ### 2. Dimension $d \ge 2$ Upper Bound and Degree $k = 1$ Dichotomy -/

section DimensionAndDegreeOne

private lemma finsupp_eq_zero_of_degree_eq_zero {σ : Type*} {α : σ →₀ ℕ} (hα : α.degree = 0) :
    α = 0 := by
  by_contra hne
  obtain ⟨j, hj⟩ : ∃ j, α j ≠ 0 := by by_contra! h; exact hne (Finsupp.ext h)
  have hpos : 0 < α.degree := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
      ⟨j, Finsupp.mem_support_iff.mpr hj, Nat.pos_of_ne_zero hj⟩
  omega

private lemma polynomial_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ)
    (n : ℕ) : (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma eval_single_one_eq_coeff {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.IsHomogeneous k) (j₀ : Fin d) :
    MvPolynomial.eval ((EuclideanSpace.single j₀ (1 : ℂ) : EuclideanSpace ℂ (Fin d)) :
      Fin d → ℂ) P = P.coeff (Finsupp.single j₀ k) := by
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j₀ 1
  change MvPolynomial.eval (e₀ : Fin d → ℂ) P = P.coeff (Finsupp.single j₀ k)
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  have hterm : ∀ α ∈ P.support,
      MvPolynomial.eval (e₀ : Fin d → ℂ) (MvPolynomial.monomial α (P.coeff α)) =
        if α = Finsupp.single j₀ k then P.coeff (Finsupp.single j₀ k) else 0 := by
    intro α hα
    have hdeg : ∑ j : Fin d, α j = k := by
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hα)
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have he₀_j₀ : (e₀ : Fin d → ℂ) j₀ = 1 := by simp [e₀]
    rw [he₀_j₀, one_pow, one_mul]
    by_cases hα_eq : α = Finsupp.single j₀ k
    · subst hα_eq
      rw [ite_eq_left rfl]
      have hprod1 : (∏ x ∈ Finset.univ.erase j₀,
          (e₀ : Fin d → ℂ) x ^ (Finsupp.single j₀ k) x) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero]
      rw [hprod1, mul_one]
    · rw [ite_eq_right hα_eq]
      have hex : ∃ j ∈ Finset.univ.erase j₀, α j ≠ 0 := by
        by_contra! hall0
        apply hα_eq
        have hα₀ : α j₀ = k := by
          rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀),
            Finset.sum_eq_zero hall0, add_zero] at hdeg
          exact hdeg
        ext j
        by_cases hj : j = j₀
        · subst hj; simp [hα₀]
        · rw [Finsupp.single_eq_of_ne hj,
            hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
      obtain ⟨j, hj_mem, hj_ne0⟩ := hex
      have he₀_j : (e₀ : Fin d → ℂ) j = 0 := by
        simp [e₀, Finset.ne_of_mem_erase hj_mem]
      have hzero_factor : (e₀ : Fin d → ℂ) j ^ α j = 0 := by
        rw [he₀_j, zero_pow hj_ne0]
      rw [Finset.prod_eq_zero hj_mem hzero_factor, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single j₀ k ∈ P.support
  · simp [hmem]
  · rw [Finset.sum_eq_zero fun α hα ↦
        ite_eq_right fun (h : α = Finsupp.single j₀ k) ↦ False.elim (hmem (h ▸ hα)),
      MvPolynomial.notMem_support_iff.mp hmem]

/-- Every homogeneous polynomial `P` of degree `k ≥ 1` in `d ≥ 2` complex variables admits a
nonzero complex zero `c ∈ ℂ^d \ {0}`. -/
theorem exists_ne_zero_eval_eq_zero_of_two_le_dim {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) :
    ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧ MvPolynomial.eval (c : Fin d → ℂ) P = 0 := by
  let j₀ : Fin d := ⟨0, by omega⟩
  let j₁ : Fin d := ⟨1, by omega⟩
  have hj₁₀ : j₁ ≠ j₀ := fun h ↦ one_ne_zero (congrArg Fin.val h)
  let e₀ : EuclideanSpace ℂ (Fin d) := EuclideanSpace.single j₀ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hn : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 j₀
    rw [h0, norm_zero] at hn
    norm_num at hn
  by_cases he₀ : MvPolynomial.eval (e₀ : Fin d → ℂ) P = 0
  · exact ⟨e₀, he₀_ne, he₀⟩
  · let w : Fin d → ℂ := fun j ↦ if j = j₁ then 1 else 0
    let φ : Fin d → Polynomial ℂ := fun j ↦
      if j = j₀ then Polynomial.X else Polynomial.C (w j)
    let g : Polynomial ℂ := MvPolynomial.aeval φ P
    let v : ℂ → Fin d → ℂ := fun z j ↦ if j = j₀ then z else w j
    have heval_g (z : ℂ) : Polynomial.eval z g = MvPolynomial.eval (v z) P := by
      have hcomp : (Polynomial.aeval z).comp (MvPolynomial.aeval φ) = MvPolynomial.aeval (v z) :=
        MvPolynomial.algHom_ext fun j ↦ by
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, φ, v]
          split_ifs <;> simp
      simpa [g] using DFunLike.congr_fun hcomp P
    let b : (Fin d →₀ ℕ) → ℂ := fun α ↦
      P.coeff α * ∏ j ∈ Finset.univ.erase j₀, w j ^ α j
    have hg_sum : g = ∑ α ∈ P.support, Polynomial.monomial (α j₀) (b α) := by
      change MvPolynomial.aeval φ P = _
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [MvPolynomial.aeval_monomial,
        show algebraMap ℂ (Polynomial ℂ) (P.coeff α) = Polynomial.C (P.coeff α) from rfl,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ φ j ^ α j) (Finset.mem_univ j₀)]
      have hφ₀ : φ j₀ ^ α j₀ = Polynomial.X ^ α j₀ := by simp [φ]
      have hφ_rest : (∏ j ∈ Finset.univ.erase j₀, φ j ^ α j) =
          Polynomial.C (∏ j ∈ Finset.univ.erase j₀, w j ^ α j) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
        simp [φ, hj_ne]
      rw [hφ₀, hφ_rest, ← mul_assoc, mul_comm (Polynomial.C (P.coeff α)) (Polynomial.X ^ α j₀),
        mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ α j₀),
        Polynomial.C_mul_X_pow_eq_monomial]
    have hg_deg_le : g.natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hg_sum, polynomial_coeff_finset_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hdeg : α.degree = k := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (MvPolynomial.mem_support_iff.mp hα)
      have hα₀_le : α j₀ ≤ k := by
        rw [← hdeg, Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j₀)
      have hne : n ≠ α j₀ := by omega
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hne]
    have hg_coeff_k : g.coeff k = MvPolynomial.eval (e₀ : Fin d → ℂ) P := by
      rw [eval_single_one_eq_coeff hP j₀, hg_sum, polynomial_coeff_finset_sum]
      have hterm : ∀ α ∈ P.support, (Polynomial.monomial (α j₀) (b α)).coeff k =
          if α = Finsupp.single j₀ k then P.coeff (Finsupp.single j₀ k) else 0 := by
        intro α hα
        have hdeg : ∑ j : Fin d, α j = k := by
          rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
          exact hP (MvPolynomial.mem_support_iff.mp hα)
        rw [Polynomial.coeff_monomial]
        by_cases hα₀ : α j₀ = k
        · have hall0 : ∀ j ∈ Finset.univ.erase j₀, α j = 0 := by
            rw [← Finset.add_sum_erase Finset.univ α (Finset.mem_univ j₀), hα₀] at hdeg
            exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp (by omega)
          have hα_eq : α = Finsupp.single j₀ k := by
            ext j
            by_cases hj : j = j₀
            · subst hj; simp [hα₀]
            · rw [Finsupp.single_eq_of_ne hj,
                hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
          subst hα_eq
          simp only [Finsupp.single_eq_same, ite_true, b]
          have hprod1 : (∏ j ∈ Finset.univ.erase j₀, w j ^ (Finsupp.single j₀ k) j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero]
          rw [hprod1, mul_one]
        · have hα_ne : α ≠ Finsupp.single j₀ k := fun h ↦ hα₀ (by simp [h])
          rw [Finsupp.single_eq_of_ne (Ne.symm hα₀), ite_eq_right hα_ne]
      rw [Finset.sum_congr rfl hterm]
      by_cases hmem : Finsupp.single j₀ k ∈ P.support
      · simp [hmem]
      · rw [Finset.sum_eq_zero fun α hα ↦
            ite_eq_right fun (h : α = Finsupp.single j₀ k) ↦ False.elim (hmem (h ▸ hα)),
          MvPolynomial.notMem_support_iff.mp hmem]
    have hg_deg_eq : g.natDegree = k :=
      le_antisymm hg_deg_le (Polynomial.le_natDegree_of_ne_zero (hg_coeff_k ▸ he₀))
    have hg_ne_zero : g ≠ 0 := fun h0 ↦ he₀ (by simp [← hg_coeff_k, h0])
    have hg_degree_ne : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg_ne_zero, hg_deg_eq]
      exact_mod_cast (show k ≠ 0 by omega)
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root g hg_degree_ne
    let c : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (v z₀)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hc1 : c j₁ = 0 := by simp [hc0]
      have hc1' : c j₁ = 1 := by simp [c, v, hj₁₀, w]
      rw [hc1] at hc1'
      exact zero_ne_one hc1'
    refine ⟨c, hc_ne, ?_⟩
    change MvPolynomial.eval (v z₀) P = 0
    rw [← heval_g z₀]
    exact hz₀

/-- In dimension `d ≥ 2`, every homogeneous polynomial `P` of degree `k ≥ 1` has Khavinson–Shapiro
exponent `khavinsonShapiroExponent P ≤ k - 1`. -/
theorem khavinsonShapiroExponent_le_sub_one_of_two_le_dim {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous k) :
    khavinsonShapiroExponent P ≤ k - 1 := by
  obtain ⟨c, hc_ne, heval⟩ := exists_ne_zero_eval_eq_zero_of_two_le_dim hd hk hP
  have hzero : ∀ α : Fin d →₀ ℕ, α.degree = 0 →
      MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0 := fun α hα ↦ by
    rw [finsupp_eq_zero_of_degree_eq_zero hα, partialDeriv_zero, heval]
  simpa using khavinsonShapiroExponent_le_of_common_zero hP (ρ := 0) (by omega) hc_ne hzero

/-- In dimension `d ≥ 2`, every homogeneous linear polynomial (`k = 1`) has Khavinson–Shapiro
exponent `0`. -/
theorem khavinsonShapiroExponent_eq_zero_of_deg_one_of_two_le_dim {d : ℕ} (hd : 2 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous 1) :
    khavinsonShapiroExponent P = 0 :=
  Nat.eq_zero_of_le_zero (khavinsonShapiroExponent_le_sub_one_of_two_le_dim hd le_rfl hP)

/-- In dimension `d = 1`, every nonzero homogeneous linear polynomial (`k = 1`) has
Khavinson–Shapiro exponent `1`. -/
theorem khavinsonShapiroExponent_eq_one_of_dim_one_deg_one {P : MvPolynomial (Fin 1) ℂ}
    (hP0 : P ≠ 0) (hP : P.IsHomogeneous 1) :
    khavinsonShapiroExponent P = 1 := by
  have hd1 : 1 ≤ 1 := le_rfl
  have hupp : khavinsonShapiroExponent P ≤ 1 :=
    (isKhavinsonShapiroExponent_khavinsonShapiroExponent hd1 hP hP0).le_deg hd1 hP
  have hP_eq : P = MvPolynomial.C (P.coeff (Finsupp.single 0 1)) * MvPolynomial.X 0 := by
    refine MvPolynomial.ext _ _ fun β ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_smul, MvPolynomial.X,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    by_cases hβ : β = Finsupp.single 0 1
    · subst hβ; simp
    · have hβ_ne : Finsupp.single 0 1 ≠ β := Ne.symm hβ
      rw [ite_eq_right hβ_ne, mul_zero]
      by_contra hc
      have hdeg : β.degree = 1 := by
        rw [Finsupp.degree_eq_weight_one]; exact hP hc
      have hβ0 : β 0 = 1 := by
        simpa [Finsupp.degree_eq_sum] using hdeg
      exact hβ (Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, Finsupp.single_eq_same, hβ0])
  have ha_ne : P.coeff (Finsupp.single 0 1) ≠ 0 := fun ha0 ↦
    hP0 (by rw [hP_eq, ha0, map_zero, zero_mul])
  have hno_zero : ¬ ∃ c : EuclideanSpace ℂ (Fin 1), c ≠ 0 ∧
      ∀ α : Fin 1 →₀ ℕ, α.degree = 0 →
        MvPolynomial.eval (c : Fin 1 → ℂ) (partialDeriv α P) = 0 := by
    rintro ⟨c, hc_ne, hzero⟩
    have hc0 : c 0 ≠ 0 := fun h0 ↦ hc_ne (by ext j; fin_cases j; exact h0)
    have hev := hzero 0 rfl
    rw [partialDeriv_zero, hP_eq, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hev
    exact mul_ne_zero ha_ne hc0 hev
  have hlow : 1 ≤ khavinsonShapiroExponent P := by
    simpa using sub_le_khavinsonShapiroExponent_of_no_common_zero hd1 hP (ρ := 0) (by decide)
      hno_zero
  exact le_antisymm hupp hlow

end DimensionAndDegreeOne

/-! ### 3. Amenable Polynomials -/

section Amenable

/-- A homogeneous polynomial `P` of degree `k ≥ 1` on `ℂ^d` is **amenable** (in the sense of
Khavinson and Shapiro) if for every coordinate `j : Fin d` there exists a multi-index `α` of degree
`k - 1` and a nonzero constant `a : ℂ` such that `partialDeriv α P = C a * X j`. -/
def IsAmenable {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (k : ℕ) : Prop :=
  P.IsHomogeneous k ∧ 1 ≤ k ∧
    ∀ j : Fin d, ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧
      ∃ a : ℂ, a ≠ 0 ∧ partialDeriv α P = MvPolynomial.C a * MvPolynomial.X j

/-- Definitional expansion of `IsAmenable`. -/
theorem isAmenable_def {d : ℕ} (P : MvPolynomial (Fin d) ℂ) (k : ℕ) :
    IsAmenable P k ↔
      P.IsHomogeneous k ∧ 1 ≤ k ∧
        ∀ j : Fin d, ∃ α : Fin d →₀ ℕ, α.degree = k - 1 ∧
          ∃ a : ℂ, a ≠ 0 ∧ partialDeriv α P = MvPolynomial.C a * MvPolynomial.X j := Iff.rfl

/-- Every amenable polynomial on `ℂ^d` (`1 ≤ d`) is nonzero. -/
theorem IsAmenable.ne_zero {d k : ℕ} (hd : 1 ≤ d) {P : MvPolynomial (Fin d) ℂ}
    (hA : IsAmenable P k) : P ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, hall⟩ := hA
  let j₀ : Fin d := ⟨0, hd⟩
  obtain ⟨α, _, a, ha_ne, hderiv⟩ := hall j₀
  rw [partialDeriv_zero_right] at hderiv
  have hev := congrArg (MvPolynomial.eval (Pi.single j₀ (1 : ℂ))) hderiv
  simp at hev
  exact ha_ne hev.symm

/-- Every amenable polynomial on `ℂ^d` (`1 ≤ d`) satisfies the Khavinson–Shapiro lower bound with
exponent at least `1`. -/
theorem one_le_khavinsonShapiroExponent_of_isAmenable {d k : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin d) ℂ} (hA : IsAmenable P k) :
    1 ≤ khavinsonShapiroExponent P := by
  obtain ⟨hP, hk, hall⟩ := hA
  have hno : ¬ ∃ c : EuclideanSpace ℂ (Fin d), c ≠ 0 ∧
      ∀ α : Fin d →₀ ℕ, α.degree = k - 1 →
        MvPolynomial.eval (c : Fin d → ℂ) (partialDeriv α P) = 0 := by
    rintro ⟨c, hc_ne, hzero⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin d, c j ≠ 0 := by
      by_contra! hall0
      exact hc_ne (by ext i; exact hall0 i)
    obtain ⟨α, hα, a, ha_ne, hderiv⟩ := hall j
    have hev := hzero α hα
    rw [hderiv, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hev
    exact mul_ne_zero ha_ne hj hev
  have hsub : k - (k - 1) = 1 := by omega
  rw [← hsub]
  exact sub_le_khavinsonShapiroExponent_of_no_common_zero hd hP (by omega) hno

/-- For any amenable polynomial `P` of degree `k`, the linear-derivative subspace
`linearDerivSubmodule P k` has full dimension `d`. -/
theorem finrank_linearDerivSubmodule_eq_of_isAmenable {d k : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hA : IsAmenable P k) :
    Module.finrank ℂ (linearDerivSubmodule P k) = d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hle : Module.finrank ℂ (linearDerivSubmodule P k) ≤ 0 := by
      simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (linearDerivSubmodule P k)
    omega
  · exact (one_le_khavinsonShapiroExponent_iff_finrank_eq (hA.ne_zero hd) hA.1 hA.2.1).mp
      (one_le_khavinsonShapiroExponent_of_isAmenable hd hA)

end Amenable

/-! ### 4. Explicit Bivariate Examples and Strict Generality over Amenability -/

section Examples

private lemma fin2_finsupp_eq (α : Fin 2 →₀ ℕ) :
    α = Finsupp.single 0 (α 0) + Finsupp.single 1 (α 1) := by
  ext i; fin_cases i <;> simp

private lemma fin2_degree_eq (α : Fin 2 →₀ ℕ) : α.degree = α 0 + α 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma fin2_degree_eq_one_iff {α : Fin 2 →₀ ℕ} :
    α.degree = 1 ↔ α = Finsupp.single 0 1 ∨ α = Finsupp.single 1 1 := by
  rw [fin2_degree_eq]
  constructor
  · intro h
    have hcases : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; rw [fin2_finsupp_eq α, h0, h1]; simp
    · right; rw [fin2_finsupp_eq α, h0, h1]; simp
  · rintro (rfl | rfl) <;> simp

private lemma pderiv_X_pow {σ R : Type*} [CommRing R] [DecidableEq σ] (i j : σ) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial σ R) ^ n) =
      if j = i then (n : MvPolynomial σ R) * MvPolynomial.X j ^ (n - 1) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, MvPolynomial.pderiv_X, Pi.single_apply]
    split_ifs with hji
    · subst hji
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring
    · simp

private lemma pderiv_zero_monomial_fin2 {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * a) * MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ b := by
  have hrw : MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) R) *
      MvPolynomial.X 1 ^ b =
      c • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_assoc]
  rw [hrw, Derivation.map_smul, Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
  have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
  simp only [ite_true, ite_eq_right h10, smul_eq_mul,
    MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
  ring

private lemma pderiv_one_monomial_fin2 {R : Type*} [CommRing R] (c : R) (a b : ℕ) :
    MvPolynomial.pderiv (1 : Fin 2)
        (MvPolynomial.C c * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      MvPolynomial.C (c * b) * MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - 1) := by
  have hrw : MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2) ^ a : MvPolynomial (Fin 2) R) *
      MvPolynomial.X 1 ^ b =
      c • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := by
    rw [MvPolynomial.smul_eq_C_mul, mul_assoc]
  rw [hrw, Derivation.map_smul, Derivation.leibniz, pderiv_X_pow, pderiv_X_pow]
  have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  simp only [ite_true, ite_eq_right h01, smul_eq_mul,
    MvPolynomial.smul_eq_C_mul, map_mul, map_natCast]
  ring

/-- First explicit bivariate quartic example $P(x, y) = x^4 + 4 x^2 y^2 + 2 y^4$. -/
noncomputable def examplePoly1 : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 4 + 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
    2 * MvPolynomial.X 1 ^ 4

/-- Definitional expansion of `examplePoly1`. -/
theorem examplePoly1_def :
    examplePoly1 =
      MvPolynomial.X 0 ^ 4 + 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        2 * MvPolynomial.X 1 ^ 4 := rfl

private lemma examplePoly1_eq_std :
    examplePoly1 =
      MvPolynomial.C 1 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0 +
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 2 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4 := by
  rw [examplePoly1_def, map_one, map_ofNat MvPolynomial.C 4, map_ofNat MvPolynomial.C 2]
  ring

/-- `examplePoly1` is nonzero. -/
theorem examplePoly1_ne_zero : examplePoly1 ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp [examplePoly1_def] at hev

/-- `examplePoly1` is homogeneous of degree `4`. -/
theorem isHomogeneous_examplePoly1 : examplePoly1.IsHomogeneous 4 := by
  rw [examplePoly1_eq_std]
  have h1 : (MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 4 *
      MvPolynomial.X 1 ^ 0).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 4)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 0)
  have h2 : (MvPolynomial.C (4 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X 1 ^ 2).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (4 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
  have h3 : (MvPolynomial.C (2 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 0 *
      MvPolynomial.X 1 ^ 4).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 4)
  exact (h1.add h2).add h3

private lemma pderiv_zero_examplePoly1 :
    MvPolynomial.pderiv 0 examplePoly1 =
      4 * MvPolynomial.X 0 ^ 3 + 8 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [examplePoly1_eq_std, map_add, map_add, pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2,
    pderiv_zero_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  norm_num [map_ofNat]

private lemma pderiv_one_examplePoly1 :
    MvPolynomial.pderiv 1 examplePoly1 =
      8 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 8 * MvPolynomial.X 1 ^ 3 := by
  rw [examplePoly1_eq_std, map_add, map_add, pderiv_one_monomial_fin2, pderiv_one_monomial_fin2,
    pderiv_one_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add]
  norm_num [map_ofNat]

/-- The first-order partial derivatives of `examplePoly1` have no nonzero common complex zero in
`ℂ^2`. -/
theorem no_common_zero_partialDeriv_one_examplePoly1 :
    ¬ ∃ c : EuclideanSpace ℂ (Fin 2), c ≠ 0 ∧
      ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
        MvPolynomial.eval (c : Fin 2 → ℂ) (partialDeriv α examplePoly1) = 0 := by
  rintro ⟨c, hc_ne, hzero⟩
  have h0 := hzero (Finsupp.single 0 1) (by simp)
  have h1 := hzero (Finsupp.single 1 1) (by simp)
  rw [partialDeriv_single_one, pderiv_zero_examplePoly1] at h0
  rw [partialDeriv_single_one, pderiv_one_examplePoly1] at h1
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at h0 h1
  have hy5 : (8 : ℂ) * c 1 ^ 5 = 0 := by
    linear_combination (c 1 ^ 2 + c 0 ^ 2) * h1 - 2 * c 0 * c 1 * h0
  have hc1 : c 1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy5).resolve_left (by norm_num))
  rw [hc1] at h0
  have hc0_pow : (4 : ℂ) * c 0 ^ 3 = 0 := by linear_combination h0
  have hc0 : c 0 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc0_pow).resolve_left (by norm_num))
  exact hc_ne (by ext i; fin_cases i <;> assumption)

/-- The Khavinson–Shapiro exponent of `examplePoly1` ($x^4 + 4 x^2 y^2 + 2 y^4$) is `3`. -/
theorem khavinsonShapiroExponent_examplePoly1 :
    khavinsonShapiroExponent examplePoly1 = 3 := by
  have hlow : 4 - 1 ≤ khavinsonShapiroExponent examplePoly1 :=
    sub_le_khavinsonShapiroExponent_of_no_common_zero (by decide) isHomogeneous_examplePoly1
      (by decide) no_common_zero_partialDeriv_one_examplePoly1
  have hupp : khavinsonShapiroExponent examplePoly1 ≤ 4 - 1 :=
    khavinsonShapiroExponent_le_sub_one_of_two_le_dim (by decide) (by decide)
      isHomogeneous_examplePoly1
  exact le_antisymm hupp hlow

/-- Second explicit bivariate quartic example over `ℝ`:
$P_{\mathbb{R}}(x, y) = x^4 + 2 x^2 y^2 + y^4 = (x^2 + y^2)^2$. -/
noncomputable def examplePoly2Real : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 0 ^ 4 + 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 1 ^ 4

/-- Definitional expansion of `examplePoly2Real`. -/
theorem examplePoly2Real_def :
    examplePoly2Real =
      MvPolynomial.X 0 ^ 4 + 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 1 ^ 4 := rfl

/-- Complexification $P(x, y) = x^4 + 2 x^2 y^2 + y^4$ of `examplePoly2Real`. -/
noncomputable def examplePoly2 : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ) examplePoly2Real

/-- Definitional expansion of `examplePoly2`. -/
theorem examplePoly2_def :
    examplePoly2 = MvPolynomial.map (algebraMap ℝ ℂ) examplePoly2Real := rfl

private lemma examplePoly2Real_eq_std :
    examplePoly2Real =
      MvPolynomial.C 1 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0 +
        MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4 := by
  rw [examplePoly2Real_def, map_one, map_ofNat MvPolynomial.C 2]
  ring

private lemma examplePoly2_eq_std :
    examplePoly2 =
      MvPolynomial.C 1 * MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 0 +
        MvPolynomial.C 2 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 +
        MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 4 := by
  rw [examplePoly2_def, examplePoly2Real_def]
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X, map_one]
  ring

/-- `examplePoly2Real` is homogeneous of degree `4`. -/
theorem isHomogeneous_examplePoly2Real : examplePoly2Real.IsHomogeneous 4 := by
  rw [examplePoly2Real_eq_std]
  have h1 : (MvPolynomial.C (1 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 4 *
      MvPolynomial.X 1 ^ 0).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℝ)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow 4)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow 0)
  have h2 : (MvPolynomial.C (2 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X 1 ^ 2).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (2 : ℝ)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow 2)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow 2)
  have h3 : (MvPolynomial.C (1 : ℝ) * MvPolynomial.X (0 : Fin 2) ^ 0 *
      MvPolynomial.X 1 ^ 4).IsHomogeneous 4 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℝ)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow 0)).mul
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow 4)
  exact (h1.add h2).add h3

/-- `examplePoly2` is homogeneous of degree `4`. -/
theorem isHomogeneous_examplePoly2 : examplePoly2.IsHomogeneous 4 :=
  isHomogeneous_examplePoly2Real.map (algebraMap ℝ ℂ)

/-- `examplePoly2` is nonzero. -/
theorem examplePoly2_ne_zero : examplePoly2 ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp [examplePoly2_def, examplePoly2Real_def] at hev

private lemma pderiv_zero_examplePoly2Real :
    MvPolynomial.pderiv 0 examplePoly2Real =
      4 * MvPolynomial.X 0 ^ 3 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [examplePoly2Real_eq_std, map_add, map_add, pderiv_zero_monomial_fin2,
    pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  norm_num [map_ofNat]

private lemma pderiv_one_examplePoly2Real :
    MvPolynomial.pderiv 1 examplePoly2Real =
      4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 4 * MvPolynomial.X 1 ^ 3 := by
  rw [examplePoly2Real_eq_std, map_add, map_add, pderiv_one_monomial_fin2,
    pderiv_one_monomial_fin2, pderiv_one_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add]
  norm_num [map_ofNat]

private lemma pderiv_zero_examplePoly2 :
    MvPolynomial.pderiv 0 examplePoly2 =
      4 * MvPolynomial.X 0 ^ 3 + 4 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 := by
  rw [examplePoly2_eq_std, map_add, map_add, pderiv_zero_monomial_fin2,
    pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  norm_num [map_ofNat]

private lemma pderiv_one_examplePoly2 :
    MvPolynomial.pderiv 1 examplePoly2 =
      4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 4 * MvPolynomial.X 1 ^ 3 := by
  rw [examplePoly2_eq_std, map_add, map_add, pderiv_one_monomial_fin2,
    pderiv_one_monomial_fin2, pderiv_one_monomial_fin2]
  simp only [Nat.cast_ofNat, Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add]
  norm_num [map_ofNat]

/-- Over `ℝ`, the only common root of the first-order partial derivatives of `examplePoly2Real` is
`(0, 0)`, showing that complex zeros cannot be omitted when computing the Khavinson–Shapiro
exponent of real polynomials. -/
theorem real_common_zero_partialDeriv_one_examplePoly2 (x : Fin 2 → ℝ)
    (hzero : ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval x (partialDeriv α examplePoly2Real) = 0) :
    x = 0 := by
  have h0 := hzero (Finsupp.single 0 1) (by simp)
  have h1 := hzero (Finsupp.single 1 1) (by simp)
  rw [partialDeriv_single_one, pderiv_zero_examplePoly2Real] at h0
  rw [partialDeriv_single_one, pderiv_one_examplePoly2Real] at h1
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at h0 h1
  have hsum : (4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ^ 2 = 0 := by
    linear_combination x 0 * h0 + x 1 * h1
  have hsq0 : x 0 ^ 2 + x 1 ^ 2 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  ext i; fin_cases i <;> assumption

/-- The nonzero complex vector `c = (1, i)` in `EuclideanSpace ℂ (Fin 2)` is a common zero of all
first-order partial derivatives of `examplePoly2`. -/
theorem common_zero_partialDeriv_one_examplePoly2_I :
    let c : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    c ≠ 0 ∧ ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval (c : Fin 2 → ℂ) (partialDeriv α examplePoly2) = 0 := by
  dsimp only
  refine ⟨fun hc0 ↦ ?_, fun α hα ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hc0
    simp at h0
  · rcases fin2_degree_eq_one_iff.mp hα with rfl | rfl
    · rw [partialDeriv_single_one, pderiv_zero_examplePoly2]
      simp [Complex.I_sq]
    · rw [partialDeriv_single_one, pderiv_one_examplePoly2]
      simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hI3]; ring

/-- The first-order partial derivatives of `examplePoly2` admit a nonzero complex common zero in
`ℂ^2` (witnessed by `(1, i)`). -/
theorem exists_complex_common_zero_partialDeriv_one_examplePoly2 :
    ∃ c : EuclideanSpace ℂ (Fin 2), c ≠ 0 ∧
      ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
        MvPolynomial.eval (c : Fin 2 → ℂ) (partialDeriv α examplePoly2) = 0 :=
  ⟨WithLp.toLp 2 ![1, Complex.I], common_zero_partialDeriv_one_examplePoly2_I⟩

private lemma partialDeriv_two_zero_examplePoly2 :
    partialDeriv (Finsupp.single 0 2) examplePoly2 =
      12 * MvPolynomial.X 0 ^ 2 + 4 * MvPolynomial.X 1 ^ 2 := by
  have hsplit : (Finsupp.single (0 : Fin 2) 2 : Fin 2 →₀ ℕ) =
      Finsupp.single 0 1 + Finsupp.single 0 1 := by rw [← Finsupp.single_add]
  have hp0 : MvPolynomial.pderiv 0 examplePoly2 =
      MvPolynomial.C 4 * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 +
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 := by
    rw [pderiv_zero_examplePoly2, map_ofNat MvPolynomial.C 4]
    ring
  rw [hsplit, partialDeriv_add_index, partialDeriv_single_one, partialDeriv_single_one, hp0,
    map_add, pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2]
  norm_num [map_ofNat]

private lemma partialDeriv_two_one_examplePoly2 :
    partialDeriv (Finsupp.single 1 2) examplePoly2 =
      4 * MvPolynomial.X 0 ^ 2 + 12 * MvPolynomial.X 1 ^ 2 := by
  have hsplit : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) =
      Finsupp.single 1 1 + Finsupp.single 1 1 := by rw [← Finsupp.single_add]
  have hp1 : MvPolynomial.pderiv 1 examplePoly2 =
      MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 +
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 := by
    rw [pderiv_one_examplePoly2, map_ofNat MvPolynomial.C 4]
    ring
  rw [hsplit, partialDeriv_add_index, partialDeriv_single_one, partialDeriv_single_one, hp1,
    map_add, pderiv_one_monomial_fin2, pderiv_one_monomial_fin2]
  norm_num [map_ofNat]

/-- The second-order partial derivatives of `examplePoly2` have no nonzero common complex zero in
`ℂ^2`. -/
theorem no_common_zero_partialDeriv_two_examplePoly2 :
    ¬ ∃ c : EuclideanSpace ℂ (Fin 2), c ≠ 0 ∧
      ∀ α : Fin 2 →₀ ℕ, α.degree = 2 →
        MvPolynomial.eval (c : Fin 2 → ℂ) (partialDeriv α examplePoly2) = 0 := by
  rintro ⟨c, hc_ne, hzero⟩
  have h00 := hzero (Finsupp.single 0 2) (by simp)
  have h11 := hzero (Finsupp.single 1 2) (by simp)
  rw [partialDeriv_two_zero_examplePoly2] at h00
  rw [partialDeriv_two_one_examplePoly2] at h11
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X] at h00 h11
  have hx2 : (32 : ℂ) * c 0 ^ 2 = 0 := by linear_combination 3 * h00 - h11
  have hy2 : (32 : ℂ) * c 1 ^ 2 = 0 := by linear_combination 3 * h11 - h00
  have hc0 : c 0 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx2).resolve_left (by norm_num))
  have hc1 : c 1 = 0 :=
    eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hy2).resolve_left (by norm_num))
  exact hc_ne (by ext i; fin_cases i <;> assumption)

/-- The Khavinson–Shapiro exponent of `examplePoly2` ($x^4 + 2 x^2 y^2 + y^4$) is `2`. -/
theorem khavinsonShapiroExponent_examplePoly2 :
    khavinsonShapiroExponent examplePoly2 = 2 := by
  obtain ⟨hc_ne, hzero1⟩ := common_zero_partialDeriv_one_examplePoly2_I
  have hupp : khavinsonShapiroExponent examplePoly2 ≤ 4 - 1 - 1 :=
    khavinsonShapiroExponent_le_of_common_zero isHomogeneous_examplePoly2 (by decide) hc_ne hzero1
  have hlow : 4 - 2 ≤ khavinsonShapiroExponent examplePoly2 :=
    sub_le_khavinsonShapiroExponent_of_no_common_zero (by decide) isHomogeneous_examplePoly2
      (by decide) no_common_zero_partialDeriv_two_examplePoly2
  exact le_antisymm hupp hlow

/-- `examplePoly2` is Khavinson–Shapiro amenable of degree `4` (since $\partial_0^3 P = 24 z_0$ and
$\partial_1^3 P = 24 z_1$). -/
theorem isAmenable_examplePoly2 : IsAmenable examplePoly2 4 := by
  refine ⟨isHomogeneous_examplePoly2, by decide, fun j ↦ ?_⟩
  fin_cases j
  · refine ⟨Finsupp.single 0 3, by simp, 24, by norm_num, ?_⟩
    have hsplit : (Finsupp.single (0 : Fin 2) 3 : Fin 2 →₀ ℕ) =
        Finsupp.single 0 1 + Finsupp.single 0 2 := by rw [← Finsupp.single_add]
    have hp00 : partialDeriv (Finsupp.single 0 2) examplePoly2 =
        MvPolynomial.C 12 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 +
          MvPolynomial.C 4 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      rw [partialDeriv_two_zero_examplePoly2, map_ofNat MvPolynomial.C 12,
        map_ofNat MvPolynomial.C 4]
      ring
    rw [hsplit, partialDeriv_add_index, partialDeriv_single_one, hp00, map_add,
      pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2]
    norm_num [map_ofNat]
  · refine ⟨Finsupp.single 1 3, by simp, 24, by norm_num, ?_⟩
    have hsplit : (Finsupp.single (1 : Fin 2) 3 : Fin 2 →₀ ℕ) =
        Finsupp.single 1 1 + Finsupp.single 1 2 := by rw [← Finsupp.single_add]
    have hp11 : partialDeriv (Finsupp.single 1 2) examplePoly2 =
        MvPolynomial.C 4 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 +
          MvPolynomial.C 12 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
      rw [partialDeriv_two_one_examplePoly2, map_ofNat MvPolynomial.C 4,
        map_ofNat MvPolynomial.C 12]
      ring
    rw [hsplit, partialDeriv_add_index, partialDeriv_single_one, hp11, map_add,
      pderiv_one_monomial_fin2, pderiv_one_monomial_fin2]
    norm_num [map_ofNat]

/-- Homogeneous quadratic polynomial $Q(x, y) = x^2 + x y + y^2$ witnessing strict generality of
the full-rank linear-derivative criterion over Khavinson–Shapiro amenability. -/
noncomputable def nonAmenableExample : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2

/-- Definitional expansion of `nonAmenableExample`. -/
theorem nonAmenableExample_def :
    nonAmenableExample =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2 := rfl

private lemma nonAmenableExample_eq_std :
    nonAmenableExample =
      MvPolynomial.C 1 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 +
        MvPolynomial.C 1 * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 1 +
        MvPolynomial.C 1 * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 := by
  rw [nonAmenableExample_def, map_one]; ring

/-- `nonAmenableExample` is nonzero. -/
theorem nonAmenableExample_ne_zero : nonAmenableExample ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
  simp [nonAmenableExample_def] at hev

/-- `nonAmenableExample` is homogeneous of degree `2`. -/
theorem isHomogeneous_nonAmenableExample : nonAmenableExample.IsHomogeneous 2 := by
  rw [nonAmenableExample_eq_std]
  have h1 : (MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 2 *
      MvPolynomial.X 1 ^ 0).IsHomogeneous 2 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 0)
  have h2 : (MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 1 *
      MvPolynomial.X 1 ^ 1).IsHomogeneous 2 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 1)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 1)
  have h3 : (MvPolynomial.C (1 : ℂ) * MvPolynomial.X (0 : Fin 2) ^ 0 *
      MvPolynomial.X 1 ^ 2).IsHomogeneous 2 := by
    simpa using ((MvPolynomial.isHomogeneous_C (Fin 2) (1 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 0)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)).pow 2)
  exact (h1.add h2).add h3

private lemma pderiv_zero_nonAmenableExample :
    MvPolynomial.pderiv 0 nonAmenableExample = 2 * MvPolynomial.X 0 + MvPolynomial.X 1 := by
  rw [nonAmenableExample_eq_std, map_add, map_add, pderiv_zero_monomial_fin2,
    pderiv_zero_monomial_fin2, pderiv_zero_monomial_fin2]
  norm_num [map_ofNat]

private lemma pderiv_one_nonAmenableExample :
    MvPolynomial.pderiv 1 nonAmenableExample = MvPolynomial.X 0 + 2 * MvPolynomial.X 1 := by
  rw [nonAmenableExample_eq_std, map_add, map_add, pderiv_one_monomial_fin2,
    pderiv_one_monomial_fin2, pderiv_one_monomial_fin2]
  norm_num [map_ofNat]

/-- `nonAmenableExample` ($x^2 + x y + y^2$) has Khavinson–Shapiro exponent `1` (and hence full
linear-derivative rank `2`). -/
theorem khavinsonShapiroExponent_nonAmenableExample :
    khavinsonShapiroExponent nonAmenableExample = 1 := by
  have hno : ¬ ∃ c : EuclideanSpace ℂ (Fin 2), c ≠ 0 ∧
      ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
        MvPolynomial.eval (c : Fin 2 → ℂ) (partialDeriv α nonAmenableExample) = 0 := by
    rintro ⟨c, hc_ne, hzero⟩
    have h0 := hzero (Finsupp.single 0 1) (by simp)
    have h1 := hzero (Finsupp.single 1 1) (by simp)
    rw [partialDeriv_single_one, pderiv_zero_nonAmenableExample] at h0
    rw [partialDeriv_single_one, pderiv_one_nonAmenableExample] at h1
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X] at h0 h1
    have hc0 : (3 : ℂ) * c 0 = 0 := by linear_combination 2 * h0 - h1
    have hc1 : (3 : ℂ) * c 1 = 0 := by linear_combination 2 * h1 - h0
    have hc0_eq : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_left (by norm_num)
    have hc1_eq : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_left (by norm_num)
    exact hc_ne (by ext i; fin_cases i <;> assumption)
  have hlow : 2 - 1 ≤ khavinsonShapiroExponent nonAmenableExample :=
    sub_le_khavinsonShapiroExponent_of_no_common_zero (by decide) isHomogeneous_nonAmenableExample
      (by decide) hno
  have hupp : khavinsonShapiroExponent nonAmenableExample ≤ 2 - 1 :=
    khavinsonShapiroExponent_le_sub_one_of_two_le_dim (by decide) (by decide)
      isHomogeneous_nonAmenableExample
  exact le_antisymm hupp hlow

/-- `nonAmenableExample` ($x^2 + x y + y^2$) is **not** Khavinson–Shapiro amenable, proving that
having full linear-derivative rank ($\dim_{\mathbb{C}} V_{k-1}(P) = d$) is strictly more general
than amenability. -/
theorem not_isAmenable_nonAmenableExample : ¬ IsAmenable nonAmenableExample 2 := by
  rintro ⟨_, _, hall⟩
  obtain ⟨α, hα, a, _, hderiv⟩ := hall 0
  rcases fin2_degree_eq_one_iff.mp hα with rfl | rfl
  · rw [partialDeriv_single_one, pderiv_zero_nonAmenableExample] at hderiv
    have hev := congrArg (MvPolynomial.eval ![0, 1]) hderiv
    simp at hev
  · rw [partialDeriv_single_one, pderiv_one_nonAmenableExample] at hderiv
    have hev := congrArg (MvPolynomial.eval ![0, 1]) hderiv
    simp at hev

end Examples

/-! ### 5. Counterexamples to Un-Repaired Section 1 Statements -/

section ErrataCounterexamples

/-- Complex homogeneous quadratic polynomial $P(z_0, z_1) = (z_0 - i z_1)^2$ serving as a
counterexample to the un-repaired conjugated-vector upper bound. -/
noncomputable def errataPoly1 : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2

/-- Definitional expansion of `errataPoly1`. -/
theorem errataPoly1_def :
    errataPoly1 = (MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1) ^ 2 := rfl

/-- Unit-norm common complex root $c = 2^{-1/2}(i, 1)$ of $\{\partial_0 P, \partial_1 P\}$ for
`errataPoly1`. -/
noncomputable def errataVec1 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹ * Complex.I, (Real.sqrt 2 : ℂ)⁻¹]

/-- Definitional expansion of `errataVec1`. -/
theorem errataVec1_def :
    errataVec1 = WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹ * Complex.I, (Real.sqrt 2 : ℂ)⁻¹] := rfl

private noncomputable def errataAuxVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![1, Complex.I]

private lemma norm_errataAuxVec : ‖errataAuxVec‖ = Real.sqrt 2 := by
  have hsq : ‖errataAuxVec‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [errataAuxVec]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma hermitianLinearForm_errataAuxVec :
    hermitianLinearForm errataAuxVec =
      MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1 := by
  rw [hermitianLinearForm_def, Fin.sum_univ_two]
  simp only [errataAuxVec, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
    map_one, one_mul, RCLike.star_def, Complex.conj_I, map_neg]
  ring

private lemma errataPoly1_eq_hermitianLinearForm_sq :
    errataPoly1 = hermitianLinearForm errataAuxVec ^ 2 := by
  rw [errataPoly1_def, hermitianLinearForm_errataAuxVec]

private lemma conjVec_errataVec1_eq_smul :
    conjVec errataVec1 = (-(Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • errataAuxVec := by
  ext j
  fin_cases j
  · simp [errataVec1, errataAuxVec, RCLike.star_def, Complex.conj_I]
  · simp [errataVec1, errataAuxVec, RCLike.star_def, ← Complex.ofReal_inv, mul_assoc]

private lemma hermitianLinearForm_conjVec_errataVec1 :
    hermitianLinearForm (conjVec errataVec1) =
      ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) • hermitianLinearForm errataAuxVec := by
  rw [conjVec_errataVec1_eq_smul, hermitianLinearForm_smul]
  congr 1
  simp [RCLike.star_def, Complex.conj_I, ← Complex.ofReal_inv]

/-- **Counterexample to the un-repaired conjugated-vector upper bound**: for
`errataPoly1` ($P(z_0, z_1) = (z_0 - i z_1)^2$, $k = 2$, $\rho = 1$) and `errataVec1`
($c = 2^{-1/2}(i, 1)$):
1. `errataPoly1 ≠ 0` and `errataPoly1.IsHomogeneous 2`,
2. `‖errataVec1‖ = 1` and `(∂^α errataPoly1)(errataVec1) = 0` for all `|α| = 1`,
3. with the literal un-conjugated constant `C₂_lit`, the inequality fails strictly at `m = 2`,
4. no constant `C > 0` independent of `m` satisfies
   `‖errataPoly1 * ⟨z, conjVec errataVec1⟩_2^m‖_a ≤ C * m^((2 - 1 - 1)/2) *
   ‖⟨z, conjVec errataVec1⟩_2^m‖_a` for all `m ≥ 2`. -/
theorem counterexample_ksUpper_conjVec :
    errataPoly1 ≠ 0 ∧
    errataPoly1.IsHomogeneous 2 ∧
    ‖errataVec1‖ = 1 ∧
    (∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval (errataVec1 : Fin 2 → ℂ) (partialDeriv α errataPoly1) = 0) ∧
    (let C₂_lit := Real.sqrt
        (∑ α ∈ (Finset.Ioc 1 2).biUnion ((Finset.univ : Finset (Fin 2)).finsuppAntidiag ·),
          ‖MvPolynomial.eval (errataVec1 : Fin 2 → ℂ)
            (partialDeriv α (conjCoeff errataPoly1))‖ ^ 2 /
            (MvPolynomial.multiFactorial α : ℝ));
      C₂_lit * (2 : ℝ) ^ (((2 - 1 - 1 : ℕ) : ℝ) / 2) *
          MvPolynomial.fischerNorm (hermitianLinearForm (conjVec errataVec1) ^ 2) <
        MvPolynomial.fischerNorm (errataPoly1 * hermitianLinearForm (conjVec errataVec1) ^ 2)) ∧
    ¬ ∃ C > 0, ∀ m : ℕ, m ≥ 2 →
      MvPolynomial.fischerNorm (errataPoly1 * hermitianLinearForm (conjVec errataVec1) ^ m) ≤
        C * (m : ℝ) ^ (((2 - 1 - 1 : ℕ) : ℝ) / 2) *
          MvPolynomial.fischerNorm (hermitianLinearForm (conjVec errataVec1) ^ m) := by
  have hw_ne : errataAuxVec ≠ 0 := by
    intro h0
    have hn := norm_errataAuxVec
    rw [h0, norm_zero] at hn
    linarith [Real.sqrt_pos.mpr (two_pos : (0 : ℝ) < 2)]
  have hP0 : errataPoly1 ≠ 0 := by
    rw [errataPoly1_eq_hermitianLinearForm_sq]
    exact hermitianLinearForm_pow_ne_zero hw_ne 2
  have hP_hom : errataPoly1.IsHomogeneous 2 := by
    rw [errataPoly1_eq_hermitianLinearForm_sq]
    exact isHomogeneous_hermitianLinearForm_pow errataAuxVec 2
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hc_norm : ‖errataVec1‖ = 1 := by
    have hsq : ‖errataVec1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [errataVec1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul,
        norm_inv, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hsqrt2_pos.le,
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [norm_nonneg errataVec1]
  have heval_orth : MvPolynomial.eval (errataVec1 : Fin 2 → ℂ)
      (hermitianLinearForm errataAuxVec) = 0 := by
    rw [eval_hermitianLinearForm, Fin.sum_univ_two]
    simp [errataVec1, errataAuxVec, RCLike.star_def, Complex.conj_I]
  have hzero : ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval (errataVec1 : Fin 2 → ℂ) (partialDeriv α errataPoly1) = 0 := by
    intro α hα
    rcases fin2_degree_eq_one_iff.mp hα with rfl | rfl <;>
      · rw [partialDeriv_single_one, errataPoly1_eq_hermitianLinearForm_sq,
          pderiv_hermitianLinearForm_pow, MvPolynomial.smul_eq_C_mul, pow_one,
          map_mul, heval_orth, mul_zero]
  have hprod_norm (m : ℕ) :
      MvPolynomial.fischerNorm (errataPoly1 * hermitianLinearForm (conjVec errataVec1) ^ m) =
        2 * Real.sqrt ((m + 2).factorial : ℝ) := by
    let u : ℂ := (Real.sqrt 2 : ℂ)⁻¹ * Complex.I
    have hu_norm : ‖u‖ = (Real.sqrt 2)⁻¹ := by
      simp [u, Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le]
    have hrew : errataPoly1 * hermitianLinearForm (conjVec errataVec1) ^ m =
        (u ^ m) • (hermitianLinearForm errataAuxVec ^ (m + 2)) := by
      rw [errataPoly1_eq_hermitianLinearForm_sq, hermitianLinearForm_conjVec_errataVec1,
        show ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) = u from rfl, smul_pow, mul_smul_comm, ← pow_add,
        add_comm 2 m]
    rw [hrew, MvPolynomial.fischerNorm_smul, norm_pow, hu_norm,
      fischerNorm_hermitianLinearForm_pow, norm_errataAuxVec, pow_add (Real.sqrt 2) m 2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), inv_pow]
    have hs2_ne : Real.sqrt 2 ^ m ≠ 0 := pow_ne_zero m hsqrt2_pos.ne'
    field_simp [hs2_ne]
  have hrhs_norm (m : ℕ) :
      MvPolynomial.fischerNorm (hermitianLinearForm (conjVec errataVec1) ^ m) =
        Real.sqrt (m.factorial : ℝ) := by
    rw [fischerNorm_hermitianLinearForm_pow, norm_conjVec, hc_norm, one_pow, mul_one]
  refine ⟨hP0, hP_hom, hc_norm, hzero, ?_, ?_⟩
  · dsimp only
    have hIoc : Finset.Ioc 1 2 = ({2} : Finset ℕ) := by decide
    have hPstar_hom : (conjCoeff errataPoly1).IsHomogeneous 2 :=
      isHomogeneous_conjCoeff_iff.mpr hP_hom
    have hsum8 : (∑ α ∈ (Finset.Ioc 1 2).biUnion ((Finset.univ : Finset (Fin 2)).finsuppAntidiag ·),
        ‖MvPolynomial.eval (errataVec1 : Fin 2 → ℂ)
          (partialDeriv α (conjCoeff errataPoly1))‖ ^ 2 /
          (MvPolynomial.multiFactorial α : ℝ)) = 8 := by
      rw [hIoc, Finset.singleton_biUnion]
      have hterm : ∀ α ∈ (Finset.univ : Finset (Fin 2)).finsuppAntidiag 2,
          ‖MvPolynomial.eval (errataVec1 : Fin 2 → ℂ)
            (partialDeriv α (conjCoeff errataPoly1))‖ ^ 2 /
            (MvPolynomial.multiFactorial α : ℝ) =
          (MvPolynomial.multiFactorial α : ℝ) * ‖errataPoly1.coeff α‖ ^ 2 := by
        intro α hα
        have hdeg : α.degree = 2 := by
          rw [Finsupp.degree_eq_sum]; exact (Finset.mem_finsuppAntidiag.mp hα).1
        have hfac_ne : (MvPolynomial.multiFactorial α : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero α)
        rw [partialDeriv_eq_C_of_isHomogeneous_of_degree_eq hPstar_hom hdeg, MvPolynomial.eval_C,
          coeff_conjCoeff, norm_mul, Complex.norm_natCast, norm_star, mul_pow]
        field_simp [hfac_ne]
      have hsub : errataPoly1.support ⊆ (Finset.univ : Finset (Fin 2)).finsuppAntidiag 2 := by
        intro α hα
        refine Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩
        rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
        exact hP_hom (MvPolynomial.mem_support_iff.mp hα)
      rw [Finset.sum_congr rfl hterm,
        ← Finset.sum_subset hsub (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.mp hα]; simp),
        ← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity), ← MvPolynomial.fischerNorm_def]
      have hf0 := hprod_norm 0
      simp only [pow_zero, mul_one, zero_add, Nat.factorial_two, Nat.cast_ofNat] at hf0
      rw [hf0, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hsum8, show ((2 - 1 - 1 : ℕ) : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      hrhs_norm 2, hprod_norm 2]
    have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    have h4 : ((2 + 2).factorial : ℝ) = 24 := by norm_num
    rw [h2, h4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have hlt_sq : (16 : ℝ) < (2 * Real.sqrt 24) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
      norm_num
    rw [show (8 : ℝ) * 2 = 16 by norm_num,
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 24)]
    exact Real.sqrt_lt_sqrt (by norm_num) hlt_sq
  · rintro ⟨C, hC_pos, hbound⟩
    let m : ℕ := max 2 (Nat.ceil (C ^ 2) + 1)
    have hm2 : m ≥ 2 := le_max_left _ _
    have hbm := hbound m hm2
    rw [show ((2 - 1 - 1 : ℕ) : ℝ) / 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      hprod_norm m, hrhs_norm m] at hbm
    have hsq := pow_le_pow_left₀ (by positivity) hbm 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hfac : ((m + 2).factorial : ℝ) = ((m + 2 : ℝ) * (m + 1 : ℝ)) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
      push_cast; ring
    rw [hfac] at hsq
    have hm_fac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hquad_le : 4 * ((m + 2 : ℝ) * (m + 1 : ℝ)) ≤ C ^ 2 :=
      le_of_mul_le_mul_right (by linarith) hm_fac_pos
    have hm_gt : C ^ 2 < (m : ℝ) := by
      have hceil : C ^ 2 ≤ (Nat.ceil (C ^ 2) : ℝ) := Nat.le_ceil _
      have hm_ge : (Nat.ceil (C ^ 2) + 1 : ℕ) ≤ m := le_max_right _ _
      have hm_cast : (Nat.ceil (C ^ 2) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
      linarith
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- Homogeneous quadratic monomial $P(z_0, z_1) = z_0^2$ serving as a counterexample to the
un-repaired supremum upper bound on $S_m^a(P)$. -/
noncomputable def errataPoly2 : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ 2

/-- Definitional expansion of `errataPoly2`. -/
theorem errataPoly2_def : errataPoly2 = MvPolynomial.X 0 ^ 2 := rfl

/-- Nonzero common complex root $c = (0, 1)$ of $\{\partial_0 P, \partial_1 P\}$ for
`errataPoly2`. -/
noncomputable def errataVec2 : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![0, 1]

/-- Definitional expansion of `errataVec2`. -/
theorem errataVec2_def : errataVec2 = WithLp.toLp 2 ![0, 1] := rfl

/-- For every `m ≥ 1`, `apolarSupProduct m errataPoly2` strictly exceeds `m` (witnessed on the
unit-norm monomial $f_m = (m!)^{-1/2} z_0^m$, where $\|P f_m\|_a = \sqrt{(m + 1)(m + 2)} > m$). -/
theorem lt_apolarSupProduct_errataPoly2 {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) < apolarSupProduct m errataPoly2 := by
  let a : ℂ := ((Real.sqrt (m.factorial : ℝ))⁻¹ : ℝ)
  let f : MvPolynomial (Fin 2) ℂ := MvPolynomial.monomial (Finsupp.single 0 m) a
  have hf_hom : f.IsHomogeneous m := by
    intro β hβ
    rw [MvPolynomial.coeff_monomial] at hβ
    split_ifs at hβ with h
    · subst h; simp [Finsupp.weight_apply]
    · exact False.elim (hβ rfl)
  have hm_sqrt_pos : 0 < Real.sqrt (m.factorial : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos m))
  have ha_norm : ‖a‖ = (Real.sqrt (m.factorial : ℝ))⁻¹ := by
    simp [a, Complex.norm_real, Real.norm_of_nonneg hm_sqrt_pos.le]
  have hf_norm : MvPolynomial.fischerNorm f = 1 := by
    rw [fischerNorm_monomial, MvPolynomial.multiFactorial_single, ha_norm,
      mul_inv_cancel₀ hm_sqrt_pos.ne']
  have hprod_eq : errataPoly2 * f = MvPolynomial.monomial (Finsupp.single 0 (m + 2)) a := by
    rw [errataPoly2_def, MvPolynomial.X_pow_eq_monomial]
    dsimp only [f]
    rw [MvPolynomial.monomial_mul_monomial, one_mul, ← Finsupp.single_add, add_comm 2 m]
  have hprod_norm_sq : MvPolynomial.fischerNorm (errataPoly2 * f) ^ 2 =
      (m + 2 : ℝ) * (m + 1 : ℝ) := by
    have hm_fac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hprod_eq, fischerNorm_monomial, MvPolynomial.multiFactorial_single, ha_norm, mul_pow,
      inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    field_simp [hm_fac_ne]
    ring
  have hm_lt_prod : (m : ℝ) < MvPolynomial.fischerNorm (errataPoly2 * f) := by
    have hm_nn : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have hsq_lt : (m : ℝ) ^ 2 < MvPolynomial.fischerNorm (errataPoly2 * f) ^ 2 := by
      rw [hprod_norm_sq]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    rw [← Real.sqrt_sq hm_nn, ← Real.sqrt_sq (MvPolynomial.fischerNorm_nonneg _)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  exact hm_lt_prod.trans_le (le_apolarSupProduct_of_fischerNorm_eq_one errataPoly2 hf_hom hf_norm)

/-- **Counterexample to the un-repaired supremum upper bound**: for `errataPoly2`
($P(z_0, z_1) = z_0^2$, $k = 2$, $\rho = 1$) and `errataVec2` ($c = (0, 1)$):
1. `errataPoly2 ≠ 0` and `errataPoly2.IsHomogeneous 2`,
2. `errataVec2 ≠ 0` and `(∂^α errataPoly2)(errataVec2) = 0` for all `|α| = 1`,
3. no constant `C₂ > 0` satisfies
   `apolarSupProduct m errataPoly2 ≤ C₂ * √(m ^ (2 - 1 - 1))` for all `m ≥ 1`. -/
theorem counterexample_apolarSupProduct_upper :
    errataPoly2 ≠ 0 ∧
    errataPoly2.IsHomogeneous 2 ∧
    errataVec2 ≠ 0 ∧
    (∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval (errataVec2 : Fin 2 → ℂ) (partialDeriv α errataPoly2) = 0) ∧
    ¬ ∃ C₂ > 0, ∀ m : ℕ, m ≥ 1 →
      apolarSupProduct m errataPoly2 ≤ C₂ * Real.sqrt ((m : ℝ) ^ (2 - 1 - 1)) := by
  have hP0 : errataPoly2 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [errataPoly2_def] at hev
  have hP_hom : errataPoly2.IsHomogeneous 2 := by
    simpa [errataPoly2_def] using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)).pow 2
  have hc_ne : errataVec2 ≠ 0 := by
    intro h0
    have h1 : errataVec2 1 = 0 := by simp [h0]
    simp [errataVec2] at h1
  have hzero : ∀ α : Fin 2 →₀ ℕ, α.degree = 1 →
      MvPolynomial.eval (errataVec2 : Fin 2 → ℂ) (partialDeriv α errataPoly2) = 0 := by
    intro α hα
    rcases fin2_degree_eq_one_iff.mp hα with rfl | rfl
    · rw [partialDeriv_single_one, errataPoly2_def, pderiv_X_pow]
      simp [errataVec2]
    · rw [partialDeriv_single_one, errataPoly2_def, pderiv_X_pow]
      have h01 : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
      simp [h01]
  refine ⟨hP0, hP_hom, hc_ne, hzero, ?_⟩
  rintro ⟨C₂, _, hbound⟩
  let m : ℕ := Nat.ceil C₂ + 1
  have hm1 : m ≥ 1 := by omega
  have hlt := lt_apolarSupProduct_errataPoly2 hm1
  have hle := hbound m hm1
  simp only [Nat.sub_self, pow_zero, Real.sqrt_one, mul_one] at hle
  have hceil : C₂ ≤ (Nat.ceil C₂ : ℝ) := Nat.le_ceil C₂
  have hm_cast : (m : ℝ) = (Nat.ceil C₂ : ℝ) + 1 := by simp [m]
  linarith

end ErrataCounterexamples

end Papers.arxiv_2402_19153
