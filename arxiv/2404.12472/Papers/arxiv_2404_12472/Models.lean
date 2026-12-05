module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialPotential

/-!
# Randomized Derivative Models and Iterated Root Processes

This module formalizes the mathematical objects from Section 1 of Galligo--Najnudel--Vu
(*Anti-concentration applied to roots of randomized derivatives of polynomials*,
`arXiv:2404.12472`):

1. **Usual randomized derivative model (`usualBasePoly`, `usualRandDerivPoly`, `usualBaseMeasure`,
   `usualDerivMeasure`, `usualIterRoots`, `usualIterMeasure`)**:
   the base polynomial `P_n(z) = ∏ j, (z - Z j)`, its randomized derivative
   `Q_n(z) = ∑ k, γ k ∏_{j ≠ k} (z - Z j)`, their empirical probability measures `μ_n` and `ν_n`,
   and the inductively iterated root tuples `(Z^{(n, j)})` and empirical measures `μ_{n, j}`,
   together with Borel measurability and prefix factorization lemmas for Markov/conditional
   independence.
2. **Circular randomized derivative model (`circularRandDerivPoly`, `circularDerivMeasure`,
   `circularIterRoots`, `circularIterMeasure`)**:
   the circular variant `V_n(z) = ∑ k, γ k (Z k + z) ∏_{j ≠ k} (z - Z j)`, its equivalence
   up to sign with `P_n(z) ∑ k, ((Z k + z) / (Z k - z)) γ k`, and its iterated root tuples and
   empirical measures.

See `Remarks` for the random matrix minor interpretation (`rmk:e-value_minors`), the limiting
cases `β = ∞` and `β = 0`, and unit-circle interlacing (`rmk:con`).

## Main declarations

* `Papers.arxiv_2404_12472.usualBasePoly`, `Papers.arxiv_2404_12472.usualRandDerivPoly`,
  `Papers.arxiv_2404_12472.usualBaseMeasure`, `Papers.arxiv_2404_12472.usualDerivMeasure`,
  `Papers.arxiv_2404_12472.usualIterRoots`, `Papers.arxiv_2404_12472.usualIterRootsPrefix`,
  `Papers.arxiv_2404_12472.usualIterMeasure`.
* `Papers.arxiv_2404_12472.circularRandDerivPoly`,
  `Papers.arxiv_2404_12472.circularDerivMeasure`,
  `Papers.arxiv_2404_12472.circularIterRoots`,
  `Papers.arxiv_2404_12472.circularIterRootsPrefix`,
  `Papers.arxiv_2404_12472.circularIterMeasure`.

## Source correspondence

Corresponds to the core definitions in Section 1 (`sec:introduction`, lines 58–218) of
`anti-concentration_randomized_derivative_4.tex`:
* `usualBasePoly`, `usualRandDerivPoly`, `usualBaseMeasure`, `usualDerivMeasure`:
  displays lines 60–70.
* `usualIterRoots`, `usualIterMeasure`: lines 84–90.
* `circularRandDerivPoly`, `circularDerivMeasure`, `circularIterRoots`, `circularIterMeasure`:
  displays lines 146–161.

## Formalization Notes

None (minor benign sign convention between line 147 and line 152 recorded in
`circularRandDerivPoly_eval_eq_neg_mul_sum` and `README.md`).
-/

@[expose] public section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Polynomial

namespace Papers.arxiv_2404_12472

/-! ### 1. Usual Randomized Derivative Polynomials and Empirical Measures -/

section UsualModel

/-- Base monic polynomial `P_n(z) = ∏ j, (z - Z j)` with prescribed roots `Z : Fin n → ℂ`. -/
noncomputable def usualBasePoly {n : ℕ} (Z : Fin n → ℂ) : ℂ[X] :=
  ∏ j : Fin n, (Polynomial.X - Polynomial.C (Z j))

/-- Definitional unfolding of `usualBasePoly`. -/
theorem usualBasePoly_def {n : ℕ} (Z : Fin n → ℂ) :
    usualBasePoly Z = ∏ j : Fin n, (Polynomial.X - Polynomial.C (Z j)) := rfl

/-- Evaluation formula for `usualBasePoly Z` at `z : ℂ`. -/
@[simp]
theorem usualBasePoly_eval {n : ℕ} (Z : Fin n → ℂ) (z : ℂ) :
    (usualBasePoly Z).eval z = ∏ j : Fin n, (z - Z j) := by
  simp [usualBasePoly_def, Polynomial.eval_prod]

/-- Every base polynomial `usualBasePoly Z` is monic. -/
theorem usualBasePoly_monic {n : ℕ} (Z : Fin n → ℂ) : (usualBasePoly Z).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

/-- Every base polynomial `usualBasePoly Z` is nonzero. -/
theorem usualBasePoly_ne_zero {n : ℕ} (Z : Fin n → ℂ) : usualBasePoly Z ≠ 0 :=
  (usualBasePoly_monic Z).ne_zero

/-- The degree of `usualBasePoly Z` equals `n`. -/
@[simp]
theorem usualBasePoly_natDegree {n : ℕ} (Z : Fin n → ℂ) : (usualBasePoly Z).natDegree = n := by
  rw [usualBasePoly_def, Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦
    Polynomial.monic_X_sub_C _]
  simp

/-- The multiset of roots of `usualBasePoly Z` equals `Z` as a multiset. -/
@[simp]
theorem usualBasePoly_roots {n : ℕ} (Z : Fin n → ℂ) :
    (usualBasePoly Z).roots = Multiset.ofList (List.ofFn Z) := by
  rw [usualBasePoly_def]
  have hprod : (∏ j : Fin n, (Polynomial.X - Polynomial.C (Z j))) =
      ((Multiset.ofList (List.ofFn Z)).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, ← Fin.prod_ofFn]
    rfl
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- Usual randomized derivative polynomial `Q_n(z) = ∑ k, γ k ∏_{j ≠ k} (z - Z j)`. -/
noncomputable def usualRandDerivPoly {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) : ℂ[X] :=
  ∑ k : Fin n, Polynomial.C (γ k : ℂ) *
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))

/-- Definitional unfolding of `usualRandDerivPoly`. -/
theorem usualRandDerivPoly_def {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    usualRandDerivPoly Z γ =
      ∑ k : Fin n, Polynomial.C (γ k : ℂ) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j)) := rfl

/-- Evaluation formula for `usualRandDerivPoly Z γ` at `z : ℂ`. -/
@[simp]
theorem usualRandDerivPoly_eval {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) (z : ℂ) :
    (usualRandDerivPoly Z γ).eval z =
      ∑ k : Fin n, (γ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (z - Z j) := by
  simp [usualRandDerivPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_prod]

/-- Upper degree bound `(usualRandDerivPoly Z γ).natDegree ≤ n - 1`. -/
theorem usualRandDerivPoly_natDegree_le {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    (usualRandDerivPoly Z γ).natDegree ≤ n - 1 := by
  rw [usualRandDerivPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
  simp [Finset.card_erase_of_mem (Finset.mem_univ k), Fintype.card_fin]

/-- Coefficient of `X ^ (n - 1)` in `usualRandDerivPoly Z γ` equals `∑ k, γ k`. -/
theorem usualRandDerivPoly_coeff_pred {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    (usualRandDerivPoly Z γ).coeff (n - 1) = ((∑ k : Fin n, γ k : ℝ) : ℂ) := by
  rw [usualRandDerivPoly_def, ← Polynomial.lcoeff_apply, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  have hmon : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).natDegree =
      n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k), Fintype.card_fin]
  have hlead : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).coeff (n - 1) =
      1 := by
    rw [← hdeg]
    exact hmon.leadingCoeff
  rw [hlead, mul_one]

/-- `usualRandDerivPoly Z γ` is nonzero whenever `∑ k, γ k ≠ 0`. -/
theorem usualRandDerivPoly_ne_zero {n : ℕ} (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) :
    usualRandDerivPoly Z γ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (n - 1)) h0
  rw [usualRandDerivPoly_coeff_pred, Polynomial.coeff_zero, Complex.ofReal_eq_zero] at hc
  exact hγ hc

/-- Exact degree `(usualRandDerivPoly Z γ).natDegree = n - 1` whenever `∑ k, γ k ≠ 0`. -/
theorem usualRandDerivPoly_natDegree {n : ℕ} (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) :
    (usualRandDerivPoly Z γ).natDegree = n - 1 := by
  refine le_antisymm (usualRandDerivPoly_natDegree_le Z γ)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [usualRandDerivPoly_coeff_pred]
  exact Complex.ofReal_ne_zero.mpr hγ

/-- Logarithmic-derivative factorization away from the roots of `usualBasePoly Z`. -/
theorem usualRandDerivPoly_eval_eq_mul_sum {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    {z : ℂ} (hz : ∀ j : Fin n, z ≠ Z j) :
    (usualRandDerivPoly Z γ).eval z =
      (usualBasePoly Z).eval z * ∑ k : Fin n, (γ k : ℂ) / (z - Z k) := by
  rw [usualRandDerivPoly_eval, usualBasePoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j) (Finset.mem_univ k)]
  have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hz k)
  field_simp [hzk]

/-- Scaling the weights `γ` by `c : ℝ` scales `usualRandDerivPoly Z γ` by `C (c : ℂ)`. -/
theorem usualRandDerivPoly_smul {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) (c : ℝ) :
    usualRandDerivPoly Z (fun k ↦ c * γ k) = Polynomial.C (c : ℂ) * usualRandDerivPoly Z γ := by
  rw [usualRandDerivPoly_def, usualRandDerivPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, map_mul, mul_assoc]

/-- Base empirical probability measure `μ_n = n⁻¹ ∑ k, δ_{Z k}`. -/
noncomputable def usualBaseMeasure {n : ℕ} [NeZero n] (Z : Fin n → ℂ) : ProbabilityMeasure ℂ :=
  TauCeti.Probability.empiricalMeasureOfFintype Z

/-- Definitional unfolding of `usualBaseMeasure`. -/
theorem usualBaseMeasure_def {n : ℕ} [NeZero n] (Z : Fin n → ℂ) :
    usualBaseMeasure Z = TauCeti.Probability.empiricalMeasureOfFintype Z := rfl

/-- Integration formula against `usualBaseMeasure Z`. -/
theorem integral_usualBaseMeasure {n : ℕ} [NeZero n] (Z : Fin n → ℂ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(usualBaseMeasure Z : Measure ℂ) = (n : ℝ)⁻¹ * ∑ k : Fin n, f (Z k) := by
  rw [usualBaseMeasure_def, ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass f,
    Fintype.card_fin, smul_eq_mul]

private lemma multiset_map_univ_val {n : ℕ} (f : Fin n → ℂ) :
    (Finset.univ : Finset (Fin n)).val.map f = Multiset.ofList (List.ofFn f) := by
  have huniv : (Finset.univ : Finset (Fin n)).val = ↑(List.finRange n) :=
    congrArg Finset.val (Fin.univ_def n)
  rw [huniv, Multiset.map_coe]
  congr 1
  exact List.ext_get (by simp) fun i _ _ ↦ by simp

/-- Identification of `usualBaseMeasure Z` with
`Polynomial.polyEmpiricalMeasure n (usualBasePoly Z)`. -/
theorem usualBaseMeasure_eq_polyEmpiricalMeasure {n : ℕ} [NeZero n] (Z : Fin n → ℂ) :
    usualBaseMeasure Z = Polynomial.polyEmpiricalMeasure n (usualBasePoly Z) := by
  rw [usualBaseMeasure_def, Polynomial.polyEmpiricalMeasure_def]
  refine TauCeti.Probability.empiricalMeasureOfFintype_eq_of_map_univ_val_eq ?_
  rw [multiset_map_univ_val, multiset_map_univ_val,
    Polynomial.multiset_polyRoots_eq_roots (usualBasePoly_ne_zero Z) (usualBasePoly_natDegree Z),
    usualBasePoly_roots]

/-- Borel measurability of `Z ↦ usualBaseMeasure Z`. -/
@[fun_prop]
theorem measurable_usualBaseMeasure {n : ℕ} [NeZero n] :
    Measurable (usualBaseMeasure (n := n)) :=
  TauCeti.Probability.measurable_empiricalMeasureOfFintype

/-- Empirical probability measure `ν_n` of the roots of `usualRandDerivPoly Z γ` for `n ≥ 2`. -/
noncomputable def usualDerivMeasure {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    ProbabilityMeasure ℂ :=
  let _ : NeZero (n - 1) := ⟨by omega⟩
  Polynomial.polyEmpiricalMeasure (n - 1) (usualRandDerivPoly Z γ)

/-- Definitional unfolding of `usualDerivMeasure`. -/
theorem usualDerivMeasure_def {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    usualDerivMeasure hn Z γ =
      let _ : NeZero (n - 1) := ⟨by omega⟩
      Polynomial.polyEmpiricalMeasure (n - 1) (usualRandDerivPoly Z γ) := rfl

/-- Integration formula against `usualDerivMeasure hn Z γ` when `∑ k, γ k ≠ 0`. -/
theorem integral_usualDerivMeasure {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) (f : ℂ → ℝ) :
    ∫ z, f z ∂(usualDerivMeasure hn Z γ : Measure ℂ) =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ((usualRandDerivPoly Z γ).roots.map f).sum := by
  let _ : NeZero (n - 1) := ⟨by omega⟩
  rw [usualDerivMeasure_def]
  exact Polynomial.integral_polyEmpiricalMeasure
    (usualRandDerivPoly_ne_zero Z hγ) (usualRandDerivPoly_natDegree Z hγ) f

/-- Scaling the weights `γ` by a nonzero scalar `c` preserves `usualDerivMeasure hn Z γ`. -/
theorem usualDerivMeasure_smul {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    usualDerivMeasure hn Z (fun k ↦ c * γ k) = usualDerivMeasure hn Z γ := by
  let _ : NeZero (n - 1) := ⟨by omega⟩
  simp only [usualDerivMeasure_def, Polynomial.polyEmpiricalMeasure_def, Polynomial.polyRoots_def,
    usualRandDerivPoly_smul, Polynomial.coeff_C_mul]
  congr 3
  funext i
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc)

private lemma continuous_coeff_finsetProd_X_sub_C {ι : Type*} (s : Finset ι) :
    ∀ k : ℕ, Continuous fun Z : ι → ℂ ↦
      (∏ j ∈ s, (Polynomial.X - Polynomial.C (Z j))).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa only [Finset.prod_empty] using continuous_const
  | @insert a s ha ih =>
    intro k
    have heq : (fun Z : ι → ℂ ↦
        (∏ j ∈ insert a s, (Polynomial.X - Polynomial.C (Z j))).coeff k) =
        fun Z : ι → ℂ ↦
          (if k = 0 then 0 else (∏ j ∈ s, (Polynomial.X - Polynomial.C (Z j))).coeff (k - 1)) -
            Z a * (∏ j ∈ s, (Polynomial.X - Polynomial.C (Z j))).coeff k := by
      funext Z
      rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases k with
      | zero => simp
      | succ m => simp
    rw [heq]
    refine Continuous.sub ?_ ((continuous_apply a).mul (ih k))
    cases k with
    | zero => simpa using continuous_const
    | succ m => simpa using ih m

private lemma continuous_coeff_usualRandDerivPoly {n : ℕ} (k : ℕ) :
    Continuous fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      (usualRandDerivPoly p.1 p.2).coeff k := by
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ (usualRandDerivPoly p.1 p.2).coeff k) =
      fun p ↦ ∑ m : Fin n, (p.2 m : ℂ) *
        (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j))).coeff k := by
    funext p
    rw [usualRandDerivPoly_def, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
  rw [heq]
  exact continuous_finsetSum _ fun m _ ↦
    (Complex.continuous_ofReal.comp ((continuous_apply m).comp continuous_snd)).mul
      ((continuous_coeff_finsetProd_X_sub_C (Finset.univ.erase m) k).comp continuous_fst)

private lemma poly_eq_sum_fin_of_natDegree_le {d : ℕ} {p : ℂ[X]} (hd : p.natDegree ≤ d) :
    p = ∑ i : Fin (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ (i : ℕ) := by
  have hsum : p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    by_cases hp : p = 0
    · simp [hp]
    · calc p = ∑ i ∈ Finset.range (d + 1), Polynomial.monomial i (p.coeff i) :=
              Polynomial.as_sum_range' p (d + 1) (Nat.lt_succ_of_le hd)
        _ = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i :=
              Finset.sum_congr rfl fun i _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
  rw [← Fin.sum_univ_eq_sum_range
    (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i) (d + 1)] at hsum
  exact hsum

/-- Borel measurability of the root tuple of `usualRandDerivPoly`. -/
@[fun_prop]
theorem measurable_usualRandDerivRoots {n : ℕ} :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      Polynomial.polyRoots (n - 1) (usualRandDerivPoly p.1 p.2) := by
  let a : ((Fin n → ℂ) × (Fin n → ℝ)) → Fin ((n - 1) + 1) → ℂ :=
    fun p i ↦ (usualRandDerivPoly p.1 p.2).coeff i
  have ha : Measurable a :=
    measurable_pi_iff.2 fun i ↦ (continuous_coeff_usualRandDerivPoly i).measurable
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        Polynomial.polyRoots (n - 1) (usualRandDerivPoly p.1 p.2)) =
      fun p ↦ Polynomial.polyRoots (n - 1)
        (∑ i : Fin ((n - 1) + 1), Polynomial.C (a p i) * Polynomial.X ^ (i : ℕ)) := by
    funext p
    rw [← poly_eq_sum_fin_of_natDegree_le (usualRandDerivPoly_natDegree_le p.1 p.2)]
  rw [heq]
  exact Polynomial.measurable_polyRoots_of_coeffs (n - 1) ha

/-- Integration formula against `usualDerivMeasure hn Z γ` expressed directly via
`Polynomial.polyRoots`. -/
theorem integral_usualDerivMeasure_eq_sum_polyRoots {n : ℕ} (hn : 2 ≤ n) (Z : Fin n → ℂ)
    (γ : Fin n → ℝ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(usualDerivMeasure hn Z γ : Measure ℂ) =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1),
        f (Polynomial.polyRoots (n - 1) (usualRandDerivPoly Z γ) i) := by
  let _ : NeZero (n - 1) := ⟨by omega⟩
  rw [usualDerivMeasure_def, Polynomial.polyEmpiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass f,
    Fintype.card_fin, smul_eq_mul]

/-- Borel measurability of `Z ↦ ∫ z, f z ∂usualBaseMeasure Z` for measurable `f : ℂ → ℝ`. -/
@[fun_prop]
theorem measurable_integral_usualBaseMeasure {n : ℕ} [NeZero n] {f : ℂ → ℝ} (hf : Measurable f) :
    Measurable fun Z : Fin n → ℂ ↦ ∫ z, f z ∂(usualBaseMeasure Z : Measure ℂ) := by
  have heq : (fun Z : Fin n → ℂ ↦ ∫ z, f z ∂(usualBaseMeasure Z : Measure ℂ)) =
      fun Z ↦ (n : ℝ)⁻¹ * ∑ k : Fin n, f (Z k) := by
    funext Z
    exact integral_usualBaseMeasure Z f
  rw [heq]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
    hf.comp (measurable_pi_apply k))

/-- Borel measurability of `(Z, γ) ↦ ∫ z, f z ∂usualDerivMeasure hn Z γ` for measurable `f`. -/
@[fun_prop]
theorem measurable_integral_usualDerivMeasure {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℝ}
    (hf : Measurable f) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      ∫ z, f z ∂(usualDerivMeasure hn p.1 p.2 : Measure ℂ) := by
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        ∫ z, f z ∂(usualDerivMeasure hn p.1 p.2 : Measure ℂ)) =
      fun p ↦ ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n - 1),
        f (Polynomial.polyRoots (n - 1) (usualRandDerivPoly p.1 p.2) i) := by
    funext p
    exact integral_usualDerivMeasure_eq_sum_polyRoots hn p.1 p.2 f
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hf.comp ((measurable_pi_apply i).comp measurable_usualRandDerivRoots)

/-- Borel measurability of `(Z, γ) ↦ usualDerivMeasure hn Z γ`. -/
@[fun_prop]
theorem measurable_usualDerivMeasure {n : ℕ} (hn : 2 ≤ n) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ usualDerivMeasure hn p.1 p.2 := by
  let _ : NeZero (n - 1) := ⟨by omega⟩
  let a : ((Fin n → ℂ) × (Fin n → ℝ)) → Fin ((n - 1) + 1) → ℂ :=
    fun p i ↦ (usualRandDerivPoly p.1 p.2).coeff i
  have ha : Measurable a :=
    measurable_pi_iff.2 fun i ↦ (continuous_coeff_usualRandDerivPoly i).measurable
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ usualDerivMeasure hn p.1 p.2) =
      fun p ↦ Polynomial.polyEmpiricalMeasure (n - 1)
        (∑ i : Fin ((n - 1) + 1), Polynomial.C (a p i) * Polynomial.X ^ (i : ℕ)) := by
    funext p
    rw [usualDerivMeasure_def, ← poly_eq_sum_fin_of_natDegree_le
      (usualRandDerivPoly_natDegree_le p.1 p.2)]
  rw [heq]
  exact Polynomial.measurable_polyEmpiricalMeasure_of_coeffs (n - 1) ha

end UsualModel

/-! ### 2. Iterated Usual Randomized Derivatives and Prefix Factorization -/

section UsualIterated

/-- Inductively generated root tuple `(Z_k^{(n, j)})_{k}` after `j` randomized derivatives. -/
noncomputable def usualIterRoots {n : ℕ} (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin (n - j) → ℝ) : (j : ℕ) → Fin (n - j) → ℂ
  | 0 => Z₀
  | j + 1 => Polynomial.polyRoots (n - (j + 1))
      (usualRandDerivPoly (usualIterRoots Z₀ γ j) (γ j))

/-- Zeroth iterated root tuple equals the initial configuration `Z₀`. -/
@[simp]
theorem usualIterRoots_zero {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ) :
    usualIterRoots Z₀ γ 0 = Z₀ := rfl

/-- Inductive step formula for `usualIterRoots`. -/
@[simp]
theorem usualIterRoots_succ {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ)
    (j : ℕ) :
    usualIterRoots Z₀ γ (j + 1) = Polynomial.polyRoots (n - (j + 1))
      (usualRandDerivPoly (usualIterRoots Z₀ γ j) (γ j)) := rfl

/-- Prefix-factored version of `usualIterRoots`, depending only on `(Z₀, (γ i)_{i < j})`. -/
noncomputable def usualIterRootsPrefix {n : ℕ} :
    (j : ℕ) → ((Fin n → ℂ) × (∀ i : Fin j, Fin (n - i.1) → ℝ)) → Fin (n - j) → ℂ
  | 0, p => p.1
  | j + 1, p => Polynomial.polyRoots (n - (j + 1))
      (usualRandDerivPoly
        (usualIterRootsPrefix j (p.1, fun i : Fin j ↦ p.2 i.castSucc))
        (p.2 (Fin.last j)))

/-- Equivalence between `usualIterRoots` and its prefix-factored representation. -/
theorem usualIterRoots_eq_prefix {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ) :
    ∀ j : ℕ, usualIterRoots Z₀ γ j = usualIterRootsPrefix j (Z₀, fun i : Fin j ↦ γ i) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [usualIterRoots_succ, usualIterRootsPrefix, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Borel measurability of `usualIterRootsPrefix j` for every step `j : ℕ`. -/
@[fun_prop]
theorem measurable_usualIterRootsPrefix {n : ℕ} :
    ∀ j : ℕ, Measurable (usualIterRootsPrefix (n := n) j) := by
  intro j
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    let pairMap : ((Fin n → ℂ) × (∀ i : Fin (j + 1), Fin (n - i.1) → ℝ)) →
        (Fin (n - j) → ℂ) × (Fin (n - j) → ℝ) :=
      fun p ↦ (usualIterRootsPrefix j (p.1, fun i : Fin j ↦ p.2 i.castSucc), p.2 (Fin.last j))
    have hpair : Measurable pairMap := by
      refine Measurable.prodMk (ih.comp (measurable_fst.prodMk ?_))
        ((measurable_pi_apply (Fin.last j)).comp measurable_snd)
      exact measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
    by_cases hj : j + 1 ≤ n
    · have hnd : ∀ Z : Fin (n - j) → ℂ, ∀ g : Fin (n - j) → ℝ,
          (usualRandDerivPoly Z g).natDegree ≤ n - (j + 1) := fun Z g ↦ by
        have hle := usualRandDerivPoly_natDegree_le Z g
        omega
      let a : ((Fin (n - j) → ℂ) × (Fin (n - j) → ℝ)) → Fin (n - (j + 1) + 1) → ℂ :=
        fun q i ↦ (usualRandDerivPoly q.1 q.2).coeff i
      have ha : Measurable a :=
        measurable_pi_iff.2 fun i ↦ (continuous_coeff_usualRandDerivPoly i).measurable
      have hpoly : (fun p ↦ usualIterRootsPrefix (j + 1) p) =
          (fun q : (Fin (n - j) → ℂ) × (Fin (n - j) → ℝ) ↦
            Polynomial.polyRoots (n - (j + 1))
              (∑ i : Fin (n - (j + 1) + 1), Polynomial.C (a q i) * Polynomial.X ^ (i : ℕ))) ∘
            pairMap := by
        funext p
        simp only [Function.comp_apply, usualIterRootsPrefix, pairMap]
        congr 1
        exact poly_eq_sum_fin_of_natDegree_le (hnd _ _)
      change Measurable fun p ↦ usualIterRootsPrefix (j + 1) p
      rw [hpoly]
      exact (Polynomial.measurable_polyRoots_of_coeffs (n - (j + 1)) ha).comp hpair
    · have h0 : n - (j + 1) = 0 := by omega
      have hempty : IsEmpty (Fin (n - (j + 1))) := ⟨fun i ↦ by
        have hlt := i.isLt
        omega⟩
      exact measurable_pi_iff.2 fun i ↦ False.elim (hempty.false i)

/-- Empirical probability measure `μ_{n, j}` of the `j`-th iterated usual randomized derivative
when `j < n`. -/
noncomputable def usualIterMeasure {n : ℕ} (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin (n - j) → ℝ) (j : ℕ) (hj : j < n) : ProbabilityMeasure ℂ :=
  let _ : NeZero (n - j) := ⟨Nat.sub_ne_zero_iff_lt.mpr hj⟩
  TauCeti.Probability.empiricalMeasureOfFintype (usualIterRoots Z₀ γ j)

/-- Definitional unfolding of `usualIterMeasure`. -/
theorem usualIterMeasure_def {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ)
    (j : ℕ) (hj : j < n) :
    usualIterMeasure Z₀ γ j hj =
      let _ : NeZero (n - j) := ⟨Nat.sub_ne_zero_iff_lt.mpr hj⟩
      TauCeti.Probability.empiricalMeasureOfFintype (usualIterRoots Z₀ γ j) := rfl

/-- At `j = 0`, `usualIterMeasure Z₀ γ 0` coincides with `usualBaseMeasure Z₀`. -/
theorem usualIterMeasure_zero {n : ℕ} [NeZero n] (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin (n - j) → ℝ) :
    usualIterMeasure Z₀ γ 0 (NeZero.pos n) = usualBaseMeasure Z₀ := rfl

/-- At `j + 1 < n`, `usualIterMeasure Z₀ γ (j + 1)` equals `usualDerivMeasure` applied to the
`j`-th iterated root tuple. -/
theorem usualIterMeasure_succ {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin (n - j) → ℝ)
    (j : ℕ) (hj : j + 1 < n) :
    usualIterMeasure Z₀ γ (j + 1) hj =
      usualDerivMeasure (by omega : 2 ≤ n - j) (usualIterRoots Z₀ γ j) (γ j) := rfl

end UsualIterated

/-! ### 3. Circular Randomized Derivative Model and Iterated Roots -/

section CircularModel

/-- Circular variant randomized derivative polynomial
`V_n(z) = ∑ k, γ k (Z k + z) ∏_{ℓ ≠ k} (z - Z ℓ)`. -/
noncomputable def circularRandDerivPoly {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) : ℂ[X] :=
  ∑ k : Fin n, Polynomial.C (γ k : ℂ) * (Polynomial.C (Z k) + Polynomial.X) *
    ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))

/-- Definitional unfolding of `circularRandDerivPoly`. -/
theorem circularRandDerivPoly_def {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    circularRandDerivPoly Z γ =
      ∑ k : Fin n, Polynomial.C (γ k : ℂ) * (Polynomial.C (Z k) + Polynomial.X) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j)) := rfl

/-- Evaluation formula for `circularRandDerivPoly Z γ` at `z : ℂ`. -/
@[simp]
theorem circularRandDerivPoly_eval {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) (z : ℂ) :
    (circularRandDerivPoly Z γ).eval z =
      ∑ k : Fin n, (γ k : ℂ) * (Z k + z) * ∏ j ∈ Finset.univ.erase k, (z - Z j) := by
  simp [circularRandDerivPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_prod]

/-- Upper degree bound `(circularRandDerivPoly Z γ).natDegree ≤ n`. -/
theorem circularRandDerivPoly_natDegree_le {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    (circularRandDerivPoly Z γ).natDegree ≤ n := by
  rw [circularRandDerivPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ ↦ ?_)
  have h1 : (Polynomial.C (γ k : ℂ) * (Polynomial.C (Z k) + Polynomial.X)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h2 :
      (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).natDegree ≤ n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k), Fintype.card_fin]
  refine Polynomial.natDegree_mul_le.trans (le_trans (add_le_add h1 h2) ?_)
  have hpos : 0 < n := (Nat.zero_le _).trans_lt k.isLt
  omega

/-- Coefficient of `X ^ n` in `circularRandDerivPoly Z γ` equals `∑ k, γ k` when `n ≥ 1`. -/
theorem circularRandDerivPoly_coeff_self {n : ℕ} (hn : 1 ≤ n) (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    (circularRandDerivPoly Z γ).coeff n = ((∑ k : Fin n, γ k : ℝ) : ℂ) := by
  rw [circularRandDerivPoly_def, ← Polynomial.lcoeff_apply, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.lcoeff_apply]
  have hsplit : Polynomial.C (γ k : ℂ) * (Polynomial.C (Z k) + Polynomial.X) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j)) =
      Polynomial.C (γ k : ℂ) * (Polynomial.C (Z k) *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j)) +
        Polynomial.X * ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))) := by ring
  rw [hsplit, Polynomial.coeff_C_mul, Polynomial.coeff_add]
  have hmon : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hdeg : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).natDegree =
      n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k), Fintype.card_fin]
  have hzero : (Polynomial.C (Z k) *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).coeff n = 0 := by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  have hX : (Polynomial.X *
      ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).coeff n = 1 := by
    have hcoeff : (Polynomial.X *
        ∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).coeff n =
        (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j))).coeff (n - 1) := by
      simpa only [Nat.sub_add_cancel hn] using
        Polynomial.coeff_X_mul (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (Z j)))
          (n - 1)
    rw [hcoeff, ← hdeg, ← Polynomial.leadingCoeff]
    exact hmon.leadingCoeff
  rw [hzero, hX, zero_add, mul_one]

/-- `circularRandDerivPoly Z γ` is nonzero whenever `n ≥ 1` and `∑ k, γ k ≠ 0`. -/
theorem circularRandDerivPoly_ne_zero {n : ℕ} (hn : 1 ≤ n) (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) :
    circularRandDerivPoly Z γ ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : ℂ[X] ↦ p.coeff n) h0
  rw [circularRandDerivPoly_coeff_self hn, Polynomial.coeff_zero, Complex.ofReal_eq_zero] at hc
  exact hγ hc

/-- Exact degree `(circularRandDerivPoly Z γ).natDegree = n` when `n ≥ 1` and `∑ k, γ k ≠ 0`. -/
theorem circularRandDerivPoly_natDegree {n : ℕ} (hn : 1 ≤ n) (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) :
    (circularRandDerivPoly Z γ).natDegree = n := by
  refine le_antisymm (circularRandDerivPoly_natDegree_le Z γ)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [circularRandDerivPoly_coeff_self hn]
  exact Complex.ofReal_ne_zero.mpr hγ

/-- Rational sum identity for `circularRandDerivPoly` away from `{Z j}` with
`(z + Z k) / (z - Z k)`. -/
theorem circularRandDerivPoly_eval_eq_mul_sum {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    {z : ℂ} (hz : ∀ j : Fin n, z ≠ Z j) :
    (circularRandDerivPoly Z γ).eval z =
      (usualBasePoly Z).eval z * ∑ k : Fin n, ((z + Z k) / (z - Z k)) * (γ k : ℂ) := by
  rw [circularRandDerivPoly_eval, usualBasePoly_eval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ z - Z j) (Finset.mem_univ k)]
  have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hz k)
  field_simp [hzk]
  ring

/-- Sign-flipped equivalence with the paper's `P_n(z) ∑ k, ((Z k + z) / (Z k - z)) γ k`
formula. -/
theorem circularRandDerivPoly_eval_eq_neg_mul_sum {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    {z : ℂ} (hz : ∀ j : Fin n, z ≠ Z j) :
    (circularRandDerivPoly Z γ).eval z =
      -((usualBasePoly Z).eval z * ∑ k : Fin n, ((Z k + z) / (Z k - z)) * (γ k : ℂ)) := by
  rw [circularRandDerivPoly_eval_eq_mul_sum Z γ hz, ← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hzk : z - Z k ≠ 0 := sub_ne_zero.mpr (hz k)
  have hkz : Z k - z ≠ 0 := sub_ne_zero.mpr (hz k).symm
  field_simp [hzk, hkz]
  ring

/-- Scaling the weights `γ` by `c : ℝ` scales `circularRandDerivPoly Z γ` by `C (c : ℂ)`. -/
theorem circularRandDerivPoly_smul {n : ℕ} (Z : Fin n → ℂ) (γ : Fin n → ℝ) (c : ℝ) :
    circularRandDerivPoly Z (fun k ↦ c * γ k) =
      Polynomial.C (c : ℂ) * circularRandDerivPoly Z γ := by
  rw [circularRandDerivPoly_def, circularRandDerivPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, map_mul]
  ring

/-- Empirical probability measure `tilde ν_n` of the roots of `circularRandDerivPoly Z γ`. -/
noncomputable def circularDerivMeasure {n : ℕ} [NeZero n] (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    ProbabilityMeasure ℂ :=
  Polynomial.polyEmpiricalMeasure n (circularRandDerivPoly Z γ)

/-- Definitional unfolding of `circularDerivMeasure`. -/
theorem circularDerivMeasure_def {n : ℕ} [NeZero n] (Z : Fin n → ℂ) (γ : Fin n → ℝ) :
    circularDerivMeasure Z γ = Polynomial.polyEmpiricalMeasure n (circularRandDerivPoly Z γ) := rfl

/-- Integration formula against `circularDerivMeasure Z γ` when `∑ k, γ k ≠ 0`. -/
theorem integral_circularDerivMeasure {n : ℕ} [NeZero n] (Z : Fin n → ℂ) {γ : Fin n → ℝ}
    (hγ : ∑ k : Fin n, γ k ≠ 0) (f : ℂ → ℝ) :
    ∫ z, f z ∂(circularDerivMeasure Z γ : Measure ℂ) =
      (n : ℝ)⁻¹ * ((circularRandDerivPoly Z γ).roots.map f).sum := by
  rw [circularDerivMeasure_def]
  exact Polynomial.integral_polyEmpiricalMeasure
    (circularRandDerivPoly_ne_zero (NeZero.pos n) Z hγ)
    (circularRandDerivPoly_natDegree (NeZero.pos n) Z hγ) f

/-- Scaling the weights `γ` by a nonzero scalar `c` preserves `circularDerivMeasure Z γ`. -/
theorem circularDerivMeasure_smul {n : ℕ} [NeZero n] (Z : Fin n → ℂ) (γ : Fin n → ℝ)
    {c : ℝ} (hc : c ≠ 0) :
    circularDerivMeasure Z (fun k ↦ c * γ k) = circularDerivMeasure Z γ := by
  simp only [circularDerivMeasure_def, Polynomial.polyEmpiricalMeasure_def,
    Polynomial.polyRoots_def, circularRandDerivPoly_smul, Polynomial.coeff_C_mul]
  congr 3
  funext i
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hc)

private lemma continuous_coeff_circularRandDerivPoly {n : ℕ} (k : ℕ) :
    Continuous fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      (circularRandDerivPoly p.1 p.2).coeff k := by
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ (circularRandDerivPoly p.1 p.2).coeff k) =
      fun p ↦ ∑ m : Fin n, (p.2 m : ℂ) *
        (p.1 m * (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j))).coeff k +
          if k = 0 then 0 else
            (∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j))).coeff (k - 1)) := by
    funext p
    rw [circularRandDerivPoly_def, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    have hsplit : Polynomial.C (p.2 m : ℂ) * (Polynomial.C (p.1 m) + Polynomial.X) *
        ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j)) =
        Polynomial.C (p.2 m : ℂ) *
          (Polynomial.C (p.1 m) * ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j)) +
            Polynomial.X * ∏ j ∈ Finset.univ.erase m, (Polynomial.X - Polynomial.C (p.1 j))) := by
      ring
    rw [hsplit, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp
    | succ k' => simp
  rw [heq]
  refine continuous_finsetSum _ fun m _ ↦ ?_
  refine (Complex.continuous_ofReal.comp ((continuous_apply m).comp continuous_snd)).mul ?_
  refine Continuous.add
    (((continuous_apply m).comp continuous_fst).mul
      ((continuous_coeff_finsetProd_X_sub_C (Finset.univ.erase m) k).comp continuous_fst)) ?_
  cases k with
  | zero => simpa using continuous_const
  | succ k' =>
    exact (continuous_coeff_finsetProd_X_sub_C (Finset.univ.erase m) k').comp continuous_fst

/-- Borel measurability of the root tuple of `circularRandDerivPoly`. -/
@[fun_prop]
theorem measurable_circularRandDerivRoots {n : ℕ} :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      Polynomial.polyRoots n (circularRandDerivPoly p.1 p.2) := by
  let a : ((Fin n → ℂ) × (Fin n → ℝ)) → Fin (n + 1) → ℂ :=
    fun p i ↦ (circularRandDerivPoly p.1 p.2).coeff i
  have ha : Measurable a :=
    measurable_pi_iff.2 fun i ↦ (continuous_coeff_circularRandDerivPoly i).measurable
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        Polynomial.polyRoots n (circularRandDerivPoly p.1 p.2)) =
      fun p ↦ Polynomial.polyRoots n
        (∑ i : Fin (n + 1), Polynomial.C (a p i) * Polynomial.X ^ (i : ℕ)) := by
    funext p
    rw [← poly_eq_sum_fin_of_natDegree_le (circularRandDerivPoly_natDegree_le p.1 p.2)]
  rw [heq]
  exact Polynomial.measurable_polyRoots_of_coeffs n ha

/-- Integration formula against `circularDerivMeasure Z γ` expressed directly via
`Polynomial.polyRoots`. -/
theorem integral_circularDerivMeasure_eq_sum_polyRoots {n : ℕ} [NeZero n] (Z : Fin n → ℂ)
    (γ : Fin n → ℝ) (f : ℂ → ℝ) :
    ∫ z, f z ∂(circularDerivMeasure Z γ : Measure ℂ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, f (Polynomial.polyRoots n (circularRandDerivPoly Z γ) i) := by
  rw [circularDerivMeasure_def, Polynomial.polyEmpiricalMeasure_def,
    ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
    TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass f,
    Fintype.card_fin, smul_eq_mul]

/-- Borel measurability of `(Z, γ) ↦ ∫ z, f z ∂circularDerivMeasure Z γ` for measurable `f`. -/
@[fun_prop]
theorem measurable_integral_circularDerivMeasure {n : ℕ} [NeZero n] {f : ℂ → ℝ}
    (hf : Measurable f) :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
      ∫ z, f z ∂(circularDerivMeasure p.1 p.2 : Measure ℂ) := by
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦
        ∫ z, f z ∂(circularDerivMeasure p.1 p.2 : Measure ℂ)) =
      fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        f (Polynomial.polyRoots n (circularRandDerivPoly p.1 p.2) i) := by
    funext p
    exact integral_circularDerivMeasure_eq_sum_polyRoots p.1 p.2 f
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  exact hf.comp ((measurable_pi_apply i).comp measurable_circularRandDerivRoots)

/-- Borel measurability of `(Z, γ) ↦ circularDerivMeasure Z γ`. -/
@[fun_prop]
theorem measurable_circularDerivMeasure {n : ℕ} [NeZero n] :
    Measurable fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ circularDerivMeasure p.1 p.2 := by
  let a : ((Fin n → ℂ) × (Fin n → ℝ)) → Fin (n + 1) → ℂ :=
    fun p i ↦ (circularRandDerivPoly p.1 p.2).coeff i
  have ha : Measurable a :=
    measurable_pi_iff.2 fun i ↦ (continuous_coeff_circularRandDerivPoly i).measurable
  have heq : (fun p : (Fin n → ℂ) × (Fin n → ℝ) ↦ circularDerivMeasure p.1 p.2) =
      fun p ↦ Polynomial.polyEmpiricalMeasure n
        (∑ i : Fin (n + 1), Polynomial.C (a p i) * Polynomial.X ^ (i : ℕ)) := by
    funext p
    rw [circularDerivMeasure_def, ← poly_eq_sum_fin_of_natDegree_le
      (circularRandDerivPoly_natDegree_le p.1 p.2)]
  rw [heq]
  exact Polynomial.measurable_polyEmpiricalMeasure_of_coeffs n ha

end CircularModel

/-! ### 4. Iterated Circular Model and Prefix Factorization -/

section CircularIterated

/-- Inductively generated root tuple `(Z_k^{(n, j)})_{k}` after `j` circular randomized
derivatives. -/
noncomputable def circularIterRoots {n : ℕ} (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin n → ℝ) : ℕ → Fin n → ℂ
  | 0 => Z₀
  | j + 1 => Polynomial.polyRoots n (circularRandDerivPoly (circularIterRoots Z₀ γ j) (γ j))

/-- Zeroth iterated circular root tuple equals the initial configuration `Z₀`. -/
@[simp]
theorem circularIterRoots_zero {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin n → ℝ) :
    circularIterRoots Z₀ γ 0 = Z₀ := rfl

/-- Inductive step formula for `circularIterRoots`. -/
@[simp]
theorem circularIterRoots_succ {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin n → ℝ) (j : ℕ) :
    circularIterRoots Z₀ γ (j + 1) =
      Polynomial.polyRoots n (circularRandDerivPoly (circularIterRoots Z₀ γ j) (γ j)) := rfl

/-- Prefix-factored version of `circularIterRoots`, depending only on `(Z₀, (γ i)_{i < j})`. -/
noncomputable def circularIterRootsPrefix {n : ℕ} :
    (j : ℕ) → ((Fin n → ℂ) × (Fin j → Fin n → ℝ)) → Fin n → ℂ
  | 0, p => p.1
  | j + 1, p => Polynomial.polyRoots n
      (circularRandDerivPoly
        (circularIterRootsPrefix j (p.1, fun i : Fin j ↦ p.2 i.castSucc))
        (p.2 (Fin.last j)))

/-- Equivalence between `circularIterRoots` and its prefix-factored representation. -/
theorem circularIterRoots_eq_prefix {n : ℕ} (Z₀ : Fin n → ℂ) (γ : (j : ℕ) → Fin n → ℝ) :
    ∀ j : ℕ, circularIterRoots Z₀ γ j = circularIterRootsPrefix j (Z₀, fun i : Fin j ↦ γ i) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [circularIterRoots_succ, circularIterRootsPrefix, Fin.val_castSucc, Fin.val_last]
    rw [ih]

/-- Borel measurability of `circularIterRootsPrefix j` for every step `j : ℕ`. -/
@[fun_prop]
theorem measurable_circularIterRootsPrefix {n : ℕ} :
    ∀ j : ℕ, Measurable (circularIterRootsPrefix (n := n) j) := by
  intro j
  induction j with
  | zero => exact measurable_fst
  | succ j ih =>
    let pairMap : ((Fin n → ℂ) × (Fin (j + 1) → Fin n → ℝ)) →
        (Fin n → ℂ) × (Fin n → ℝ) :=
      fun p ↦ (circularIterRootsPrefix j (p.1, fun i : Fin j ↦ p.2 i.castSucc), p.2 (Fin.last j))
    have hpair : Measurable pairMap := by
      refine Measurable.prodMk (ih.comp (measurable_fst.prodMk ?_))
        ((measurable_pi_apply (Fin.last j)).comp measurable_snd)
      exact measurable_pi_iff.2 fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_snd
    let a : ((Fin n → ℂ) × (Fin n → ℝ)) → Fin (n + 1) → ℂ :=
      fun q i ↦ (circularRandDerivPoly q.1 q.2).coeff i
    have ha : Measurable a :=
      measurable_pi_iff.2 fun i ↦ (continuous_coeff_circularRandDerivPoly i).measurable
    have hpoly : (fun p ↦ circularIterRootsPrefix (j + 1) p) =
        (fun q : (Fin n → ℂ) × (Fin n → ℝ) ↦
          Polynomial.polyRoots n
            (∑ i : Fin (n + 1), Polynomial.C (a q i) * Polynomial.X ^ (i : ℕ))) ∘ pairMap := by
      funext p
      simp only [Function.comp_apply, circularIterRootsPrefix, pairMap]
      congr 1
      exact poly_eq_sum_fin_of_natDegree_le (circularRandDerivPoly_natDegree_le _ _)
    change Measurable fun p ↦ circularIterRootsPrefix (j + 1) p
    rw [hpoly]
    exact (Polynomial.measurable_polyRoots_of_coeffs n ha).comp hpair

/-- Empirical probability measure `tilde μ_{n, j}` of the `j`-th circular randomized derivative. -/
noncomputable def circularIterMeasure {n : ℕ} [NeZero n] (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin n → ℝ) (j : ℕ) : ProbabilityMeasure ℂ :=
  TauCeti.Probability.empiricalMeasureOfFintype (circularIterRoots Z₀ γ j)

/-- Definitional unfolding of `circularIterMeasure`. -/
theorem circularIterMeasure_def {n : ℕ} [NeZero n] (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin n → ℝ) (j : ℕ) :
    circularIterMeasure Z₀ γ j =
      TauCeti.Probability.empiricalMeasureOfFintype (circularIterRoots Z₀ γ j) := rfl

/-- At `j = 0`, `circularIterMeasure Z₀ γ 0` coincides with `usualBaseMeasure Z₀`. -/
theorem circularIterMeasure_zero {n : ℕ} [NeZero n] (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin n → ℝ) :
    circularIterMeasure Z₀ γ 0 = usualBaseMeasure Z₀ := rfl

/-- At step `j + 1`, `circularIterMeasure Z₀ γ (j + 1)` equals `circularDerivMeasure` applied to
the `j`-th iterated root tuple. -/
theorem circularIterMeasure_succ {n : ℕ} [NeZero n] (Z₀ : Fin n → ℂ)
    (γ : (j : ℕ) → Fin n → ℝ) (j : ℕ) :
    circularIterMeasure Z₀ γ (j + 1) =
      circularDerivMeasure (circularIterRoots Z₀ γ j) (γ j) := rfl

end CircularIterated

end Papers.arxiv_2404_12472
