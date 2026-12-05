module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_07932.LocalInheritance
public import Papers.arxiv_2411_07932.RationalShift
public import Papers.arxiv_2411_07932.TwoByOne
public import Papers.arxiv_2411_07932.ZeroOneLaw

import Mathlib.Analysis.PSeries

/-!
# Main Theorems for the Inhomogeneous Khintchine–Groshev Theorem Without Monotonicity

This module combines the quasi-independence on average, local inheritance, and rational-shift
zero–one law components to establish the main results of Seongmin Kim, *Inhomogeneous
Khintchine–Groshev theorem without monotonicity* (`KG.tex`):

1. **Theorem 1 (`\label{thm1}`)**: the non-monotonic inhomogeneous Khintchine–Groshev dichotomy
   holds at $(n, m) = (2, 1)$ for every inhomogeneous shift $y \in \mathbb{R}$, exported both via
   `DiophantineApproximation.InhomogeneousKhintchineGroshevAt 2 1 (fun _ ↦ y)` and explicit
   convergent-`0`/divergent-`1` statements.
2. **Theorem 2 (`\label{thm2}`)**: the non-monotonic inhomogeneous Khintchine–Groshev dichotomy
   holds whenever $nm \ge 2$ and $\mathbf{y} \in \mathbb{Q}^m$ is a rational parameter,
   proved in **two independent ways** mirroring `KG.tex`:
   - *First proof (QIA + Local Inheritance)*: combining
     `isShellQuasiIndepOnAverage_rationalTargetSet`,
     `tendsto_shellMeasureSum_rationalTargetSet`, and
     `volume_coprimeApproximableSetMultivariate_eq_one`
     (`inhomogeneousKhintchineGroshevAt_of_rat_via_localInheritance`).
   - *Second proof (QIA + Zero–One Law)*: combining `isShellQuasiIndepOnAverage_rationalTargetSet`,
     `ProbabilityTheory.measure_shellLimsup_pos_of_isShellQuasiIndepOnAverage`, and the a priori
     zero–one law `volume_inhomApproximableSet_eq_zero_or_one_of_rat`
     (`inhomogeneousKhintchineGroshevAt_of_rat_via_zeroOneLaw`), together with the $(1, 2)$
     specialization (`inhomogeneousKhintchineGroshevAt_one_two_of_rat`).
3. **Concrete `[Nontrivial]` and non-monotonic instantiation witnesses**: active convergent and
   non-monotonic divergent applications of Theorems 1 and 2 on `Fin 2 × Fin 1 → ℝ` (at an
   arbitrary real shift `y`) and `Fin 1 × Fin 2 → ℝ` (at the rational shift `(1 / 2, 0)`), plus
   boundary sharpness at `n = 0`.

## Main declarations

- `Papers.«arxiv-2411.07932».inhomogeneousKhintchineGroshevAt_two_one`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_two_one_eq_zero`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_two_one_eq_one`
- `Papers.«arxiv-2411.07932».inhomogeneousKhintchineGroshevAt_of_rat_via_localInheritance`,
  `Papers.«arxiv-2411.07932».inhomogeneousKhintchineGroshevAt_of_rat_via_zeroOneLaw`,
  `Papers.«arxiv-2411.07932».inhomogeneousKhintchineGroshevAt_of_rat`,
  `Papers.«arxiv-2411.07932».inhomogeneousKhintchineGroshevAt_one_two_of_rat`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_of_rat_eq_zero`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_of_rat_eq_one`
- `Papers.«arxiv-2411.07932».nonmonotoneDivTwoOne`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_two_one_nonmonotone_div_eq_one`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_two_one_inv_cube_eq_zero`,
  `Papers.«arxiv-2411.07932».nonmonotoneDivOneTwo`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_one_two_rat_nonmonotone_div_eq_one`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_one_two_rat_inv_sq_eq_zero`

## Source correspondence

Corresponds to Section 1 (`\label{thm1}`, `\label{thm2}`), Section 3.2 (`Proof of Theorem 1`),
Section 4.1 (`First proof of Theorem 2`), and Section 4.2 (`Second proof of Theorem 2`) of
`KG.tex`:
- `\label{thm1}`: `inhomogeneousKhintchineGroshevAt_two_one`,
  `volume_inhomApproximableSet_two_one_eq_zero`,
  `volume_inhomApproximableSet_two_one_eq_one`.
- `\label{thm2}`: `inhomogeneousKhintchineGroshevAt_of_rat`,
  `inhomogeneousKhintchineGroshevAt_of_rat_via_localInheritance`,
  `inhomogeneousKhintchineGroshevAt_of_rat_via_zeroOneLaw`,
  `inhomogeneousKhintchineGroshevAt_one_two_of_rat`,
  `volume_inhomApproximableSet_of_rat_eq_zero`,
  `volume_inhomApproximableSet_of_rat_eq_one`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Measure Set
open scoped ENNReal

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### Section 1: Theorem 1 (`(n, m) = (2, 1)` for Arbitrary `y : ℝ`) -/

section TheoremOne

/-- The non-monotonic inhomogeneous Khintchine–Groshev dichotomy holds at `(n, m) = (2, 1)` for
every real inhomogeneous shift `y : ℝ`, establishing
`DiophantineApproximation.InhomogeneousKhintchineGroshevAt 2 1 (fun _ ↦ y)`. -/
theorem inhomogeneousKhintchineGroshevAt_two_one (y : ℝ) :
    InhomogeneousKhintchineGroshevAt 2 1 (fun _ ↦ y) := by
  rw [inhomogeneousKhintchineGroshevAt_iff_divergent]
  intro ψ hψ hdiv
  have hdiv' : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1) := by
    simpa only [Nat.reduceSub, pow_one] using hdiv
  obtain ⟨ψ', hψ'_nn, _, hψ'_le, hψ'_div, hsub⟩ :=
    exists_le_div_of_not_summable_mul (fun _ ↦ y) (by norm_num : (0 : ℝ) < 1 / 3) hψ hdiv'
  have hψ'_bnd : ∀ q, 1 ≤ q → 0 ≤ ψ' q ∧ ψ' q < 1 / 2 := fun q hq ↦ by
    refine ⟨hψ'_nn q hq, (hψ'_le q hq).trans_lt ?_⟩
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < (q : ℝ))]
    linarith
  have hψ'_inv : ∀ q, 1 ≤ q → ψ' q ≤ (q : ℝ)⁻¹ := fun q hq ↦ by
    refine (hψ'_le q hq).trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Nat.cast_nonneg q)) (by norm_num)
  have hqia := isShellQuasiIndepOnAverage_dirichletTargetSet y hψ'_bnd hψ'_inv hψ'_div
  have hdiv_S := tendsto_shellMeasureSum_dirichletTargetSet y hψ'_bnd hψ'_div
  have hfull :
      volume (coprimeApproximableSetMultivariate 2 1
        (fun q ↦ finOneVec (dirichletNum y (Int.vecGcd q)))
        (fun q ↦ dirichletDen y (Int.vecGcd q))
        (fun _ _ ↦ y) (fun q ↦ ψ' (Int.supNorm q))) = 1 := by
    refine volume_coprimeApproximableSetMultivariate_eq_one (by decide) (by decide) _ _ _ _
      (fun q _ ↦ gcd_vecGcd_finOneVec_dirichletNum_dirichletDen y (Int.vecGcd q))
      (fun q hq ↦ hψ'_bnd _ (Int.supNorm_pos_of_ne_zero hq)) ?_ ?_
    · simpa only [dirichletTargetSet_def] using hdiv_S
    · simpa only [dirichletTargetSet_def] using hqia
  have hcop_sub :
      coprimeApproximableSetMultivariate 2 1
        (fun q ↦ finOneVec (dirichletNum y (Int.vecGcd q)))
        (fun q ↦ dirichletDen y (Int.vecGcd q))
        (fun _ _ ↦ y) (fun q ↦ ψ' (Int.supNorm q)) ⊆
      inhomApproximableSet 2 1 (fun _ ↦ y) ψ := by
    rw [inhomApproximableSet_def]
    exact (coprimeApproximableSetMultivariate_subset_inhomApproximableSetMultivariate
      2 1 _ _ (fun _ ↦ y) _).trans (by rwa [← inhomApproximableSet_def])
  have hle : volume (inhomApproximableSet 2 1 (fun _ ↦ y) ψ) ≤ 1 := by
    calc volume (inhomApproximableSet 2 1 (fun _ ↦ y) ψ)
        ≤ volume (unitCube (Fin 2 × Fin 1)) :=
          measure_mono (inhomApproximableSet_subset_unitCube 2 1 _ ψ)
      _ = 1 := volume_unitCube (Fin 2 × Fin 1)
  exact le_antisymm hle (hfull ▸ measure_mono hcop_sub)

/-- Convergent `(2, 1)` inhomogeneous Khintchine–Groshev statement: for every `y : ℝ` and every
`ψ : ℕ → ℝ` satisfying `∀ q, 1 ≤ q → 0 ≤ ψ q`, summability of `q * ψ(q)` implies that
`DiophantineApproximation.inhomApproximableSet 2 1 (fun _ ↦ y) ψ` has Lebesgue volume `0`. -/
theorem volume_inhomApproximableSet_two_one_eq_zero (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    volume (inhomApproximableSet 2 1 (fun _ ↦ y) ψ) = 0 :=
  ((inhomogeneousKhintchineGroshevAt_two_one y) ψ hψ).1 (by
    simpa only [Nat.reduceSub, pow_one] using hsum)

/-- Divergent `(2, 1)` inhomogeneous Khintchine–Groshev statement: for every `y : ℝ` and every
`ψ : ℕ → ℝ` satisfying `∀ q, 1 ≤ q → 0 ≤ ψ q`, divergence of `∑ q * ψ(q)` implies that
`DiophantineApproximation.inhomApproximableSet 2 1 (fun _ ↦ y) ψ` has Lebesgue volume `1`. -/
theorem volume_inhomApproximableSet_two_one_eq_one (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    volume (inhomApproximableSet 2 1 (fun _ ↦ y) ψ) = 1 :=
  ((inhomogeneousKhintchineGroshevAt_two_one y) ψ hψ).2 (by
    simpa only [Nat.reduceSub, pow_one] using hdiv)

end TheoremOne

/-! ### Section 2: Theorem 2 (`2 ≤ n * m` for Rational Shifts `y : Fin m → ℚ`) -/

section TheoremTwo

private lemma unitCube_volume_le_one {n m : ℕ} {s : Set (Fin n × Fin m → ℝ)}
    (hs : s ⊆ unitCube (Fin n × Fin m)) : volume s ≤ 1 :=
  (measure_mono hs).trans_eq (volume_unitCube (Fin n × Fin m))

/-- Rational-shift inhomogeneous Khintchine–Groshev dichotomy proved via quasi-independence on
average and local inheritance: for `0 < n`, `0 < m`, `2 ≤ n * m`, and any rational shift
`y : Fin m → ℚ`, `DiophantineApproximation.InhomogeneousKhintchineGroshevAt n m` holds at `y`. -/
theorem inhomogeneousKhintchineGroshevAt_of_rat_via_localInheritance {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (hnm : 2 ≤ n * m) (y : Fin m → ℚ) :
    InhomogeneousKhintchineGroshevAt n m (fun j ↦ (y j : ℝ)) := by
  rw [inhomogeneousKhintchineGroshevAt_iff_divergent]
  intro ψ hψ hdiv
  obtain ⟨ψ', hψ'_nn, _, hψ'_le, hψ'_div, hsub⟩ :=
    exists_le_of_not_summable_pow_mul (fun j ↦ (y j : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
      hψ hdiv
  have hψ'_bnd : ∀ q, 1 ≤ q → 0 ≤ ψ' q ∧ ψ' q < 1 / 2 :=
    fun q hq ↦ ⟨hψ'_nn q hq, (hψ'_le q hq).trans_lt (by norm_num)⟩
  obtain ⟨a, b, hb, hab, hy⟩ := exists_reduced_rat_vec y
  have hy_eq : (fun j : Fin m ↦ (a j : ℝ) / (b : ℝ)) = fun j ↦ (y j : ℝ) := (funext hy).symm
  have hqia := isShellQuasiIndepOnAverage_rationalTargetSet hn hm hnm a hb hab hψ'_bnd hψ'_div
  have hdiv_S := tendsto_shellMeasureSum_rationalTargetSet hn hm hnm a b hab hψ'_bnd hψ'_div
  have hfull :
      volume (coprimeApproximableSetMultivariate n m (fun _ ↦ a) (fun _ ↦ b)
        (fun _ j ↦ (a j : ℝ) / (b : ℝ)) (fun q ↦ ψ' (Int.supNorm q))) = 1 := by
    refine volume_coprimeApproximableSetMultivariate_eq_one hn hm (fun _ ↦ a) (fun _ ↦ b)
      (fun _ j ↦ (a j : ℝ) / (b : ℝ)) (fun q ↦ ψ' (Int.supNorm q)) (fun _ _ ↦ hab)
      (fun q hq ↦ hψ'_bnd _ (Int.supNorm_pos_of_ne_zero hq)) ?_ ?_
    · simpa only [← rationalTargetSet_def] using hdiv_S
    · simpa only [← rationalTargetSet_def] using hqia
  have hcop_sub :
      coprimeApproximableSetMultivariate n m (fun _ ↦ a) (fun _ ↦ b)
        (fun _ j ↦ (a j : ℝ) / (b : ℝ)) (fun q ↦ ψ' (Int.supNorm q)) ⊆
      inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ := by
    rw [hy_eq, inhomApproximableSet_def]
    exact (coprimeApproximableSetMultivariate_subset_inhomApproximableSetMultivariate
      n m (fun _ ↦ a) (fun _ ↦ b) (fun j ↦ (y j : ℝ)) _).trans
      (by rwa [← inhomApproximableSet_def])
  exact le_antisymm (unitCube_volume_le_one (inhomApproximableSet_subset_unitCube n m _ ψ))
    (hfull ▸ measure_mono hcop_sub)

/-- Rational-shift inhomogeneous Khintchine–Groshev dichotomy proved via quasi-independence on
average and the rational-shift zero–one law: for `0 < n`, `0 < m`, `2 ≤ n * m`, and any
`y : Fin m → ℚ`, divergence Borel–Cantelli yields positive measure inside
`DiophantineApproximation.inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ`, which
`volume_inhomApproximableSet_eq_zero_or_one_of_rat` upgrades to measure `1`. -/
theorem inhomogeneousKhintchineGroshevAt_of_rat_via_zeroOneLaw {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (y : Fin m → ℚ) :
    InhomogeneousKhintchineGroshevAt n m (fun j ↦ (y j : ℝ)) := by
  rw [inhomogeneousKhintchineGroshevAt_iff_divergent]
  intro ψ hψ hdiv
  obtain ⟨ψ', hψ'_nn, _, hψ'_le, hψ'_div, hsub⟩ :=
    exists_le_of_not_summable_pow_mul (fun j ↦ (y j : ℝ)) (by norm_num : (0 : ℝ) < 1 / 4)
      hψ hdiv
  have hψ'_bnd : ∀ q, 1 ≤ q → 0 ≤ ψ' q ∧ ψ' q < 1 / 2 :=
    fun q hq ↦ ⟨hψ'_nn q hq, (hψ'_le q hq).trans_lt (by norm_num)⟩
  obtain ⟨a, b, hb, hab, hy⟩ := exists_reduced_rat_vec y
  have hy_eq : (fun j : Fin m ↦ (a j : ℝ) / (b : ℝ)) = fun j ↦ (y j : ℝ) := (funext hy).symm
  let ν : Measure (Fin n × Fin m → ℝ) := volume.restrict (unitCube (Fin n × Fin m))
  let _ : IsFiniteMeasure ν :=
    let _ := isProbabilityMeasure_volume_restrict_unitCube (Fin n × Fin m)
    inferInstance
  let B : (Fin n → ℤ) → Set (Fin n × Fin m → ℝ) :=
    fun q ↦ rationalTargetSet n m a b q (ψ' (Int.supNorm q))
  have hB_meas : ∀ q ≥ 1, ∀ v ∈ Int.shellFinset (Fin n) q, MeasurableSet (B v) :=
    fun _ _ v _ ↦ measurableSet_rationalTargetSet n m a b v _
  have hdiv_S := tendsto_shellMeasureSum_rationalTargetSet hn hm hnm a b hab hψ'_bnd hψ'_div
  have hqia := isShellQuasiIndepOnAverage_rationalTargetSet hn hm hnm a hb hab hψ'_bnd hψ'_div
  have hν_pos : 0 < ν (ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B) :=
    ProbabilityTheory.measure_shellLimsup_pos_of_isShellQuasiIndepOnAverage hB_meas hdiv_S hqia
  have hlim_eq : ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B =
      coprimeApproximableSetMultivariate n m (fun _ ↦ a) (fun _ ↦ b) (fun _ j ↦ (y j : ℝ))
        (fun q ↦ ψ' (Int.supNorm q)) := by
    rw [coprimeApproximableSetMultivariate_def]
    simp only [B, rationalTargetSet_def, hy_eq]
  have hsub_full : ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B ⊆
      inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ := by
    rw [hlim_eq]
    refine (coprimeApproximableSetMultivariate_subset_inhomApproximableSetMultivariate
      n m (fun _ ↦ a) (fun _ ↦ b) (fun j ↦ (y j : ℝ)) _).trans ?_
    rwa [← inhomApproximableSet_def]
  have hmeas_lim : MeasurableSet (ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B) :=
    ProbabilityTheory.measurableSet_shellLimsup hB_meas
  have hsub_cube : ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B ⊆
      unitCube (Fin n × Fin m) := fun _ hx ↦
    let ⟨_, _, v, _, hv⟩ := ProbabilityTheory.mem_shellLimsup.mp hx 0
    rationalTargetSet_subset_unitCube n m a b v _ hv
  have hvol_lim_eq : ν (ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B) =
      volume (ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n)) B) := by
    rw [Measure.restrict_apply hmeas_lim, Set.inter_eq_left.mpr hsub_cube]
  have hvol_pos : 0 < volume (inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) :=
    (hvol_lim_eq ▸ hν_pos).trans_le (measure_mono hsub_full)
  rcases volume_inhomApproximableSet_eq_zero_or_one_of_rat hm y hψ with h0 | h1
  · exact absurd h0 hvol_pos.ne'
  · exact h1

/-- Non-monotonic inhomogeneous Khintchine–Groshev dichotomy for rational shifts: for `0 < n`,
`0 < m`, `2 ≤ n * m`, and any `y : Fin m → ℚ`,
`DiophantineApproximation.InhomogeneousKhintchineGroshevAt n m (fun j ↦ (y j : ℝ))` holds. -/
theorem inhomogeneousKhintchineGroshevAt_of_rat {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (y : Fin m → ℚ) :
    InhomogeneousKhintchineGroshevAt n m (fun j ↦ (y j : ℝ)) :=
  inhomogeneousKhintchineGroshevAt_of_rat_via_localInheritance hn hm hnm y

/-- Non-monotonic inhomogeneous Khintchine–Groshev dichotomy at `(n, m) = (1, 2)` for every
rational shift `y : Fin 2 → ℚ`. -/
theorem inhomogeneousKhintchineGroshevAt_one_two_of_rat (y : Fin 2 → ℚ) :
    InhomogeneousKhintchineGroshevAt 1 2 (fun j ↦ (y j : ℝ)) :=
  inhomogeneousKhintchineGroshevAt_of_rat (by decide) (by decide) (by decide) y

/-- Convergent rational-shift inhomogeneous Khintchine–Groshev statement: for `0 < n`, `0 < m`,
`2 ≤ n * m`, `y : Fin m → ℚ`, and `ψ : ℕ → ℝ` satisfying `∀ q, 1 ≤ q → 0 ≤ ψ q`, summability of
`q^{n - 1} ψ(q)^m` implies
`volume (DiophantineApproximation.inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 0`. -/
theorem volume_inhomApproximableSet_of_rat_eq_zero {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (y : Fin m → ℚ) {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    volume (inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 0 :=
  ((inhomogeneousKhintchineGroshevAt_of_rat hn hm hnm y) ψ hψ).1 hsum

/-- Divergent rational-shift inhomogeneous Khintchine–Groshev statement: for `0 < n`, `0 < m`,
`2 ≤ n * m`, `y : Fin m → ℚ`, and `ψ : ℕ → ℝ` satisfying `∀ q, 1 ≤ q → 0 ≤ ψ q`, divergence of
`∑ q^{n - 1} ψ(q)^m` implies
`volume (DiophantineApproximation.inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 1`. -/
theorem volume_inhomApproximableSet_of_rat_eq_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : 2 ≤ n * m) (y : Fin m → ℚ) {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (n - 1) * (ψ (q + 1)) ^ m) :
    volume (inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 1 :=
  ((inhomogeneousKhintchineGroshevAt_of_rat hn hm hnm y) ψ hψ).2 hdiv

end TheoremTwo

/-! ### Section 3: Non-Vacuity, Non-Monotonic Instantiations, and Boundary Sharpness -/

section Witnesses

/-- Non-monotonic divergent approximation function `q ↦ if Even q then q⁻² else 0` for the
`(2, 1)` regime. -/
noncomputable def nonmonotoneDivTwoOne (q : ℕ) : ℝ :=
  if Even q then (q : ℝ)⁻¹ ^ 2 else 0

lemma nonmonotoneDivTwoOne_def (q : ℕ) :
    nonmonotoneDivTwoOne q = if Even q then (q : ℝ)⁻¹ ^ 2 else 0 := rfl

private lemma not_summable_nonmonotoneDivTwoOne :
    ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * nonmonotoneDivTwoOne (q + 1) := by
  intro hsum
  have hcomp : Summable fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ) * nonmonotoneDivTwoOne (2 * k + 2) :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have heq (k : ℕ) :
      ((2 * k + 2 : ℕ) : ℝ) * nonmonotoneDivTwoOne (2 * k + 2) =
        (2⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [nonmonotoneDivTwoOne_def, hev, ↓reduceIte]
    have hcast : ((2 * k + 2 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]; field_simp [hne]
  have hhalf : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := hcomp.congr heq
  have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    simpa only [← mul_assoc, show (2 : ℝ) * (2⁻¹ : ℝ) = 1 by norm_num, one_mul] using
      hhalf.mul_left (2 : ℝ)
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) :=
    (summable_nat_add_iff 1).mp (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_one_div_natCast hnat

/-- Non-monotonic divergent `(2, 1)` witness: for every real shift `y : ℝ`, the oscillating
non-monotonic function `nonmonotoneDivTwoOne` gives Lebesgue volume `1` in `Fin 2 × Fin 1 → ℝ`. -/
theorem volume_inhomApproximableSet_two_one_nonmonotone_div_eq_one (y : ℝ) :
    volume (inhomApproximableSet 2 1 (fun _ ↦ y) nonmonotoneDivTwoOne) = 1 :=
  volume_inhomApproximableSet_two_one_eq_one y
    (fun q _ ↦ by rw [nonmonotoneDivTwoOne_def]; split_ifs <;> positivity)
    not_summable_nonmonotoneDivTwoOne

/-- Convergent `(2, 1)` witness: for every real shift `y : ℝ`, `ψ(q) = q⁻³` gives Lebesgue volume
`0` in `Fin 2 × Fin 1 → ℝ`. -/
theorem volume_inhomApproximableSet_two_one_inv_cube_eq_zero (y : ℝ) :
    volume (inhomApproximableSet 2 1 (fun _ ↦ y) (fun q ↦ ((q : ℝ) ^ 3)⁻¹)) = 0 :=
  volume_inhomApproximableSet_two_one_eq_zero y (fun _ _ ↦ by positivity) (by
    have h2 : Summable fun q : ℕ ↦ ((q : ℝ) ^ (2 : ℕ))⁻¹ :=
      (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    refine (h2.comp_injective Nat.succ_injective).congr fun q ↦ ?_
    have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    simp only [Function.comp_apply, Nat.succ_eq_add_one]; field_simp [hne])

/-- Non-monotonic divergent approximation function `q ↦ if Even q then q^(-1/2) else 0` for the
`(1, 2)` regime. -/
noncomputable def nonmonotoneDivOneTwo (q : ℕ) : ℝ :=
  if Even q then ((q : ℝ)⁻¹) ^ (1 / 2 : ℝ) else 0

lemma nonmonotoneDivOneTwo_def (q : ℕ) :
    nonmonotoneDivOneTwo q = if Even q then ((q : ℝ)⁻¹) ^ (1 / 2 : ℝ) else 0 := rfl

private lemma not_summable_nonmonotoneDivOneTwo :
    ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) ^ (1 - 1) * (nonmonotoneDivOneTwo (q + 1)) ^ 2 := by
  intro hsum
  have hcomp : Summable fun k : ℕ ↦
      ((2 * k + 2 : ℕ) : ℝ) ^ (1 - 1) * (nonmonotoneDivOneTwo (2 * k + 2)) ^ 2 :=
    hsum.comp_injective fun _ _ h ↦ by omega
  have heq (k : ℕ) :
      ((2 * k + 2 : ℕ) : ℝ) ^ (1 - 1) * (nonmonotoneDivOneTwo (2 * k + 2)) ^ 2 =
        (2⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hev : Even (2 * k + 2) := ⟨k + 1, by omega⟩
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    simp only [Nat.sub_self, pow_zero, one_mul, nonmonotoneDivOneTwo_def, hev, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
    have hcast : (((2 * k + 2 : ℕ) : ℝ)) = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (·⁻¹) hcast |>.trans (mul_inv (2 : ℝ) ((k + 1 : ℕ) : ℝ))
  have hhalf : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) * ((k + 1 : ℕ) : ℝ)⁻¹ := hcomp.congr heq
  have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    simpa only [← mul_assoc, show (2 : ℝ) * (2⁻¹ : ℝ) = 1 by norm_num, one_mul] using
      hhalf.mul_left (2 : ℝ)
  have hnat : Summable fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) :=
    (summable_nat_add_iff 1).mp (by simpa only [one_div, Nat.cast_add, Nat.cast_one] using hharm)
  exact Real.not_summable_one_div_natCast hnat

/-- Non-monotonic divergent `(1, 2)` witness at the rational shift `(1 / 2, 0)`:
`nonmonotoneDivOneTwo` gives Lebesgue volume `1`. -/
theorem volume_inhomApproximableSet_one_two_rat_nonmonotone_div_eq_one :
    volume (inhomApproximableSet 1 2
      (fun j ↦ ((![((1 : ℚ) / 2), 0] j : ℚ) : ℝ)) nonmonotoneDivOneTwo) = 1 :=
  ((inhomogeneousKhintchineGroshevAt_one_two_of_rat ![1 / 2, 0]) nonmonotoneDivOneTwo
    (fun q _ ↦ by rw [nonmonotoneDivOneTwo_def]; split_ifs <;> positivity)).2
    not_summable_nonmonotoneDivOneTwo

/-- Convergent `(1, 2)` witness at the rational shift `(1 / 2, 0)`: `ψ(q) = q⁻²` gives Lebesgue
volume `0`. -/
theorem volume_inhomApproximableSet_one_two_rat_inv_sq_eq_zero :
    volume (inhomApproximableSet 1 2
      (fun j ↦ ((![((1 : ℚ) / 2), 0] j : ℚ) : ℝ)) (fun q ↦ ((q : ℝ) ^ 2)⁻¹)) = 0 :=
  ((inhomogeneousKhintchineGroshevAt_one_two_of_rat ![1 / 2, 0]) (fun q ↦ ((q : ℝ) ^ 2)⁻¹)
    (fun _ _ ↦ by positivity)).1 (by
    have h4 : Summable fun q : ℕ ↦ ((q : ℝ) ^ (4 : ℕ))⁻¹ :=
      (Real.summable_nat_pow_inv (p := 4)).mpr (by norm_num)
    refine (h4.comp_injective Nat.succ_injective).congr fun q ↦ ?_
    have hne : ((q + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, Nat.sub_self, pow_zero, one_mul]
    field_simp [hne])

/-- Boundary sharpness witness at `n = 0`: dropping `0 < n` causes
`DiophantineApproximation.InhomogeneousKhintchineGroshevAt 0 m (fun j ↦ (y j : ℝ))` to fail for
every `m : ℕ` and every rational shift `y : Fin m → ℚ`. -/
theorem not_inhomogeneousKhintchineGroshevAt_zero_rat (m : ℕ) (y : Fin m → ℚ) :
    ¬ InhomogeneousKhintchineGroshevAt 0 m (fun j ↦ (y j : ℝ)) :=
  not_inhomogeneousKhintchineGroshevAt_zero m (fun j ↦ (y j : ℝ))

end Witnesses

end Papers.arxiv_2411_07932
