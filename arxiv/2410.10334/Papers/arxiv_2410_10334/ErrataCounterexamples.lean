module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Souvik Ray, "Component Spectrum of Large
   Sparse Uniformly Random Magical Squares", arXiv:2410.10334, https://arxiv.org/abs/2410.10334v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2410_10334.ErrataSheppLloyd
public import Papers.arxiv_2410_10334.MagicSquarePoissonized
public import Papers.arxiv_2410_10334.PermutationTauberian
public import Papers.arxiv_2410_10334.TotalComponentsCLT

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau
import Papers.arxiv_2410_10334.SmallComponentsLimit

/-!
# Machine-Checked Counterexamples for Compiled-TeX Errata (`arXiv:2410.10334v1`)

Formalizes compiling, genuine-carrier counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) for compiled-text discrepancies in Souvik Ray, *Component
Spectrum of Large Sparse Uniformly Random Magical Squares*
(`main.tex`, `arXiv:2410.10334v1`); items 5 and 6 (Shepp–Lloyd
Section 3 errata) live in `ErrataSheppLloyd.lean`:

1. **`main.tex` L188 (Section 2 Proposition, free `r` instead of `r = 2`)**:
   `generalPoissonizedMagicSquareMeasure`, `erratum_L188_false_for_r_eq_one`, and
   `erratum_L188_false_for_r_eq_three` disprove the Poisson claim at `r = 1` (`x = 1 / 2`) and
   `r = 3` (`x = 1 / 4`).
2. **`main.tex` L331–334 (Section 2 CLT, free `r` instead of `r = 2`)**:
   `generalCenteredScaledTotalComponents`, `erratum_L332_false_for_r_eq_one`, and
   `erratum_L332_false_for_r_ge_three` disprove `TendstoInDistribution` to `gaussianReal 0 1` when
   `r = 1` (where $C_n = n > \frac{1}{2}\log n$) and for every `3 ≤ r` (where
   $\mathbb{P}_n(C_n = 1) \to 1$).
3. **`main.tex` L369–376 (Section 2 CLT proof normalization $\sigma_n = \sqrt{\log n}$)**:
   `sqrtLogScaledTotalComponents` and `erratum_L376_cumulant_at_sqrt_log` prove that
   normalizing by $\sqrt{\log n}$ yields limiting MGF $\exp(s^2 / 4) \ne \exp(s^2 / 2)$ and
   cumulant $s^2 / 4 \ne s^2 / 2$ for every $s \ne 0$, whereas $\sqrt{\frac{1}{2}\log n}$ gives
   $\exp(s^2 / 2)$.
4. **`main.tex` L503 (`2^{2(n-k)}` instead of `2^{-2(n-k)}`)**:
   `erratum_L503_false_at_three` evaluates the exact expectation on `Equiv.Perm (Fin 3)` as
   `5 / 24`, whereas the printed RHS equals `-35 / 48 ≠ 5 / 24`.
7. **`main.tex` L590–595 ($e^{-x/2}$ instead of $e^{x/2}$, alternating sum, and upper bound)**:
   `erratum_L590_gf_ne_at_half` and `erratum_L593_false_at_two` verify the true generating
   function value at `x = 1 / 2` differs from L590's printed value, and at `n = 2` on
   `Equiv.Perm (Fin 2)` the true expectation equals `1` whereas L593's printed alternating sum
   is `0 ≠ 1` and L593's printed upper bound is `1 / 2 < 1`.
8. **`main.tex` L261 (`\label{res1}`, zero-exponent edge case for `3 ≤ r`)**:
   `erratum_L261_zero_exponents_false` shows that for `3 ≤ r` and `m := fun _ ↦ 0`, the joint
   falling-factorial moment equals `1` for every `n` and converges to `1 ≠ 0`.

## Main declarations

* `Papers.arxiv_2410_10334.generalPoissonizedMagicSquareMeasure`,
  `Papers.arxiv_2410_10334.erratum_L188_false_for_r_eq_one`,
  `Papers.arxiv_2410_10334.erratum_L188_false_for_r_eq_three`.
* `Papers.arxiv_2410_10334.generalCenteredScaledTotalComponents`,
  `Papers.arxiv_2410_10334.erratum_L332_false_for_r_eq_one`,
  `Papers.arxiv_2410_10334.erratum_L332_false_for_r_ge_three`.
* `Papers.arxiv_2410_10334.sqrtLogScaledTotalComponents`,
  `Papers.arxiv_2410_10334.erratum_L376_cumulant_at_sqrt_log`.
* `Papers.arxiv_2410_10334.erratum_L503_false_at_three`.
* `Papers.arxiv_2410_10334.erratum_L590_gf_ne_at_half`,
  `Papers.arxiv_2410_10334.erratum_L593_false_at_two`.
* `Papers.arxiv_2410_10334.erratum_L261_zero_exponents_false`.

## Source correspondence

Disproves literal compiled statements in `main.tex`
(`arXiv:2410.10334v1`) at lines L188, L261, L331–334, L369–376, L503, and L590–595 (L512,
L532–534, and L563 are formalized in `ErrataSheppLloyd.lean`); companion repaired theorems are
listed in `README.md#formalization-notes`.

## Formalization Notes

See items 1–8 in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal Nat Papers.arxiv_2410_10334 Topology

namespace Papers.arxiv_2410_10334

/-! ### 1. Erratum `main.tex` L188: Free `r` in the Poissonized Proposition -/

section ErratumL188

private lemma measurable_sigmaMk_ms (n r : ℕ) :
    Measurable (@Sigma.mk ℕ (fun m ↦ MagicSquare m r) n) :=
  fun _ _ ↦ trivial

private lemma measurable_sigma_of_ms {r : ℕ} {β : Type*} [MeasurableSpace β]
    (f : (Σ n : ℕ, MagicSquare n r) → β) : Measurable f :=
  fun _ _ ↦ MeasurableSpace.measurableSet_iInf.mpr fun _ ↦ trivial

/-- General-`r` Poissonized mixture measure on $\Sigma n : \mathbb{N},\, \mathcal{M}(n, r)$
where $N_x \sim \mathbb{P}_x$ (`MagicSquare.poissonizedMagicSquareSizePMF x`) and
$\mathcal{A} \mid (N_x = n) \sim \mathrm{Uniform}(\mathcal{M}(n, r))$, matching the literal
statement at `main.tex` L188. -/
noncomputable def generalPoissonizedMagicSquareMeasure (x : ℝ) (r : ℕ) :
    Measure (Σ n : ℕ, MagicSquare n r) :=
  Measure.sum fun n ↦ ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF x n) •
    ((MagicSquare.uniformMagicSquare n r).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m r) n))

/-- Definitional unfolding of `generalPoissonizedMagicSquareMeasure`. -/
theorem generalPoissonizedMagicSquareMeasure_def (x : ℝ) (r : ℕ) :
    generalPoissonizedMagicSquareMeasure x r =
      Measure.sum fun n ↦ ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF x n) •
        ((MagicSquare.uniformMagicSquare n r).map (@Sigma.mk ℕ (fun m ↦ MagicSquare m r) n)) := by
  rfl

/-- At `r = 2`, `generalPoissonizedMagicSquareMeasure` specializes to
`MagicSquare.poissonizedMagicSquareMeasure`. -/
theorem generalPoissonizedMagicSquareMeasure_two_eq (x : ℝ) :
    generalPoissonizedMagicSquareMeasure x 2 = MagicSquare.poissonizedMagicSquareMeasure x := by
  rw [generalPoissonizedMagicSquareMeasure_def, MagicSquare.poissonizedMagicSquareMeasure_def]

private lemma hasSum_poissonizedMagicSquareSizePMF' {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (MagicSquare.poissonizedMagicSquareSizePMF x) 1 := by
  obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hsum := (MagicSquare.hasSum_magicSquareCount_two_div_sq_factorial (x := x)
    (Set.mem_Ioo.mpr ⟨by linarith, hx1⟩)).mul_left (Real.sqrt (1 - x) * Real.exp (-x / 2))
  have h1 : (Real.sqrt (1 - x) * Real.exp (-x / 2)) * Real.sqrt (Real.exp x / (1 - x)) = 1 := by
    rw [Real.sqrt_div (Real.exp_pos x).le, Real.sqrt_eq_rpow (Real.exp x), ← Real.exp_mul,
      show x * (1 / 2 : ℝ) = x / 2 by ring]
    have hsq : Real.sqrt (1 - x) ≠ 0 := (Real.sqrt_pos.mpr h1x).ne'
    calc Real.sqrt (1 - x) * Real.exp (-x / 2) * (Real.exp (x / 2) / Real.sqrt (1 - x))
      _ = (Real.sqrt (1 - x) / Real.sqrt (1 - x)) *
            (Real.exp (-x / 2) * Real.exp (x / 2)) := by ring
      _ = 1 := by
          rw [div_self hsq, ← Real.exp_add, show -x / 2 + x / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  rw [h1] at hsum
  exact hsum.congr_fun fun n ↦ by
    rw [MagicSquare.poissonizedMagicSquareSizePMF_def]; ring

private lemma poissonizedMagicSquareSizePMF_nonneg' {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (n : ℕ) : 0 ≤ MagicSquare.poissonizedMagicSquareSizePMF x n := by
  obtain ⟨hx0, _⟩ := Set.mem_Ioo.mp hx
  rw [MagicSquare.poissonizedMagicSquareSizePMF_def]
  positivity

/-- For every `x ∈ (0, 1)` and `r : ℕ`, `generalPoissonizedMagicSquareMeasure x r` is a
probability measure. -/
theorem isProbabilityMeasure_generalPoissonizedMagicSquareMeasure {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (r : ℕ) :
    IsProbabilityMeasure (generalPoissonizedMagicSquareMeasure x r) := by
  constructor
  rw [generalPoissonizedMagicSquareMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) :
      (ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF x n) •
        ((MagicSquare.uniformMagicSquare n r).map
          (@Sigma.mk ℕ (fun m ↦ MagicSquare m r) n))) Set.univ =
        ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF x n) := by
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n r) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, mul_one]
  simp_rw [hterm]
  have hhas := hasSum_poissonizedMagicSquareSizePMF' hx
  rw [← ENNReal.ofReal_tsum_of_nonneg (poissonizedMagicSquareSizePMF_nonneg' hx) hhas.summable,
    hhas.tsum_eq, ENNReal.ofReal_one]

/-- Marginal probability of `N_x = n` under `generalPoissonizedMagicSquareMeasure x r`. -/
theorem generalPoissonizedMagicSquareMeasure_fst (x : ℝ) (r n : ℕ) :
    generalPoissonizedMagicSquareMeasure x r {p | p.1 = n} =
      ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF x n) := by
  have hm : MeasurableSet {p : Σ m : ℕ, MagicSquare m r | p.1 = n} :=
    measurable_sigma_of_ms Sigma.fst (measurableSet_singleton n)
  rw [generalPoissonizedMagicSquareMeasure_def, Measure.sum_apply _ hm, tsum_eq_single n]
  · rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms n r) hm,
      show (@Sigma.mk ℕ (fun m ↦ MagicSquare m r) n) ⁻¹' {p | p.1 = n} = Set.univ by
        ext A; simp,
      measure_univ, mul_one]
  · intro m hm_ne
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms m r) hm,
      show (@Sigma.mk ℕ (fun k ↦ MagicSquare k r) m) ⁻¹' {p | p.1 = n} = ∅ by
        ext A; simp [hm_ne],
      measure_empty, mul_zero]

/-- **Counterexample to `main.tex` L188**: for `r = 1` and `x = 1 / 2`, the mixture law under
`generalPoissonizedMagicSquareMeasure (1 / 2) 1` assigns probability `1` to
`componentCount ·.2 2 = 0` (whereas `Poisson((1 / 2)^2 / 4)` assigns mass `< 1` to `{0}`),
and assigns probability `√(1 / 2) * exp (-1 / 4) ≠ exp (-1 / 2)` to
`componentCount ·.2 1 = 0`. -/
theorem erratum_L188_false_for_r_eq_one :
    let μ := generalPoissonizedMagicSquareMeasure (1 / 2 : ℝ) 1
    IsProbabilityMeasure μ ∧
      (μ.map fun p ↦ MagicSquare.componentCount p.2 2) {0} = 1 ∧
      poissonMeasure (Real.toNNReal ((1 / 2 : ℝ) ^ 2 / 4)) {0} < 1 ∧
      μ.map (fun p ↦ MagicSquare.componentCount p.2 2) ≠
        poissonMeasure (Real.toNNReal ((1 / 2 : ℝ) ^ 2 / 4)) ∧
      (μ.map fun p ↦ MagicSquare.componentCount p.2 1) {0} =
        ENNReal.ofReal (Real.sqrt (1 / 2 : ℝ) * Real.exp (-1 / 4)) ∧
      (μ.map fun p ↦ MagicSquare.componentCount p.2 1) {0} ≠
        poissonMeasure (Real.toNNReal (1 / 2 : ℝ)) {0} ∧
      μ.map (fun p ↦ MagicSquare.componentCount p.2 1) ≠
        poissonMeasure (Real.toNNReal (1 / 2 : ℝ)) := by
  have hx : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hprob : IsProbabilityMeasure (generalPoissonizedMagicSquareMeasure (1 / 2 : ℝ) 1) :=
    isProbabilityMeasure_generalPoissonizedMagicSquareMeasure hx 1
  let μ := generalPoissonizedMagicSquareMeasure (1 / 2 : ℝ) 1
  have h2_mass : (μ.map fun p ↦ MagicSquare.componentCount p.2 2) {0} = 1 := by
    rw [Measure.map_apply (measurable_sigma_of_ms _) (measurableSet_singleton 0)]
    have hpre : (fun p : Σ n : ℕ, MagicSquare n 1 ↦ MagicSquare.componentCount p.2 2) ⁻¹' {0} =
        Set.univ := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact MagicSquare.componentCount_one_ne p.2 (by decide)
    rw [hpre, @measure_univ _ _ μ hprob]
  have hpo2_lt : poissonMeasure (Real.toNNReal ((1 / 2 : ℝ) ^ 2 / 4)) {0} < 1 := by
    rw [poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Real.coe_toNNReal _ (by positivity), ENNReal.ofReal_lt_one]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have h2_ne : μ.map (fun p ↦ MagicSquare.componentCount p.2 2) ≠
      poissonMeasure (Real.toNNReal ((1 / 2 : ℝ) ^ 2 / 4)) := by
    intro heq
    have hpt := congrArg (fun ν : Measure ℕ ↦ ν {0}) heq
    rw [h2_mass] at hpt
    exact hpo2_lt.ne' hpt
  have h1_mass : (μ.map fun p ↦ MagicSquare.componentCount p.2 1) {0} =
      ENNReal.ofReal (Real.sqrt (1 / 2 : ℝ) * Real.exp (-1 / 4)) := by
    rw [Measure.map_apply (measurable_sigma_of_ms _) (measurableSet_singleton 0)]
    have hpre : (fun p : Σ n : ℕ, MagicSquare n 1 ↦ MagicSquare.componentCount p.2 1) ⁻¹' {0} =
        {p | p.1 = 0} := by
      ext p
      simp [MagicSquare.componentCount_one_eq]
    rw [hpre, generalPoissonizedMagicSquareMeasure_fst (1 / 2) 1 0,
      MagicSquare.poissonizedMagicSquareSizePMF_def, MagicSquare.magicSquareCount_zero_dim]
    congr 1
    norm_num
  have h1_pt_ne : (μ.map fun p ↦ MagicSquare.componentCount p.2 1) {0} ≠
      poissonMeasure (Real.toNNReal (1 / 2 : ℝ)) {0} := by
    rw [h1_mass, poissonMeasure_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, Real.coe_toNNReal _ (by norm_num)]
    intro heq
    have hreal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (Real.exp_pos _).le).mp heq
    have hsq := congrArg (fun y : ℝ ↦ y ^ 2) hreal
    rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
    norm_num at hsq
    have hexp_eq : Real.exp (1 / 2 : ℝ) = 2 := by
      have h1 : Real.exp (-1 / 2 : ℝ) = Real.exp (-1 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      have hpos : 0 < Real.exp (-1 : ℝ) := Real.exp_pos _
      nlinarith
    have hexp1 : Real.exp 1 = 4 := by
      calc Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num
        _ = 4 := by rw [hexp_eq]; norm_num
    linarith [Real.exp_one_lt_three]
  have h1_ne : μ.map (fun p ↦ MagicSquare.componentCount p.2 1) ≠
      poissonMeasure (Real.toNNReal (1 / 2 : ℝ)) :=
    fun heq ↦ h1_pt_ne (congrArg (fun ν : Measure ℕ ↦ ν {0}) heq)
  exact ⟨hprob, h2_mass, hpo2_lt, h2_ne, h1_mass, h1_pt_ne, h1_ne⟩

private def twoByTwoMagicSquare (r : ℕ) (a : Fin (r + 1)) : MagicSquare 2 r :=
  ⟨Matrix.of fun i j : Fin 2 ↦ if i = j then (a : ℕ) else r - (a : ℕ), by
    have ha : (a : ℕ) ≤ r := Nat.lt_succ_iff.mp a.isLt
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩ <;> [fin_cases i; fin_cases j] <;>
      simp [Fin.sum_univ_two] <;> omega⟩

private def magicSquareTwoEquivFinSucc (r : ℕ) : MagicSquare 2 r ≃ Fin (r + 1) where
  toFun A := ⟨A.1 0 0, Nat.lt_succ_of_le (A.2.entry_le 0 0)⟩
  invFun := twoByTwoMagicSquare r
  left_inv A := by
    ext i j
    have h0 := A.2.rowSum 0
    have h1 := A.2.rowSum 1
    have c0 := A.2.colSum 0
    have c1 := A.2.colSum 1
    simp only [Fin.sum_univ_two] at h0 h1 c0 c1
    fin_cases i <;> fin_cases j <;> simp [twoByTwoMagicSquare] <;> omega
  right_inv a := by ext; simp [twoByTwoMagicSquare]

private lemma magicSquareCount_two_rows (r : ℕ) : MagicSquare.magicSquareCount 2 r = r + 1 := by
  rw [MagicSquare.magicSquareCount_def, Fintype.card_congr (magicSquareTwoEquivFinSucc r),
    Fintype.card_fin]

private lemma componentCount_twoByTwo_three_two {a : Fin 4} (ha1 : 1 ≤ (a : ℕ))
    (ha2 : (a : ℕ) ≤ 2) :
    MagicSquare.componentCount (twoByTwoMagicSquare 3 a) 2 = 1 := by
  let A : MagicSquare 2 3 := twoByTwoMagicSquare 3 a
  have hno1 : ∀ S T : Finset (Fin 2), MagicSquare.IsComponent A S T → S.card = 1 → False := by
    intro S T hc h1
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hc.2.1.symm
    have hs := hc.2.2.rowSum ⟨i, Finset.mem_singleton_self i⟩
    fin_cases i <;> fin_cases j <;> simp [A, twoByTwoMagicSquare] at hs <;> omega
  have hirred : MagicSquare.IsIrreducible A := by
    refine ⟨by decide, MagicSquare.isComponent_univ (by decide) A, fun S' T' hcomp _ _ ↦ ?_⟩
    have hle := hcomp.card_le
    have hge := hcomp.one_le_card
    have hne1 : S'.card ≠ 1 := fun h1 ↦ hno1 S' T' hcomp h1
    have hc2 : S'.card = 2 := by omega
    exact ⟨Finset.eq_univ_of_card S' (by simpa using hc2),
      Finset.eq_univ_of_card T' (by simpa [← hcomp.2.1] using hc2)⟩
  have htotal : MagicSquare.totalComponents A = 1 :=
    (MagicSquare.isIrreducible_iff_totalComponents_eq_one (by decide) A).mp hirred
  have hcomp1 : MagicSquare.componentCount A 1 = 0 := by
    rw [MagicSquare.componentCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp h1
    exact hno1 p.1 p.2 ((MagicSquare.mem_irreducibleComponentFinset_iff A p).mp hp).1 h1
  rw [MagicSquare.totalComponents_def, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
    Finset.sum_singleton, hcomp1, zero_add] at htotal
  exact htotal

/-- **Counterexample to `main.tex` L188 for `r = 3`**: at `r = 3` and `x = 1 / 4`, the marginal
probability $\mathbb{P}(\chi_2(\mathcal{A}) = 1)$ under `generalPoissonizedMagicSquareMeasure`
strictly exceeds $\mathrm{Poisson}((1 / 4)^2 / 4)(\{1\})$. -/
theorem erratum_L188_false_for_r_eq_three :
    let μ := generalPoissonizedMagicSquareMeasure (1 / 4 : ℝ) 3
    IsProbabilityMeasure μ ∧
      poissonMeasure (Real.toNNReal ((1 / 4 : ℝ) ^ 2 / 4)) {1} <
        (μ.map fun p ↦ MagicSquare.componentCount p.2 2) {1} ∧
      μ.map (fun p ↦ MagicSquare.componentCount p.2 2) ≠
        poissonMeasure (Real.toNNReal ((1 / 4 : ℝ) ^ 2 / 4)) := by
  have hx : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hprob := isProbabilityMeasure_generalPoissonizedMagicSquareMeasure hx 3
  let μ := generalPoissonizedMagicSquareMeasure (1 / 4 : ℝ) 3
  have hm_eq2 : (μ.map fun p ↦ MagicSquare.componentCount p.2 2) {1} ≥
      ENNReal.ofReal (MagicSquare.poissonizedMagicSquareSizePMF (1 / 4) 2) *
        MagicSquare.uniformMagicSquare 2 3 {A | MagicSquare.componentCount A 2 = 1} := by
    dsimp only [μ]
    rw [Measure.map_apply (measurable_sigma_of_ms _) (measurableSet_singleton 1),
      generalPoissonizedMagicSquareMeasure_def, Measure.sum_apply _
        (measurable_sigma_of_ms _ (measurableSet_singleton 1))]
    refine (le_of_eq ?_).trans (le_tsum _ (2 : ℕ))
    rw [smul_apply, smul_eq_mul, Measure.map_apply (measurable_sigmaMk_ms 2 3)
      (measurable_sigma_of_ms _ (measurableSet_singleton 1))]
    rfl
  have hpmf_val : MagicSquare.poissonizedMagicSquareSizePMF (1 / 4 : ℝ) 2 =
      (3 * Real.sqrt 3 / 128) * Real.exp (-1 / 8) := by
    rw [MagicSquare.poissonizedMagicSquareSizePMF_def, magicSquareCount_two_rows 2]
    have hsqrt : Real.sqrt (1 - 1 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, Real.sqrt_div zero_le_three,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [hsqrt]
    norm_num [Nat.factorial]
    ring
  have hunif_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤
      MagicSquare.uniformMagicSquare 2 3 {A | MagicSquare.componentCount A 2 = 1} := by
    rw [MagicSquare.uniformMagicSquare_apply, magicSquareCount_two_rows 3]
    let A1 : MagicSquare 2 3 := twoByTwoMagicSquare 3 1
    let A2 : MagicSquare 2 3 := twoByTwoMagicSquare 3 2
    have hne : A1 ≠ A2 := by
      intro heq
      have h00 := congrArg (fun M : MagicSquare 2 3 ↦ M.1 0 0) heq
      simp [A1, A2, twoByTwoMagicSquare] at h00
    have hsub : (({A1, A2} : Finset (MagicSquare 2 3)) : Set (MagicSquare 2 3)) ⊆
        {A : MagicSquare 2 3 | MagicSquare.componentCount A 2 = 1} := by
      intro A hA
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl
      · exact componentCount_twoByTwo_three_two (by decide) (by decide)
      · exact componentCount_twoByTwo_three_two (by decide) (by decide)
    have hncard : 2 ≤ ({A : MagicSquare 2 3 | MagicSquare.componentCount A 2 = 1}).ncard := by
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_coe_finset, Finset.card_pair hne] at hle
    have hdiv : (2 : ℝ≥0∞) / 4 ≤
        (({A : MagicSquare 2 3 | MagicSquare.componentCount A 2 = 1}).ncard : ℝ≥0∞) /
          ((3 + 1 : ℕ) : ℝ≥0∞) := by
      rw [show ((3 + 1 : ℕ) : ℝ≥0∞) = 4 by norm_num]
      exact ENNReal.div_le_div_right (by exact_mod_cast hncard) 4
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞) / 4 := by
      rw [show (1 / 2 : ℝ) = 2 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    exact hhalf.le.trans hdiv
  have hpo_lt : poissonMeasure (Real.toNNReal ((1 / 4 : ℝ) ^ 2 / 4)) {1} <
      ENNReal.ofReal ((3 * Real.sqrt 3 / 128) * Real.exp (-1 / 8)) *
        ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [poissonMeasure_singleton, pow_one, Nat.factorial_one, Nat.cast_one, div_one,
      Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hlam : ((1 / 4 : ℝ) ^ 2 / 4) = 1 / 64 := by norm_num
    have hexp_64 : Real.exp (-(1 / 64 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hpo_upper : Real.exp (-((1 / 4 : ℝ) ^ 2 / 4)) * ((1 / 4 : ℝ) ^ 2 / 4) < 1 / 64 := by
      rw [hlam]
      linarith [hexp_64]
    have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have hexp_8 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
      have h := Real.add_one_le_exp (-1 / 8 : ℝ)
      linarith
    have hlow : (1 / 64 : ℝ) < (3 * Real.sqrt 3 / 128) * Real.exp (-1 / 8) * (1 / 2) := by
      have h1 : (3 * (17 / 10 : ℝ) / 128) * (7 / 8) * (1 / 2) ≤
          (3 * Real.sqrt 3 / 128) * Real.exp (-1 / 8) * (1 / 2) := by
        gcongr
      linarith
    exact hpo_upper.trans hlow
  have hlt : poissonMeasure (Real.toNNReal ((1 / 4 : ℝ) ^ 2 / 4)) {1} <
      (μ.map fun p ↦ MagicSquare.componentCount p.2 2) {1} := by
    refine hpo_lt.trans_le ?_
    rw [← hpmf_val]
    exact (mul_le_mul' le_rfl hunif_ge).trans hm_eq2
  refine ⟨hprob, hlt, fun heq ↦ ?_⟩
  have hpt := congrArg (fun ν : Measure ℕ ↦ ν {1}) heq
  exact hlt.ne' hpt

end ErratumL188

/-! ### 2. Erratum `main.tex` L331–334: Free `r` in the Total-Components CLT -/

section ErratumL332

/-- General-`r` centered and scaled total number of irreducible components
$\frac{C(\mathcal{A}_n) - \frac{1}{2}\log n}{\sqrt{\frac{1}{2}\log n}}$ from `main.tex` L333. -/
noncomputable def generalCenteredScaledTotalComponents (r n : ℕ) (A : MagicSquare n r) : ℝ :=
  ((MagicSquare.totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
    Real.sqrt ((1 / 2 : ℝ) * Real.log n)

/-- Definitional unfolding of `generalCenteredScaledTotalComponents`. -/
theorem generalCenteredScaledTotalComponents_def (r n : ℕ) (A : MagicSquare n r) :
    generalCenteredScaledTotalComponents r n A =
      ((MagicSquare.totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
        Real.sqrt ((1 / 2 : ℝ) * Real.log n) := by
  rfl

/-- At `r = 2`, `generalCenteredScaledTotalComponents` agrees with
`MagicSquare.centeredScaledTotalComponents`. -/
theorem generalCenteredScaledTotalComponents_two_eq :
    generalCenteredScaledTotalComponents 2 = MagicSquare.centeredScaledTotalComponents := by
  ext n A
  rw [generalCenteredScaledTotalComponents_def, MagicSquare.centeredScaledTotalComponents_def]

private lemma gaussianReal_zero_one_Iic :
    gaussianReal 0 1 (Set.Iic (0 : ℝ)) = (2 : ℝ≥0∞)⁻¹ := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hsymm : gaussianReal 0 1 (Set.Iio (0 : ℝ)) = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
    have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa only [neg_zero] using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    calc gaussianReal 0 1 (Set.Iio (0 : ℝ))
      _ = ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) (Set.Iio (0 : ℝ)) := by rw [hmap]
      _ = gaussianReal 0 1 ((fun x : ℝ ↦ -x) ⁻¹' Set.Iio (0 : ℝ)) :=
          Measure.map_apply continuous_neg.measurable measurableSet_Iio
      _ = gaussianReal 0 1 (Set.Ioi (0 : ℝ)) := by
          congr 1; ext x; simp
  have hIic_eq : gaussianReal 0 1 (Set.Iic (0 : ℝ)) = gaussianReal 0 1 (Set.Iio (0 : ℝ)) := by
    rw [← Set.Iio_union_right, measure_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Iio, Set.mem_singleton_iff] at hx1 hx2; linarith)
      (measurableSet_singleton 0), measure_singleton, add_zero]
  have htot : gaussianReal 0 1 (Set.Iic (0 : ℝ)) + gaussianReal 0 1 (Set.Ioi (0 : ℝ)) = 1 := by
    rw [← measure_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
        simp only [Set.mem_Iic, Set.mem_Ioi] at hx1 hx2; linarith) measurableSet_Ioi,
      Set.Iic_union_Ioi, measure_univ]
  have htwo : 2 * (gaussianReal 0 1 (Set.Iic (0 : ℝ))).toReal = 1 := by
    have hfin1 : gaussianReal 0 1 (Set.Iic (0 : ℝ)) ≠ ∞ := measure_ne_top _ _
    have hfin2 : gaussianReal 0 1 (Set.Ioi (0 : ℝ)) ≠ ∞ := measure_ne_top _ _
    have hsum := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_one, ← hsymm, ← hIic_eq] at hsum
    linarith
  have hreal : (gaussianReal 0 1 (Set.Iic (0 : ℝ))).toReal = (1 / 2 : ℝ) := by linarith
  have hof : ENNReal.ofReal (gaussianReal 0 1 (Set.Iic (0 : ℝ))).toReal =
      ENNReal.ofReal (1 / 2 : ℝ) := congrArg ENNReal.ofReal hreal
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _), one_div, ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat] at hof
  exact hof

/-- **Counterexample to `main.tex` L331–334 at `r = 1`**: the centered and scaled total component
count for `r = 1` does not converge in distribution to `gaussianReal 0 1`. -/
theorem erratum_L332_false_for_r_eq_one :
    ¬ TendstoInDistribution (generalCenteredScaledTotalComponents 1) atTop id
        (fun n ↦ MagicSquare.uniformMagicSquare n 1) (gaussianReal 0 1) := by
  intro hdist
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : (gaussianReal 0 1).map id (frontier (Set.Iic (0 : ℝ))) = 0 := by
    rw [Measure.map_id, frontier_Iic, measure_singleton]
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Iic (0 : ℝ)) hdist.tendsto hnull
  simp only [ProbabilityMeasure.coe_mk] at hlim
  rw [Measure.map_id, gaussianReal_zero_one_Iic] at hlim
  have hzero : ∀ᶠ n : ℕ in atTop,
      (((MagicSquare.uniformMagicSquare n 1).map
        (generalCenteredScaledTotalComponents 1 n)) (Set.Iic (0 : ℝ))) = 0 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < n))
    have hsq_pos : 0 < Real.sqrt ((1 / 2 : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hpos : ∀ A : MagicSquare n 1,
        0 < generalCenteredScaledTotalComponents 1 n A := fun A ↦ by
      rw [generalCenteredScaledTotalComponents_def, MagicSquare.totalComponents_one_eq]
      have hnum : 0 < (n : ℝ) - (1 / 2 : ℝ) * Real.log (n : ℝ) := by linarith
      exact div_pos hnum hsq_pos
    change ((MagicSquare.uniformMagicSquare n 1).map
        (generalCenteredScaledTotalComponents 1 n)) (Set.Iic (0 : ℝ)) = 0
    rw [Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) measurableSet_Iic]
    have hpre : generalCenteredScaledTotalComponents 1 n ⁻¹' Set.Iic (0 : ℝ) = ∅ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hpos A
    rw [hpre, measure_empty]
  have hconst : Tendsto (fun n : ℕ ↦ ((MagicSquare.uniformMagicSquare n 1).map
        (generalCenteredScaledTotalComponents 1 n)) (Set.Iic (0 : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm)
  have heq : (2 : ℝ≥0∞)⁻¹ = 0 := tendsto_nhds_unique hlim hconst
  norm_num at heq

/-- **Counterexample to `main.tex` L331–334 for `3 ≤ r`**: for every `3 ≤ r`, the centered and
scaled total component count does not converge in distribution to `gaussianReal 0 1` (since
$\mathbb{P}_n(C(\mathcal{A}_n) = 1) \to 1$). -/
theorem erratum_L332_false_for_r_ge_three {r : ℕ} (hr : 3 ≤ r) :
    ¬ TendstoInDistribution (generalCenteredScaledTotalComponents r) atTop id
        (fun n ↦ MagicSquare.uniformMagicSquare n r) (gaussianReal 0 1) := by
  intro hdist
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hnull : (gaussianReal 0 1).map id (frontier (Set.Iic (0 : ℝ))) = 0 := by
    rw [Measure.map_id, frontier_Iic, measure_singleton]
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (E := Set.Iic (0 : ℝ)) hdist.tendsto hnull
  simp only [ProbabilityMeasure.coe_mk] at hlim
  rw [Measure.map_id, gaussianReal_zero_one_Iic] at hlim
  have hlim_real : Tendsto (fun n : ℕ ↦ ((MagicSquare.uniformMagicSquare n r).map
        (generalCenteredScaledTotalComponents r n)).real (Set.Iic (0 : ℝ)))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have ht := (ENNReal.tendsto_toReal (by simp)).comp hlim
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      one_div] using ht
  have hle : ∀ᶠ n : ℕ in atTop,
      (MagicSquare.uniformMagicSquare n r).real {A | MagicSquare.totalComponents A = 1} ≤
        ((MagicSquare.uniformMagicSquare n r).map
          (generalCenteredScaledTotalComponents r n)).real (Set.Iic (0 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 9] with n hn
    have hexp_lt : Real.exp 2 < (n : ℝ) := by
      have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have hn9 : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    have hlog_gt : 2 < Real.log (n : ℝ) :=
      (Real.lt_log_iff_exp_lt (by exact_mod_cast (by omega : 0 < n))).mpr hexp_lt
    have hsq_pos : 0 < Real.sqrt ((1 / 2 : ℝ) * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr (by linarith)
    have hsub : {A : MagicSquare n r | MagicSquare.totalComponents A = 1} ⊆
        generalCenteredScaledTotalComponents r n ⁻¹' Set.Iic (0 : ℝ) := by
      intro A hA
      rw [Set.mem_preimage, Set.mem_Iic, generalCenteredScaledTotalComponents_def, hA,
        Nat.cast_one]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hsq_pos.le
    have hm_eq : ((MagicSquare.uniformMagicSquare n r).map
          (generalCenteredScaledTotalComponents r n)).real (Set.Iic (0 : ℝ)) =
        (MagicSquare.uniformMagicSquare n r).real
          (generalCenteredScaledTotalComponents r n ⁻¹' Set.Iic (0 : ℝ)) := by
      rw [Measure.real, Measure.real,
        Measure.map_apply_of_aemeasurable (hdist.forall_aemeasurable n) measurableSet_Iic]
    rw [hm_eq]
    exact measureReal_mono hsub
  have hge_one : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto_of_tendsto (MagicSquare.tendsto_prob_totalComponents_eq_one hr) hlim_real hle
  linarith

end ErratumL332

/-! ### 3. Erratum `main.tex` L369–376: Proof Normalization $\sigma_n = \sqrt{\log n}$ -/

section ErratumL376

/-- Total-component statistic normalized by $\sigma_n = \sqrt{\log n}$ as written in the proof at
`main.tex` L369: $\frac{C(\mathcal{A}_n) - \frac{1}{2}\log n}{\sqrt{\log n}}$. -/
noncomputable def sqrtLogScaledTotalComponents (n : ℕ) (A : MagicSquare n 2) : ℝ :=
  ((MagicSquare.totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) / Real.sqrt (Real.log n)

/-- Definitional unfolding of `sqrtLogScaledTotalComponents`. -/
theorem sqrtLogScaledTotalComponents_def (n : ℕ) (A : MagicSquare n 2) :
    sqrtLogScaledTotalComponents n A =
      ((MagicSquare.totalComponents A : ℝ) - (1 / 2 : ℝ) * Real.log n) /
        Real.sqrt (Real.log n) := by
  rfl

/-- Limiting MGF under the proof's normalization $\sigma_n = \sqrt{\log n}$: for every $s \in
\mathbb{R}$, $\mathbb{E}_n[\exp(s \cdot \mathrm{sqrtLogScaledTotalComponents}(n, \mathcal{A}_n))]
\to \exp(s^2 / 4)$. -/
theorem tendsto_integral_exp_sqrtLogScaledTotalComponents (s : ℝ) :
    Tendsto (fun n : ℕ ↦
        ∫ A, Real.exp (s * sqrtLogScaledTotalComponents n A) ∂MagicSquare.uniformMagicSquare n 2)
      atTop (𝓝 (Real.exp (s ^ 2 / 4))) := by
  have hbase := MagicSquare.tendsto_integral_exp_centeredScaledTotalComponents (s / Real.sqrt 2)
  have hsq : (s / Real.sqrt 2) ^ 2 / 2 = s ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    ring
  rw [hsq] at hbase
  refine hbase.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog : 0 ≤ (1 / 2 : ℝ) * Real.log (n : ℝ) := by
    have h0 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hsqrt : Real.sqrt (Real.log (n : ℝ)) =
      Real.sqrt 2 * Real.sqrt ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by
    rw [← Real.sqrt_mul zero_le_two,
      show 2 * ((1 / 2 : ℝ) * Real.log (n : ℝ)) = Real.log n by ring]
  refine integral_congr_ae (Eventually.of_forall fun A ↦ ?_)
  dsimp only
  rw [MagicSquare.centeredScaledTotalComponents_def, sqrtLogScaledTotalComponents_def, hsqrt]
  congr 1
  ring

/-- **Counterexample to `main.tex` L369–376**: for every $s \ne 0$, normalizing by
$\sigma_n = \sqrt{\log n}$ produces limiting MGF $\exp(s^2 / 4) \ne \exp(s^2 / 2)$ and limiting
cumulant $s^2 / 4 \ne s^2 / 2$ (whereas normalizing by $\sqrt{\frac{1}{2}\log n}$ gives
$\exp(s^2 / 2)$). -/
theorem erratum_L376_cumulant_at_sqrt_log {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun n : ℕ ↦
        ∫ A, Real.exp (s * sqrtLogScaledTotalComponents n A) ∂MagicSquare.uniformMagicSquare n 2)
      atTop (𝓝 (Real.exp (s ^ 2 / 4))) ∧
      Tendsto (fun n : ℕ ↦ Real.log
        (∫ A, Real.exp (s * sqrtLogScaledTotalComponents n A)
          ∂MagicSquare.uniformMagicSquare n 2))
        atTop (𝓝 (s ^ 2 / 4)) ∧
      Real.exp (s ^ 2 / 4) ≠ Real.exp (s ^ 2 / 2) ∧
      s ^ 2 / 4 ≠ s ^ 2 / 2 ∧
      Tendsto (fun n : ℕ ↦
          ∫ A, Real.exp (s * MagicSquare.centeredScaledTotalComponents n A)
            ∂MagicSquare.uniformMagicSquare n 2)
        atTop (𝓝 (Real.exp (s ^ 2 / 2))) := by
  have hmgf := tendsto_integral_exp_sqrtLogScaledTotalComponents s
  have hlog : Tendsto (fun n : ℕ ↦ Real.log
      (∫ A, Real.exp (s * sqrtLogScaledTotalComponents n A) ∂MagicSquare.uniformMagicSquare n 2))
      atTop (𝓝 (s ^ 2 / 4)) := by
    have h := (Real.continuousAt_log (Real.exp_pos (s ^ 2 / 4)).ne').tendsto.comp hmgf
    simpa only [Function.comp_def, Real.log_exp] using h
  have hne_cum : s ^ 2 / 4 ≠ s ^ 2 / 2 := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    linarith
  have hne_exp : Real.exp (s ^ 2 / 4) ≠ Real.exp (s ^ 2 / 2) :=
    fun h ↦ hne_cum (Real.exp_injective h)
  exact ⟨hmgf, hlog, hne_exp, hne_cum,
    MagicSquare.tendsto_integral_exp_centeredScaledTotalComponents s⟩

end ErratumL376

/-! ### 4. Erratum `main.tex` L503: Printed `2^{2(n-k)}` in the Binomial Expansion -/

section ErratumL503

private lemma two_rpow_neg_two_mul_cast (a : ℕ) :
    (2 : ℝ) ^ (-(2 * (a : ℝ))) = ((2 : ℝ) ^ (2 * a))⁻¹ := by
  rw [← show ((2 * a : ℕ) : ℝ) = 2 * (a : ℝ) by push_cast; rfl,
    Real.rpow_neg zero_le_two, Real.rpow_natCast]

private lemma two_rpow_neg_two_mul_cast_sub {a b : ℕ} (h : b ≤ a) :
    (2 : ℝ) ^ (-(2 * ((a : ℝ) - (b : ℝ)))) = ((2 : ℝ) ^ (2 * (a - b)))⁻¹ := by
  rw [← Nat.cast_sub h, ← show ((2 * (a - b) : ℕ) : ℝ) = 2 * ((a - b : ℕ) : ℝ) by
      push_cast; rfl,
    Real.rpow_neg zero_le_two, Real.rpow_natCast]

/-- **Counterexample to `main.tex` L503**: at `n = 3` on `Equiv.Perm (Fin 3)`, the true
expectation $\mathbb{E}[2^{-c_{-1}(\Pi_3)} (1 - \frac{1}{2} c_1(\Pi_3))]$ equals `5 / 24`,
whereas L503's printed RHS with $2^{2(3 - k)}$ equals `-35 / 48 ≠ 5 / 24`. -/
theorem erratum_L503_false_at_three :
    let lhs : ℝ := ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) *
        (1 - (1 / 2 : ℝ) * (permCycleCount π 1 : ℝ))
      ∂Equiv.Perm.uniformMeasure (Fin 3)
    let rhsPrinted : ℝ := (2 : ℝ) ^ (-(2 * 3 : ℤ)) * (Nat.choose (2 * 3) 3 : ℝ) -
      ∑ k ∈ Finset.Icc (1 : ℕ) 3,
        (((k : ℝ) - 1) * (2 : ℝ) ^ (2 * (3 - k)) / ((2 : ℝ) ^ k * (k ! : ℝ))) *
          (Nat.choose (2 * (3 - k)) (3 - k) : ℝ)
    lhs = 5 / 24 ∧ rhsPrinted = -35 / 48 ∧ lhs ≠ rhsPrinted := by
  have hlhs_eq :
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) *
          (1 - (1 / 2 : ℝ) * (permCycleCount π 1 : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin 3) =
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (1 - (permCycleCount π 1 : ℝ) / 2)
        ∂Equiv.Perm.uniformMeasure (Fin 3) := by
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    have hz : (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) =
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    dsimp only
    rw [hz]; ring
  have hlhs :
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) *
          (1 - (1 / 2 : ℝ) * (permCycleCount π 1 : ℝ))
        ∂Equiv.Perm.uniformMeasure (Fin 3) = 5 / 24 := by
    rw [hlhs_eq, integral_two_rpow_neg_nonFixed_mul_one_sub_half 3]
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      Finset.sum_empty]
    rw [two_rpow_neg_two_mul_cast 3,
      two_rpow_neg_two_mul_cast_sub (a := 3) (b := 0 + 1) (by decide),
      two_rpow_neg_two_mul_cast_sub (a := 3) (b := 1 + 1) (by decide),
      two_rpow_neg_two_mul_cast_sub (a := 3) (b := 2 + 1) (by decide)]
    norm_num [Nat.factorial, Nat.choose]
  have hrhs :
      (2 : ℝ) ^ (-(2 * 3 : ℤ)) * (Nat.choose (2 * 3) 3 : ℝ) -
        ∑ k ∈ Finset.Icc (1 : ℕ) 3,
          (((k : ℝ) - 1) * (2 : ℝ) ^ (2 * (3 - k)) / ((2 : ℝ) ^ k * (k ! : ℝ))) *
            (Nat.choose (2 * (3 - k)) (3 - k) : ℝ) = -35 / 48 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.sum_Icc_succ_top (by decide), Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0),
      Finset.sum_empty]
    norm_num [Nat.factorial, Nat.choose, zpow_neg]
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

end ErratumL503

/-! ### 7. Erratum `main.tex` L590–595: `e^{-x/2}` Typo, Alternating Sum, and Upper Bound -/

section ErratumL590

/-- **Counterexample to `main.tex` L590**: at `x = 1 / 2`, the true generating function
$\sum_{n \ge 0} x^n \mathbb{E}[2^{-c_{-1}(\Pi_n)} c_1(\Pi_n)]$ evaluates to
$(1 / 2) \exp((1 / 2) / 2) (1 - 1 / 2)^{-1/2}$, which differs from L590's printed value
$(1 / 2) \exp(-(1 / 2) / 2) (1 - 1 / 2)^{-1/2}$. -/
theorem erratum_L590_gf_ne_at_half :
    HasSum
        (fun n : ℕ ↦ (∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin n)) * (1 / 2 : ℝ) ^ n)
        ((1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ)) ∧
      (∑' n : ℕ, (∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin n)) * (1 / 2 : ℝ) ^ n) =
        (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ≠
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := by
  have hhas := hasSum_integral_permCycleCount_one_mul_pow (t := 1) (x := 1 / 2) (by norm_num)
  have hcongr :
      (fun n : ℕ ↦ (∫ π, (permCycleCount π 1 : ℝ) * (1 : ℝ) ^ (permCycleCount π 1 - 1) *
            (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) ∂Equiv.Perm.uniformMeasure (Fin n)) *
          (1 / 2 : ℝ) ^ n) =
        (fun n : ℕ ↦ (∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
            ∂Equiv.Perm.uniformMeasure (Fin n)) * (1 / 2 : ℝ) ^ n) := by
    ext n
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    have hz : (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) =
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    dsimp only
    rw [hz, one_pow, mul_one, mul_comm]
  rw [hcongr] at hhas
  have hval : (1 / 2 : ℝ) * Real.exp ((1 - 1 / 2 : ℝ) * (1 / 2 : ℝ)) *
        (1 - 1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) =
      (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := by
    congr 2
    · congr 1; ring
    · ring
  rw [hval] at hhas
  have hne : (1 / 2 : ℝ) * Real.exp ((1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) ≠
      (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) / 2) * (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := by
    have hlt : Real.exp (-(1 / 2 : ℝ) / 2) < Real.exp ((1 / 2 : ℝ) / 2) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hpow : 0 < (1 - 1 / 2 : ℝ) ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    intro heq
    have hmul : Real.exp ((1 / 2 : ℝ) / 2) = Real.exp (-(1 / 2 : ℝ) / 2) :=
      mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) (mul_right_cancel₀ hpow.ne' heq)
    exact hlt.ne' hmul
  exact ⟨hhas, hhas.tsum_eq, hne⟩

/-- **Counterexample to `main.tex` L593**: at `n = 2` on `Equiv.Perm (Fin 2)`, the true
expectation $\mathbb{E}[2^{-c_{-1}(\Pi_2)} c_1(\Pi_2)]$ equals `1`, whereas L593's printed
alternating sum equals `0 ≠ 1` and L593's printed upper bound equals `1 / 2 < 1`. -/
theorem erratum_L593_false_at_two :
    let actual : ℝ := ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
      ∂Equiv.Perm.uniformMeasure (Fin 2)
    let printedAltSum : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) 2,
      ((-1 : ℝ) ^ (k - 1) / ((2 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ))) *
        (2 : ℝ) ^ (-(2 * (2 - k) : ℤ)) * (Nat.choose (2 * (2 - k)) (2 - k) : ℝ)
    let printedUpper : ℝ := (2 : ℝ) ^ (-(2 * (2 - 1) : ℤ)) *
      (Nat.choose (2 * (2 - 1)) (2 - 1) : ℝ)
    actual = 1 ∧ printedAltSum = 0 ∧ printedUpper = 1 / 2 ∧
      actual ≠ printedAltSum ∧ ¬ actual ≤ printedUpper := by
  have hact_eq :
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin 2) =
        ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin 2) := by
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    have hz : (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) =
        (2 : ℝ) ^ (-(nonFixedCycleCount π : ℝ)) := by
      rw [← Real.rpow_intCast]; simp
    dsimp only
    rw [hz]
  have hact :
      ∫ π, (2 : ℝ) ^ (-(nonFixedCycleCount π : ℤ)) * (permCycleCount π 1 : ℝ)
          ∂Equiv.Perm.uniformMeasure (Fin 2) = 1 := by
    rw [hact_eq, integral_two_rpow_neg_nonFixed_mul_permCycleCount_one 2,
      Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    rw [two_rpow_neg_two_mul_cast_sub (a := 2) (b := 0 + 1) (by decide),
      two_rpow_neg_two_mul_cast_sub (a := 2) (b := 1 + 1) (by decide)]
    norm_num [Nat.factorial, Nat.choose]
  have halt :
      ∑ k ∈ Finset.Icc (1 : ℕ) 2,
        ((-1 : ℝ) ^ (k - 1) / ((2 : ℝ) ^ (k - 1) * ((k - 1)! : ℝ))) *
          (2 : ℝ) ^ (-(2 * (2 - k) : ℤ)) * (Nat.choose (2 * (2 - k)) (2 - k) : ℝ) = 0 := by
    rw [Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
      Finset.Icc_eq_empty (by decide : ¬ 1 ≤ 0), Finset.sum_empty]
    norm_num [Nat.factorial, Nat.choose, zpow_neg]
  have hup : (2 : ℝ) ^ (-(2 * (2 - 1) : ℤ)) * (Nat.choose (2 * (2 - 1)) (2 - 1) : ℝ) = 1 / 2 := by
    norm_num [Nat.choose, zpow_neg]
  refine ⟨hact, halt, hup, ?_, ?_⟩
  · rw [hact, halt]; norm_num
  · rw [hact, hup]; norm_num

end ErratumL590

/-! ### 8. Erratum `main.tex` L261: Zero-Exponent Edge Case in `\label{res1}` (`3 ≤ r`) -/

section ErratumL261

/-- **Counterexample to `main.tex` L261**: for any `3 ≤ r`, `k : ℕ`, and `m := fun _ ↦ 0`
(all falling-factorial exponents zero), every finite-`n` expectation equals `1` and converges
to `1 ≠ 0`, whereas `main.tex` L261 states limit `0` without excluding zero exponents. -/
theorem erratum_L261_zero_exponents_false {r : ℕ} (hr : 3 ≤ r) (k : ℕ) :
    let m : ℕ → ℕ := fun _ ↦ 0
    (∀ n : ℕ, ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
        (MagicSquare.componentCount A i : ℝ)) ∂MagicSquare.uniformMagicSquare n r = 1) ∧
      Tendsto (fun n : ℕ ↦
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
          (MagicSquare.componentCount A i : ℝ)) ∂MagicSquare.uniformMagicSquare n r)
        atTop (𝓝 1) ∧
      ¬ Tendsto (fun n : ℕ ↦
        ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
          (MagicSquare.componentCount A i : ℝ)) ∂MagicSquare.uniformMagicSquare n r)
        atTop (𝓝 0) := by
  let m : ℕ → ℕ := fun _ ↦ 0
  have hconst : ∀ n : ℕ, ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
      (MagicSquare.componentCount A i : ℝ)) ∂MagicSquare.uniformMagicSquare n r = 1 := fun n ↦ by
    have hf : ∀ A : MagicSquare n r,
        ∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
          (MagicSquare.componentCount A i : ℝ) = 1 := fun A ↦
      Finset.prod_eq_one fun i _ ↦ by simp [m]
    simp only [hf, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hlim : Tendsto (fun n : ℕ ↦
      ∫ A, (∏ i ∈ Finset.Icc 1 k, (descPochhammer ℝ (m i)).eval
        (MagicSquare.componentCount A i : ℝ)) ∂MagicSquare.uniformMagicSquare n r)
      atTop (𝓝 1) := by
    have h := MagicSquare.tendsto_integral_prod_descPochhammer_componentCount
      (by omega : 2 ≤ r) k m
    rw [ite_eq_left (Or.inr fun _ _ ↦ rfl)] at h
    simp [m]
  refine ⟨hconst, hlim, fun h0 ↦ ?_⟩
  exact one_ne_zero (tendsto_nhds_unique hlim h0)

end ErratumL261

end Papers.arxiv_2410_10334
